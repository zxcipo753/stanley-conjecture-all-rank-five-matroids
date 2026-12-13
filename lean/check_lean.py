#!/usr/bin/env python3
"""Audit the source and replay closed StanleyRank5 proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "StanleyRank5"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b"
    r"|\bset_option\s+linter\."
)
PAPER = {
    "Theorem1_2": "thm_long_circuits",
    "Theorem5_2": "thm_harris",
    "Corollary5_3": "cor_nest",
    "Lemma5_4": "lem_twomiss",
    "Lemma6_2": "lem_shadow_general",
    "Lemma6_3": "lem_rank4_iff",
    "Lemma8_1": "lem_lift_strengthened",
    "Corollary8_2": "cor_rank6_girth_cogirth_5",
}
GATES = {"spec_gate_1_1": "StanleyRank5Statement"}
GATES.update({"spec_gate_" + k[-3:]: k + "_Statement" for k in PAPER})
REQUIRED = {
    PACKAGE + "." + name for name in (
        "Case1QuadruplesAndMain.stanley_rank5_unconditional",
        "Macaulay.mac_super", "Colex.colexIdeal_isOrderIdeal", "Colex.colexIdeal_layerCount",
        "NestedColex.nested_colex_lift", "Rank4Lemma.rank4_mac_lemma",
        "CircuitAndSign.harris_cogirth_bound", "FullPaper.thm_harris_full",
        "FullPaper.thm_harris_equality", "FullPaper.cor_nest_sign",
        "FullPaper.thm_harris_top_equality", "FullPaper.harris_below_lower_bound",
        "FullPaper.cor_nest_contraction", "FullPaper.realize_o",
        "FullPaper.cogirth_spec", "FullPaper.cogirth_ge_iff", "FullPaper.hasCogirth_iff",
        "Audit.verified_full_bundle", "Audit.verified_bundle",
    )
} | {AUDIT + "." + gate for gate in GATES} | {
    PACKAGE + ".FullPaper." + name for name in PAPER.values()
}
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

DISCOVER = f"""import Lean
import {PACKAGE}
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    if ci.isTheorem && !isPrivateName n then
      if let some idx := env.getModuleIdxFor? n then
        if (`{PACKAGE}).isPrefixOf env.header.moduleNames[idx.toNat]! then
          logInfo m!"PUBLIC_THEOREM {{n}}"
"""


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_targets(sources):
    """Check the import closure and the named proof obligations without elaboration."""
    public, visited, stack = set(), set(), set()

    def visit(module):
        require(module not in stack, f"Cyclic import at {module}")
        if module in visited:
            return
        require(module in sources, f"Missing module {module}")
        stack.add(module)
        for name in re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", sources[module], re.M):
            if name.split(".")[0] != "Init":
                visit(name)
        visited.add(module)
        stack.remove(module)

    visit(AUDIT)
    for module in visited:
        ns = re.search(r"^namespace\s+(\S+)", sources[module], re.M)
        if ns:
            public.update(ns[1] + "." + name for name in re.findall(
                r"^\s*(?:@\[[^\n]+\]\s+)?theorem\s+([^\s:]+)", sources[module], re.M))
    visit(PACKAGE)
    require(AUDIT in re.findall(r"^import (\S+)", sources[PACKAGE], re.M), "Root omits Audit")
    spec, audit = sources[PACKAGE + ".SpecGate"], sources[AUDIT]
    printed = PRINT.findall(audit)
    require(len(printed) == len(set(printed)), "Duplicate explicit audit target")
    require(REQUIRED <= set(printed), f"Missing #print axioms for {sorted(REQUIRED - set(printed))}")
    require(set(printed) <= public, f"Missing named theorem(s) {sorted(set(printed) - public)}")
    for gate, statement in GATES.items():
        require(re.search(rf"^def {statement}\s*:\s*Prop\s*:=", spec, re.M),
                f"Missing statement {statement}")
        require(re.search(rf"^theorem {gate}\s*:\s*{statement}\s*=\s*\("
                          r"(?:(?!\n(?:theorem|def) ).)*?\)\s*:=\s*rfl\s*$", audit, re.M | re.S),
                f"Missing definitional comparison for {statement}")
    full = re.search(r"^theorem verified_full_bundle\s*:(.*?)\s*:=\s*(.*?)"
                     r"(?=^theorem verified_bundle\s*:)", audit, re.M | re.S)
    require(full, "Missing full bundle declaration")
    statement_text, proof_text = full.groups()
    for key, proof in PAPER.items():
        require(re.search(rf"\b{key}_Statement\b", statement_text) and
                re.search(rf"\b{proof}\b", proof_text),
                f"Full bundle is missing {key} or its proof")
        require(any(re.search(rf"^theorem {proof}\s*:\s*{key}_Statement\s*:=", src, re.M)
                    for src in sources.values()), f"Incorrect declared target for {proof}")
    for name in ("stanley_rank5_unconditional", "mac_super", "colexIdeal_isOrderIdeal",
                 "colexIdeal_layerCount"):
        require(re.search(rf"\b{name}\b", proof_text), "Missing original proof " + name)
    require("verified_full_bundle.1" in audit.split("theorem verified_bundle :", 1)[-1],
            "Original bundle must be recovered from the full certificate")
    # The earlier report is evidence for names only, never for the current proof checks.
    baseline = ROOT / "audit_report.json"
    if baseline.is_file():
        legacy = {t for t in json.loads(baseline.read_bytes()).get("axioms", {})
                  if t.startswith(PACKAGE + ".") and t.count(".") == 2 and "._" not in t}
        require(legacy <= public, f"Missing original theorem(s) {sorted(legacy - public)}")
    return sorted(public)


def source_audit():
    files = sorted(p for p in ROOT.rglob("*.lean")
                   if not {".lake", ".git"}.intersection(p.relative_to(ROOT).parts))
    counts, digests, findings, sources = {}, {}, [], {}
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        code = "\n".join(line.partition("--")[0] for line in lines)
        for hit in FORBIDDEN.finditer(code):
            number = code.count("\n", 0, hit.start()) + 1
            findings.append(f"{name}:{number}: {lines[number - 1].strip()}")
        # Ignore documentation when identifying imports and declarations.
        code = re.sub(r"/-.*?-/", "", "\n".join(lines), flags=re.S)
        code = re.sub(r"--[^\n]*", "", code)
        sources[".".join(path.relative_to(ROOT).with_suffix("").parts)] = code
        for number, line in enumerate(code.splitlines(), 1):
            match = re.match(r"^\s*(?:public\s+)?import\s+(\S+)\s*$", line)
            if match and match[1].split(".")[0] not in ("Init", PACKAGE):
                findings.append(f"{name}:{number}: external import {match[1]}")
    require(not findings, "\n".join(findings))
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "Unexpected Lean toolchain pin")
    require(sha256(ROOT / "lakefile.toml") ==
            "59d4a739b2e32a30c475d0cebe1655af23842dc3067f6e3391a864708443ac63",
            "The pinned zero-dependency Lake configuration has changed")
    if (ROOT / "lake-manifest.json").exists():
        manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
        require(manifest.get("packages", []) == [], "External Lake dependencies found")
    public = source_targets(sources)
    return {"file_count": len(files), "total_lines": sum(counts.values()), "per_file_lines": counts,
            "source_theorems": public, "required_targets": sorted(REQUIRED), "spec_gates": GATES,
            "source_sha256": digests, "forbidden_constructs": 0, "external_packages": []}


def check_axioms(lake, env, source_names):
    lean = [lake, "env", "lean", "--stdin"]
    output = checked(lean, env, stdin=DISCOVER)
    targets = sorted(set(re.findall(r"^PUBLIC_THEOREM (\S+)$", output, flags=re.MULTILINE)))
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = set(PRINT.findall(audit_text))
    require(REQUIRED <= explicit, f"Missing required comparisons: {sorted(REQUIRED - explicit)}")
    missing = set(source_names) - set(targets)
    require(not missing, f"Source theorem(s) missing from Lean environment: {sorted(missing)}")
    require(AUDIT + ".verified_bundle" in explicit and explicit.issubset(targets),
            f"Public theorem discovery disagrees with Audit.lean: {sorted(explicit - set(targets))}")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in targets)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(targets) == set(found), "Missing or unexpected theorem axiom output")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return targets, sorted(explicit), found


def inspect_export(path, targets):
    require(REQUIRED <= targets, f"Missing required export targets: {sorted(REQUIRED - targets)}")
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"),
                        f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(kind == "thm" and "type" in decl and "value" in decl,
                            f"{name} is missing an exported theorem type or proof")
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {"lean_version": VERSION, "lean_githash": meta["lean"]["githash"],
            "exporter": meta["exporter"], "format": meta["format"], "bytes": path.stat().st_size,
            "lines": lines, "sha256": digest.hexdigest(), "axioms": sorted(assumptions),
            "targets": sorted(found), "decl_counts": dict(counts),
            "total_exported_decls": sum(counts.values())}


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def write_report(path, report):
    if path:
        path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as dest:
            json.dump(report, dest, indent=2, sort_keys=True)
            dest.write("\n")
        Path(dest.name).replace(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check source hygiene, declarations and target wiring without invoking Lean or Lake.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck the compiled audit module from scratch.")
    parser.add_argument("--threads", type=int, default=4, help="Rust checker threads.")
    parser.add_argument("--jobs", type=int, default=4, help="Lake build parallel jobs.")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--archive", type=Path, help="Optionally retain the independently replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()
    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines. "
          f"{report['forbidden_constructs']} forbidden constructs, "
          f"{len(report['source_theorems'])} named theorems, {len(PAPER)} paper additions, "
          f"{len(GATES)} spec gates, {len(REQUIRED)} required targets.", flush=True)
    if args.static_only:
        require(not args.fresh and not args.archive, "Replay options are incompatible with --static-only")
        if args.json_out:
            require(args.json_out.resolve() != (ROOT / "audit_report.json").resolve(),
                    "A static report cannot replace the kernel report")
        report.update(mode="static-only", elapsed_seconds=elapsed(started))
        write_report(args.json_out, report)
        print("Static checks only. No compilation, axiom inspection, export or kernel replay was run.")
        return
    report["mode"] = "kernel-replay"
    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.jobs)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, explicit, axioms = check_axioms(lake, env, report["source_theorems"])
    report.update(axioms=axioms, explicit_audit_targets=explicit, public_theorems=len(targets))
    print(f"Build and theorem axiom checks passed for {len(targets)} public declarations.", flush=True)
    with tempfile.TemporaryDirectory(prefix="stanley-rank5-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run([lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                           cwd=ROOT, env=env, stdout=out, check=True)
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(f"Checked proof export {report['export']['sha256']}.", flush=True)
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(binary + " --from-export",
                                                     [bins[binary], "--from-export", str(export)], env)
        if args.fresh:
            report["leanchecker_fresh"] = replay("lake env leanchecker --fresh " + AUDIT,
                                                 [lake, "env", "leanchecker", "--fresh", AUDIT], env)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({"export_file_path": str(export), "permitted_axioms": sorted(ALLOWED),
                                      "unpermitted_axiom_hard_error": True, "nat_extension": True,
                                      "string_extension": True, "pp_to_stdout": True,
                                      "print_success_message": True, "num_threads": args.threads}))
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(count == report["export"]["total_exported_decls"],
                f"Rust declaration count {count} disagrees with the expanded NDJSON inventory")
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)
    report["elapsed_seconds"] = elapsed(started)
    write_report(args.json_out, report)
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
