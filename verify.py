"""Rebuild the proof, check axiom dependencies, replay and run the finite tests.

Use Python 3.10+ and a C++17 compiler. Comparator is a separate check.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def run(*cmd, quiet=False):
    print("$", " ".join(cmd), flush=True)
    proc = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if not quiet or proc.returncode:
        print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    return proc.stdout


def preflight():
    audit = (ROOT / "Audit.lean").read_text()
    targets = re.findall(r"^#check (\S+)", audit, re.M)
    results = re.findall(r"^#print axioms (\S+)", audit, re.M)
    require(targets and len(set(targets)) == len(targets), "Invalid target list")
    require(len(results) == len(set(results)) and set(targets) <= set(results),
            "Duplicate results or missing targets in Audit.lean")

    config = json.loads((ROOT / "comparator.json").read_text())
    require(config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
            and sorted(config["theorem_names"]) == sorted(targets)
            and not config["definition_names"] and sorted(config["permitted_axioms"]) == sorted(STANDARD),
            "Unexpected Comparator configuration")
    challenge = (ROOT / "Challenge.lean").read_text()
    imports = re.findall(r"^(?:public )?import (\S+)", challenge, re.M)
    require(imports and all(m.startswith("Mathlib.") for m in imports),
            "Challenge must import only Mathlib")
    questions = re.findall(r"^(?:theorem|lemma) (\w+)", challenge, re.M)
    require(sorted("RunnerUp." + n for n in questions) == sorted(targets)
            and len(re.findall(r"\bsorry\b", challenge)) == len(targets),
            "Unexpected challenge declarations or placeholders")

    # The proof modules each use a single namespace and top-level statements.
    # Replay independently checks these names against compiled declarations.
    modules, public = set(), []
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("RunnerUp/*.lean"), *ROOT.glob("Turan/*.lean")]
    for path in sorted(sources):
        text = path.read_text()
        require(re.search(r"^module$", text, re.M), f"Missing module header in {path.name}")
        if path.name == "Challenge.lean":
            continue
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by)\b", text),
                f"Unexpected proof shortcut in {path.name}")
        if path.name in {"Audit.lean", "Replay.lean"}:
            continue
        modules.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
        names = re.findall(r"^(?:public )?(?:theorem|lemma) (\w+)", text, re.M)
        if names:
            ns = re.findall(r"^namespace (\S+)", text, re.M)
            require(len(ns) == 1, f"Check namespace handling for {path.name}")
            public.extend(ns[0] + "." + name for name in names)
    require(sorted(public) == sorted(results), f"Update Audit.lean for {set(public) ^ set(results)}")
    print(f"Checked {len(modules)} proof modules, {len(public)} public results and {len(targets)} targets.")
    return modules, set(public)


def audit(public):
    out = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    seen = re.findall(r"'([^']+)' does not depend on any axioms", out)
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        seen.append(name)
        extra = {a.strip() for a in raw.split(",") if a.strip()} - STANDARD
        require(not extra, f"Unexpected axioms for {name}: {extra}")
    require(sorted(seen) == sorted(public), f"Incomplete axiom report: {set(seen) ^ public}")
    print(f"Axiom audit passed for {len(public)} public results.")


def replay(modules, public):
    out = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean")
    imported = set(re.findall(r"^Module (\S+)$", out, re.M))
    checked = set(re.findall(r"^  OK  (\S+)$", out, re.M))
    require("Kernel replay passed." in out and imported == modules,
            f"Missing replay result or module mismatch: {imported ^ modules}")
    require(public <= checked, f"Missing theorems after replay: {public - checked}")
    # Generated equations and simplifier congruences are replayed too.
    extra = {n for n in checked - public if not re.search(r"\.(eq_\d+|congr_simp)$", n)}
    require(not extra, f"Unaudited public theorems in compiled modules: {extra}")


def compare(log, *cmd):
    out = run(*cmd, quiet=True)
    expected = (ROOT / "checks" / log).read_text()
    require(out == expected and "PASS." in out, f"Output differs from checks/{log}")
    print(out.splitlines()[-1], flush=True)


def finite_tests():
    compare("search.log", sys.executable, "-B", "checks/search.py")
    compare("moves.log", sys.executable, "-B", "checks/moves.py")
    with tempfile.TemporaryDirectory() as d:
        binary = str(Path(d) / "exhaustive")
        run("g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
            "checks/verify.cpp", "-o", binary)
        compare("exhaustive.log", binary)


if __name__ == "__main__":
    modules, public = preflight()
    require("version 4.37.0," in run("lean", "--version"), "Use the pinned Lean toolchain")
    run("lake", "build")
    run("lake", "build", "Challenge")  # Intentional placeholders in the specification only.
    audit(public)
    finite_tests()
    replay(modules, public)
    print("All local checks passed. Run Comparator separately.")
