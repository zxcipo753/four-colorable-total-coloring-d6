"""Rebuild the new combinatorial checks, audit axiom reports and replay both modules."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MODULES = ("General", "Forks")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([\w.]+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", re.M)
SOURCE = Path(__file__).resolve().parent


def run(args, cwd, env):
    command = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
    output = (command.stdout + command.stderr).strip()
    if command.returncode:
        raise SystemExit(output or command.returncode)
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    lib = parser.parse_args().mathlib.resolve()
    env = os.environ.copy()
    if run(["git", "rev-parse", "HEAD"], lib, env) != PIN:
        raise SystemExit("Unexpected Mathlib revision")
    lake = shutil.which("lake")
    if not lake:
        raise SystemExit("Add the Lean 4.35.0 bin directory to PATH")
    bin_dir = Path(run([lake, "env", "lean", "--print-prefix"], lib, env)) / "bin"
    version = run([bin_dir / "lean", "--version"], lib, env)
    if "version 4.35.0," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    paths = run([lake, "env", "printenv", "LEAN_PATH"], lib, env)
    with tempfile.TemporaryDirectory(prefix="four-color-") as build:
        env["LEAN_PATH"] = build + os.pathsep + paths
        reports = 0
        for module in MODULES:
            source = SOURCE / f"{module}.lean"
            contents = source.read_text()
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b", contents):
                raise SystemExit(f"Unexpected proof construct in {source.name}")
            expected = re.findall(r"^#print axioms ([\w.]+)$", contents, re.M)
            output = run([bin_dir / "lean", "-o", Path(build) / f"{module}.olean", source.name], SOURCE, env)
            got = REPORT.findall(output)
            if [name for name, _ in got] != expected or REPORT.sub("", output).strip():
                raise SystemExit(output)
            for name, axioms in got:
                if set(filter(None, axioms.split(", "))) - ALLOWED:
                    raise SystemExit(f"Unapproved axiom in {name}")
            reports += len(got)
            print(output, flush=True)
        replay = run([bin_dir / "leanchecker", "--verbose", *MODULES], build, env)
        if sorted(re.findall(r"^replaying ([\w.]+)$", replay, re.M)) != sorted(MODULES):
            raise SystemExit(replay)
        print(f"Kernel replay passed for {len(MODULES)} modules and {reports} declarations.")
        print(f"Mathlib {PIN}")


if __name__ == "__main__":
    main()
