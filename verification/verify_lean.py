"""Rebuild and kernel-replay every Lean module in the versioned source manifest."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ROOTS = ("foundation/lean", "formal", "verification")
MANIFEST = ROOT / "verification/lean-sources.sha256"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"
MAIN = "FourColourScope"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "FourColorableTotal.Rotation.simultaneous", "FourColorableTotal.ProtectedTriangles.rankedFamily",
    "FourColorableTotal.Support.pentagonSupport", "FourColorableTotal.Shared.shared",
    "FourColorableTotal.Pentagons.splitPentagons", "FourColorableTotal.Pentagons.separation",
    "FourColorableTotal.physicalDensity", "FourColorableTotal.eight",
    "FourColorableTotal.vertexPaletteIff", "FourColorableTotal.totalEight",
    "FourColorableTotal.chromaticForm", "FourColorableTotal.explicitEight",
    "PlanarTotal.Closure.Audit.maxDegreeIff", "PlanarTotal.Closure.Audit.totalChromaticBound",
    "PlanarTotal.Closure.Audit.totalIff",
}
IMPORT = re.compile(r"^(?:public )?import (?:all )?([A-Za-z][\w.]*)", re.M)
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|ofReduceBool|"
                       r"ofReduceNat|implemented_by)\b|debug\.skipKernelTC|@\[\s*extern\b")
PRINT = re.compile(r"^#print axioms ([\w.]+)\s*$", re.M)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", re.M)


def command(args, directory, env=None):
    result = subprocess.run(args, cwd=directory, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f"{Path(args[0]).name} exited with {result.returncode}\n{result.stdout}")
    return result.stdout.strip()


def inventory():
    paths = sorted(path for folder in ROOTS for path in (ROOT/folder).rglob("*.lean"))
    if set(paths) != set(ROOT.rglob("*.lean")):
        raise ValueError("Unaccounted Lean source outside the three versioned source directories")
    saved, sources, printed, deps = {}, {}, {}, {}
    lines = []
    for path in paths:
        folder = next(ROOT/root for root in ROOTS if path.is_relative_to(ROOT/root))
        rel = path.relative_to(folder)
        name = ".".join(rel.with_suffix("").parts)
        raw = path.read_bytes()
        src = raw.decode()
        if name in sources or FORBIDDEN.search(src):
            raise ValueError(f"Duplicate module or prohibited proof construct in {name}")
        saved[path] = raw
        lines.append(f"{hashlib.sha256(raw).hexdigest()}  {path.relative_to(ROOT).as_posix()}\n")
        sources[name] = rel, raw
        printed[name] = PRINT.findall(src)
        deps[name] = set(IMPORT.findall(src))
    frozen = "".join(lines).encode()
    if frozen != MANIFEST.read_bytes():
        raise RuntimeError("Lean source inventory differs from the versioned SHA-256 manifest")
    names = set(sources)
    for name, imports in deps.items():
        unknown = {m for m in imports-names if m.split(".")[0] not in {"Init", "Lean", "Std", "Batteries", "Mathlib"}}
        if unknown:
            raise RuntimeError(f"Unaccounted imports in {name}: {unknown}")
        deps[name] = imports & names
    return saved, sources, printed, deps, hashlib.sha256(frozen).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="Built checkout of the pinned Mathlib revision")
    parser.add_argument("--lean-bin", type=Path, help="Directory containing the Lean 4.35.0 binaries")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--trace-lemmas", action="store_true", help="Print proof-body paths to the five manuscript steps")
    args = parser.parse_args()
    if args.jobs < 1:
        raise ValueError("Choose a positive job count")
    lib = args.mathlib.resolve()
    if command(["git", "rev-parse", "HEAD"], lib) != PIN or command(["git", "status", "--porcelain", "--untracked-files=no"], lib):
        raise ValueError("Mathlib must be a clean checkout of the pinned revision")
    if args.lean_bin:
        bins = args.lean_bin.resolve()
    else:
        lake = shutil.which("lake")
        if lake is None:
            raise ValueError("Put lake on PATH or pass --lean-bin")
        bins = Path(command([lake, "env", "lean", "--print-prefix"], lib))/"bin"
    version = command([bins/"lean", "--version"], lib)
    if "version 4.35.0," not in version:
        raise ValueError("Expected Lean 4.35.0")
    saved, sources, printed, deps, digest = inventory()
    print(version)
    print(f"Mathlib {PIN}")
    print(f"Frozen Lean manifest SHA-256 {digest}")
    print(f"Source inventory contains {len(sources)} project modules.")
    for script in ("verification/verify_forks.py", "verification/verify_rotations.py"):
        print(command([sys.executable, "-B", script], ROOT))
    sys.stdout.flush()
    names = set(sources)
    with TemporaryDirectory(prefix="four-colour-kernel-") as temp:
        src, objects = Path(temp)/"source", Path(temp)/"objects"
        objects.mkdir()
        for rel, raw in sources.values():
            path = src/rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
        libpaths = [objects, lib/".lake/build/lib/lean"]
        libpaths.extend(sorted((lib/".lake/packages").glob("*/.lake/build/lib/lean")))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libpaths)),
                   PATH=str(bins)+os.pathsep+os.environ.get("PATH", ""))
        print("Rebuilding from copied source in an empty project object directory.", flush=True)

        def elaborate(name):
            rel, _ = sources[name]
            obj = (objects/rel).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            out = command([bins/"lean", "-o", obj, rel], src, env)
            reports = list(REPORT.finditer(out))
            if REPORT.sub("", out).strip() or [m[1] for m in reports] != printed[name]:
                raise RuntimeError(f"Unexpected Lean diagnostic in {name}\n{out}")
            for m in reports:
                used = set((m[2] or "").split(", ")) - {""}
                if not used <= ALLOWED:
                    raise ValueError(f"Unexpected axioms for {m[1]}: {used-ALLOWED}")
                if m[1] in {"FourColorableTotal.totalEight", "FourColorableTotal.explicitEight"} and used != ALLOWED:
                    raise ValueError(f"Endpoint axiom report changed: {m[1]} {used}")
            return out

        pending, done, futures = names.copy(), set(), {}
        with ThreadPoolExecutor(args.jobs) as pool:
            while pending or futures:
                ready = sorted(n for n in pending if deps[n] <= done)
                for name in ready[:args.jobs-len(futures)]:
                    pending.remove(name)
                    futures[pool.submit(elaborate, name)] = name
                if not futures:
                    raise RuntimeError("Cycle among project imports")
                finished, _ = wait(futures, return_when=FIRST_COMPLETED)
                for task in finished:
                    name = futures.pop(task)
                    out = task.result()
                    done.add(name)
                    print(f"Elaborated {name}", flush=True)
                    if out:
                        print(out, flush=True)
        audited = {name for group in printed.values() for name in group}
        if not REQUIRED <= audited:
            raise ValueError(f"Missing graph-level audit reports: {REQUIRED-audited}")
        if args.trace_lemmas:
            from proof_dependencies import trace_source
            trace = Path(temp)/"ProofPaths.lean"
            trace.write_text(trace_source(sorted(names - {"Forks", "General"})))
            print(command([bins/"lean", trace.name], trace.parent, env), flush=True)
        print("Replaying project modules with leanchecker --verbose.", flush=True)
        ordered = sorted(done)
        replayed = []
        for n in range(0, len(ordered), 6):
            out = command([bins/"leanchecker", "--verbose", *ordered[n:n+6]], src, env)
            print(out, flush=True)
            replayed.extend(re.findall(r"^replaying ([\w.]+)$", out, re.M))
        if sorted(replayed) != ordered:
            raise RuntimeError("Replay inventory differs from the frozen source inventory")
        print("Replaying the audited endpoint and imported constants from an empty kernel environment.", flush=True)
        out = command([bins/"leanchecker", "--fresh", "--verbose", MAIN], src, env)
        print(out, flush=True)
        if f"replaying {MAIN} with --fresh" not in out:
            raise RuntimeError("Missing fresh endpoint replay")
    if any(p.read_bytes() != raw for p, raw in saved.items()) or inventory()[-1] != digest:
        raise RuntimeError("Source changed during replay")
    print(f"PASS: {len(replayed)} modules, {len(audited)} distinct named axiom reports, one fresh endpoint replay.")
    print("Both standard total-graph and explicit incidence conclusions use propext, Classical.choice and Quot.sound.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError) as e:
        sys.exit(str(e))
