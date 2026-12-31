"""Verify the Lean library using local checkouts of the pinned dependencies."""

import argparse
from contextlib import nullcontext
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
VERSION = "4.33.1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PARTS = ("Criterion", "Prime", "Short", "Bounds", "Construction", "Rational",
         "Examples", "Local", "Assemble", "Frame", "ThreeSquares", "SelectPrime",
         "PrimeMinimum", "Realization", "RefinedMinimum", "Perpendicular",
         "RefinedSelection", "TheoremB")
MODULES = ["PlanarCycles." + part for part in PARTS] + ["PlanarCycles"]
DECL = re.compile(r"^(theorem|lemma|def|structure|abbrev|inductive)\s+([^ :\n]+)")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def command(args, env):
    proc = subprocess.run(args, cwd=ROOT, env=env, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout, flush=True)
        proc.check_returncode()
    return proc.stdout.strip()


def enough_memory(max_wait, shared=False):
    if os.name != "nt":
        return

    class Status(ctypes.Structure):
        _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32)] + [
            (key, ctypes.c_uint64) for key in
            ("physical", "available", "page", "free_commit", "virtual", "free_virtual", "extended")
        ]

    end = time.monotonic() + max_wait
    while True:
        s = Status()
        s.length = ctypes.sizeof(s)
        if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(s)):
            raise ctypes.WinError()
        if s.free_commit >= 5 * 1024**3 and s.available >= 2 * 1024**3:
            if not shared:
                return
            # Optional extra margin for a Windows host running another Lean build.
            probe = """
            $ErrorActionPreference = 'Stop'
            $m = Get-CimInstance Win32_PerfFormattedData_PerfOS_Memory
            $count = @(Get-Process lean,leanchecker -ErrorAction SilentlyContinue).Count
            [math]::Floor(($m.CommitLimit - $m.CommittedBytes) / 1MB)
            $count
            exit 0
            """
            output = subprocess.check_output(
                ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", probe],
                encoding="utf-8")
            available, active = map(int, output.split())
            if available >= 8500 and active < 2:
                return
        require(time.monotonic() < end, "Windows memory or process reserve is too low")
        time.sleep(8)


def declarations(source):
    # The library uses named namespaces, one declaration per header at column zero.
    namespaces = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end "):
            require(namespaces and namespaces.pop() == line.split()[1], "Unbalanced namespace")
        elif match := DECL.match(line):
            kind, name = match.groups()
            yield ".".join(namespaces + [name]), kind
    require(not namespaces, "Unclosed namespace")


def inspect_sources():
    expected = {}
    declared_in = {}
    files = [Path(*m.split(".")).with_suffix(".lean") for m in MODULES]
    require(set((ROOT / "PlanarCycles").rglob("*.lean")) == {ROOT / f for f in files[:-1]},
            "Unexpected or missing library module")
    digest = hashlib.sha256()
    for f in files + [Path("Audit.lean"), Path("Receipt.lean"), Path("lakefile.toml"),
                      Path("lean-toolchain"), Path("lake-manifest.json")]:
        source = (ROOT / f).read_text(encoding="utf-8")
        digest.update(f.as_posix().encode() + b"\0" + source.encode() + b"\0")
        if f.suffix != ".lean":
            continue
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source),
                "Unexpected marker in " + str(f))
        if f in files:
            for name, kind in declarations(source):
                require(name.startswith("PlanarCycles.") and name not in expected, name)
                expected[name] = kind
                declared_in[name] = '.'.join(f.with_suffix('').parts)
    commands = {}
    for stem in ("Audit", "Receipt"):
        lines = (ROOT / (stem + ".lean")).read_text(encoding="utf-8").splitlines()
        require(lines.pop(0) == "import PlanarCycles", "Wrong audit import")
        names = []
        module = None
        for line in lines:
            if not line:
                continue
            if line.startswith("-- "):
                module = line[3:]
                continue
            match = re.fullmatch(r"#print axioms (\S+)", line)
            require(match, "Unexpected audit command: " + line)
            name = match.group(1)
            if stem == "Receipt":
                require(module and module == declared_in.get(name), "Wrong receipt module for " + name)
            names.append(name)
        require(len(names) == len(set(names)), "Duplicate in " + stem)
        commands[stem] = set(names)
    require(expected and commands["Audit"] == expected.keys(), "Incomplete declaration audit")
    require(1 <= len(commands["Receipt"]) <= 16 and
            all(expected.get(n) == "theorem" for n in commands["Receipt"]), "Invalid receipt")
    return files, expected, commands, digest.hexdigest()


def check_report(out, expected):
    found, used = set(), set()
    for line in out.splitlines():
        match = REPORT.fullmatch(line)
        require(match, "Unexpected Lean output: " + line)
        name, deps = match.groups()
        require(name not in found, "Duplicate axiom report: " + name)
        found.add(name)
        used.update(filter(None, (deps or "").split(", ")))
    require(used <= STANDARD, "Unexpected axioms: " + str(used - STANDARD))
    require(found == expected, "Unexpected or missing reports: " + str(found ^ expected))
    return used


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Directory holding the pinned Git checkouts and their built objects")
    parser.add_argument("--built", type=Path, help="Reuse an existing project object directory")
    parser.add_argument("--replay", action="store_true", help="Also replay the modules with leanchecker")
    parser.add_argument("--wait", type=int, default=0, help="Memory wait limit in seconds per call on Windows")
    parser.add_argument("--shared-windows", action="store_true",
                        help="Also check Windows commit headroom and concurrent Lean processes")
    args = parser.parse_args()
    packages = args.packages.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    pin = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    require(pin["name"] == "planar_cycles", "Wrong package name")
    paths = []
    for package in pin["packages"]:
        name = package["name"]
        checkout = packages / name
        rev = command(["git", "-C", str(checkout), "rev-parse", "HEAD"], env)
        require(rev == package["rev"], "Unexpected local revision of " + name)
        if name == "mathlib":
            require(rev == REV, "Unexpected Mathlib revision")
        paths.append(str(checkout / ".lake/build/lib/lean"))
    require(any(p["name"] == "mathlib" for p in pin["packages"]), "Missing Mathlib pin")
    files, expected, audit, before = inspect_sources()
    version = command([args.lean, "--version"], env)
    require("version " + VERSION + "," in version, "Incorrect Lean version")
    print("Lean", VERSION, " Mathlib", REV)
    print("Dependency revisions checked", len(paths))
    print("Source and configuration SHA256 (UTF-8, LF)", before, flush=True)
    workspace = (nullcontext(args.built.resolve()) if args.built else
                 tempfile.TemporaryDirectory(prefix=".verify-", dir=ROOT))
    with workspace as folder:
        objects = Path(folder)
        env["LEAN_PATH"] = os.pathsep.join([str(objects)] + paths)
        if not args.built:
            (objects / "PlanarCycles").mkdir()
        for f, module in zip(files, MODULES):
            obj = objects / f.with_suffix(".olean")
            if not args.built:
                enough_memory(args.wait, args.shared_windows)
                print("Checking", module, flush=True)
                out = command([args.lean, "-j1", "-o", str(obj), str(f)], env)
                require(not out, out)
            require(obj.is_file(), "Missing object for " + module)
        print("Library modules", len(files), "(existing objects)" if args.built else "(fresh)", flush=True)
        used = set()
        for stem, names in audit.items():
            enough_memory(args.wait, args.shared_windows)
            out = command([args.lean, "-j1", stem + ".lean"], env)
            used.update(check_report(out, names))
            print(stem, len(names), "PASS", flush=True)
        print("Axioms used", ", ".join(sorted(used)), flush=True)
        if args.replay:
            prefix = Path(command([args.lean, "--print-prefix"], env))
            checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
            enough_memory(args.wait, args.shared_windows)
            env["LEAN_NUM_THREADS"] = "1"
            output = command([str(checker), "-v", "PlanarCycles"], env)
            lines = output.splitlines()
            require(sorted(lines) == sorted("replaying " + m for m in MODULES),
                    "Incomplete replay or unexpected diagnostic:\n" + output)
            print("leanchecker", len(lines), "modules PASS", flush=True)
    require(before == inspect_sources()[3], "Source files changed during the check")
    count = sum(kind in ("theorem", "lemma") for kind in expected.values())
    print("PASS", len(expected), "explicit declarations including", count, "theorems")


if __name__ == "__main__":
    main()
