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
PARTS = ('Criterion', 'Prime', 'Short', 'Bounds', 'Construction', 'Rational', 'Examples', 'Local', 'Assemble', 'Frame', 'ThreeSquares', 'SelectPrime', 'PrimeMinimum', 'Realization', 'RefinedMinimum', 'Perpendicular', 'RefinedSelection', 'TheoremB', 'CompositeParameter', 'CompositeProgression', 'CompositeExactProgression', 'CompositeSeparation', 'ConicWalk', 'PrimeThreshold', 'CompositeExample', 'CompositeBound', 'CompositeFamily', 'SharpBound', 'ThresholdMinimum', 'TransferConic', 'CompositeExactUpper', 'EligibleWalk', 'RationalExistence', 'TheoremA', 'TheoremC', 'PrimeExamples', 'PrimeFormula', 'CompositeExact', 'CompositeExamples', 'CompositeGap')
ADDED = ('PlanarCycles.CompositeParameter', 'PlanarCycles.CompositeProgression', 'PlanarCycles.CompositeExactProgression', 'PlanarCycles.CompositeSeparation', 'PlanarCycles.ConicWalk', 'PlanarCycles.PrimeThreshold', 'PlanarCycles.CompositeExample', 'PlanarCycles.CompositeBound', 'PlanarCycles.CompositeFamily', 'PlanarCycles.SharpBound', 'PlanarCycles.ThresholdMinimum', 'PlanarCycles.TransferConic', 'PlanarCycles.CompositeExactUpper', 'PlanarCycles.EligibleWalk', 'PlanarCycles.RationalExistence', 'PlanarCycles.TheoremA', 'PlanarCycles.TheoremC', 'PlanarCycles.PrimeExamples', 'PlanarCycles.PrimeFormula', 'PlanarCycles.CompositeExact', 'PlanarCycles.CompositeExamples', 'PlanarCycles.CompositeGap')
TARGETS = ('PlanarCycles.composite_counterexample', 'PlanarCycles.composite_exact_minimum', 'PlanarCycles.composite_exact_targets', 'PlanarCycles.composite_family', 'PlanarCycles.composite_minimum_59', 'PlanarCycles.composite_separation', 'PlanarCycles.composite_unbounded_gap_infinite', 'PlanarCycles.eligible_walk', 'PlanarCycles.minimum_iff_scan', 'PlanarCycles.qminimum_7522', 'PlanarCycles.qwalk_le_iff_primeThreshold', 'PlanarCycles.rational_existence', 'PlanarCycles.sharp_construction', 'PlanarCycles.theorem_A', 'PlanarCycles.theorem_C', 'PlanarCycles.theorem_C_formula')
RECEIPT_SHA = 'b4535b21113f0ccd7b4879489e9dd76b6b909683b33617b2c2d1b36777a4b846'
MODULES = ["PlanarCycles." + part for part in PARTS] + ["PlanarCycles"]
REPORT = re.compile(r"'(\S+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)")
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


# Deliberately narrow Lean source style. Ambiguous headers must fail, not disappear.
IDENT = r"[^\W\d][\w']*"
NAME = IDENT + r"(?:\." + IDENT + r")*"
KINDS = r"theorem|lemma|def|structure|abbrev|inductive"
HEADER = re.compile(r"(?:(?:noncomputable|protected|public)\s+)*(" + KINDS +
                    r")\s+(" + NAME + r")(?=$|[\s:({⦃\[])")
CONTROL = re.compile(r"\b(?:" + KINDS + r"|namespace|section|end|import|set_option|where)\b")
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axioms?|sorryAx|constant|constants|postulate|opaque|native_decide|"
    r"ofReduceBool|ofReduceNat|implemented_by|unsafe|partial|extern|meta|private|mutual|"
    r"class|instance|example|alias|export|variable|variables|include|omit|axiomDecl|initialize|proof_wanted|"
    r"builtin_initialize|run_tac|run_elab|run_cmd|elab|macro|macro_rules|syntax|"
    r"notation|infix|prefix|postfix|attribute|register_option|declare_syntax_cat|irreducible_def)\b"
    r'|["«»\x60#]')


COMMENT = re.compile(r"--|/-|-/")
BLOCK = re.compile(r"/-|-/")


def code_lines(source, module):
    """Mask nested block comments and line comments without joining identifiers."""
    depth = 0
    for number, line in enumerate(source.removeprefix("\ufeff").splitlines(), 1):
        where = f"{module}:{number}"
        start = 0
        chunks = []
        while True:
            token = (BLOCK if depth else COMMENT).search(line, start)
            if not token:
                if not depth:
                    chunks.append(line[start:])
                break
            if not depth:
                chunks.append(line[start:token.start()] + " ")
                if token[0] == "--":
                    break
                require(token[0] == "/-", "Stray comment terminator in " + where)
            depth += 1 if token[0] == "/-" else -1
            start = token.end()
        code = "".join(chunks).rstrip()
        if code:
            yield where, code
    require(not depth, "Unclosed comment in " + module)


def section_parameter(lines, where, binder):
    """Read one typed section binder. Never consume a declaration as part of its type."""
    header = re.match(r"[({]\s*(" + IDENT + r")\s*:(?!=)", binder)
    require(header and header[1] != "_", "Expected one typed section parameter at " + where)
    closing = {"(": ")", "{": "}", "[": "]"}
    stack = []
    start = where
    has_type = False
    while True:
        require(not FORBIDDEN.search(binder) and not CONTROL.search(binder) and
                ":=" not in binder and ";" not in binder, "Invalid section parameter at " + where)
        body = binder[header.end():] if where == start else binder
        has_type |= bool(body.strip(" \t)}]"))
        for i, char in enumerate(binder):
            if char in closing:
                stack.append(closing[char])
            elif char in ")}]":
                require(stack and stack.pop() == char, "Unbalanced binder at " + where)
                if not stack:
                    require(has_type and i == len(binder) - 1, "Invalid binder at " + where)
                    return header[1]
        where, binder = next(lines, (start, ""))
        require(binder and binder[0].isspace(), "Unclosed section parameter at " + start)


def scan(source, module):
    imports, names, scopes = set(), {}, []
    lines = code_lines(source, module)
    for where, line in lines:
        text = line.lstrip()
        # A namespace has no local binder set. An explicit section owns its parameters.
        params = scopes[-1][1] if scopes else None
        if params is not None and (match := re.fullmatch(r"variable\s+(.+)", text)):
            param = section_parameter(lines, where, match[1])
            require(param not in params, "Duplicate section parameter at " + where)
            params.add(param)
            continue
        if params is not None and (match := re.fullmatch(r"include\s+(" + IDENT + ")", text)):
            require(match[1] in params, "Unknown section parameter at " + where)
            continue
        marker = FORBIDDEN.search(text)
        if marker:
            raise RuntimeError(f"Unsupported command or marker {marker[0]!r} at {where}")
        if match := re.fullmatch(r"(?:public\s+)?import\s+(" + NAME + ")", text):
            dep = match[1]
            if dep.startswith("PlanarCycles."):
                require(dep not in imports, "Duplicate import at " + where)
                imports.add(dep)
            else:
                require(dep.partition(".")[0] in {"Mathlib", "Std", "Init", "Lean"},
                        "Unsupported import at " + where + ": " + dep)
            continue
        if match := re.fullmatch(r"namespace\s+(" + NAME + ")", text):
            scopes.append((match[1], None))
            continue
        if match := re.fullmatch(r"(?:noncomputable\s+)?section(?:\s+(" + NAME + "))?", text):
            scopes.append((match[1], set()))
            continue
        if match := re.fullmatch(r"end(?:\s+(" + NAME + "))?", text):
            require(scopes and scopes.pop()[0] == match[1], "Unbalanced scope at " + where)
            continue
        if re.fullmatch(r"set_option\s+(?:maxHeartbeats|maxRecDepth)\s+\d+(?:\s+in)?", text):
            continue
        if text.startswith("@["):
            attr = re.match(r"@\[(?:simp|ext|norm_cast|aesop safe|grind)\]\s*", text)
            require(attr, "Unsupported attribute at " + where)
            text = text[attr.end():]
            if not text:
                continue
        if match := HEADER.match(text):
            kind, short = match.groups()
            name = ".".join([n for n, params in scopes if params is None] + [short])
            require(name.startswith("PlanarCycles.") and name not in names and
                    not {"_", "_root_"}.intersection(name.split(".")),
                    "Invalid or duplicate declaration at " + where + ": " + name)
            names[name] = kind
            text = text[match.end():]
            if kind in {"structure", "inductive"}:
                text = re.sub(r"\bwhere$", "", text)
        elif not line[0].isspace():
            require(text.startswith("open "), "Unsupported top-level syntax at " + where)
        require(not CONTROL.search(text), "Unsupported or hidden header at " + where)
    require(not any(n or params for n, params in scopes), "Unclosed scope in " + module)
    return imports, names


def audit_text(groups, selected=None):
    lines = ["import PlanarCycles"]
    for module, names in groups.items():
        keep = [n for n in names if selected is None or n in selected]
        if keep:
            lines.extend(("", "-- " + module))
            lines.extend("#print axioms " + n for n in keep)
    return "\n".join(lines) + "\n"


def check_library(root, modules, added, targets, receipt_sha):
    expected, groups, reachable = {}, {}, {}
    files = [Path(*m.split(".")).with_suffix(".lean") for m in modules]
    checks = [Path(stem + ".lean") for stem in ("Audit", "Receipt", "ReceiptC")]
    require(set((root / "PlanarCycles").rglob("*.lean")) == {root / f for f in files[:-1]},
            "Unexpected or missing library module")
    require(set(root.glob("*.lean")) == {root / f for f in checks + files[-1:]},
            "Unexpected or missing root module")
    digest = hashlib.sha256()
    sources = {}
    for f in files + checks + [Path("lakefile.toml"), Path("lean-toolchain"),
                               Path("lake-manifest.json")]:
        source = (root / f).read_text(encoding="utf-8")
        digest.update(f.as_posix().encode() + b"\0" + source.encode() + b"\0")
        if f.suffix != ".lean":
            continue
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source),
                "Unexpected marker in " + str(f))
        if f in checks:
            sources[f.stem] = source
            continue
        module = ".".join(f.with_suffix("").parts)
        deps, names = scan(source, module)
        require(deps <= groups.keys(), "Missing or out-of-order imports: " + str(deps - groups.keys()))
        if module == "PlanarCycles":
            require(set(added) <= deps, "Missing direct umbrella import")
        reachable[module] = deps.union(*(reachable[d] for d in deps))
        require(not expected.keys() & names.keys(), "Duplicate declaration in " + module)
        groups[module] = names
        expected.update(names)
    require(reachable["PlanarCycles"] == set(modules[:-1]),
            "Incomplete umbrella imports")
    require(expected and sources["Audit"] == audit_text(groups), "Incomplete declaration audit")
    require(hashlib.sha256(sources["Receipt"].encode()).hexdigest() == receipt_sha,
            "Original Theorem B receipt changed")
    by_name = {n: m for m, names in groups.items() for n in names}
    commands = {"Audit": set(expected)}
    for stem in ("Receipt", "ReceiptC"):
        lines = sources[stem].splitlines()
        require(lines and lines.pop(0) == "import PlanarCycles", "Wrong receipt import")
        names = set()
        module = None
        for line in lines:
            if not line:
                continue
            if line.startswith("-- "):
                module = line[3:]
                continue
            match = re.fullmatch(r"#print axioms (\S+)", line)
            require(match, "Unexpected receipt command: " + line)
            name = match[1]
            require(name not in names and expected.get(name) == "theorem" and
                    module == by_name.get(name), "Invalid theorem or module in " + stem + ": " + name)
            names.add(name)
        require(1 <= len(names) <= 16, "Invalid size of " + stem)
        commands[stem] = names
    require(len(targets) == len(set(targets)) and commands["ReceiptC"] == set(targets) and
            all(by_name[n] in added for n in targets) and
            sources["ReceiptC"] == audit_text(groups, targets), "Invalid Theorem C receipt")
    return files, expected, commands, digest.hexdigest()


def inspect_sources():
    return check_library(ROOT, MODULES, ADDED, TARGETS, RECEIPT_SHA)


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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build-to", type=Path,
                      help="Retain a fresh build in a new or empty directory")
    mode.add_argument("--built", type=Path, help="Reuse an existing project object directory")
    parser.add_argument("--replay", action="store_true", help="Also replay the modules with leanchecker")
    parser.add_argument("--wait", type=int, default=0, help="Memory wait limit in seconds per call on Windows")
    parser.add_argument("--shared-windows", action="store_true",
                        help="Also check Windows commit headroom and concurrent Lean processes")
    args = parser.parse_args()
    if args.build_to:
        p = args.build_to
        require(not p.is_symlink() and (not p.exists() or (p.is_dir() and not any(p.iterdir()))),
                "--build-to needs a new or empty object directory")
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
                 nullcontext(args.build_to.resolve()) if args.build_to else
                 tempfile.TemporaryDirectory(prefix=".verify-", dir=ROOT))
    with workspace as folder:
        objects = Path(folder)
        stamp = objects / ".verified-source"
        if args.build_to:
            objects.mkdir(parents=True, exist_ok=True)
            require(not any(objects.iterdir()), "Object directory is not empty")
            stamp.write_text("pending", encoding="ascii")
        if args.built and stamp.exists():
            require(stamp.read_text(encoding="ascii").strip() == before,
                    "Objects belong to a different source digest")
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
    if args.build_to:
        stamp.write_text(before + "\n", encoding="ascii")
    count = sum(kind in ("theorem", "lemma") for kind in expected.values())
    print("PASS", len(expected), "explicit declarations including", count, "theorems")


if __name__ == "__main__":
    main()
