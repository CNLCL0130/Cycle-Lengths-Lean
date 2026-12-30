"""Check the published sources and reproduce the archived Lean verification."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS = ROOT / ".verification"
TOOLS = {
    "Acceptance.lean": "scripts/Verify.lean",
    "ReplayCheck.lean": "scripts/ReplayCheck.lean",
    "Statements.lean": "scripts/Statements.lean",
    "Audit.lean": "scripts/Audit.lean",
    "coverage_index.py": "scripts/coverage_index.py",
    "verify.py": "scripts/check_proofs.py",
}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def hashes(path, mapping):
    count = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        file = ROOT / mapping.get(name, name)
        require(file.resolve().is_relative_to(ROOT) and file.is_file(), f"Missing {name}")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"Digest mismatch for {name}")
        count += 1
    return count


def sources():
    count = hashes(ROOT / "SHA256SUMS", {})
    original = hashes(ROOT / "verification/original.sha256", TOOLS)
    require(original == 365, "Incomplete verification archive")
    files = set((ROOT / "CycleLengths").glob("*.lean"))
    require(len(files) == 349, "Expected 349 proof modules")
    seen = set()

    def visit(path):
        if path in seen:
            return
        seen.add(path)
        text = path.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        bad = r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|partial)\b"
        require(not re.search(bad, code), f"Forbidden token in {path.name}")
        for name in re.findall(r"^import (\S+)", code, flags=re.M):
            if name.startswith("Mathlib."):
                continue
            require(name.startswith("CycleLengths."), f"Unexpected import {name}")
            visit(ROOT / (name.replace(".", "/") + ".lean"))

    entry = ROOT / "CycleLengths.lean"
    visit(entry)
    require(seen == files | {entry}, "Some modules are unreachable")
    print(f"PASS {count} published hashes and {original} original archive hashes", flush=True)
    print("PASS 349 proof modules and root import coverage", flush=True)


def full():
    ARTIFACTS.mkdir(exist_ok=True)
    status = {"result": "failed", "toolchain": (ROOT / "lean-toolchain").read_text().strip()}
    try:
        with tempfile.TemporaryDirectory(prefix="cycle-lengths-") as tmp:
            work = Path(tmp)
            shutil.copytree(ROOT / "CycleLengths", work / "CycleLengths")
            shutil.copy2(ROOT / "CycleLengths.lean", work)
            for name, path in TOOLS.items():
                shutil.copy2(ROOT / path, work / name)
            # The archived driver creates a fresh .verify tree in this directory.
            env = dict(os.environ, PYTHONUTF8="1")
            with (ARTIFACTS / "verification.log").open("w", encoding="utf-8") as log:
                proc = subprocess.Popen(
                    ["lake", "env", sys.executable, "scripts/lake_env.py", str(work / "verify.py")],
                    cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    encoding="utf-8", env=env)
                for line in proc.stdout:
                    print(line, end="", flush=True)
                    log.write(line)
                result = proc.wait()
            if (work / "verification").exists():
                shutil.copytree(work / "verification", ARTIFACTS, dirs_exist_ok=True)
            require(result == 0, f"Lean verification exited with status {result}")
            require((work / "Audit.lean").read_bytes() == (ROOT / TOOLS["Audit.lean"]).read_bytes(),
                    "Audit list differs from the archived list")
            log = (ARTIFACTS / "verification.log").read_text(encoding="utf-8")
            for marker in ["Axiom audit passed for 2851 declarations.",
                           "Expanded cycle predicate and specified-edge type checks passed.",
                           "Kernel replay passed for"]:
                require(marker in log, f"Missing verification result {marker}")
            status.update(result="passed", modules=349, audited_declarations=2851)
    finally:
        status["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (ARTIFACTS / "verification-status.json").write_text(
            json.dumps(status, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    sources()
    if not args.source_only:
        full()
