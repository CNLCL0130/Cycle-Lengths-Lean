"""Resolve the paths set by lake env before the driver changes directory."""
import os
from pathlib import Path
import sys


def resolve_paths(env):
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
        if env.get(var):
            env[var] = os.pathsep.join(os.path.abspath(p) for p in env[var].split(os.pathsep) if p)


if __name__ == "__main__":
    driver = Path(sys.argv[1]).resolve(strict=True)
    resolve_paths(os.environ)
    os.execv(sys.executable, [sys.executable, "-u", str(driver)])
