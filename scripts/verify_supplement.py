"""Run independent extensions, forest and one-sided tests in fresh interpreters."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys

JOBS = (
    "check_extensions", "adversarial", "linear_directed", "test_linear",
    "check_forests", "forest_solver", "check_caps", "audit_index",
)


def main():
    here = Path(__file__).resolve().parent
    results = {}
    flags = ["-W", "error", "-I", "-B"]
    if sys.flags.optimize:
        flags.insert(0, "-" + "O" * sys.flags.optimize)
    for name in JOBS:
        src = here / (name + ".py")
        proc = subprocess.run([sys.executable, *flags, str(src)], cwd=here,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
        if proc.stderr or not proc.stdout:
            raise RuntimeError((name, proc.stderr.decode()))
        results[name] = {
            "sha256": hashlib.sha256(src.read_bytes()).hexdigest(),
            "output": proc.stdout.decode("utf-8").splitlines(),
        }
    print(json.dumps({"status": "PASS", "checks": results}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
