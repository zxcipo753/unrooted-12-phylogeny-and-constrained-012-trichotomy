"""Unified standalone verification runner for all four exact check suites."""

import ast
import hashlib
import json
import os
import pathlib
import subprocess
import sys


MODULES = (
    ("core", "verify_core.py"),
    ("unrooted_linear", "verify_unrooted_linear.py"),
    ("onesided_and_obstructions", "verify_onesided_and_obstructions.py"),
    ("mixed_atlas", "verify_mixed_atlas.py"),
)


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def audit_source(path):
    text = path.read_text(encoding="utf-8")
    nodes = list(ast.walk(ast.parse(text, filename=path.name)))
    bad_calls = sum(
        isinstance(node, ast.Call)
        and (
            getattr(node.func, "id", "") in ("eval", "exec", "compile", "__import__")
            or getattr(node.func, "attr", "") in ("eval", "exec", "compile", "__import__")
        )
        for node in nodes
    )
    ast_counts = [
        bad_calls,
        sum(isinstance(node, ast.Pass) for node in nodes),
        sum(isinstance(node, ast.Assert) for node in nodes),
        sum(isinstance(node, ast.ExceptHandler) for node in nodes),
    ]
    numeric_counts = [
        sum(isinstance(node, ast.Constant) and type(node.value) is float for node in nodes),
        sum(
            isinstance(node, ast.Call)
            and (getattr(node.func, "id", "") == "float" or getattr(node.func, "attr", "") == "float")
            for node in nodes
        ),
        sum(isinstance(node, ast.Div) for node in nodes),
    ]
    check(ast_counts == [0, 0, 0, 0], (path.name, "AST", ast_counts))
    check(numeric_counts == [0, 0, 0], (path.name, "numeric", numeric_counts))
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    return ast_counts, numeric_counts, digest


def run_module(script_path):
    cmd = [sys.executable]
    if sys.flags.optimize:
        cmd.append("-" + ("O" * sys.flags.optimize))
    cmd.extend(["-W", "error", "-I", "-B", str(script_path)])
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = "1"
    proc = subprocess.run(
        cmd,
        cwd=str(script_path.parent),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    check(proc.returncode == 0, (script_path.name, "rc", proc.returncode, proc.stderr.decode("utf-8", "replace")))
    check(proc.stderr == b"", (script_path.name, "stderr", proc.stderr.decode("utf-8", "replace")))
    stdout_bytes = proc.stdout
    payload = json.loads(stdout_bytes.decode("utf-8"))
    check(payload.get("status") == "PASS", (script_path.name, "status", payload.get("status")))
    check(payload.get("ast") == [0, 0, 0, 0], (script_path.name, "module_ast", payload.get("ast")))
    stdout_sha = hashlib.sha256(stdout_bytes).hexdigest()
    return payload, stdout_sha


def main():
    here = pathlib.Path(__file__).resolve().parent
    self_path = pathlib.Path(__file__).resolve()
    self_ast, self_num, self_sha = audit_source(self_path)
    source_sha = {self_path.name: self_sha}
    ast_table = {self_path.name: self_ast}
    numeric_table = {self_path.name: self_num}
    stdout_sha = {}
    results = {}
    for key, filename in MODULES:
        path = here.joinpath(filename)
        mod_ast, mod_num, mod_sha = audit_source(path)
        source_sha[filename] = mod_sha
        ast_table[filename] = mod_ast
        numeric_table[filename] = mod_num
        payload, out_sha = run_module(path)
        stdout_sha[key] = out_sha
        results[key] = payload
    output = {
        "ast": self_ast,
        "ast_by_file": ast_table,
        "numeric_ast_by_file": numeric_table,
        "source_sha256": source_sha,
        "module_stdout_sha256": stdout_sha,
        "modules": results,
        "status": "PASS",
    }
    print(json.dumps(output, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
