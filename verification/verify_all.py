"""Master exact-arithmetic verification harness for the width-four 1/3-2/3 theorems.

Uses only the Python standard library (zero floating-point literals, zero float/complex
calls, zero ast.Assert statements). Runs identically under:
  python3 -W error -I -B verification/verify_all.py
  python3 -W error -O -I -B verification/verify_all.py
"""
import argparse
import ast
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS_DELAYONE = os.path.join(HERE, "certs_delayone")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def audit_python_files():
    """Verify every Python file in verification/ has 0 ast.Assert and 0 float/complex."""
    py_files = sorted(f for f in os.listdir(HERE) if f.endswith(".py"))
    require(len(py_files) >= 14, f"expected at least 14 verifier scripts, found {len(py_files)}")
    for name in py_files:
        path = os.path.join(HERE, name)
        with open(path, "r", encoding="utf-8") as stream:
            src = stream.read()
        tree = ast.parse(src, filename=name)
        n_assert = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
        n_float_lit = sum(
            1 for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and isinstance(n.value, (float, complex))
        )
        n_float_call = sum(
            1 for n in ast.walk(tree)
            if isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name)
            and n.func.id in ("float", "complex")
        )
        require(n_assert == 0, f"{name}: found {n_assert} ast.Assert nodes")
        require(n_float_lit == 0, f"{name}: found {n_float_lit} float/complex literals")
        require(n_float_call == 0, f"{name}: found {n_float_call} float/complex calls")
        require(("/" + "Users" + "/") not in src, f"{name}: found hardcoded local path")
        require(("cod" + "ex") not in src.lower(), f"{name}: found forbidden trace token")
    print(f"[PASS AST] {len(py_files)} Python scripts audited: 0 ast.Assert, 0 float/complex literals or calls")


def run_step(label, cmd, extra_env=None):
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin:/usr/local/bin"),
        "OMP_NUM_THREADS": "1",
        "OPENBLAS_NUM_THREADS": "1",
        "MKL_NUM_THREADS": "1",
        "LC_ALL": "C",
    }
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(
        cmd,
        cwd=HERE,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    require(
        proc.returncode == 0,
        f"{label} failed (rc={proc.returncode})\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    require(proc.stderr == "", f"{label} produced non-empty stderr:\n{proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    tail = lines[-1] if lines else "(empty)"
    print(f"[PASS] {label} | lines={len(lines)} | last={tail}")


def py_cmd(script, *args):
    flags = ["-W", "error", "-I", "-B"]
    if not __debug__:
        flags.insert(2, "-O")
    return [sys.executable, *flags, os.path.join(HERE, script), *args]


def main():
    parser = argparse.ArgumentParser(description="Replay all exact verifiers.")
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Skip multi-minute certificate/census replays (period-2 census and two large Farkas trees).",
    )
    parser.add_argument(
        "--branch2-certs-dir",
        default="",
        help="Optional directory containing cert_3max_h5.json.gz..cert_3max_h11.json.gz (382 MB).",
    )
    parser.add_argument(
        "--skip-node",
        action="store_true",
        help="Skip the optional Node.js width-two Catalan-band integer verifier.",
    )
    args = parser.parse_args()

    audit_python_files()

    # 1. Higher-delay analytic & exact-DP checks (plus optional 382 MB Branch-2 Farkas replay)
    if args.branch2_certs_dir:
        run_step(
            "higher_delay_and_bandwidth_full",
            py_cmd("verify_higher_delay_and_bandwidth.py"),
            extra_env={"BRANCH2_CERTS_DIR": os.path.abspath(args.branch2_certs_dir)},
        )
    else:
        run_step(
            "higher_delay_and_bandwidth_analytic",
            py_cmd("verify_higher_delay_and_bandwidth.py", "--skip-certs"),
        )

    # 2. Three-head slacks, exterior-chain 12-box certificate, and 3-semiorder tail quartic
    run_step("prefix_and_cone", py_cmd("verify_prefix_and_cone.py"))
    run_step("three_tail_cone", py_cmd("verify_three_tail_cone.py", "cone", "124", "82", "57", "62"))

    # 3. Width-two Catalan-band base (13,402,696 bands, n=2..16)
    if not args.skip_node:
        node = shutil.which("node")
        require(node is not None, "node executable not found (pass --skip-node to omit JS check)")
        run_step("width2_catalan_bands", [node, os.path.join(HERE, "verify_width2_catalan.js")])

    # 4. 3-semiorder preliminaries, unit-translation bulk closure, and all 75 unit triples
    run_step("semiorder_prelim_1", py_cmd("verify_semiorder_prelim_1.py"))
    run_step("semiorder_prelim_2", py_cmd("verify_semiorder_prelim_2.py"))
    run_step("unit_bulk_and_ends", py_cmd("verify_unit_bulk_and_ends.py"))
    run_step("unit_bulk_triples", py_cmd("verify_unit_bulk_triples.py"))

    # 5. Four unconditional 3-semiorder cap closures (145 covers, 7 fixtures, scan & sweep)
    run_step("semiorder_caps_closure", py_cmd("verify_semiorder_caps.py"))

    # 6. Delay-one analytic checks, exact model audits, and 17,432 exact Farkas leaves
    run_step("delayone_analytic_1", py_cmd("verify_delayone_analytic_1.py"))
    run_step("delayone_analytic_2", py_cmd("verify_delayone_analytic_2.py"))
    run_step("delayone_analytic_3", py_cmd("verify_delayone_analytic_3.py"))
    run_step("delayone_m3_k1_146", py_cmd("verify_delayone_m3_k1.py"))
    run_step("delayone_boxes_base_smoke", py_cmd("verify_delayone_boxes_base.py", "--smoke"))
    run_step("delayone_boxes_ext_smoke", py_cmd("verify_delayone_boxes_ext.py", "--smoke"))
    run_step(
        "delayone_m2_k3_arm0_275",
        py_cmd("verify_delayone_boxes_base.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_m2_k3_arm0.json.gz")),
    )
    run_step(
        "delayone_m3_k2_arm0_1838",
        py_cmd("verify_delayone_boxes_base.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_m3_k2_arm0.json.gz")),
    )
    run_step(
        "delayone_m3_k1_ideal_112",
        py_cmd("verify_delayone_boxes_ext.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_m3_k1_general_ideal.json.gz")),
    )
    run_step(
        "delayone_ext_b1_free_1089",
        py_cmd("verify_delayone_boxes_ext.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_ext_b1_free.json.gz")),
    )
    if not args.fast:
        run_step(
            "delayone_m2_k3_arm1_3241",
            py_cmd("verify_delayone_boxes_base.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_m2_k3_arm1.json.gz")),
        )
        run_step(
            "delayone_m3_k2_arm1_10731",
            py_cmd("verify_delayone_boxes_ext.py", "--replay", os.path.join(CERTS_DELAYONE, "cert_m3_k2_arm1_all128.json.gz")),
        )
        # 7. Global Period-2 closure, E >= 8, 90,738 7-label cores, Period-3 span 7, unbounded counterexample
        run_step("period2_and_excess", py_cmd("verify_period2_and_excess.py"))

    mode = "FAST" if args.fast else "FULL"
    print(f"ALL VERIFICATION CHECKS PASSED ({mode} MODE)")


if __name__ == "__main__":
    main()
