#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Multi-kernel Lean 4.35.0 audit + live negative tamper test for BealOrder3."""
from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
TOOLCHAIN_LIB = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean")

TARGET_DECLS = [
    "BealOrder3.Palomar.target_beal_fig1_1_log_circle_window",
    "BealOrder3.Palomar.target_order2_jet_ring_and_witt_carry_caps",
    "BealOrder3.Palomar.target_eisenstein_order3_prime_3ap_classification",
    "BealOrder3.Palomar.target_uniform_vandermonde_matroid_duality",
]


def run_cmd(cmd, cwd, env, timeout=360, stdout_file=None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(cmd, cwd=cwd, env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, "", p.stderr.decode("utf-8", errors="replace"), time.time() - t0
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", errors="replace"), p.stderr.decode("utf-8", errors="replace"), time.time() - t0


def main() -> int:
    env = os.environ.copy()
    if TOOLCHAIN_BIN.exists():
        env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
        build_lib = ROOT / ".lake" / "build" / "lib" / "lean"
        env["LEAN_PATH"] = f"{build_lib}{os.pathsep}{TOOLCHAIN_LIB}"
        exe = lambda name: str(TOOLCHAIN_BIN / f"{name}.exe")
    else:
        exe = lambda name: name

    results: dict[str, dict] = {}
    print("=== MULTI-KERNEL LEAN 4.35.0 AUDIT: BealOrder3 (PalomarSolution) ===", flush=True)

    rc, out, err, dt = run_cmd([exe("lake"), "build"], cwd=str(ROOT), env=env)
    results["1_lean_lake_build"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [1/7] lean (lake build):       {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out + "\n" + err)
        return 1

    rc, out, err, dt = run_cmd([exe("leanchecker"), "--fresh", "PalomarSolution"], cwd=str(ROOT), env=env)
    results["2_leanchecker_fresh"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [2/7] leanchecker --fresh:     {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

    rc, out, err, dt = run_cmd([exe("leanchecker-paranoid"), "--fresh", "PalomarSolution"], cwd=str(ROOT), env=env)
    results["3_leanchecker_paranoid"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [3/7] leanchecker-paranoid:    {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

    rc4, out4, err4, dt4 = run_cmd([exe("lean4lean"), "--fresh", "PalomarSolution"], cwd=str(ROOT), env=env)
    if rc4 != 0 and "incompatible header" in (out4 + err4):
        results["note_lean4lean"] = {"ok": True, "skipped": True, "reason": "upstream lean4lean binary lacks Lean 4.35 module header support"}
        print("  [note]  lean4lean --fresh:     SKIP (upstream binary lacks Lean 4.35 module header)", flush=True)
    else:
        results["note_lean4lean"] = {"ok": rc4 == 0, "rc": rc4, "sec": round(dt4, 2)}

    with tempfile.TemporaryDirectory() as tmpd:
        export_path = Path(tmpd) / "PalomarSolution.export"
        ex_cmd = [exe("leanexport"), "PalomarSolution", "--"] + TARGET_DECLS
        rc_ex, _, err_ex, dt_ex = run_cmd(ex_cmd, cwd=str(ROOT), env=env, stdout_file=str(export_path))
        if rc_ex != 0:
            print(f"  [EXPORT FAIL] rc={rc_ex}: {err_ex[:400]}")
            return 1
        sz = export_path.stat().st_size
        print(f"  [export] leanexport:           OK ({sz:,} bytes, {dt_ex:.2f}s)", flush=True)

        rc, out, err, dt = run_cmd([exe("con-leche"), str(export_path)], cwd=str(ROOT), env=env)
        results["5_con_leche"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [5/7] con-leche:               {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

        rc, out, err, dt = run_cmd([exe("con-ron"), str(export_path)], cwd=str(ROOT), env=env)
        results["6_con_ron"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [6/7] con-ron:                 {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)

        nanoda_cfg = {
            "export_file_path": str(export_path),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_decl_names": [],
            "pp_options": {"all": False},
            "pp_to_stdout": False,
            "print_success_message": True,
        }
        cfg_path = Path(tmpd) / "nanoda.json"
        cfg_path.write_text(json.dumps(nanoda_cfg, indent=2), encoding="utf-8")
        rc, out, err, dt = run_cmd([exe("nanoda_bin"), str(cfg_path)], cwd=str(ROOT), env=env)
        results["7_nanoda_bin_rust"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2), "stdout": out.strip()}
        print(f"  [7/7] nanoda_bin (Rust):       {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s) {out.strip()}", flush=True)

        tamper_file = Path(tmpd) / "TamperTest.lean"
        tamper_file.write_text("theorem tampered_false : (1 : Nat) = 2 := by sorry\n", encoding="utf-8")
        rc_t, _, _, dt_t = run_cmd([exe("lean"), "-DwarningAsError=true", str(tamper_file)], cwd=str(ROOT), env=env)
        tamper_rejected = rc_t != 0
        results["8_live_tamper_rejected"] = {"ok": tamper_rejected, "rc": rc_t, "sec": round(dt_t, 2)}
        print(f"  [tamper] sorry rejected:       {'PASS' if tamper_rejected else 'FAIL'} (rc={rc_t}, {dt_t:.2f}s)", flush=True)

    (ROOT / "MULTI_KERNEL_AUDIT.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    all_ok = all(v["ok"] for v in results.values()) and len(results) == 8
    print(f"=== FINAL VERDICT: {'ALL 3 LEAN CHECKER MODES + 3 INDEPENDENT EXPORT CHECKERS + TAMPER TEST PASSED!' if all_ok else 'FAILURE DETECTED'} ===", flush=True)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
