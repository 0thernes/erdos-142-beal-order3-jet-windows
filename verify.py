#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Primary zero-float pure-stdlib Python Fraction verifier for:
  Beal Order-3 Primes, Logarithmic Frequency Windows, Order-2 Witt Jet Caps,
  and All-Degree Vandermonde Matroid Duality (Erdos Problem #142).
"""
from __future__ import annotations

import argparse
import copy
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def F(p: list[int]) -> Fraction:
    return Fraction(int(p[0]), int(p[1]))


def exact_atanh_ln(x: Fraction, terms: int = 18) -> tuple[Fraction, Fraction]:
    assert x >= 1
    e = 0
    m = x
    while m >= 2:
        m = m / 2
        e += 1

    def ln_unit(v: Fraction) -> tuple[Fraction, Fraction]:
        t = (v - 1) / (v + 1)
        t2 = t * t
        s = Fraction(0)
        p = t
        for j in range(terms):
            s += p / (2 * j + 1)
            p *= t2
        lb = 2 * s
        rem = 2 * p / ((2 * terms + 1) * (1 - t2))
        return lb, lb + rem

    l2_lb, l2_ub = ln_unit(Fraction(2))
    lm_lb, lm_ub = ln_unit(m)
    return e * l2_lb + lm_lb, e * l2_ub + lm_ub


def is_3ap_free_mod(A: list[int], m: int) -> bool:
    s = set(A)
    if len(s) != len(A) or any(x < 0 or x >= m for x in A):
        return False
    for x in A:
        for y in A:
            if x != y and (2 * y - x) % m in s:
                return False
    return True


def exact_max_3ap_free(m: int) -> int:
    inv2 = pow(2, -1, m)
    forb = [[{(2 * b - a) % m, (2 * a - b) % m, ((a + b) * inv2) % m} for b in range(m)] for a in range(m)]
    best = 0

    def dfs(chosen: list[int], avail: list[int]):
        nonlocal best
        if len(chosen) > best:
            best = len(chosen)
        if len(chosen) + len(avail) <= best:
            return
        for idx, x in enumerate(avail):
            if len(chosen) + len(avail) - idx <= best:
                break
            bad = set()
            for c in chosen:
                bad |= forb[c][x]
            dfs(chosen + [x], [y for y in avail[idx + 1:] if y not in bad])

    dfs([0], list(range(1, m)))
    return best


def verify_windows(wins: list[dict]) -> int:
    assert len(wins) >= 6
    for w in wins:
        beta, R = w["beta"], w["R"]
        assert 0 < beta < R
        ratio = Fraction(R, beta)
        assert ratio == F(w["ratio"])
        sub = Fraction(1) - Fraction(beta, R)
        assert sub == F(w["sub"])
        ln_lb, ln_ub = exact_atanh_ln(ratio, terms=18)
        w_lb, w_ub = ln_lb - sub, ln_ub - sub
        assert F(w["W_lb_1e8"]) < w_lb and w_ub < F(w["W_ub_1e8"])
        # Scale invariance check: W(3*beta, 3*R) == W(beta, R)
        assert Fraction(3 * R, 3 * beta) == ratio
        h_disc = sum((Fraction(1) - Fraction(beta, n)) / n for n in range(beta + 1, R + 1))
        assert h_disc == F(w["H_discrete"])
    # Check Beal Fig. 1.1 canonical W(2, 8) = ln(4) - 3/4 in (0.63629436, 0.63629437)
    w28 = next(w for w in wins if w["beta"] == 2 and w["R"] == 8)
    assert F(w28["W_lb_1e8"]) == Fraction(63629436, 10**8)
    assert F(w28["W_ub_1e8"]) == Fraction(63629437, 10**8)
    return len(wins)


def verify_witt_caps(caps: dict) -> int:
    for p_str in ("3", "5", "7"):
        c = caps[p_str]
        p = c["p"]
        assert is_3ap_free_mod(c["witness_Fp"], p) and len(c["witness_Fp"]) == c["r3_Fp"]
        assert is_3ap_free_mod(c["witness_W2"], p * p) and len(c["witness_W2"]) == c["r3_W2"]
        assert exact_max_3ap_free(p) == c["r3_Fp"]
        assert exact_max_3ap_free(p * p) == c["r3_W2"]
        assert c["r3_Fp"] ** 2 <= c["r3_W2"] <= p * c["r3_Fp"]
        assert c["strict_supermult"] == (c["r3_W2"] > c["r3_Fp"] ** 2)
    assert caps["3"]["r3_W2"] == 4
    assert caps["5"]["r3_W2"] == 7 > 4
    assert caps["7"]["r3_W2"] == 10 > 9
    return 3


def verify_order3_primes(table: list[dict], r19_rec: dict) -> int:
    assert len(table) == 21
    free_primes = []
    for row in table:
        p, L, M = row["p"], row["L"], row["M"]
        assert p % 3 == 1 and 4 * p == L * L + 27 * M * M and L % 3 == 1 and M > 0
        ea, eb = row["eisenstein_a"], row["eisenstein_b"]
        assert ea * ea - ea * eb + eb * eb == p
        H3 = sorted({pow(x, 3, p) for x in range(1, p)})
        hset = set(H3)
        assert len(H3) == row["H3_size"] == (p - 1) // 3
        two_in = 2 in hset
        assert two_in == row["two_in_H3"] == (M % 2 == 0)
        ap3 = sum(1 for x in H3 for y in H3 if x != y and (2 * y - x) % p in hset)
        assert ap3 == row["ordered_3aps"]
        per_y = ap3 // len(H3)
        assert per_y == row["N3_per_y"]
        if two_in:
            assert per_y == (p - 17 + L) // 9
        else:
            assert per_y == (2 * p - 22 - L + row["sgn_M"] * 9 * M) // 18
        if ap3 == 0:
            free_primes.append(p)
        # Sum-of-squares Cauchy-Schwarz bound for p >= 20
        assert 4 * (L * L + 27 * M * M) - (abs(L) + 9 * M) ** 2 == 3 * (abs(L) - 3 * M) ** 2 >= 0
        if p >= 20:
            assert per_y > 0
    assert free_primes == [7, 13, 19]
    assert exact_max_3ap_free(19) == r19_rec["r3"] == 6 == r19_rec["H3_19_size"]
    return len(table)


def gf_rank(mat: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in mat]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(v * inv) % p for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        r += 1
    return r


def verify_matroid_cuts(cuts: list[dict]) -> int:
    total = 0
    for rec in cuts:
        p, k, D = rec["p"], rec["k"], rec["D"]
        G = [[pow(i, j, p) for i in range(k)] for j in range(D + 1)]
        cnt = 0
        for r in range(k + 1):
            for S in itertools.combinations(range(k), r):
                Sc = [i for i in range(k) if i not in S]
                rS = gf_rank([[G[j][i] for i in S] for j in range(D + 1)], p) if S else 0
                rSc = gf_rank([[G[j][i] for i in Sc] for j in range(D + 1)], p) if Sc else 0
                assert rS + rSc - (D + 1) == min(len(S), k - len(S), D + 1, k - D - 1)
                cnt += 1
        assert cnt == rec["cuts_verified"] == (1 << k)
        total += cnt
    return total


def verify_all(w: dict) -> dict:
    t0 = time.time()
    n_win = verify_windows(w["log_circle_windows"])
    n_witt = verify_witt_caps(w["witt_w2_caps"])
    n_o3 = verify_order3_primes(w["order3_primes_table"], w["r3_F19_exact"])
    n_cuts = verify_matroid_cuts(w["vandermonde_matroid_cuts"])
    return {
        "windows": n_win,
        "witt_w2_primes": n_witt,
        "order3_primes": n_o3,
        "matroid_cuts": n_cuts,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def run_controls(w: dict) -> int:
    bads = []
    w1 = copy.deepcopy(w); w1["log_circle_windows"][0]["W_ub_1e8"] = [63629436, 10**8]
    bads.append(("C1_over_tight_W28_window", w1))

    w2 = copy.deepcopy(w); w2["witt_w2_caps"]["5"]["witness_W2"] = [0, 1, 2, 4, 9, 10, 12]
    bads.append(("C2_3ap_injected_Z25", w2))

    w3 = copy.deepcopy(w); w3["witt_w2_caps"]["5"]["r3_W2"] = 8
    bads.append(("C3_inflated_r3_Z25", w3))

    w4 = copy.deepcopy(w); w4["order3_primes_table"][3]["N3_per_y"] = 0
    bads.append(("C4_false_3ap_free_p31", w4))

    w5 = copy.deepcopy(w); w5["order3_primes_table"][0]["eisenstein_a"] += 1
    bads.append(("C5_broken_eisenstein_norm", w5))

    w6 = copy.deepcopy(w); w6["vandermonde_matroid_cuts"][0]["cuts_verified"] += 1
    bads.append(("C6_tampered_matroid_cut_count", w6))

    rej = 0
    for name, bw in bads:
        try:
            verify_all(bw)
            raise RuntimeError(f"Control falsely accepted: {name}")
        except AssertionError:
            rej += 1
            print(f"  [CONTROL REJECTED] {name}: PASS", flush=True)
    return rej


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--controls", action="store_true")
    args = ap.parse_args()
    w = json.loads((ROOT / "witness_beal_order3_jets.json").read_text(encoding="utf-8"))
    stats = verify_all(w)
    print(f"PRIMARY ZERO-FLOAT VERIFIER PASS: {json.dumps(stats)}", flush=True)
    if args.controls:
        rej = run_controls(w)
        assert rej == 6
        print(f"NEGATIVE CONTROLS: {rej}/6 REJECTED (100% PASS)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
