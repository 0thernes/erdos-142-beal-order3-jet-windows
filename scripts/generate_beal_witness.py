#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""
Generate 100% exact rational & integer witness JSON (witness_beal_order3_jets.json) for:
  Beal Order-3 Primes, Logarithmic Frequency Windows, Order-2 Witt Jet Caps,
  and All-Degree Uniform Vandermonde Matroid Duality for Erdos Problem #142.
"""
from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def exact_atanh_ln_bounds(x: Fraction, terms: int = 18) -> tuple[Fraction, Fraction]:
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


def exact_r3_cyclic(m: int) -> tuple[int, list[int]]:
    inv2 = pow(2, -1, m)
    forb = [[set() for _ in range(m)] for _ in range(m)]
    for a in range(m):
        for b in range(a + 1, m):
            forb[a][b] = {(2 * b - a) % m, (2 * a - b) % m, ((a + b) * inv2) % m}
    best: list[int] = []

    def dfs(chosen: list[int], avail: list[int]):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen[:]
        if len(chosen) + len(avail) <= len(best):
            return
        for idx, x in enumerate(avail):
            if len(chosen) + len(avail) - idx <= len(best):
                break
            bad = set()
            for c in chosen:
                a, b = (c, x) if c < x else (x, c)
                bad |= forb[a][b]
            nxt = [y for y in avail[idx + 1:] if y not in bad]
            chosen.append(x)
            dfs(chosen, nxt)
            chosen.pop()

    dfs([0], list(range(1, m)))
    return len(best), best


def gf_rank(mat: list[list[int]], p: int) -> int:
    A = [[x % p for x in row] for row in mat]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] % p != 0:
                piv = i
                break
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


def main() -> None:
    # 1. Beal Fig. 1.1 Logarithmic Circle Frequency Window W(beta, R) = ln(R/beta) - (1 - beta/R)
    windows = []
    for beta, R in [(2, 8), (1, 4), (2, 16), (3, 12), (2, 32), (1, 2)]:
        ratio = Fraction(R, beta)
        ln_lb, ln_ub = exact_atanh_ln_bounds(ratio, terms=18)
        sub = Fraction(1) - Fraction(beta, R)
        w_lb, w_ub = ln_lb - sub, ln_ub - sub
        # Discrete harmonic window H(beta, R) = sum_{n=beta+1}^R (1 - beta/n) / n
        h_disc = sum((Fraction(1) - Fraction(beta, n)) / n for n in range(beta + 1, R + 1))
        lo_e8 = math.floor(w_lb * 10**8)
        hi_e8 = math.ceil(w_ub * 10**8)
        assert Fraction(lo_e8, 10**8) < w_lb and w_ub < Fraction(hi_e8, 10**8)
        windows.append({
            "beta": beta,
            "R": R,
            "ratio": [ratio.numerator, ratio.denominator],
            "sub": [sub.numerator, sub.denominator],
            "W_lb_1e8": [lo_e8, 10**8],
            "W_ub_1e8": [hi_e8, 10**8],
            "H_discrete": [h_disc.numerator, h_disc.denominator],
        })

    # 2. Exact Witt W_2(F_p) = Z/p^2Z vs F_p 3-AP-free cap sets (p = 3, 5, 7)
    witt_caps = {}
    for p in (3, 5, 7):
        rp, wp = exact_r3_cyclic(p)
        rp2, wp2 = exact_r3_cyclic(p * p)
        witt_caps[str(p)] = {
            "p": p,
            "r3_Fp": rp,
            "witness_Fp": wp,
            "r3_W2": rp2,
            "witness_W2": wp2,
            "lower_bound_sq": rp * rp,
            "upper_bound_fibre": p * rp,
            "strict_supermult": rp2 > rp * rp,
        }
    # Check exact r3(F_19) too (compare with |H_3(19)| = 6!)
    r19, w19 = exact_r3_cyclic(19)
    print(f"Exact r_3(Z/19Z) = {r19} {w19} (vs |H_3(19)| = 6!)")

    # 3. Beal / Family 385 Order-3 Primes (p === 1 mod 3, 7 <= p <= 199): Exact Eisenstein & Gauss-Jacobi 3-AP Table
    order3_primes = []
    for p in range(7, 200):
        if not (is_prime(p) and p % 3 == 1):
            continue
        L_val, M_val = None, None
        for M in range(1, p):
            rem = 4 * p - 27 * M * M
            if rem <= 0:
                break
            rt = math.isqrt(rem)
            if rt * rt == rem:
                L_val = rt if rt % 3 == 1 else -rt
                M_val = M
                break
        assert L_val is not None and 4 * p == L_val * L_val + 27 * M_val * M_val and L_val % 3 == 1
        H3 = sorted({pow(x, 3, p) for x in range(1, p)})
        hset = set(H3)
        two_in = 2 in hset
        assert two_in == (M_val % 2 == 0), f"Gauss cubic reciprocity check failed at p={p}!"
        ap3 = sum(1 for x in H3 for y in H3 if x != y and (2 * y - x) % p in hset)
        per_y = ap3 // len(H3)
        if two_in:
            assert per_y == (p - 17 + L_val) // 9
            sgn_M = 0
        else:
            cand_plus = (2 * p - 22 - L_val + 9 * M_val) // 18
            cand_minus = (2 * p - 22 - L_val - 9 * M_val) // 18
            if per_y == cand_plus:
                sgn_M = +1
            elif per_y == cand_minus:
                sgn_M = -1
            else:
                raise AssertionError(f"Cyclotomic mismatch at p={p}!")
        # Also verify explicit Eisenstein factor pi = a + b*omega with a^2 - a*b + b^2 = p!
        # Since 4p = L^2 + 27 M^2, a = (L + 3M)/2, b = 3M (or (L - 3M)/2, -3M) has a^2 - ab + b^2 = p!
        assert (L_val + 3 * M_val) % 2 == 0
        ea = (L_val + 3 * M_val) // 2
        eb = 3 * M_val
        assert ea * ea - ea * eb + eb * eb == p
        order3_primes.append({
            "p": p,
            "L": L_val,
            "M": M_val,
            "eisenstein_a": ea,
            "eisenstein_b": eb,
            "two_in_H3": two_in,
            "H3_size": len(H3),
            "ordered_3aps": ap3,
            "N3_per_y": per_y,
            "sgn_M": sgn_M,
            "is_3ap_free": ap3 == 0,
        })

    # 4. All-Degree Uniform Vandermonde k-AP Matroid U_{D+1, k} & Cut-Rank Duality over F_p (p >= k)
    matroid_checks = []
    for p, k, D in [(5, 5, 1), (5, 5, 2), (7, 6, 1), (7, 6, 2), (7, 6, 3), (7, 7, 2), (7, 7, 3), (11, 8, 2), (11, 8, 4)]:
        # Generator matrix G of C_{k,D}(F_p) = Vandermonde [i^j] (0<=j<=D, 0<=i<k), shape (D+1) x k
        G = [[pow(i, j, p) for i in range(k)] for j in range(D + 1)]
        cuts_checked = 0
        for r in range(k + 1):
            for S in itertools.combinations(range(k), r):
                Sc = [i for i in range(k) if i not in S]
                rank_S = gf_rank([[G[j][i] for i in S] for j in range(D + 1)], p) if S else 0
                rank_Sc = gf_rank([[G[j][i] for i in Sc] for j in range(D + 1)], p) if Sc else 0
                # Exact cut rank exponent = rank(G_S) + rank(G_Sc) - (D + 1)!
                cut_exp = rank_S + rank_Sc - (D + 1)
                expected = min(len(S), k - len(S), D + 1, k - D - 1)
                assert cut_exp == expected, f"Cut-rank mismatch at p={p},k={k},D={D},S={S}"
                cuts_checked += 1
        matroid_checks.append({
            "p": p,
            "k": k,
            "D": D,
            "dual_D": k - D - 2,
            "cuts_verified": cuts_checked,
            "max_cut_exp": min(D + 1, k - D - 1, k // 2),
        })

    witness = {
        "schema_version": "1.0",
        "title": "Beal Order-3 Primes, Logarithmic Frequency Windows, Order-2 Witt Jet Caps, and All-Degree Vandermonde Matroid Duality for Erdos Problem #142",
        "author": "Alexander Stephen Donahue",
        "orcid": "0009-0006-8168-9648",
        "log_circle_windows": windows,
        "witt_w2_caps": witt_caps,
        "r3_F19_exact": {"r3": r19, "witness": w19, "H3_19_size": 6},
        "order3_primes_table": order3_primes,
        "vandermonde_matroid_cuts": matroid_checks,
    }
    out_path = ROOT / "witness_beal_order3_jets.json"
    out_path.write_text(json.dumps(witness, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes) — {len(order3_primes)} order-3 primes, {sum(m['cuts_verified'] for m in matroid_checks)} matroid cuts!")


if __name__ == "__main__":
    main()
