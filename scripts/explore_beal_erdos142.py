#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Fast exact computation for Beal / Family 385 + [AT] App. A -> Erdos #142 Package 2."""
import itertools
import math
from fractions import Fraction


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def exact_r3_cyclic(m: int) -> tuple[int, list[int]]:
    """Exact branch-and-bound for max 3-AP-free subset of Z/mZ (solutions of x + z = 2y mod m with x != z)."""
    # Precompute forbidden triples (only need to check when adding element x against already chosen elements)
    best = []
    # For odd m, 2 is invertible mod m, so any 2 distinct elements (a, b) forbid 3 third elements:
    #   2b - a, 2a - b, and (a + b) * inv2 mod m!
    inv2 = pow(2, -1, m) if m % 2 == 1 else None
    forb = [[set() for _ in range(m)] for _ in range(m)]
    for a in range(m):
        for b in range(a + 1, m):
            s = {(2 * b - a) % m, (2 * a - b) % m}
            if inv2 is not None:
                s.add(((a + b) * inv2) % m)
            else:
                if (a + b) % 2 == 0:
                    s.add(((a + b) // 2) % m)
                    s.add((((a + b) // 2) + m // 2) % m)
            forb[a][b] = s

    # By translation symmetry, fix 0 in A!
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

    # For odd m with prime power p^e, can also fix 0 in A (wlog).
    dfs([0], list(range(1, m)))
    return len(best), best


print("=== 1. EXACT WITT W_2(F_p) = Z/p^2Z vs F_p 3-AP-FREE CAP SETS ===")
for p in (3, 5, 7):
    r_p, wit_p = exact_r3_cyclic(p)
    r_p2, wit_p2 = exact_r3_cyclic(p * p)
    print(f"  p={p}: r_3(Z/{p}Z) = {r_p} {wit_p} | r_3(Z/{p*p}Z) = {r_p2} {wit_p2} | r_p^2={r_p**2}, p*r_p={p*r_p}")

# Check r_3((Z/9Z)^2): can we beat 4^2 = 16?! (Note: r_3(F_3^2) = 4, so r_3(F_3^2)^2 = 16, 9 * 4 = 36!)
print("\n=== 2. CHECKING r_3((Z/9Z)^2) STRICT SUPERMULTIPLICATIVITY OVER r_3(Z/9Z)^2 = 16 ===")
# Test lifted Behrend-like / greedy construction in (Z/9Z)^2 (81 elements)!
pts = [(x, y) for x in range(9) for y in range(9)]
inv2_9 = 5  # 2*5 = 10 === 1 mod 9
def is_3ap_free_z9_2(S):
    sset = set(S)
    for i in range(len(S)):
        x1, y1 = S[i]
        for j in range(i + 1, len(S)):
            x2, y2 = S[j]
            if ((2 * x2 - x1) % 9, (2 * y2 - y1) % 9) in sset:
                return False
            if ((2 * x1 - x2) % 9, (2 * y1 - y2) % 9) in sset:
                return False
            if (((x1 + x2) * 5) % 9, ((y1 + y2) * 5) % 9) in sset:
                return False
    return True

# Wait: in (Z/9Z)^2, can we take a cap of size > 16?
# Try product of {0,1,3,4}^2 -> size 16. Now try randomized greedy + swap search!
import random
rng = random.Random(2026)
best_z9_2 = []
for trial in range(400):
    order = pts[:]
    rng.shuffle(order)
    cur = []
    bad = set()
    for pt in order:
        if pt in bad:
            continue
        x2, y2 = pt
        for x1, y1 in cur:
            bad.add(((2 * x2 - x1) % 9, (2 * y2 - y1) % 9))
            bad.add(((2 * x1 - x2) % 9, (2 * y1 - y2) % 9))
            bad.add((((x1 + x2) * 5) % 9, ((y1 + y2) * 5) % 9))
        cur.append(pt)
        bad.add(pt)
    if len(cur) > len(best_z9_2):
        best_z9_2 = cur[:]
assert is_3ap_free_z9_2(best_z9_2)
print(f"  Best 3-AP-free subset of (Z/9Z)^2 found: size = {len(best_z9_2)} (vs r_3(Z/9Z)^2 = 16, r_3(F_3^2)^2 = 16, 9*r_3(F_3^2) = 36!)")
print(f"  Witness: {sorted(best_z9_2)}")

print("\n=== 3. BEAL / FAMILY 385 ORDER-3 PRIMES (p === 1 mod 3): CUBIC RESIDUE H_3 3-AP EXACT CYCLOTOMIC FORMULA ===")
for p in range(7, 150):
    if not (is_prime(p) and p % 3 == 1):
        continue
    # Find 4p = L^2 + 27 M^2 with L === 1 (mod 3)
    L_val = None
    for M in range(1, p):
        rem = 4 * p - 27 * M * M
        if rem <= 0:
            break
        rt = math.isqrt(rem)
        if rt * rt == rem:
            L_val = rt if rt % 3 == 1 else -rt
            assert L_val % 3 == 1
            break
    H3 = sorted({pow(x, 3, p) for x in range(1, p)})
    hset = set(H3)
    # Count ordered nontrivial 3-APs (x, y, z) in H3^3 with x + z === 2y (mod p), x != z
    ap3 = 0
    for x in H3:
        for y in H3:
            if x == y:
                continue
            z = (2 * y - x) % p
            if z in hset:
                ap3 += 1
    # Check 2 in H3?
    two_in = (2 in hset)
    # Note: divide by y in H3 -> count of (u, v) in H3^2 with u + v = 2, u != 1 (so u != v).
    # Total ordered nontrivial 3-APs = |H3| * (#{u in H3 \ {1} : (2 - u) in H3})!
    per_y = ap3 // len(H3)
    # Compare against Gauss cyclotomic numbers (0,0)_3 = (p - 8 + L)/9 and off-diag (1,2)_3 or (0,1)_3!
    c00 = (p - 8 + L_val) // 9
    # Wait: if 2 in H3, u' + v' = 1 with u', v' in H3, excluding u'=v'=1/2 (Wait: 1/2 in H3 iff 2 in H3, so u'=v'=1/2 IS in H3^2 -> subtract 1!)
    # So if 2 in H3: per_y = (0, 0)_3 - 1 = (p - 17 + L) / 9 !!
    # Wait: what if 2 NOT in H3?! Let's check what per_y equals!
    pred_in = (p - 17 + L_val) // 9 if two_in else None
    # Check if 2 not in H3: u + v = 2 with u,v in H3 <=> (u/2) + (v/2) = 1 with u/2, v/2 in C_k (k in {1,2})!
    # The cyclotomic number (k, k)_3 = (2p - 4 - L +- 9M) / 18! Wait: is it symmetric in u,v? YES!
    # By Gauss: (0,0)_3 = (p-8+L)/9, (1,2)_3 = (p+1+L)/9, (0,1)_3 + (0,2)_3 = (2p-4-L)/9 -> wait (1,1)_3 = (0,2)_3 and (2,2)_3 = (0,1)_3!
    # Let's print per_y vs (p - 17 + L)/9 and (2p - 4 - L +- 9M)/18!
    c01_a = (2 * p - 4 - L_val + 9 * M) // 18
    c01_b = (2 * p - 4 - L_val - 9 * M) // 18
    match = (per_y == pred_in) if two_in else (per_y in (c01_a, c01_b))
    print(f"  p={p:3d} (L={L_val:+3d}, M={M:2d}, 2inH3={str(two_in):5s}): |H3|={len(H3):2d}, ap3={ap3:4d}, per_y={per_y:2d} | (0,0)-1={(p-17+L_val)//9:2d}, c01=({c01_a},{c01_b}) match={match}")
