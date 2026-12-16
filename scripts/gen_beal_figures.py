#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI figures for Package 2:
Beal Order-3 Primes, Log Frequency Windows, Order-2 Witt Jet Caps,
and All-Degree Vandermonde Matroid Duality.
"""
from __future__ import annotations

import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
WIT = json.loads((ROOT / "witness_beal_order3_jets.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.08, 1.0]})

    # Left: Beal Fig. 1.1 Logarithmic Circle Frequency Window W(2, 8)
    r_full = np.geomspace(1.0, 8.0, 400)
    r_inc = np.geomspace(2.0, 8.0, 400)
    y_curve = 2.0 / r_inc
    ax1.set_xscale("log", base=2)
    ax1.fill_between(r_full, 0.0, 1.0, color="#ECEFF4", alpha=0.85, zorder=1)
    ax1.fill_between(r_inc, y_curve, 1.0, color="#2E86AB", alpha=0.35, zorder=2,
                     label=r"Increment $W(2,8)=\int_2^8(1-2/r)\frac{dr}{r}=\ln 4-\frac{3}{4}$")
    ax1.plot([1, 8], [1, 1], color="#1B365D", lw=1.8, zorder=3, label="Unit window ceiling")
    r_plot = np.geomspace(1.45, 8.8, 300)
    ax1.plot(r_plot, 2.0 / r_plot, color="#B23A48", lw=2.0, zorder=4, label=r"Cutoff hyperbola $\beta/r = 2/r$")
    ax1.vlines([1, 2, 8], 0, [1, 1, 1], colors=["#1B365D", "#555555", "#1B365D"],
               linestyles=["-", "--", "-"], lw=[1.4, 1.2, 1.4], zorder=3)
    ax1.annotate(
        r"$W(2,8) \in \left(\frac{63629436}{10^8},\,\frac{63629437}{10^8}\right)$" "\n" r"$\approx 0.63629436$",
        xy=(4.3, 0.72), xytext=(2.05, 1.17),
        fontsize=8.3, color="#1B365D",
        bbox=dict(boxstyle="round,pad=0.3", fc="#F7FAFC", ec="#2E86AB", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#1B365D", lw=1.0),
        zorder=5,
    )
    ax1.set_xticks([1, 2, 4, 8])
    ax1.set_xticklabels(["1", "2", "4", "8"])
    ax1.set_xlim(0.92, 9.2)
    ax1.set_ylim(0.0, 1.44)
    ax1.set_xlabel(r"Frequency scale $r$ (logarithmic axis)")
    ax1.set_ylabel("Window height")
    ax1.set_title("(a) Beal Fig. 1.1 Log Circle Window ($\\beta=2, R=8$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    # Right: Continuous W(beta, R) vs Discrete Harmonic H(beta, R)
    # Order so scale-invariant trio (1,4), (2,8), (3,12) are adjacent!
    order = [(1, 2), (1, 4), (2, 8), (3, 12), (2, 16), (2, 32)]
    row_map = {(r["beta"], r["R"]): r for r in WIT["log_circle_windows"]}
    rows = [row_map[k] for k in order if k in row_map]
    labels = [f"({r['beta']},{r['R']})" for r in rows]
    w_vals = [math.log(r["R"] / r["beta"]) - (1.0 - r["beta"] / r["R"]) for r in rows]
    h_vals = [r["H_discrete"][0] / r["H_discrete"][1] for r in rows]
    x = np.arange(len(rows))
    width = 0.38
    b1 = ax2.bar(x - width / 2 - 0.015, w_vals, width, color="#2E86AB", edgecolor="#1B365D", lw=0.7,
                 label=r"Continuous $W(\beta, R)$")
    b2 = ax2.bar(x + width / 2 + 0.015, h_vals, width, color="#E07A5F", edgecolor="#7C2D12", lw=0.7,
                 label=r"Discrete harmonic $H(\beta, R)$")
    for bar, val in zip(b1, w_vals):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 0.03, f"{val:.3f}",
                 ha="center", va="bottom", fontsize=6.6, color="#1B365D", rotation=90)
    for bar, val in zip(b2, h_vals):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 0.03, f"{val:.3f}",
                 ha="center", va="bottom", fontsize=6.6, color="#7C2D12", rotation=90)
    # Bracket over scale-invariant trio at x = 1, 2, 3
    ax2.plot([0.75, 0.75, 3.25, 3.25], [1.05, 1.12, 1.12, 1.05], color="#334155", lw=1.0)
    ax2.text(2.0, 1.17, "Scale-invariant trio ($R/\\beta = 4$)\n$W = \\ln 4 - 3/4 \\approx 0.6363$",
             fontsize=7.6, ha="center", va="bottom", color="#1E293B",
             bbox=dict(boxstyle="round,pad=0.25", fc="#F7FAFC", ec="#94A3B8", lw=0.8))
    ax2.set_xticks(x)
    ax2.set_xticklabels(labels)
    ax2.set_xlabel(r"Window parameters $(\beta, R)$")
    ax2.set_ylabel("Log-measure weight")
    ax2.set_ylim(0.0, 2.38)
    ax2.set_title(r"(b) Scale Invariance & Continuous vs. Discrete Harmonic")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")

    fig.tight_layout(w_pad=2.2)
    out = FIG_DIR / "fig1_log_circle_window.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1), gridspec_kw={"width_ratios": [1.05, 1.0]})

    # Left: Witt W_2(F_p) = Z/p^2Z sandwich & supermultiplicativity
    ps = [3, 5, 7]
    r_fp = [WIT["witt_w2_caps"][str(p)]["r3_Fp"] for p in ps]
    naive_sq = [r * r for r in r_fp]
    r_w2 = [WIT["witt_w2_caps"][str(p)]["r3_W2"] for p in ps]
    ceil_fib = [p * r for p, r in zip(ps, r_fp)]

    x = np.arange(len(ps))
    w = 0.25
    b1 = ax1.bar(x - w, naive_sq, w, color="#94A3B8", edgecolor="#334155", lw=0.7,
                 label=r"Uncoupled product $r_3(\mathbb{F}_p)^2$")
    b2 = ax1.bar(x, r_w2, w, color="#0F766E", edgecolor="#134E4A", lw=0.8,
                 label=r"Witt $W_2(\mathbb{F}_p)$ cap $r_3(\mathbb{Z}/p^2\mathbb{Z})$")
    b3 = ax1.bar(x + w, ceil_fib, w, color="#F4A261", edgecolor="#9A3412", lw=0.7,
                 label=r"Fibre ceiling $p\cdot r_3(\mathbb{F}_p)$")
    for bars in (b1, b2, b3):
        for bar in bars:
            h = bar.get_height()
            ax1.text(bar.get_x() + bar.get_width() / 2, h + 0.35, f"{int(h)}",
                     ha="center", va="bottom", fontsize=8.3, fontweight="bold")
    ax1.annotate("+75% carry breakout\n(7 > 4)", xy=(1.0, 7.2), xytext=(0.45, 13.8),
                 fontsize=8.2, color="#0F766E", fontweight="bold", ha="center",
                 bbox=dict(boxstyle="round,pad=0.28", fc="#F0FDFA", ec="#0F766E", lw=0.9),
                 arrowprops=dict(arrowstyle="->", color="#0F766E", lw=1.1))
    ax1.annotate("Strict breakout\n(10 > 9)", xy=(2.0, 11.5), xytext=(1.55, 17.8),
                 fontsize=8.0, color="#0F766E", ha="center",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#F0FDFA", ec="#0F766E", lw=0.8),
                 arrowprops=dict(arrowstyle="->", color="#0F766E", lw=1.0))
    ax1.set_xticks(x)
    ax1.set_xticklabels([r"$p=3$" "\n" r"($\mathbb{Z}/9\mathbb{Z}$)",
                         r"$p=5$" "\n" r"($\mathbb{Z}/25\mathbb{Z}$)",
                         r"$p=7$" "\n" r"($\mathbb{Z}/49\mathbb{Z}$)"])
    ax1.set_ylabel("3-AP-free cap size")
    ax1.set_ylim(0, 24.5)
    ax1.set_title(r"(a) Witt $W_2(\mathbb{F}_p)$ Cap-Set Sandwich & Carry Breakout")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#CCCCCC")

    # Right: Witt coordinate grid for Z/25Z witness {0,1,3,4,9,10,12}
    wit25 = set(WIT["witt_w2_caps"]["5"]["witness_W2"])
    grid = np.zeros((5, 5), dtype=float)
    for val in wit25:
        x0, x1 = val % 5, val // 5
        grid[x1, x0] = 1.0

    ax2.set_xlim(-0.55, 4.55)
    ax2.set_ylim(-0.55, 5.25)
    for x0 in range(5):
        for x1 in range(5):
            val = x0 + 5 * x1
            in_set = val in wit25
            fc = "#0F766E" if in_set else "#F1F5F9"
            ec = "#134E4A" if in_set else "#CBD5E1"
            tc = "white" if in_set else "#64748B"
            rect = plt.Rectangle((x0 - 0.40, x1 - 0.40), 0.80, 0.80,
                                 facecolor=fc, edgecolor=ec, lw=1.3 if in_set else 0.8, zorder=2)
            ax2.add_patch(rect)
            ax2.text(x0, x1, str(val), ha="center", va="center",
                     fontsize=9.0, fontweight="bold" if in_set else "normal", color=tc, zorder=3)
    ax2.set_xticks(range(5))
    ax2.set_yticks(range(5))
    ax2.set_xlabel(r"Base residue $x_0 = x\ \mathrm{mod}\ 5 \in \mathbb{F}_5$")
    ax2.set_ylabel(r"Order-1 Witt carry digit $x_1 = \lfloor x/5 \rfloor \in \mathbb{F}_5$")
    ax2.set_title(r"(b) Extremal $W_2(\mathbb{F}_5)$ Cap $\{0,1,3,4,9,10,12\}$ ($|A|=7$)")
    ax2.text(2.0, 4.82,
             r"Carry law: $x_1 + z_1 - 2y_1 + c_5 \equiv 0\ (\mathrm{mod}\ 5)$, $c_5\in\{-1,0,+1\}$",
             ha="center", va="center", fontsize=7.2, color="#1E293B",
             bbox=dict(boxstyle="round,pad=0.22", fc="#FFFBEB", ec="#D97706", lw=0.85), zorder=5)
    ax2.set_aspect("equal")

    fig.tight_layout(w_pad=2.2)
    out = FIG_DIR / "fig2_witt_w2_supermultiplicativity.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.2), gridspec_kw={"width_ratios": [1.15, 1.0]})

    # Left: Gauss-Jacobi 3-AP count N_3(p) for all 21 order-3 primes 7 <= p <= 199
    rows = WIT["order3_primes_table"]
    p_in = [r["p"] for r in rows if r["two_in_H3"]]
    n_in = [r["N3_per_y"] for r in rows if r["two_in_H3"]]
    p_out_pos = [r["p"] for r in rows if (not r["two_in_H3"]) and r["N3_per_y"] > 0]
    n_out_pos = [r["N3_per_y"] for r in rows if (not r["two_in_H3"]) and r["N3_per_y"] > 0]
    p_zero = [r["p"] for r in rows if r["N3_per_y"] == 0]
    n_zero = [0 for _ in p_zero]

    p_grid = np.linspace(7, 205, 400)
    env_cs = (2 * p_grid - 22 - 4 * np.sqrt(p_grid)) / 18.0
    env_diag = (p_grid - 17 - 2 * np.sqrt(p_grid)) / 9.0

    ax1.axhline(0, color="#64748B", lw=0.9, ls=":")
    ax1.axvline(19.5, color="#B23A48", lw=1.2, ls="--", zorder=2)
    ax1.plot(p_grid, env_cs, color="#2E86AB", lw=1.6, ls="-",
             label=r"Cauchy–Schwarz envelope $\frac{2p-22-4\sqrt{p}}{18}$")
    ax1.plot(p_grid, env_diag, color="#7C3AED", lw=1.2, ls="-.",
             label=r"Diagonal envelope $\frac{p-17-2\sqrt{p}}{9}$")
    ax1.scatter(p_out_pos, n_out_pos, s=36, color="#1D4ED8", edgecolor="white", lw=0.5, zorder=4,
                label=r"$2 \notin H_3(p)$, $N_3(p) > 0$")
    ax1.scatter(p_in, n_in, s=44, marker="s", color="#7C3AED", edgecolor="white", lw=0.5, zorder=4,
                label=r"$2 \in H_3(p)$, $N_3(p) > 0$")
    ax1.scatter(p_zero, n_zero, s=72, marker="*", color="#DC2626", edgecolor="#7F1D1D", lw=0.6, zorder=5,
                label=r"3-AP-free $H_3(p)$: ONLY $p\in\{7,13,19\}$")

    ax1.annotate("Sharp threshold $p=19\\,/\\,20$\n$H_3(13), H_3(19)$ extremal!",
                 xy=(20.5, 0.15), xytext=(95, 2.0),
                 fontsize=7.8, color="#991B1B",
                 bbox=dict(boxstyle="round,pad=0.28", fc="#FEF2F2", ec="#DC2626", lw=0.9),
                 arrowprops=dict(arrowstyle="->", color="#DC2626", lw=1.05, connectionstyle="arc3,rad=0.08"))
    ax1.set_xlim(2, 208)
    ax1.set_ylim(-1.6, 25.5)
    ax1.set_xlabel(r"Order-3 prime $p \equiv 1\ (\mathrm{mod}\ 3)$")
    ax1.set_ylabel(r"3-AP count per midpoint $N_3(p)$")
    ax1.set_title(r"(a) Universal Cubic-Residue 3-AP Classification ($p\leq 199$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.4)

    # Right: Uniform Vandermonde Matroid U_{D+1, k} Cut-Rank Duality (k = 10)
    k = 10
    s_vals = np.arange(0, k + 1)
    styles = [
        (1, "#0EA5E9", "-", "o", r"$D=1$ ($U_{2,10}$) $\leftrightarrow$ $D=7$ ($U_{8,10}$)"),
        (2, "#10B981", "--", "s", r"$D=2$ ($U_{3,10}$) $\leftrightarrow$ $D=6$ ($U_{7,10}$)"),
        (3, "#F59E0B", "-.", "^", r"$D=3$ ($U_{4,10}$) $\leftrightarrow$ $D=5$ ($U_{6,10}$)"),
        (4, "#DC2626", "-", "D", r"$D=4$ ($U_{5,10}$, self-dual peak $=5$)"),
    ]
    for D, col, ls, mk, lab in styles:
        y = [min(s, k - s, D + 1, k - D - 1) for s in s_vals]
        ax2.plot(s_vals, y, color=col, ls=ls, marker=mk, ms=4.8, lw=1.8, label=lab)
    ax2.set_xticks(s_vals)
    ax2.set_yticks(range(0, 6))
    ax2.set_xlim(-0.3, 10.3)
    ax2.set_ylim(-0.25, 7.15)
    ax2.grid(axis="y", ls=":", alpha=0.5)
    ax2.set_xlabel(r"Cut subset size $|S|$ (out of $k=10$ coordinates)")
    ax2.set_ylabel(r"Cut rank $\log_p r_{T_{C_{k,D}(\mathbb{F}_p)}}(S)$")
    ax2.set_title(r"(b) All-Degree Vandermonde Cut-Rank Duality $U_{D+1,k}^* = U_{k-D-1,k}$")
    ax2.legend(loc="upper center", frameon=True, framealpha=0.94, edgecolor="#CCCCCC", fontsize=7.4)

    fig.tight_layout(w_pad=2.2)
    out = FIG_DIR / "fig3_eisenstein_order3_and_matroid.png"
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("ALL 3 FIGURES GENERATED SUCCESSFULLY.")
