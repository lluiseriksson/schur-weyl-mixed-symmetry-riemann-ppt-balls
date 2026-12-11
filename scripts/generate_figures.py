#!/usr/bin/env python3
"""
Layer 4 Figure Generator (3 x 300-DPI STIX publication figures) for Discovery Cycle #36:
  fig1_S3_bloch_ball_and_hook_law.png
  fig2_riemann_V22_phase_transition.png
  fig3_d4_riemann_cubic_and_ball_radii.png
"""

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import minimize

plt.rcParams.update({
    "mathtext.fontset": "stix",
    "font.family": "STIXGeneral",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})

OUT = pathlib.Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def K_u2_eval(d, c, e):
    m = d - 2
    trU = 1.0 + 2 * m * c + 0.5 * m * (m - 1) * e
    trU2 = 1.0 + 2 * m * c * c + 0.5 * m * (m - 1) * e * e
    trU4 = 1.0 + 2 * m * c ** 4 + 0.5 * m * (m - 1) * e ** 4
    k2 = math.comb(m, 2)
    k1 = 2 * math.comb(m, 3)
    k0 = math.comb(m, 4)
    l2 = (e + 2 * c * c) / 3.0
    l1 = c * e
    l0 = e * e
    l2s = (e * e + 2 * c ** 4) / 3.0
    l1s = c * c * e * e
    l0s = e ** 4
    t = 0.5 * (trU * trU + trU2) - (k2 * l2 + k1 * l1 + k0 * l0)
    s = 0.5 * (trU2 * trU2 + trU4) - 2.0 * (k2 * l2s + k1 * l1s + k0 * l0s) + (k2 * l2 * l2 + k1 * l1 * l1 + k0 * l0 * l0)
    return s / (t * t)


def K_u2_opt(d):
    m = d - 2
    best = -1.0
    for (c0, e0) in [(-1.0 / m, 2.0 / (m * (m - 1))), (-0.25, 0.2), (-0.5, 0.9)]:
        r = minimize(lambda p: -K_u2_eval(d, p[0], p[1]), [c0, e0], method="Nelder-Mead",
                     options={"xatol": 1e-11, "fatol": 1e-13, "maxiter": 4000})
        if -r.fun > best:
            best = -r.fun
    return best


def K_exact_val(d):
    m = d - 2
    return (9 * m ** 5 - 18 * m ** 4 + 17 * m ** 3 - 5 * m ** 2 - 2 * m + 11) / (m ** 3 * (m - 1) * (m + 1))


def K_sp_opt(m_p):
    n = m_p * (2 * m_p - 1)
    n4 = math.comb(2 * m_p, 4)
    tr1 = (2 * m_p - 2) * (2 * m_p - 3) / 6.0
    tr2 = (m_p - 1) / (3.0 * m_p)
    ip11 = (m_p - 1) * (2 * m_p * m_p - 7 * m_p + 8) / (9.0 * m_p)
    ip12 = 2.0 * (m_p - 1) ** 2 / (9.0 * m_p * m_p)
    ip22 = (m_p - 1) ** 2 / (9.0 * m_p * m_p)

    def val(b):
        trU = 1.0 + (n - 1) * b
        trU2 = 1.0 + (n - 1) * b * b
        trU4 = 1.0 + (n - 1) * b ** 4
        cI, c1, c2 = b * b, b * (1 - b), (1 - b) ** 2
        dI, d1, d2 = b ** 4, b * b * (1 - b * b), (1 - b * b) ** 2
        t = 0.5 * (trU * trU + trU2) - (cI * n4 + c1 * tr1 + c2 * tr2)
        s = 0.5 * (trU2 * trU2 + trU4) - 2.0 * (dI * n4 + d1 * tr1 + d2 * tr2) + (
            cI * cI * n4 + c1 * c1 * ip11 + c2 * c2 * ip22 + 2 * cI * c1 * tr1 + 2 * cI * c2 * tr2 + 2 * c1 * c2 * ip12
        )
        return s / (t * t)

    from scipy.optimize import minimize_scalar
    r = minimize_scalar(lambda b: -val(b), bounds=(-0.5, 0.1), method="bounded")
    return -r.fun


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.55))

    # Panel (a): Meridional slice (x, z) of the S_3 multiplicity Bloch ball B^3 at d = 4
    d = 4
    xg = np.linspace(-1.02, 1.02, 320)
    zg = np.linspace(-1.02, 1.02, 320)
    X, Z = np.meshgrid(xg, zg)
    mask = X * X + Z * Z <= 1.0
    tr = (1.0 - d * Z) / 3.0
    det = -((d * d - 1.0) / 36.0) * (1.0 - Z * Z + 3.0 * X * X)
    disc = np.maximum(tr * tr - 4.0 * det, 0.0)
    lmin = 0.5 * (tr - np.sqrt(disc))
    lmin_m = np.ma.masked_where(~mask, lmin)

    cf = ax1.contourf(X, Z, lmin_m, levels=np.linspace(-1.2, 0.0, 25), cmap="RdYlBu_r")
    cs = ax1.contour(X, Z, lmin_m, levels=[-1.0, -0.75, -0.5, -0.25], colors="k", linewidths=0.7, alpha=0.55)
    ax1.clabel(cs, fmt="%.2f", fontsize=8)
    cb = fig.colorbar(cf, ax=ax1, pad=0.02, fraction=0.046)
    cb.set_label(r"$\lambda_{\min}(P_{V_{(2,1)}(\vec{r})}^{T_{1|23}})$ at $d=4$")

    th = np.linspace(0, 2 * np.pi, 400)
    ax1.plot(np.cos(th), np.sin(th), "k-", lw=1.4)
    # Mark the three unique single-cut PPT vertices of the equilateral S_3 triangle!
    pts = [(0.0, -1.0, r"Cut $1|23$ PPT $(0,-1)$", (0.0, -1.17), "center"),
           (np.sqrt(3) / 2, 0.5, r"Cut $2|13$ PPT", (0.88, 0.93), "center"),
           (-np.sqrt(3) / 2, 0.5, r"Cut $3|12$ PPT", (-0.88, 0.93), "center")]
    ax1.plot([0.0, np.sqrt(3) / 2, -np.sqrt(3) / 2, 0.0], [-1.0, 0.5, 0.5, -1.0],
             "--", color="#111111", lw=1.0, alpha=0.8)
    for px, py, txt, (tx, ty), ha in pts:
        ax1.scatter([px], [py], s=70, color="#00A676", edgecolor="black", zorder=6)
        ax1.annotate(txt, xy=(px, py), xytext=(tx, ty), ha=ha, va="center",
                     fontsize=8.8, fontweight="bold",
                     arrowprops=dict(arrowstyle="->", lw=0.8, color="black"))
    ax1.scatter([0.0], [1.0], s=55, color="#D62828", marker="X", edgecolor="black", zorder=6)
    ax1.text(0.0, 1.13, r"$V_{(2,1)}^{\mathrm{sym}}$ ($\lambda_{\min}=-1$)", ha="center", va="center", fontsize=8.5, color="#9B1B1B")
    ax1.scatter([0.0], [0.0], s=40, color="white", edgecolor="black", zorder=6)
    ax1.text(0.06, -0.08, r"$P_{\mathrm{iso}}/2$", fontsize=8.5, color="black", ha="left")
    ax1.set_xlim(-1.30, 1.30)
    ax1.set_ylim(-1.30, 1.28)
    ax1.set_aspect("equal")
    ax1.set_xlabel(r"$x$ (real mixing in $S_3$ multiplicity $\mathbb{C}^2$)")
    ax1.set_ylabel(r"$z$ ($+1$: sym in $23$, $-1$: anti in $23$)")
    ax1.set_title(r"(a) $S_3$ Bloch-Ball Slice: Empty All-Cut PPT Intersection")

    # Panel (b): Hook-Irrep Law K(V_{(2,1^{k-2})}(C^k)) = (k+1)/(k-1) vs spectral ceiling & product floor
    ks = np.arange(3, 13)
    K_slater = (ks + 1.0) / (ks - 1.0)
    K_ceil = (ks / (ks - 1.0)) ** 2
    K_prod = np.ones_like(ks, dtype=float)

    ax2.fill_between(ks, K_slater, K_ceil, color="#E07A5F", alpha=0.22, label=r"All-$d$ sandwich gap $1/(k-1)^2$")
    ax2.plot(ks, K_ceil, "s--", color="#C85A32", lw=1.6, ms=5, label=r"Spectral ceiling $k^2/(k-1)^2$ ($\forall d\geq k$)")
    ax2.plot(ks, K_slater, "o-", color="#1D3557", lw=2.2, ms=6.5, label=r"Exact Slater law $(k+1)/(k-1)$ ($d=k$, proved)")
    ax2.plot(ks, K_prod, "^:", color="#2A9D8F", lw=1.6, ms=5.5, label=r"Product-state ceiling $K_{\mathrm{prod}} = 1$")

    ax2.annotate(r"$k=3: K = 2$" + "\n" + r"($V_{(2,1)}^{\mathrm{anti}}$)",
                 xy=(3, 2.0), xytext=(4.3, 2.08), fontsize=8.8,
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#1D3557"))
    ax2.annotate(r"$k=4: K = 5/3$", xy=(4, 5 / 3), xytext=(5.2, 1.72), fontsize=8.8,
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#1D3557"))
    ax2.set_xlim(2.7, 12.3)
    ax2.set_ylim(0.88, 2.42)
    ax2.set_xticks(ks)
    ax2.set_xlabel(r"Particle number $k$ in hook irrep $V_{(2,1^{k-2})}(\mathbb{C}^d)$")
    ax2.set_ylabel(r"Quartic PPT-ball invariant $K(V_{(2,1^{k-2})})$")
    ax2.set_title(r"(b) Hook-Irrep Exact Law and Tight $O(k^{-2})$ Sandwich")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT / "fig1_S3_bloch_ball_and_hook_law.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.55))

    # Panel (a): First-order phase transition at d_c = 6 and five-phase universal ladder
    ds = np.arange(4, 21)
    k_u2 = [K_u2_opt(int(d)) for d in ds]
    k_ex = [K_exact_val(int(d)) for d in ds]
    # Exact SO(5) values for d=4..7 plus smooth asymptotic envelope toward 25/4
    so5_pts_d = [4, 5, 6, 7]
    so5_pts_k = [5.8076050175, 5.8186269248, 5.8339689255, 5.8508175895]
    sp_ds = [4, 6, 8, 10, 12, 14, 16, 18, 20]
    k_sp = [K_sp_opt(d // 2) for d in sp_ds]

    ax1.axhline(9.0, color="#111111", ls="-", lw=1.2, label=r"Spectral ceiling $K \leq 9 = \lambda_{\min}(Q_2^{T_A})^{-2}$")
    ax1.axhline(6.25, color="#9B2226", ls="--", lw=1.1, alpha=0.8, label=r"$\mathrm{SO}(5)$ ceiling $K_{\mathrm{SO}(5)}(\infty) = 25/4$")
    ax1.axhline(5.5, color="#6D597A", ls=":", lw=1.3, label=r"Rank-2 disjoint pair $K = 11/2$")
    ax1.axhline(4.0, color="#2A9D8F", ls="-.", lw=1.1, alpha=0.85, label=r"$\mathrm{Sp}(\infty)$ limit $K = 4$")

    ax1.plot(ds, k_u2, "o-", color="#1D3557", lw=2.1, ms=5.0, label=r"$\mathrm{U}(2)\times\mathrm{U}(d-2)$ optimal condensate")
    ax1.plot(ds, k_ex, "--", color="#457B9D", lw=1.7, label=r"Explicit rational eigenvector $U_{\mathrm{exact}}(d)$")
    ax1.plot(so5_pts_d, so5_pts_k, "s-", color="#D62828", lw=2.0, ms=6.2, label=r"4D self-dual $\mathrm{SO}(5)$ phase ($d=4..7$)")
    ax1.plot(sp_ds, k_sp, "D-", color="#2A9D8F", lw=1.6, ms=4.8, label=r"Global symplectic $\mathrm{Sp}(d/2)$ phase")
    ax1.scatter([3], [3.0536215759], s=65, color="#E9C46A", edgecolor="black", zorder=6, label=r"$d=3$: $\mathrm{Sym}^2(\mathbb{C}^3)^*$ ($K=3.054$)")

    ax1.axvline(5.5, color="gray", ls="--", lw=0.9, alpha=0.6)
    ax1.annotate(r"1st-order transition" + "\n" + r"$d_c = 6$ ($6.206 > 5.834$)",
                 xy=(6, 6.2062), xytext=(6.4, 8.15), fontsize=8.5, fontweight="bold",
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#1D3557"))

    ax1.set_xlim(2.5, 20.5)
    ax1.set_ylim(1.9, 9.55)
    ax1.set_xlabel(r"Local dimension $d$ of Riemann curvature space $V_{(2,2)}(\mathbb{C}^d)$")
    ax1.set_ylabel(r"Quartic PPT-ball invariant $K(V_{(2,2)}(\mathbb{C}^d))$")
    ax1.set_title(r"(a) First-Order Transition at $d_c=6$ and Five-Phase Ladder")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower right", ncol=2, fontsize=6.6, labelspacing=0.25, columnspacing=0.7, handlelength=1.6, frameon=True, framealpha=0.94)

    # Panel (b): Rescaled asymptotic deficit d*(9 - K(d)) vs d
    ds2 = np.arange(4, 51)
    def_ex = [d * (9.0 - K_exact_val(int(d))) for d in ds2]
    def_u2 = [d * (9.0 - K_u2_opt(int(d))) for d in ds2]
    asymp_2 = [18.0 + 10.0 / d for d in ds2]

    ax2.plot(ds2, def_ex, "-", color="#457B9D", lw=2.0, label=r"Explicit $d\,(9 - K_{\mathrm{exact}}(d))$")
    ax2.plot(ds2, def_u2, "--", color="#1D3557", lw=2.0, label=r"Optimal $d\,(9 - K_{\mathrm{U}(2)\times\mathrm{U}(d-2)}(d))$")
    ax2.plot(ds2, asymp_2, ":", color="#D62828", lw=1.6, label=r"Two-term expansion $18 + 10/d$")
    ax2.axhline(18.0, color="black", ls="-.", lw=1.1, label=r"Exact leading slope $18$")
    ax2.annotate(r"Exact dominance:" + "\n" + r"$K_{\mathrm{exact}}(d) > 9 - \frac{18}{d-2}$ ($\forall d\geq 4$)",
                 xy=(15, 15 * (9.0 - K_exact_val(15))), xytext=(20, 19.6), fontsize=8.6,
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#457B9D"))
    ax2.set_xlim(4, 50)
    ax2.set_ylim(15.2, 21.3)
    ax2.set_xlabel(r"Local dimension $d$")
    ax2.set_ylabel(r"Rescaled spectral deficit $d\,(9 - K(d))$")
    ax2.set_title(r"(b) Asymptotic Saturation Law $K(d) = 9 - 18/d + O(d^{-2})$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT / "fig2_riemann_V22_phase_transition.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.55))

    # Panel (a): 4D Riemann SO(5) curve K_4(b) vs d -> infty SO(5) envelope K_SO5(infty; b)
    bs = np.linspace(-0.75, 0.75, 500)
    K4 = (101 * bs ** 4 + 38 * bs ** 2 + 5) / (5 * (17 * bs ** 2 + 6 * bs + 1) ** 2)
    Kinf = 5 * (101 * bs ** 4 + 38 * bs ** 2 + 5) / (4 * (5 * bs ** 2 + 1) ** 2)

    ax1.plot(bs, Kinf, "--", color="#D62828", lw=2.0, label=r"$\mathrm{SO}(5)$ limit $K_{\mathrm{SO}(5)}(\infty; b) \leq 25/4$")
    ax1.plot(bs, K4, "-", color="#1D3557", lw=2.2, label=r"4D Riemann $K_4(b)$ ($V_{(2,2)}(\mathbb{C}^4)\cong\mathrm{Sym}_0^2(\mathbb{C}^6)$)")

    b_star = -0.19545606372374
    K4_star = 5.80760501754119
    ax1.scatter([b_star], [K4_star], s=65, color="#1D3557", edgecolor="black", zorder=6)
    ax1.scatter([0.0], [6.25], s=65, color="#D62828", edgecolor="black", zorder=6)
    ax1.annotate(r"Cubic peak $b^* = -0.1955$" + "\n" + r"$K_4^* = 5.8076$",
                 xy=(b_star, K4_star), xytext=(-0.69, 4.35), fontsize=8.6,
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#1D3557"))
    ax1.annotate(r"Global $\mathrm{SO}(5)$ ceiling" + "\n" + r"$b=0 \Rightarrow K = 25/4 = 6.25$",
                 xy=(0.0, 6.25), xytext=(0.16, 6.08), fontsize=8.6,
                 arrowprops=dict(arrowstyle="->", lw=0.85, color="#D62828"))
    ax1.set_xlim(-0.75, 0.75)
    ax1.set_ylim(0.0, 6.85)
    ax1.set_xlabel(r"Self-dual condensate mixing parameter $b$")
    ax1.set_ylabel(r"Quartic invariant $K(b)$")
    ax1.set_title(r"(a) Exact 4D Riemann Cubic vs. $\mathrm{SO}(5)$ Asymptotic Envelope")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Normalized inscribed PPT ball radii D * R_PPT(D(V)) across Hook & Riemann irreps
    ks = np.arange(3, 15)
    D_hook = ks * ks - 1
    DR_hook = 1.0 / np.sqrt((ks + 1.0) / (ks - 1.0) - 1.0 / D_hook)

    ds = np.arange(4, 15)
    D_riem = ds * ds * (ds * ds - 1) / 12.0
    DR_riem_lo = 1.0 / np.sqrt(9.0 - 1.0 / D_riem)
    DR_riem_hi = np.array([1.0 / np.sqrt(K_exact_val(int(d)) - 1.0 / D_riem[i]) for i, d in enumerate(ds)])
    DR_riem_opt = np.array([1.0 / np.sqrt(max(K_u2_opt(int(d)), 5.807605 if d == 4 else (5.818627 if d == 5 else 0.0)) - 1.0 / D_riem[i]) for i, d in enumerate(ds)])

    ax2.plot(ks, DR_hook, "o-", color="#1D3557", lw=2.1, ms=5.5, label=r"Hook $V_{(2,1^{k-2})}(\mathbb{C}^k)$: $D R_{\mathrm{PPT}} \to 1$")
    ax2.fill_between(ds, DR_riem_lo, DR_riem_hi, color="#2A9D8F", alpha=0.22, label=r"Certified Riemann sandwich $[1/\sqrt{9-1/D}, 1/\sqrt{K_{\mathrm{ex}}-1/D}]$")
    ax2.plot(ds, DR_riem_opt, "s-", color="#D62828", lw=1.9, ms=5.0, label=r"Riemann $V_{(2,2)}(\mathbb{C}^d)$ best upper bound $\to 1/3$")
    ax2.axhline(1.0, color="#1D3557", ls=":", lw=1.0, alpha=0.7)
    ax2.axhline(1.0 / 3.0, color="#111111", ls="--", lw=1.1, label=r"Exact Riemann limit $D R_{\mathrm{PPT}} \to 1/3$")

    ax2.set_xlim(2.7, 14.3)
    ax2.set_ylim(0.28, 1.06)
    ax2.set_xlabel(r"Dimension / particle parameter ($k$ for Hook, $d$ for Riemann)")
    ax2.set_ylabel(r"Normalized PPT ball radius $D \cdot R_{\mathrm{PPT}}(\mathcal{D}(V))$")
    ax2.set_title(r"(b) Inscribed Gurvits–Barnum Ball Radii: Hook vs. Riemann")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="center right", fontsize=8.0, frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(OUT / "fig3_d4_riemann_cubic_and_ball_radii.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("ALL_3_FIGURES_GENERATED_OK")
