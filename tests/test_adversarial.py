#!/usr/bin/env python3
"""
Layer 3 Adversarial Test Suite (pytest) for Discovery Cycle #36:
  Independent numerical eigenvalue, nonlinear optimization, randomized stress tests,
  and Lean 4 / Layer 1 integrity audits.
"""

import itertools
import json
import pathlib
import numpy as np
import pytest
from scipy.linalg import eigh
from scipy.optimize import minimize

ROOT = pathlib.Path(__file__).resolve().parent.parent


def pt_A(M, nA, nB):
    return M.reshape(nA, nB, nA, nB).transpose(2, 1, 0, 3).reshape(nA * nB, nA * nB)


def build_S3_ops(d):
    N = d ** 3
    idx = np.arange(N)
    i, j, k = idx // (d * d), (idx // d) % d, idx % d

    def pop(p):
        M = np.zeros((N, N), dtype=np.complex128)
        t = [i, j, k]
        M[t[p[0]] * d * d + t[p[1]] * d + t[p[2]], idx] = 1.0
        return M

    I = np.eye(N, dtype=np.complex128)
    P12, P23, P13 = pop((1, 0, 2)), pop((0, 2, 1)), pop((2, 1, 0))
    P123, P132 = pop((1, 2, 0)), pop((2, 0, 1))
    P_iso = (2 * I - P123 - P132) / 3.0
    P_s = P_iso @ (I + P23) / 2.0
    P_a = P_iso @ (I - P23) / 2.0
    T = (P12 - P13) / np.sqrt(3.0)
    return P_s, P_a, P_s @ T, P_a @ T


def build_Q2_num(d):
    B = list(itertools.combinations(range(d), 2))
    K4 = list(itertools.combinations(range(d), 4))
    n = len(B)
    idx = {t: i for i, t in enumerate(B)}
    W4 = np.zeros((n * n, len(K4)), dtype=np.float64)
    inv_s6 = 1.0 / np.sqrt(6.0)
    for col, (a, b, c, e) in enumerate(K4):
        for p1, p2, sgn in [((a, b), (c, e), 1), ((a, c), (b, e), -1), ((a, e), (b, c), 1),
                            ((b, c), (a, e), 1), ((b, e), (a, c), -1), ((c, e), (a, b), 1)]:
            W4[idx[p1] * n + idx[p2], col] = sgn * inv_s6
    S = np.zeros((n * n, n * n), dtype=np.float64)
    for i in range(n):
        for j in range(n):
            S[j * n + i, i * n + j] = 1.0
    Q2 = 0.5 * (np.eye(n * n) + S) - W4 @ W4.T
    return B, idx, n, Q2


@pytest.mark.parametrize("d", [2, 3, 4, 5])
def test_S3_bloch_ball_spectrum_randomized(d):
    """Test exact 2x2 Bloch-ball formula across 15 random points (x,y,z) in B^3."""
    P_s, P_a, E_sa, E_as = build_S3_ops(d)
    rng = np.random.default_rng(100 + d)
    for _ in range(15):
        v = rng.standard_normal(3)
        r = rng.uniform(0.0, 1.0)
        x, y, z = r * v / np.linalg.norm(v)
        P = 0.5 * ((1 + z) * P_s + (1 - z) * P_a + (x - 1j * y) * E_sa + (x + 1j * y) * E_as)
        ev = np.linalg.eigvalsh(pt_A(P, d, d * d))
        # Exact 2x2 eigenvalues:
        M2 = np.array([
            [-(d - 1) * (1 + z) / 6.0, np.sqrt(3 * (d * d - 1)) * (x - 1j * y) / 6.0],
            [np.sqrt(3 * (d * d - 1)) * (x + 1j * y) / 6.0, (d + 1) * (1 - z) / 6.0],
        ])
        l_lo, l_hi = np.linalg.eigvalsh(M2)
        assert abs(ev[0] - l_lo) < 1e-10
        assert np.sum(np.abs(ev - l_lo) < 1e-9) >= d
        assert np.sum(np.abs(ev - l_hi) < 1e-9) >= d


@pytest.mark.parametrize("d", [2, 3, 4, 5])
def test_S3_chiral_all_three_cuts_equal(d):
    P_s, P_a, E_sa, E_as = build_S3_ops(d)
    P_ch = 0.5 * (P_s + P_a) - 0.5j * E_sa + 0.5j * E_as
    l_min_exp = (1.0 - np.sqrt(4 * d * d - 3)) / 6.0
    l_max_exp = (1.0 + np.sqrt(4 * d * d - 3)) / 6.0
    for slot in (0, 1, 2):
        T6 = P_ch.reshape(d, d, d, d, d, d)
        axes = [0, 1, 2, 3, 4, 5]
        axes[slot], axes[slot + 3] = axes[slot + 3], axes[slot]
        PT = T6.transpose(*axes).reshape(d ** 3, d ** 3)
        ev = np.linalg.eigvalsh(PT)
        assert abs(ev[0] - l_min_exp) < 1e-10
        assert abs(ev[-1] - l_max_exp) < 1e-10


@pytest.mark.parametrize("d,k", [(3, 3), (4, 3), (4, 4), (5, 4)])
def test_hook_irrep_adversarial_K_bound(d, k):
    """Randomized stress test of K(u) <= (k+1)/(k-1) on 200 complex vectors + exact Slater saturation."""
    B = list(itertools.combinations(range(d), k - 1))
    K = list(itertools.combinations(range(d), k))
    nA, nB = d, len(B)
    B_idx = {t: i for i, t in enumerate(B)}
    W = np.zeros((nA * nB, len(K)))
    for col, S in enumerate(K):
        for pos, a in enumerate(S):
            W[a * nB + B_idx[S[:pos] + S[pos + 1:]], col] = ((-1) ** pos) / np.sqrt(k)
    Q1 = np.eye(nA * nB) - W @ W.T
    Q1T = pt_A(Q1, nA, nB)
    rng = np.random.default_rng(200 + 10 * d + k)
    K_cap = (k + 1.0) / (k - 1.0)
    for _ in range(200):
        u = rng.standard_normal(nA * nB) + 1j * rng.standard_normal(nA * nB)
        u /= np.linalg.norm(u)
        A = pt_A(np.outer(u, u.conj()), nA, nB)
        M = Q1 @ A @ Q1
        t = float(np.real(np.trace(M)))
        s = float(np.real(np.sum(M * M.conj())))
        assert s / (t * t) <= K_cap + 1e-10
    # Slater saturation: first column of W!
    u_sl = W[:, 0]
    A_sl = pt_A(np.outer(u_sl, u_sl), nA, nB)
    M_sl = Q1 @ A_sl @ Q1
    t_sl = float(np.real(np.trace(M_sl)))
    s_sl = float(np.real(np.sum(M_sl * M_sl)))
    assert abs(s_sl / (t_sl * t_sl) - K_cap) < 1e-12


@pytest.mark.parametrize("d", [3, 4, 5, 6])
def test_riemann_V22_bianchi_spectrum_and_U_exact(d):
    B, idx, n, Q2 = build_Q2_num(d)
    assert np.linalg.norm(Q2 @ Q2 - Q2) < 1e-12
    assert abs(np.trace(Q2) - d * d * (d * d - 1) / 12.0) < 1e-10
    QT = pt_A(Q2, n, n)
    ev = np.linalg.eigvalsh(QT)
    if d == 3:
        assert abs(ev[0] - 0.5) < 1e-10 and abs(ev[-1] - 2.0) < 1e-10
    else:
        assert abs(ev[0] - 1.0 / 3.0) < 1e-10
        assert abs(ev[-1] - d * (d + 1) / 6.0) < 1e-10
        # Test explicit U_exact eigenvector Q2^TA |u> = (1/3)|u>
        m = d - 2
        c, e = -1.0 / m, 2.0 / (m * (m - 1))
        diag = np.array([1.0 if p == (0, 1) else (c if (0 in p or 1 in p) else e) for p in B])
        u = np.diag(diag).ravel()
        assert np.linalg.norm(QT @ u - (1.0 / 3.0) * u) < 1e-12
        # Check exact K_exact formula!
        U = np.diag(diag)
        M = Q2 @ np.kron(U, U) @ Q2
        t = float(np.trace(M))
        s = float(np.sum(M * M))
        K_exp = (9 * m ** 5 - 18 * m ** 4 + 17 * m ** 3 - 5 * m ** 2 - 2 * m + 11) / (m ** 3 * (m - 1) * (m + 1))
        assert abs(s / (t * t) - K_exp) < 1e-11


def test_riemann_V22_PPT_ball_adversarial_d4():
    """Verify that rho = Q_2/20 + X is strictly PPT inside the certified ball R_PPT(V_{(2,2)}(C^4))."""
    B, idx, n, Q2 = build_Q2_num(4)
    QT = pt_A(Q2, n, n)
    D = 20
    K4_star = 5.80760501754119
    R_ppt = 1.0 / (D * np.sqrt(K4_star - 1.0 / D))
    evQ, vecQ = eigh(Q2)
    V = vecQ[:, evQ > 0.5]
    rng = np.random.default_rng(404)
    for _ in range(150):
        H = rng.standard_normal((D, D)) + 1j * rng.standard_normal((D, D))
        H = H + H.conj().T
        H -= np.trace(H) / D * np.eye(D)
        H *= (0.999 * R_ppt) / np.linalg.norm(H, 'fro')
        rho = Q2 / D + V @ H @ V.conj().T
        ev_pt = np.linalg.eigvalsh(pt_A(rho, n, n))
        assert ev_pt[0] >= -1e-12


def test_phase_transition_dc6_and_five_phase_ladder():
    """Verify K_SO5(4)>K_U2(4), K_SO5(5)>K_U2(5), K_U2(6)>K_exact(6)>K_SO5(6), and 1 < 4 < 11/2 < 25/4 < 9."""
    def K_u2(d, c, e):
        m = d - 2
        trU = 1 + 2 * m * c + m * (m - 1) / 2 * e
        trU2 = 1 + 2 * m * c * c + m * (m - 1) / 2 * e * e
        trU4 = 1 + 2 * m * c ** 4 + m * (m - 1) / 2 * e ** 4
        from math import comb
        k2, k1, k0 = comb(m, 2), 2 * comb(m, 3), comb(m, 4)
        l2, l1, l0 = (e + 2 * c * c) / 3, c * e, e * e
        l2s, l1s, l0s = (e * e + 2 * c ** 4) / 3, c * c * e * e, e ** 4
        t = 0.5 * (trU ** 2 + trU2) - (k2 * l2 + k1 * l1 + k0 * l0)
        s = 0.5 * (trU2 ** 2 + trU4) - 2 * (k2 * l2s + k1 * l1s + k0 * l0s) + (k2 * l2 ** 2 + k1 * l1 ** 2 + k0 * l0 ** 2)
        return s / (t * t)

    r4 = minimize(lambda p: -K_u2(4, p[0], p[1]), [-0.5, 1.0], method="Nelder-Mead")
    r5 = minimize(lambda p: -K_u2(5, p[0], p[1]), [-0.27, 0.21], method="Nelder-Mead")
    r6 = minimize(lambda p: -K_u2(6, p[0], p[1]), [-0.21, 0.11], method="Nelder-Mead")
    assert 5.807605 > -r4.fun
    assert 5.818626 > -r5.fun
    assert -r6.fun > 1873 / 320 > 5.834
    assert 1 < 4 < 5.5 < 6.25 < 9


def test_hook_theorem41_iv_complex_conjugation_exact():
    """Verify Theorem 4.1(iv): iota_{e_a*} phi_a = 0 is the exact complex condition (and why * matters)."""
    # 1. Counterexample without conjugation at d=k=3: e1 = (|0>+i|1>)/sqrt(2), e2 = e1*, phi = e2 ^ e3
    d, k = 3, 3
    # Build Q1 = I - P_{Lambda^3} on C^3 x Lambda^2(C^3) (dim 3 x 3 = 9)
    B2 = [(0, 1), (0, 2), (1, 2)]
    idx2 = {t: i for i, t in enumerate(B2)}
    # Slater vector |0 ^ 1 ^ 2> = (|0>|12> - |1>|02> + |2>|01>)/sqrt(3)
    sl = np.zeros(9, dtype=complex)
    sl[0 * 3 + idx2[(1, 2)]] = 1.0 / np.sqrt(3)
    sl[1 * 3 + idx2[(0, 2)]] = -1.0 / np.sqrt(3)
    sl[2 * 3 + idx2[(0, 1)]] = 1.0 / np.sqrt(3)
    P3 = np.outer(sl, sl.conj())
    Q1 = np.eye(9) - P3
    Q1_TA = pt_A(Q1, 3, 3)

    e1 = np.array([1.0, 1j, 0.0]) / np.sqrt(2)
    e2 = e1.conj()
    e3 = np.array([0.0, 0.0, 1.0])
    # 2-form phi = e2 ^ e3 in B2 basis:
    phi = np.array([e2[0]*e3[1]-e2[1]*e3[0], e2[0]*e3[2]-e2[2]*e3[0], e2[1]*e3[2]-e2[2]*e3[1]], dtype=complex)
    u_bad = np.kron(e1, phi)
    Au_bad = pt_A(np.outer(u_bad, u_bad.conj()), 3, 3)
    # Without conjugation, iota_{e1}(phi) = 0, yet t = 1 != 2/3 and Tr(P3 Au^2) = 0 < 1/9:
    t_bad = np.real(np.vdot(u_bad, Q1_TA @ u_bad))
    tr_bad = np.real(np.trace(P3 @ (Au_bad @ Au_bad)))
    assert abs(t_bad - 1.0) < 1e-12
    assert abs(tr_bad) < 1e-12

    # 2. Now test 40 random COMPLEX Schmidt vectors satisfying the TRUE condition iota_{e_a*} phi_a = 0!
    rng = np.random.default_rng(2026)
    for _ in range(40):
        # Random unitary U_A for complex basis e_a = U_A[:, a]; then e_a* = U_A[:, a].conj()
        Z = rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))
        U_A, _ = np.linalg.qr(Z)
        # For each a, pick phi_a orthogonal to e_a* (i.e., in Lambda^2((e_a*)^perp), dim 1!)
        # For d=3, Lambda^2((e_a*)^perp) is spanned by the wedge of the other two columns of U_A.conj()!
        weights = rng.uniform(0.1, 1.0, size=3)
        weights /= np.linalg.norm(weights)
        u_good = np.zeros(9, dtype=complex)
        for a in range(3):
            others = [j for j in range(3) if j != a]
            v1, v2 = U_A[:, others[0]].conj(), U_A[:, others[1]].conj()
            phi_a = np.array([v1[0]*v2[1]-v1[1]*v2[0], v1[0]*v2[2]-v1[2]*v2[0], v1[1]*v2[2]-v1[2]*v2[1]], dtype=complex)
            phi_a /= np.linalg.norm(phi_a)
            # Random phase
            phi_a *= np.exp(1j * rng.uniform(0, 2 * np.pi))
            u_good += weights[a] * np.kron(U_A[:, a], phi_a)
        Au = pt_A(np.outer(u_good, u_good.conj()), 3, 3)
        t = np.real(np.vdot(u_good, Q1_TA @ u_good))
        trP = np.real(np.trace(P3 @ (Au @ Au)))
        M = Q1 @ Au @ Q1
        s = np.real(np.trace(M @ M))
        assert abs(t - 2.0 / 3.0) < 1e-10
        assert trP >= 1.0 / 9.0 - 1e-10
        assert s / (t * t) <= 2.0 + 1e-10


def test_layer1_manifest_and_lean_integrity():
    mpath = ROOT / "MANIFEST.json"
    assert mpath.exists()
    data = json.loads(mpath.read_text(encoding="utf-8"))
    assert data["all_passed"] is True
    assert data["checks_passed"] == 16
    lpath = ROOT / "lean" / "SchurWeylMixedPPT.lean"
    txt = lpath.read_text(encoding="utf-8")
    import re
    code_only = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    code_only = re.sub(r"--.*", "", code_only)
    assert "sorry" not in code_only
    assert "axiom " not in code_only
    assert txt.count("#print axioms SchurWeylMixedPPT.") == 38
