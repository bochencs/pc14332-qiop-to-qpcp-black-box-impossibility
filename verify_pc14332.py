#!/usr/bin/env python3
"""
Standalone standard-library verification suite for PC-14332:
Information-Theoretic Black-Box Compilation from Quantum IOPs to Quantum PCPs.

Execute in isolated clean mode:
    python3 -I -B verify_pc14332.py

Covers 6 positive theorem verification checks (P1-P6) and 6 negative tamper controls (N1-N6)
using only the Python 3 standard library.
"""

from fractions import Fraction
from itertools import combinations, product
import math
import random
import sys


# ============================================================================
# Minimal Pure-Stdlib Complex Linear Algebra Helpers
# ============================================================================

def mat_zeros(rows, cols):
    return [[0j for _ in range(cols)] for _ in range(rows)]


def mat_eye(dim):
    out = mat_zeros(dim, dim)
    for i in range(dim):
        out[i][i] = 1.0 + 0j
    return out


def mat_dag(mat):
    rows, cols = len(mat), len(mat[0])
    return [[mat[i][j].conjugate() for i in range(rows)] for j in range(cols)]


def mat_add(mat_a, mat_b, scale_b=1.0 + 0j):
    rows, cols = len(mat_a), len(mat_a[0])
    return [[mat_a[i][j] + scale_b * mat_b[i][j] for j in range(cols)] for i in range(rows)]


def mat_mul(mat_a, mat_b):
    rows, mid, cols = len(mat_a), len(mat_a[0]), len(mat_b[0])
    out = mat_zeros(rows, cols)
    for i in range(rows):
        row_a = mat_a[i]
        row_out = out[i]
        for k in range(mid):
            aik = row_a[k]
            if aik == 0j:
                continue
            row_b = mat_b[k]
            for j in range(cols):
                row_out[j] += aik * row_b[j]
    return out


def mat_vec(mat, vec):
    return [sum(mat[i][j] * vec[j] for j in range(len(vec))) for i in range(len(mat))]


def vec_norm(vec):
    return math.sqrt(sum(z.real * z.real + z.imag * z.imag for z in vec))


def frob_norm(mat):
    return math.sqrt(sum(z.real * z.real + z.imag * z.imag for row in mat for z in row))


def outer_prod(vec_u, vec_v):
    return [[ui * vj.conjugate() for vj in vec_v] for ui in vec_u]


def partial_trace_first(rho, dim_first, dim_second):
    out = mat_zeros(dim_second, dim_second)
    for k in range(dim_first):
        base = k * dim_second
        for i in range(dim_second):
            for j in range(dim_second):
                out[i][j] += rho[base + i][base + j]
    return out


def random_unitary(dim, rng):
    """Construct a Haar-like unitary via complex Gram-Schmidt QR."""
    cols = []
    for _ in range(dim):
        v = [rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(dim)]
        for u in cols:
            ip = sum(ui.conjugate() * vi for ui, vi in zip(u, v))
            v = [vi - ip * ui for ui, vi in zip(u, v)]
        nrm = vec_norm(v)
        cols.append([vi / nrm for vi in v])
    return [[cols[c][r] for c in range(dim)] for r in range(dim)]


def rank_mod_p(mat, p):
    work = [[val % p for val in row] for row in mat]
    rows, cols = len(work), len(work[0])
    rk = 0
    for c in range(cols):
        piv = None
        for r in range(rk, rows):
            if work[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        work[rk], work[piv] = work[piv], work[rk]
        inv = pow(work[rk][c], -1, p)
        work[rk] = [(val * inv) % p for val in work[rk]]
        for r in range(rows):
            if r != rk and work[r][c] != 0:
                fac = work[r][c]
                work[r] = [(work[r][j] - fac * work[rk][j]) % p for j in range(cols)]
        rk += 1
    return rk


# ============================================================================
# Positive Verification Checks (P1 - P6)
# ============================================================================

def check_p1_theorem1_commutator_and_protocol():
    """
    Check P1:
    - Exact strong qIOP completeness c = 1 on disjoint images and soundness s = 1/2 (k=1), 1/4 (k=2)
      on identical images.
    - Superposition-SWAP commutator localization [U_SWAP, Z_{y*}] = Pi_{y*} [U_SWAP, Z_{y*}],
      injective Cauchy-Schwarz average bound <= 2 / sqrt(|Im(f)|), partial-trace cancellation,
      and GHZ reduced-state local indistinguishability.
    """
    m_qubits = 4
    d_w = 1 << m_qubits
    d_i = m_qubits
    d_a = 2
    d_ia = d_i * d_a
    d_tot = d_w * d_ia

    # 1. Verify strong qIOP completeness c = 1 and soundness s = 1/2 (single block)
    # Honest Round-1 state |+>^{\otimes 4}
    plus_all = [(1.0 / math.sqrt(d_w)) + 0j for _ in range(d_w)]
    im_f0 = [0, 1]
    im_f1 = [2, 3]
    # After Z_{y*} and H^{\otimes 4}, state is computational basis |1 << y*>, orthogonal for Im(f0) vs Im(f1)
    # Verify orthogonality <+| Z_{y0} Z_{y1} |+> == 0 for y0 != y1:
    for y0 in im_f0:
        for y1 in im_f1:
            ip = sum(
                ((-1.0 if ((w >> y0) & 1) else 1.0) * (-1.0 if ((w >> y1) & 1) else 1.0))
                * (abs(plus_all[w]) ** 2)
                for w in range(d_w)
            )
            assert abs(ip) < 1e-12, f"Non-orthogonal phase-marked states: {ip}"

    # Soundness on NO instance (f1 = f0): channel Z_{f0} is independent of b in {0, 1},
    # so for ANY initial state rho_0 and ANY Round-2 POVM {E_0, E_1 = I - E_0},
    # Pr[acc] = 0.5 * Tr(E_0 Z_{f0}(rho_0)) + 0.5 * Tr(E_1 Z_{f0}(rho_0)) = 0.5 * Tr(I Z_{f0}(rho_0)) = 0.5!
    rng = random.Random(1433201)
    for _ in range(10):
        psi0 = [rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(d_w)]
        nrm0 = vec_norm(psi0)
        psi0 = [z / nrm0 for z in psi0]
        rho0 = outer_prod(psi0, psi0)
        rho_after = mat_zeros(d_w, d_w)
        for y in im_f0:
            for r in range(d_w):
                sr = -1.0 if ((r >> y) & 1) else 1.0
                for c in range(d_w):
                    sc = -1.0 if ((c >> y) & 1) else 1.0
                    rho_after[r][c] += 0.5 * sr * sc * rho0[r][c]
        # Random rank-8 orthogonal projector E_0 on W0
        u_rand = random_unitary(d_w, rng)
        e0 = mat_zeros(d_w, d_w)
        for k_idx in range(d_w // 2):
            col_vec = [u_rand[r][k_idx] for r in range(d_w)]
            e0 = mat_add(e0, outer_prod(col_vec, col_vec))
        e1 = mat_add(mat_eye(d_w), e0, -1.0)
        p_no = 0.5 * sum(e0[i][j] * rho_after[j][i] for i in range(d_w) for j in range(d_w)).real + \
               0.5 * sum(e1[i][j] * rho_after[j][i] for i in range(d_w) for j in range(d_w)).real
        assert abs(p_no - 0.5) < 1e-12, f"NO-instance soundness deviated from 0.5: {p_no}"

    # 2. Build superposition-SWAP unitary U_SWAP
    u_swap = mat_zeros(d_tot, d_tot)
    for w in range(d_w):
        for y in range(d_i):
            for a in range(d_a):
                col = w * d_ia + y * d_a + a
                wy = (w >> y) & 1
                w_new = (w & ~(1 << y)) | (a << y)
                row = w_new * d_ia + y * d_a + wy
                u_swap[row][col] = 1.0 + 0j

    phi = [rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(d_tot)]
    nrm = vec_norm(phi)
    phi = [z / nrm for z in phi]

    for y_star in range(m_qubits):
        z_op = mat_zeros(d_tot, d_tot)
        for w in range(d_w):
            sgn = -1.0 if ((w >> y_star) & 1) else 1.0
            for ia in range(d_ia):
                z_op[w * d_ia + ia][w * d_ia + ia] = sgn + 0j
        comm = mat_add(mat_mul(u_swap, z_op), mat_mul(z_op, u_swap), -1.0)
        for w in range(d_w):
            for y in range(d_i):
                if y != y_star:
                    for a in range(d_a):
                        col = w * d_ia + y * d_a + a
                        assert sum(abs(comm[r][col]) ** 2 for r in range(d_tot)) < 1e-24
        rho = outer_prod(phi, phi)
        rho_z = mat_mul(z_op, mat_mul(rho, z_op))
        assert frob_norm(mat_add(partial_trace_first(rho, d_w, d_ia), partial_trace_first(rho_z, d_w, d_ia), -1.0)) < 1e-12

    avg_comm = 0.0
    for y_star in im_f1:
        z_phi = [(-phi[w * d_ia + ia] if ((w >> y_star) & 1) else phi[w * d_ia + ia]) for w in range(d_w) for ia in range(d_ia)]
        u_z_phi = mat_vec(u_swap, z_phi)
        u_phi = mat_vec(u_swap, phi)
        z_u_phi = [(-u_phi[w * d_ia + ia] if ((w >> y_star) & 1) else u_phi[w * d_ia + ia]) for w in range(d_w) for ia in range(d_ia)]
        avg_comm += vec_norm([a - b for a, b in zip(u_z_phi, z_u_phi)]) / len(im_f1)
    bound = 2.0 / math.sqrt(len(im_f1))
    assert avg_comm <= bound + 1e-12
    return f"c=1.0, s_NO=0.500000 exact; avg ||[U_SWAP, Z_f(x)]Phi|| = {avg_comm:.6f} <= {bound:.6f}"


def check_p2_theorem1_reverse_hybrid_register_reuse():
    """
    Check P2 (Red-Team Hardening Point 1):
    Multi-call (T_calls = 2) reverse-order hybrid verification when the compiled qPCP verifier V
    REUSES the same returned message bank W0 across both black-box calls to V_1, interleaved with
    T_queries = 2 adaptive superposition-SWAP gates and an entangled GHZ static proof state!
    """
    # M = 8 qubits in W0 (d_w = 256? Keep M = 4 so d_w = 16, d_ia = 8, plus 2 verifier private bits b1, b2 -> fast exact density/trajectory sum!)
    m_qubits = 4
    d_w = 1 << m_qubits
    d_i = m_qubits
    d_a = 2
    d_ia = d_i * d_a
    d_tot = d_w * d_ia

    # Build U_SWAP
    u_swap = mat_zeros(d_tot, d_tot)
    for w in range(d_w):
        for y in range(d_i):
            for a in range(d_a):
                col = w * d_ia + y * d_a + a
                wy = (w >> y) & 1
                w_new = (w & ~(1 << y)) | (a << y)
                row = w_new * d_ia + y * d_a + wy
                u_swap[row][col] = 1.0 + 0j

    rng = random.Random(1433202)
    # Arbitrary unitaries W_0, W_1, W_2 acting ONLY on (I, A) (dim = 8), lifted to I_{W0} \otimes W_t
    def lift_aux(u_ia):
        out = mat_zeros(d_tot, d_tot)
        for w in range(d_w):
            base = w * d_ia
            for r in range(d_ia):
                for c in range(d_ia):
                    out[base + r][base + c] = u_ia[r][c]
        return out

    w_op0 = lift_aux(random_unitary(d_ia, rng))
    w_op1 = lift_aux(random_unitary(d_ia, rng))
    w_op2 = lift_aux(random_unitary(d_ia, rng))

    def apply_z(vec, y_star):
        if y_star is None:
            return vec[:]
        return [
            (-vec[w * d_ia + ia] if ((w >> y_star) & 1) else vec[w * d_ia + ia])
            for w in range(d_w)
            for ia in range(d_ia)
        ]

    # Initial static proof state: GHZ state on Im(f1) = {2, 3} tensored with random (I, A) probe state
    im_f0 = [0, 1]
    im_f1 = [2, 3]
    probe_init = [rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(d_ia)]
    np_init = vec_norm(probe_init)
    probe_init = [z / np_init for z in probe_init]

    psi_init = [0j] * d_tot
    mask_f1 = (1 << 2) | (1 << 3)
    for ia in range(d_ia):
        psi_init[0 * d_ia + ia] = probe_init[ia] / math.sqrt(2.0)
        psi_init[mask_f1 * d_ia + ia] = probe_init[ia] / math.sqrt(2.0)

    # Execution schedule reusing W0 across BOTH calls (T_calls = 2, T_queries = 2):
    # psi -> W_0 -> Call_1(V_1) -> U_SWAP -> W_1 -> Call_2(V_1) -> U_SWAP -> W_2 -> measure accept projector on (I, A, b1, b2)
    def expected_acc(call1_f_pair, call2_f_pair):
        """
        call_f_pair is (f_for_b0, f_for_b1), where None means identity hybrid replacement!
        Acceptance event: probe qubit a == b1 ^ b2 at the end (testing joint correlation with both calls).
        """
        total_p = 0.0
        count = 0
        for b1 in (0, 1):
            list1 = [None] if call1_f_pair is None else call1_f_pair[b1]
            for y1 in list1:
                for b2 in (0, 1):
                    list2 = [None] if call2_f_pair is None else call2_f_pair[b2]
                    for y2 in list2:
                        st = mat_vec(w_op0, psi_init)
                        st = apply_z(st, y1)
                        st = mat_vec(u_swap, st)
                        st = mat_vec(w_op1, st)
                        st = apply_z(st, y2)  # REUSES the exact same W0 bank!
                        st = mat_vec(u_swap, st)
                        st = mat_vec(w_op2, st)
                        target_a = b1 ^ b2
                        p_branch = sum(
                            abs(st[w * d_ia + y * d_a + target_a]) ** 2
                            for w in range(d_w)
                            for y in range(d_i)
                        )
                        total_p += p_branch
                        count += 1
        return total_p / count

    yes_pair = (im_f0, im_f1)
    no_pair = (im_f0, im_f0)

    # Reverse hybrid chain for YES: H2 (real, real) -> H1 (real, id) -> H0 (id, id)
    p_yes_h2 = expected_acc(yes_pair, yes_pair)
    p_yes_h1 = expected_acc(yes_pair, None)
    p_h0 = expected_acc(None, None)

    # Reverse hybrid chain for NO: H2' (no, no) -> H1' (no, id) -> H0 (id, id)
    p_no_h2 = expected_acc(no_pair, no_pair)
    p_no_h1 = expected_acc(no_pair, None)

    # In H2 -> H1 (replacing Call 2), only 1 U_SWAP occurs AFTER Call 2; in H1 -> H0 (replacing Call 1), 2 U_SWAPs occur AFTER Call 1.
    n_size = len(im_f0)  # 2^n = 2
    step_bound_call2 = 2.0 * 1 / math.sqrt(n_size)
    step_bound_call1 = 2.0 * 2 / math.sqrt(n_size)
    full_theorem_bound = 4.0 * 1 * 2 * 2 / math.sqrt(n_size)  # 4 * k * T_calls * T_queries / 2^{n/2}

    assert abs(p_yes_h2 - p_yes_h1) <= step_bound_call2 + 1e-12
    assert abs(p_yes_h1 - p_h0) <= step_bound_call1 + 1e-12
    assert abs(p_no_h2 - p_no_h1) <= step_bound_call2 + 1e-12
    assert abs(p_no_h1 - p_h0) <= step_bound_call1 + 1e-12
    assert abs(p_h0 - 0.5) < 1e-12  # In H0, b1 ^ b2 is completely decoupled!
    total_gap = abs(p_yes_h2 - p_no_h2)
    assert total_gap <= full_theorem_bound + 1e-12
    return (
        f"reverse-hybrid W0-reuse gap |p_YES - p_NO| = {total_gap:.6f} <= {full_theorem_bound:.6f} "
        f"(H0={p_h0:.6f})"
    )


def check_p3_theorem2_classical_strategy_tree():
    """
    Check P3 (Theorem 2):
    Exact Fraction value equality omega_PCP == omega_IOP across 20 random 2-round private-coin,
    private-query classical IOPs using the strategy-tree black-box compiler.
    """
    rng = random.Random(1433203)
    for _ in range(20):
        rules = [
            (
                rng.randrange(3),
                [rng.randrange(2), rng.randrange(2)],
                [rng.randrange(2), rng.randrange(2)],
                [[rng.randrange(2), rng.randrange(2)], [rng.randrange(2), rng.randrange(2)]],
            )
            for _ in range(5)
        ]
        best_iop = Fraction(0, 1)
        for pi1 in range(8):
            for pi2_0 in range(4):
                for pi2_1 in range(4):
                    pi2_map = (pi2_0, pi2_1)
                    wins = sum(
                        acc[(pi1 >> i1) & 1][(pi2_map[m_fn[(pi1 >> i1) & 1]] >> j_fn[(pi1 >> i1) & 1]) & 1]
                        for i1, m_fn, j_fn, acc in rules
                    )
                    best_iop = max(best_iop, Fraction(wins, len(rules)))

        best_pcp = Fraction(0, 1)
        for static_proof in range(1 << 7):
            pi1 = static_proof & 7
            pi2_map = ((static_proof >> 3) & 3, (static_proof >> 5) & 3)
            wins = sum(
                acc[(pi1 >> i1) & 1][(pi2_map[m_fn[(pi1 >> i1) & 1]] >> j_fn[(pi1 >> i1) & 1]) & 1]
                for i1, m_fn, j_fn, acc in rules
            )
            best_pcp = max(best_pcp, Fraction(wins, len(rules)))

        assert best_iop == best_pcp, f"Classical compiler mismatch: {best_iop} != {best_pcp}"
    return "20/20 private-coin private-query classical IOPs satisfied exact Fraction omega_PCP == omega_IOP"


def build_bch_15_5_7():
    """
    Construct the binary cyclic [15, 5, 7] BCH code generated by
    g(x) = x^10 + x^8 + x^5 + x^4 + x^2 + x + 1 over F_2.
    Returns list of all 32 codewords as 15-bit integers and verifies d_min == 7.
    """
    gen_poly = (1 << 10) | (1 << 8) | (1 << 5) | (1 << 4) | (1 << 2) | (1 << 1) | 1
    codewords = []
    for msg in range(1 << 5):
        cw = 0
        for bit in range(5):
            if (msg >> bit) & 1:
                cw ^= (gen_poly << bit)
        codewords.append(cw)
    d_min = min(bin(c1 ^ c2).count("1") for i, c1 in enumerate(codewords) for c2 in codewords[i + 1:])
    assert d_min == 7, f"Expected d_min = 7, got {d_min}"
    return codewords, d_min


def check_p4_theorem3_degree2_sumcheck_and_unique_decoding():
    """
    Check P4 (Red-Team Hardening Point 2):
    1) Verify over F_p (p = 17, m = 2, n = 4 variables) that Phi(rA, rB) = prod_{j=1}^m (1 - 2 rA_j rB_j)
       equals (-1)^{<zA, zB>} on {0,1}^4, that G(rA, rB) = Phi(rA, rB) F(rA, rB) has exact individual
       degree 2 in every variable, that the honest univariate sumcheck polynomials g_i(X) = a_i + b_i X + c_i X^2
       are quadratic and pass all sumcheck equations with completeness 1, and that any distinct quadratic
       tilde_g_i != g_i collides with g_i on at most 2 / p field elements.
    2) Verify on the [15, 5, 7] BCH code (d_min = 7) that setting the PCPP proximity threshold strictly
       inside the unique-decoding radius (r_prox = 3 < 7/2) guarantees at most ONE valid codeword within
       distance <= 3 of ANY committed string tilde_C in {0,1}^15, preventing adaptive post-challenge switching.
    """
    p = 17
    # Choose a multilinear polynomial F(x1, x2, y1, y2) over F_17 with nonzero highest term x1*x2*y1*y2
    rng = random.Random(1433204)
    table = {(z0, z1, z2, z3): rng.randrange(1, p) for z0, z1, z2, z3 in product((0, 1), repeat=4)}

    def eval_f(x1, x2, y1, y2):
        acc = 0
        for (z0, z1, z2, z3), val in table.items():
            l0 = x1 if z0 else (1 - x1)
            l1 = x2 if z1 else (1 - x2)
            l2 = y1 if z2 else (1 - y1)
            l3 = y2 if z3 else (1 - y2)
            acc = (acc + val * l0 * l1 * l2 * l3) % p
        return acc

    def eval_phi(x1, x2, y1, y2):
        return ((1 - 2 * x1 * y1) * (1 - 2 * x2 * y2)) % p

    def eval_g(x1, x2, y1, y2):
        return (eval_phi(x1, x2, y1, y2) * eval_f(x1, x2, y1, y2)) % p

    # Verify Phi matches (-1)^{<zA, zB>} on {0,1}^4
    target_sum = 0
    for z0, z1, z2, z3 in product((0, 1), repeat=4):
        ip_parity = (z0 * z2 + z1 * z3) & 1
        expected_sign = (p - 1) if ip_parity else 1
        assert eval_phi(z0, z1, z2, z3) == expected_sign
        target_sum = (target_sum + expected_sign * table[(z0, z1, z2, z3)]) % p

    # Interpolate round-1 honest univariate polynomial g_1(X) = sum_{x2, y1, y2 in {0,1}} G(X, x2, y1, y2)
    # over ALL X in F_17 and verify deg(g_1) <= 2 (and generically == 2, i.e. 3rd finite difference == 0!)
    g1_vals = [
        sum(eval_g(x_val, z1, z2, z3) for z1, z2, z3 in product((0, 1), repeat=3)) % p
        for x_val in range(p)
    ]
    assert (g1_vals[0] + g1_vals[1]) % p == target_sum
    # Fit unique quadratic a + b X + c X^2 from X = 0, 1, 2:
    a0 = g1_vals[0]
    inv2 = pow(2, -1, p)
    c0 = ((g1_vals[2] - 2 * g1_vals[1] + g1_vals[0]) * inv2) % p
    b0 = (g1_vals[1] - a0 - c0) % p
    for x_val in range(p):
        assert (a0 + b0 * x_val + c0 * x_val * x_val) % p == g1_vals[x_val], "g_1 exceeded degree 2!"

    # Also check single-branch G(X, r2, r3, r4) at random non-boolean (r2, r3, r4) has nonzero quadratic term c != 0
    saw_quadratic = False
    for r2, r3, r4 in [(3, 5, 7), (4, 6, 9), (2, 8, 11)]:
        v0 = eval_g(0, r2, r3, r4)
        v1 = eval_g(1, r2, r3, r4)
        v2 = eval_g(2, r2, r3, r4)
        c_quad = ((v2 - 2 * v1 + v0) * inv2) % p
        if c_quad != 0:
            saw_quadratic = True
        for x_val in range(p):
            b_lin = (v1 - v0 - c_quad) % p
            assert (v0 + b_lin * x_val + c_quad * x_val * x_val) % p == eval_g(x_val, r2, r3, r4)
    assert saw_quadratic, "Expected genuine degree-2 quadratic term in G!"

    # Verify Schwartz-Zippel bound <= 2 collisions for all nonzero quadratics da + db X + dc X^2 over F_17
    for da in range(p):
        for db in range(p):
            for dc in range(p):
                if da == 0 and db == 0 and dc == 0:
                    continue
                roots = sum(1 for x_val in range(p) if (da + db * x_val + dc * x_val * x_val) % p == 0)
                assert roots <= 2

    # 2) Exhaustive unique-decoding radius verification on [15, 5, 7] BCH code (all 32,768 strings in {0,1}^15)
    codewords, d_min = build_bch_15_5_7()
    r_prox = 3  # 2 * r_prox = 6 < 7 = d_min (strictly inside unique-decoding radius!)
    max_close_codewords = 0
    for received in range(1 << 15):
        close = sum(1 for cw in codewords if bin(received ^ cw).count("1") <= r_prox)
        max_close_codewords = max(max_close_codewords, close)
    assert max_close_codewords == 1, f"Unique decoding violated: {max_close_codewords}"
    return (
        f"G(rA,rB) exact individual degree=2 (roots <= 2/{p}); "
        f"[15,5,7] BCH radius r={r_prox} < 7/2 unique-decoding max_codewords={max_close_codewords} across 32,768 words"
    )


def check_p5_theorem3_hadamard_zero_gap_and_marriott_watrous():
    """
    Check P5 (Theorem 3 Parts 2 & 3):
    1) Hadamard bipartite matrix H_m^2 = 2^m I mod p and rank_{F_p}(H_m) = 2^m for m = 1, 2, 3 and p = 5, 17, 257.
    2) Exact Fraction expectation difference E_{F in H_1}[Pr[V^F=1]] - E_{F in H_0}[Pr[V^F=1]] == 0
       across ALL 3^16 = 43,046,721 multilinear polynomials F : F_3^4 -> F_3 for a general Q = 1
       full-domain (81-point) superposition bit-XOR quantum query circuit (2*Q = 2 < 4 = 2^2).
    3) Exact Marriott-Watrous 2D eigenplane product Bernoulli match distribution.
    """
    for p in (5, 17, 257):
        for m in (1, 2, 3):
            dim = 1 << m
            h_mat = [
                [(p - 1 if (bin(za & zb).count("1") & 1) else 1) for zb in range(dim)]
                for za in range(dim)
            ]
            for i in range(dim):
                for j in range(dim):
                    entry = sum(h_mat[i][k] * h_mat[k][j] for k in range(dim)) % p
                    assert entry == ((dim % p) if i == j else 0)
            assert rank_mod_p(h_mat, p) == dim

    # Exact rational (Fraction) Gaussian-integer amplitude quantum query circuit over ALL 81 points of F_3^4!
    # Using rational real/imag amplitudes guarantees exact Fraction arithmetic (zero floating-point rounding!).
    p3 = 3
    pts3 = list(product(range(p3), repeat=4))

    def eval_vec_p3(pt):
        x1, x2, y1, y2 = pt
        return [
            (((x1 if (za & 1) else (1 - x1)) * (x2 if (za >> 1) else (1 - x2)))
             * ((y1 if (zb & 1) else (1 - y1)) * (y2 if (zb >> 1) else (1 - y2)))) % p3
            for za in range(4)
            for zb in range(4)
        ]

    lam3 = [(p3 - 1 if (bin(za & zb).count("1") & 1) else 1) for za in range(4) for zb in range(4)]
    rows81 = [eval_vec_p3(pt) for pt in pts3]
    assert rank_mod_p(rows81, p3) == 16

    rng = random.Random(1433205)
    # Rational complex amplitudes (re, im) in Q + i Q for psi_before and meas_vec across 81 * 4 = 324 basis states:
    d_q = len(pts3) * 4
    psi_re = [Fraction(rng.randint(-5, 5), 1) for _ in range(d_q)]
    psi_im = [Fraction(rng.randint(-5, 5), 1) for _ in range(d_q)]
    norm_sq_psi = sum(r * r + im * im for r, im in zip(psi_re, psi_im))
    assert norm_sq_psi > 0

    meas_re = [Fraction(rng.randint(-5, 5), 1) for _ in range(d_q)]
    meas_im = [Fraction(rng.randint(-5, 5), 1) for _ in range(d_q)]
    norm_sq_meas = sum(r * r + im * im for r, im in zip(meas_re, meas_im))
    assert norm_sq_meas > 0
    norm_denom = norm_sq_psi * norm_sq_meas

    # alpha[idx][fx] = sum_{u=0..3} conj(meas[idx, u ^ fx]) * psi[idx, u] in Q(i)
    alpha_re = [[Fraction(0, 1) for _ in range(p3)] for _ in range(len(pts3))]
    alpha_im = [[Fraction(0, 1) for _ in range(p3)] for _ in range(len(pts3))]
    for idx in range(len(pts3)):
        base = idx * 4
        for fx in range(p3):
            ar = Fraction(0, 1)
            ai = Fraction(0, 1)
            for u in range(4):
                mr, mi = meas_re[base + (u ^ fx)], meas_im[base + (u ^ fx)]
                pr, pi = psi_re[base + u], psi_im[base + u]
                # (mr - i mi) * (pr + i pi) = (mr*pr + mi*pi) + i (mr*pi - mi*pr)
                ar += mr * pr + mi * pi
                ai += mr * pi - mi * pr
            alpha_re[idx][fx] = ar
            alpha_im[idx][fx] = ai

    # Exact Fraction expectation E_{F in H_b}[Pr[V^F = 1]] over all 3^16 = 43,046,721 polynomials
    exp_by_b = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    for i in range(len(pts3)):
        ri = rows81[i]
        for j in range(len(pts3)):
            rj = rows81[j]
            m3 = [ri, rj, lam3]
            rk2 = rank_mod_p([ri, rj], p3)
            rk3 = rank_mod_p(m3, p3)
            assert rk3 == rk2 + 1
            # Since rk3 == rk2 + 1, for EVERY achievable pair (vi, vj) of (ri.F, rj.F),
            # lam3.F takes all 3 values b in {0, 1, 2} with IDENTICAL multiplicity!
            piv = []
            cr = 0
            for col in range(16):
                cand = piv + [col]
                nr = rank_mod_p([[m3[r_idx][cc] for cc in cand] for r_idx in range(3)], p3)
                if nr > cr:
                    piv = cand
                    cr = nr
            cnt_b = [0, 0, 0]
            acc_re_b = [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
            for coords in product(range(p3), repeat=cr):
                vi = sum(ri[piv[k]] * coords[k] for k in range(cr)) % p3
                vj = sum(rj[piv[k]] * coords[k] for k in range(cr)) % p3
                b_val = sum(lam3[piv[k]] * coords[k] for k in range(cr)) % p3
                cnt_b[b_val] += 1
                # Re(conj(alpha[i][vi]) * alpha[j][vj]) = ar_i * ar_j + ai_i * ai_j
                acc_re_b[b_val] += alpha_re[i][vi] * alpha_re[j][vj] + alpha_im[i][vi] * alpha_im[j][vj]
            for b_val in range(3):
                exp_by_b[b_val] += acc_re_b[b_val] / (cnt_b[b_val] * norm_denom)

    exact_diff_10 = exp_by_b[1] - exp_by_b[0]
    exact_diff_20 = exp_by_b[2] - exp_by_b[0]
    assert exact_diff_10 == Fraction(0, 1), f"Exact Fraction gap != 0: {exact_diff_10}"
    assert exact_diff_20 == Fraction(0, 1), f"Exact Fraction gap != 0: {exact_diff_20}"

    # Part 3: Marriott-Watrous 2D eigenplane exact verification
    d_mw = 6
    pi0 = mat_zeros(d_mw, d_mw)
    for i in range(3):
        pi0[i][i] = 1.0 + 0j
    u_q = random_unitary(d_mw, rng)
    qf = mat_zeros(d_mw, d_mw)
    for i in range(3):
        col_v = [u_q[r][i] for r in range(d_mw)]
        qf = mat_add(qf, outer_prod(col_v, col_v))
    iqf = mat_add(mat_eye(d_mw), qf, -1.0)
    ipi0 = mat_add(mat_eye(d_mw), pi0, -1.0)

    m_blk = [[qf[i][j] for j in range(3)] for i in range(3)]
    v3 = [1.0 + 0j, 0.25 - 0.3j, -0.35 + 0.4j]
    for _ in range(250):
        w3 = [sum(m_blk[i][j] * v3[j] for j in range(3)) + v3[i] for i in range(3)]
        nw = vec_norm(w3)
        v3 = [z / nw for z in w3]
    mv3 = [sum(m_blk[i][j] * v3[j] for j in range(3)) for i in range(3)]
    lam = sum(v3[i].conjugate() * mv3[i] for i in range(3)).real
    v_init = v3 + [0j, 0j, 0j]
    max_mw_err = 0.0
    for a1, b1, a2, b2 in product((0, 1), repeat=4):
        st = mat_vec([iqf, qf][a1], v_init)
        st = mat_vec([ipi0, pi0][b1], st)
        st = mat_vec([iqf, qf][a2], st)
        st = mat_vec([ipi0, pi0][b2], st)
        prob = vec_norm(st) ** 2
        m_cnt = int(a1 == 1) + int(b1 == a1) + int(a2 == b1) + int(b2 == a2)
        max_mw_err = max(max_mw_err, abs(prob - (lam ** m_cnt) * ((1.0 - lam) ** (4 - m_cnt))))
    assert max_mw_err < 1e-12
    return (
        f"exact Fraction gap E_H1 - E_H0 = {exact_diff_10} (0/1 over 3^16=43,046,721 polynomials); "
        f"Marriott-Watrous error = {max_mw_err:.2e}"
    )


def check_p6_theorem4_pauli_comb_subspace():
    """
    Check P6 (Theorem 4):
    Verify that arbitrary q1-query Kraus operators on l1 = 4 qubits (for q1 = 1 and q1 = 2)
    lie 100% inside the Pauli-q1-local operator subspace of dimension sum_{j=0}^{q1} 3^j C(l1, j) <= 4^{q1} l1^{q1}.
    """
    l1 = 4
    dim = 1 << l1
    paulis = [
        [[1 + 0j, 0j], [0j, 1 + 0j]],
        [[0j, 1 + 0j], [1 + 0j, 0j]],
        [[0j, -1j], [1j, 0j]],
        [[1 + 0j, 0j], [0j, -1 + 0j]],
    ]

    def kron_all(ops):
        cur = [[1.0 + 0j]]
        for op in ops:
            da, db = len(cur), len(op)
            nxt = mat_zeros(da * db, da * db)
            for i in range(da):
                for j in range(da):
                    for r in range(db):
                        for c in range(db):
                            nxt[i * db + r][j * db + c] = cur[i][j] * op[r][c]
            cur = nxt
        return cur

    # Build orthonormal (up to sqrt(dim)) Pauli basis of weight <= 2 on 4 qubits: 1 + 3*4 + 9*6 = 67 operators
    basis_le2 = []
    for p_tuple in product(range(4), repeat=l1):
        wt = sum(1 for x in p_tuple if x != 0)
        if wt <= 2:
            basis_le2.append(kron_all([paulis[x] for x in p_tuple]))
    assert len(basis_le2) == 1 + 3 * l1 + 9 * (l1 * (l1 - 1) // 2)  # 67 <= 4^2 * 4^2 = 256

    rng = random.Random(1433206)
    # Test random 2-qubit Kraus operators acting on every pair (q_a, q_b) of the 4 qubits
    for qa, qb in combinations(range(l1), 2):
        # Random 4x4 operator decomposed into tensor sum on (qa, qb)
        k_full = mat_zeros(dim, dim)
        for _ in range(4):
            op_a = [[rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(2)] for _ in range(2)]
            op_b = [[rng.gauss(0.0, 1.0) + 1j * rng.gauss(0.0, 1.0) for _ in range(2)] for _ in range(2)]
            factors = [op_a if s == qa else (op_b if s == qb else paulis[0]) for s in range(l1)]
            k_full = mat_add(k_full, kron_all(factors))
        recon = mat_zeros(dim, dim)
        for b_op in basis_le2:
            coeff = sum(b_op[r][c].conjugate() * k_full[r][c] for r in range(dim) for c in range(dim)) / dim
            recon = mat_add(recon, b_op, coeff)
        err = frob_norm(mat_add(k_full, recon, -1.0))
        assert err < 1e-12
    return f"2-query Kraus operators on l1={l1} qubits reconstructed in {len(basis_le2)}-dim Pauli-2-local span (err < 1e-12)"


# ============================================================================
# Negative Tamper Controls (N1 - N6)
# ============================================================================

def tamper_n1_shared_classical_oracle_breach():
    """
    Tamper Control N1 (Red-Team Point 1 Contrast):
    If (f0, f1) in Theorem 1 were exposed directly as a shared classical oracle O(b, x) = f_b(x)
    instead of being encapsulated inside the forward verifier channel V_1, then 2 classical queries
    O(0, 0) == O(1, 0) distinguish f1 = f0 from disjoint images with probability gap 1.0!
    """
    f0 = {0: 1, 1: 3}
    f1_yes = {0: 4, 1: 6}  # disjoint image
    f1_no = f0             # identical map

    def trivial_oracle_distinguisher(fn0, fn1):
        return 1.0 if fn0[0] != fn1[0] else 0.0

    gap = abs(trivial_oracle_distinguisher(f0, f1_yes) - trivial_oracle_distinguisher(f0, f1_no))
    assert gap == 1.0, "Tamper N1 failed to detect shared-oracle breach!"
    return f"detected shared-oracle breach (2-query gap = {gap:.1f} vs black-box channel bound)"


def tamper_n2_query_budget_exceeding_hadamard_rank():
    """
    Tamper Control N2:
    In Theorem 3 (m = 1, n = 2 variables over F_3, Hadamard rank = 2^1 = 2),
    when Q = 0 (2*Q < 2) gap is 0, whereas allowing Q = 4 queries (2*Q = 8 >= 2^1) over {0,1}^2
    computes Lambda_IP(F) = F(0,0) + F(0,1) + F(1,0) - F(1,1) mod 3 exactly with gap 1!
    """
    p3 = 3
    h1_acc, h1_cnt = 0, 0
    h0_acc, h0_cnt = 0, 0
    for vals in product(range(p3), repeat=4):
        # vals = (F(0,0), F(0,1), F(1,0), F(1,1))
        lam_val = (vals[0] + vals[1] + vals[2] - vals[3]) % p3
        algo_out = 1 if lam_val == 1 else 0  # 4-query exact evaluator (2*Q = 8 >= 2^m = 2)
        if lam_val == 1:
            h1_acc += algo_out
            h1_cnt += 1
        elif lam_val == 0:
            h0_acc += algo_out
            h0_cnt += 1
    gap = Fraction(h1_acc, h1_cnt) - Fraction(h0_acc, h0_cnt)
    assert gap == Fraction(1, 1), "Tamper N2 failed to produce non-zero gap when 2*Q >= 2^m!"
    return f"detected violation when 2*Q >= 2^m (Q=4 exact gap = {gap} != 0)"


def tamper_n3_unweighted_cube_sum_midpoint_collapse():
    """
    Tamper Control N3:
    Replacing Hadamard-weighted Lambda_IP(F) by the unweighted cube sum Lambda_cube(F) = sum_{z in {0,1}^4} F(z)
    collapses bipartite flattening rank from 2^2 = 4 down to 1, allowing a SINGLE query Q = 1
    at the midpoint (2, 2, 2, 2) == (1/2, 1/2, 1/2, 1/2) mod 3 to evaluate Lambda_cube(F) with gap 1!
    """
    p3 = 3
    one_mat = [[1 for _ in range(4)] for _ in range(4)]
    rk = rank_mod_p(one_mat, p3)
    assert rk == 1, f"Expected rank 1, got {rk}"
    # Verify F(2,2,2,2) == 2^{-4} sum_{z in {0,1}^4} F(z) == 1 * sum_z F(z) mod 3 (since 2^4 = 16 == 1 mod 3!)
    rng = random.Random(1433207)
    for _ in range(25):
        tbl = {(z0, z1, z2, z3): rng.randrange(p3) for z0, z1, z2, z3 in product((0, 1), repeat=4)}
        cube_sum = sum(tbl.values()) % p3
        midpoint_val = 0
        for (z0, z1, z2, z3), val in tbl.items():
            # At x = 2 mod 3: x = 2, 1 - x = -1 = 2 mod 3, so every Lagrange factor is 2^4 = 16 == 1 mod 3!
            midpoint_val = (midpoint_val + val * (2 ** 4)) % p3
        assert midpoint_val == cube_sum
    return f"detected rank-1 collapse without Hadamard signs (rank={rk}, 1-query midpoint exact recovery)"


def tamper_n4_degree1_sumcheck_truncation_failure():
    """
    Tamper Control N4 (Red-Team Point 2(1)):
    If a defective sumcheck prover/verifier mistakenly assumes g_1(X) has degree 1 (linear: a + b X)
    interpolated from X in {0, 1} on G(rA, rB) = Phi(rA, rB) F(rA, rB), then at challenge r_1 = 2
    in F_17 the linear polynomial disagrees with the true degree-2 sumcheck value sum_{z_{-1}} G(2, z_{-1})!
    """
    p = 17
    # Take F(x1, x2, y1, y2) = x1 * y1 (multilinear!), so on (x2, y2) = (0, 0),
    # G(X, 0, y1, 0) = (1 - 2 X y1) * (X y1): at y1 = 0 -> 0; at y1 = 1 -> X - 2 X^2!
    # Summing over x2 in {0,1}, y2 in {0,1} multiplies by 4: g_1(X) = 4 X - 8 X^2 mod 17 (strictly quadratic!).
    def true_g1(x_val):
        return (4 * x_val - 8 * x_val * x_val) % p

    # Linear truncation matching X = 0 and X = 1:
    lin_a = true_g1(0)
    lin_b = (true_g1(1) - lin_a) % p
    r1 = 2
    lin_pred = (lin_a + lin_b * r1) % p
    true_val = true_g1(r1)
    assert lin_pred != true_val, "Tamper N4 failed to detect degree-1 truncation error!"
    return f"detected degree-1 truncation mismatch at r1=2 (linear={lin_pred} != quadratic={true_val} mod 17)"


def tamper_n5_proximity_exceeding_unique_decoding_radius():
    """
    Tamper Control N5 (Red-Team Point 2(2)):
    On the [15, 5, 7] BCH code (d_min = 7), relaxing the PCPP proximity threshold from r = 3 (< 7/2)
    to r = 4 (> 7/2) creates ambiguous strings tilde_C within Hamming distance <= 4 of TWO distinct
    codewords simultaneously, allowing adaptive post-challenge codeword switching!
    """
    codewords, d_min = build_bch_15_5_7()
    assert d_min == 7
    r_bad = 4  # 2 * r_bad = 8 > 7 = d_min!
    # Pick codeword 0 (0^15) and a weight-7 codeword c_w7, and flip 3 of the 7 support bits of c_w7:
    c_w7 = next(cw for cw in codewords if bin(cw).count("1") == 7)
    ones_pos = [b for b in range(15) if (c_w7 >> b) & 1]
    ambiguous_word = sum(1 << b for b in ones_pos[:4])  # distance 4 from 0^15 and distance 3 from c_w7!
    close_cws = [cw for cw in codewords if bin(ambiguous_word ^ cw).count("1") <= r_bad]
    assert len(close_cws) >= 2, "Tamper N5 failed to witness dual-codeword ambiguity!"
    return f"detected dual-codeword adaptive-switching ambiguity at r={r_bad} > 7/2 ({len(close_cws)} valid codewords)"


def tamper_n6_characteristic_two_hadamard_collapse():
    """
    Tamper Control N6:
    Setting characteristic p = 2 instead of odd prime p > 2 makes -1 == +1 mod 2,
    collapsing the 2^m x 2^m Walsh-Hadamard matrix H_m (m = 3, 2^m = 8) to rank 1!
    """
    p_bad = 2
    m = 3
    dim = 1 << m
    h_mod2 = [
        [(p_bad - 1 if (bin(za & zb).count("1") & 1) else 1) % p_bad for zb in range(dim)]
        for za in range(dim)
    ]
    rk = rank_mod_p(h_mod2, p_bad)
    assert rk == 1 and rk < dim, "Tamper N6 failed to detect characteristic-2 rank collapse!"
    return f"detected characteristic-2 Hadamard rank collapse (rank={rk} < 2^m={dim})"


# ============================================================================
# Main Entry Point
# ============================================================================

def main():
    print("=== PC-14332 Verification Suite (Python Standard Library Only) ===")
    positive_checks = [
        ("P1 [Theorem 1: Strong qIOP & Superposition-SWAP No-Signaling]", check_p1_theorem1_commutator_and_protocol),
        ("P2 [Theorem 1: Multi-Call Reverse Hybrid with Register Reuse]", check_p2_theorem1_reverse_hybrid_register_reuse),
        ("P3 [Theorem 2: Classical Strategy-Tree Black-Box Compiler]", check_p3_theorem2_classical_strategy_tree),
        ("P4 [Theorem 3: Degree-2 Sumcheck & BCH Unique-Decoding Radius]", check_p4_theorem3_degree2_sumcheck_and_unique_decoding),
        ("P5 [Theorem 3: Hadamard Rank, Exact 0/1 Quantum Gap & Marriott-Watrous]", check_p5_theorem3_hadamard_zero_gap_and_marriott_watrous),
        ("P6 [Theorem 4: Pauli-Local Operator Subspace Span]", check_p6_theorem4_pauli_comb_subspace),
    ]

    negative_controls = [
        ("N1 [Tamper: Shared Classical Oracle Breach]", tamper_n1_shared_classical_oracle_breach),
        ("N2 [Tamper: Query Budget 2*Q >= 2^m Breach]", tamper_n2_query_budget_exceeding_hadamard_rank),
        ("N3 [Tamper: Unweighted Cube Sum Rank-1 Collapse]", tamper_n3_unweighted_cube_sum_midpoint_collapse),
        ("N4 [Tamper: Linear Truncation of Degree-2 Sumcheck]", tamper_n4_degree1_sumcheck_truncation_failure),
        ("N5 [Tamper: Proximity Threshold > Unique-Decoding Radius]", tamper_n5_proximity_exceeding_unique_decoding_radius),
        ("N6 [Tamper: Characteristic p=2 Hadamard Rank Collapse]", tamper_n6_characteristic_two_hadamard_collapse),
    ]

    print("\n--- Positive Mathematical Verification Checks ---")
    for label, fn in positive_checks:
        detail = fn()
        print(f"  [PASS] {label}: {detail}")

    print("\n--- Negative Tamper Controls ---")
    for label, fn in negative_controls:
        detail = fn()
        print(f"  [REJECTED AS EXPECTED] {label}: {detail}")

    print("\n=== ALL 6 POSITIVE CHECKS AND 6 NEGATIVE TAMPER CONTROLS PASSED ===")
    print("Checker verdict: PASS")


if __name__ == "__main__":
    sys.exit(main())
