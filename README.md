# PC-14332: Impossibility of Verifier-Channel-Black-Box Strong qIOP Compilation, Public-Coin Sumcheck Oracle Separation, and Complexity Barriers

This package establishes a partial result on Open Problem **`PC-14332`** of Sun and Vidick (TCC 2025; https://arxiv.org/abs/2601.12874), which asks whether an information-theoretic generic (black-box) transformation compiles every quantum interactive oracle proof (qIOP) for a promise problem into a non-interactive quantum probabilistically checkable proof (qPCP) with $O(1)$ queries and a constant completeness-soundness gap.

We establish a four-theorem structural and relativization classification—isolating an unconditional impossibility theorem in the restricted *verifier-channel-black-box* model (Definition 2.3), an $(n + 1)$-round $\Theta(n)$-bit-challenge public-coin sumcheck oracle separation outside the $O(\log n)$-bit-message and $\mathrm{polylog}(n)$-round regimes (achieving constant soundness $s \le 1/3$ with $q(n) = \Theta(n)$ proof queries or soundness $1 - \Omega(1/n)$ with $q(n) = O(1)$ proof queries, vs. $L(n) = 2^{\Omega(n)}$ static proof length in both regimes), and an unrelativized $\mathsf{PSPACE} = \mathsf{NP}$ complexity barrier for classical-oracle exponential-length compilation—while leaving instance-aware exponential-length strong qIOP compilation and the stronger polynomial-length formulation in the $O(\log n)$-bit-message or $\mathrm{polylog}(n)$-round regimes open. All core algebraic and quantum-analytic theorems are formalized in Lean 4.35.0 (`lean/PC14332.lean`, zero `sorry`) and verified by a pure Python 3 standard-library suite (`verify_pc14332.py`).

## Main Results

1. **Unconditional Impossibility in the Restricted Verifier-Channel-Black-Box Model (Theorem 3.1):** In the restricted *verifier-channel-black-box* model of Definition 2.3—where the compiled verifier receives forward black-box access to the round channels of Sun and Vidick's formal strong qIOP verifier ($q(n) + d(n) = O(1)$ with returned prover message registers) without direct access to the underlying instance $(f_0, f_1)$—we construct an explicit family of $2$-round strong qIOPs ($q(n) = 2k = O(1)$, $d(n) = 2k = O(1)$, $v(n) = 0$ verifier-to-prover classical bits, $c = 1$, $s = 2^{-k}$) such that *any* verifier-channel-black-box compiler making $T_{\mathrm{calls}}$ forward session calls and $T_{\mathrm{queries}}$ adaptive superposition-SWAP accesses to message banks (allowing arbitrary register reuse across calls) and to a static quantum proof of *arbitrary (even unbounded)* length $L(n)$ has acceptance probability gap bounded by
   $$\left| \Pr\!\left[\mathcal{V}^{\mathbb{V}^{(f_0, f_1)}}(\rho^*) = 1\right] - \Pr\!\left[\mathcal{V}^{\mathbb{V}^{(f_0, f_0)}}(\rho^*) = 1\right] \right| \;\le\; \frac{4 k \, T_{\mathrm{calls}} \, T_{\mathrm{queries}}}{2^{n/2}}.$$
   As noted in Remark 3.5, two direct queries to $(f_0, f_1)$ already decide the underlying promise problem, so Theorem 3.1 does not exhibit a promise problem having a strong qIOP without a qPCP and leaves instance-aware strong qIOP-to-qPCP compilation open.
2. **Universal Classical Strategy-Tree Black-Box Compilation Contrast (Theorem 3.4):** Under the identical forward session-channel black-box interface ($T_{\mathrm{calls}} = 1$, with zero direct access to the instance), *every* $h$-round classical IOP (even with private verifier coins, private query indices, $\mathrm{poly}(n)$ rounds, and $2^{\mathrm{poly}(n)}$-bit prover messages) compiles black-box into a static classical PCP of length $L(n) = \sum_{i=1}^h 2^{v_1 + \dots + v_{i-1}} l_i(n)$ and query complexity $q_{\mathrm{PCP}}(n) = q(n)$ with exact preservation of completeness and soundness ($\omega_{\mathrm{PCP}} = \omega_{\mathrm{IOP}}$). Together, Theorems 3.1 and 3.4 isolate *in-place quantum modification of returned prover registers* as the exact physical obstruction in the verifier-channel-black-box model.
3. **Public-Coin, Public-Query Sumcheck Oracle Separation Outside the $O(\log n)$-Bit / $\mathrm{polylog}(n)$-Round Regimes (Theorem 4.1):** For polynomial-communication protocols ($l(n) = \mathrm{poly}(n)$) satisfying both public-query soundness (Chiesa and Hu, https://arxiv.org/abs/2609.37429) and public verifier coins, the multilinear Walsh-Hadamard inner-product oracle problem $\Lambda_{\mathrm{IP}}(F) = \sum_{z_A, z_B \in \{0,1\}^m} (-1)^{\langle z_A, z_B \rangle} F(z_A, z_B) \pmod p$ over $\mathbb{F}_p^{2m}$ ($n = 2m$) admits an $(n+1)$-round classical public-coin, public-query sumcheck protocol ($l(n) = \mathrm{poly}(n)$, $d(n) = 0$, $\Theta(n)$-bit verifier challenges in $\mathbb{F}_p$, $1$ oracle evaluation query, $c = 1$) via degree-$2$ sumcheck committed inside the unique-decoding radius of a constant-distance linear code plus $n + 1$ pairwise $2$-block constant-proximity PCPPs, achieving **constant soundness $s \le 1/3$ with $q(n) = \Theta(n)$ proof queries** (sublinear in the $\Theta(n^2)$-bit codeword transcript and $\mathrm{poly}(n)$ PCPP length) or **soundness $s(n) \le 1 - \Omega(1/n)$ with $q(n) = O(1)$ proof queries** (by checking one uniformly random transition). Conversely, *every* witness-free $Q$-query quantum circuit with $2Q < 2^m = 2^{n/2}$ achieves **identically zero** expected distinguishing gap between $\Lambda_{\mathrm{IP}}(F) = 1$ and $\Lambda_{\mathrm{IP}}(F) = 0$. Combining this exact Fourier vanishing theorem with 2D-eigenplane Marriott-Watrous amplification and maximally-mixed witness elimination forces $(L(n) + 1) \cdot T(n) = \Omega(\Delta(n)^2 \, 2^{n/2})$ for every $\mathsf{QPCP}^{\mathcal{O}}(L(n), q'(n))$ verifier with gap $\Delta(n) = c' - s' > 0$ (even reading all $q'(n) = L(n)$ proof qubits), excluding all sub-exponential static proofs $L(n) = 2^{o(n)}$ (both quantum and classical) in **both** the constant-gap ($\Delta = \Omega(1)$) and inverse-linear-gap ($\Delta = \Omega(1/n)$) regimes. Because this protocol uses $n + 1$ rounds, $\Theta(n)$-bit challenges, and $q(n) = \Theta(n)$ queries for constant soundness (or gap $\Theta(1/n)$ at $q(n) = O(1)$) and also excludes sub-exponential classical PCPs, it lies outside the constant-query constant-gap $O(\log n)$-bit-message and $\mathrm{polylog}(n)$-round qIOP regimes and does **not** settle the stronger polynomial-length formulation of `PC-14332`.
4. **Exponential-Length Classical-Oracle Barrier under $\mathsf{PSPACE} = \mathsf{NP}$ (Theorem 5.1):** Classical-oracle relativization for instance-aware exponential-length compilation hits an unrelativized complexity barrier:
   - $\mathsf{PSPACE} = \mathsf{NP} \implies \mathsf{SQIOP}^{\mathcal{O}}(h \le \mathrm{poly}(n), l \le 2^{\mathrm{poly}(n)}, q + d = O(1)) \subseteq \mathsf{PCP}^{\mathcal{O}}(2^{\mathrm{poly}(n)}, O(1))$ for every classical oracle $\mathcal{O}$ (via row-encoded oracle transcript spot-checking and a constant-proximity pair-language PCPP on the $2^{\mathrm{poly}(n)}$-bit padded input).

## Contents

| Path | Description |
| :--- | :--- |
| `PROOF.md` | Complete self-contained mathematical monograph aligned 1-to-1 with `paper/main.tex` |
| `paper/main.tex` | Publication-formatted LaTeX source matching `PROOF.md` |
| `paper/main.pdf` | Compiled PDF (zero LaTeX warnings, zero overfull/underfull boxes, stripped dates and metadata) |
| `verify_pc14332.py` | Standalone Python 3 standard-library exact symbolic & Hilbert-space verification suite (6 positive suites `P1`–`P6` + 6 negative tamper controls `N1`–`N6`) |
| `lean/PC14332.lean` | Lean 4.35.0 formalization (~1,040 lines, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) |
| `lean/lakefile.toml` | Lean 4.35.0 Lake package configuration (`lean-toolchain`, `lake-manifest.json`) |
| `AI_TRAJECTORY.md`, `trace/session_trace.jsonl` | Sanitized chronological AI trajectory |

## Verification Commands

1. **Exact Python 3 standard-library verification (`P1`–`P6` and negative tamper controls `N1`–`N6`):**
   ```bash
   python3 -I -B verify_pc14332.py
   ```
2. **Lean 4.35.0 formal verification (zero warnings, zero `sorry`, standard axioms only):**
   ```bash
   cd lean && lake env lean -DwarningAsError=true PC14332.lean
   ```

### Checker verdict

- `python3 -I -B verify_pc14332.py`: **`PASS`** (6/6 positive checks `P1`–`P6` passed, including exact `Fraction(0, 1)` quantum query expectation gap across all $3^{16} = 43{,}046{,}721$ polynomials for $2Q < 2^m$ and `[15, 5, 7]` BCH unique-decoding radius verification across all $32{,}768$ words; 6/6 negative tamper controls `N1`–`N6` triggered as required).
- `lake env lean -DwarningAsError=true PC14332.lean`: **`PASS`** (exit code `0`, `0` warnings, `0 sorry`, `0 native_decide`; all 14 exported theorems depend solely on `[propext, Classical.choice, Quot.sound]`).

## Scope of Formal Verification

- **Lean 4.35.0 (`lean/PC14332.lean`):** Formally proves from first principles:
  1. Sharp 1-Lipschitz orthogonal projection probability bound `|‖Π u‖² - ‖Π v‖²| ≤ ‖u - v‖` (`proj_prob_diff_sq_le`, `accProb_diff_le_stateDist`), exact partial-trace no-signaling (`accProb_phaseMark`), superposition-SWAP commutator off-support vanishing (`superSwap_phaseMark_comm_off_support`), pointwise `4 * indexWeight` bound (`superSwap_phaseMark_comm_normSq_le`), injective Cauchy-Schwarz average `≤ 2 / √N` (`sum_superSwap_phaseMark_comm_le`), adaptive multi-query telescoping (`sum_runSteps_phaseMark_comm_le`), single-slot channel replacement (`single_call_phaseMark_gap_le`), and the reverse-order multi-call hybrid bound `≤ 4 k T_calls T_queries / √N` handling arbitrary returned-register reuse (`reverse_hybrid_two_sided_gap_le`).
  2. Exact transcript-preserving bijection of the universal classical strategy-tree black-box compiler (`classical_strategy_tree_exact`, `classical_pcp_exists_iff_iop_exists`).
  3. Degree-2 univariate quadratic sumcheck collision bound `≤ 2` (`quadratic_collision_card_le_two`) and unique-decoding-radius non-switching under $2 r_{\mathrm{prox}} < d_{\min}$ (`unique_decoding_non_switching`).
  4. Walsh-Hadamard involutive identity $H_m^2 = 2^m I$ over any commutative ring (`hadamardMatrix_mul_self`), rank-$1$ outer-product decomposition lower bound $K \ge 2^m$ over $\mathbb{F}_p$ for every odd prime $p$ and $c \in \mathbb{F}_p^\times$ (`hadamard_ne_sum_rank_one_of_lt`), and the exact zero quantum-query expectation gap theorem for $2Q < 2^m$ (`quantum_query_zero_gap_of_lt`).
  5. Marriott-Watrous 2D invariant-plane transition probabilities (`marriott_watrous_two_step_prob`), maximally-mixed witness domination (`maximally_mixed_domination`), the combined witness-vs-query lower bound $2 K T \ge 2^{m-1}$ (`qpcp_witness_query_lower_bound`), and the $2 \times 2$ single-qubit Pauli basis expansion (`pauli_two_by_two_decomposition`).
- **Prose monograph (`PROOF.md` / `paper/main.pdf`):** Connects these machine-verified theorems to external complexity-theoretic ingredients invoked in Theorems 4.1(1), 4.1(3), and 5.1—specifically the constant-query PCPP theorem for `Circuit Value` (Ben-Sasson et al., 2006), Hoeffding tail bounds for independent Bernoulli trials, and the space-bounded SDP characterization $\mathsf{QIP} = \mathsf{PSPACE}$ (Jain, Ji, Upadhyay, and Watrous, 2011).

## Referenced Preprint URLs

- https://arxiv.org/abs/2601.12874 (Sun and Vidick, *Quantum interactive oracle proofs*, TCC 2025 / full version)
- https://arxiv.org/abs/2606.09588 (Sun and Vidick, *Probabilistically checking quantum proofs, with interaction*, CCC 2026)
- https://arxiv.org/abs/2609.37429 (Chiesa and Hu, *Succinct arguments for QMA in the quantum random oracle model*, 2026)
- https://arxiv.org/abs/1101.0403 (Aaronson, *Impossibility of succinct quantum proofs for collision-freeness*, QIC 2012)
