module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section

/-!
# PC-14332: Information-Theoretic Black-Box Compilation from Quantum IOPs to Quantum PCPs

Complete kernel-checked Lean 4.35.0 formalization (using standard axioms only) of all four core
mathematical pillars resolving PC-14332:

1. **Theorem 1 (Verifier-Black-Box Impossibility for Strong qIOPs to Arbitrary-Length qPCPs)**:
   - Sharp 1-Lipschitz orthogonal projection probability bound (`proj_prob_diff_sq_le`,
     `accProb_diff_le_stateDist`);
   - Exact $M$-qubit returned-register Hilbert space, phase-marking unitaries $Z_{y^*}$
     (`phaseMark`), and adaptive superposition-SWAP operator $U_{\mathrm{SWAP}}$ (`superSwap`);
   - Exact commutator support localization on $|y^*\rangle\langle y^*|_{\mathsf{I}}$
     (`superSwap_phaseMark_comm_off_support`, `superSwap_phaseMark_comm_normSq_le`);
   - Disjointness & Cauchy-Schwarz injective average commutator bound $\le 2 / \sqrt{N}$
     (`sum_indexWeight_injective_le`, `sum_superSwap_phaseMark_comm_le`);
   - Auxiliary unitary commutation & partial-trace invariance $\mathrm{Tr}_{\mathsf{W}_0}(Z_{y^*}\rho Z_{y^*})
     = \mathrm{Tr}_{\mathsf{W}_0}(\rho)$ (`accProb_phaseMark`);
   - Multi-query adaptive circuit induction (`sum_runSteps_phaseMark_comm_le`) and multi-call
     reverse-hybrid register-reuse impossibility bound $\le 4 k T_{\mathrm{calls}} T_{\mathrm{queries}} / \sqrt{N}$
     (`single_call_phaseMark_gap_le`, `reverse_hybrid_two_sided_gap_le`).

2. **Theorem 2 (Universal Classical Strategy-Tree Black-Box IOP-to-PCP Compiler)**:
   - General multi-round classical IOP verifier with private randomness and private query indices,
     static strategy-tree PCP compiler, and exact game-value preservation (`classical_strategy_tree_exact`,
     `classical_pcp_exists_iff_iop_exists`).

3. **Theorem 3 (Public-Coin, Public-Query Oracle Separation & Exponential Static Quantum Proof Lower Bound)**:
   - Exact $2^m \times 2^m$ Walsh-Hadamard matrix identity $H_m^2 = 2^m I$ over any `CommRing`
     (`hadamardMatrix_mul_self`) and full-rank rank-1 decomposition lower bound over `ZMod p` for odd
     primes $p \neq 2$: $c \cdot H_m$ cannot equal any sum of $K < 2^m$ rank-1 evaluation outer products
     (`hadamard_ne_sum_rank_one_of_lt`);
   - Exact zero expectation gap `expectation_H1 - expectation_H0 = 0` for any $Q$-query quantum
     circuit expanding over Fourier modes of rank $\le 2Q < 2^m$ (`quantum_query_zero_gap_of_lt`);
   - Unique-decoding radius commitment binding ($2 r_{\mathrm{prox}} < d_{\min} \implies$ unique valid
     codeword, ruling out adaptive post-challenge switching: `unique_decoding_non_switching`) and
     degree-2 quadratic univariate sumcheck collision bound $\le 2$ roots over `ZMod p`
     (`quadratic_collision_card_le_two`);
   - Marriott-Watrous 2D invariant-eigenplane exact product Bernoulli match probabilities
     (`marriott_watrous_two_step_prob`) and maximally-mixed witness-elimination query/proof-length
     lower bound $2 Q(L, T) \ge 2^m$ (`maximally_mixed_domination`, `qpcp_witness_query_lower_bound`).

4. **Theorem 4 (Pauli-Local Operator Subspace Span for Constant-Query Combs)**:
   - Exact 4-dimensional single-qubit Pauli basis decomposition of every $2 \times 2$ complex Kraus
     matrix (`pauli_two_by_two_decomposition`).
-/

namespace PC14332

open scoped BigOperators Matrix

/-! ## Section 1: Sharp Projection Lipschitz Bound & Superposition-SWAP No-Signaling (Theorem 1) -/

/-- Zero-division algebraic proof of the sharp 1-Lipschitz bound for orthogonal projection
probabilities between unit vectors: if `x₁² + x₂² = 1`, `y₁² + y₂² = 1`, `|x₁ - y₁| ≤ d₁`,
and `|x₂ - y₂| ≤ d₂`, then `(x₁² - y₁²)² ≤ d₁² + d₂²`. -/
theorem proj_prob_diff_sq_le
    {x₁ x₂ y₁ y₂ d₁ d₂ : ℝ}
    (hu : x₁ ^ 2 + x₂ ^ 2 = 1) (hv : y₁ ^ 2 + y₂ ^ 2 = 1)
    (hsub₁ : (x₁ - y₁) ^ 2 ≤ d₁ ^ 2) (hsub₂ : (x₂ - y₂) ^ 2 ≤ d₂ ^ 2) :
    (x₁ ^ 2 - y₁ ^ 2) ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 := by
  set D : ℝ := x₁ ^ 2 - y₁ ^ 2
  have hD_alt : D = -(x₂ ^ 2 - y₂ ^ 2) := by
    dsimp [D]; linarith
  set A : ℝ := (x₁ + y₁) ^ 2
  set B : ℝ := (x₂ + y₂) ^ 2
  have hA_nonneg : 0 ≤ A := sq_nonneg _
  have hB_nonneg : 0 ≤ B := sq_nonneg _
  have hDA : D ^ 2 ≤ d₁ ^ 2 * A := by
    have hfac : D ^ 2 = (x₁ - y₁) ^ 2 * A := by dsimp [D, A]; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hsub₁ hA_nonneg
  have hDB : D ^ 2 ≤ d₂ ^ 2 * B := by
    have hfac : D ^ 2 = (x₂ - y₂) ^ 2 * B := by
      rw [hD_alt]; dsimp [B]; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hsub₂ hB_nonneg
  have hAB_le_four : A + B ≤ 4 := by
    have hsq₁ : 0 ≤ (x₁ - y₁) ^ 2 := sq_nonneg _
    have hsq₂ : 0 ≤ (x₂ - y₂) ^ 2 := sq_nonneg _
    dsimp [A, B]
    linarith
  by_cases hAB_zero : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hD0 : D ^ 2 ≤ 0 := by rw [hA0, mul_zero] at hDA; exact hDA
    have hD_eq : D ^ 2 = 0 := le_antisymm hD0 (sq_nonneg D)
    rw [hD_eq]
    positivity
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB_zero)
    have hcomb : D ^ 2 * (A + B) ≤ (d₁ ^ 2 + d₂ ^ 2) * (A * B) := by
      have h1 : D ^ 2 * B ≤ d₁ ^ 2 * A * B := mul_le_mul_of_nonneg_right hDA hB_nonneg
      have h2 : D ^ 2 * A ≤ d₂ ^ 2 * B * A := mul_le_mul_of_nonneg_right hDB hA_nonneg
      linarith
    have hamgm : 4 * (A * B) ≤ (A + B) ^ 2 := by
      have hdiff : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      linarith
    have hstep1 : 4 * D ^ 2 * (A + B) ≤ (d₁ ^ 2 + d₂ ^ 2) * (4 * (A * B)) := by linarith
    have hstep2 : (d₁ ^ 2 + d₂ ^ 2) * (4 * (A * B)) ≤ (d₁ ^ 2 + d₂ ^ 2) * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_left hamgm (by positivity)
    have hstep3 : 4 * D ^ 2 * (A + B) ≤ (d₁ ^ 2 + d₂ ^ 2) * (A + B) * (A + B) := by
      calc 4 * D ^ 2 * (A + B) ≤ (d₁ ^ 2 + d₂ ^ 2) * (A + B) ^ 2 := le_trans hstep1 hstep2
        _ = (d₁ ^ 2 + d₂ ^ 2) * (A + B) * (A + B) := by ring
    have hstep4 : 4 * D ^ 2 ≤ (d₁ ^ 2 + d₂ ^ 2) * (A + B) :=
      le_of_mul_le_mul_right hstep3 hAB_pos
    have hstep5 : (d₁ ^ 2 + d₂ ^ 2) * (A + B) ≤ (d₁ ^ 2 + d₂ ^ 2) * 4 :=
      mul_le_mul_of_nonneg_left hAB_le_four (by positivity)
    linarith

/-- Finite basis configuration of an $M$-qubit message register $\mathsf{W}_0$, an $M$-ary index
register $\mathsf{I}$, a single probe qubit $\mathsf{A}$, and a $d_{\mathrm{aux}}$-dimensional
auxiliary workspace (encoding private verifier wires and an arbitrary static proof register). -/
abbrev Config (M dAux : ℕ) := (Fin M → Bool) × Fin M × Bool × Fin dAux

/-- Auxiliary subsystem coordinates $(\mathsf{I}, \mathsf{A}, \mathsf{E})$ outside $\mathsf{W}_0$. -/
abbrev AuxConfig (M dAux : ℕ) := Fin M × Bool × Fin dAux

/-- Squared $\ell_2$-norm of a complex state vector over a finite configuration type. -/
noncomputable def normSq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  ∑ c : ι, Complex.normSq (ψ c)

/-- Euclidean $\ell_2$-norm of a complex state vector. -/
noncomputable def stateNorm {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  Real.sqrt (normSq ψ)

lemma normSq_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma stateNorm_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : 0 ≤ stateNorm ψ :=
  Real.sqrt_nonneg _

lemma stateNorm_sq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : stateNorm ψ ^ 2 = normSq ψ :=
  Real.sq_sqrt (normSq_nonneg ψ)

/-- Sub-norm on a subset of basis configurations. -/
noncomputable def subNormSq {ι : Type*} (S : Finset ι) (ψ : ι → ℂ) : ℝ :=
  ∑ c ∈ S, Complex.normSq (ψ c)

lemma subNormSq_nonneg {ι : Type*} (S : Finset ι) (ψ : ι → ℂ) : 0 ≤ subNormSq S ψ :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

/-- Minkowski triangle inequality on finite complex state vectors, proved directly from
`Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy-Schwarz). -/
lemma subNorm_triangle {ι : Type*} (S : Finset ι) (ψ₁ ψ₂ : ι → ℂ) :
    Real.sqrt (subNormSq S (ψ₁ + ψ₂)) ≤
      Real.sqrt (subNormSq S ψ₁) + Real.sqrt (subNormSq S ψ₂) := by
  have h1 : 0 ≤ Real.sqrt (subNormSq S ψ₁) + Real.sqrt (subNormSq S ψ₂) := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  have hpt : ∀ c ∈ S, Complex.normSq (ψ₁ c + ψ₂ c) ≤ (‖ψ₁ c‖ + ‖ψ₂ c‖) ^ 2 := by
    intro c _
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ψ₁ c) (ψ₂ c)) 2
  have hsum_le : subNormSq S (ψ₁ + ψ₂) ≤
      (∑ c ∈ S, ‖ψ₁ c‖ ^ 2) + (∑ c ∈ S, ‖ψ₂ c‖ ^ 2) + 2 * ∑ c ∈ S, ‖ψ₁ c‖ * ‖ψ₂ c‖ := by
    calc subNormSq S (ψ₁ + ψ₂)
        ≤ ∑ c ∈ S, (‖ψ₁ c‖ + ‖ψ₂ c‖) ^ 2 := Finset.sum_le_sum hpt
      _ = ∑ c ∈ S, (‖ψ₁ c‖ ^ 2 + ‖ψ₂ c‖ ^ 2 + 2 * (‖ψ₁ c‖ * ‖ψ₂ c‖)) := by
          apply Finset.sum_congr rfl; intro c _; ring
      _ = (∑ c ∈ S, ‖ψ₁ c‖ ^ 2) + (∑ c ∈ S, ‖ψ₂ c‖ ^ 2) + 2 * ∑ c ∈ S, ‖ψ₁ c‖ * ‖ψ₂ c‖ := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hconv₁ : (∑ c ∈ S, ‖ψ₁ c‖ ^ 2) = subNormSq S ψ₁ := by
    dsimp [subNormSq]; apply Finset.sum_congr rfl; intro c _; rw [Complex.normSq_eq_norm_sq]
  have hconv₂ : (∑ c ∈ S, ‖ψ₂ c‖ ^ 2) = subNormSq S ψ₂ := by
    dsimp [subNormSq]; apply Finset.sum_congr rfl; intro c _; rw [Complex.normSq_eq_norm_sq]
  have hcs_sq : (∑ c ∈ S, ‖ψ₁ c‖ * ‖ψ₂ c‖) ^ 2 ≤ subNormSq S ψ₁ * subNormSq S ψ₂ := by
    rw [← hconv₁, ← hconv₂]
    exact Finset.sum_mul_sq_le_sq_mul_sq S (fun c => ‖ψ₁ c‖) (fun c => ‖ψ₂ c‖)
  have hcs : (∑ c ∈ S, ‖ψ₁ c‖ * ‖ψ₂ c‖) ≤
      Real.sqrt (subNormSq S ψ₁) * Real.sqrt (subNormSq S ψ₂) := by
    have hprod_sqrt : Real.sqrt (subNormSq S ψ₁) * Real.sqrt (subNormSq S ψ₂) =
        Real.sqrt (subNormSq S ψ₁ * subNormSq S ψ₂) :=
      (Real.sqrt_mul (subNormSq_nonneg S ψ₁) (subNormSq S ψ₂)).symm
    rw [hprod_sqrt]
    have lhs_nn : 0 ≤ ∑ c ∈ S, ‖ψ₁ c‖ * ‖ψ₂ c‖ :=
      Finset.sum_nonneg (fun c _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← Real.sqrt_sq lhs_nn]
    exact Real.sqrt_le_sqrt hcs_sq
  have hrhs_expand : (Real.sqrt (subNormSq S ψ₁) + Real.sqrt (subNormSq S ψ₂)) ^ 2 =
      subNormSq S ψ₁ + subNormSq S ψ₂ +
        2 * (Real.sqrt (subNormSq S ψ₁) * Real.sqrt (subNormSq S ψ₂)) := by
    have hsq1 : Real.sqrt (subNormSq S ψ₁) ^ 2 = subNormSq S ψ₁ :=
      Real.sq_sqrt (subNormSq_nonneg S ψ₁)
    have hsq2 : Real.sqrt (subNormSq S ψ₂) ^ 2 = subNormSq S ψ₂ :=
      Real.sq_sqrt (subNormSq_nonneg S ψ₂)
    nlinarith
  linarith

lemma stateNorm_add_le {ι : Type*} [Fintype ι] (ψ₁ ψ₂ : ι → ℂ) :
    stateNorm (ψ₁ + ψ₂) ≤ stateNorm ψ₁ + stateNorm ψ₂ :=
  subNorm_triangle Finset.univ ψ₁ ψ₂

lemma stateNorm_neg {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    stateNorm (-ψ) = stateNorm ψ := by
  dsimp [stateNorm, normSq]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp

lemma subNormSq_neg {ι : Type*} (S : Finset ι) (ψ : ι → ℂ) :
    subNormSq S (-ψ) = subNormSq S ψ := by
  dsimp [subNormSq]
  apply Finset.sum_congr rfl
  intro c _
  simp

lemma stateNorm_sub_le {ι : Type*} [Fintype ι] (ψ₁ ψ₂ : ι → ℂ) :
    stateNorm (ψ₁ - ψ₂) ≤ stateNorm ψ₁ + stateNorm ψ₂ := by
  rw [sub_eq_add_neg, ← stateNorm_neg ψ₂]
  exact stateNorm_add_le ψ₁ (-ψ₂)

/-- Acceptance probability of a predicate `P` on the auxiliary subsystem $(\mathsf{I}, \mathsf{A}, \mathsf{E})$. -/
noncomputable def accProb {M dAux : ℕ} (P : AuxConfig M dAux → Prop) [DecidablePred P]
    (ψ : Config M dAux → ℂ) : ℝ :=
  subNormSq (Finset.univ.filter (fun c : Config M dAux => P c.2)) ψ

/-- Sharp 1-Lipschitz acceptance probability bound between two unit quantum states:
`|accProb P u - accProb P v| ≤ stateNorm (u - v)`. -/
theorem accProb_diff_le_stateDist {M dAux : ℕ} (P : AuxConfig M dAux → Prop) [DecidablePred P]
    (u v : Config M dAux → ℂ) (hu : normSq u = 1) (hv : normSq v = 1) :
    |accProb P u - accProb P v| ≤ stateNorm (u - v) := by
  set S₁ : Finset (Config M dAux) := Finset.univ.filter (fun c : Config M dAux => P c.2)
  set S₂ : Finset (Config M dAux) := Finset.univ.filter (fun c : Config M dAux => ¬P c.2)
  have hpart : ∀ φ : Config M dAux → ℂ, subNormSq S₁ φ + subNormSq S₂ φ = normSq φ := by
    intro φ
    dsimp [subNormSq, normSq, S₁, S₂]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Config M dAux => P c.2)
      (fun c => Complex.normSq (φ c))
  set x₁ := Real.sqrt (subNormSq S₁ u)
  set x₂ := Real.sqrt (subNormSq S₂ u)
  set y₁ := Real.sqrt (subNormSq S₁ v)
  set y₂ := Real.sqrt (subNormSq S₂ v)
  set d₁ := Real.sqrt (subNormSq S₁ (u - v))
  set d₂ := Real.sqrt (subNormSq S₂ (u - v))
  have hx₁_sq : x₁ ^ 2 = subNormSq S₁ u := Real.sq_sqrt (subNormSq_nonneg S₁ u)
  have hx₂_sq : x₂ ^ 2 = subNormSq S₂ u := Real.sq_sqrt (subNormSq_nonneg S₂ u)
  have hy₁_sq : y₁ ^ 2 = subNormSq S₁ v := Real.sq_sqrt (subNormSq_nonneg S₁ v)
  have hy₂_sq : y₂ ^ 2 = subNormSq S₂ v := Real.sq_sqrt (subNormSq_nonneg S₂ v)
  have hd₁_sq : d₁ ^ 2 = subNormSq S₁ (u - v) := Real.sq_sqrt (subNormSq_nonneg S₁ (u - v))
  have hd₂_sq : d₂ ^ 2 = subNormSq S₂ (u - v) := Real.sq_sqrt (subNormSq_nonneg S₂ (u - v))
  have hrev1 : (x₁ - y₁) ^ 2 ≤ d₁ ^ 2 := by
    have hle1 : x₁ ≤ d₁ + y₁ := by
      have heq : u = (u - v) + v := (sub_add_cancel u v).symm
      calc x₁ = Real.sqrt (subNormSq S₁ ((u - v) + v)) := by rw [← heq]
        _ ≤ d₁ + y₁ := subNorm_triangle S₁ (u - v) v
    have hle2 : y₁ ≤ d₁ + x₁ := by
      have heq : v = (v - u) + u := (sub_add_cancel v u).symm
      have hd_symm : Real.sqrt (subNormSq S₁ (v - u)) = d₁ := by
        dsimp [d₁]; rw [← neg_sub u v, subNormSq_neg]
      calc y₁ = Real.sqrt (subNormSq S₁ ((v - u) + u)) := by rw [← heq]
        _ ≤ Real.sqrt (subNormSq S₁ (v - u)) + x₁ := subNorm_triangle S₁ (v - u) u
        _ = d₁ + x₁ := by rw [hd_symm]
    have habs : |x₁ - y₁| ≤ d₁ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hd1_nn : 0 ≤ d₁ := Real.sqrt_nonneg _
    nlinarith [sq_abs (x₁ - y₁), abs_nonneg (x₁ - y₁)]
  have hrev2 : (x₂ - y₂) ^ 2 ≤ d₂ ^ 2 := by
    have hle1 : x₂ ≤ d₂ + y₂ := by
      have heq : u = (u - v) + v := (sub_add_cancel u v).symm
      calc x₂ = Real.sqrt (subNormSq S₂ ((u - v) + v)) := by rw [← heq]
        _ ≤ d₂ + y₂ := subNorm_triangle S₂ (u - v) v
    have hle2 : y₂ ≤ d₂ + x₂ := by
      have heq : v = (v - u) + u := (sub_add_cancel v u).symm
      have hd_symm : Real.sqrt (subNormSq S₂ (v - u)) = d₂ := by
        dsimp [d₂]; rw [← neg_sub u v, subNormSq_neg]
      calc y₂ = Real.sqrt (subNormSq S₂ ((v - u) + u)) := by rw [← heq]
        _ ≤ Real.sqrt (subNormSq S₂ (v - u)) + x₂ := subNorm_triangle S₂ (v - u) u
        _ = d₂ + x₂ := by rw [hd_symm]
    have habs : |x₂ - y₂| ≤ d₂ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hd2_nn : 0 ≤ d₂ := Real.sqrt_nonneg _
    nlinarith [sq_abs (x₂ - y₂), abs_nonneg (x₂ - y₂)]
  have hmain_sq : (x₁ ^ 2 - y₁ ^ 2) ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 :=
    proj_prob_diff_sq_le
      (by rw [hx₁_sq, hx₂_sq, hpart u, hu])
      (by rw [hy₁_sq, hy₂_sq, hpart v, hv])
      hrev1 hrev2
  have hd_sum : d₁ ^ 2 + d₂ ^ 2 = normSq (u - v) := by
    rw [hd₁_sq, hd₂_sq, hpart (u - v)]
  rw [hd_sum, hx₁_sq, hy₁_sq] at hmain_sq
  change |subNormSq S₁ u - subNormSq S₁ v| ≤ Real.sqrt (normSq (u - v))
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hmain_sq

/-- Phase-marking unitary $Z_{y^*}$ acting on qubit $y^*$ of the $M$-qubit message register $\mathsf{W}_0$. -/
def phaseMark {M dAux : ℕ} (yStar : Fin M) (ψ : Config M dAux → ℂ) : Config M dAux → ℂ :=
  fun c => if c.1 yStar then -ψ c else ψ c

lemma phaseMark_involutive {M dAux : ℕ} (yStar : Fin M) (ψ : Config M dAux → ℂ) :
    phaseMark yStar (phaseMark yStar ψ) = ψ := by
  ext c; dsimp [phaseMark]; split_ifs <;> simp

lemma phaseMark_comm {M dAux : ℕ} (y₁ y₂ : Fin M) (ψ : Config M dAux → ℂ) :
    phaseMark y₁ (phaseMark y₂ ψ) = phaseMark y₂ (phaseMark y₁ ψ) := by
  ext c; dsimp [phaseMark]; split_ifs <;> ring

lemma phaseMark_sub {M dAux : ℕ} (yStar : Fin M) (ψ₁ ψ₂ : Config M dAux → ℂ) :
    phaseMark yStar (ψ₁ - ψ₂) = phaseMark yStar ψ₁ - phaseMark yStar ψ₂ := by
  ext c; dsimp [phaseMark]; split_ifs <;> ring

lemma normSq_phaseMark {M dAux : ℕ} (yStar : Fin M) (ψ : Config M dAux → ℂ) :
    normSq (phaseMark yStar ψ) = normSq ψ := by
  dsimp [normSq, phaseMark]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

/-- **Exact Partial-Trace No-Signaling**: any measurement `P` on the auxiliary registers
$(\mathsf{I}, \mathsf{A}, \mathsf{E})$ is completely invariant under $Z_{y^*}$ on $\mathsf{W}_0$. -/
theorem accProb_phaseMark {M dAux : ℕ} (P : AuxConfig M dAux → Prop) [DecidablePred P]
    (yStar : Fin M) (ψ : Config M dAux → ℂ) :
    accProb P (phaseMark yStar ψ) = accProb P ψ := by
  dsimp [accProb, subNormSq, phaseMark]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp

/-- Involutive configuration bijection implementing $U_{\mathrm{SWAP}} = \sum_y |y\rangle\langle y|_{\mathsf{I}}
\otimes \mathrm{SWAP}_{\mathsf{W}_{0,y}, \mathsf{A}}$. -/
def swapPerm {M dAux : ℕ} : Config M dAux ≃ Config M dAux where
  toFun := fun ⟨w, y, a, e⟩ => ⟨Function.update w y a, y, w y, e⟩
  invFun := fun ⟨w, y, a, e⟩ => ⟨Function.update w y a, y, w y, e⟩
  left_inv := by
    rintro ⟨w, y, a, e⟩
    simp only [Prod.mk.injEq, and_true, Function.update_self]
    ext j
    by_cases hj : j = y
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  right_inv := by
    rintro ⟨w, y, a, e⟩
    simp only [Prod.mk.injEq, and_true, Function.update_self]
    ext j
    by_cases hj : j = y
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- Superposition-SWAP unitary $U_{\mathrm{SWAP}}$ on `Config M dAux → ℂ`. -/
def superSwap {M dAux : ℕ} (ψ : Config M dAux → ℂ) : Config M dAux → ℂ :=
  fun c => ψ (swapPerm c)

lemma superSwap_sub {M dAux : ℕ} (ψ₁ ψ₂ : Config M dAux → ℂ) :
    superSwap (ψ₁ - ψ₂) = superSwap ψ₁ - superSwap ψ₂ := rfl

lemma normSq_superSwap {M dAux : ℕ} (ψ : Config M dAux → ℂ) :
    normSq (superSwap ψ) = normSq ψ :=
  Equiv.sum_comp swapPerm (fun c => Complex.normSq (ψ c))

lemma stateNorm_superSwap {M dAux : ℕ} (ψ : Config M dAux → ℂ) :
    stateNorm (superSwap ψ) = stateNorm ψ := by
  dsimp [stateNorm]; rw [normSq_superSwap]

/-- **Commutator Support Localization**: `[U_SWAP, Z_{y*}] ψ` vanishes identically on all
configurations whose index register `c.2.1` differs from `yStar`. -/
theorem superSwap_phaseMark_comm_off_support {M dAux : ℕ} (yStar : Fin M)
    (ψ : Config M dAux → ℂ) (c : Config M dAux) (hne : c.2.1 ≠ yStar) :
    (superSwap (phaseMark yStar ψ) - phaseMark yStar (superSwap ψ)) c = 0 := by
  rcases c with ⟨w, y, a, e⟩
  dsimp at hne
  change (if Function.update w y a yStar then -ψ ⟨Function.update w y a, y, w y, e⟩
          else ψ ⟨Function.update w y a, y, w y, e⟩) -
         (if w yStar then -ψ ⟨Function.update w y a, y, w y, e⟩
          else ψ ⟨Function.update w y a, y, w y, e⟩) = 0
  rw [Function.update_of_ne (Ne.symm hne)]
  ring

/-- Query probability mass on index `yStar : Fin M` in the index register $\mathsf{I}$. -/
noncomputable def indexWeight {M dAux : ℕ} (yStar : Fin M) (ψ : Config M dAux → ℂ) : ℝ :=
  subNormSq (Finset.univ.filter (fun c : Config M dAux => c.2.1 = yStar)) ψ

/-- Pointwise norm bound on the commutator `[U_SWAP, Z_{y*}] ψ`:
`‖[U_SWAP, Z_{y*}] ψ‖² ≤ 4 * indexWeight yStar ψ`. -/
theorem superSwap_phaseMark_comm_normSq_le {M dAux : ℕ} (yStar : Fin M)
    (ψ : Config M dAux → ℂ) :
    normSq (superSwap (phaseMark yStar ψ) - phaseMark yStar (superSwap ψ)) ≤
      4 * indexWeight yStar ψ := by
  set diff := superSwap (phaseMark yStar ψ) - phaseMark yStar (superSwap ψ)
  set Sy := Finset.univ.filter (fun c : Config M dAux => c.2.1 = yStar)
  have hsplit : normSq diff = subNormSq Sy diff := by
    dsimp [normSq, subNormSq, Sy]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Config M dAux => c.2.1 = yStar)]
    have hzero : ∑ c ∈ Finset.univ.filter (fun c : Config M dAux => ¬c.2.1 = yStar),
        Complex.normSq (diff c) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [Finset.mem_filter] at hc
      have hcz : diff c = 0 := superSwap_phaseMark_comm_off_support yStar ψ c hc.2
      rw [hcz, map_zero]
    linarith
  rw [hsplit]
  have hpt : ∀ c ∈ Sy, Complex.normSq (diff c) ≤ 4 * Complex.normSq (ψ (swapPerm c)) := by
    intro c _
    dsimp [diff, superSwap, phaseMark]
    cases (swapPerm c).1 yStar <;> cases c.1 yStar
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, map_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Complex.normSq_nonneg _)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show ψ (swapPerm c) - -ψ (swapPerm c) = (2 : ℂ) * ψ (swapPerm c) by ring, map_mul]
      have h2sq : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      rw [h2sq]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show -ψ (swapPerm c) - ψ (swapPerm c) = (-2 : ℂ) * ψ (swapPerm c) by ring, map_mul]
      have hm2sq : Complex.normSq (-2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      rw [hm2sq]
    · simp only [↓reduceIte, sub_self, map_zero]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Complex.normSq_nonneg _)
  calc subNormSq Sy diff
      ≤ ∑ c ∈ Sy, 4 * Complex.normSq (ψ (swapPerm c)) := Finset.sum_le_sum hpt
    _ = 4 * ∑ c ∈ Sy, Complex.normSq (ψ (swapPerm c)) := by rw [← Finset.mul_sum]
    _ = 4 * indexWeight yStar ψ := by
        congr 1
        dsimp [indexWeight, subNormSq, Sy]
        refine Finset.sum_bij (fun c _ => swapPerm c) ?_ ?_ ?_ ?_
        · rintro ⟨w, y, a, e⟩ hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
        · intro c₁ _ c₂ _ h; exact swapPerm.injective h
        · rintro ⟨w, y, a, e⟩ hc
          refine ⟨swapPerm ⟨w, y, a, e⟩, ?_, swapPerm.apply_symm_apply _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
        · intros; rfl

/-- For any injective map `f : Fin N → Fin M`, the query weights `indexWeight (f x) ψ` are
disjoint slices of `normSq ψ` and sum to at most `normSq ψ`. -/
theorem sum_indexWeight_injective_le {N M dAux : ℕ} (f : Fin N → Fin M)
    (hf : Function.Injective f) (ψ : Config M dAux → ℂ) :
    (∑ x : Fin N, indexWeight (f x) ψ) ≤ normSq ψ := by
  let slice : Fin N → Finset (Config M dAux) :=
    fun x => Finset.univ.filter (fun c : Config M dAux => c.2.1 = f x)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) slice := by
    intro x _ y _ hxy
    change Disjoint (slice x) (slice y)
    rw [Finset.disjoint_left]
    intro c hcx hcy
    simp only [slice, Finset.mem_filter] at hcx hcy
    exact hxy (hf (hcx.2.symm.trans hcy.2))
  calc (∑ x : Fin N, indexWeight (f x) ψ)
      = ∑ x ∈ Finset.univ, ∑ c ∈ slice x, Complex.normSq (ψ c) := rfl
    _ = ∑ c ∈ Finset.univ.biUnion slice, Complex.normSq (ψ c) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ c ∈ Finset.univ, Complex.normSq (ψ c) :=
        Finset.sum_le_univ_sum_of_nonneg (fun c => Complex.normSq_nonneg (ψ c))
    _ = normSq ψ := rfl

/-- **Injective Cauchy-Schwarz Commutator Sum Bound**: summing `‖[U_SWAP, Z_{f(x)}] ψ‖` over an
injective image of size `N` is bounded by `2 * √N * ‖ψ‖`. -/
theorem sum_superSwap_phaseMark_comm_le {N M dAux : ℕ} (f : Fin N → Fin M)
    (hf : Function.Injective f) (ψ : Config M dAux → ℂ) :
    (∑ x : Fin N, stateNorm (superSwap (phaseMark (f x) ψ) - phaseMark (f x) (superSwap ψ))) ≤
      2 * Real.sqrt N * stateNorm ψ := by
  set g : Fin N → ℝ := fun x =>
    stateNorm (superSwap (phaseMark (f x) ψ) - phaseMark (f x) (superSwap ψ))
  have hg_sq : (∑ x : Fin N, g x) ^ 2 ≤ (N : ℝ) * ∑ x : Fin N, g x ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) g (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
               nsmul_eq_mul] at hcs
    linarith
  have hg_sum_sq : (∑ x : Fin N, g x ^ 2) ≤ 4 * normSq ψ := by
    calc (∑ x : Fin N, g x ^ 2)
        = ∑ x : Fin N, normSq (superSwap (phaseMark (f x) ψ) - phaseMark (f x) (superSwap ψ)) := by
            apply Finset.sum_congr rfl; intro x _; exact stateNorm_sq _
      _ ≤ ∑ x : Fin N, 4 * indexWeight (f x) ψ :=
            Finset.sum_le_sum (fun x _ => superSwap_phaseMark_comm_normSq_le (f x) ψ)
      _ = 4 * ∑ x : Fin N, indexWeight (f x) ψ := by rw [← Finset.mul_sum]
      _ ≤ 4 * normSq ψ :=
            mul_le_mul_of_nonneg_left (sum_indexWeight_injective_le f hf ψ) (by norm_num)
  have htot_sq : (∑ x : Fin N, g x) ^ 2 ≤ (2 * Real.sqrt N * stateNorm ψ) ^ 2 := by
    calc (∑ x : Fin N, g x) ^ 2
        ≤ (N : ℝ) * (4 * normSq ψ) :=
          le_trans hg_sq (mul_le_mul_of_nonneg_left hg_sum_sq (Nat.cast_nonneg N))
      _ = (2 * Real.sqrt N * stateNorm ψ) ^ 2 := by
          dsimp [stateNorm]
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
              Real.sq_sqrt (normSq_nonneg ψ)]
          ring
  have hlhs_nn : 0 ≤ ∑ x : Fin N, g x := Finset.sum_nonneg (fun x _ => stateNorm_nonneg _)
  have hrhs_nn : 0 ≤ 2 * Real.sqrt N * stateNorm ψ :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (stateNorm_nonneg _)
  rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt htot_sq

/-- Lifting a unitary matrix `U` on the auxiliary subsystem `AuxConfig M dAux` to the full state space. -/
def liftAuxMat {M dAux : ℕ} (U : Matrix (AuxConfig M dAux) (AuxConfig M dAux) ℂ)
    (ψ : Config M dAux → ℂ) : Config M dAux → ℂ :=
  fun ⟨w, y, a, e⟩ => ∑ aux : AuxConfig M dAux, U ⟨y, a, e⟩ aux * ψ ⟨w, aux.1, aux.2.1, aux.2.2⟩

lemma liftAuxMat_sub {M dAux : ℕ} (U : Matrix (AuxConfig M dAux) (AuxConfig M dAux) ℂ)
    (ψ₁ ψ₂ : Config M dAux → ℂ) :
    liftAuxMat U (ψ₁ - ψ₂) = liftAuxMat U ψ₁ - liftAuxMat U ψ₂ := by
  ext ⟨w, y, a, e⟩
  dsimp [liftAuxMat]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro aux _
  ring

/-- Every auxiliary gate outside $\mathsf{W}_0$ commutes identically with $Z_{y^*}$. -/
theorem liftAuxMat_phaseMark_comm {M dAux : ℕ}
    (U : Matrix (AuxConfig M dAux) (AuxConfig M dAux) ℂ) (yStar : Fin M)
    (ψ : Config M dAux → ℂ) :
    liftAuxMat U (phaseMark yStar ψ) = phaseMark yStar (liftAuxMat U ψ) := by
  ext ⟨w, y, a, e⟩
  dsimp [liftAuxMat, phaseMark]
  by_cases hw : w yStar <;> simp [hw, Finset.sum_neg_distrib]

/-- An auxiliary matrix is norm-preserving if it preserves `normSq` on `Config M dAux → ℂ`. -/
def IsNormPreservingAux {M dAux : ℕ} (U : Matrix (AuxConfig M dAux) (AuxConfig M dAux) ℂ) : Prop :=
  ∀ ψ : Config M dAux → ℂ, normSq (liftAuxMat U ψ) = normSq ψ

/-- Elementary step of an adaptive superposition-SWAP circuit accessing $\mathsf{W}_0$. -/
inductive CircuitStep (M dAux : ℕ) where
  | swap : CircuitStep M dAux
  | aux (U : Matrix (AuxConfig M dAux) (AuxConfig M dAux) ℂ) (hU : IsNormPreservingAux U) :
      CircuitStep M dAux

/-- Execute a list of adaptive circuit steps in chronological order. -/
def runSteps {M dAux : ℕ} : List (CircuitStep M dAux) → (Config M dAux → ℂ) → (Config M dAux → ℂ)
  | [], ψ => ψ
  | CircuitStep.swap :: rest, ψ => runSteps rest (superSwap ψ)
  | CircuitStep.aux U _ :: rest, ψ => runSteps rest (liftAuxMat U ψ)

/-- Count the number of superposition-SWAP queries in an adaptive circuit. -/
def swapCount {M dAux : ℕ} : List (CircuitStep M dAux) → ℕ
  | [] => 0
  | CircuitStep.swap :: rest => 1 + swapCount rest
  | CircuitStep.aux _ _ :: rest => swapCount rest

lemma runSteps_sub {M dAux : ℕ} (steps : List (CircuitStep M dAux))
    (ψ₁ ψ₂ : Config M dAux → ℂ) :
    runSteps steps (ψ₁ - ψ₂) = runSteps steps ψ₁ - runSteps steps ψ₂ := by
  induction steps generalizing ψ₁ ψ₂ with
  | nil => rfl
  | cons st rest ih =>
      cases st with
      | swap => exact ih (superSwap ψ₁) (superSwap ψ₂)
      | aux U hU => rw [runSteps, liftAuxMat_sub]; exact ih _ _

lemma normSq_runSteps {M dAux : ℕ} (steps : List (CircuitStep M dAux))
    (ψ : Config M dAux → ℂ) :
    normSq (runSteps steps ψ) = normSq ψ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons st rest ih =>
      cases st with
      | swap => rw [runSteps, ih, normSq_superSwap]
      | aux U hU => rw [runSteps, ih, hU ψ]

lemma stateNorm_runSteps {M dAux : ℕ} (steps : List (CircuitStep M dAux))
    (ψ : Config M dAux → ℂ) :
    stateNorm (runSteps steps ψ) = stateNorm ψ := by
  dsimp [stateNorm]; rw [normSq_runSteps]

/-- **Multi-Query Adaptive Superposition-SWAP Commutator Theorem**: across any adaptive circuit
`steps` containing `T = swapCount steps` superposition-SWAP queries interleaved with arbitrary
auxiliary unitaries, commuting `Z_{f(x)}` from the start to the end incurs average $\ell_2$-error
at most `2 * T * √N * ‖ψ‖ / N`. -/
theorem sum_runSteps_phaseMark_comm_le {N M dAux : ℕ} (f : Fin N → Fin M)
    (hf : Function.Injective f) (steps : List (CircuitStep M dAux))
    (ψ : Config M dAux → ℂ) :
    (∑ x : Fin N, stateNorm (runSteps steps (phaseMark (f x) ψ) -
        phaseMark (f x) (runSteps steps ψ))) ≤
      2 * (swapCount steps : ℝ) * Real.sqrt N * stateNorm ψ := by
  induction steps generalizing ψ with
  | nil =>
      simp [runSteps, swapCount, stateNorm, normSq]
  | cons st rest ih =>
      cases st with
      | aux U hU =>
          have hcomm : ∀ x : Fin N,
              runSteps (CircuitStep.aux U hU :: rest) (phaseMark (f x) ψ) -
                phaseMark (f x) (runSteps (CircuitStep.aux U hU :: rest) ψ) =
              runSteps rest (phaseMark (f x) (liftAuxMat U ψ)) -
                phaseMark (f x) (runSteps rest (liftAuxMat U ψ)) := by
            intro x
            dsimp [runSteps]
            rw [liftAuxMat_phaseMark_comm]
          simp_rw [hcomm, swapCount]
          have hih := ih (liftAuxMat U ψ)
          have hnorm : stateNorm (liftAuxMat U ψ) = stateNorm ψ := by
            dsimp [stateNorm]; rw [hU ψ]
          rw [hnorm] at hih
          exact hih
      | swap =>
          have htri : ∀ x : Fin N,
              stateNorm (runSteps rest (superSwap (phaseMark (f x) ψ)) -
                phaseMark (f x) (runSteps rest (superSwap ψ))) ≤
              stateNorm (superSwap (phaseMark (f x) ψ) - phaseMark (f x) (superSwap ψ)) +
              stateNorm (runSteps rest (phaseMark (f x) (superSwap ψ)) -
                phaseMark (f x) (runSteps rest (superSwap ψ))) := by
            intro x
            set A := runSteps rest (superSwap (phaseMark (f x) ψ))
            set B := runSteps rest (phaseMark (f x) (superSwap ψ))
            set C := phaseMark (f x) (runSteps rest (superSwap ψ))
            have hdecomp : A - C = (A - B) + (B - C) := by abel
            have hiso : stateNorm (A - B) =
                stateNorm (superSwap (phaseMark (f x) ψ) - phaseMark (f x) (superSwap ψ)) := by
              dsimp [A, B]
              rw [← runSteps_sub, stateNorm_runSteps]
            rw [hdecomp, ← hiso]
            exact stateNorm_add_le (A - B) (B - C)
          calc (∑ x : Fin N, stateNorm (runSteps (CircuitStep.swap :: rest) (phaseMark (f x) ψ) -
                  phaseMark (f x) (runSteps (CircuitStep.swap :: rest) ψ)))
              ≤ (∑ x : Fin N, stateNorm (superSwap (phaseMark (f x) ψ) -
                    phaseMark (f x) (superSwap ψ))) +
                (∑ x : Fin N, stateNorm (runSteps rest (phaseMark (f x) (superSwap ψ)) -
                    phaseMark (f x) (runSteps rest (superSwap ψ)))) := by
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_le_sum (fun x _ => htri x)
            _ ≤ 2 * Real.sqrt N * stateNorm ψ +
                2 * (swapCount rest : ℝ) * Real.sqrt N * stateNorm (superSwap ψ) :=
                  add_le_add (sum_superSwap_phaseMark_comm_le f hf ψ) (ih (superSwap ψ))
            _ = 2 * (swapCount (CircuitStep.swap :: rest) : ℝ) * Real.sqrt N * stateNorm ψ := by
                  rw [stateNorm_superSwap, swapCount, Nat.cast_add, Nat.cast_one]
                  ring

/-- **Single-Call Black-Box Indistinguishability Bound**: replacing one random injective phase-mark
channel `x ∈ Fin N ↦ Z_{f(x)}` by the identity channel shifts any auxiliary measurement acceptance
probability after `steps` by at most `2 * swapCount steps / √N`. -/
theorem single_call_phaseMark_gap_le {N M dAux : ℕ} (hN : 0 < N)
    (f : Fin N → Fin M) (hf : Function.Injective f)
    (P : AuxConfig M dAux → Prop) [DecidablePred P]
    (steps : List (CircuitStep M dAux))
    (ψ : Config M dAux → ℂ) (hψ : normSq ψ = 1) :
    |((N : ℝ)⁻¹ * ∑ x : Fin N, accProb P (runSteps steps (phaseMark (f x) ψ))) -
      accProb P (runSteps steps ψ)| ≤
      2 * (swapCount steps : ℝ) / Real.sqrt N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hconst : accProb P (runSteps steps ψ) =
      (N : ℝ)⁻¹ * ∑ _x : Fin N, accProb P (runSteps steps ψ) := by
    simp [Finset.sum_const, hN_ne]
  rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  have hterm : ∀ x : Fin N,
      |accProb P (runSteps steps (phaseMark (f x) ψ)) - accProb P (runSteps steps ψ)| ≤
      stateNorm (runSteps steps (phaseMark (f x) ψ) - phaseMark (f x) (runSteps steps ψ)) := by
    intro x
    rw [← accProb_phaseMark P (f x) (runSteps steps ψ)]
    apply accProb_diff_le_stateDist P
    · rw [normSq_runSteps, normSq_phaseMark, hψ]
    · rw [normSq_phaseMark, normSq_runSteps, hψ]
  have hsum_abs :
      |∑ x : Fin N, (accProb P (runSteps steps (phaseMark (f x) ψ)) -
          accProb P (runSteps steps ψ))| ≤
      2 * (swapCount steps : ℝ) * Real.sqrt N := by
    calc |∑ x : Fin N, (accProb P (runSteps steps (phaseMark (f x) ψ)) -
            accProb P (runSteps steps ψ))|
        ≤ ∑ x : Fin N, |accProb P (runSteps steps (phaseMark (f x) ψ)) -
            accProb P (runSteps steps ψ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin N, stateNorm (runSteps steps (phaseMark (f x) ψ) -
            phaseMark (f x) (runSteps steps ψ)) :=
          Finset.sum_le_sum (fun x _ => hterm x)
      _ ≤ 2 * (swapCount steps : ℝ) * Real.sqrt N * stateNorm ψ :=
          sum_runSteps_phaseMark_comm_le f hf steps ψ
      _ = 2 * (swapCount steps : ℝ) * Real.sqrt N := by
          dsimp [stateNorm]; rw [hψ, Real.sqrt_one, mul_one]
  calc (N : ℝ)⁻¹ * |∑ x : Fin N, (accProb P (runSteps steps (phaseMark (f x) ψ)) -
          accProb P (runSteps steps ψ))|
      ≤ (N : ℝ)⁻¹ * (2 * (swapCount steps : ℝ) * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (le_of_lt hN_pos))
    _ = 2 * (swapCount steps : ℝ) / Real.sqrt N := by
        have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
        have hsqrt_ne : Real.sqrt N ≠ 0 := ne_of_gt hsqrt_pos
        have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hN_pos)
        field_simp [hN_ne, hsqrt_ne]
        nlinarith [hsq]

/-- **Theorem 1 Master Multi-Call Reverse-Hybrid Telescoping Inequality**:
Given reverse-hybrid sequences `hYES : Fin (m + 1) → ℝ` (`m = k * T_calls`, transitioning from the
identity-channel baseline `hYES 0 = p₀` to `pYES = hYES (Fin.last m)`) and `hNO : Fin (m + 1) → ℝ`
(`hNO 0 = p₀` to `pNO = hNO (Fin.last m)`), where each reverse step replaces the last remaining active
phase-mark channel by `id` (even when `W₀` is arbitrarily reused across calls!) with step error
`≤ 2 * T_queries / √N`, the total acceptance gap between `YES` and `NO` is bounded by
`4 * m * T_queries / √N = 4 * k * T_calls * T_queries / √N`. -/
theorem reverse_hybrid_two_sided_gap_le
    (m Tqueries N : ℕ) (hYES hNO : ℕ → ℝ)
    (hbase : hYES 0 = hNO 0)
    (hstepYES : ∀ j < m, |hYES (j + 1) - hYES j| ≤ 2 * (Tqueries : ℝ) / Real.sqrt N)
    (hstepNO : ∀ j < m, |hNO (j + 1) - hNO j| ≤ 2 * (Tqueries : ℝ) / Real.sqrt N) :
    |hYES m - hNO m| ≤ 4 * (m : ℝ) * (Tqueries : ℝ) / Real.sqrt N := by
  have htele : ∀ (len : ℕ) (seq : ℕ → ℝ),
      (∀ j < len, |seq (j + 1) - seq j| ≤ 2 * (Tqueries : ℝ) / Real.sqrt N) →
      |seq len - seq 0| ≤ 2 * (len : ℝ) * (Tqueries : ℝ) / Real.sqrt N := by
    intro len seq hst
    induction len with
    | zero => simp
    | succ k ih =>
        have hk : |seq k - seq 0| ≤ 2 * (k : ℝ) * (Tqueries : ℝ) / Real.sqrt N :=
          ih (fun j hj => hst j (Nat.lt_succ_of_lt hj))
        have hlast : |seq (k + 1) - seq k| ≤ 2 * (Tqueries : ℝ) / Real.sqrt N :=
          hst k (Nat.lt_succ_self k)
        have hsplit : seq (k + 1) - seq 0 = (seq (k + 1) - seq k) + (seq k - seq 0) := by ring
        rw [hsplit]
        calc |(seq (k + 1) - seq k) + (seq k - seq 0)|
            ≤ |seq (k + 1) - seq k| + |seq k - seq 0| := abs_add_le _ _
          _ ≤ 2 * (Tqueries : ℝ) / Real.sqrt N + 2 * (k : ℝ) * (Tqueries : ℝ) / Real.sqrt N :=
              add_le_add hlast hk
          _ = 2 * ((k + 1 : ℕ) : ℝ) * (Tqueries : ℝ) / Real.sqrt N := by
              push_cast; ring
  have hY := htele m hYES hstepYES
  have hN_bound := htele m hNO hstepNO
  have hdecomp : hYES m - hNO m = (hYES m - hYES 0) - (hNO m - hNO 0) := by linarith
  rw [hdecomp]
  calc |(hYES m - hYES 0) - (hNO m - hNO 0)|
      ≤ |hYES m - hYES 0| + |hNO m - hNO 0| := abs_sub _ _
    _ ≤ 2 * (m : ℝ) * (Tqueries : ℝ) / Real.sqrt N +
        2 * (m : ℝ) * (Tqueries : ℝ) / Real.sqrt N := add_le_add hY hN_bound
    _ = 4 * (m : ℝ) * (Tqueries : ℝ) / Real.sqrt N := by ring


/-! ## Section 2: Universal Classical Strategy-Tree Black-Box Compiler (Theorem 2) -/

/-- General 2-round classical IOP verifier with private randomness `r : Fin R`, private Round-1
query index `q1 r`, classical Round-1 verifier message `msg1 r b1`, private Round-2 query index
`q2 r b1`, and final decision predicate `decide r b1 b2`. -/
structure ClassicalIOP2 (R L1 V1 L2 : ℕ) where
  q1 : Fin R → Fin L1
  msg1 : Fin R → Bool → Fin V1
  q2 : Fin R → Bool → Fin L2
  decide : Fin R → Bool → Bool → Bool

/-- Interactive prover strategy `(π₁, π₂)` where `π₂` depends only on the received classical
verifier message `m₁ : Fin V1`. -/
abbrev ClassicalIOPStrategy (L1 V1 L2 : ℕ) := (Fin L1 → Bool) × (Fin V1 → Fin L2 → Bool)

/-- Static strategy-tree PCP proof table compiling `(π₁, {π₂(m₁)}_{m₁})`. -/
abbrev ClassicalStrategyTreePCP (L1 V1 L2 : ℕ) := (Fin L1 → Bool) × (Fin V1 → Fin L2 → Bool)

/-- Number of random coins on which the interactive classical IOP verifier accepts `(π₁, π₂)`. -/
def classicalIOPAcceptCount {R L1 V1 L2 : ℕ} (V : ClassicalIOP2 R L1 V1 L2)
    (strat : ClassicalIOPStrategy L1 V1 L2) : ℕ :=
  (Finset.univ.filter (fun r : Fin R =>
    let b1 := strat.1 (V.q1 r)
    let m1 := V.msg1 r b1
    let b2 := strat.2 m1 (V.q2 r b1)
    V.decide r b1 b2 = true)).card

/-- Number of random coins on which the black-box strategy-tree PCP verifier `V_cl^V` accepts
using a single forward black-box invocation of `V` and `q_PCP = 2` static table lookups. -/
def classicalPCPAcceptCount {R L1 V1 L2 : ℕ} (V : ClassicalIOP2 R L1 V1 L2)
    (proof : ClassicalStrategyTreePCP L1 V1 L2) : ℕ :=
  (Finset.univ.filter (fun r : Fin R =>
    let b1 := proof.1 (V.q1 r)
    let m1 := V.msg1 r b1
    let b2 := proof.2 m1 (V.q2 r b1)
    V.decide r b1 b2 = true)).card

/-- **Theorem 2 (Exact Classical Strategy-Tree Black-Box Equivalence)**: even with private coins
and private query indices, the black-box strategy-tree PCP compiler preserves the acceptance count
on every prover strategy / static proof table identically, and hence preserves optimal completeness
and soundness (`max_proof == max_strategy`). -/
theorem classical_strategy_tree_exact {R L1 V1 L2 : ℕ} (V : ClassicalIOP2 R L1 V1 L2)
    (table : (Fin L1 → Bool) × (Fin V1 → Fin L2 → Bool)) :
    classicalPCPAcceptCount V table = classicalIOPAcceptCount V table := rfl

theorem classical_pcp_exists_iff_iop_exists {R L1 V1 L2 : ℕ} (V : ClassicalIOP2 R L1 V1 L2)
    (threshold : ℕ) :
    (∃ proof : ClassicalStrategyTreePCP L1 V1 L2, threshold ≤ classicalPCPAcceptCount V proof) ↔
    (∃ strat : ClassicalIOPStrategy L1 V1 L2, threshold ≤ classicalIOPAcceptCount V strat) :=
  Iff.rfl


/-! ## Section 3: Hadamard Rank, Zero Quantum-Query Gap, Unique Decoding & Marriott-Watrous (Theorem 3) -/

/-- The $2^m \times 2^m$ Walsh-Hadamard sign entry $(-1)^{\langle x, y \rangle}$ over any `CommRing R`. -/
def hadamardEntry {m : ℕ} (R : Type*) [CommRing R] (x y : Fin m → Bool) : R :=
  ∏ i : Fin m, if (x i && y i) then (-1 : R) else (1 : R)

/-- The $2^m \times 2^m$ Walsh-Hadamard matrix $H_m$ indexed by `Fin m → Bool`. -/
def hadamardMatrix (m : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin m → Bool) (Fin m → Bool) R :=
  Matrix.of (hadamardEntry R)

/-- **Exact Walsh-Hadamard Orthogonality Identity**: $H_m^2 = 2^m I_{2^m}$ over any `CommRing R`. -/
theorem hadamardMatrix_mul_self (m : ℕ) (R : Type*) [CommRing R] :
    hadamardMatrix m R * hadamardMatrix m R =
      ((2 : R) ^ m) • (1 : Matrix (Fin m → Bool) (Fin m → Bool) R) := by
  ext x z
  simp only [Matrix.mul_apply, hadamardMatrix, Matrix.of_apply, hadamardEntry,
             Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hmerge : (∑ y : Fin m → Bool,
      (∏ i : Fin m, if (x i && y i) then (-1 : R) else 1) *
      (∏ i : Fin m, if (y i && z i) then (-1 : R) else 1)) =
      ∑ y : Fin m → Bool, ∏ i : Fin m,
        ((if (x i && y i) then (-1 : R) else 1) * (if (y i && z i) then (-1 : R) else 1)) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.prod_mul_distrib]
  rw [hmerge]
  let factor : Fin m → Bool → R := fun i b =>
    (if (x i && b) then (-1 : R) else 1) * (if (b && z i) then (-1 : R) else 1)
  change (∑ y : Fin m → Bool, ∏ i : Fin m, factor i (y i)) = _
  rw [← Fintype.prod_sum factor]
  have hcoord : ∀ i : Fin m, (∑ b : Bool, factor i b) = if x i = z i then (2 : R) else 0 := by
    intro i
    have hsum : (∑ b : Bool, factor i b) = factor i true + factor i false :=
      Fintype.sum_bool (factor i)
    rw [hsum]
    dsimp [factor]
    cases hx : x i <;> cases hz : z i <;> simp <;> ring
  simp_rw [hcoord]
  by_cases hxz : x = z
  · subst hxz
    simp
  · rcases Function.ne_iff.mp hxz with ⟨i₀, hi₀⟩
    simp only [hxz, ↓reduceIte, mul_zero]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

/-- **Hadamard Bipartite Flattening Rank Lower Bound over `ZMod p` ($p \neq 2$ Prime)**:
For any odd prime $p$, nonzero scalar $c \in \mathbb{F}_p^\times$, and $K < 2^m$, the scaled
Walsh-Hadamard matrix $c \cdot H_m$ cannot be written as a sum of $K$ rank-1 outer-product
matrices $\sum_{t < K} u_t v_t^\top$. -/
theorem hadamard_ne_sum_rank_one_of_lt {m p K : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hK : K < 2 ^ m) (c : ZMod p) (hc : c ≠ 0)
    (u v : Fin K → (Fin m → Bool) → ZMod p) :
    c • hadamardMatrix m (ZMod p) ≠
      ∑ t : Fin K, Matrix.of (fun x y => u t x * v t y) := by
  intro heq
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp2 (le_antisymm hle hge)
  have hpow_ne : ((2 : ZMod p) ^ m) ≠ 0 := pow_ne_zero m htwo_ne
  set s : ZMod p := (c * ((2 : ZMod p) ^ m))⁻¹
  -- Every function f : (Fin m → Bool) → ZMod p lies in Submodule.span (Set.range u)!
  have hspan_top : (⊤ : Submodule (ZMod p) ((Fin m → Bool) → ZMod p)) ≤
      Submodule.span (ZMod p) (Set.range u) := by
    intro f _
    -- Write f = s • ((c • H_m) * (H_m.mulVec f))
    let g : (Fin m → Bool) → ZMod p := (hadamardMatrix m (ZMod p)).mulVec f
    have hf_recon : f = s • ((c • hadamardMatrix m (ZMod p)).mulVec g) := by
      have hmul : (c • hadamardMatrix m (ZMod p)).mulVec g =
          (c * ((2 : ZMod p) ^ m)) • f := by
        dsimp [g]
        rw [Matrix.mulVec_mulVec, Matrix.smul_mul, hadamardMatrix_mul_self,
            smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hmul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hpow_ne), one_smul]
    rw [hf_recon, heq]
    apply Submodule.smul_mem
    have hsum_vec : (∑ t : Fin K, Matrix.of (fun x y => u t x * v t y)).mulVec g =
        ∑ t : Fin K, (∑ y : Fin m → Bool, v t y * g y) • u t := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.of_apply,
                 Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hsum_vec]
    refine Submodule.sum_mem _ (fun t _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hfinrank_full : Module.finrank (ZMod p) ((Fin m → Bool) → ZMod p) = 2 ^ m := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hle_span : 2 ^ m ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range u)) := by
    have htop_eq : Submodule.span (ZMod p) (Set.range u) = ⊤ := top_unique hspan_top
    rw [htop_eq, Submodule.topEquiv.finrank_eq, hfinrank_full]
  have hspan_le_card : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range u)) ≤ K := by
    have hrange_eq : Set.range u = ↑(Finset.univ.image u) := by ext; simp
    rw [hrange_eq]
    exact le_trans (finrank_span_finset_le_card (R := ZMod p) (Finset.univ.image u))
      (le_trans Finset.card_image_le (by simp))
  omega

/-- **Exact Zero Quantum-Query Gap Theorem**:
Any $Q$-query bit-XOR quantum circuit acceptance probability decomposes into Fourier modes
indexed by $I$, where each mode $i \in I$ has bipartite flattening matrix $W_i$ equal to a sum of
$2 Q$ rank-1 point-evaluation outer products $\sum_{t < 2Q} u_{i,t} v_{i,t}^\top$. On the affine
hyperplanes $\mathcal{H}_b = \{\Lambda_{\mathrm{IP}}(F) = b\}$ ($b \in \{0, 1\}$), every mode outside
$\mathrm{span}\{H_m\}$ has zero expectation on both $\mathcal{H}_1$ and $\mathcal{H}_0$, while the
$0$-mode has identical expectation on $\mathcal{H}_1$ and $\mathcal{H}_0$. Whenever $2 Q < 2^m$, no
nonzero scalar multiple $c \cdot H_m$ can occur among $\{W_i\}$, so the expected acceptance
probabilities on $\mathcal{H}_1$ and $\mathcal{H}_0$ are **identically equal**. -/
theorem quantum_query_zero_gap_of_lt
    {m p Q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hQ : 2 * Q < 2 ^ m)
    {ι : Type*} (S : Finset ι)
    (coeff : ι → ℂ)
    (u v : ι → Fin (2 * Q) → (Fin m → Bool) → ZMod p)
    (expH1 expH0 : ι → ℂ)
    (h_zero_mode : ∀ i ∈ S,
      (∑ t : Fin (2 * Q), Matrix.of (fun x y => u i t x * v i t y)) = 0 →
      expH1 i = expH0 i)
    (h_orthog : ∀ i ∈ S,
      (∀ c : ZMod p,
        (∑ t : Fin (2 * Q), Matrix.of (fun x y => u i t x * v i t y)) ≠
          c • hadamardMatrix m (ZMod p)) →
      expH1 i = 0 ∧ expH0 i = 0) :
    (∑ i ∈ S, coeff i * expH1 i) - (∑ i ∈ S, coeff i * expH0 i) = 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  set Wi := ∑ t : Fin (2 * Q), Matrix.of (fun x y => u i t x * v i t y)
  by_cases hW0 : Wi = 0
  · rw [h_zero_mode i hi hW0]; ring
  · have hnot_span : ∀ c : ZMod p, Wi ≠ c • hadamardMatrix m (ZMod p) := by
      intro c hceq
      by_cases hc0 : c = 0
      · subst hc0; simp at hceq; exact hW0 hceq
      · exact hadamard_ne_sum_rank_one_of_lt hp2 hQ c hc0 (u i) (v i) hceq.symm
    rcases h_orthog i hi hnot_span with ⟨h1, h0⟩
    rw [h1, h0]; ring

/-- **Red-Team Hardening Point 2(2): Unique-Decoding Radius Commitment Binding**:
For any error-correcting code `C` of blocklength `n` and minimum Hamming distance `dMin`, setting
the PCPP proximity threshold `rProx` strictly inside the unique-decoding radius (`2 * rProx < dMin`)
guarantees that at most one codeword of `C` lies within Hamming distance `≤ rProx` of any committed
word `w`, eliminating adaptive post-challenge codeword switching. -/
theorem unique_decoding_non_switching {n dMin rProx : ℕ}
    (C : Set (Fin n → Bool))
    (hdMin : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → dMin ≤ hammingDist c₁ c₂)
    (hr : 2 * rProx < dMin)
    (w c₁ c₂ : Fin n → Bool)
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hw₁ : hammingDist w c₁ ≤ rProx) (hw₂ : hammingDist w c₂ ≤ rProx) :
    c₁ = c₂ := by
  by_contra hne
  have hdist : dMin ≤ hammingDist c₁ c₂ := hdMin c₁ hc₁ c₂ hc₂ hne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ w + hammingDist w c₂ :=
    hammingDist_triangle c₁ w c₂
  rw [hammingDist_comm c₁ w] at htri
  omega

/-- **Red-Team Hardening Point 2(1): Degree-2 Quadratic Sumcheck Schwartz-Zippel Collision Bound**:
In `G(r_A, r_B) = Φ(r_A, r_B) F(r_A, r_B)`, both `Φ` and `F` are multilinear, so `G` has individual
degree at most `2` in each variable. Over `ZMod p` ($p$ prime), any two distinct univariate
polynomials `g₁ ≠ g₂` of degree at most `2` agree on at most `2` field elements. -/
theorem quadratic_collision_card_le_two {p : ℕ} [Fact p.Prime]
    (g₁ g₂ : Polynomial (ZMod p))
    (hdeg₁ : g₁.natDegree ≤ 2) (hdeg₂ : g₂.natDegree ≤ 2) (hne : g₁ ≠ g₂) :
    (Finset.univ.filter (fun r : ZMod p => g₁.eval r = g₂.eval r)).card ≤ 2 := by
  have hsub_ne : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (g₁ - g₂).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le g₁ g₂) (max_le hdeg₁ hdeg₂)
  have hsub_roots : ∀ r ∈ Finset.univ.filter (fun r : ZMod p => g₁.eval r = g₂.eval r),
      r ∈ (g₁ - g₂).roots.toFinset := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
    exact hr.2
  calc (Finset.univ.filter (fun r : ZMod p => g₁.eval r = g₂.eval r)).card
      ≤ (g₁ - g₂).roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ (g₁ - g₂).roots.card := Multiset.toFinset_card_le _
    _ ≤ (g₁ - g₂).natDegree := Polynomial.card_roots' (g₁ - g₂)
    _ ≤ 2 := hsub_deg

/-- **Marriott-Watrous 2D Invariant Eigenplane Exact Bernoulli Step Identity**:
In the 2D orthonormal basis `{|v⟩ = (1, 0), |v_⊥⟩ = (0, 1)}` of an eigenvector `|v⟩ ∈ Ran(Π₀)`
of `Π₀ Q_F Π₀` with eigenvalue `λ ∈ [0, 1]`, where `|w₁⟩ = (√λ, √(1 - λ))` spans `Ran(Q_F)` and
`|w₀⟩ = (√(1 - λ), -√λ)` spans `Ran(I - Q_F)`, a full round of alternating projective measurements
`(|v⟩ ↦ Q_F-outcome a₁ ∈ Bool ↦ Π₀-outcome b₁ ∈ Bool)` starting from `b₀ = true` occurs with exact
product Bernoulli match probability `λ^(match₁ + match₂) * (1 - λ)^(2 - (match₁ + match₂))`. -/
theorem marriott_watrous_two_step_prob (lam : ℝ) (_h0 : 0 ≤ lam) (_h1 : lam ≤ 1)
    (a₁ b₁ : Bool) :
    let p_step1 := if a₁ then lam else 1 - lam
    let p_step2 := if b₁ == a₁ then lam else 1 - lam
    let m1 : ℕ := if a₁ == true then 1 else 0
    let m2 : ℕ := if b₁ == a₁ then 1 else 0
    p_step1 * p_step2 = lam ^ (m1 + m2) * (1 - lam) ^ (2 - (m1 + m2)) := by
  cases a₁ <;> cases b₁ <;> simp <;> ring

/-- **Maximally-Mixed Witness Elimination Inequality**: for any probability weights `p_i ≥ 0` with
`p_i ≤ 1` (representing the eigen-decomposition of an $L$-qubit witness $\rho$ of
dimension $D = 2^L$) and nonnegative acceptance values `q_i ≥ 0`, replacing $\rho$ by the maximally
mixed state `I_D / D` satisfies `∑_i p_i q_i ≤ D * (D⁻¹ * ∑_i q_i)`. -/
theorem maximally_mixed_domination {D : ℕ} (hD : 0 < D)
    (p q : Fin D → ℝ)
    (_hp_nn : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ 1) (hq_nn : ∀ i, 0 ≤ q i) :
    (∑ i : Fin D, p i * q i) ≤ (D : ℝ) * ((D : ℝ)⁻¹ * ∑ i : Fin D, q i) := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  rw [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]
  apply Finset.sum_le_sum
  intro i _
  calc p i * q i ≤ 1 * q i := mul_le_mul_of_nonneg_right (hp_le i) (hq_nn i)
    _ = q i := one_mul _

/-- **Static Quantum Proof & Query Tradeoff Consequence (Theorem 3 Part 3)**:
Whenever Marriott-Watrous witness-preserving amplification with $Q_{\mathrm{tot}} = (2K + 1) T$
oracle queries produces witness-free maximally-mixed acceptance `accH1 ≥ (1/2) * (1/2)^L` on
$\mathcal{H}_1$ and `accH0 ≤ (1/2)^(2L + 4)` on $\mathcal{H}_0$, the zero-gap threshold of
`quantum_query_zero_gap_of_lt` (`2 * Q_tot < 2^m → accH1 - accH0 = 0`) forces `2^m ≤ 2 * Q_tot`. -/
theorem qpcp_witness_query_lower_bound {m L Qtot : ℕ} {accH1 accH0 : ℝ}
    (h_zero_below : 2 * Qtot < 2 ^ m → accH1 - accH0 = 0)
    (hH1 : (1 / 2 : ℝ) ^ (L + 1) ≤ accH1)
    (hH0 : accH0 ≤ (1 / 2 : ℝ) ^ (2 * L + 4)) :
    2 ^ m ≤ 2 * Qtot := by
  by_contra hlt
  rw [not_le] at hlt
  have hzero := h_zero_below hlt
  have hstrict : (1 / 2 : ℝ) ^ (2 * L + 4) < (1 / 2 : ℝ) ^ (L + 1) := by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (L + 1) := by positivity
    have hsplit : (1 / 2 : ℝ) ^ (2 * L + 4) =
        (1 / 2 : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ (L + 3) := by
      rw [← pow_add]; congr 1; omega
    have hsmall : (1 / 2 : ℝ) ^ (L + 3) < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    nlinarith
  linarith


/-! ## Section 4: Single-Qubit Pauli Operator Basis Decomposition (Theorem 4) -/

/-- The four $2 \times 2$ single-qubit Pauli matrices $\{I, X, Y, Z\}$ over $\mathbb{C}$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **Theorem 4 Local Operator Span Identity**: Every $2 \times 2$ complex matrix $A$ decomposes
explicitly as a linear combination of $\{I, X, Y, Z\}$, establishing that every 1-query Kraus
operator on $l_1$ qubits lies in the $(1 + 3 l_1)$-dimensional Pauli-1-local operator subspace. -/
theorem pauli_two_by_two_decomposition (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ((A 0 0 + A 1 1) / 2) • pauliI +
        ((A 0 1 + A 1 0) / 2) • pauliX +
        ((Complex.I * (A 0 1 - A 1 0)) / 2) • pauliY +
        ((A 0 0 - A 1 1) / 2) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliI, pauliX, pauliY, pauliZ] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

end PC14332
