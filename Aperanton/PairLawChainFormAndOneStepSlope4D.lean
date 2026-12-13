/-
  Aperanton/PairLawChainFormAndOneStepSlope4D.lean -- THE PAIR LAW OF TWO CONSECUTIVE SLICES AND A
  TRANSPORT AS FINITE ARRAYS; THE CHAIN FORM AND THE GENERATOR FORM AS NAMED HYPOTHESES; FROM THE
  CHAIN FORM'S INEQUALITY OF THE LEVELS THE SLOPE OF THE DEFECT IS AT MOST `2 κ L` TIMES THE DROP
  OF THE EXCITED TRACE BETWEEN THE TIME EXTENTS `L - 1` AND `L` (PC1 TO PC8).

  The page: DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md,
  section 9DN (staked before this module, commit 9877e3931b).  2026-12-05.

  The setting is KE2's (`KillingCurvatureAndHalfTimeEntropy4D`): a family `M b` of finite real
  matrices with the derivative `M'` at `β`, a spectral decomposition `M β = U diag(lam) Uᵀ`, a top
  level `k₀`; `W = Uᵀ M' U`; the defect `2 log tr (M b)^L - log tr (M b)^(2L)`.

    PC1 `transport_commutator_diag_eq_zero`, `frame_derivative_diag`: for every matrix `A`,
        `(Uᵀ (A M - M A) U) k k = 0`: the rates of the levels do not see the transport.
    PC2 `pairLaw_quadratic_form`: for a symmetric array `S` with `Σ_j S i j f₀ j = 0`,
        `Σ (g_i f₀_i) S_ij (g_j f₀_j) = -(1/2) Σ (g_i - g_j)^2 (f₀_i S_ij f₀_j)`.
    PC3 `form_le_of_pairTensor_le`, `chainFormAt_of_pairTensor`: an entrywise bound of the tensor
        by the pair law off the diagonal gives the chain form `ChainFormAt`.
    PC4 `chain_rate_of_chainFormAt`: the chain form gives
        `W k k / lam k - W k₀ k₀ / lam k₀ ≤ κ (lam k₀ / lam k - 1)` for every level.
    PC5 `hasDerivAt_defect_le_of_levelBound`: KE2 with a general bound of the rates;
        `hasDerivAt_defect_le_oneStep_of_chainRate`, `..._of_chainFormAt`:
        `A' ≤ 2 κ L Σ (r_k^(L-1) - r_k^L)`, `r_k = lam k / lam k₀`.
    PC6 `oneStep_term_le_entropy_plus_deep`, `hasDerivAt_defect_le_entropy_plus_deep_of_chainRate`:
        `A' ≤ 2 κ ((e - 1) Σ r_k^L log(1 / r_k^L) + Σ_{r_k < 1/e} L r_k^(L-1))`.
    PC7 `oneSided_of_generatorFormAt`, `hasDerivAt_defect_le_entropy_of_generatorFormAt`: the
        generator form `GeneratorFormAt` gives KE2's hypothesis and, with it, KE2's conclusion.
    PC8 `chain_rate_add_le`: the chain rates of independent systems add within one constant.

  WHAT THIS IS NOT.  Nothing here bounds `κ` or `c₁`; the sum over the deep levels of PC6 is not
  bounded; no weld to the walk is made.  PC7 does not weaken KE2's hypothesis.  The pair law is
  an array of real numbers; no measure on a lattice is constructed.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.KillingCurvatureAndHalfTimeEntropy4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

open Matrix Finset

namespace Aperanton.PairLawChainFormAndOneStepSlope4D

open Aperanton.KillingCurvatureAndHalfTimeEntropy4D

noncomputable section

/-! ## Part 0. Real numbers -/

/-- **PC8, the product test on the levels (`chain_rate_add_le`).** For two independent systems
    the levels multiply (`a b` is the inverse of the product level) and the rates add: the chain
    inequality passes to the product with the same constant, because
    `(a b - 1) - (a - 1) - (b - 1) = (a - 1)(b - 1) ≥ 0`. -/
theorem chain_rate_add_le {κ a b ρ₁ ρ₂ : ℝ} (hκ : 0 ≤ κ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h₁ : ρ₁ ≤ κ * (a - 1)) (h₂ : ρ₂ ≤ κ * (b - 1)) : ρ₁ + ρ₂ ≤ κ * (a * b - 1) := by
  have h : 0 ≤ κ * ((a - 1) * (b - 1)) :=
    mul_nonneg hκ (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
  have e : κ * (a * b - 1) = κ * (a - 1) + κ * (b - 1) + κ * ((a - 1) * (b - 1)) := by ring
  rw [e]
  linarith

/-- The chord of the exponential on `[0, 1]`: `exp u ≤ 1 + (e - 1) u`. -/
lemma exp_le_chord {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    Real.exp u ≤ 1 + (Real.exp 1 - 1) * u := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr h1) h0
    (by ring : 1 - u + u = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  have e : 1 - u + u * Real.exp 1 = 1 + (Real.exp 1 - 1) * u := by ring
  linarith

/-- **PC6, one level (`oneStep_term_le_entropy_plus_deep`).** For a level `0 < r ≤ 1` and a time
    extent `L ≥ 1`: the one-step term `L (r^(L-1) - r^L)` is at most `(e - 1)` times the entropy
    term `r^L log(1 / r^L)`, plus `L r^(L-1)` when the level is more than one unit above the
    vacuum (`r < 1/e`). -/
theorem oneStep_term_le_entropy_plus_deep {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {L : ℕ}
    (hL : 0 < L) :
    (L : ℝ) * (r ^ (L - 1) - r ^ L) ≤
      (Real.exp 1 - 1) * (r ^ L * Real.log (1 / r ^ L)) +
        (if r < (Real.exp 1)⁻¹ then (L : ℝ) * r ^ (L - 1) else 0) := by
  have hL1 : 1 ≤ L := hL
  have hpow : r ^ L = r ^ (L - 1) * r := by
    rw [← pow_succ, Nat.sub_add_cancel hL1]
  have hlog : Real.log (1 / r ^ L) = (L : ℝ) * Real.log (1 / r) := by
    rw [one_div, ← inv_pow, Real.log_pow, one_div]
  have hlog0 : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr1)
  have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hp1 : 0 ≤ r ^ (L - 1) := pow_nonneg hr0.le _
  have hpL : 0 ≤ r ^ L := pow_nonneg hr0.le _
  have he : (0 : ℝ) ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
  have hent : 0 ≤ (Real.exp 1 - 1) * (r ^ L * Real.log (1 / r ^ L)) := by
    rw [hlog]
    exact mul_nonneg he (mul_nonneg hpL (mul_nonneg hL0 hlog0))
  by_cases h : r < (Real.exp 1)⁻¹
  · rw [ite_eq_left h]
    have h1 : (L : ℝ) * (r ^ (L - 1) - r ^ L) ≤ (L : ℝ) * r ^ (L - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hpL) hL0
    linarith
  · rw [ite_eq_right h, add_zero, hlog]
    have hr : (Real.exp 1)⁻¹ ≤ r := not_lt.mp h
    have hu1 : Real.log (1 / r) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (one_div_pos.mpr hr0)]
      have h2 := one_div_le_one_div_of_le (inv_pos.mpr (Real.exp_pos 1)) hr
      have h3 : 1 / (Real.exp 1)⁻¹ = Real.exp 1 := by rw [one_div, inv_inv]
      rw [h3] at h2
      exact h2
    have hchord := exp_le_chord hlog0 hu1
    rw [Real.exp_log (one_div_pos.mpr hr0)] at hchord
    have h4 : 1 - r ≤ (Real.exp 1 - 1) * (r * Real.log (1 / r)) := by
      have h5 := mul_le_mul_of_nonneg_left hchord hr0.le
      rw [mul_one_div_cancel hr0.ne'] at h5
      have h6 : r * (1 + (Real.exp 1 - 1) * Real.log (1 / r)) =
          r + (Real.exp 1 - 1) * (r * Real.log (1 / r)) := by ring
      rw [h6] at h5
      linarith
    have h7 : (L : ℝ) * (r ^ (L - 1) - r ^ L) = (L : ℝ) * r ^ (L - 1) * (1 - r) := by
      rw [hpow]
      ring
    have h8 : (Real.exp 1 - 1) * (r ^ L * ((L : ℝ) * Real.log (1 / r))) =
        (L : ℝ) * r ^ (L - 1) * ((Real.exp 1 - 1) * (r * Real.log (1 / r))) := by
      rw [hpow]
      ring
    rw [h7, h8]
    exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hL0 hp1)

/-! ## Part 1. PC1: the rates of the levels do not see the transport -/

/-- **PC1 (`transport_commutator_diag_eq_zero`).** In the eigenbasis of `Mβ = U diag(lam) Uᵀ` the
    commutator of ANY matrix `A` with `Mβ` has zero diagonal. -/
theorem transport_commutator_diag_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (U Mβ A : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1)
    (hspec : Mβ = U * diagonal lam * Uᵀ) (k : I) :
    (Uᵀ * (A * Mβ - Mβ * A) * U) k k = 0 := by
  have h1 : Uᵀ * (A * Mβ - Mβ * A) * U =
      (Uᵀ * A * U) * diagonal lam * (Uᵀ * U) - (Uᵀ * U) * diagonal lam * (Uᵀ * A * U) := by
    rw [hspec]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1, hU, Matrix.mul_one, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

/-- **PC1 (`frame_derivative_diag`).** The frame derivative `M' + (A Mβ - Mβ A)` has, in the
    eigenbasis, the diagonal of `M'`. -/
theorem frame_derivative_diag {I : Type*} [Fintype I] [DecidableEq I]
    (U Mβ M' A : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1)
    (hspec : Mβ = U * diagonal lam * Uᵀ) (k : I) :
    (Uᵀ * (M' + (A * Mβ - Mβ * A)) * U) k k = (Uᵀ * M' * U) k k := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
    transport_commutator_diag_eq_zero U Mβ A lam hU hspec k, add_zero]

/-! ## Part 2. PC2 and PC3: the pair law and the tensor as finite arrays -/

/-- **PC2, the pair-tensor identity for finite arrays (`pairLaw_quadratic_form`).** For a
    symmetric array `S` that annihilates the vacuum `f₀` (`Σ_j S i j f₀ j = 0`), the quadratic
    form of `S` on `g f₀` is minus one half of the sum over pairs of `(g_i - g_j)^2` against the
    weights `f₀_i S_ij f₀_j`. -/
theorem pairLaw_quadratic_form {I : Type*} [Fintype I]
    (S : Matrix I I ℝ) (f₀ g : I → ℝ) (hS : ∀ i j, S i j = S j i)
    (hvac : ∀ i, ∑ j, S i j * f₀ j = 0) :
    ∑ i, ∑ j, (g i * f₀ i) * S i j * (g j * f₀ j) =
      -(1 / 2) * ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * S i j * f₀ j) := by
  have h1 : ∑ i, ∑ j, g i ^ 2 * (f₀ i * S i j * f₀ j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have e : ∑ j, g i ^ 2 * (f₀ i * S i j * f₀ j) = g i ^ 2 * f₀ i * ∑ j, S i j * f₀ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e, hvac i, mul_zero]
  have h2 : ∑ i, ∑ j, g j ^ 2 * (f₀ i * S i j * f₀ j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have e : ∑ i, g j ^ 2 * (f₀ i * S i j * f₀ j) = g j ^ 2 * f₀ j * ∑ i, S j i * f₀ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hS i j]
      ring
    rw [e, hvac j, mul_zero]
  have h3 : ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * S i j * f₀ j) =
      ∑ i, ∑ j, g i ^ 2 * (f₀ i * S i j * f₀ j) + ∑ i, ∑ j, g j ^ 2 * (f₀ i * S i j * f₀ j) -
        2 * ∑ i, ∑ j, (g i * f₀ i) * S i j * (g j * f₀ j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h3, h1, h2]
  ring

/-- **PC3 (`form_le_of_pairTensor_le`).** Two symmetric arrays `S`, `N` that annihilate `f₀`: if
    off the diagonal the weights of `S` are at least `κ` times the weights of `N`, then on every
    `g f₀` the form of `S` is at most `κ` times the form of `N`. -/
theorem form_le_of_pairTensor_le {I : Type*} [Fintype I]
    (S N : Matrix I I ℝ) (f₀ : I → ℝ) (κ : ℝ)
    (hS : ∀ i j, S i j = S j i) (hSv : ∀ i, ∑ j, S i j * f₀ j = 0)
    (hN : ∀ i j, N i j = N j i) (hNv : ∀ i, ∑ j, N i j * f₀ j = 0)
    (hpt : ∀ i j, i ≠ j → κ * (f₀ i * N i j * f₀ j) ≤ f₀ i * S i j * f₀ j) (g : I → ℝ) :
    ∑ i, ∑ j, (g i * f₀ i) * S i j * (g j * f₀ j) ≤
      κ * ∑ i, ∑ j, (g i * f₀ i) * N i j * (g j * f₀ j) := by
  have key : κ * ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * N i j * f₀ j) ≤
      ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * S i j * f₀ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · calc κ * ((g i - g j) ^ 2 * (f₀ i * N i j * f₀ j))
          = (g i - g j) ^ 2 * (κ * (f₀ i * N i j * f₀ j)) := by ring
        _ ≤ (g i - g j) ^ 2 * (f₀ i * S i j * f₀ j) :=
          mul_le_mul_of_nonneg_left (hpt i j hij) (sq_nonneg _)
  rw [pairLaw_quadratic_form S f₀ g hS hSv, pairLaw_quadratic_form N f₀ g hN hNv]
  have e : κ * (-(1 / 2) * ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * N i j * f₀ j)) =
      -(1 / 2) * (κ * ∑ i, ∑ j, (g i - g j) ^ 2 * (f₀ i * N i j * f₀ j)) := by ring
  rw [e]
  linarith

/-! ## Part 3. The chain form as a named hypothesis; PC3 and PC4 -/

/-- **THE CHAIN FORM at one coupling (`ChainFormAt`).** There is a transport `A` with, for every
    vector `v`, `vᵀ (M' + (A Mβ - Mβ A)) v - ℓ vᵀ Mβ v ≤ κ (lam₀ vᵀ v - vᵀ Mβ v)`. With `lam₀` the
    top level and `ℓ` its logarithmic derivative this is `∂ 𝒫 + [A, 𝒫] ≤ κ (1 - 𝒫)` for the
    normalised chain `𝒫 = Mβ / lam₀`. -/
def ChainFormAt {I : Type*} [Fintype I] (Mβ M' : Matrix I I ℝ) (lam₀ ℓ κ : ℝ) : Prop :=
  ∃ A : Matrix I I ℝ, ∀ v : I → ℝ,
    ∑ i, ∑ j, v i * (M' + (A * Mβ - Mβ * A)) i j * v j - ℓ * ∑ i, ∑ j, v i * Mβ i j * v j ≤
      κ * (lam₀ * ∑ i, v i ^ 2 - ∑ i, ∑ j, v i * Mβ i j * v j)

/-- **PC3 (`chainFormAt_of_pairTensor`).** The pair law of a nowhere-vanishing vacuum `f₀` of a
    symmetric `Mβ` (`Mβ f₀ = lam₀ f₀`) has the weights `f₀ i Mβ i j f₀ j`. If the frame derivative
    of a transport `A` is symmetric and satisfies the vacuum condition
    `(M' + (A Mβ - Mβ A)) f₀ = ℓ lam₀ f₀`, and off the diagonal its tensor is at least `-κ` times
    the pair law, then the chain form holds with the constant `κ`. -/
theorem chainFormAt_of_pairTensor {I : Type*} [Fintype I]
    (Mβ M' A : Matrix I I ℝ) (f₀ : I → ℝ) (lam₀ ℓ κ : ℝ) (hf₀ : ∀ i, f₀ i ≠ 0)
    (hMs : ∀ i j, Mβ i j = Mβ j i) (hMv : ∀ i, ∑ j, Mβ i j * f₀ j = lam₀ * f₀ i)
    (hFs : ∀ i j, (M' + (A * Mβ - Mβ * A)) i j = (M' + (A * Mβ - Mβ * A)) j i)
    (hFv : ∀ i, ∑ j, (M' + (A * Mβ - Mβ * A)) i j * f₀ j = ℓ * (lam₀ * f₀ i))
    (hpt : ∀ i j, i ≠ j → -(κ * (f₀ i * Mβ i j * f₀ j)) ≤
      f₀ i * ((M' + (A * Mβ - Mβ * A)) i j - ℓ * Mβ i j) * f₀ j) :
    ChainFormAt Mβ M' lam₀ ℓ κ := by
  classical
  unfold ChainFormAt
  refine ⟨A, fun v ↦ ?_⟩
  set F : Matrix I I ℝ := M' + (A * Mβ - Mβ * A)
  have hS : ∀ i j, F i j - ℓ * Mβ i j = F j i - ℓ * Mβ j i := fun i j ↦ by
    rw [hFs i j, hMs i j]
  have hSv : ∀ i, ∑ j, (F i j - ℓ * Mβ i j) * f₀ j = 0 := fun i ↦ by
    have e : ∑ j, (F i j - ℓ * Mβ i j) * f₀ j =
        ∑ j, F i j * f₀ j - ℓ * ∑ j, Mβ i j * f₀ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e, hFv i, hMv i, sub_self]
  have hN : ∀ i j, (if i = j then lam₀ else 0) - Mβ i j =
      (if j = i then lam₀ else 0) - Mβ j i := fun i j ↦ by
    rw [hMs i j]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hNv : ∀ i, ∑ j, ((if i = j then lam₀ else 0) - Mβ i j) * f₀ j = 0 := fun i ↦ by
    have e : ∑ j, ((if i = j then lam₀ else 0) - Mβ i j) * f₀ j =
        ∑ j, (if i = j then lam₀ * f₀ j else 0) - ∑ j, Mβ i j * f₀ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [e, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), hMv i, sub_self]
  have hpt' : ∀ i j, i ≠ j →
      κ * (f₀ i * ((if i = j then lam₀ else 0) - Mβ i j) * f₀ j) ≤
        f₀ i * (F i j - ℓ * Mβ i j) * f₀ j := fun i j hij ↦ by
    rw [ite_eq_right hij, zero_sub]
    have e : κ * (f₀ i * -Mβ i j * f₀ j) = -(κ * (f₀ i * Mβ i j * f₀ j)) := by ring
    rw [e]
    exact hpt i j hij
  have hg : ∀ i, v i / f₀ i * f₀ i = v i := fun i ↦ div_mul_cancel₀ (v i) (hf₀ i)
  have key : ∑ i, ∑ j, (v i / f₀ i * f₀ i) * (F i j - ℓ * Mβ i j) * (v j / f₀ j * f₀ j) ≤
      κ * ∑ i, ∑ j, (v i / f₀ i * f₀ i) * ((if i = j then lam₀ else 0) - Mβ i j) *
        (v j / f₀ j * f₀ j) :=
    form_le_of_pairTensor_le (fun i j ↦ F i j - ℓ * Mβ i j)
      (fun i j ↦ (if i = j then lam₀ else 0) - Mβ i j) f₀ κ hS hSv hN hNv hpt'
      (fun i ↦ v i / f₀ i)
  simp only [hg] at key
  have eS : ∑ i, ∑ j, v i * (F i j - ℓ * Mβ i j) * v j =
      ∑ i, ∑ j, v i * F i j * v j - ℓ * ∑ i, ∑ j, v i * Mβ i j * v j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have eN : ∑ i, ∑ j, v i * ((if i = j then lam₀ else 0) - Mβ i j) * v j =
      lam₀ * ∑ i, v i ^ 2 - ∑ i, ∑ j, v i * Mβ i j * v j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e : ∑ j, v i * ((if i = j then lam₀ else 0) - Mβ i j) * v j =
        ∑ j, (if i = j then lam₀ * v i * v j else 0) - ∑ j, v i * Mβ i j * v j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [e, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    ring
  calc ∑ i, ∑ j, v i * F i j * v j - ℓ * ∑ i, ∑ j, v i * Mβ i j * v j
      = ∑ i, ∑ j, v i * (F i j - ℓ * Mβ i j) * v j := eS.symm
    _ ≤ κ * ∑ i, ∑ j, v i * ((if i = j then lam₀ else 0) - Mβ i j) * v j := key
    _ = κ * (lam₀ * ∑ i, v i ^ 2 - ∑ i, ∑ j, v i * Mβ i j * v j) := by rw [eN]

/-- The quadratic form of `X` on the `k`-th column of `U` is the diagonal entry of `Uᵀ X U`. -/
lemma quadForm_col {I : Type*} [Fintype I] (U X : Matrix I I ℝ) (k : I) :
    ∑ i, ∑ j, U i k * X i j * U j k = (Uᵀ * X * U) k k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- In the eigenbasis the matrix is the diagonal of its levels. -/
lemma conj_spec_eq_diagonal {I : Type*} [Fintype I] [DecidableEq I] (U Mβ : Matrix I I ℝ)
    (lam : I → ℝ) (hU : Uᵀ * U = 1) (hspec : Mβ = U * diagonal lam * Uᵀ) :
    Uᵀ * Mβ * U = diagonal lam := by
  have h : Uᵀ * (U * diagonal lam * Uᵀ) * U = (Uᵀ * U) * diagonal lam * (Uᵀ * U) := by
    simp only [Matrix.mul_assoc]
  rw [hspec, h, hU, Matrix.one_mul, Matrix.mul_one]

/-- A column of an orthogonal matrix has unit length. -/
lemma col_sq_sum_eq_one {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℝ)
    (hU : Uᵀ * U = 1) (k : I) : ∑ i, U i k ^ 2 = 1 := by
  have h := congrFun (congrFun hU k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ i, U i k ^ 2 = ∑ j, Uᵀ k j * U j k :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_apply]
      ring
  rw [h2]
  exact h

/-- **PC4 (`chain_rate_of_chainFormAt`).** The chain form, read on the eigenvector of the level
    `k`, is the chain inequality of that level: its rate is at most `κ (lam k₀ / lam k - 1)`. -/
theorem chain_rate_of_chainFormAt {I : Type*} [Fintype I] [DecidableEq I]
    {Mβ M' : Matrix I I ℝ} (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1)
    (hspec : Mβ = U * diagonal lam * Uᵀ) (k₀ : I) {κ : ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hcf : ChainFormAt Mβ M' (lam k₀) ((Uᵀ * M' * U) k₀ k₀ / lam k₀) κ) (k : I) :
    (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ κ * (lam k₀ / lam k - 1) := by
  unfold ChainFormAt at hcf
  obtain ⟨A, hA⟩ := hcf
  have h : ∑ i, ∑ j, U i k * (M' + (A * Mβ - Mβ * A)) i j * U j k -
      (Uᵀ * M' * U) k₀ k₀ / lam k₀ * ∑ i, ∑ j, U i k * Mβ i j * U j k ≤
        κ * (lam k₀ * ∑ i, U i k ^ 2 - ∑ i, ∑ j, U i k * Mβ i j * U j k) :=
    hA (fun i ↦ U i k)
  rw [quadForm_col U (M' + (A * Mβ - Mβ * A)) k, quadForm_col U Mβ k,
    frame_derivative_diag U Mβ M' A lam hU hspec k, conj_spec_eq_diagonal U Mβ lam hU hspec,
    Matrix.diagonal_apply_eq, col_sq_sum_eq_one U hU k] at h
  have hk : 0 < lam k := hlam_pos k
  have h2 := div_le_div_of_nonneg_right h hk.le
  have e1 : ((Uᵀ * M' * U) k k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ * lam k) / lam k =
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ := by
    rw [sub_div, mul_div_assoc, div_self hk.ne', mul_one]
  have e2 : κ * (lam k₀ * 1 - lam k) / lam k = κ * (lam k₀ / lam k - 1) := by
    rw [mul_one, mul_div_assoc, sub_div, div_self hk.ne']
  rw [e1, e2] at h2
  exact h2

/-! ## Part 4. PC5 and PC6: the slope of the defect from a bound of the rates -/

/-- **PC5, KE2 with a general bound (`hasDerivAt_defect_le_of_levelBound`).** Under
    `Σ_{k ≠ k₀} (lam k / lam k₀)^L ≤ 1`, if the rate of every excited level is at most `φ k ≥ 0`,
    the defect has a derivative `A' ≤ 2 L Σ_{k ≠ k₀} (lam k / lam k₀)^L φ k`. KE2 is
    `φ k = c₁ log(lam k₀ / lam k)`. -/
theorem hasDerivAt_defect_le_of_levelBound {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (φ : I → ℝ) (hφ : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ φ k)
    (hlev : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ φ k) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L * φ k := by
  have h1_pos : 0 < ∑ j, lam j ^ L :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) L) ⟨k₀, Finset.mem_univ k₀⟩
  have h2_pos : 0 < ∑ j, lam j ^ (2 * L) :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) (2 * L)) ⟨k₀, Finset.mem_univ k₀⟩
  have hd := SliceTransferDeriv4D.hasDerivAt_defect_levels hM U lam hU hU' hspec L hL
    (fun k ↦ (hlam_pos k).ne') h1_pos.ne' h2_pos.ne' k₀
  refine ⟨_, hd, ?_⟩
  set r : I → ℝ := fun k ↦ (lam k / lam k₀) ^ L
  set S : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j
  set Q : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j ^ 2
  have hk₀_pos : 0 < lam k₀ := hlam_pos k₀
  have hr0 : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ r k :=
    fun k _ ↦ pow_nonneg (div_nonneg (hlam_pos k).le hk₀_pos.le) L
  have hsumL : ∑ j : I, lam j ^ L = lam k₀ ^ L * (1 + S) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ L) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ L = lam k₀ ^ L * S := by
      dsimp only [S, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos L).ne']
    rw [hrem]
    ring
  have hsum2L : ∑ j : I, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * (1 + Q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ (2 * L)) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * Q := by
      dsimp only [Q, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : ((lam j / lam k₀) ^ L) ^ 2 = (lam j / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos (2 * L)).ne']
    rw [hrem]
    ring
  have hwt_eq : ∀ k : I,
      lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) =
        r k / (1 + S) - r k ^ 2 / (1 + Q) := by
    intro k
    rw [hsumL, hsum2L]
    have h1 : lam k ^ L / (lam k₀ ^ L * (1 + S)) = r k / (1 + S) := by
      dsimp only [r]
      rw [div_pow, div_mul_eq_div_div]
    have h2 : lam k ^ (2 * L) / (lam k₀ ^ (2 * L) * (1 + Q)) = r k ^ 2 / (1 + Q) := by
      dsimp only [r]
      have hp : ((lam k / lam k₀) ^ L) ^ 2 = (lam k / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, div_mul_eq_div_div]
    rw [h1, h2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [sub_self, mul_zero, zero_add]
  have hstep : ∑ k ∈ Finset.univ.erase k₀,
      (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀) ≤
      ∑ k ∈ Finset.univ.erase k₀, r k * φ k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hwt_eq k]
    obtain ⟨hw_nn, hw_le⟩ := td3_excited_weight_nonneg_and_le r k₀ hr0 hS1 hk
    calc (r k / (1 + S) - r k ^ 2 / (1 + Q)) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
        ≤ (r k / (1 + S) - r k ^ 2 / (1 + Q)) * φ k :=
          mul_le_mul_of_nonneg_left (hlev k hk) hw_nn
      _ ≤ r k * φ k := mul_le_mul_of_nonneg_right hw_le (hφ k hk)
  have hL_nn : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left hstep hL_nn

/-- **PC5, ONE-STEP (`hasDerivAt_defect_le_oneStep_of_chainRate`).** If every excited level has
    the chain rate `≤ κ (lam k₀ / lam k - 1)`, then the slope of the defect at the time extent `L`
    is at most `2 κ L` times the drop of the excited part of the trace between the extents
    `L - 1` and `L`. -/
theorem hasDerivAt_defect_le_oneStep_of_chainRate {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β κ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hκ : 0 ≤ κ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hchain : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ κ * (lam k₀ / lam k - 1)) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * κ * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) := by
  obtain ⟨A', hA', hle⟩ := hasDerivAt_defect_le_of_levelBound hM U lam hU hU' hspec L hL k₀
    hlam_pos hS1 (fun k ↦ κ * (lam k₀ / lam k - 1))
    (fun k _ ↦ mul_nonneg hκ (sub_nonneg.mpr ((one_le_div (hlam_pos k)).mpr (hlam_le k))))
    hchain
  have hL1 : 1 ≤ L := hL
  have hterm : ∀ k : I, (lam k / lam k₀) ^ L * (κ * (lam k₀ / lam k - 1)) =
      κ * ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) := fun k ↦ by
    have hne : lam k / lam k₀ ≠ 0 := (div_pos (hlam_pos k) (hlam_pos k₀)).ne'
    have hinv : lam k₀ / lam k = (lam k / lam k₀)⁻¹ := by rw [inv_div]
    have hpow : (lam k / lam k₀) ^ L = (lam k / lam k₀) ^ (L - 1) * (lam k / lam k₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hL1]
    have h1 : lam k / lam k₀ * (lam k / lam k₀)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [hinv, hpow]
    linear_combination (κ * (lam k / lam k₀) ^ (L - 1)) * h1
  have hsum : ∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L * (κ * (lam k₀ / lam k - 1)) =
      κ * ∑ k ∈ Finset.univ.erase k₀, ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  refine ⟨A', hA', ?_⟩
  calc A' ≤ 2 * (L : ℝ) *
        ∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L * (κ * (lam k₀ / lam k - 1)) := hle
    _ = 2 * κ * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) := by
      rw [hsum]
      ring

/-- **PC5, ONE-STEP from the chain form (`hasDerivAt_defect_le_oneStep_of_chainFormAt`).** -/
theorem hasDerivAt_defect_le_oneStep_of_chainFormAt {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β κ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hκ : 0 ≤ κ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hcf : ChainFormAt (M β) M' (lam k₀) ((Uᵀ * M' * U) k₀ k₀ / lam k₀) κ) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * κ * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) :=
  hasDerivAt_defect_le_oneStep_of_chainRate hM U lam hU hU' hspec L hL k₀ hlam_pos hlam_le hκ
    hS1 (fun k _ ↦ chain_rate_of_chainFormAt U lam hU hspec k₀ hlam_pos hcf k)

/-- **PC6, ENTROPY-PLUS-DEEP (`hasDerivAt_defect_le_entropy_plus_deep_of_chainRate`).** Under the
    hypotheses of ONE-STEP the slope of the defect is at most `2 κ` times: `(e - 1)` times KE2's
    entropy sum, plus the sum of `L r_k^(L-1)` over the levels with `r_k < 1/e`. -/
theorem hasDerivAt_defect_le_entropy_plus_deep_of_chainRate {I : Type*} [Fintype I]
    [DecidableEq I] {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β κ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hκ : 0 ≤ κ)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hchain : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤ κ * (lam k₀ / lam k - 1)) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * κ * ((Real.exp 1 - 1) * ∑ k ∈ Finset.univ.erase k₀,
          (lam k / lam k₀) ^ L * Real.log (1 / (lam k / lam k₀) ^ L) +
        ∑ k ∈ Finset.univ.erase k₀,
          (if lam k / lam k₀ < (Real.exp 1)⁻¹ then (L : ℝ) * (lam k / lam k₀) ^ (L - 1)
            else 0)) := by
  obtain ⟨A', hA', hle⟩ := hasDerivAt_defect_le_oneStep_of_chainRate hM U lam hU hU' hspec L hL
    k₀ hlam_pos hlam_le hκ hS1 hchain
  refine ⟨A', hA', hle.trans ?_⟩
  have hterm : ∀ k ∈ Finset.univ.erase k₀,
      (L : ℝ) * ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L) ≤
        (Real.exp 1 - 1) * ((lam k / lam k₀) ^ L * Real.log (1 / (lam k / lam k₀) ^ L)) +
          (if lam k / lam k₀ < (Real.exp 1)⁻¹ then (L : ℝ) * (lam k / lam k₀) ^ (L - 1)
            else 0) :=
    fun k _ ↦ oneStep_term_le_entropy_plus_deep (div_pos (hlam_pos k) (hlam_pos k₀))
      ((div_le_one (hlam_pos k₀)).mpr (hlam_le k)) hL
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h2κ : (0 : ℝ) ≤ 2 * κ := mul_nonneg zero_le_two hκ
  calc 2 * κ * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L)
      = 2 * κ * ((L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ (L - 1) - (lam k / lam k₀) ^ L)) := by ring
    _ ≤ 2 * κ * ((Real.exp 1 - 1) * ∑ k ∈ Finset.univ.erase k₀,
          (lam k / lam k₀) ^ L * Real.log (1 / (lam k / lam k₀) ^ L) +
        ∑ k ∈ Finset.univ.erase k₀,
          (if lam k / lam k₀ < (Real.exp 1)⁻¹ then (L : ℝ) * (lam k / lam k₀) ^ (L - 1)
            else 0)) := mul_le_mul_of_nonneg_left hsum h2κ

/-! ## Part 5. PC7: the generator form as a named hypothesis that feeds KE2 -/

/-- The first divided difference of the logarithm (`1 / a` when the two points coincide). -/
def logKernel (a b : ℝ) : ℝ :=
  if a = b then 1 / a else (Real.log a - Real.log b) / (a - b)

/-- **THE GENERATOR FORM at one coupling, in the eigenbasis (`GeneratorFormAt`).** With `W` the
    derivative of the transfer matrix in its eigenbasis and `a` the generator of a frame, the
    off-diagonal entries of the frame derivative of `H = -log(M / lam k₀)` are
    `-logKernel (lam k) (lam l) (W k l + (lam l - lam k) a k l)` and its diagonal entries are
    minus the rates. The hypothesis says `D H + c H ≥ 0` on the vectors that vanish at the top
    level `k₀`. -/
def GeneratorFormAt {I : Type*} [Fintype I] [DecidableEq I] (W : Matrix I I ℝ) (lam : I → ℝ)
    (k₀ : I) (c : ℝ) : Prop :=
  ∃ a : Matrix I I ℝ, ∀ x : I → ℝ, x k₀ = 0 →
    ∑ k, ∑ l ∈ Finset.univ.erase k,
        x k * (logKernel (lam k) (lam l) * (W k l + (lam l - lam k) * a k l)) * x l ≤
      ∑ k, (c * Real.log (lam k₀ / lam k) - (W k k / lam k - W k₀ k₀ / lam k₀)) * x k ^ 2

/-- **PC7 (`oneSided_of_generatorFormAt`).** The generator form gives the one-sided rate at every
    excited level: KE2's hypothesis. (Read on the basis vector of the level `k`.) -/
theorem oneSided_of_generatorFormAt {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (lam : I → ℝ) (k₀ : I) {c : ℝ} (hgf : GeneratorFormAt W lam k₀ c) :
    ∀ k ∈ Finset.univ.erase k₀,
      W k k / lam k - W k₀ k₀ / lam k₀ ≤ c * Real.log (lam k₀ / lam k) := by
  unfold GeneratorFormAt at hgf
  obtain ⟨a, ha⟩ := hgf
  intro k hk
  have hkne : k ≠ k₀ := Finset.ne_of_mem_erase hk
  have hx0 : (Pi.single k (1 : ℝ) : I → ℝ) k₀ = 0 := Pi.single_eq_of_ne hkne.symm _
  have h0 := ha (Pi.single k (1 : ℝ)) hx0
  have hL : ∑ i, ∑ l ∈ Finset.univ.erase i,
      (Pi.single k (1 : ℝ) : I → ℝ) i *
        (logKernel (lam i) (lam l) * (W i l + (lam l - lam i) * a i l)) *
          (Pi.single k (1 : ℝ) : I → ℝ) l = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l hl ↦ ?_
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    by_cases hik : i = k
    · have hlk : l ≠ k := by
        rw [← hik]
        exact hli
      rw [Pi.single_eq_of_ne hlk, mul_zero]
    · rw [Pi.single_eq_of_ne hik, zero_mul, zero_mul]
  have hR : ∑ i, (c * Real.log (lam k₀ / lam i) - (W i i / lam i - W k₀ k₀ / lam k₀)) *
      (Pi.single k (1 : ℝ) : I → ℝ) i ^ 2 =
        c * Real.log (lam k₀ / lam k) - (W k k / lam k - W k₀ k₀ / lam k₀) := by
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same, one_pow, mul_one]
    · intro i _ hik
      rw [Pi.single_eq_of_ne hik]
      ring
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'
  linarith [h0, hL, hR]

/-- **PC7, the weld with KE2 (`hasDerivAt_defect_le_entropy_of_generatorFormAt`).** With KE2's
    other hypotheses, the generator form gives KE2's conclusion: the slope of the defect is at
    most `2 c₁` times the entropy sum. -/
theorem hasDerivAt_defect_le_entropy_of_generatorFormAt {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀) (hc₁ : 0 ≤ c₁)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hgf : GeneratorFormAt (Uᵀ * M' * U) lam k₀ c₁) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ L) * Real.log (1 / ((lam k / lam k₀) ^ L)) :=
  hasDerivAt_defect_le_entropy_of_oneSided hM U lam hU hU' hspec L hL k₀ hlam_pos hlam_le hc₁
    hS1 (oneSided_of_generatorFormAt (Uᵀ * M' * U) lam k₀ hgf)

end

end Aperanton.PairLawChainFormAndOneStepSlope4D
