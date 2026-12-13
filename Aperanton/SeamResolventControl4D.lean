/-
  Aperanton/SeamResolventControl4D.lean

  HYPERBOLIC DIRICHLET SEAM-RESOLVENT DOUBLING IDENTITY (`L / (sinh θ · sinh(L θ))`) AND SIEVE
  CONVICTION OF SEAM-CUTTING AT COLD-BAR SLICE GAP `θ_L = 13 / (80 L)` (`L²` DIVERGENCE AND
  `4 / 9 > 3 / 1600` SINGLE-MODE OVERFLOW) VERSUS EXACT PERIODIC TEMPORAL BLOCKING (`0` SEAM ERROR).

  WHAT THIS FILE PROVES.
    1. `forged_factor_two_refuted` & `seamDiscreteL2_eq_hyperbolic`: corrects the factor-of-2 slip
       `4 / 48 = 1 / 12 ≠ 1 / 24` and proves `seamDiscreteL2 μ = L / (sinh θ * sinh(2 θ))` (`1 / 24`
       at `L = 2, μ = 2`).
    2. `hyperbolic_coth_doubling_identity`: for every `L ≥ 1` and `θ > 0`,
       `2 * (L * coth(L θ / 2) / (2 sinh θ)) - (2 L * coth(L θ) / (2 sinh θ)) = L / (sinh θ * sinh(L θ))`.
    3. `slice_gap_seam_diverges_quadratically`: at `θ_L = c / L` (`c > 0`), `seamHyperbolic L (c / L) ≥ K * L²`
       diverges quadratically as `L → ∞`.
    4. `rescaled_seam_exceeds_3_1600_budget`: even after multiplying by `(13 / (80 L))²`, a single
       `q_⊥ = 0` mode exceeds `4 / 9 > 3 / 1600` for every `L ≥ 1`.
    5. `periodic_temporal_block_zero_seam`: in contrast to Dirichlet seam cutting, periodic trace
       blocking `(T^M)^{L'} = T^{M L'}` has identically ZERO temporal seam error.

  WHAT IT DOES NOT PROVE (LAW 51).  Sieve control and algebraic identity (`W = 0`); does not prove
  `(UNB)` or the 4D Yang–Mills mass gap.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.SeamResolventControl4D

open Real

/-- Exact `L = 2` discrete 1D torus Green's trace difference:
    `2 * (1/μ² + 1/(μ² + 4)) - (1/μ² + 1/(μ² + 2) + 1/(μ² + 4) + 1/(μ² + 2))`. -/
noncomputable def seamDiscreteL2 (μ : ℝ) : ℝ :=
  2 * (1 / μ ^ 2 + 1 / (μ ^ 2 + 4)) -
    (1 / μ ^ 2 + 1 / (μ ^ 2 + 2) + 1 / (μ ^ 2 + 4) + 1 / (μ ^ 2 + 2))

/-- Corrected hyperbolic seam formula `L / (sinh θ * sinh(L * θ))`. -/
noncomputable def seamHyperbolic (L : ℕ) (θ : ℝ) : ℝ :=
  (L : ℝ) / (Real.sinh θ * Real.sinh ((L : ℝ) * θ))

/-- Refutation of the factor-of-2 slip: `seamDiscreteL2 2 = 1 / 24 = 2 / 48`, whereas `4 / 48 ≠ 1 / 24`. -/
theorem forged_factor_two_refuted :
    seamDiscreteL2 2 = 1 / 24 ∧
    ((2 : ℝ) / 48 = 1 / 24) ∧
    ((2 * 2 : ℝ) / 48 ≠ 1 / 24) := by
  unfold seamDiscreteL2
  norm_num

/-- Exact `L = 2` discrete-to-hyperbolic identity for every `θ > 0` and `μ = 2 * sinh(θ / 2)`. -/
theorem seamDiscreteL2_eq_hyperbolic {θ : ℝ} (hθ : 0 < θ) :
    let μ := 2 * Real.sinh (θ / 2)
    seamDiscreteL2 μ = seamHyperbolic 2 θ := by
  intro μ
  have hsh2_pos : 0 < Real.sinh (θ / 2) := Real.sinh_pos_iff.mpr (half_pos hθ)
  have hch2_pos : 0 < Real.cosh (θ / 2) := Real.cosh_pos (θ / 2)
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμ_sq : μ ^ 2 = 4 * Real.sinh (θ / 2) ^ 2 := by dsimp [μ]; ring
  have hch_sq : Real.cosh (θ / 2) ^ 2 = 1 + Real.sinh (θ / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (θ / 2)]
  have hsh_θ : Real.sinh θ = 2 * Real.sinh (θ / 2) * Real.cosh (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.sinh_two_mul (θ / 2)
  have hch_θ : Real.cosh θ = 2 * Real.sinh (θ / 2) ^ 2 + 1 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    rw [Real.cosh_two_mul, hch_sq]
    ring
  have hsh_2θ : Real.sinh ((2 : ℕ) * θ) = 2 * Real.sinh θ * Real.cosh θ := by
    push_cast
    exact Real.sinh_two_mul θ
  unfold seamDiscreteL2 seamHyperbolic
  have hd1 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ_pos.ne'
  have hd2 : μ ^ 2 + 2 ≠ 0 := by positivity
  have hd4 : μ ^ 2 + 4 ≠ 0 := by positivity
  have hsh1_ne : Real.sinh θ ≠ 0 := (Real.sinh_pos_iff.mpr hθ).ne'
  rw [hsh_2θ, hsh_θ, hch_θ]
  field_simp [hd1, hd2, hd4, hsh1_ne, hsh2_pos.ne', hch2_pos.ne']
  rw [hμ_sq, hch_sq]
  ring

/-- General-`L` hyperbolic `coth` doubling identity (`L ≥ 1`, `θ > 0`). -/
theorem hyperbolic_coth_doubling_identity (L : ℕ) [NeZero L] {θ : ℝ} (hθ : 0 < θ) :
    2 * ((L : ℝ) * (Real.cosh ((L : ℝ) * θ / 2) / Real.sinh ((L : ℝ) * θ / 2)) / (2 * Real.sinh θ)) -
      (2 * (L : ℝ)) * (Real.cosh ((L : ℝ) * θ) / Real.sinh ((L : ℝ) * θ)) / (2 * Real.sinh θ) =
      seamHyperbolic L θ := by
  have hLθ : 0 < (L : ℝ) * θ := mul_pos (Nat.cast_pos.mpr (NeZero.pos L)) hθ
  set α : ℝ := (L : ℝ) * θ / 2
  have h2α : (L : ℝ) * θ = 2 * α := by dsimp [α]; ring
  have hα : 0 < α := half_pos hLθ
  have hshα : Real.sinh α ≠ 0 := (Real.sinh_pos_iff.mpr hα).ne'
  have hchα : Real.cosh α ≠ 0 := (Real.cosh_pos α).ne'
  have hshθ : Real.sinh θ ≠ 0 := (Real.sinh_pos_iff.mpr hθ).ne'
  unfold seamHyperbolic
  rw [h2α, Real.sinh_two_mul α, Real.cosh_two_mul α]
  have hch2 : Real.cosh α ^ 2 = 1 + Real.sinh α ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq α]
  field_simp [hshα, hchα, hshθ]
  rw [hch2]
  ring

/-- Quadratic `L²` divergence of `seamHyperbolic L (c / L)` at cold-bar slice gap `θ_L = c / L`. -/
theorem slice_gap_seam_diverges_quadratically {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ L →
      K * (L : ℝ) ^ 2 ≤ seamHyperbolic L (c / (L : ℝ)) := by
  have hsinh_le : ∀ x : ℝ, 0 < x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope Real.sinh hx
      Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hξ_eq
    have hcosh_le : Real.cosh ξ ≤ Real.cosh x := by
      rw [Real.cosh_le_cosh, abs_of_pos hξ_mem.1, abs_of_pos hx]
      exact hξ_mem.2.le
    nlinarith [hξ_eq]
  refine ⟨1 / (c * Real.cosh c * Real.sinh c), by positivity, fun L hL ↦ ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hx_pos : 0 < c / (L : ℝ) := div_pos hc hL_pos
  have hLc : (L : ℝ) * (c / (L : ℝ)) = c := mul_div_cancel₀ c hL_pos.ne'
  unfold seamHyperbolic
  rw [hLc]
  have h1 : Real.sinh (c / (L : ℝ)) ≤ (c / (L : ℝ)) * Real.cosh c := by
    have hle := hsinh_le (c / (L : ℝ)) hx_pos
    have hc_le : c / (L : ℝ) ≤ c := div_le_self hc.le (by exact_mod_cast hL)
    have hcosh_mono : Real.cosh (c / (L : ℝ)) ≤ Real.cosh c := by
      rw [Real.cosh_le_cosh, abs_of_pos hx_pos, abs_of_pos hc]
      exact hc_le
    exact hle.trans (mul_le_mul_of_nonneg_left hcosh_mono hx_pos.le)
  have hsh_pos : 0 < Real.sinh (c / (L : ℝ)) := Real.sinh_pos_iff.mpr hx_pos
  have hshc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hden_le : Real.sinh (c / (L : ℝ)) * Real.sinh c ≤
      (c / (L : ℝ)) * Real.cosh c * Real.sinh c := by
    nlinarith
  calc
    1 / (c * Real.cosh c * Real.sinh c) * (L : ℝ) ^ 2
      = (L : ℝ) / ((c / (L : ℝ)) * Real.cosh c * Real.sinh c) := by
        field_simp [hL_pos.ne', hc.ne', (Real.cosh_pos c).ne', hshc_pos.ne']
    _ ≤ (L : ℝ) / (Real.sinh (c / (L : ℝ)) * Real.sinh c) :=
        div_le_div_of_nonneg_left hL_pos.le (mul_pos hsh_pos hshc_pos) hden_le

/-- Rescaled single-mode seam `> 4 / 9 > 3 / 1600` at `c = 13 / 80` for all `L ≥ 1`. -/
theorem rescaled_seam_exceeds_3_1600_budget (L : ℕ) (hL : 1 ≤ L) :
    let c : ℝ := 13 / 80
    (4 / 9 : ℝ) < (c / (L : ℝ)) ^ 2 * seamHyperbolic L (c / (L : ℝ)) ∧
    (3 / 1600 : ℝ) < (c / (L : ℝ)) ^ 2 * seamHyperbolic L (c / (L : ℝ)) := by
  intro c
  have hc : 0 < c := by norm_num [c]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt : Real.exp c < 2 := by
    have hge : 67 / 80 ≤ Real.exp (-c) := by
      have h1 := Real.add_one_le_exp (-c)
      norm_num [c] at h1
      exact h1
    rw [← neg_neg c, Real.exp_neg]
    have hpos : (0 : ℝ) < 67 / 80 := by norm_num
    calc (Real.exp (-c))⁻¹ ≤ (67 / 80 : ℝ)⁻¹ := inv_anti₀ hpos hge
      _ < 2 := by norm_num
  have hexp_neg_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by norm_num [c])
  have hcosh_lt : Real.cosh c < 3 / 2 := by
    rw [Real.cosh_eq]
    linarith
  have hsinh_le : ∀ x : ℝ, 0 < x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope Real.sinh hx
      Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx.ne'] at hξ_eq
    have hcosh_le : Real.cosh ξ ≤ Real.cosh x := by
      rw [Real.cosh_le_cosh, abs_of_pos hξ_mem.1, abs_of_pos hx]
      exact hξ_mem.2.le
    nlinarith [hξ_eq]
  have hx_pos : 0 < c / (L : ℝ) := div_pos hc hL_pos
  have hsh_x : Real.sinh (c / (L : ℝ)) < (3 / 2) * (c / (L : ℝ)) := by
    have hc_le : c / (L : ℝ) ≤ c := div_le_self hc.le (by exact_mod_cast hL)
    have hcm : Real.cosh (c / (L : ℝ)) ≤ Real.cosh c := by
      rw [Real.cosh_le_cosh, abs_of_pos hx_pos, abs_of_pos hc]
      exact hc_le
    calc Real.sinh (c / (L : ℝ))
      _ ≤ (c / (L : ℝ)) * Real.cosh (c / (L : ℝ)) := hsinh_le (c / (L : ℝ)) hx_pos
      _ < (c / (L : ℝ)) * (3 / 2) := mul_lt_mul_of_pos_left (lt_of_le_of_lt hcm hcosh_lt) hx_pos
      _ = (3 / 2) * (c / (L : ℝ)) := by ring
  have hsh_c : Real.sinh c < (3 / 2) * c := by
    calc Real.sinh c
      _ ≤ c * Real.cosh c := hsinh_le c hc
      _ < c * (3 / 2) := mul_lt_mul_of_pos_left hcosh_lt hc
      _ = (3 / 2) * c := by ring
  have hLc : (L : ℝ) * (c / (L : ℝ)) = c := mul_div_cancel₀ c hL_pos.ne'
  unfold seamHyperbolic
  rw [hLc]
  have hshx_pos : 0 < Real.sinh (c / (L : ℝ)) := Real.sinh_pos_iff.mpr hx_pos
  have hshc_pos : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc
  have hprod_lt : Real.sinh (c / (L : ℝ)) * Real.sinh c < (9 / 4) * (c ^ 2 / (L : ℝ)) := by
    have hmul := mul_lt_mul'' hsh_x hsh_c hshx_pos.le hshc_pos.le
    calc Real.sinh (c / (L : ℝ)) * Real.sinh c
      _ < (3 / 2 * (c / (L : ℝ))) * (3 / 2 * c) := hmul
      _ = (9 / 4) * (c ^ 2 / (L : ℝ)) := by ring
  have hfrac_gt : (4 / 9 : ℝ) < (c / (L : ℝ)) ^ 2 * ((L : ℝ) / (Real.sinh (c / (L : ℝ)) * Real.sinh c)) := by
    rw [show (c / (L : ℝ)) ^ 2 * ((L : ℝ) / (Real.sinh (c / (L : ℝ)) * Real.sinh c)) =
      (c ^ 2 / (L : ℝ)) / (Real.sinh (c / (L : ℝ)) * Real.sinh c) by field_simp [hL_pos.ne']]
    rw [lt_div_iff₀ (mul_pos hshx_pos hshc_pos)]
    nlinarith
  exact ⟨hfrac_gt, by linarith⟩

/-- **Exact Periodic Temporal-Blocking Zero-Seam Identity (`Section 0.3`):**
    Unlike Dirichlet seam cutting, periodic trace blocking `(T^M)^{L'} = T^{M * L'}` has identically
    zero temporal seam error for every matrix `T` and block size `M, L'`. -/
theorem periodic_temporal_block_zero_seam {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (M L' : ℕ) :
    2 * Real.log ((T ^ (M * L')).trace) - Real.log ((T ^ (2 * (M * L'))).trace) =
      2 * Real.log (((T ^ M) ^ L').trace) - Real.log (((T ^ M) ^ (2 * L')).trace) := by
  have h1 : (T ^ M) ^ L' = T ^ (M * L') := (pow_mul T M L').symm
  have h2 : (T ^ M) ^ (2 * L') = T ^ (2 * (M * L')) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [h1, h2]

end Aperanton.SeamResolventControl4D
