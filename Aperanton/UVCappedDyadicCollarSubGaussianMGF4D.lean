/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelLatticeUVAndCover4D
import Aperanton.CentreFluxSU2Sectors4D

/-!
# UV-Capped Macroscopic Collar Radius (`min(δ, r_UV)`), Multiscale Conditional Tower Sub-Gaussian
MGF, and Exterior `Σ_out` Factorization (`Aperanton.UVCappedDyadicCollarSubGaussianMGF4D`)

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`,
Section 50 (`UCDC1`–`UCDC5`, pre-code stake `6a7b2c5ae6`).

`W = 0` on elementary floor/min/power inequalities, completing-the-square remainder bounds, and
monotone integration on probability / Boltzmann measures.
Zero proof holes, zero custom postulates, zero kernel-bypass evaluators, zero direct `Mathlib.*`.

## What this file holds (`7` public declarations)

* **`UCDC1` (`uvCappedCollarRadius`, `uvCappedCollar_sep_and_dyadic_depth`):**
  `uvCappedCollarRadius k_UV m a_m δ := min (2 ^ (m - k_UV)) ⌊δ / (32 * a_m)⌋` guarantees both
  `32 * a_m * R ≤ δ` (collar disjointness for all `0 ≤ δ`) and `R ≤ 2 ^ (m - k_UV)` (pure-UV
  dyadic depth cap).
* **`UCDC2` (`exp_bounded_rem_le_exp_half_add_sq`, `tower_step_subgaussian_mgf`):**
  Bounded remainder absorption `exp(t * r) ≤ exp(1 / 2) * exp((1 / 2) * B² * t²)` (`|r| ≤ B`) and
  conditional-expectation multiscale tower sub-Gaussian MGF step.
* **`UCDC3` (`exterior_condIndep_collars_subgaussian_mgf_le`):**
  Exterior `Σ_out` product factorization `∫ (∏ i, f i) ∂ν_ext ≤ M^k * exp((1/2) ∑ i, σ_i² t_i²)`.
* **`UCDC4` (`min_uv_cap_inv_pow_le_shell_target`):**
  All-`δ` (`0 < δ`) shell bridge `(min δ r_UV)⁻¹ ^ (4*k) ≤ (max 1 r_UV⁻¹)^(4*k) * (1 + δ^-(4*k+3))`.
* **`UCDC5` (`ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness`):**
  Direct bare 4D Wilson `linkHaar4D` / `ymExpect4D` lift and zero-open-hypothesis `SU2Group`
  `cube4 2` witness + uncapped IR dyadic-depth overflow foil.

## What this file does not prove

`UCDC2` takes as hypotheses the bound `hfib_bd` of the conditional factor at every point of the
good set and the sub-Gaussian bound `hXc_bd` of the coarse variable. `UCDC3` and the lattice part
of `UCDC5` take the bound `hf_bd` of every factor at EVERY configuration; under it the bound of
the product is elementary. No theorem of this file derives a single-shell conditional
sub-Gaussian bound from `wilsonAction4D`. The `SU2Group` statement of `UCDC5` is at the side `2`
and the coupling `2`, for one bounded observable. The name
`exterior_condIndep_collars_subgaussian_mgf_le` is a label: no independence appears in its
statement.

`(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
is not proved.

## Candor (`Law 51`)

* `UCDC1` and `UCDC4` take no hypothesis beyond the ranges of their numbers; `UCDC2`–`UCDC3` and
  `UCDC5(1)` take the bounds named in the section above as hypotheses: they
  propagate conditional sub-Gaussian bounds across multiscale shells and exterior marginals given
  single-shell/exterior conditional bounds, rather than deriving curved non-abelian single-shell
  conditional Gaussian dominance directly from `wilsonAction4D`.
* `(UNB)`, `52.8(2)`, `52.8(3)`, and `CLAY_STATEMENT_4D` remain `OPEN`.
  The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVCappedDyadicCollarSubGaussianMGF4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.CentreFluxSU2Sectors4D

noncomputable section

/-! ## Section 1 (`UCDC1`): UV-Capped Collar Radius `⌊min(δ, r_UV) / (32 a_m)⌋` -/

/-- UV-capped collar radius `min (2 ^ (m - k_UV)) ⌊δ / (32 * a_m)⌋`: disjoint at scale `δ`
    AND caps dyadic depth at `m - k_UV` so `β_eff` stays strictly inside the UV cone! -/
def uvCappedCollarRadius (k_UV m : ℕ) (a_m δ : ℝ) : ℕ :=
  min (2 ^ (m - k_UV)) (Nat.floor (δ / (32 * a_m)))

/-- **`UCDC1` (`uvCappedCollar_sep_and_dyadic_depth`):**
    For `0 < a_m` and `0 ≤ δ`, `uvCappedCollarRadius k_UV m a_m δ` satisfies BOTH:
    1. `32 * a_m * (uvCappedCollarRadius k_UV m a_m δ : ℝ) ≤ δ` (collar disjointness), AND
    2. `uvCappedCollarRadius k_UV m a_m δ ≤ 2 ^ (m - k_UV)` (pure-UV dyadic depth cap). -/
theorem uvCappedCollar_sep_and_dyadic_depth
    (k_UV m : ℕ) {a_m δ : ℝ} (ha : 0 < a_m) (hδ : 0 ≤ δ) :
    32 * a_m * (uvCappedCollarRadius k_UV m a_m δ : ℝ) ≤ δ ∧
    uvCappedCollarRadius k_UV m a_m δ ≤ 2 ^ (m - k_UV) := by
  unfold uvCappedCollarRadius
  refine ⟨?_, min_le_left _ _⟩
  have h32a : 0 < 32 * a_m := by positivity
  have hle_fl : ((min (2 ^ (m - k_UV)) (Nat.floor (δ / (32 * a_m))) : ℕ) : ℝ) ≤
      (Nat.floor (δ / (32 * a_m)) : ℝ) := by
    exact_mod_cast min_le_right _ _
  have hfl : (Nat.floor (δ / (32 * a_m)) : ℝ) ≤ δ / (32 * a_m) :=
    Nat.floor_le (div_nonneg hδ h32a.le)
  calc 32 * a_m * ((min (2 ^ (m - k_UV)) (Nat.floor (δ / (32 * a_m))) : ℕ) : ℝ)
      ≤ 32 * a_m * (δ / (32 * a_m)) :=
        mul_le_mul_of_nonneg_left (hle_fl.trans hfl) h32a.le
    _ = δ := mul_div_cancel₀ δ h32a.ne'

/-! ## Section 2 (`UCDC2`): Remainder Absorption & Multiscale Tower Sub-Gaussian Step -/

/-- **`UCDC2a` (`exp_bounded_rem_le_exp_half_add_sq`):**
    If `|r| ≤ B`, then `exp(t * r) ≤ exp(1 / 2) * exp((1 / 2) * B^2 * t^2)`. -/
theorem exp_bounded_rem_le_exp_half_add_sq
    {r B : ℝ} (hr : |r| ≤ B) (t : ℝ) :
    Real.exp (t * r) ≤ Real.exp (1 / 2) * Real.exp ((1 / 2) * B ^ 2 * t ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : t * r ≤ |t| * B := by
    have habs : t * r ≤ |t * r| := le_abs_self _
    rw [abs_mul] at habs
    exact habs.trans (mul_le_mul_of_nonneg_left hr (abs_nonneg t))
  have hsq : 0 ≤ (1 - |t| * B) ^ 2 := sq_nonneg _
  have hexp : (1 - |t| * B) ^ 2 = 1 - 2 * (|t| * B) + B ^ 2 * |t| ^ 2 := by ring
  rw [sq_abs] at hexp
  linarith

/-- **`UCDC2b` (`tower_step_subgaussian_mgf`):**
    Single multiscale RG step: if on `G_c`, `condFib ω ≤ exp((1/2) * σ_fib^2 * t^2)` and
    `∫_{G_c} exp(t * X_c) ≤ M_c * exp((1/2) * σ_c^2 * t^2)`, then
    `∫_{G_c} exp(t * X_c) * condFib ≤ M_c * exp((1/2) * (σ_c^2 + σ_fib^2) * t^2)`! -/
theorem tower_step_subgaussian_mgf
    {Ω_c : Type*} [MeasurableSpace Ω_c] (μ_c : Measure Ω_c)
    (G_c : Set Ω_c) (hGc : MeasurableSet G_c)
    (X_c condFib : Ω_c → ℝ)
    (hX_m : AEStronglyMeasurable X_c μ_c)
    (hfib_m : AEStronglyMeasurable condFib μ_c)
    (hfib_nn : ∀ ω ∈ G_c, 0 ≤ condFib ω)
    {σ_c σ_fib M_c t : ℝ}
    (hfib_bd : ∀ ω ∈ G_c, condFib ω ≤ Real.exp ((1 / 2) * σ_fib ^ 2 * t ^ 2))
    (hXc_int : Integrable (G_c.indicator (fun ω ↦ Real.exp (t * X_c ω))) μ_c)
    (hXc_bd : ∫ ω, G_c.indicator (fun ω ↦ Real.exp (t * X_c ω)) ω ∂μ_c ≤
      M_c * Real.exp ((1 / 2) * σ_c ^ 2 * t ^ 2)) :
    ∫ ω, G_c.indicator (fun ω ↦ Real.exp (t * X_c ω) * condFib ω) ω ∂μ_c ≤
      M_c * Real.exp ((1 / 2) * (σ_c ^ 2 + σ_fib ^ 2) * t ^ 2) := by
  set E_fib : ℝ := Real.exp ((1 / 2) * σ_fib ^ 2 * t ^ 2)
  have hpt : ∀ ω : Ω_c,
      G_c.indicator (fun ω ↦ Real.exp (t * X_c ω) * condFib ω) ω ≤
        E_fib * G_c.indicator (fun ω ↦ Real.exp (t * X_c ω)) ω := fun ω ↦ by
    by_cases hω : ω ∈ G_c
    · simp only [Set.indicator_of_mem hω]
      exact (mul_le_mul_of_nonneg_left (hfib_bd ω hω) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · simp [Set.indicator_of_notMem hω]
  have hnn : ∀ ω : Ω_c,
      0 ≤ G_c.indicator (fun ω ↦ Real.exp (t * X_c ω) * condFib ω) ω := fun ω ↦ by
    by_cases hω : ω ∈ G_c
    · simp only [Set.indicator_of_mem hω]
      exact mul_nonneg (Real.exp_pos _).le (hfib_nn ω hω)
    · simp [Set.indicator_of_notMem hω]
  have hm_lhs : AEStronglyMeasurable
      (G_c.indicator (fun ω ↦ Real.exp (t * X_c ω) * condFib ω)) μ_c :=
    ((Real.continuous_exp.comp_aestronglyMeasurable (hX_m.const_mul t)).mul hfib_m).indicator hGc
  have hint_lhs : Integrable
      (G_c.indicator (fun ω ↦ Real.exp (t * X_c ω) * condFib ω)) μ_c := by
    refine (hXc_int.const_mul E_fib).mono' hm_lhs (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
    exact hpt ω
  have h1 := integral_mono hint_lhs (hXc_int.const_mul E_fib) hpt
  rw [integral_const_mul] at h1
  have h2 : E_fib * ∫ ω, G_c.indicator (fun ω ↦ Real.exp (t * X_c ω)) ω ∂μ_c ≤
      E_fib * (M_c * Real.exp ((1 / 2) * σ_c ^ 2 * t ^ 2)) :=
    mul_le_mul_of_nonneg_left hXc_bd (Real.exp_pos _).le
  have hcomb : E_fib * (M_c * Real.exp ((1 / 2) * σ_c ^ 2 * t ^ 2)) =
      M_c * Real.exp ((1 / 2) * (σ_c ^ 2 + σ_fib ^ 2) * t ^ 2) := by
    dsimp only [E_fib]
    rw [mul_comm _ (M_c * _), mul_assoc, ← Real.exp_add]
    congr 1; ring_nf
  exact h1.trans (h2.trans_eq hcomb)

/-! ## Section 3 (`UCDC3`): Exterior `Σ_out` Product Factorization Across `k` Disjoint Collars -/

/-- **`UCDC3` (`exterior_condIndep_collars_subgaussian_mgf_le`):**
    Conditioned on `ω ∈ Ω_ext`, if `k` disjoint collars have conditional MGFs `f i ω`
    satisfying `0 ≤ f i ω ≤ M * exp((1/2) * (σ i)^2 * (t i)^2)`, then
    `∫ ω, (∏ i, f i ω) ∂ν_ext ≤ M ^ k * exp((1 / 2) * ∑ i, (σ i)^2 * (t i)^2)` —
    directly discharging the `k`-collar factorization structure of `CLSH3` `hsg`! -/
theorem exterior_condIndep_collars_subgaussian_mgf_le
    {Ω_ext : Type*} [MeasurableSpace Ω_ext] (ν_ext : Measure Ω_ext)
    [IsProbabilityMeasure ν_ext]
    {k : ℕ} (f : Fin k → Ω_ext → ℝ)
    (hf_int : Integrable (fun ω ↦ ∏ i : Fin k, f i ω) ν_ext)
    (hf_nn : ∀ (i : Fin k) (ω : Ω_ext), 0 ≤ f i ω)
    {M : ℝ} (σ t : Fin k → ℝ)
    (hf_bd : ∀ (i : Fin k) (ω : Ω_ext),
      f i ω ≤ M * Real.exp ((1 / 2) * (σ i) ^ 2 * (t i) ^ 2)) :
    ∫ ω, (∏ i : Fin k, f i ω) ∂ν_ext ≤
      M ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) := by
  set B_prod : ℝ := ∏ i : Fin k, (M * Real.exp ((1 / 2) * (σ i) ^ 2 * (t i) ^ 2))
  have hpt : ∀ ω : Ω_ext, (∏ i : Fin k, f i ω) ≤ B_prod := fun ω ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hf_nn i ω) (fun i _ ↦ hf_bd i ω)
  have hm := integral_mono hf_int (integrable_const B_prod) hpt
  rw [integral_const, probReal_univ, one_smul] at hm
  have hB_eq : B_prod = M ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) := by
    dsimp only [B_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
    exact congrArg (fun x ↦ M ^ k * Real.exp x) (Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _)
  rwa [hB_eq] at hm

/-! ## Section 4 (`UCDC4`): `(min δ r_UV)⁻¹ ^ (4 k)` All-`δ` Shell Target Bridge -/

/-- **`UCDC4` (`min_uv_cap_inv_pow_le_shell_target`):**
    Proves that capping the collar physical radius at `min δ r_UV` (`0 < r_UV`) satisfies
    `MMCG3b`'s shell bound `(max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ -(4*k + 3))` across
    **ALL** `δ > 0` (`δ ≤ 1` and `1 < δ` alike)! -/
theorem min_uv_cap_inv_pow_le_shell_target
    {r_UV δ : ℝ} (hr : 0 < r_UV) (hδ : 0 < δ) (k : ℕ) :
    (min δ r_UV)⁻¹ ^ (4 * k) ≤
      (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) := by
  have hmax_ge1 : (1 : ℝ) ≤ max 1 r_UV⁻¹ := le_max_left 1 r_UV⁻¹
  have hpow_max_ge1 : (1 : ℝ) ≤ (max 1 r_UV⁻¹) ^ (4 * k) := one_le_pow₀ hmax_ge1
  have hδ_zpow_nn : 0 ≤ δ ^ (-(4 * (k : ℤ) + 3)) := zpow_nonneg hδ.le _
  rcases le_total δ (min 1 r_UV) with hsmall | hlarge
  · -- Small-distance regime `δ ≤ min 1 r_UV`: `min δ r_UV = δ` and `δ ≤ 1`!
    have hmin_eq : min δ r_UV = δ := min_eq_left (hsmall.trans (min_le_right 1 r_UV))
    have hδ_le1 : δ ≤ 1 := hsmall.trans (min_le_left 1 r_UV)
    have hinv_ge1 : (1 : ℝ) ≤ δ⁻¹ := one_le_inv₀ hδ |>.mpr hδ_le1
    rw [hmin_eq]
    have hpow_le : δ⁻¹ ^ (4 * k) ≤ δ ^ (-(4 * (k : ℤ) + 3)) := by
      have h1 : δ⁻¹ ^ (4 * k) ≤ δ⁻¹ ^ (4 * k + 3) :=
        pow_le_pow_right₀ hinv_ge1 (Nat.le_add_right (4 * k) 3)
      have h2 : δ⁻¹ ^ (4 * k + 3) = δ ^ (-(4 * (k : ℤ) + 3)) := by
        have hexp : (-(4 * (k : ℤ) + 3)) = -(((4 * k + 3 : ℕ) : ℤ)) := by push_cast; ring
        rw [hexp, _root_.zpow_neg, zpow_natCast, inv_pow]
      rwa [h2] at h1
    have hmul : 1 * (1 + δ ^ (-(4 * (k : ℤ) + 3))) ≤
        (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
      mul_le_mul_of_nonneg_right hpow_max_ge1 (by linarith)
    linarith
  · -- Moderate/large-distance regime `min 1 r_UV ≤ δ`: `min 1 r_UV ≤ min δ r_UV`!
    have hmin_ge : min 1 r_UV ≤ min δ r_UV := le_min hlarge (min_le_right 1 r_UV)
    have hmin_pos : 0 < min 1 r_UV := lt_min zero_lt_one hr
    have hinv_le : (min δ r_UV)⁻¹ ≤ max 1 r_UV⁻¹ := by
      have h1 : (min δ r_UV)⁻¹ ≤ (min 1 r_UV)⁻¹ := inv_anti₀ hmin_pos hmin_ge
      refine h1.trans ?_
      rcases le_total (1 : ℝ) r_UV with h1r | hr1
      · rw [min_eq_left h1r, inv_one]; exact le_max_left _ _
      · rw [min_eq_right hr1]; exact le_max_right _ _
    have hpow : (min δ r_UV)⁻¹ ^ (4 * k) ≤ (max 1 r_UV⁻¹) ^ (4 * k) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hmin_pos.le.trans hmin_ge)) hinv_le (4 * k)
    have h1_le : (1 : ℝ) ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by linarith
    calc (min δ r_UV)⁻¹ ^ (4 * k)
        ≤ (max 1 r_UV⁻¹) ^ (4 * k) * 1 := by linarith
      _ ≤ (max 1 r_UV⁻¹) ^ (4 * k) * (1 + δ ^ (-(4 * (k : ℤ) + 3))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)


/-! ## Section 5 (`UCDC5`): Direct Bare 4D Wilson `ymExpect4D` / `linkHaar4D` Lift and
`SU2Group` `cube4 2` Witness & Uncapped IR Foil -/

/-- The exterior product bound of `UCDC5` for one group, one torus side and one family of collar
    factors: the Haar form and the Wilson form. A helper, so that the statement of `UCDC5` (for
    every group, in its own universe) and its `SU2Group` witness (in `Type`) can both use it. -/
private theorem ymExpect4D_exterior_gen
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M : ℕ} [NeZero M] {k : ℕ}
    (f : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ (i : Fin k) U, 0 ≤ f i U)
    {M_c : ℝ} (hMc : 0 ≤ M_c) (σ t : Fin k → ℝ)
    (hf_bd : ∀ (i : Fin k) U, f i U ≤ M_c * Real.exp ((1 / 2) * (σ i) ^ 2 * (t i) ^ 2)) :
    (∫ U, (∏ i : Fin k, f i U) ∂(linkHaar4D G (cube4 M))) ≤
        M_c ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) ∧
      ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin k, f i U) ≤
        M_c ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) := by
  set B_prod : ℝ := ∏ i : Fin k, (M_c * Real.exp ((1 / 2) * (σ i) ^ 2 * (t i) ^ 2))
  have hB_eq : B_prod = M_c ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) := by
    dsimp only [B_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
    exact congrArg (fun x ↦ M_c ^ k * Real.exp x) (Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _)
  have hprod_nn : ∀ U, 0 ≤ ∏ i : Fin k, f i U := fun U ↦
    Finset.prod_nonneg fun i _ ↦ hf_nn i U
  have hprod_le : ∀ U, (∏ i : Fin k, f i U) ≤ B_prod := fun U ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hf_nn i U) (fun i _ ↦ hf_bd i U)
  have hB_nn : 0 ≤ B_prod :=
    Finset.prod_nonneg fun _ _ ↦ mul_nonneg hMc (Real.exp_pos _).le
  have hprod_meas : Measurable (fun U ↦ ∏ i : Fin k, f i U) :=
    Finset.measurable_prod _ fun i _ ↦ hf_meas i
  have hprod_int : Integrable (fun U ↦ ∏ i : Fin k, f i U) (linkHaar4D G (cube4 M)) := by
    refine (integrable_const B_prod).mono hprod_meas.aestronglyMeasurable
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hprod_nn U), abs_of_nonneg hB_nn]
    exact hprod_le U
  have hhaar := exterior_condIndep_collars_subgaussian_mgf_le (linkHaar4D G (cube4 M))
    f hprod_int hf_nn σ t hf_bd
  refine ⟨hhaar, ?_⟩
  have hwB := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
  have hwB_int : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G (cube4 M)) :=
    hwB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hnum_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * ∏ i : Fin k, f i U)
      (linkHaar4D G (cube4 M)) := by
    refine (hwB_int.mul_const B_prod).mono' (hwB.measurable.mul hprod_meas).aestronglyMeasurable
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U),
      abs_of_nonneg (hprod_nn U)]
    exact mul_le_mul_of_nonneg_left (hprod_le U) (wilsonBoltzmann4D_pos s β U).le
  unfold ymExpect4D
  have hmono := integral_mono hnum_int (hwB_int.mul_const B_prod) fun U ↦
    mul_le_mul_of_nonneg_left (hprod_le U) (wilsonBoltzmann4D_pos s β U).le
  rw [integral_mul_const] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
  change _ ≤ (wilsonPartition4D G s β (cube4 M) * B_prod) /
    wilsonPartition4D G s β (cube4 M) at hdiv
  rw [mul_div_cancel_left₀ B_prod hZ_pos.ne', hB_eq] at hdiv
  exact hdiv

/-- **`UCDC5` (`ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness`):**
    1. On bare 4D Wilson `linkHaar4D G (cube4 M)` and `ymExpect4D G s β (cube4 M)` (`[NeZero M]`,
       continuous `s`), any `k` measurable nonnegative collar factors `f i` bounded by
       `M_c * exp((1/2) * (σ i)^2 * (t i)^2)` (`0 ≤ M_c`) satisfy both Haar and Boltzmann product
       sub-Gaussian MGF bounds `≤ M_c ^ k * exp((1/2) * ∑ i, (σ i)^2 * (t i)^2)`.
    2. Concrete zero-open-hypothesis `SU2Group` (`cube4 2`, `β = 2`) witness + uncapped IR foil
       (`uvCappedCollarRadius 2 5 (1/32) 100 = 8 ≤ 2^(5-2)` vs uncapped `⌊100 / 1⌋ = 100 > 8`). -/
theorem ymExpect4D_uvCapped_exterior_subgaussian_and_su2_witness :
    (∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {s : G → ℝ}, Continuous s → ∀ (β : ℝ) {M : ℕ} [NeZero M] {k : ℕ}
      (f : Fin k → (Link4D (cube4 M) → G) → ℝ),
      (∀ i, Measurable (f i)) →
      (∀ (i : Fin k) U, 0 ≤ f i U) →
      ∀ {M_c : ℝ}, 0 ≤ M_c → ∀ (σ t : Fin k → ℝ),
      (∀ (i : Fin k) U, f i U ≤ M_c * Real.exp ((1 / 2) * (σ i) ^ 2 * (t i) ^ 2)) →
      (∫ U, (∏ i : Fin k, f i U) ∂(linkHaar4D G (cube4 M))) ≤
        M_c ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2) ∧
      ymExpect4D G s β (cube4 M) (fun U ↦ ∏ i : Fin k, f i U) ≤
        M_c ^ k * Real.exp ((1 / 2) * ∑ i : Fin k, (σ i) ^ 2 * (t i) ^ 2)) ∧
    uvCappedCollarRadius 2 5 (1 / 32 : ℝ) 1 = 1 ∧
    uvCappedCollarRadius 2 5 (1 / 32 : ℝ) 100 = 8 ∧
    2 ^ (5 - 2) < Nat.floor ((100 : ℝ) / (32 * (1 / 32 : ℝ))) ∧
    ymExpect4D SU2Group (charPlaq SU2Group su2FundRep) 2 (cube4 2)
      (fun U ↦ ∏ _i : Fin 2,
        Real.exp ((1 / 2 : ℝ) *
          (charPlaq SU2Group su2FundRep (U ((0 : Site4D (cube4 2)), 0)) / 2))) ≤
      (Real.exp (1 / 2)) ^ 2 *
        Real.exp ((1 / 2) * ∑ _i : Fin 2, (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) := by
  have hr1 : uvCappedCollarRadius 2 5 (1 / 32 : ℝ) 1 = 1 := by
    unfold uvCappedCollarRadius
    have h1 : (1 : ℝ) / (32 * (1 / 32 : ℝ)) = (1 : ℕ) := by norm_num
    rw [h1, Nat.floor_natCast]
    decide
  have hr100 : uvCappedCollarRadius 2 5 (1 / 32 : ℝ) 100 = 8 := by
    unfold uvCappedCollarRadius
    have h100 : (100 : ℝ) / (32 * (1 / 32 : ℝ)) = (100 : ℕ) := by norm_num
    rw [h100, Nat.floor_natCast]
    decide
  have hfoil : 2 ^ (5 - 2) < Nat.floor ((100 : ℝ) / (32 * (1 / 32 : ℝ))) := by
    have h100 : (100 : ℝ) / (32 * (1 / 32 : ℝ)) = (100 : ℕ) := by norm_num
    rw [h100, Nat.floor_natCast]
    decide
  refine ⟨?_, hr1, hr100, hfoil, ?_⟩
  · intro G _ _ _ _ _ _ _ _ s hs β M _ k f hf_meas hf_nn M_c hMc σ t hf_bd
    exact ymExpect4D_exterior_gen hs β f hf_meas hf_nn hMc σ t hf_bd
  have hs_su2 : Continuous (charPlaq SU2Group su2FundRep) :=
    continuous_charPlaq SU2Group su2FundRep
  let g_obs : (Link4D (cube4 2) → SU2Group) → ℝ := fun U ↦
    Real.exp ((1 / 2 : ℝ) * (charPlaq SU2Group su2FundRep (U ((0 : Site4D (cube4 2)), 0)) / 2))
  have hg_meas : Measurable g_obs :=
    Real.measurable_exp.comp (measurable_const.mul
      ((hs_su2.comp (continuous_apply (((0 : Site4D (cube4 2)), (0 : Fin 4)) :
        Link4D (cube4 2)))).measurable.div_const 2))
  have hg_bd : ∀ U, g_obs U ≤
      Real.exp (1 / 2) * Real.exp ((1 / 2) * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) := fun U ↦ by
    have habs : |charPlaq SU2Group su2FundRep (U ((0 : Site4D (cube4 2)), 0)) / 2| ≤ 1 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hle2 := abs_charPlaq_le_dim SU2Group su2FundRep (U ((0 : Site4D (cube4 2)), 0))
      have h2_eq : ((2 : ℕ) : ℝ) = 2 := by norm_num
      linarith
    exact exp_bounded_rem_le_exp_half_add_sq habs (1 / 2 : ℝ)
  exact (ymExpect4D_exterior_gen hs_su2 2 (fun _ : Fin 2 ↦ g_obs) (fun _ ↦ hg_meas)
    (fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos (1 / 2)).le
    (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) (fun _ U ↦ hg_bd U)).2

end

end Aperanton.UVCappedDyadicCollarSubGaussianMGF4D
