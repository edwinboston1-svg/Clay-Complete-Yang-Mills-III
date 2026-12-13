/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentCouplingRadii4D

/-!
# Log-Free Bare-Wilson Plaquette Moments and Pure-Linear-`β` Free Coupling Radii for `hoffB`
# (`Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D`, `LFPM1`–`LFPM4`)

Manual Wave-9 `HEAD`-only upgrade of `UVBareWilsonSubExpMoments4D` (`UBWM1`–`UBWM3`) and
`SpanningCutSetMomentCouplingRadii4D` (`C1`–`C4`):
1. **Log-free plaquette deficit factorial moments (`LFPM1`):**
   In `UBWM1`, the `1 + log β` factor and `1 ≤ β` floor entered solely from shifting the
   `β^(8 * dim G)` prefactor of `SL2a`. Whenever `(G, s)` satisfies a **constant-prefactor**
   exponential plaquette deficit bound `ymExpect4D G s β N (exp (θ * β * D_p)) ≤ C_exp` (`0 < θ`,
   `0 < β`, `0 ≤ C_exp` — e.g. `SU(2)` reflection-plane Gaussian domination with `C_exp = exp 50`),
   `(θ * β * D_p)^k / k! ≤ exp (θ * β * D_p)` yields **with zero `log β` shift and at every
   `β > 0`** (including `0 < β < 1`):
   `ymExpect4D G s β N (fun U ↦ (s 1 - s (plaquetteHolonomy4D U p)) ^ k) ≤
     C_exp * (1 / (θ * β)) ^ k * k!`.
2. **Log-free `plaqCubeCellField` raw & centered `L^k` moments (`LFPM2`):**
   Using convexity across the `24` faces of `CubeFace4D` and `|m_F - F_def|^k ≤ F_def^k + m_F^k`
   for `F_def ≥ 0`, proves at every `0 < β` and `1 ≤ k`:
   - `ymExpect4D G s β N (|1 - plaqCubeCellField s x|^k) ≤ C_exp * (1 / (s 1 * θ * β))^k * k!`,
   - `ymExpect4D G s β N (|plaqCubeCellField s x - fieldMean|^k) ≤
       (2 * C_exp) * (1 / (s 1 * θ * β))^k * k!` (factor `2`, not `2^k`!).
3. **Pure-linear-`β` annulus & spanning-cut-set MGF free radii (`LFPM3`):**
   Combining `LFPM2` with `J3`, `J2`, and `R1` (`ρ = a / (s 1 * θ * β) ≤ 1 / 2`), proves at every
   `0 < β`, `1 ≤ R`, and **pure linear coupling range**
   `2 * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * (d : ℝ) * θ * β` (zero `1 + log β`, zero `1 ≤ β`):
   `ymExpect4D ... (indicator (spanningCutSetGoodEvent4D F ε₀ M R) (exp (...))) ≤ 4 * C_exp`.
4. **Pure-linear-`β` cold-pair reduction (`LFPM4`):**
   Reduces the cold-pair MGF bound across all `0 < β` (`4 * C_exp ≤ M_mgf`) strictly to the IR
   radii `F.c_R * C_ann₀ * (d : ℝ) * θ * β < 2 * (R : ℝ) ^ 4`.

`W = 0` on Taylor monomial positivity, finite-sum power Jensen, and `J2`/`J3`/`R1`.

## What this file proves

- `LFPM1` (`monomial_div_factorial_le_exp`, `plaqDeficit_moments_of_const_exp_bound`):
  Log-free factorial moments `C_exp * (1 / (θ * β)) ^ k * k!` at all `β > 0` and `k : ℕ`.
- `LFPM2` (`plaqCubeCell_and_centered_moments_of_const_exp_bound`):
  Log-free raw (`C_exp`) and centered (`2 * C_exp`) `L^k` moments of `plaqCubeCellField` at all
  `β > 0` and `1 ≤ k`.
- `LFPM3` (`annulus_expMoment_le_four_mul_of_const_exp_bound`,
  `spanningCutSet_mgf_pure_linear_beta_radii`):
  Log-free annulus MGF bound (`≤ 4 * C_exp`) and `spanningCutSetGoodEvent4D` MGF bound throughout
  `2 * R ^ 4 ≤ c_R * C_ann₀ * d * θ * β` at all `β > 0`.
- `LFPM4` (`coldPair_mgf_of_radii_above_pure_linear_beta`):
  Upgrades `C4` to pure-linear-`β` free radii (`0 < β`, zero `1 + log β`).

## What this file does not prove

- `(UNB)` is not proved and `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass
  gap is not proved.
- `LFPM1`–`LFPM4` take the constant-prefactor plaquette deficit MGF bound `C_exp` as an explicit
  hypothesis (discharged unconditionally for `SU(2)` with `C_exp = exp 50` and `SU(n)` with
  `C_exp = exp (25 * n^2)` on even tori of side `≥ 4` by
  `ReflectionPlaneGaussianDominationAndBianchi4D`, `GD3b`/`GD3d`) and leave the IR radii
  `c_R * C_ann₀ * d * θ * β < 2 * R ^ 4` open.
-/

set_option autoImplicit false

namespace Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.Peristrophe Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.CarrierSmallBallRate4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D

noncomputable section

/-! ## Section 1 (`LFPM1`): Log-Free Plaquette Deficit Factorial Moments at All `β > 0` -/

/-- **`LFPM1a` (`monomial_div_factorial_le_exp`).**
    For every `y ≥ 0` and `k : ℕ`, `y ^ k / k! ≤ Real.exp y`. -/
theorem monomial_div_factorial_le_exp {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
  have hsum : HasSum (fun j : ℕ ↦ y ^ j / (j.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hterm_nn : ∀ j : ℕ, 0 ≤ y ^ j / (j.factorial : ℝ) :=
    fun j ↦ div_nonneg (pow_nonneg hy j) (Nat.cast_nonneg _)
  have hle := sum_le_hasSum (Finset.range (k + 1)) (fun j _ ↦ hterm_nn j) hsum
  have hsingle : y ^ k / (k.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), y ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hsingle.trans hle

private lemma finset_sum_pow_le_card_pow_mul_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ S, f i) ^ k ≤ ((S.card : ℝ)) ^ (k - 1) * ∑ i ∈ S, (f i) ^ k := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ k) := convexOn_pow k
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hw_nn : ∀ _i ∈ S, (0 : ℝ) ≤ (S.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hc_pos.le
    have hw_sum : ∑ _i ∈ S, (S.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne']
    have hj := hconv.map_sum_le hw_nn hw_sum (fun i hi ↦ Set.mem_Ici.mpr (hf i hi))
    simp only [smul_eq_mul] at hj
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, inv_pow] at hj
    have hck_pos : (0 : ℝ) < (S.card : ℝ) ^ k := pow_pos hc_pos k
    have hmul := mul_le_mul_of_nonneg_left hj hck_pos.le
    have h1 : (S.card : ℝ) ^ k * ((S.card : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ hck_pos.ne'
    have h2 : (S.card : ℝ) ^ k * (S.card : ℝ)⁻¹ = (S.card : ℝ) ^ (k - 1) := by
      have hp : (S.card : ℝ) ^ k = (S.card : ℝ) ^ (k - 1) * (S.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hp, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
    calc (∑ i ∈ S, f i) ^ k
        = ((S.card : ℝ) ^ k * ((S.card : ℝ) ^ k)⁻¹) * (∑ i ∈ S, f i) ^ k := by rw [h1, one_mul]
      _ = (S.card : ℝ) ^ k * (((S.card : ℝ) ^ k)⁻¹ * (∑ i ∈ S, f i) ^ k) := by ring
      _ ≤ (S.card : ℝ) ^ k * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, f i ^ k) := hmul
      _ = ((S.card : ℝ) ^ k * (S.card : ℝ)⁻¹) * ∑ i ∈ S, f i ^ k := by ring
      _ = (S.card : ℝ) ^ (k - 1) * ∑ i ∈ S, f i ^ k := by rw [h2]

private lemma pow_jensen_ymExpect4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) (hF_nn : ∀ U, 0 ≤ F U)
    {k : ℕ} (hk : 1 ≤ k) :
    (ymExpect4D G s β N F) ^ k ≤ ymExpect4D G s β N (fun U ↦ (F U) ^ k) := by
  set m := ymExpect4D G s β N F
  have hm_nn : 0 ≤ m := by
    have h0 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N continuous_const hF hF_nn
    rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0] at h0
  have htan : ∀ U : Link4D N → G,
      m ^ k + (k : ℝ) * m ^ (k - 1) * (F U - m) ≤ (F U) ^ k := fun U ↦ by
    rcases hm_nn.eq_or_lt with hm0 | hm_pos
    · rw [← hm0]
      rcases Nat.eq_or_lt_of_le hk with rfl | hk2
      · simp
      · rw [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0)]
        simp only [mul_zero, zero_mul, add_zero]
        exact pow_nonneg (hF_nn U) k
    · have hx : -2 ≤ F U / m - 1 := by
        have hdiv := div_nonneg (hF_nn U) hm_pos.le
        linarith
      have hB := one_add_mul_le_pow hx k
      have h1 : (1 : ℝ) + (F U / m - 1) = F U / m := by ring
      rw [h1, div_pow] at hB
      have hmk_pos : 0 < m ^ k := pow_pos hm_pos k
      have h2 := mul_le_mul_of_nonneg_right hB hmk_pos.le
      rw [div_mul_cancel₀ _ hmk_pos.ne'] at h2
      have hmk_eq : m ^ k = m ^ (k - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hexp : (1 + (k : ℝ) * (F U / m - 1)) * m ^ k =
          m ^ k + (k : ℝ) * m ^ (k - 1) * (F U - m) := by
        field_simp [hm_pos.ne']
        rw [hmk_eq]
        ring
      rwa [hexp] at h2
  have hcL : Continuous (fun U : Link4D N → G ↦ m ^ k + (k : ℝ) * m ^ (k - 1) * (F U - m)) :=
    continuous_const.add (continuous_const.mul (hF.sub continuous_const))
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ m ^ k + (k : ℝ) * m ^ (k - 1) * (F U - m))
    (F' := fun U ↦ (F U) ^ k) hcL (hF.pow k) htan
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun _ ↦ m ^ k) (F' := fun U ↦ (k : ℝ) * m ^ (k - 1) * (F U - m))
      continuous_const (continuous_const.mul (hF.sub continuous_const)),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (m ^ k),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N ((k : ℝ) * m ^ (k - 1))
      (fun U ↦ F U - m)] at hmono
  have hsub_zero : ymExpect4D G s β N (fun U ↦ F U - m) = 0 := by
    have hrew : (fun U : Link4D N → G ↦ F U - m) = fun U ↦ F U + (-m) := funext fun _ ↦ by ring
    rw [hrew, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hF continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (-m)]
    dsimp only [m]; ring
  rw [hsub_zero, mul_zero, add_zero] at hmono
  exact hmono

section GeneralGroup

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`LFPM1b` (`plaqDeficit_moments_of_const_exp_bound`).**
    From `ymExpect4D G s β N (exp (θ * β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C_exp` (`0 < θ`,
    `0 < β`), deduces at **every** `k : ℕ` (with zero `log β` factor and zero `1 ≤ β` floor):
    `ymExpect4D G s β N (fun U ↦ (s 1 - s (plaquetteHolonomy4D U p)) ^ k) ≤
      C_exp * (1 / (θ * β)) ^ k * k!`. -/
theorem plaqDeficit_moments_of_const_exp_bound
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (hs_le : ∀ u : G, s u ≤ s 1)
    {θ β C_exp : ℝ} (hθ : 0 < θ) (hβ : 0 < β)
    (p : Plaquette4D N)
    (hexp : ymExpect4D G s β N
      (fun U ↦ Real.exp (θ * β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C_exp)
    (k : ℕ) :
    ymExpect4D G s β N (fun U ↦ (s 1 - s (plaquetteHolonomy4D U p)) ^ k) ≤
      C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ) := by
  have hθβ : 0 < θ * β := mul_pos hθ hβ
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let D : (Link4D N → G) → ℝ := fun U ↦ s 1 - s (plaquetteHolonomy4D U p)
  have hD_cont : Continuous D := continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hD_nn : ∀ U : Link4D N → G, 0 ≤ D U := fun U ↦ sub_nonneg.mpr (hs_le _)
  have hpt : ∀ U : Link4D N → G,
      (D U) ^ k ≤ ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) * Real.exp (θ * β * D U) := fun U ↦ by
    have hm := monomial_div_factorial_le_exp (mul_nonneg hθβ.le (hD_nn U)) k
    have hmul := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (pow_nonneg (one_div_nonneg.mpr hθβ.le) k) hfac.le)
    have hlhs : ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) * ((θ * β * D U) ^ k / (k.factorial : ℝ)) =
        (D U) ^ k := by
      rw [mul_pow, one_div_pow]
      have hne1 : (θ * β) ^ k ≠ 0 := pow_ne_zero k hθβ.ne'
      field_simp [hne1, hfac.ne']
    rwa [hlhs] at hmul
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ (D U) ^ k)
    (F' := fun U ↦ ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) * Real.exp (θ * β * D U))
    (hD_cont.pow k)
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hD_cont))) hpt
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
    ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) (fun U ↦ Real.exp (θ * β * D U))] at hmono
  calc ymExpect4D G s β N (fun U ↦ (D U) ^ k)
      ≤ ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) *
          ymExpect4D G s β N (fun U ↦ Real.exp (θ * β * D U)) := hmono
    _ ≤ ((1 / (θ * β)) ^ k * (k.factorial : ℝ)) * C_exp :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ) := by ring

/-! ## Section 2 (`LFPM2`): Log-Free `plaqCubeCellField` Raw & Centered `L^k` Moments -/

/-- **`LFPM2` (`plaqCubeCell_and_centered_moments_of_const_exp_bound`).**
    Under a uniform constant-prefactor plaquette deficit MGF bound `C_exp` across all plaquettes of
    `N`, at **every** `0 < β`, every site `x : Site4D N`, and every `1 ≤ k`:
    1. `ymExpect4D G s β N (|1 - plaqCubeCellField s x|^k) ≤ C_exp * (1 / (s 1 * θ * β))^k * k!`,
    2. `ymExpect4D G s β N (|plaqCubeCellField s x - fieldMean|^k) ≤
         (2 * C_exp) * (1 / (s 1 * θ * β))^k * k!`. -/
theorem plaqCubeCell_and_centered_moments_of_const_exp_bound
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {θ β C_exp : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hC_nn : 0 ≤ C_exp)
    (hexp : ∀ p : Plaquette4D N, ymExpect4D G s β N
      (fun U ↦ Real.exp (θ * β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C_exp)
    (x : Site4D N) {k : ℕ} (hk : 1 ≤ k) :
    ymExpect4D G s β N (fun U ↦ |1 - plaqCubeCellField s x U| ^ k) ≤
      C_exp * (1 / (s 1 * θ * β)) ^ k * (k.factorial : ℝ) ∧
    ymExpect4D G s β N (fun U ↦ |plaqCubeCellField s x U -
        fieldMean s β N (plaqCubeCellField s)| ^ k) ≤
      (2 * C_exp) * (1 / (s 1 * θ * β)) ^ k * (k.factorial : ℝ) := by
  have hs_le : ∀ u : G, s u ≤ s 1 := fun u ↦ (le_abs_self _).trans (habs u)
  let F_def : (Link4D N → G) → ℝ := fun U ↦ 1 - plaqCubeCellField s x U
  have hF_cont : Continuous F_def := continuous_const.sub (continuous_plaqCubeCellField hs x)
  have hF_eq : ∀ U : Link4D N → G,
      F_def U = (∑ f : CubeFace4D,
        (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))) / (24 * s 1) :=
    fun U ↦ by
      dsimp only [F_def]
      unfold plaqCubeCellField
      have h24s : 24 * s 1 ≠ 0 := by positivity
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      field_simp [h24s]
      ring
  have hF_nn : ∀ U : Link4D N → G, 0 ≤ F_def U := fun U ↦ by
    rw [hF_eq U]
    exact div_nonneg (Finset.sum_nonneg fun f _ ↦ sub_nonneg.mpr (hs_le _)) (by positivity)
  have hraw : ymExpect4D G s β N (fun U ↦ (F_def U) ^ k) ≤
      C_exp * (1 / (s 1 * θ * β)) ^ k * (k.factorial : ℝ) := by
    have hpt : ∀ U : Link4D N → G,
        (F_def U) ^ k ≤ ((1 : ℝ) / (24 * (s 1) ^ k)) * ∑ f : CubeFace4D,
          (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k := fun U ↦ by
      rw [hF_eq U, div_pow, mul_pow]
      have hj := finset_sum_pow_le_card_pow_mul_sum (Finset.univ : Finset CubeFace4D)
        (f := fun f ↦ s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2)))
        (fun f _ ↦ sub_nonneg.mpr (hs_le _)) hk
      rw [Finset.card_univ, card_cubeFace4D] at hj
      have hden : 0 < (24 : ℝ) ^ k * (s 1) ^ k := by positivity
      have hdiv := div_le_div_of_nonneg_right hj hden.le
      have h24p : (24 : ℝ) ^ k = (24 : ℝ) ^ (k - 1) * 24 := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have hsimp : ((24 : ℝ) ^ (k - 1) * ∑ f : CubeFace4D,
            (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k) /
            ((24 : ℝ) ^ k * (s 1) ^ k) =
          ((1 : ℝ) / (24 * (s 1) ^ k)) * ∑ f : CubeFace4D,
            (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k := by
        rw [h24p]
        have h24k : (24 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hsk : (s 1) ^ k ≠ 0 := by positivity
        field_simp [h24k, hsk]
      exact hdiv.trans_eq hsimp
    have hD_f : ∀ f : CubeFace4D, Continuous (fun U : Link4D N → G ↦
        (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k) :=
      fun f ↦ (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G _))).pow k
    have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
      (F := fun U ↦ (F_def U) ^ k)
      (F' := fun U ↦ ((1 : ℝ) / (24 * (s 1) ^ k)) * ∑ f : CubeFace4D,
        (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)
      (hF_cont.pow k)
      (continuous_const.mul (continuous_finsetSum Finset.univ fun f _ ↦ hD_f f)) hpt
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
        ((1 : ℝ) / (24 * (s 1) ^ k))
        (fun U ↦ ∑ f : CubeFace4D,
          (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k),
      Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β (N := N) Finset.univ
        (fun (f : CubeFace4D) (U : Link4D N → G) ↦
          (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)
        (fun f _ ↦ hD_f f)] at hmono
    have hsum_le : (∑ f : CubeFace4D, ymExpect4D G s β N
          (fun U ↦ (s 1 - s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) ^ k)) ≤
        24 * (C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ)) := by
      calc _ ≤ ∑ _f : CubeFace4D, (C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ)) :=
            Finset.sum_le_sum fun f _ ↦
              plaqDeficit_moments_of_const_exp_bound G hs hs_le hθ hβ _ (hexp _) k
        _ = 24 * (C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
            norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 : ℝ) / (24 * (s 1) ^ k))
    have hrew : ((1 : ℝ) / (24 * (s 1) ^ k)) *
        (24 * (C_exp * (1 / (θ * β)) ^ k * (k.factorial : ℝ))) =
        C_exp * (1 / (s 1 * θ * β)) ^ k * (k.factorial : ℝ) := by
      rw [one_div_pow, one_div_pow, mul_pow, mul_pow]
      have hsk : (s 1) ^ k ≠ 0 := by positivity
      have hθk : θ ^ k ≠ 0 := by positivity
      have hβk : β ^ k ≠ 0 := by positivity
      field_simp [hsk, hθk, hβk]
      ring
    exact hmono.trans (hmul.trans_eq hrew)
  have habs_F : (fun U ↦ |F_def U| ^ k) = fun U ↦ (F_def U) ^ k :=
    funext fun U ↦ by rw [abs_of_nonneg (hF_nn U)]
  refine ⟨by rwa [habs_F], ?_⟩
  set m_F : ℝ := ymExpect4D G s β N F_def
  have hmF_nn : 0 ≤ m_F := by
    have h0 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
      continuous_const hF_cont hF_nn
    rwa [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 0] at h0
  have hmF_eq : 1 - fieldMean s β N (plaqCubeCellField s) = m_F := by
    rw [← mean_site (G := G) β (fun z v W ↦ plaqCubeCellField_shift s z v W) x]
    dsimp only [m_F, F_def]
    have hrew_sub : (fun U : Link4D N → G ↦ 1 - plaqCubeCellField s x U) =
        fun U ↦ (1 : ℝ) + (-1 : ℝ) * plaqCubeCellField s x U := funext fun _ ↦ by ring
    rw [hrew_sub, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
        (F := fun _ ↦ (1 : ℝ)) (F' := fun U ↦ (-1 : ℝ) * plaqCubeCellField s x U)
        continuous_const (continuous_const.mul (continuous_plaqCubeCellField hs x)),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-1)
        (plaqCubeCellField s x)]
    ring
  have hcent_eq : (fun U ↦ |plaqCubeCellField s x U - fieldMean s β N (plaqCubeCellField s)| ^ k) =
      fun U ↦ |m_F - F_def U| ^ k := funext fun U ↦ by
    dsimp only [F_def]; rw [← hmF_eq]; congr 2; ring
  rw [hcent_eq]
  have hpt_sub : ∀ U : Link4D N → G, |m_F - F_def U| ^ k ≤ (F_def U) ^ k + m_F ^ k := fun U ↦ by
    by_cases hge : F_def U ≤ m_F
    · have habs1 : |m_F - F_def U| ≤ m_F := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [hF_nn U]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs1 k).trans
        (le_add_of_nonneg_left (pow_nonneg (hF_nn U) k))
    · push Not at hge
      have habs1 : |m_F - F_def U| ≤ F_def U := by
        rw [abs_of_neg (sub_neg.mpr hge)]; linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) habs1 k).trans
        (le_add_of_nonneg_right (pow_nonneg hmF_nn k))
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
    (F := fun U ↦ |m_F - F_def U| ^ k)
    (F' := fun U ↦ (F_def U) ^ k + m_F ^ k)
    ((continuous_const.sub hF_cont).abs.pow k) ((hF_cont.pow k).add continuous_const) hpt_sub
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
      (F := fun U ↦ (F_def U) ^ k) (F' := fun _ ↦ m_F ^ k)
      (hF_cont.pow k) continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (m_F ^ k)] at hmono
  have hjens := pow_jensen_ymExpect4D G hs β hF_cont hF_nn hk
  have _ := hC_nn
  linarith

/-! ## Section 3 (`LFPM3`): Pure-Linear-`β` Annulus & Spanning-Cut-Set Free Radii -/

/-- **`LFPM3a` (`annulus_expMoment_le_four_mul_of_const_exp_bound`).**
    Under `C_exp ≥ 1`, at **every** `0 < β`, `1 ≤ R`, `0 ≤ a`, and `2 * a ≤ s 1 * θ * β`:
    `ymExpect4D G s β (cube4 M) (exp (a * |annulusCondCentred ... 0|)) ≤ 4 * C_exp`. -/
theorem annulus_expMoment_le_four_mul_of_const_exp_bound
    {M : ℕ} [NeZero M]
    {s : G → ℝ} (hs : Continuous s) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {θ β C_exp : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hC1 : 1 ≤ C_exp)
    (hexp : ∀ p : Plaquette4D (cube4 M), ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (θ * β * (s 1 - s (plaquetteHolonomy4D U p)))) ≤ C_exp)
    {R : ℕ} (hR : 1 ≤ R) {a : ℝ} (ha : 0 ≤ a) (hrange : 2 * a ≤ s 1 * θ * β) :
    ymExpect4D G s β (cube4 M)
      (fun U ↦ Real.exp (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|)) ≤
      4 * C_exp := by
  have hsθβ : 0 < s 1 * θ * β := mul_pos (mul_pos hs1 hθ) hβ
  set q : ℝ := 1 / (s 1 * θ * β)
  have hq_nn : 0 ≤ q := one_div_nonneg.mpr hsθβ.le
  have haq : a * q ≤ 1 / 2 := by
    dsimp only [q]
    rw [mul_one_div, div_le_iff₀ hsθβ]
    linarith
  have hψ : ∀ z : Site4D (cube4 M), Continuous (plaqCubeCellField s z) :=
    fun z ↦ continuous_plaqCubeCellField hs z
  have hann : Continuous (fun U : Link4D (cube4 M) → G ↦
      annulusCondCentred G s β M R (plaqCubeCellField s) 0 U) :=
    continuous_annulusCondCentred G hs β hψ 0
  have hX : Continuous (fun U : Link4D (cube4 M) → G ↦
      a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) :=
    continuous_const.mul hann.abs
  have hX2 : ∀ U : Link4D (cube4 M) → G,
      |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ≤ 2 := fun U ↦
    (abs_annulusCondCentred_le_collar_osc_and_two G hs β M R 0 0 (plaqCubeCellField s) hψ
      (fun x v W ↦ plaqCubeCellField_shift s x v W) U).2.2.2 habs hs1
  have hmom : ∀ k : ℕ,
      ymExpect4D G s β (cube4 M)
        (fun U ↦ (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ^ k) ≤
      (2 * C_exp) * (a * q) ^ k * (k.factorial : ℝ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) 1]
      linarith
    · have hJ3 := ymExpect4D_abs_pow_annulusCondCentred_le G hs β hR
        (0 : Site4D (cube4 M)) (hψ 0) k
      have hJ2 := ymExpect4D_abs_pow_ballCondExpect_sub_const_le G hs β (R := R)
        (0 : Site4D (cube4 M)) (hψ 0) (fieldMean s β (cube4 M) (plaqCubeCellField s)) k
      have hF := (plaqCubeCell_and_centered_moments_of_const_exp_bound G hs habs hs1 hθ hβ
        (zero_le_one.trans hC1) hexp 0 hkpos).2
      have hfun : (fun U : Link4D (cube4 M) → G ↦
          (a * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U|) ^ k) =
          fun U ↦ a ^ k * |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ^ k :=
        funext fun _ ↦ mul_pow _ _ _
      rw [hfun, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β (cube4 M) (a ^ k)]
      calc a ^ k * ymExpect4D G s β (cube4 M)
            (fun U ↦ |annulusCondCentred G s β M R (plaqCubeCellField s) 0 U| ^ k)
          ≤ a ^ k * ((2 * C_exp) * q ^ k * (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hJ3.trans (hJ2.trans hF)) (pow_nonneg ha k)
        _ = (2 * C_exp) * (a * q) ^ k * (k.factorial : ℝ) := by rw [mul_pow]; ring
  have hR1 := ymExpect4D_exp_le_of_factorial_moments G hs β (cube4 M) hX
    (B := a * 2) (by positivity) (fun _ ↦ mul_nonneg ha (abs_nonneg _))
    (fun U ↦ mul_le_mul_of_nonneg_left (hX2 U) ha)
    (c := 2 * C_exp) (ρ := a * q) (by linarith) (mul_nonneg ha hq_nn) (by linarith) hmom
  have h4 : (2 * C_exp) / (1 - a * q) ≤ 4 * C_exp := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact hR1.trans h4

/-- **`LFPM3b` (`spanningCutSet_mgf_pure_linear_beta_radii`).**
    For any `FaithfulGaugeCarrier G d` (`F.wilsonPlaq 1 = d`) admitting a constant-prefactor
    plaquette deficit MGF bound `C_exp ≥ 1`, with `0 < C_ann₀` and `4 * C_exp ≤ M_mgf`: at
    **every** `0 < β` and **every** `1 ≤ R` satisfying the pure-linear-`β` bound
    `2 * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * (d : ℝ) * θ * β`, the `spanningCutSetGoodEvent4D` MGF is
    at most `M_mgf`. -/
theorem spanningCutSet_mgf_pure_linear_beta_radii
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ)
    {C_ann₀ M_mgf θ β C_exp : ℝ} (hC₀ : 0 < C_ann₀) (hθ : 0 < θ) (hβ : 0 < β)
    (hC1 : 1 ≤ C_exp) (hM : 4 * C_exp ≤ M_mgf)
    (M : ℕ) [NeZero M]
    (hexp : ∀ p : Plaquette4D (cube4 M), ymExpect4D G F.wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (θ * β *
        (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤ C_exp)
    {R : ℕ} (hR : 1 ≤ R)
    (hrange : 2 * (R : ℝ) ^ 4 ≤ F.c_R * C_ann₀ * (d : ℝ) * θ * β) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β M R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hs1_eq : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    rw [hs1_eq]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F.two_le_dim)
  have habs : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    rw [hs1_eq]; exact abs_charPlaq_le_dim G F.rep u
  have hc : 0 < F.c_R * C_ann₀ := mul_pos F.hc_R_pos hC₀
  set a : ℝ := (F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4
  have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hc.le) (by positivity)
  have h2a : 2 * a ≤ F.wilsonPlaq 1 * θ * β := by
    rw [hs1_eq]
    calc 2 * ((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4)
        = (F.c_R * C_ann₀)⁻¹ * (2 * (R : ℝ) ^ 4) := by ring
      _ ≤ (F.c_R * C_ann₀)⁻¹ * (F.c_R * C_ann₀ * ((d : ℝ) * θ * β)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
          linarith
      _ = (d : ℝ) * θ * β := inv_mul_cancel_left₀ hc.ne' _
  have hann_cont : Continuous (fun U : Link4D (cube4 M) → G ↦
      Real.exp (a * |annulusCondCentred G F.wilsonPlaq β M R
        (plaqCubeCellField F.wilsonPlaq) 0 U|)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_annulusCondCentred G hs β (fun z ↦ continuous_plaqCubeCellField hs z) 0).abs)
  have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
  have hind : ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ M R)
        (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq β M R
          (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (a * |annulusCondCentred G F.wilsonPlaq β M R
          (plaqCubeCellField F.wilsonPlaq) 0 U|)) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right ?_ hZ_pos.le
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun U ↦ mul_nonneg (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) U))
      (Aperanton.WilsonTimeSymmetries4D.integrable_boltzmann_mul G hs β (cube4 M) hann_cont)
      (Eventually.of_forall fun U ↦ mul_le_mul_of_nonneg_left
        (Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) U)
        (wilsonBoltzmann4D_pos F.wilsonPlaq β U).le)
  exact (hind.trans (annulus_expMoment_le_four_mul_of_const_exp_bound G hs habs hs1_pos hθ hβ
    hC1 hexp hR ha h2a)).trans hM

/-! ## Section 4 (`LFPM4`): Pure-Linear-`β` Cold-Pair Reduction (`0 < β`, Zero `1 + log β`) -/

/-- **`LFPM4` (`coldPair_mgf_of_radii_above_pure_linear_beta`).**
    Under a uniform constant-prefactor plaquette deficit MGF bound `C_exp ≥ 1` on even tori of side
    `≥ 4` (`2 ≤ n`, `M = 2 * n`, `4 * C_exp ≤ M_mgf`), the cold-pair MGF bound at **all** `0 < β`
    and `2 ≤ M₁` follows strictly from its restriction to the IR radii
    `F.c_R * C_ann₀ * (d : ℝ) * θ * β < 2 * (R : ℝ) ^ 4`. -/
theorem coldPair_mgf_of_radii_above_pure_linear_beta
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε₀ : ℝ)
    {η C_ann₀ M_mgf θ C_exp : ℝ} (hC₀ : 0 < C_ann₀) (hθ : 0 < θ)
    (hC1 : 1 ≤ C_exp) (hM : 4 * C_exp ≤ M_mgf)
    (hexp_even : ∀ (n M : ℕ) [NeZero M], 2 ≤ n → M = 2 * n → ∀ {β : ℝ}, 0 < β →
      ∀ p : Plaquette4D (cube4 M), ymExpect4D G F.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (θ * β *
          (F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤ C_exp)
    (hlarge : ∀ (M₁ : ℕ) [NeZero M₁], 2 ≤ M₁ → ∀ (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 0 < β →
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
        F.c_R * C_ann₀ * (d : ℝ) * θ * β < 2 * (R : ℝ) ^ 4 →
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf) :
    ∀ (M₁ : ℕ) [NeZero M₁], 2 ≤ M₁ → ∀ (K : ℕ → ℕ) (m : ℕ) (β : ℝ), 0 < β →
      swapDefect4D G F.wilsonPlaq β (dyadicConfBase M₁ m) ≤ 1 / 80 →
      ∀ R : ℕ, 1 ≤ R → (R : ℝ) ≤ η * (dyadicConfBase M₁ m : ℝ) →
        ymExpect4D G F.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m))
          (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
            (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
              |annulusCondCentred G F.wilsonPlaq β (twoLoopTorusSide M₁ K m) R
                (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf := by
  intro M₁ _ hM₁ K m β hβ hcold R hR1 hRη
  have hn2 : 2 ≤ 2 ^ K m * dyadicConfBase M₁ m := by
    unfold dyadicConfBase
    have h1 : 1 ≤ 2 ^ K m := Nat.one_le_pow (K m) 2 two_pos
    have h2 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 two_pos
    calc 2 = 1 * (1 * 2) := by norm_num
      _ ≤ 2 ^ K m * (2 ^ m * M₁) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hM₁)
  rcases le_or_gt (2 * (R : ℝ) ^ 4) (F.c_R * C_ann₀ * (d : ℝ) * θ * β) with hfree | hbig
  · exact spanningCutSet_mgf_pure_linear_beta_radii G F ε₀ hC₀ hθ hβ hC1 hM
      (twoLoopTorusSide M₁ K m)
      (hexp_even (2 ^ K m * dyadicConfBase M₁ m) (twoLoopTorusSide M₁ K m) hn2 rfl hβ) hR1 hfree
  · exact hlarge M₁ hM₁ K m β hβ hcold R hR1 hRη hbig

end GeneralGroup

end

end Aperanton.LogFreePlaquetteMomentsAndCouplingRadii4D
