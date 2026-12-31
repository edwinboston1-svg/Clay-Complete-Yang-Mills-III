/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D
import Aperanton.IdentityCoverLayer3BBridgeDischarge4D
import Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D
import Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D
import Aperanton.TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D
import Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
import Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
import Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D

/-!
# The normalization of the Wilson cube at fixed physical separation

The canonical two-point function has one factor of a⁻⁴ / 4 per cube.
On the diagonal tori, a bound on β² R⁸ times the unrestricted exterior
variance at one physical radius forces all farther canonical axial
pairs to tend to zero. A positive floor at one pair forces that same
quantity to diverge at every smaller positive physical separation.

The two ultraviolet hypotheses below each give such a floor. Both
remain hypotheses. The comparison uses the original Wilson measure
and places no condition on the exterior data.
-/

namespace Aperanton.PhysicalWilsonCubeNormalization4D

open Filter Topology Matrix
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius uvAnnulusRadius_bounds)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D (schedule_lower)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (raw)
open Aperanton.WilsonShellEnergyFromOneSeparatedPair4D
open Aperanton.FourthAndSixthStatementsFromWilsonsOwnCorrelators4D (WilsonTwoLoopTwoPointMatch)
open Aperanton.ThreeStatementsOnTheCorrelators4D (TwoPointAxisLaw)
open Aperanton.CorrelatorAsymptoticFreedomTarget4D (tendsto_log_inv_scale_nhdsGT)
open Aperanton.UVShortDistanceAFAndAnnulus4D (twoPointRadialAF)

set_option autoImplicit false
noncomputable section

variable {M : ℕ} [NeZero M] {ℓ δ ρ c : ℝ} {b : ℕ → ℝ}

/-- The full event gives the variance of the conditional cube mean by
`raw_full` and `shell_eq`. The coupling here is that of the original torus. -/
def fixedWeight (M : ℕ) [NeZero M] (ℓ δ : ℝ) (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M j)
  b j ^ 2 * ((R : ℝ) ^ 8 * raw (M := side M j) (b j) Set.univ R)

/-- At sufficiently fine mesh the geometric comparison holds for all couplings at once. -/
theorem dominates_axis (M : ℕ) [NeZero M] (hℓ : 0 < ℓ) (hδ : 0 < δ) (hρ : δ ≤ ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ b : ℕ → ℝ,
      b j ^ 2 * (16 * (δ / 24) ^ 8 * |physical M ℓ b j ρ|) ≤ fixedWeight M ℓ δ b j := by
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M)
  filter_upwards [axis_separated M hℓ (hδ.trans_le hρ),
    ha.2.2.2.eventually (Iic_mem_nhds (show 0 < δ / 64 by positivity))] with j hs hj
  intro b
  let a := twoLoopSpacing ℓ M j
  let R := uvAnnulusRadius δ a
  have hp : 0 < a := ha.1 j
  have hh := uvAnnulusRadius_bounds (r_loc := 1) hp hδ (by
    rw [Nat.cast_one]
    have hv : a ≤ δ / 64 := hj
    linarith only [hv])
  have hu : (R : ℝ) * a ≤ ρ / 16 :=
    hh.2.2.1.trans (div_le_div_of_nonneg_right hρ (by norm_num))
  have hl : δ / 24 ≤ (R : ℝ) * a := by
    have h := (div_le_iff₀ (show 0 < 24 * a by positivity)).mp hh.2.2.2.1
    change δ ≤ (R : ℝ) * (24 * a) at h
    linarith only [h]
  have hv := raw_floor (b j) hp (axis ρ) hh.1 (hs R hu)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (b j))
  calc
    16 * (δ / 24) ^ 8 * |physical M ℓ b j ρ|
        ≤ 16 * ((R : ℝ) * a) ^ 8 * |physical M ℓ b j ρ| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 8) (by norm_num))
        (abs_nonneg _)
    _ = (R : ℝ) ^ 8 * (16 * a ^ 8 * |physical M ℓ b j ρ|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

theorem pair_zero_of_bounded (hℓ : 0 < ℓ) (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (hb : Tendsto b atTop atTop) {C : ℝ}
    (hC : ∀ᶠ j : ℕ in atTop, fixedWeight M ℓ δ b j ≤ C) :
    Tendsto (fun j ↦ physical M ℓ b j ρ) atTop (𝓝 0) := by
  have hs : Tendsto (fun j ↦ b j ^ 2) atTop atTop := by
    simpa only [sq] using hb.atTop_mul_atTop₀ hb
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have he := hs.atTop_mul_const (show 0 < 16 * (δ / 24) ^ 8 * ε by positivity)
  filter_upwards [dominates_axis M hℓ hδ hρ, hC, he.eventually_gt_atTop C] with j hj hc ht
  rw [Real.dist_eq, sub_zero]
  by_contra! h
  exact (not_le_of_gt ht) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16 * (δ / 24) ^ 8))
    (sq_nonneg (b j))).trans ((hj b).trans hc))

theorem diverges_of_pair (hℓ : 0 < ℓ) (hb : Tendsto b atTop atTop) (hp : PairFloor M ℓ b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      Tendsto (fixedWeight M ℓ δ b) atTop atTop := by
  obtain ⟨ρ, c, hρ, hc, hpair⟩ := hp
  refine ⟨ρ, hρ, fun δ hδ hd ↦ ?_⟩
  have hs : Tendsto (fun j ↦ b j ^ 2) atTop atTop := by
    simpa only [sq] using hb.atTop_mul_atTop₀ hb
  refine tendsto_atTop_mono' atTop ?_
    (hs.atTop_mul_const (show 0 < 16 * (δ / 24) ^ 8 * c by positivity))
  filter_upwards [dominates_axis M hℓ hδ hd, hpair] with j hj hp
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 16 * (δ / 24) ^ 8))
    (sq_nonneg (b j))).trans (hj b)

theorem diverges_of_match (hℓ : 0 < ℓ) (hb : Tendsto b atTop atTop)
    (hm : WilsonTwoLoopTwoPointMatch su2IsCompactConnectedSimpleLieGroup ℓ M (fun j ↦ j) b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ρ →
      Tendsto (fixedWeight M ℓ δ b) atTop atTop :=
  diverges_of_pair hℓ hb (match_pair hm)

/-- The leading short-distance law alone supplies a separated pair. -/
theorem pair_of_axis_law (hc : 0 < c) (h : TwoPointAxisLaw F₂ ℓ M (fun j ↦ j) b c) :
    PairFloor M ℓ b := by
  obtain ⟨r₀,hr₀,H⟩ := h (c / 4) (by positivity)
  have ht := tendsto_log_inv_scale_nhdsGT (Λ := 1) zero_lt_one
  obtain ⟨r,hr,hr',hl⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from
    self_mem_nhdsWithin).and ((show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < r₀ from
      nhdsWithin_le_nhds (Iio_mem_nhds hr₀)).and (ht.eventually_gt_atTop 1))).exists
  have hlog : 1 ≤ Real.log (1 / r) := by simpa only [one_mul] using hl.le
  let t := r ^ 8 * (1 + Real.log (1 / r) ^ 2)
  have ht' : 0 < t := by unfold t; positivity
  have hw : t ≤ 2 * (r ^ 8 * Real.log (1 / r) ^ 2) := by
    have hq := one_le_pow₀ hlog (n := 2)
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ r ^ 8)]
  refine ⟨r, c / 2 / t, hr, by positivity, ?_⟩
  filter_upwards [H r hr hr'.le (show 0 < r / 4 by positivity) (by linarith)] with j hj
  have h₀ : euclidNormSq4 (axis r 0) ≤ (r / 4) ^ 2 := by
    rw [euclidNormSq4_eq]
    simpa [axis] using sq_nonneg (r / 4)
  have h₁ : euclidNormSq4 (axis r 1 - ![r,0,0,0]) ≤ (r / 4) ^ 2 := by
    rw [euclidNormSq4_eq]
    simpa [axis] using sq_nonneg (r / 4)
  have hu := hj (axis r) h₀ h₁
  rw [axis_norm hr] at hu
  let v := physical M ℓ b j r
  change r ^ 8 * Real.log (1 / r) ^ 2 * |v - c / t| ≤ c / 4 at hu
  have htq : t * (c / t) = c := by field_simp
  rw [div_le_iff₀ ht']
  change c / 2 ≤ |v| * t
  linarith only [hu, htq, mul_le_mul_of_nonneg_right hw (abs_nonneg (v - c / t)),
    mul_le_mul_of_nonneg_left (neg_le_abs (v - c / t)) ht'.le,
    mul_le_mul_of_nonneg_left (le_abs_self v) ht'.le]

theorem schedule_diverges {b₀ : ℝ} (h₀ : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ j, -faithfulOneLoopSlope F₂ ≤ u j) :
    Tendsto (faithfulTwoLoopBetaSchedule F₂ b₀ u) atTop atTop := by
  refine tendsto_atTop_mono (fun j ↦ ?_) (SparseWilson.grows (slope_pos F₂))
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (slope_pos F₂).le).trans (schedule_lower h₀ hu j)

/-- The axis law and a fixed bare-coupling bound on any physical window are incompatible. -/
theorem axis_excludes_fixed_bound (hℓ : 0 < ℓ)
    {b₀ : ℝ} (h₀ : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ j, -faithfulOneLoopSlope F₂ ≤ u j) (hc : 0 < c)
    (h : TwoPointAxisLaw F₂ ℓ M (fun j ↦ j) (faithfulTwoLoopBetaSchedule F₂ b₀ u) c) :
    ¬ ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → ∃ C : ℝ,
      ∀ᶠ j : ℕ in atTop, fixedWeight M ℓ δ (faithfulTwoLoopBetaSchedule F₂ b₀ u) j ≤ C := by
  obtain ⟨ρ,hρ,H⟩ := diverges_of_pair hℓ (schedule_diverges h₀ hu) (pair_of_axis_law hc h)
  rintro ⟨d,hd,hb⟩
  have hp := lt_min hρ hd
  obtain ⟨C,hC⟩ := hb (min ρ d) hp (min_le_right _ _)
  obtain ⟨j,hj,hj'⟩ := (hC.and ((H _ hp (min_le_left _ _)).eventually_gt_atTop C)).exists
  exact (not_lt_of_ge hj) hj'

end
end Aperanton.PhysicalWilsonCubeNormalization4D


/-!
# The Wilson cube on the physical two-loop annulus

At every sufficiently late level the sixteenth-root estimate and nesting
give a bound for β^(5/2) times the actual exterior variance. The same
bound with a larger constant holds under the normalized sparse law.
The radius in lattice units has physical length between δ/24 and δ/16.
The estimate gives a power of the coupling. The eighth power of the
physical radius in lattice units remains to be paid.
-/

namespace Aperanton.PhysicalWilsonCubeExteriorVariance4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SparseWilsonCubeCorrelators4D (slope slope_pos box)
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D (F₂)
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.UVCompositeOperatorLocalization4D (uvAnnulusRadius uvAnnulusRadius_bounds)
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D (tendsto_natCast_mul_twoLoopSpacing)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (prob_nn raw raw_nonneg raw_anti halfSide half_side linear_cap cont)
open Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
  (prob prob_compl targetSet target_open schedule_lower)
open Aperanton.WilsonShellEnergyThroughTheSixteenthRootOfTheCoupling4D
  (through_sixteen restricted constant)
open Aperanton.TheIntegerMarginInTheSparseWilsonAnnulusCap4D (all_radii)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

theorem root_bracket {β : ℝ} (hb : 1 ≤ β) :
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ^ 16 ≤ β ∧ Real.sqrt β ≤ 256 * (t : ℝ) ^ 8 := by
  classical
  obtain ⟨k,hk⟩ := exists_nat_gt β
  have h : ∃ m : ℕ, β < (m : ℝ) ^ 16 :=
    ⟨k,hk.trans_le (le_self_pow₀ (hb.trans hk.le) (by decide : 16 ≠ 0))⟩
  have hm := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he] at hm
    norm_num at hm
    linarith only [hb,hm]
  | succ t =>
    rw [he] at hm
    have ht : 1 ≤ t := by
      by_contra! h₀
      rw [show t = 0 by omega] at hm
      norm_num at hm
      linarith only [hb,hm]
    refine ⟨t,ht,le_of_not_gt (Nat.find_min h (show t < Nat.find h by omega)),?_⟩
    have hu : ((t + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
      exact_mod_cast (show t + 1 ≤ 2 * t by omega)
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hm.le.trans ?_⟩
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 16).trans_eq (by ring)

/-- The law used at the first radius stays fixed when the radius grows. -/
theorem beyond_root {M t r : ℕ} [NeZero M] {β C : ℝ}
    {E : Set (Link4D (cube4 M) → SU2Group)} (hE : MeasurableSet E)
    (htr : t ≤ r) (hu : Real.sqrt β ≤ 256 * (t : ℝ) ^ 8)
    (hx : (t : ℝ) ^ 8 * (β ^ 2 * raw β E t) ≤ C) :
    Real.sqrt β * (β ^ 2 * raw β E r) ≤ 256 * C := by
  have hh := mul_le_mul hu (mul_le_mul_of_nonneg_left (raw_anti β hE htr) (sq_nonneg β))
    (mul_nonneg (sq_nonneg β) (raw_nonneg β hE r)) (by positivity)
  rw [mul_assoc 256] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hx (by norm_num))

theorem root_room (M : ℕ) [NeZero M] {j t : ℕ} {A : ℝ} (hj : 1 ≤ j)
    (hA : 12 * A ≤ (j : ℝ)) (ht : 1 ≤ t) (hb : (t : ℝ) ^ 16 ≤ A * (j + 1 : ℝ)) :
    2 ≤ halfSide M j ∧ 12 * t ^ 2 ≤ 2 * halfSide M j ∧ t ≤ j := by
  have hd := half_side M j
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx : 12 * (t : ℝ) ^ 2 ≤ j * (j + 1 : ℝ) := by
    have h := (pow_le_pow_right₀ ht' (by decide : 2 ≤ 16)).trans hb
    linarith only [h,mul_le_mul_of_nonneg_right hA (by positivity : (0 : ℝ) ≤ j + 1)]
  refine ⟨?_,?_,?_⟩
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h : 2 ≤ (halfSide M j : ℝ) := by
      push_cast at hd
      nlinarith only [hd,hj']
    exact_mod_cast h
  · have h : 12 * (t : ℝ) ^ 2 ≤ ↑(2 * halfSide M j : ℕ) := by
      linarith only [hd,hx,Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast h
  · by_contra! h
    have h₁ : (j : ℝ) + 1 ≤ t := by exact_mod_cast (show j + 1 ≤ t by omega)
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    linarith only [hx,h₂,sq_nonneg (j : ℝ),Nat.cast_nonneg (α := ℝ) j]

/-- The observation radius and the radius choosing the sparse event may differ. -/
theorem late_variances (M : ℕ) [NeZero M] {ε : ℝ} (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ᶠ j : ℕ in atTop, ∀ r : ℕ, j ≤ r →
      Real.sqrt (b j) * (b j ^ 2 * raw (b j)
        (Set.univ : Set (Link4D (box M j) → SU2Group)) r) ≤ 256 * constant ∧
      ∀ R : ℕ, 1 / 2 ≤ prob chi (b j) (targetSet M ε j R) ∧
        Real.sqrt (b j) * (b j ^ 2 * raw (b j) (targetSet M ε j R) r) ≤
          256 * (2 * (constant + 4)) := by
  intro b
  obtain ⟨A,_,hcap⟩ := linear_cap hb hu ht
  filter_upwards [all_radii M he,eventually_ge_atTop 1,
    (Aperanton.SparseWilson.grows (slope_pos F₂)).eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 * A))]
      with j hE hj hh hA
  intro r hr
  have hl : slope F₂ * j ≤ b j :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (slope_pos F₂).le).trans (schedule_lower hb hu j)
  have hβ : 2 ≤ b j := hh.trans hl
  obtain ⟨t,h₀,h₁,h₂⟩ := root_bracket (show 1 ≤ b j by linarith only [hβ])
  obtain ⟨hm,hM,htj⟩ := root_room M hj hA h₀ (h₁.trans (hcap j))
  refine ⟨beyond_root MeasurableSet.univ (htj.trans hr) h₂
    (through_sixteen rfl hm h₀ hM h₁),?_⟩
  intro R
  have hS := target_open M ε j R
  have hq := (hE (b j) hl R).2
  have hp : 1 / 2 ≤ prob chi (b j) (targetSet M ε j R) := by
    have h := prob_compl cont (b j) hS.measurableSet
    have hw := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hβ 3)
      (prob_nn (b j) (targetSet M ε j R)ᶜ)
    linarith only [h,hq,hw]
  exact ⟨hp,beyond_root hS.measurableSet (htj.trans hr) h₂
    (restricted rfl hm h₀ hM h₁ hS hp hq)⟩

theorem physical_geometry (M : ℕ) [NeZero M] {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop,
      let a := twoLoopSpacing ℓ M j
      let R := uvAnnulusRadius δ a
      1 ≤ R ∧ j ≤ R ∧ 16 * R ≤ 2 * halfSide M j ∧
        δ / 24 ≤ (R : ℝ) * a ∧ (R : ℝ) * a ≤ δ / 16 := by
  have ha := twoLoopSpacing_properties hℓ (NeZero.pos M)
  have hir := (twoLoopTorusSide_physical_ir hℓ (NeZero.pos M)
    (k := fun n ↦ n) tendsto_id).2
  have hlim : Tendsto (fun j : ℕ ↦ 16 * ((j : ℝ) + 3) * twoLoopSpacing ℓ M j)
      atTop (𝓝 0) := by
    have h := ((tendsto_natCast_mul_twoLoopSpacing hℓ M).const_mul 16).add
      (ha.2.2.2.const_mul 48)
    rw [mul_zero,mul_zero,add_zero] at h
    refine h.congr fun j ↦ ?_
    ring
  filter_upwards [hlim.eventually (Iic_mem_nhds hδ),hir.eventually_ge_atTop δ]
    with j hj hv
  intro a R
  obtain ⟨hR,hjR,hup,hlo,_⟩ := uvAnnulusRadius_bounds (r_loc := j) (ha.1 j) hδ hj
  have hpa : 0 < a := ha.1 j
  change (R : ℝ) * a ≤ δ / 16 at hup
  change δ / (24 * a) ≤ (R : ℝ) at hlo
  change δ ≤ (↑(2 * halfSide M j : ℕ) : ℝ) * a at hv
  refine ⟨hR,hjR,?_,?_,hup⟩
  · have h : 16 * (R : ℝ) ≤ ↑(2 * halfSide M j : ℕ) := by
      apply le_of_mul_le_mul_right _ hpa
      linarith only [hup,hv]
    exact_mod_cast h
  · linarith only [(div_le_iff₀ (by positivity : 0 < 24 * a)).mp hlo]

/-- The full and normalized sparse exterior variances on the physical annulus. -/
theorem physical_variances (M : ℕ) [NeZero M] {ℓ δ ε : ℝ}
    (hℓ : 0 < ℓ) (hδ : 0 < δ) (he : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {u : ℕ → ℝ} (hu : ∀ i, -faithfulOneLoopSlope F₂ ≤ u i)
    (ht : Tendsto u atTop (𝓝 0)) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ u
    ∀ᶠ j : ℕ in atTop,
      let R := uvAnnulusRadius δ (twoLoopSpacing ℓ M j)
      let S := targetSet M ε j R
      1 / 2 ≤ prob chi (b j) S ∧ ∀ r : ℕ, R ≤ r →
        Real.sqrt (b j) * (b j ^ 2 * raw (b j)
          (Set.univ : Set (Link4D (box M j) → SU2Group)) r) ≤ 256 * constant ∧
        Real.sqrt (b j) * (b j ^ 2 * raw (b j) S r) ≤ 256 * (2 * (constant + 4)) := by
  intro b
  filter_upwards [physical_geometry M hℓ hδ,late_variances M he hb hu ht] with j hg hv
  intro R S
  refine ⟨((hv R hg.2.1).2 R).1,fun r hr ↦ ?_⟩
  have h := hv r (hg.2.1.trans hr)
  exact ⟨h.1,(h.2 R).2⟩

end
end Aperanton.PhysicalWilsonCubeExteriorVariance4D


/-!
# A necessary summed estimate for one compressed Wilson heat potential

We use the two masks under the unrestricted Wilson measure. We first
derive the compression identity in continuous pairings. We then adapt
the outer tests of CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D
to an arbitrary starting radius and charge one potential and one error
for the whole shifted row.
-/

namespace Aperanton.CompressedWilsonHeatOnTheMovingCollar4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_collar raw_nonneg)
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D hiding diff diff_cts
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
open Aperanton.FromDiffusiveWilsonRelaxationToTheEighthPowerWithoutLogLoss4D (outer)
open Aperanton.CumulativeWilsonShellEnergyFromTwoRadialHeatDifferences4D
  (drive diff diff_cts drive_swap twice_swap test test_cts test_at_source
   mixed_outer differences test_bound near near_ratio collect collect_cts sum_right
   gram_bound young_pair)
open Aperanton.TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D (step_between)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
variable {M r i j n : ℕ} [NeZero M] {β : ℝ}
local notation "Ω" => (Link4D (cube4 M) → G₂)
variable {F H : (Link4D (cube4 M) → G₂) → ℝ}

theorem collar_fixed (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (c : ℝ) :
    fixedBy (mask M r 0) (fun U ↦ c * shell M β r U) := by
  intro U V h
  apply congrArg (c * ·)
  apply shell_collar β hr
  intro e hn he
  exact h e fun h' ↦ h' ⟨0,rfl,lt_of_not_ge hn,he⟩

/-- On the first range this is I−PQP. -/
def loss (β : ℝ) (r : ℕ) (F : Ω → ℝ) (U : Ω) :=
  F U - update β (mask M r 0) (update β (mask M r 1) F) U

theorem loss_cts (β : ℝ) (r : ℕ) (hf : Continuous F) : Continuous (loss β r F) :=
  hf.sub (update_cts β _ (update_cts β _ hf))

theorem loss_fixed (β : ℝ) (h : fixedBy (mask M r 0) F) :
    fixedBy (mask M r 0) (loss β r F) := by
  intro U V he
  exact congrArg₂ (· - ·) (h U V he)
    (fixed_update β (mask M r 0) (update β (mask M r 1) F) U V he)

theorem fixed_pair (β : ℝ) (D : Link4D (cube4 M) → Prop) (hf : Continuous F)
    (hh : Continuous H) (h : fixedBy D F) : pair β (update β D F) H = pair β F H := by
  rw [update_swap β D hf hh,pair_comm β F,projection β D hh hf h,pair_comm]

theorem mean_pair (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (step β r F) H =
      1/2 * (pair β (update β (mask M r 0) F) H + pair β (update β (mask M r 1) F) H) := by
  unfold step
  rw [pair_scale,pair_add β (update_cts β _ hf) (update_cts β _ hf) hh]

theorem loss_pair (β : ℝ) (hf : Continuous F) (hh : Continuous H)
    (h : fixedBy (mask M r 0) F) :
    pair β (loss β r F) H = 4 * pair β (step β r F) (drive β r H) := by
  have hq := update_cts β (mask M r 1) hf
  have hs := step_cts β r hh
  unfold loss drive
  rw [pair_sub β hf (update_cts β _ hq) hh,pair_comm β (step β r F),
    pair_sub β hh hs (step_cts β r hf),pair_comm β H,pair_comm β (step β r H),
    mean_pair β r hf hh,mean_pair β r hf hs,fixed_pair β _ hf hh h,
    fixed_pair β _ hf hs h,← step_swap β r hf hh,← step_swap β r hq hh,
    mean_pair β r hf hh,mean_pair β r hq hh,fixed_pair β _ hf hh h,
    fixed_pair β _ hq hh (fixed_update β _ F)]
  ring

theorem shift_drive (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β F (drive β r (step β r H)) = pair β (step β r F) (drive β r H) := by
  unfold drive
  rw [pair_comm β F,pair_sub β (step_cts β r hh) (step_cts β r (step_cts β r hh)) hf,
    pair_comm β (step β r F),pair_sub β hh (step_cts β r hh) (step_cts β r hf),
    step_swap β r hh hf,step_swap β r (step_cts β r hh) hf]

def liftTwice (β : ℝ) (r : ℕ) (F : Ω → ℝ) (U : Ω) :=
  16 * step β r (step β r F) U

theorem lift_cts (β : ℝ) (r : ℕ) (hf : Continuous F) : Continuous (liftTwice β r F) :=
  scale_cts _ (step_cts β r (step_cts β r hf))

/-- (I−PQP)² = 16(I−A)²A² on the first range, A=(P+Q)/2. -/
theorem compression (β : ℝ) (hf : Continuous F) (hh : Continuous H)
    (h : fixedBy (mask M r 0) F) :
    pair β (loss β r (loss β r F)) H = pair β (diff β r (liftTwice β r F) 2) H := by
  have hd : Continuous (drive β r H) := hh.sub (step_cts β r hh)
  rw [loss_pair β (loss_cts β r hf) hh (loss_fixed β h),
    step_swap β r (loss_cts β r hf) hd,loss_pair β hf (step_cts β r hd) h,
    shift_drive β r (step_cts β r hf) hd,twice_swap β r (lift_cts β r hf) hh]
  unfold liftTwice
  rw [pair_scale]
  change 4 * (4 * pair β (step β r (step β r F)) (diff β r H 2)) = _
  ring

theorem lift_bound (β : ℝ) (r : ℕ) (hf : Continuous F) :
    normSq β (liftTwice β r F) ≤ 256 * normSq β F := by
  have h (X : Ω → ℝ) (hx : Continuous X) :=
    (step_between β r hx).1.trans (step_between β r hx).2
  unfold liftTwice
  rw [norm_scale]
  norm_num
  exact (h _ (step_cts β r hf)).trans (h _ hf)

/-! ## The row with the initial radius left free -/

def bill (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) :=
  ((2:ℝ)^k)^8 * mass M β (r + 16 * 2^k)

theorem bill_nn (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) : 0 ≤ bill M β r k :=
  mul_nonneg (by positivity) (raw_nonneg _ MeasurableSet.univ _)

def view (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) :=
  test M β r (r + 16 * 2^k) (2^k) 4 0

theorem view_cts (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) : Continuous (view M β r k) :=
  test_cts ..

theorem view_at_source (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) (k : ℕ) :
    pair β (shell M β r) (view M β r k) = mass M β (r + 16 * 2^k) := by
  have h : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  exact test_at_source (n := 4) (i := 0) M β hr h (by omega)

theorem view_outer (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (i j l : ℕ) :
    |pair β (view M β r i) (outer M β r (r + 16 * 2^j) l)| ≤
      (bill M β r i + bill M β r j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) := by
  have h := mixed_outer (M := M) (r := r) (R := r + 16 * 2^i) (T := r + 16 * 2^j)
    β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := i))
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j)) 4 0 l
  push_cast at h
  exact h

theorem cross_view (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (i j : ℕ) :
    |pair β (diff β r (view M β r i) 2) (diff β r (view M β r j) 2)| ≤
      (bill M β r i + bill M β r j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) / ((2:ℝ)^j)^8 := by
  rw [←twice_swap β r (diff_cts β r 2 (view_cts ..)) (view_cts ..)]
  have h := differences β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j))
    (view_cts M β r i) (view_outer M β r i j) 4 0
  rw [←pow_mul (↑(2 ^ j : ℕ) : ℝ) 2 4] at h
  push_cast at h
  exact h

def active (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) (U : Link4D (cube4 M) → G₂) :=
  ((2:ℝ)^k)^8 * diff β r (view M β r k) 2 U

def passive (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (D : ℝ) (k : ℕ) (U : Link4D (cube4 M) → G₂) :=
  (((2:ℝ)^k)^8 / D^4) * view M β r k U

theorem active_cts (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (k : ℕ) : Continuous (active M β r k) :=
  scale_cts _ (diff_cts β r 2 (view_cts ..))

theorem passive_cts (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (D : ℝ) (k : ℕ) :
    Continuous (passive M β r D k) := scale_cts _ (view_cts ..)

theorem active_pair (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (h : i ≤ j) :
    |pair β (active M β r i) (active M β r j)| ≤
      near i j * ((bill M β r i + bill M β r j) / 2) := by
  have hn := add_nonneg (bill_nn M β r i) (bill_nn M β r j)
  unfold active
  rw [pair_scale,pair_comm,pair_scale,pair_comm,abs_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (2^i)^8 by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (2^j)^8 by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (near_ratio h) (div_nonneg hn (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cross_view M β r i j)
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp

theorem passive_pair (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (h : i ≤ j) {D : ℝ} (hd : (2 : ℝ) ^ j ≤ D) :
    |pair β (passive M β r D i) (passive M β r D j)| ≤
      near i j * ((bill M β r i + bill M β r j) / 2) := by
  have hp := lt_of_lt_of_le (show (0:ℝ) < 2^j by positivity) hd
  have hn := add_nonneg (bill_nn M β r i) (bill_nn M β r j)
  have hm := test_bound β (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := j))
    (view_cts M β r i) (view_outer M β r i j) 4 0
  have h₁ := (div_le_div_of_nonneg_left
    (show 0 ≤ (bill M β r i + bill M β r j) / 2 / (((2:ℝ)^i)^4 * ((2:ℝ)^j)^4) by positivity)
    (by positivity) (pow_le_pow_left₀ (by positivity) hd 8))
  unfold passive
  rw [pair_scale,pair_comm,pair_scale,pair_comm,abs_mul,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ (2^i)^8 / D^4 by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ (2^j)^8 / D^4 by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (near_ratio h) (div_nonneg hn (by norm_num)))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm
    (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (2^j)^8))
      (by positivity : (0:ℝ) ≤ (2^i)^8) |>.trans_eq ?_)
  · apply le_of_eq
    field_simp
  · field_simp

def residue (β : ℝ) (r : ℕ) (D : ℝ) (F : Ω → ℝ) (U : Ω) :=
  D^4 * (shell M β r U - diff β r F 2 U)

theorem residue_cts (β : ℝ) (r : ℕ) (D : ℝ) (hf : Continuous F) : Continuous (residue β r D F) :=
  scale_cts _ ((shell_continuous M β r).sub (diff_cts β r 2 hf))

theorem exact_bill (β : ℝ) (hr : 1 ≤ r) {D : ℝ} (hd : 0 < D) (hf : Continuous F) (k : ℕ) :
    bill M β r k = pair β F (active M β r k) +
      pair β (residue β r D F) (passive M β r D k) := by
  unfold active passive residue
  rw [pair_comm β F,pair_scale,pair_comm β (diff β r (view M β r k) 2),
    ←twice_swap β r hf (view_cts ..),
    pair_scale β (D^4),pair_comm β (fun U ↦ shell M β r U - diff β r F 2 U),pair_scale,
    pair_comm β (view M β r k),pair_sub β (shell_continuous ..) (diff_cts β r 2 hf)
      (view_cts ..),view_at_source M β hr]
  unfold bill
  field_simp
  ring

def cumulative (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, bill M β r i

theorem exact_sum (β : ℝ) (hr : 1 ≤ r) {D : ℝ} (hd : 0 < D) (hf : Continuous F) (n : ℕ) :
    cumulative M β r n = pair β F (collect n (active M β r)) +
      pair β (residue β r D F) (collect n (passive M β r D)) := by
  unfold collect cumulative
  rw [sum_right β _ hf (active_cts M β r),
    sum_right β _ (residue_cts β r D hf) (passive_cts M β r D),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ ↦ exact_bill β hr hd hf k)

/-- One continuous function controls the sum over the entire row.
The squared error of solving the second difference equation is
charged at the largest radius. -/
theorem cumulative_bound (β : ℝ) (hr : 1 ≤ r) (hf : Continuous F) {D : ℝ} (hd : 0 < D)
    (hn : ∀ j < n, (2 : ℝ) ^ j ≤ D) :
    cumulative M β r n ≤ 6 * (normSq β F +
      D^8 * normSq β (fun U ↦ shell M β r U - diff β r F 2 U)) := by
  have h₁ : normSq β (collect n (active M β r)) ≤ 3 * cumulative M β r n :=
    gram_bound n (active_cts M β r) (bill_nn M β r) (fun _ _ h _ ↦ active_pair M β r h)
  have h₂ : normSq β (collect n (passive M β r D)) ≤ 3 * cumulative M β r n :=
    gram_bound n (passive_cts M β r D) (bill_nn M β r)
      (fun _ j h hj ↦ passive_pair M β r h (hn j hj))
  have h₃ := young_pair β hf (collect_cts n (active_cts M β r)) 6 1
  have h₄ := young_pair β (residue_cts β r D hf) (collect_cts n (passive_cts M β r D)) 6 1
  have h₅ : normSq β (residue β r D F) =
      D^8 * normSq β (fun U ↦ shell M β r U - diff β r F 2 U) := by
    unfold residue
    rw [norm_scale,←pow_mul]
  rw [h₅] at h₄
  have h₆ := le_abs_self (pair β F (collect n (active M β r)))
  have h₇ := le_abs_self (pair β (residue β r D F) (collect n (passive M β r D)))
  linarith only [h₁,h₂,h₃,h₄,exact_sum β hr hd hf n,h₆,h₇]


/-- A single potential for the unscaled shell pays for every displaced
dyadic scale at once. Multiply by the square of the source normalization. -/
theorem compressed_cost (β : ℝ) (hr : 1 ≤ r) (hf : Continuous F)
    (h : fixedBy (mask M r 0) F) {D : ℝ} (hd : 0 < D)
    (hn : ∀ j < n, (2 : ℝ) ^ j ≤ D) :
    (∑ k ∈ Finset.range n, ((2:ℝ)^k)^8 * mass M β (r + 16 * 2^k)) ≤
      6 * (256 * normSq β F +
        D^8 * normSq β (fun U ↦ shell M β r U - loss β r (loss β r F) U)) := by
  have he (X : Ω → ℝ) (hx : Continuous X) :
      pair β (fun U ↦ shell M β r U - loss β r (loss β r F) U) X =
      pair β (fun U ↦ shell M β r U - diff β r (liftTwice β r F) 2 U) X := by
    rw [pair_sub β (shell_continuous ..) (loss_cts β r (loss_cts β r hf)) hx,
      pair_sub β (shell_continuous ..) (diff_cts β r 2 (lift_cts β r hf)) hx,
      compression β hf hx h]
  have heq : normSq β (fun U ↦ shell M β r U - loss β r (loss β r F) U) =
      normSq β (fun U ↦ shell M β r U - diff β r (liftTwice β r F) 2 U) := by
    unfold normSq
    rw [he (fun U ↦ shell M β r U - loss β r (loss β r F) U)
        ((shell_continuous M β r).sub (loss_cts β r (loss_cts β r hf))),
      pair_comm,he (fun U ↦ shell M β r U - diff β r (liftTwice β r F) 2 U)
        ((shell_continuous M β r).sub (diff_cts β r 2 (lift_cts β r hf)))]
  rw [heq]
  exact (cumulative_bound β hr (lift_cts β r hf) hd hn).trans
    (mul_le_mul_of_nonneg_left (add_le_add (lift_bound β r hf) le_rfl) (by norm_num))

open Aperanton.SimultaneousHarmonicControlOfWilsonShellsThroughTheTwentyFourthRoot4D
  (price24 simultaneous)
open Aperanton.TheSquaredHarmonicKernelAtSuccessiveWilsonRadii4D
  (scaled scaled_floor floorValue)
open Aperanton.TheLatticeHarmonicKernelInTheWilsonShellEnergy4D (kernelEnergy)

theorem source_floor {m t R : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (ht : R ≤ t) (hN : 36 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β)
    (hc : 2 * (R : ℝ) ^ 4 * price24 ≤ (t : ℝ) ^ 4 * floorValue) :
    floorValue / 2 ≤ (R : ℝ) ^ 8 * (β ^ 2 * mass M β R) := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have h := simultaneous he hm hR ht hN hb
  let x := β ^ 2 * mass M β R - kernelEnergy R
  have h' : (R : ℝ) ^ 4 * (t : ℝ) ^ 4 * (-x) ≤ price24 :=
    (mul_le_mul_of_nonneg_left (neg_le_abs x) (by positivity)).trans h
  have hf := scaled_floor hR
  unfold scaled at hf
  unfold x at h'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t : ℝ) ^ 4)
  linarith only [hc,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (t : ℝ) ^ 4),
    mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (R : ℝ) ^ 4)]

/-- Count only the scales with a measured floor. No independence between
different radii or positivity of cross correlations is required. -/
theorem count_scales (β : ℝ) (hr : 1 ≤ r) (hf : Continuous F)
    (h : fixedBy (mask M r 0) F) {D : ℝ} (hd : 0 < D)
    (hn : ∀ j < n, (2 : ℝ) ^ j ≤ D) {I : Finset ℕ} (hi : I ⊆ Finset.range n)
    (hs : ∀ k ∈ I, r ≤ 2 ^ k) {a : ℝ}
    (hl : ∀ k ∈ I, a ≤ ((r + 16 * 2 ^ k : ℕ) : ℝ) ^ 8 *
      (β ^ 2 * mass M β (r + 16 * 2 ^ k))) :
    I.card * a ≤ 17^8 * β^2 * (6 * (256 * normSq β F +
      D^8 * normSq β (fun U ↦ shell M β r U - loss β r (loss β r F) U))) := by
  have hk (k : ℕ) (hk : k ∈ I) : a ≤ 17^8 * β^2 * bill M β r k := by
    have hp : ((r + 16 * 2^k : ℕ) : ℝ) ≤ 17 * (2:ℝ)^k := by
      have := hs k hk
      exact_mod_cast (show r + 16 * 2^k ≤ 17 * 2^k by omega)
    refine (hl k hk).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 8)
      (mul_nonneg (sq_nonneg β) (raw_nonneg _ MeasurableSet.univ _))).trans_eq ?_
    unfold bill
    ring
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hsum
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hi
    (fun k _ _ ↦ bill_nn M β r k)
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (hsub.trans (compressed_cost β hr hf h hd hn)) (by positivity))

/-- An unconditional finite-volume obstruction in the original
twenty-fourth root comparison window. -/
theorem counted_source_cost {m t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m)
    (hN : 36 * t ^ 2 ≤ M) (hb : (t : ℝ) ^ 24 ≤ β) (hr : 1 ≤ r)
    (hf : Continuous F) (h : fixedBy (mask M r 0) F) {D : ℝ} (hd : 0 < D)
    (hn : ∀ j < n, (2 : ℝ) ^ j ≤ D) {I : Finset ℕ} (hi : I ⊆ Finset.range n)
    (hs : ∀ k ∈ I, r ≤ 2 ^ k) (ht : ∀ k ∈ I, r + 16 * 2 ^ k ≤ t)
    (hc : ∀ k ∈ I, 2 * ((r + 16 * 2 ^ k : ℕ) : ℝ) ^ 4 * price24 ≤ (t : ℝ) ^ 4 * floorValue) :
    I.card * (floorValue / 2) ≤ 17^8 * β^2 * (6 * (256 * normSq β F +
      D^8 * normSq β (fun U ↦ shell M β r U - loss β r (loss β r F) U))) :=
  count_scales β hr hf h hd hn hi hs
    (fun k hk ↦ source_floor he hm (by omega) (ht k hk) hN hb (hc k hk))


/-! ## Signed returns under the original two updates -/

open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.SU2StapledNormalizer4D (chi)
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (full)
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D (cont shell_eq)

theorem exterior_shell_pair (β : ℝ) (r : ℕ) (hh : Continuous H)
    (he : fixedBy (ballLinkPred M r 0) H) :
    pair β (shell M β r) H =
    pair β (plaqCubeCellField chi 0) H -
      pair β (fun _ ↦ ymExpect4D G₂ chi β (cube4 M) (plaqCubeCellField chi 0)) H := by
  have hc : Continuous (plaqCubeCellField chi (0 : Site4D (cube4 M))) :=
    continuous_plaqCubeCellField cont 0
  have hd := (continuous_ballCondExpect G₂ cont β M r 0 hc).2
  have hs : shell M β r = fun U ↦
      ballCondExpect G₂ chi β M r 0 (plaqCubeCellField chi 0) U -
      ymExpect4D G₂ chi β (cube4 M) (plaqCubeCellField chi 0) := funext (shell_eq β r)
  rw [hs,pair_sub β hd continuous_const hh,pair_comm β _ H,
    pair_comm β (plaqCubeCellField chi 0) H]
  unfold pair
  have hyd : Continuous (fun U ↦ H U *
      ballCondExpect G₂ chi β M r 0 (plaqCubeCellField chi 0) U) := hh.mul hd
  have hyc : Continuous (fun U ↦ H U * plaqCubeCellField chi 0 U) := hh.mul hc
  rw [full β hyd,full β hyc,
    ymExpect4D_mul_ballCondExpect_eq G₂ cont β 0 hh hc he]

/-- The odd retained family starts two steps farther out. -/
theorem next_collar (β : ℝ) (r : ℕ) (hh : Continuous H) :
    pair β (update β (mask M r 1) (shell M β r)) H = pair β (shell M β (r+2)) H := by
  have h : fixedBy (mask M r 1) (shell M β (r+2)) := by
    intro U V he
    apply shell_collar β (by omega : 1 ≤ r+2)
    intro e hn hd
    exact he e fun h' ↦ h' ⟨1,rfl,lt_of_not_ge hn,hd⟩
  have hf (a : ℕ) (ha : a ≤ r + 2) :
      fixedBy (ballLinkPred M a 0) (update β (mask M r 1) H) := by
    intro U V he
    apply fixed_update
    intro e hn
    unfold mask at hn
    obtain ⟨k,hk,hl,_⟩ := not_not.mp hn
    apply he
    unfold ballLinkPred
    omega
  have hu := update_cts β (mask M r 1) hh
  rw [update_swap β _ (shell_continuous ..) hh,
    ← fixed_pair β _ (shell_continuous ..) hh h,
    update_swap β _ (shell_continuous ..) hh,
    exterior_shell_pair β r hu (hf r (by omega)),
    exterior_shell_pair β (r+2) hu (hf _ le_rfl)]

def cycle (β : ℝ) (r : ℕ) (F : Ω → ℝ) :=
  update β (mask M r 0) (update β (mask M r 1) (update β (mask M r 0) F))

theorem cycle_cts (β : ℝ) (r : ℕ) (hf : Continuous F) : Continuous (cycle β r F) :=
  update_cts β _ (update_cts β _ (update_cts β _ hf))

theorem cycle_swap (β : ℝ) (r : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (cycle β r F) H = pair β F (cycle β r H) := by
  unfold cycle
  rw [update_swap β _ (update_cts β _ (update_cts β _ hf)) hh,
    update_swap β _ (update_cts β _ hf) (update_cts β _ hh),
    update_swap β _ hf (update_cts β _ (update_cts β _ hh))]

theorem cycle_diagonal (β : ℝ) (r : ℕ) (hf : Continuous F) :
    pair β (cycle β r F) F =
      normSq β (update β (mask M r 1) (update β (mask M r 0) F)) := by
  unfold cycle
  rw [update_swap β _ (update_cts β _ (update_cts β _ hf)) hf]
  exact TheIntegratedWilsonHeatFromOneInitialCubeControlsAllDyadicRadii4D.update_diagonal
    β _ (update_cts β _ hf)

/-- At lag one the energy is the raw variance at the next collar. -/
theorem first_return (M : ℕ) [NeZero M] (β : ℝ) (hr : 1 ≤ r) :
    pair β (cycle β r (shell M β r)) (shell M β r) = mass M β (r+2) := by
  have h : fixedBy (mask M r 0) (shell M β r) := by
    simpa only [one_mul] using collar_fixed M β hr 1
  have hf := shell_continuous M β r
  unfold cycle
  rw [projection β _ (update_cts β _ (update_cts β _ hf)) hf h,
    update_swap β _ (update_cts β _ hf) hf, fixed_pair β _ hf (update_cts β _ hf) h,
    pair_comm,next_collar β r hf,pair_comm,shell_pair M β (by omega : r ≤ r+2)]

def history (β : ℝ) (r : ℕ) (F : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => F
  | n+1 => cycle β r (history β r F n)

theorem history_cts (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    Continuous (history β r F n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact cycle_cts β r ih

def lag (β : ℝ) (r : ℕ) (F : Ω → ℝ) (n : ℕ) := pair β (history β r F n) F

theorem lag_pair (β : ℝ) (r : ℕ) (hf : Continuous F) (i j : ℕ) :
    pair β (history β r F i) (history β r F j) = lag β r F (i+j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [history,← cycle_swap β r (history_cts β r i hf) (history_cts β r j hf)]
    change pair β (history β r F (i+1)) (history β r F j) = _
    rw [ih,show i+1+j=i+(j+1) by omega]

theorem lag_nn (β : ℝ) (r : ℕ) (hf : Continuous F) (n : ℕ) : 0 ≤ lag β r F n := by
  rcases Nat.even_or_odd' n with ⟨i,h|h⟩
  · rw [h,two_mul,← lag_pair β r hf]
    exact norm_nn ..
  rw [h,show 2*i+1=i+1+i by omega,← lag_pair β r hf,history,
    cycle_diagonal β r (history_cts β r i hf)]
  exact norm_nn ..

/-- Equal-length signed histories at opposite ends of an arbitrary lag. -/
theorem signed_history (β : ℝ) (r : ℕ) (hf : Continuous F) (i j n : ℕ) :
    pair β (fun U ↦ history β r F i U - history β r F (i+n) U)
      (fun U ↦ history β r F j U - history β r F (j+n) U) =
    lag β r F (i+j) - 2 * lag β r F (i+j+n) + lag β r F (i+j+n+n) := by
  have hi := history_cts β r i hf
  have hj := history_cts β r j hf
  have hi' := history_cts β r (i+n) hf
  have hj' := history_cts β r (j+n) hf
  have hjd : Continuous (fun U ↦ history β r F j U - history β r F (j+n) U) := hj.sub hj'
  rw [pair_sub β hi hi' hjd,pair_comm β (history β r F i),
    pair_comm β (history β r F (i+n)),pair_sub β hj hj' hi,pair_sub β hj hj' hi',
    lag_pair β r hf,lag_pair β r hf,lag_pair β r hf,lag_pair β r hf,
    show j+i=i+j by omega,show j+n+i=i+j+n by omega,show j+(i+n)=i+j+n by omega,
    show j+n+(i+n)=i+j+n+n by omega]
  ring

theorem signed_square (β : ℝ) (r : ℕ) (hf : Continuous F) (n : ℕ) :
    normSq β (fun U ↦ history β r F n U - history β r F (2*n) U) =
    lag β r F (2*n) - 2 * lag β r F (3*n) + lag β r F (4*n) := by
  rw [show 2*n=n+n by omega,show 3*n=n+n+n by omega,show 4*n=n+n+n+n by omega]
  exact signed_history β r hf n n n


theorem history_swap (β : ℝ) (r n : ℕ) (hf : Continuous F) (hh : Continuous H) :
    pair β (history β r F n) H = pair β F (history β r H n) := by
  have step_right (X : Ω → ℝ) (k : ℕ) :
      history β r (cycle β r X) k = history β r X (k+1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change cycle β r (history β r (cycle β r X) k) = cycle β r (history β r X (k+1))
      rw [ih]
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [history,cycle_swap β r (history_cts β r n hf) hh,
      ih (cycle_cts β r hh),step_right]

/-- The charge at both ends of a positive lag is a second difference,
including the two coincident projections when the lag is zero. -/
theorem charged_lag (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    lag β r (fun U ↦ F U - cycle β r F U) n =
      lag β r F n - 2 * lag β r F (n+1) + lag β r F (n+1+1) := by
  let G := fun U ↦ F U - cycle β r F U
  have hg : Continuous G := hf.sub (cycle_cts β r hf)
  have aux (X : Ω → ℝ) (hx : Continuous X) :
      pair β (history β r G n) X =
        pair β (history β r F n) X - pair β (history β r F (n+1)) X := by
    rw [history_swap β r n hg hx]
    change pair β (fun U ↦ F U - cycle β r F U) (history β r X n) = _
    rw [pair_sub β hf (cycle_cts β r hf) (history_cts β r n hx),
      ← history_swap β r n hf hx,cycle_swap β r hf (history_cts β r n hx)]
    change _ - pair β F (history β r X (n+1)) = _
    rw [history_swap β r (n+1) hf hx]
  change pair β (history β r G n) G = _
  rw [aux G hg, ← pair_sub β (history_cts β r n hf) (history_cts β r (n+1) hf) hg,
    pair_comm]
  have h := signed_history β r hf 0 n 1
  rw [Nat.zero_add n] at h
  exact h

theorem second_lag_nonneg (β : ℝ) (r n : ℕ) (hf : Continuous F) :
    0 ≤ lag β r F n - 2 * lag β r F (n+1) + lag β r F (n+1+1) := by
  rw [← charged_lag β r n hf]
  exact lag_nn β r (hf.sub (cycle_cts β r hf)) n

/-! ## The cost of normalizing an extension with a common cap -/

def chordSq (x y : Fin 4 → ℝ) := ∑ i, (x i - y i)^2

theorem chord_identity (a b : ℝ) {x y : Fin 4 → ℝ}
    (hx : ∑ i, (x i) ^ 2 = 1) (hy : ∑ i, (y i) ^ 2 = 1) :
    chordSq (fun i ↦ a * x i) (fun i ↦ b * y i) =
      (a-b)^2 + a*b*chordSq x y := by
  have h (i : Fin 4) : (a*x i-b*y i)^2 =
      (a^2-a*b)*(x i)^2 + (b^2-a*b)*(y i)^2 + a*b*(x i-y i)^2 := by ring
  unfold chordSq
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,hx,hy]
  ring

theorem cap_energy {ι : Type*} (I : Finset ι) (x y : ι → Fin 4 → ℝ)
    (a b : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ e ∈ I, c ≤ a e) (hb : ∀ e ∈ I, c ≤ b e)
    (hx : ∀ e ∈ I, ∑ i, (x e i) ^ 2 = 1) (hy : ∀ e ∈ I, ∑ i, (y e i) ^ 2 = 1) :
    c^2 * (∑ e ∈ I, chordSq (x e) (y e)) ≤
      ∑ e ∈ I, chordSq (fun i ↦ a e * x e i) (fun i ↦ b e * y e i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  rw [chord_identity _ _ (hx e he) (hy e he),sq c]
  have hxy : 0 ≤ chordSq (x e) (y e) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (ha e he) (hb e he) hc
    (hc.trans (ha e he))) hxy).trans (le_add_of_nonneg_left (sq_nonneg _))

end
end Aperanton.CompressedWilsonHeatOnTheMovingCollar4D
