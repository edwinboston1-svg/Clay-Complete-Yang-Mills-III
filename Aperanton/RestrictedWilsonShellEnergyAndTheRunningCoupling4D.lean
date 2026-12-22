/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
import Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D

/-!
# Restricted Wilson shell energy along the coupling schedule

The restriction is held fixed for an entire chain of radii. The projection
is taken with the conditional normalization of that same restriction.

`cumulative_criterion` identifies the least relative loss on the physical
sequence, including a zero signal. `su2_marked_estimate` bounds the marked
annulus in terms of its sum. `su2_excision_sum` bounds the total absolute
error of using the full law to compute all unnormalized second moments.
An absolute error does not by itself bound a relative loss.
-/

namespace Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D

open MeasureTheory Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SparseWilsonCubeCorrelators4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SparseWilson hiding slope
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.FullPlaquetteExponentForTheWilsonAnnulus4D
open Aperanton.GoodEventIsEverythingAboveTwiceTheCarrierDimension4D
open Aperanton.NormalizedSparseWilsonAnnulus4D Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
open Aperanton.RestrictedAnnulusMomentFromFiniteWilsonOrders4D
open Aperanton.RestrictedWilsonTowerAtEveryExterior4D
open Aperanton.DyadicTransportAndDualityForRestrictedWilsonSources4D
open Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D
open Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
open Aperanton.FiniteDyadicTestsForAllIntermediateWilsonRadii4D
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
open Aperanton.SpanningAnnulusEstimateFromFiniteRestrictedOrders4D
open Aperanton.CarrierSmallBallRate4D Aperanton.SUNCompactSimpleLieGroup4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

variable {S D : Set (Link4D (cube4 M) → G)} {f g : (Link4D (cube4 M) → G) → ℝ}
  {B C β : ℝ} {r R : ℕ}

/-! ## Energy and dissipation in one shell -/

def energy (s : G → ℝ) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) :=
  restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ f U ^ 2)

def signalEnergy (s : G → ℝ) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) (r : ℕ) :=
  energy s β S (shellSignal s β r S f)

def dissipation (s : G → ℝ) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) (r : ℕ) :=
  let u := shellSignal s β r S f
  energy s β S (fun U ↦ u U - restrictedProjection s β (2 * r) S u U)

theorem integral_mean (hs : Continuous s) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) :
    (∫ U, markedDensity s β S Set.univ U * f U ∂linkHaar4D G (cube4 M)) =
      restrictMean (ymExpect4D G s β (cube4 M)) S f := by
  simpa only [Set.indicator_univ] using marked_integral hs β S Set.univ f

theorem energy_nonneg (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S) (f : Ω → ℝ) :
    0 ≤ energy s β S f := by
  rw [energy, ← integral_mean hs]
  exact integral_nonneg fun U ↦ mul_nonneg
    ((marked_integrable hs β hS MeasurableSet.univ).2.1 U) (sq_nonneg _)

theorem energy_scale (hs : Continuous s) (β : ℝ) (S : Set Ω) (f : Ω → ℝ) (c : ℝ) :
    energy s β S (fun U ↦ c * f U) = c ^ 2 * energy s β S f := by
  unfold energy
  rw [← integral_mean hs, ← integral_mean hs, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; ring)

private lemma sq_bound {Y : Type*} {h : Y → ℝ} (hh : ∀ y, |h y| ≤ B) (y : Y) :
    |h y ^ 2| ≤ B ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hh y) _

theorem energy_sub (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g) (hb : ∀ U, |f U| ≤ B) (hc : ∀ U, |g U| ≤ C) :
    energy s β S (fun U ↦ f U - g U) =
      energy s β S f + energy s β S g -
      2 * restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ f U * g U) := by
  have hi := marked_product_integrable hs β hS MeasurableSet.univ
    (hf.pow_const 2) (sq_bound hb)
  have hj := marked_product_integrable hs β hS MeasurableSet.univ
    (hg.pow_const 2) (sq_bound hc)
  have hk := marked_product_integrable hs β hS MeasurableSet.univ
    (f := fun U ↦ f U * g U) (hf.mul hg) (B := B * C) (fun U ↦ by
      rw [abs_mul]
      exact mul_le_mul (hb U) (hc U) (abs_nonneg _) ((abs_nonneg _).trans (hb U)))
  have hl : Integrable (fun U ↦ markedDensity s β S Set.univ U * f U ^ 2 +
      markedDensity s β S Set.univ U * g U ^ 2) (linkHaar4D G (cube4 M)) := hi.add hj
  unfold energy
  simp_rw [← integral_mean hs]
  rw [← integral_const_mul, ← integral_add hi hj, ← integral_sub hl (hk.const_mul 2)]
  exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; ring)

theorem projected_pair (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ f U * restrictedProjection s β r S f U) =
      energy s β S (restrictedProjection s β r S f) := by
  have h := restricted_pairing hs β r hS hf (measurable_projection hs β r hS hf)
    hb (fun U ↦ (projection_mass hs β r hS hb U).1)
  rw [restricted_tower hs β le_rfl hS hf hb] at h
  simpa only [energy, sq] using h.symm

theorem projection_loss (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) :
    energy s β S (restrictedProjection s β r S f) =
      energy s β S f - energy s β S (fun U ↦ f U - restrictedProjection s β r S f U) := by
  rw [energy_sub hs β hS hf (measurable_projection hs β r hS hf) hb
    (fun U ↦ (projection_mass hs β r hS hb U).1), projected_pair hs β r hS hf hb]
  ring

theorem energy_decreasing (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) :
    energy s β S (restrictedProjection s β r S f) ≤ energy s β S f := by
  rw [projection_loss hs β r hS hf hb]
  exact sub_le_self _ (energy_nonneg hs β hS _)

theorem energy_nested (hs : Continuous s) (β : ℝ) (hr : r ≤ R) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) :
    energy s β S (restrictedProjection s β R S f) ≤
      energy s β S (restrictedProjection s β r S f) := by
  have h := energy_decreasing hs β R hS (measurable_projection hs β r hS hf)
    (fun U ↦ (projection_mass hs β r hS hb U).1)
  rwa [restricted_tower hs β hr hS hf hb] at h

theorem signal_measurable (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) : Measurable (shellSignal s β r S f) :=
  measurable_const.mul (measurable_projection hs β r hS (centred_measurable s β S hf))

theorem signal_bound (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (U : Ω) :
    |shellSignal s β r S f U| ≤ (r : ℝ) ^ 4 * 2 := by
  rw [shellSignal, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 4)]
  exact mul_le_mul_of_nonneg_left
    (projection_mass hs β r hS (centred_bound hs β hS hf hb) U).1 (by positivity)

theorem signal_factor (hs : Continuous s) (β : ℝ) (r : ℕ) (S : Set Ω) (f : Ω → ℝ) :
    signalEnergy s β S f r = (r : ℝ) ^ 8 *
      energy s β S (restrictedProjection s β r S (centredSource s β S f)) := by
  unfold signalEnergy shellSignal
  rw [energy_scale hs, ← pow_mul]

/-- The exact balance at every radius, including exteriors of zero
conditional mass. The same restricted law occurs in all three terms. -/
theorem shell_balance (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) :
    signalEnergy s β S f (2 * r) =
      256 * (signalEnergy s β S f r - dissipation s β S f r) := by
  have he := funext (dyadic_signal hs β r hS hf hb)
  unfold signalEnergy dissipation
  rw [he, energy_scale hs, projection_loss hs β _ hS (signal_measurable hs β r hS hf)
    (signal_bound hs β r hS hf hb)]
  norm_num

/-! ## Transfer to the marked annulus -/

theorem inner_control (hs : Continuous s) (β : ℝ) (r : ℕ) (hR : 1 ≤ R)
    (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    innerMoment s β r R S D f p ≤
      restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |restrictedProjection s β r S (centredSource s β S f) U| ^ p) := by
  let v := restrictedProjection s β r S (centredSource s β S f)
  let F (U : Ω) := |v U| ^ p
  have hm : Measurable F :=
    (measurable_projection hs β r hS (centred_measurable s β S hf)).abs.pow_const p
  have hc (U : Ω) : |F U| ≤ 2 ^ p := by
    unfold F
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (projection_mass hs β r hS (centred_bound hs β hS hf hb) U).1 _
  have h (j : Fin R) :
      restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ F U * projectedMark s β (R + j.val) S D U) ≤
      restrictMean (ymExpect4D G s β (cube4 M)) S F := by
    have hu := projected_mark_range hs β (R + j.val) hS D
    have hn (U : Ω) : 0 ≤ F U := pow_nonneg (abs_nonneg _) _
    have hl (U : Ω) := mul_le_of_le_one_right (hn U) (hu U).2
    have hb' (U : Ω) : |F U * projectedMark s β (R + j.val) S D U| ≤ 2 ^ p := by
      rw [abs_of_nonneg (mul_nonneg (hn U) (hu U).1)]
      exact (hl U).trans ((le_abs_self _).trans (hc U))
    simpa only [Set.indicator_univ] using
      marked_mono hs β hS MeasurableSet.univ
        (f := fun U ↦ F U * projectedMark s β (R + j.val) S D U)
        (hm.mul (measurable_mark hs β _ hS hD)) hm hb' hc (fun U _ _ ↦ hl U)
  have hp : (0 : ℝ) < R := by exact_mod_cast hR
  unfold innerMoment
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ h j)
    (by positivity : 0 ≤ 1 / (R : ℝ))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 1 / (R : ℝ) * ((R : ℝ) * _) = restrictMean _ S F
  field_simp

theorem scaled_inner (hs : Continuous s) (β : ℝ) (r : ℕ) (hR : 1 ≤ R)
    (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (p : ℕ) :
    ((r : ℝ) ^ 4) ^ p * innerMoment s β r R S D f p ≤
      restrictMean (ymExpect4D G s β (cube4 M)) S
        (fun U ↦ |shellSignal s β r S f U| ^ p) := by
  refine (mul_le_mul_of_nonneg_left (inner_control hs β r hR hS hD hf hb p)
    (by positivity : 0 ≤ ((r : ℝ) ^ 4) ^ p)).trans_eq ?_
  rw [← integral_mean hs, ← integral_mean hs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  dsimp only [shellSignal]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 4), mul_pow]
  ring

theorem marked_second (hs : Continuous s) (β : ℝ) (hR : 1 ≤ R)
    (hS : IsOpen S) (hD : MeasurableSet D) (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator fun U ↦
      ((R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained s β R S f U|) ^ 2) ≤
      signalEnergy s β S f R := by
  rw [marked_power_scale hs β S D]
  have h := annulus_inner_moment hs β le_rfl hR hS hD hf hb (by decide : 0 < 2)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((R : ℝ) ^ 4) ^ 2)).trans ?_
  simpa only [sq_abs, signalEnergy, energy] using
    scaled_inner hs β R hR hS.measurableSet hD hf.measurable hb 2

theorem radial_interpolation (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (hr : r ≤ R) (hR : R ≤ 2 * r) :
    signalEnergy s β S f R ≤ 256 * signalEnergy s β S f r := by
  have h := energy_nested hs β hr hS (centred_measurable s β S hf)
    (centred_bound hs β hS hf hb)
  have h₀ : (R : ℝ) ≤ 2 * r := by exact_mod_cast hR
  rw [signal_factor hs, signal_factor hs]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₀ 8) h
    (energy_nonneg hs β hS _) (by positivity)).trans_eq ?_
  ring

theorem marked_first (hs : Continuous s) (β : ℝ) (hR : 1 ≤ R)
    (hS : IsOpen S) (hD : MeasurableSet D) (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator fun U ↦
      (R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained s β R S f U|) ≤
      Real.sqrt (signalEnergy s β S f R) := by
  let u (U : Ω) := (R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained s β R S f U|
  let m := restrictMean (ymExpect4D G s β (cube4 M)) S (D.indicator u)
  have hu : Measurable u :=
    measurable_const.mul (measurable_retained hs β R hS.measurableSet hf.measurable).abs
  have hv (U) : |u U| ≤ (R : ℝ) ^ 4 * 2 := by
    unfold u
    rw [abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ 4)]
    exact mul_le_mul_of_nonneg_left (retained_bound hs β hR hS.measurableSet hf.measurable hb U)
      (by positivity)
  have h₂ := marked_second hs β hR hS hD hf hb
  have hh := energy_nonneg hs β hS.measurableSet (fun U ↦ D.indicator u U - m)
  have hU (U) : |D.indicator u U| ≤ (R : ℝ) ^ 4 * 2 := by
    by_cases hx : U ∈ D
    · simpa [hx] using hv U
    · simp only [Set.indicator_of_notMem hx, abs_zero]
      positivity
  rw [energy_sub hs β hS.measurableSet (hu.indicator hD) measurable_const hU
    (fun _ ↦ le_rfl : ∀ _ : Ω, |m| ≤ |m|)] at hh
  have hc : energy s β S (fun _ ↦ m) ≤ m ^ 2 := by
    rw [energy, ← integral_mean hs, integral_mul_const]
    exact mul_le_of_le_one_left (sq_nonneg _) (marked_integrable hs β
      hS.measurableSet MeasurableSet.univ).2.2
  have he : energy s β S (D.indicator u) ≤ signalEnergy s β S f R := by
    have h : (fun U ↦ D.indicator u U ^ 2) = D.indicator (fun U ↦ u U ^ 2) := by
      funext U
      by_cases hx : U ∈ D <;> simp [hx]
    rw [energy, h]
    exact h₂
  have hm : restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ D.indicator u U * m) =
      m * m := by
    conv_rhs => lhs; unfold m
    rw [← integral_mean hs, ← integral_mean hs, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ (mul_assoc _ _ _).symm)
  rw [hm] at hh
  change m ≤ _
  exact Real.le_sqrt_of_sq_le (by linarith only [hh, he, hc])

/-! ## Initial second moment on Wilson's measure -/

open Aperanton.ReflectionPlaneGaussianDominationAndBianchi4D

/-- The cost of the unit cube follows by averaging the squared deficits
of its faces. The normalization at the identity supplies the factor 1/4. -/
theorem cube_second {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β)
    (x : Site4D (cube4 M)) :
    let t := F₂.wilsonPlaq
    ymExpect4D SU2Group t β (cube4 M)
      (fun U ↦ (β * (1 - plaqCubeCellField t x U)) ^ 2) ≤ 16 / Real.exp 1 ^ 2 := by
  intro t
  have h1 : t 1 = 2 := by
    change charPlaq SU2Group su2FundRep 1 = 2
    simpa using charPlaq_one_dim su2FundRep
  have ht (g) : t g ≤ 2 := (le_abs_self _).trans
    (((abs_wilsonPlaq_le_and_one_pos F₂).1 g).trans_eq h1)
  have hs : Continuous t := continuous_charPlaq SU2Group su2FundRep
  let z (a : CubeFace4D) : Plaquette4D (cube4 M) := (cubeShiftSite x a.1.1, a.1.2)
  let H (a : CubeFace4D) (U : Link4D (cube4 M) → SU2Group) :=
    β * (2 - t (plaquetteHolonomy4D U (z a)))
  have hc (a) : Continuous (H a) := continuous_const.mul
    (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D SU2Group (z a))))
  have hb (a) : ymExpect4D SU2Group t β (cube4 M) (fun U ↦ H a U ^ 2) ≤
      64 / Real.exp 1 ^ 2 := by
    refine (su2_plaquette_moment_bound_4D (N := cube4 M) (p := z a)
      (z a).2.1.1 (Or.inl rfl) he hm hβ 2).trans_eq ?_
    push_cast
    ring
  have h (U : Link4D (cube4 M) → SU2Group) :
      (β * (1 - plaqCubeCellField t x U)) ^ 2 ≤ (1 / 96) * ∑ a, H a U ^ 2 := by
    have heq : β * (1 - plaqCubeCellField t x U) = (1 / 2) * ∑ a, (1 / 24 : ℝ) * H a U := by
      unfold H z plaqCubeCellField
      rw [h1, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
      push_cast
      ring
    have hcv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
    have hx := hcv.map_sum_le (t := Finset.univ)
      (w := fun _ : CubeFace4D ↦ (1 / 24 : ℝ)) (p := fun a ↦ H a U)
      (fun _ _ ↦ by norm_num)
      (by rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]; norm_num)
      (fun a _ ↦ mul_nonneg hβ.le (sub_nonneg.mpr (ht _)))
    simp only [smul_eq_mul] at hx
    simp only [← Finset.mul_sum] at hx
    rw [heq, mul_pow, ← Finset.mul_sum]
    linarith only [hx]
  refine (WilsonTimeSymmetries4D.ymExpect4D_mono SU2Group hs β (cube4 M)
    ((continuous_const.mul
      (continuous_const.sub (continuous_plaqCubeCellField hs x))).pow 2)
    (continuous_const.mul (continuous_finsetSum _ (fun a _ ↦ (hc a).pow 2))) h).trans ?_
  change ymExpect4D SU2Group t β (cube4 M) (fun U ↦ 1 / 96 * ∑ a, H a U ^ 2) ≤ _
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Peristrophe.ymExpect4D_sum hs β Finset.univ (fun a U ↦ H a U ^ 2) (fun a _ ↦ (hc a).pow 2)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun a _ ↦ hb a)) (show (0 : ℝ) ≤ 1 / 96 by norm_num)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
  push_cast
  ring

def prob (s : G → ℝ) (β : ℝ) (S : Set Ω) :=
  ymExpect4D G s β (cube4 M) (S.indicator fun _ ↦ 1)

theorem prob_compl (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S) :
    prob s β S + prob s β Sᶜ = 1 := by
  let w := wilsonBoltzmann4D s β (N := cube4 M)
  have hi := integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G
    (N := cube4 M) hs β)
  have e (A : Set Ω) (U : Ω) :
      wilsonBoltzmann4D s β U * A.indicator (fun _ ↦ (1 : ℝ)) U = A.indicator w U := by
    by_cases h : U ∈ A <;> simp [w, h]
  unfold prob ymExpect4D
  simp_rw [e]
  rw [← add_div, integral_indicator hS, integral_indicator hS.compl, integral_add_compl hS hi]
  exact div_self (wilsonPartition4D_pos G hs β _).ne'

theorem energy_translate (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hp : 0 < prob s β S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) (c : ℝ) :
    energy s β S (fun U ↦ f U - c) = energy s β S f + c ^ 2 -
      2 * (restrictMean (ymExpect4D G s β (cube4 M)) S f * c) := by
  have h1 : energy s β S (fun _ ↦ c) = c ^ 2 := by
    have he : restrictMean (ymExpect4D G s β (cube4 M)) S (fun _ ↦ 1) = 1 :=
      div_self hp.ne'
    have hw : (∫ U, markedDensity s β S Set.univ U ∂linkHaar4D G (cube4 M)) = 1 := by
      rw [← integral_mean hs] at he
      simpa only [mul_one] using he
    rw [energy, ← integral_mean hs, integral_mul_const, hw, one_mul]
  have h2 : restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ f U * c) =
      restrictMean (ymExpect4D G s β (cube4 M)) S f * c := by
    rw [← integral_mean hs, ← integral_mean hs, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun U ↦ (mul_assoc _ _ _).symm)
  rw [energy_sub hs β hS hf measurable_const hb (fun _ ↦ le_rfl : ∀ _ : Ω, |c| ≤ |c|),
    h1, h2]

theorem centred_minimum (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hp : 0 < prob s β S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) (c : ℝ) :
    energy s β S (centredSource s β S f) ≤ energy s β S (fun U ↦ f U - c) := by
  unfold centredSource
  rw [energy_translate hs β hS hp hf hb, energy_translate hs β hS hp hf hb]
  nlinarith only [sq_nonneg (restrictMean (ymExpect4D G s β (cube4 M)) S f - c)]

theorem energy_excision (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hp : 0 < prob s β S) (hf : Continuous f) :
    energy s β S f * prob s β S ≤ ymExpect4D G s β (cube4 M) (fun U ↦ f U ^ 2) := by
  unfold energy restrictMean
  unfold prob at hp ⊢
  rw [div_mul_cancel₀ _ hp.ne']
  have hi : Integrable (fun U ↦ wilsonBoltzmann4D s β U * f U ^ 2)
      (linkHaar4D G (cube4 M)) :=
    integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul (hf.pow 2))
  have hh : (fun U ↦ wilsonBoltzmann4D s β U * S.indicator (fun V ↦ f V ^ 2) U) =
      S.indicator (fun U ↦ wilsonBoltzmann4D s β U * f U ^ 2) := by
    funext U
    by_cases hu : U ∈ S <;> simp [hu]
  unfold ymExpect4D
  rw [hh]
  refine div_le_div_of_nonneg_right (integral_mono (hi.indicator hS) hi ?_)
    (wilsonPartition4D_pos G hs β _).le
  exact Set.indicator_le_self' fun U _ ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le
    (sq_nonneg _)

theorem initial_second {m : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (hβ : 0 < β)
    {S : Set (Link4D (cube4 M) → SU2Group)} (hS : MeasurableSet S)
    (hp : 0 < prob F₂.wilsonPlaq β S) :
    let t := F₂.wilsonPlaq
    let f := plaqCubeCellField t (N := cube4 M) 0
    β ^ 2 * energy t β S (centredSource t β S f) * prob t β S ≤ 16 / Real.exp 1 ^ 2 := by
  intro t f
  have hs : Continuous t := continuous_charPlaq SU2Group su2FundRep
  have hf : Continuous f := continuous_plaqCubeCellField hs _
  have ht := abs_wilsonPlaq_le_and_one_pos F₂
  have hb (U) : |f U| ≤ 1 := abs_plaqCubeCellField_le _ ht.1 ht.2 0 U
  have hx := centred_minimum hs β hS hp hf.measurable hb 1
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hp.le).trans ?_
  rw [← energy_scale hs]
  refine (energy_excision hs β hS hp
    (continuous_const.mul (hf.sub continuous_const))).trans ?_
  have e (U) : (β * (f U - 1)) ^ 2 = (β * (1 - f U)) ^ 2 := by ring
  change ymExpect4D SU2Group t β (cube4 M) (fun U ↦ (β * (f U - 1)) ^ 2) ≤ _
  rw [funext e]
  exact cube_second he hm hβ 0

abbrev targetSet (M : ℕ) [NeZero M] (ε : ℝ) (j R : ℕ) :=
  sparse F₂ ε (2 * R) (annulusCap F₂ ε F₂.c_R⁻¹ j R) (box M j)

abbrev cubeSource (M j : ℕ) [NeZero M] :=
  plaqCubeCellField F₂.wilsonPlaq (N := box M j) 0

theorem target_mass (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β → ∀ R : ℕ,
      2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
        1 / 2 ≤ prob F₂.wilsonPlaq β (targetSet M ε j R) := by
  filter_upwards [weighted_escape F₂ M hε 0,
    (grows (slope_pos F₂)).eventually (eventually_ge_atTop ((2 * (M : ℝ)) ^ 4))]
    with j hj he
  intro β hβ R hR
  let T := 2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4
  let S := targetSet M ε j R
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS : MeasurableSet S := sparse_meas F₂ ε _ _
  have hx := hj β hβ (2 * R) T
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at hx
  have hx' : Real.exp T * prob F₂.wilsonPlaq β Sᶜ ≤ (2 * (M : ℝ)) ^ 4 := hx
  have hh : (2 * (M : ℝ)) ^ 4 ≤ β := he.trans hβ
  have ht : (2 * (M : ℝ)) ^ 4 ≤ Real.exp T * (1 / 2) := by
    have h := Real.add_one_le_exp T
    unfold T at h ⊢
    linarith only [h, hR, hh, show (0 : ℝ) ≤ (2 * (M : ℝ)) ^ 4 by positivity,
      show (0 : ℝ) ≤ (R : ℝ) ^ 4 by positivity]
  have hl := le_of_mul_le_mul_left (hx'.trans ht) (Real.exp_pos T)
  change 1 / 2 ≤ prob F₂.wilsonPlaq β S
  linarith only [prob_compl hs β hS, hl]

theorem uniform_start (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β → ∀ R : ℕ,
      2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
        β ^ 2 * signalEnergy F₂.wilsonPlaq β (targetSet M ε j R) (cubeSource M j) 1 ≤
          32 / Real.exp 1 ^ 2 := by
  filter_upwards [target_mass M hε, eventually_ge_atTop 1] with j hh hj
  intro β hβ R hr
  have hm : 2 ≤ 2 ^ j * dyadicConfBase M j := by
    have hd := dyadicConfBase_pos (NeZero.pos M) j
    have ht : 2 ≤ (2 : ℕ) ^ j := by
      simpa using Nat.pow_le_pow_right (show (0 : ℕ) < 2 by decide) hj
    exact ht.trans (Nat.le_mul_of_pos_right _ hd)
  have hp : 0 < β := (mul_pos (slope_pos F₂) (Nat.cast_pos.mpr hj)).trans_le hβ
  let S := targetSet M ε j R
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS : MeasurableSet S := sparse_meas F₂ ε _ _
  have hprob := hh β hβ R hr
  have hinit := initial_second (M := twoLoopTorusSide M (fun i ↦ i) j) rfl hm hp hS
    (lt_of_lt_of_le (by norm_num) hprob)
  let u := centredSource F₂.wilsonPlaq β S (cubeSource M j)
  have hu : Measurable (cubeSource M j) := (continuous_plaqCubeCellField hs 0).measurable
  have h := abs_wilsonPlaq_le_and_one_pos F₂
  have hb (U) : |cubeSource M j U| ≤ 1 := abs_plaqCubeCellField_le _ h.1 h.2 0 U
  have he := energy_decreasing hs β 1 hS (centred_measurable _ _ S hu)
    (centred_bound hs β hS hu hb)
  rw [signal_factor hs, Nat.cast_one, one_pow, one_mul]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg β)).trans ?_
  have hl := mul_le_mul_of_nonneg_left hprob
    (mul_nonneg (sq_nonneg β) (energy_nonneg hs β hS u))
  have ht : β ^ 2 * energy F₂.wilsonPlaq β S u * (1 / 2) ≤ 16 / Real.exp 1 ^ 2 :=
    hl.trans hinit
  change β ^ 2 * energy F₂.wilsonPlaq β S u ≤ _
  refine le_trans (b := 2 * (16 / Real.exp 1 ^ 2)) (by linarith only [ht]) ?_
  exact le_of_eq (by ring)

/-! ## The running normalization -/

/-- The law stays at b j. Only the multiplier on the signal runs.
For k greater than j the running index is zero. -/
def running (s : G → ℝ) (b : ℕ → ℝ) (j : ℕ) (S : Set Ω) (f : Ω → ℝ) (k : ℕ) :=
  b (j - k) ^ 2 * signalEnergy s (b j) S f (2 ^ k)

def spent (s : G → ℝ) (b : ℕ → ℝ) (j : ℕ) (S : Set Ω) (f : Ω → ℝ) (k : ℕ) :=
  b (j - (k + 1)) ^ 2 * 256 * dissipation s (b j) S f (2 ^ k)

theorem running_nonneg (hs : Continuous s) (b : ℕ → ℝ) (j : ℕ) (hS : MeasurableSet S)
    (f : Ω → ℝ) (k : ℕ) : 0 ≤ running s b j S f k :=
  mul_nonneg (sq_nonneg _) (energy_nonneg hs _ hS _)

theorem running_balance (hs : Continuous s) (b : ℕ → ℝ) (j : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (k : ℕ) :
    running s b j S f (k + 1) - running s b j S f k =
      (256 * b (j - (k + 1)) ^ 2 - b (j - k) ^ 2) *
        signalEnergy s (b j) S f (2 ^ k) - spent s b j S f k := by
  unfold running spent
  rw [pow_succ' (2 : ℕ), shell_balance hs _ _ hS hf hb]
  ring

theorem shell_requirement (hs : Continuous s) (b : ℕ → ℝ) (j : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (k : ℕ) (η : ℝ) :
    running s b j S f (k + 1) ≤ (1 + η) * running s b j S f k ↔
      (256 * b (j - (k + 1)) ^ 2 - (1 + η) * b (j - k) ^ 2) *
        signalEnergy s (b j) S f (2 ^ k) ≤ spent s b j S f k := by
  have h := running_balance hs b j hS hf hb k
  unfold running at h ⊢
  constructor <;> intro hd <;> linarith only [h, hd]

/-- Recover the full product estimate without ever dividing by an energy.
This also handles a zero at any intermediate scale. -/
theorem transport (hs : Continuous s) (b : ℕ → ℝ) (j : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1) (η : ℕ → ℝ) (n : ℕ)
    (hη : ∀ k < n, 0 ≤ η k)
    (hd : ∀ k < n, (256 * b (j - (k + 1)) ^ 2 - (1 + η k) * b (j - k) ^ 2) *
        signalEnergy s (b j) S f (2 ^ k) ≤ spent s b j S f k) :
    running s b j S f n ≤ (∏ k ∈ Finset.range n, (1 + η k)) * running s b j S f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := hη n (Nat.lt_succ_self n)
    have h : running s b j S f (n + 1) ≤ (1 + η n) * running s b j S f n :=
      (shell_requirement hs b j hS hf hb n (η n)).mpr (hd n (Nat.lt_succ_self n))
    refine h.trans ((mul_le_mul_of_nonneg_left (ih
      (fun k hk ↦ hη k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hd k (Nat.lt_succ_of_lt hk))) (by positivity)).trans_eq ?_)
    rw [Finset.prod_range_succ]
    ring

/-! ## Uniform cost of the two correction terms -/

/-- The loss at a doubling may depend on both ends of the chain. -/
def allowance (b : ℕ → ℝ) (A D : ℝ) (j k : ℕ) :=
  A * (1 / 4 : ℝ) ^ k + D / b (j - k) ^ 2

theorem allowance_nonneg (b : ℕ → ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (j k : ℕ) : 0 ≤ allowance b A D j k := by
  unfold allowance
  positivity

/-- Account also for the indices k ≥ j. They use the base coupling.
The estimate is finite, with no infinite-series hypothesis. -/
theorem backwards_cost (b : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hl : ∀ i : ℕ, c * (i + 1 : ℝ) ≤ b i) (j n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / b (j - k) ^ 2 ≤
      (1 / ((j - n : ℕ) + 1 : ℝ) + (↑(n - j : ℕ) : ℝ)) / c ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    have hh := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (hl (j - n)) 2)
    refine (add_le_add le_rfl hh).trans ?_
    rw [mul_pow]
    by_cases hn : n < j
    · rw [show j - n = j - (n + 1) + 1 by omega,
        Nat.sub_eq_zero_of_le hn.le, Nat.sub_eq_zero_of_le hn]
      push_cast
      let x := ((j - (n + 1) : ℕ) : ℝ) + 1
      have hx : 0 < x := by unfold x; positivity
      change (1 / (x + 1) + 0) / c ^ 2 + 1 / (c ^ 2 * (x + 1) ^ 2) ≤
        (1 / x + 0) / c ^ 2
      field_simp
      linarith
    · rw [show j - n = 0 by omega, show j - (n + 1) = 0 by omega,
        show n + 1 - j = n - j + 1 by omega]
      push_cast
      exact le_of_eq (by ring)

theorem allowance_cost (b : ℕ → ℝ) {A D c : ℝ} (hc : 0 < c)
    (hl : ∀ i : ℕ, c * (i + 1 : ℝ) ≤ b i) (hA : 0 ≤ A) (hD : 0 ≤ D) (j n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + allowance b A D j k) ≤
      Real.exp (4 / 3 * A + D * ((1 + (↑(n - j : ℕ) : ℝ)) / c ^ 2)) := by
  have hsum : ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have h : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    norm_num
    linarith only [h]
  refine le_trans (b := ∏ k ∈ Finset.range n, Real.exp (allowance b A D j k)) ?_ ?_
  · refine Finset.prod_le_prod₀ (fun k _ ↦ add_nonneg zero_le_one
      (allowance_nonneg b hA hD j k)) (fun k _ ↦ ?_)
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  unfold allowance
  simp_rw [show ∀ x : ℝ, D / x = D * (1 / x) from fun x ↦ by ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_comm (4 / 3 : ℝ)]
  refine add_le_add (mul_le_mul_of_nonneg_left hsum hA)
    (mul_le_mul_of_nonneg_left ((backwards_cost b hc hl j n).trans ?_) hD)
  refine div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) (sq_nonneg _)
  exact div_le_self zero_le_one (by simp)

theorem schedule_lower {b : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) (i : ℕ) :
    slope F₂ * (i + 1 : ℝ) ≤ faithfulTwoLoopBetaSchedule F₂ b δ i := by
  have hp : 0 < faithfulOneLoopSlope F₂ := by
    have := F₂.hc_R_pos
    unfold faithfulOneLoopSlope
    positivity
  refine le_trans ?_
    (ColdReadSchedulePadRadiusAndPlaqPickupShield4D.faithfulTwoLoopBetaSchedule_linear_floor
      F₂ hb hδ i)
  have hl : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold SparseWilsonCubeCorrelators4D.slope
  linarith only [mul_le_mul_of_nonneg_left hl hp.le]

/-- The ultraviolet constraint allows a bounded overshoot past the last
schedule index, even when the physical window spans several base cells. -/
theorem dyadic_window (M : ℕ) [NeZero M] {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) :
    ∃ N : ℕ, ∀ j n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 → n - j ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (δuv / 16 * M / ℓ) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨N, fun j n hn ↦ ?_⟩
  have hM := NeZero.pos M
  unfold twoLoopSpacing dyadicConfBase at hn
  push_cast at hn
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hn
  by_contra! h
  have hv : (2 : ℝ) ^ (j + N) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at hv
  have hu := mul_lt_mul_of_pos_left ((div_lt_iff₀ hℓ).mp hN)
    (show 0 < (2 : ℝ) ^ j by positivity)
  linarith only [hu, hn, mul_le_mul_of_nonneg_right hv hℓ.le]

theorem schedule_product (M : ℕ) [NeZero M] {b : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (δuv : ℝ) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ j n : ℕ, (2 : ℝ) ^ n * twoLoopSpacing ℓ M j ≤ δuv / 16 →
      ∏ k ∈ Finset.range n, (1 + allowance (faithfulTwoLoopBetaSchedule F₂ b δ) A D j k)
        ≤ K := by
  obtain ⟨N, hN⟩ := dyadic_window M hℓ δuv
  refine ⟨Real.exp (4 / 3 * A + D * ((1 + (N : ℝ)) / slope F₂ ^ 2)), Real.exp_pos _,
    fun j n hn ↦ (allowance_cost _ (slope_pos F₂) (schedule_lower hb hδ) hA hD j n).trans
      (Real.exp_le_exp.mpr ?_)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl (Nat.cast_le.mpr (hN j n hn)))
      (sq_nonneg _)) hD)

/-! ## The least loss and its cumulative cost -/

/-- Charge only for an increase. At zero the quotient is zero. -/
def loss (u : ℕ → ℝ) (k : ℕ) := max 0 ((u (k + 1) - u k) / u k)

theorem running_zero (hs : Continuous s) {b : ℕ → ℝ} (hl : ∀ i, 0 < b i)
    (j : ℕ) (hS : MeasurableSet S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    (k : ℕ) (h : running s b j S f k = 0) :
    running s b j S f (k + 1) = 0 := by
  have h₀ : signalEnergy s (b j) S f (2 ^ k) = 0 :=
    (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hl _).ne')
  have hd : 0 ≤ spent s b j S f k :=
    mul_nonneg (by positivity) (energy_nonneg hs _ hS _)
  have he := running_balance hs b j hS hf hb k
  rw [h, h₀, mul_zero] at he
  exact le_antisymm (by linarith only [he, hd]) (running_nonneg hs b j hS f _)

theorem least_loss {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hz : ∀ k, u k = 0 → u (k + 1) = 0) (k : ℕ) (η : ℝ) :
    loss u k ≤ η ↔ 0 ≤ η ∧ u (k + 1) ≤ (1 + η) * u k := by
  rw [loss, max_le_iff]
  rcases (hu k).eq_or_lt with h | h
  · simp [h.symm, hz k h.symm]
  rw [div_le_iff₀ h]
  exact and_congr_right fun _ ↦ by constructor <;> intro hl <;> linarith only [hl]

theorem sum_loss_le {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hz : ∀ k, u k = 0 → u (k + 1) = 0) (n : ℕ) (η : ℕ → ℝ)
    (he : ∀ k < n, 0 ≤ η k ∧ u (k + 1) ≤ (1 + η k) * u k) :
    1 + ∑ k ∈ Finset.range n, loss u k ≤ ∏ k ∈ Finset.range n, (1 + η k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun k hk ↦ he k (Nat.lt_succ_of_lt hk))
    have h := he n (Nat.lt_succ_self n)
    have hh := (least_loss hu hz n _).mpr h
    have hs : 0 ≤ ∑ k ∈ Finset.range n, loss u k :=
      Finset.sum_nonneg fun k _ ↦ le_max_left _ _
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (add_nonneg zero_le_one h.1))
    linarith only [mul_nonneg hs h.1, hh]

theorem product_loss_le (u : ℕ → ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + loss u k) ≤
      Real.exp (∑ k ∈ Finset.range n, loss u k) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun k _ ↦ add_nonneg zero_le_one (le_max_left _ _))
    fun k _ ↦ ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

theorem paid (hs : Continuous s) {b : ℕ → ℝ} (hl : ∀ i, 0 < b i)
    (j : ℕ) (hS : MeasurableSet S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    (n : ℕ) :
    let u := running s b j S f
    u n ≤ Real.exp (∑ k ∈ Finset.range n, loss u k) * u 0 := by
  intro u
  have hu : ∀ k, 0 ≤ u k := running_nonneg hs b j hS f
  have hz : ∀ k, u k = 0 → u (k + 1) = 0 := running_zero hs hl j hS hf hb
  refine (transport hs b j hS hf hb (loss u) n
    (fun k _ ↦ le_max_left _ _) ?_).trans (mul_le_mul_of_nonneg_right
      (product_loss_le u n) (hu 0))
  intro k _
  exact (shell_requirement hs b j hS hf hb k _).mp
    (((least_loss hu hz k (loss u k)).mp le_rfl).2)

abbrev row (M : ℕ) [NeZero M] (ε : ℝ) (b : ℕ → ℝ) (j R : ℕ) :=
  running F₂.wilsonPlaq b j (targetSet M ε j R) (cubeSource M j)

theorem cube_bounded (M j : ℕ) [NeZero M] (U) : |cubeSource M j U| ≤ 1 :=
  let h := abs_wilsonPlaq_le_and_one_pos F₂
  abs_plaqCubeCellField_le _ h.1 h.2 0 U

theorem cube_continuous (M j : ℕ) [NeZero M] : Continuous (cubeSource M j) :=
  continuous_plaqCubeCellField (continuous_charPlaq SU2Group su2FundRep) 0

theorem target_open (M : ℕ) [NeZero M] (ε : ℝ) (j R : ℕ) :
    IsOpen (targetSet M ε j R) := sparse_open F₂ ε _ _ _

/-- Equivalence for the actual Wilson law on any collection of admissible
triples (schedule index, radius that fixes the event, number of doublings).
The minimizing charge is independent of the endpoint n. -/
theorem cumulative_criterion (M : ℕ) [NeZero M] (ε : ℝ) {b : ℕ → ℝ}
    (hl : ∀ i, 0 < b i) (W : ℕ → ℕ → ℕ → Prop) :
    (∃ (K : ℝ) (η : ℕ → ℕ → ℕ → ℝ), ∀ j R n : ℕ, W j R n →
      (∏ k ∈ Finset.range n, (1 + η j R k)) ≤ K ∧
      ∀ k < n, 0 ≤ η j R k ∧
        row M ε b j R (k + 1) ≤ (1 + η j R k) * row M ε b j R k) ↔
    ∃ L : ℝ, ∀ j R n : ℕ, W j R n →
      ∑ k ∈ Finset.range n, loss (row M ε b j R) k ≤ L := by
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hu (j R : ℕ) : ∀ k, 0 ≤ row M ε b j R k :=
    running_nonneg hs b j (target_open M ε j R).measurableSet _
  have hz (j R : ℕ) : ∀ k, row M ε b j R k = 0 → row M ε b j R (k + 1) = 0 :=
    running_zero hs hl j (target_open M ε j R).measurableSet
      (cube_continuous M j).measurable (cube_bounded M j)
  constructor
  · rintro ⟨K, η, h⟩
    refine ⟨K - 1, fun j R n hW ↦ ?_⟩
    obtain ⟨h₀, h₁⟩ := h j R n hW
    have ht := (sum_loss_le (hu j R) (hz j R) n _ h₁).trans h₀
    linarith only [ht]
  · rintro ⟨L, h⟩
    refine ⟨Real.exp L, fun j R ↦ loss (row M ε b j R), fun j R n hW ↦
      ⟨(product_loss_le _ n).trans (Real.exp_le_exp.mpr (h j R n hW)), fun k _ ↦ ?_⟩⟩
    exact (least_loss (hu j R) (hz j R) k _).mp le_rfl

theorem run_estimate (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℝ} (hl : ∀ i, 0 < b i) :
    ∀ᶠ j : ℕ in atTop, slope F₂ * j ≤ b j → ∀ R : ℕ,
      2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 → ∀ n : ℕ,
        row M ε b j R n ≤ Real.exp (∑ k ∈ Finset.range n, loss (row M ε b j R) k) *
          (32 / Real.exp 1 ^ 2) := by
  filter_upwards [uniform_start M hε] with j hj
  intro hj' R hR n
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have h₀ : row M ε b j R 0 ≤ 32 / Real.exp 1 ^ 2 := by
    simpa only [row, running, Nat.sub_zero, pow_zero] using hj _ hj' R hR
  exact (paid hs hl j (target_open M ε j R).measurableSet (cube_continuous M j).measurable
    (cube_bounded M j) n).trans (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)

/-- A single estimate for every marked annulus, without a hypothesis on
the cumulative cost. The two powers of the running coupling remain on
the left, and the sparse event stays fixed at R throughout. -/
theorem su2_marked_estimate (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε)
    {b₀ : ℝ} (hb : 2 * faithfulOneLoopSlope F₂ ≤ b₀)
    {δ : ℕ → ℝ} (hδ : ∀ i, -faithfulOneLoopSlope F₂ ≤ δ i) :
    let b := faithfulTwoLoopBetaSchedule F₂ b₀ δ
    ∀ᶠ j : ℕ in atTop, ∀ R : ℕ, 1 ≤ R → 2 * b j < F₂.c_R⁻¹ * (R : ℝ) ^ 4 →
      ∀ n : ℕ, 2 ^ n ≤ R → R ≤ 2 * 2 ^ n →
      ∀ D : Set (Link4D (box M j) → SU2Group), MeasurableSet D →
        let S := targetSet M ε j R
        b (j - n) ^ 2 * restrictMean (ymExpect4D SU2Group F₂.wilsonPlaq (b j) (box M j))
          S (D.indicator fun U ↦ ((R : ℝ) ^ 4 * |NormalizedSparseWilsonAnnulus4D.retained
            F₂.wilsonPlaq (b j) R S (cubeSource M j) U|) ^ 2) ≤
        256 * (Real.exp (∑ k ∈ Finset.range n, loss (row M ε b j R) k) *
          (32 / Real.exp 1 ^ 2)) := by
  intro b
  have hl (i) : 0 < b i :=
    (mul_pos (slope_pos F₂) (by positivity : 0 < (i : ℝ) + 1)).trans_le (schedule_lower hb hδ i)
  filter_upwards [run_estimate M hε hl] with j hj
  intro R hR hR' n hn hn' D hD S
  have hs : Continuous F₂.wilsonPlaq := continuous_charPlaq SU2Group su2FundRep
  have hS := target_open M ε j R
  have hf := cube_continuous M j
  have h := cube_bounded M j
  have hx := (marked_second hs (b j) hR hS hD hf h).trans
    (radial_interpolation hs (b j) hS.measurableSet hf.measurable h hn hn')
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hj (schedule_floor F₂ hb hδ j) R hR' n) (by norm_num)

/-! ## Effect of restriction on the entire projection -/

theorem exterior_risk (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g) (hb : ∀ U, |f U| ≤ B) (hc : ∀ U, |g U| ≤ C)
    (he : ∀ U u, g (patchBallLinks M r 0 u U) = g U) :
    let P := restrictedProjection s β r S f
    energy s β S (fun U ↦ f U - g U) =
      energy s β S (fun U ↦ f U - P U) + energy s β S (fun U ↦ P U - g U) := by
  intro P
  have h : restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ f U * g U) =
      restrictMean (ymExpect4D G s β (cube4 M)) S (fun U ↦ P U * g U) := by
    have hfg (U) : |f U * g U| ≤ B * C := by
      rw [abs_mul]
      exact mul_le_mul (hb U) (hc U) (abs_nonneg _) ((abs_nonneg _).trans (hb U))
    refine (restricted_full_tower hs β r hS (hf.mul hg) hfg).symm.trans ?_
    exact congrArg (restrictMean _ S) (funext (projection_pull _ _ _ _ f g he))
  have hl : energy s β S P =
      energy s β S f - energy s β S (fun U ↦ f U - P U) := projection_loss hs β r hS hf hb
  rw [energy_sub hs β hS hf hg hb hc, h,
    energy_sub hs β hS (measurable_projection hs β r hS hf) hg
      (fun U ↦ (projection_mass hs β r hS hb U).1) hc]
  dsimp only [P] at hl ⊢
  linarith only [hl]

theorem exterior_minimum (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : MeasurableSet S)
    (hf : Measurable f) (hg : Measurable g) (hb : ∀ U, |f U| ≤ B) (hc : ∀ U, |g U| ≤ C)
    (he : ∀ U u, g (patchBallLinks M r 0 u U) = g U) :
    energy s β S (fun U ↦ f U - restrictedProjection s β r S f U) ≤
      energy s β S (fun U ↦ f U - g U) := by
  rw [exterior_risk hs β r hS hf hg hb hc he]
  exact le_add_of_nonneg_right (energy_nonneg hs β hS _)

theorem signal_as_improvement (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : IsOpen S)
    (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    signalEnergy s β S f r = (r : ℝ) ^ 8 * (energy s β S (centredSource s β S f) -
      energy s β S (fun U ↦ f U - restrictedProjection s β r S f U)) := by
  rw [signal_factor hs, projection_loss hs β r hS.measurableSet
    (centred_measurable s β S hf.measurable) (centred_bound hs β hS.measurableSet hf.measurable hb)]
  refine congrArg ((r : ℝ) ^ 8 * ·) (congrArg
    (energy s β S (centredSource s β S f) - ·) ?_)
  unfold energy restrictMean centredSource
  refine congrArg (· / prob s β S) (congrArg (ymExpect4D G s β (cube4 M)) ?_)
  funext U
  by_cases hU : U ∈ S
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]
    dsimp only
    rw [projection_sub_const hs β r hS hU hf]
    ring
  · simp only [Set.indicator_of_notMem hU]

theorem prob_univ (hs : Continuous s) (β : ℝ) :
    prob s β (Set.univ : Set Ω) = 1 := by
  unfold prob ymExpect4D
  simp only [Set.indicator_univ, mul_one]
  exact div_self (wilsonPartition4D_pos G hs β _).ne'

open private weighted_int from Aperanton.NormalizedSparseWilsonAnnulus4D

theorem omitted_energy (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hp : 0 < prob s β S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ B) :
    let x := energy s β Set.univ f - prob s β S * energy s β S f
    0 ≤ x ∧ x ≤ B ^ 2 * prob s β Sᶜ := by
  have hw := integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G
    (N := cube4 M) hs β)
  have hi := weighted_int hw (hf.pow_const 2) (B := B ^ 2) (fun U ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb U) _)
  let H (U : Ω) := wilsonBoltzmann4D s β U * f U ^ 2
  have he : energy s β Set.univ f - prob s β S * energy s β S f =
      (∫ U in Sᶜ, H U ∂linkHaar4D G (cube4 M)) / wilsonPartition4D G s β (cube4 M) := by
    have h : (fun U ↦ wilsonBoltzmann4D s β U * S.indicator (fun V ↦ f V ^ 2) U) =
        S.indicator H := by
      funext U
      by_cases hU : U ∈ S <;> simp [hU, H]
    change ymExpect4D G s β (cube4 M) (Set.univ.indicator (fun U ↦ f U ^ 2)) /
        prob s β Set.univ - prob s β S *
          (ymExpect4D G s β (cube4 M) (S.indicator (fun U ↦ f U ^ 2)) / prob s β S) = _
    rw [prob_univ hs, div_one, mul_div_cancel₀ _ hp.ne', Set.indicator_univ]
    unfold ymExpect4D
    rw [h, integral_indicator hS, ← sub_div]
    congr 1
    exact sub_eq_of_eq_add' (integral_add_compl hS hi).symm
  dsimp only
  rw [he]
  have hz := (wilsonPartition4D_pos G hs β (cube4 M)).le
  refine ⟨div_nonneg (integral_nonneg (fun U ↦
    mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le (sq_nonneg _))) hz, ?_⟩
  have hm : (fun U ↦ wilsonBoltzmann4D s β U * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
      Sᶜ.indicator (wilsonBoltzmann4D s β) := by
    funext U
    by_cases hU : U ∈ S <;> simp [hU]
  unfold prob ymExpect4D
  rw [hm, integral_indicator hS.compl, ← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right
    (integral_mono hi.integrableOn (hw.integrableOn.const_mul _) ?_) hz
  intro U
  dsimp only
  rw [mul_comm (B ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (wilsonBoltzmann4D_pos _ _ U).le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb U) _

/-- A common bound for two minimum squared errors. Both competitors
have absolute value at most one, including at exteriors of zero mass. -/
theorem risk_gap (hs : Continuous s) (β : ℝ) (hS : MeasurableSet S)
    (hp : 0 < prob s β S) (hf : Measurable f) (hb : ∀ U, |f U| ≤ 1)
    {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y)
    (hX : ∀ U, |x U| ≤ 1) (hY : ∀ U, |y U| ≤ 1)
    (hr : energy s β S (fun U ↦ f U - x U) ≤ energy s β S (fun U ↦ f U - y U))
    (hu : energy s β Set.univ (fun U ↦ f U - y U) ≤
      energy s β Set.univ (fun U ↦ f U - x U)) :
    let d := energy s β Set.univ (fun U ↦ f U - y U) -
      prob s β S * energy s β S (fun U ↦ f U - x U)
    0 ≤ d ∧ d ≤ 4 * prob s β Sᶜ := by
  have he (u : Ω → ℝ) (h : ∀ U, |u U| ≤ 1) (U : Ω) : |f U - u U| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hb U) (h U)).trans (by norm_num))
  have h₁ := (omitted_energy hs β hS hp (hf.sub hy) (he y hY)).1
  have h₂ := (omitted_energy hs β hS hp (hf.sub hx) (he x hX)).2
  dsimp only
  constructor
  · exact h₁.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hr hp.le) _)
  · exact (sub_le_sub_right hu _).trans (h₂.trans_eq (by norm_num))

/-- Removing a set of mass q perturbs the unnormalized conditional
variance by at most 4q, independent of the size of the ball. The two
minimum errors have the same sign, so their bounds need not be added. -/
theorem signal_excision (hs : Continuous s) (β : ℝ) (r : ℕ) (hS : IsOpen S)
    (hp : 0 < prob s β S) (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    |signalEnergy s β Set.univ f r - prob s β S * signalEnergy s β S f r| ≤
      (r : ℝ) ^ 8 * (4 * prob s β Sᶜ) := by
  let m (A : Set Ω) := restrictMean (ymExpect4D G s β (cube4 M)) A f
  have hm (A : Set Ω) (hA : MeasurableSet A) : |m A| ≤ 1 :=
    (restricted_mean_estimate hs β hA hf.measurable hb).1
  have hm₀ := hS.measurableSet
  have hm₁ : MeasurableSet (Set.univ : Set Ω) := MeasurableSet.univ
  have hp₁ : 0 < prob s β (Set.univ : Set Ω) := by rw [prob_univ hs]; exact zero_lt_one
  have hconst := risk_gap hs β hm₀ hp hf.measurable hb
    (x := fun _ ↦ m S) (y := fun _ ↦ m Set.univ) measurable_const measurable_const
    (fun _ ↦ hm _ hm₀) (fun _ ↦ hm _ hm₁)
    (centred_minimum hs β hm₀ hp hf.measurable hb _)
    (centred_minimum hs β hm₁ hp₁ hf.measurable hb _)
  have hcond := risk_gap hs β hm₀ hp hf.measurable hb
    (measurable_projection hs β r hm₀ hf.measurable)
    (measurable_projection hs β r hm₁ hf.measurable)
    (fun U ↦ (projection_mass hs β r hm₀ hb U).1)
    (fun U ↦ (projection_mass hs β r hm₁ hb U).1)
    (exterior_minimum hs β r hm₀ hf.measurable (measurable_projection hs β r hm₁ hf.measurable)
      hb (fun U ↦ (projection_mass hs β r hm₁ hb U).1) (projection_patch _ _ _ _ f))
    (exterior_minimum hs β r hm₁ hf.measurable (measurable_projection hs β r hm₀ hf.measurable)
      hb (fun U ↦ (projection_mass hs β r hm₀ hb U).1) (projection_patch _ _ _ _ f))
  rw [signal_as_improvement hs β r isOpen_univ hf hb, signal_as_improvement hs β r hS hf hb,
    mul_left_comm (prob s β S), ← mul_sub, abs_mul, abs_of_nonneg
      (show (0 : ℝ) ≤ (r : ℝ) ^ 8 by positivity)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (by positivity)
  unfold centredSource
  dsimp only [m] at hconst hcond
  constructor <;> linarith only [hconst.1, hconst.2, hcond.1, hcond.2]

theorem geometric_volume (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((2 : ℝ) ^ k) ^ 8 ≤ 2 * ((2 : ℝ) ^ n) ^ 8 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ' (2 : ℝ), mul_pow]
    linarith only [ih, show (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 8 by positivity]

theorem radius_cost {R : ℕ} {q t V : ℝ} (hq : 0 ≤ q)
    (h : Real.exp (t + (R : ℝ) ^ 4) * q ≤ V) :
    8 * (R : ℝ) ^ 8 * q ≤ 32 * V * Real.exp (-t) := by
  have hm : (R : ℝ) ^ 8 ≤ 4 * Real.exp ((R : ℝ) ^ 4) := by
    have h₀ := Real.add_one_le_exp ((R : ℝ) ^ 4 / 2)
    have he : (R : ℝ) ^ 4 ≤ 2 * Real.exp ((R : ℝ) ^ 4 / 2) := by linarith only [h₀]
    have hx := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves] at hx
    exact le_trans (le_of_eq (by ring : (R : ℝ) ^ 8 = ((R : ℝ) ^ 4) ^ 2))
      (hx.trans_eq (by norm_num))
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rw [Real.exp_add] at h
  linarith only [h, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hq)
    (Real.exp_pos t).le]

/-- A single exponentially small cost for the entire sequence of
unnormalized second moments, with no factor equal to the number of
shells, no regularity of the boundary of the sparse event, and no
lower bound on a projected energy. -/
theorem su2_excision_sum (M : ℕ) [NeZero M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ β : ℝ, slope F₂ * j ≤ β → ∀ R : ℕ,
      2 * β < F₂.c_R⁻¹ * (R : ℝ) ^ 4 → ∀ n : ℕ, 2 ^ n ≤ R →
      let S := targetSet M ε j R
      let s := F₂.wilsonPlaq
      let f := cubeSource M j
      ∑ k ∈ Finset.range (n + 1), |signalEnergy s β Set.univ f (2 ^ k) -
          prob s β S * signalEnergy s β S f (2 ^ k)| ≤
        32 * (2 * (M : ℝ)) ^ 4 * Real.exp (-(4 * β)) := by
  filter_upwards [target_mass M hε, weighted_escape F₂ M hε 0] with j hj he
  intro β hβ R hR n hn S s f
  have hs : Continuous s := continuous_charPlaq SU2Group su2FundRep
  have hS : IsOpen S := target_open M ε j R
  have hp : 0 < prob s β S := lt_of_lt_of_le (by norm_num) (hj β hβ R hR)
  have hq : 0 ≤ prob s β Sᶜ := div_nonneg (integral_nonneg fun U ↦
    mul_nonneg (wilsonBoltzmann4D_pos _ _ U).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    (wilsonPartition4D_pos SU2Group hs β _).le
  have he' := he β hβ (2 * R) (2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one] at he'
  have hh : Real.exp (4 * β + (R : ℝ) ^ 4) * prob s β Sᶜ ≤ (2 * (M : ℝ)) ^ 4 :=
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 4 * β + (R : ℝ) ^ 4 ≤
        2 * F₂.c_R⁻¹ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4 by linarith only [hR])) hq).trans he'
  refine (Finset.sum_le_sum (s := Finset.range (n + 1)) fun k _ ↦ signal_excision hs β
    (2 ^ k) hS hp (cube_continuous M j) (cube_bounded M j)).trans ?_
  rw [← Finset.sum_mul]
  push_cast
  have hnk : (2 : ℝ) ^ n ≤ R := by exact_mod_cast hn
  have ht := (geometric_volume n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hnk 8) (by norm_num))
  refine (mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    hq)).trans ?_
  exact le_trans (le_of_eq (by ring)) (radius_cost hq hh)

end
end Aperanton.RestrictedWilsonShellEnergyAndTheRunningCoupling4D
