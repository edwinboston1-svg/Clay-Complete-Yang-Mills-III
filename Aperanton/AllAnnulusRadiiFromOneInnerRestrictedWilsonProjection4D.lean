/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryRetainedConfigurationHasPositiveWilsonBallMass4D
import Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D

/-!
# A single inner radius for the entire marked annulus

The normalized sparse law is unchanged across the radii. The sole
random insertion required on the right is the centred projection at
the chosen inner radius. Each outer radius supplies the projected
mark for its term.
-/
namespace Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D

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
open Aperanton.RestrictedBallJensenForEveryWilsonMoment4D
open Aperanton.ProjectedMarkOnInnerWilsonBallMoments4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : ℕ} [NeZero M] {s : G → ℝ}

local notation "Ω" => (Link4D (cube4 M) → G)

theorem marked_annulus_average (hs : Continuous s) (β : ℝ)
    {S D : Set Ω} (hS : MeasurableSet S) (hD : MeasurableSet D) {R : ℕ}
    (F : Fin R → Ω → ℝ) (hF : ∀ j, Measurable (F j))
    {C : ℝ} (hC : ∀ j U, |F j U| ≤ C) :
    let E := restrictMean (ymExpect4D G s β (cube4 M)) S
    E (D.indicator fun U ↦ 1 / (R : ℝ) * ∑ j, F j U) =
      1 / (R : ℝ) * ∑ j, E (D.indicator (F j)) := by
  intro E
  unfold E
  simp_rw [← marked_integral hs β]
  have hi (j) := marked_product_integrable hs β hS hD (hF j) (hC j)
  have he (U : Ω) : markedDensity s β S D U * (1 / (R : ℝ) * ∑ j, F j U) =
      1 / (R : ℝ) * ∑ j, markedDensity s β S D U * F j U := by
    rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hi j)]

theorem power_of_average {R : ℕ} (hr : 1 ≤ R) (g : Fin R → ℝ) (p : ℕ) :
    |1 / (R : ℝ) * ∑ j, g j| ^ p ≤ 1 / (R : ℝ) * ∑ j, |g j| ^ p := by
  have h : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have h0 : (0:ℝ) ≤ 1 / (R : ℝ) := by positivity
  have he : (∑ _j : Fin R, 1 / (R : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hi := Real.pow_arith_mean_le_arith_mean_pow Finset.univ
    (fun _ : Fin R ↦ 1 / (R : ℝ)) (fun j ↦ |g j|) (fun _ _ ↦ h0)
    he (fun _ _ ↦ abs_nonneg _) p
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hi
  rw [abs_mul, abs_of_nonneg h0]
  exact (pow_le_pow_left₀ (mul_nonneg h0 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h0) p).trans hi

def innerMoment (s : G → ℝ) (β : ℝ) (r R : ℕ) (S D : Set Ω) (f : Ω → ℝ) (p : ℕ) :=
  1 / (R : ℝ) * ∑ j : Fin R,
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (fun U ↦ |restrictedProjection s β r S (centredSource s β S f) U| ^ p *
        projectedMark s β (R + j.val) S D U)

theorem annulus_inner_moment (hs : Continuous s) (β : ℝ) {r R : ℕ} (hr : r ≤ R)
    (hR : 1 ≤ R) {S D : Set Ω} (hS : IsOpen S) (hD : MeasurableSet D)
    {f : Ω → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) {p : ℕ} (hp : 0 < p) :
    restrictMean (ymExpect4D G s β (cube4 M)) S
      (D.indicator fun U ↦ |NormalizedSparseWilsonAnnulus4D.retained s β R S f U| ^ p) ≤
      innerMoment s β r R S D f p := by
  have hm := hS.measurableSet
  have hg := centred_measurable s β S hf.measurable
  have hc := centred_bound hs β hm hf.measurable hb
  let B := fun j : Fin R ↦ restrictedProjection s β (R + j.val) S (centredSource s β S f)
  let F := fun (j : Fin R) (U : Ω) ↦ |B j U| ^ p
  have hF (j) : Measurable (F j) :=
    (measurable_projection hs β (R + j.val) hm hg).abs.pow_const _
  have hi (j) (U) : |F j U| ≤ 2 ^ p := by
    unfold F B
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (projection_mass hs β _ hm hc _).1 _
  have hRp : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have h0 : (0:ℝ) ≤ 1 / (R : ℝ) := by positivity
  have hav (U) : |1 / (R : ℝ) * ∑ j, F j U| ≤ 2 ^ p := by
    rw [abs_mul, abs_of_nonneg h0]
    have h := (Finset.abs_sum_le_sum_abs (fun j ↦ F j U) Finset.univ).trans
      (Finset.sum_le_sum fun j _ ↦ hi j U)
    refine (mul_le_mul_of_nonneg_left h h0).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have ht (U) : |(|NormalizedSparseWilsonAnnulus4D.retained s β R S f U| ^ p)| ≤ 2 ^ p := by
    rw [abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (retained_bound hs β hR hm hf.measurable hb U) _
  have ha := marked_mono hs β hm hD
    ((measurable_retained hs β R hm hf.measurable).abs.pow_const p)
    (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hF j)) ht hav
    (fun U hu _ ↦ by
      rw [retained_projections hs β R hS hu hf]
      exact power_of_average hR (fun j ↦ B j U) p)
  have he := marked_annulus_average hs β hm hD F hF hi
  refine ha.trans (he.le.trans (mul_le_mul_of_nonneg_left ?_ h0))
  exact Finset.sum_le_sum fun j _ ↦
    marked_power_inner hs β (show r ≤ R + j.val by omega) hm hD hg hc hp

end
end Aperanton.AllAnnulusRadiiFromOneInnerRestrictedWilsonProjection4D
