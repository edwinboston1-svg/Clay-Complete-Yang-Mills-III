/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AllRadiiUnderTheRestrictedWilsonLaw4D
import Aperanton.CarrierSmallBallRate4D

/-!
# One retained Wilson law for every smaller annulus parameter

The sparse set has positive mass by an open neighbourhood of the flat
configuration. In the probability comparison the cap is fixed by c₀.
Changing the strength c never changes the event or any conditional mean.
-/
namespace Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D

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
open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.CarrierSmallBallRate4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {d : ℕ} (F : FaithfulGaugeCarrier G d)

theorem sparse_mass_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {ε : ℝ} (hε : 0 < ε)
    (β : ℝ) (r : ℕ) {k : ℕ} (hk : 0 < k) :
    0 < ymExpect4D G F.wilsonPlaq β N ((sparse F ε r k N).indicator fun _ ↦ 1) := by
  classical
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  let S := sparse F ε r k N
  let E := ⋂ p : Plaquette4D N,
    {U : Link4D N → G | (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) < ε}
  have hE : IsOpen E := isOpen_iInter_of_finite fun p ↦
    isOpen_lt (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))
      continuous_const
  have hmem : (fun _ ↦ (1 : G)) ∈ E := by
    refine Set.mem_iInter.mpr fun p ↦ ?_
    change (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (fun _ ↦ (1 : G)) p) < ε
    have he : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
    simpa only [plaquetteHolonomy4D, mul_one, inv_one, he, sub_self] using hε
  have hsub : E ⊆ S := by
    intro U hU
    apply (sparse_iff F ε r k U).mpr
    intro z
    have hlt (p : Plaquette4D N) :
        ¬ ε ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) :=
      not_le.mpr (Set.mem_iInter.mp hU p)
    simpa only [hlt, Finset.filter_false, Finset.card_empty] using hk
  have : (linkHaar4D G N).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  let w := wilsonBoltzmann4D F.wilsonPlaq β (N := N)
  have hw : Integrable w (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G hs β)
  have hp (U) : 0 < w U := wilsonBoltzmann4D_pos _ _ _
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have he : (fun U ↦ w U * S.indicator (fun _ ↦ (1 : ℝ)) U) = S.indicator w := by
    funext U
    by_cases hu : U ∈ S <;> simp [hu]
  have hi : 0 < ∫ U, S.indicator w U ∂linkHaar4D G N := by
    refine (integral_pos_iff_support_of_nonneg (fun U ↦
      Set.indicator_nonneg (fun U _ ↦ (hp U).le) U) (hw.indicator hS)).mpr ?_
    refine lt_of_lt_of_le (hE.measure_pos (linkHaar4D G N) ⟨_, hmem⟩) (measure_mono ?_)
    intro U hU
    rw [Function.mem_support, Set.indicator_of_mem (hsub hU)]
    exact (hp U).ne'
  rw [← he] at hi
  exact div_pos hi (wilsonPartition4D_pos G hs β N)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem reference_cap_pos {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 ≤ c₀) {m : ℕ}
    (hm : 1 ≤ m) (R : ℕ) : 0 < annulusCap F ε c₀ m R := by
  have hs := slope_pos F
  have hL := Real.log_pos (show 1 < (2 : ℝ) by norm_num)
  have hmp : 0 < m := hm
  unfold annulusCap ballCap
  exact Nat.ceil_pos.mpr (by positivity)

theorem fixed_sparse_change (M : ℕ) [NeZero M] {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 ≤ c₀) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, slope F * m ≤ β →
      ∀ (R : ℕ), 1 ≤ R →
        let L := twoLoopTorusSide M (fun j ↦ j) m
        let S := sparse F ε (2 * R) (annulusCap F ε c₀ m R) (box M m)
        0 < ymExpect4D G F.wilsonPlaq β (box M m) (S.indicator fun _ ↦ 1) ∧
        ∀ c : ℝ, 0 ≤ c → c ≤ c₀ → ∀ ε₀ : ℝ,
          let D := spanningCutSetGoodEvent4D F ε₀ L R
          |ymExpect4D G F.wilsonPlaq β (box M m) (annulusWeight F L β c ε₀ R) -
            restrictedMoment F.wilsonPlaq β (c * (R : ℝ)^4) R S D
              (plaqCubeCellField F.wilsonPlaq 0)| ≤
            (2 + 8 * c) * (2 * (M : ℝ)) ^ 4 * Real.exp (-((R : ℝ) ^ 4) / 2) := by
  filter_upwards [weighted_escape F M hε 0, eventually_ge_atTop 1] with m hm hm1
  intro β hβ R hR L S
  refine ⟨sparse_mass_pos F hε β _ (reference_cap_pos F hε hc₀ hm1 R), ?_⟩
  intro c hc hcc ε₀ D
  let a := c * (R : ℝ) ^ 4
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hS : MeasurableSet S := sparse_meas F ε _ _
  have hD : MeasurableSet D := (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    F ε₀ (M := L) (R := R)).2.1
  have hb := abs_wilsonPlaq_le_and_one_pos F
  have ha : 0 ≤ a := by unfold a; positivity
  have hi := full_change hs β hR hS hD (ψ := plaqCubeCellField F.wilsonPlaq)
    (continuous_plaqCubeCellField hs) (abs_plaqCubeCellField_le _ hb.1 hb.2 0) ha
  refine hi.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (radius_envelope hc M R))
  have hx := hm β hβ (2 * R) (2 * c₀ * (R : ℝ) ^ 4 + (R : ℝ) ^ 4)
  rw [zero_mul, neg_zero, Real.exp_zero, mul_one, Real.exp_add] at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_right_comm]
  have hh : 2 * a ≤ 2 * c₀ * (R : ℝ) ^ 4 := by
    unfold a
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have he := escape_nonneg (N := box M m) F ε β (2 * R) (annulusCap F ε c₀ m R)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh)
    (Real.exp_pos _).le) he).trans hx

end
end Aperanton.OneFixedSparseEventForAllAnnulusStrengths4D
