/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.UniformWeightedContractionWithGrowingVisitCountsUnderTheTiltedSU2WilsonLaw4D
import Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.TraceOfOneStepOfTheLayerOfSU2SplitIntoTheSpinOneHalfPartAndThePartWithASpinFromOne4D

/-!
# Repeated use of one Wilson link at zero tilt

On the four-torus of side four the link in direction zero at (0,1,0,0)
belongs to two faces on coarse planes and four off them. Three opposite
links carry the nontrivial centre element. The uncharged staple vanishes,
but the signed derivative of the conditional normalized trace is 4β.
Full support gives positive mass above any smaller square. At each fixed
coupling and any 0 < c < 16β², the repeated moment divided by c^n
tends to infinity as the number of visits n tends to infinity.
-/
set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonRepetition
open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D (plaqBoundary mem_linkStaplePlaquettes_iff)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CentreFluxSU2Sectors4D (charPlaq_negOne_mul)
open Aperanton.FirstAndSecondCharacterResponseOfConditionalWilsonTransports4D (first)
open Aperanton.ConditionalHaarEstimateForStraightWilsonTransports4D (bond)
open Aperanton.WilsonConditionalResponse (starResponse centered)
open Aperanton.WilsonTraceDerivative
open Aperanton.SplitOfTheTraceOfOneStep4D (integral_chi integral_chi_sq)
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
  (OffPlane offPlaneSet)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy)
open private star_cont from
  Aperanton.UniformDecayOfTheFullSignedSU2WilsonMoveDerivativeOnSetsOfLinks4D

abbrev N (_ : Fin 4) : ℕ := 4
abbrev M (_ : Fin 4) : ℕ := 2
local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

private def x : Site4D N := ![0,1,0,0]
def e : Link4D N := (x, 0)

private def P : Fin 6 → Plaquette4D N :=
  ![(x, ⟨(0, 1), by decide⟩), (![0,0,0,0], ⟨(0, 1), by decide⟩),
    (x, ⟨(0, 2), by decide⟩), (![0,1,3,0], ⟨(0, 2), by decide⟩),
    (x, ⟨(0, 3), by decide⟩), (![0,1,0,3], ⟨(0, 3), by decide⟩)]

private def flips : Finset (Link4D N) :=
  {(![0,1,3,0], 0), (![0,1,0,1], 0), (![0,1,0,3], 0)}

private def label (a : Link4D N) : ℕ :=
  if a = e then 1 else if a ∈ flips then 2 else 0

def field (a : Link4D N) : G := if label a = 2 then su2NegOne else 1

private def readLink (g : G) (n : ℕ) : G :=
  if n = 1 then g else if n = 2 then su2NegOne else 1

private lemma updated (g : G) (a : Link4D N) :
    Function.update field e g a = readLink g (label a) := by
  by_cases h : a = e
  · subst a
    simp [label, readLink]
  rw [Function.update_of_ne h]
  by_cases hf : a ∈ flips <;> simp [field, readLink, label, h, hf]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
-- The kernel computes all four link labels and the plane charge on each of six faces.
private lemma layout : ∀ i : Fin 6,
    let p := P i
    label (p.1, p.2.val.1) = ![1,0,1,2,1,2] i ∧
    label (shiftSite4D p.1 p.2.val.1, p.2.val.2) = 0 ∧
    label (shiftSite4D p.1 p.2.val.2, p.2.val.1) = ![0,1,0,1,2,1] i ∧
    label (p.1, p.2.val.2) = 0 ∧ (OffPlane p ↔ 2 ≤ i.val) := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
-- The kernel checks all pairs of the six concrete plaquettes on the side-four torus.
private lemma inj : Function.Injective P := by
  have h : ∀ i j : Fin 6, P i = P j → i = j := by decide +kernel
  exact fun i j ↦ h i j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- The membership checks reduce the four boundary links of each of the six plaquettes.
private lemma six (F : Plaquette4D N → ℝ) :
    (∑ p ∈ linkStaplePlaquettes N e, F p) = ∑ i : Fin 6, F (P i) := by
  have h : ∀ i : Fin 6, e ∈ plaqBoundary (P i) := by decide +kernel
  have hs : univ.image P ⊆ linkStaplePlaquettes N e :=
    Finset.image_subset_iff.mpr fun i _ ↦ (mem_linkStaplePlaquettes_iff e _).mpr (h i)
  have hc : univ.image P = linkStaplePlaquettes N e := by
    refine Finset.eq_of_subset_of_card_le hs ?_
    rw [card_linkStaplePlaquettes (fun _ ↦ show 2 ≤ 4 by decide), card_image_of_injective _ inj,
      card_univ, Fintype.card_fin]
  rw [← hc, sum_image inj.injOn]

private lemma trace (g : G) (i : Fin 6) :
    χ (plaquetteHolonomy4D (Function.update field e g) (P i)) =
      (if i.val < 3 then (1 : ℝ) else -1) * χ g := by
  obtain ⟨ha, hb, hc, hd, -⟩ := layout i
  have neg (v : G) : χ (v * su2NegOne⁻¹) = -χ v := by
    rw [← chi_inv_all (v * su2NegOne⁻¹), mul_inv_rev, inv_inv,
      charPlaq_negOne_mul, chi_inv_all]
  simp only [plaquetteHolonomy4D, updated, ha, hb, hc, hd]
  fin_cases i <;> norm_num [readLink, neg, charPlaq_negOne_mul, chi_inv_all]

private lemma charge_P (i : Fin 6) :
    charge (P i) = if 2 ≤ i.val then -1 else 3 := by
  obtain ⟨-, -, -, -, ho⟩ := layout i
  simp only [charge, offPlaneSet, mem_filter, mem_univ, true_and, ho]

theorem staple_vanishes (g : G) : stapleEnergy χ field e g = 0 := by
  have he : univ.filter (fun p : Plaquette4D N ↦ e ∈ plaqBoundary p) =
      linkStaplePlaquettes N e := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_linkStaplePlaquettes_iff]
  rw [stapleEnergy, he, six]
  simp_rw [trace]
  norm_num [Fin.sum_univ_succ]

theorem flat (β : ℝ) : bond β e field = fun _ ↦ 1 := by
  funext g
  change Aperanton.Measure.cond μH (wilsonBoltzmann4D χ β) e field g = 1
  simp only [cond_eq, staple_vanishes, mul_zero, Real.exp_zero, integral_const, probReal_univ,
    one_smul, div_one]

private lemma contribution (β : ℝ) (i : Fin 6) :
    impact β e field 1 (P i) = β * (if i.val < 3 then (1 : ℝ) else -1) / 2 := by
  have hz : first (fun _ ↦ 1) 1 = 0 := by
    simp only [first, one_mul, integral_chi]
  let a := if i.val < 3 then (1 : ℝ) else -1
  have mul (g : G) : χ g * (β * (a * χ g)) = β * a * (χ g ^ 2) := by ring
  rw [impact_eq, flat]
  simp only [drift, centered, hz, face, trace, one_mul, sub_zero]
  change (∫ g, χ g * (β * (a * χ g)) ∂μH) / 2 = β * a / 2
  simp_rw [mul]
  rw [integral_const_mul, integral_chi_sq, mul_one]

theorem response (β : ℝ) : starResponse β e field 1 = 4 * β := by
  rw [starResponse, six]
  simp_rw [contribution, charge_P]
  norm_num [Fin.sum_univ_succ]
  ring

theorem response_cont (β : ℝ) :
    Continuous (fun U : Link4D N → G ↦ starResponse β e U 1) :=
  star_cont (N := N) (fun _ ↦ show 2 ≤ 4 by decide) β e continuous_const

theorem derivative_field (β : ℝ) :
    HasDerivAt (fun t ↦ first (moving β e field (moveEnergy M χ β) t) 1 / 2)
      (4 * β) 0 :=
  (derivative_move_zero (M := M) (fun _ ↦ rfl) β e field 1).congr_deriv (response β)

open Filter
open Aperanton.WilsonTimeSymmetries4D (ymExpect4D_const_mul ymExpect4D_mono)

/-- A single field above the proposed moment rate rules out all sufficiently
large repetition orders, even if the field itself has probability zero. -/
theorem large_repetitions {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] (β : ℝ)
    {f : (Link4D B → G) → ℝ} (hf : Continuous f)
    (U : Link4D B → G) {c : ℝ} (hc : 0 ≤ c) (hu : c < f U ^ 2) :
    ∀ᶠ n : ℕ in atTop, c ^ n < ymExpect4D G χ β B (fun V ↦ (f V ^ n) ^ 2) := by
  obtain ⟨a, hca, ha⟩ := exists_between hu
  have ha₀ := hc.trans_lt hca
  let g (V : Link4D B → G) := max 0 (f V ^ 2 - a)
  have hg : Continuous g := continuous_const.max ((hf.pow 2).sub continuous_const)
  have hμ : (linkHaar4D G B).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
  have hm : 0 < ymExpect4D G χ β B g := by
    unfold ymExpect4D
    apply div_pos _ (wilsonPartition4D_pos G continuous_chi β B)
    have hw := continuous_wilsonBoltzmann4D G (N := B) continuous_chi β
    have h := hw.mul hg
    refine integral_pos_of_integrable_nonneg_nonzero (x := U) h
      (integrable_continuous_linkHaar4D G h) (fun V ↦ mul_nonneg
        (wilsonBoltzmann4D_pos _ _ _).le (le_max_left _ _)) ?_
    exact (mul_pos (wilsonBoltzmann4D_pos _ _ _)
      (lt_max_of_lt_right (sub_pos.mpr ha))).ne'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc ha₀.le)
    ((div_lt_one ha₀).mpr hca)
  have hp := ht.eventually (gt_mem_nhds (div_pos hm ha₀))
  filter_upwards [hp, eventually_ge_atTop 1] with n h hn
  have hs : c ^ n < a ^ (n - 1) * ymExpect4D G χ β B g := by
    change (c / a) ^ n < _ at h
    rw [div_pow, div_lt_div_iff₀ (pow_pos ha₀ _) ha₀] at h
    rw [show a ^ n = a ^ (n - 1) * a by rw [← pow_succ, Nat.sub_add_cancel hn],
      ← mul_assoc, mul_comm (ymExpect4D _ _ _ _ _)] at h
    exact lt_of_mul_lt_mul_right h ha₀.le
  refine hs.trans_le ?_
  rw [← ymExpect4D_const_mul]
  refine ymExpect4D_mono G continuous_chi β B (continuous_const.mul hg)
    ((hf.pow n).pow 2) fun V ↦ ?_
  rw [← pow_mul, Nat.mul_comm n, pow_mul]
  by_cases hv : f V ^ 2 ≤ a
  · simp only [g, max_eq_left (sub_nonpos.mpr hv), mul_zero]
    positivity
  · have hv' := le_of_not_ge hv
    exact (mul_le_mul (pow_le_pow_left₀ ha₀.le hv' (n - 1))
      (max_le (sq_nonneg _) (sub_le_self _ ha₀.le)) (le_max_left _ _)
      (by positivity)).trans_eq (by rw [← pow_succ, Nat.sub_add_cancel hn])

/-- There is no rate strictly below 16β² valid at every repetition order
at fixed β, even with the closing field constantly one. -/
theorem failure_at_fixed_coupling (β : ℝ) {c : ℝ} (hc : 0 ≤ c) (hb : c < 16 * β ^ 2) :
    ∀ᶠ n : ℕ in atTop, c ^ n < ymExpect4D G χ β N (fun U ↦
      (∏ _i : Fin n, deriv (fun t ↦ first (moving β e U (moveEnergy M χ β) t) 1 / 2) 0) ^ 2) := by
  have hh : c < starResponse β e field 1 ^ 2 := by rw [response]; linarith
  simp only [prod_const, card_univ, Fintype.card_fin]
  simp_rw [fun U ↦ (derivative_move_zero (M := M) (N := N) (fun _ ↦ rfl) β e U 1).deriv]
  exact large_repetitions β (response_cont β) field hc hh

open Aperanton.WilsonTiltedResponse (weightedDerivative)
open Aperanton.WilsonPropagation (tilted)

/-- At fixed coupling and a positive rate c below the witnessed square,
the ratio to c^n diverges. The weight on a visit is exactly one here. -/
theorem divergence_at_fixed_coupling (β : ℝ) {c : ℝ}
    (hc : 0 < c) (hb : c < 16 * β ^ 2) :
    Tendsto (fun n : ℕ ↦ Aperanton.Measure.gibbs μH
      (tilted χ β (moveEnergy M χ β) 0) (fun U ↦
        (∏ _i : Fin n, weightedDerivative M β 0 e U 1) ^ 2) / c ^ n) atTop atTop := by
  obtain ⟨r, hcr, hr⟩ := exists_between hb
  have h := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hc).mpr hcr)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [failure_at_fixed_coupling β (hc.trans hcr).le hr] with n hn
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (pow_pos hc n).le
  have ht : (tilted χ β (moveEnergy M (Nf := N) χ β) 0) = wilsonBoltzmann4D χ β := by
    funext U
    simp [tilted]
  rw [ht]
  simp only [weightedDerivative, sub_zero, one_pow, one_mul]
  exact hn.le

end Aperanton.WilsonRepetition
