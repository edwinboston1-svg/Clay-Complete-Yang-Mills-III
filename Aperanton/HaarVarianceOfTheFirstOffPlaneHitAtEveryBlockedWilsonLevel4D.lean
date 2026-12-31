/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D
import Aperanton.SignedPropagationOfTheWilsonMoveThroughTheTiltAndTwoSeparatedSeams4D
import Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
import Aperanton.TraceOfOneStepOfTheLayerOfSU2SplitIntoTheSpinOneHalfPartAndThePartWithASpinFromOne4D

/-!
# The initial link contribution at the moved end for every blocked interaction

For any continuous potential on SU(2), the two slots of the move hit reduce
to the six incident faces. At a link with two odd transverse coordinates
the face covariance matrix is exactly diagonal under the moved weight.
Each diagonal entry is the variance of the single-plaquette potential
under Haar. The value is independent of the box and applies also to the
nonlinear log convolutions. Later hits use a propagated first observable.
-/
set_option autoImplicit false
noncomputable section
namespace Aperanton.WilsonBlockedHit
open MeasureTheory Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D (mem_linkStaplePlaquettes_iff)
open Aperanton.WilsonTraceDerivative (charge)
open Aperanton.WilsonPropagation (hit hit_move tilted)
open Aperanton.OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveEnergy continuous_moveEnergy continuous_coarsePlaneSum)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (coarsePlaneSum)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelFun continuous_levelFun levelSet levelSet_succ)
open Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
  (integral_plaquetteHolonomy4D_update)
open Aperanton.OneStep4D (NoFeel)

local notation "G" => SU2Group
local notation "μH" => probHaar SU2Group
local notation "χ" => charPlaq SU2Group su2FundRep

open Aperanton.WilsonTiltEndpoint (incident_off)
open private sides from
  Aperanton.FailureOfUnweightedWilsonMoveContractionAtTheOffPlaneEndpointOfSU24D

variable {M N : Fin 4 → ℕ} [∀ i, NeZero (M i)] [∀ i, NeZero (N i)]
local notation "X" => (Link4D N → G)
local notation "μX" => linkHaar4D G N

def spread (F : G → ℝ) := ∫ g, (F g - ∫ z, F z ∂μH) ^ 2 ∂μH

private lemma diagonal (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    {W : X → ℝ} (hw : Continuous W) (hw₀ : 0 < ∫ U : X, W U ∂μX)
    (hpw : ∀ U, 0 < W U) (hfree : ∀ l, TwoOddLink l → NoFeel l W)
    {F : G → ℝ} (hf : Continuous F) {p q : Plaquette4D N}
    (hp : p ∈ linkStaplePlaquettes N e) (hq : q ∈ linkStaplePlaquettes N e) :
    hit μH W e (fun U ↦ F (plaquetteHolonomy4D U p)) (fun U ↦ F (plaquetteHolonomy4D U q)) =
      if p = q then spread F else 0 := by
  let A := fun g ↦ F g - ∫ z, F z ∂μH
  have ha : Continuous A := hf.sub continuous_const
  have hz : (∫ g, A g ∂μH) = 0 := by
    unfold A
    rw [integral_sub (integrable_haar hf) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hc (U : X) (g : G) : Aperanton.Measure.cond μH W e U g = 1 := by
    have hw' (y : G) : W (Function.update U e y) = W U := by
      rw [update_eq_linkMul, hfree e he]
    simp only [Aperanton.Measure.cond, Aperanton.Measure.zsite, hw', integral_const,
      probReal_univ, one_smul, div_self (hpw U).ne']
  have hv {r : Plaquette4D N} (hr : r ∈ linkStaplePlaquettes N e) (U : X) :
      Aperanton.Measure.condExp μH W e (fun V ↦ F (plaquetteHolonomy4D V r)) U =
        ∫ g, F g ∂μH := by
    simp only [Aperanton.Measure.condExp, hc, one_mul]
    exact integral_plaquetteHolonomy4D_update G (fun i ↦ by have := sides hn i; omega) F r
      ((mem_linkStaplePlaquettes_iff e r).mp hr) U
  unfold hit
  simp_rw [hv hp, hv hq]
  change (∫ U : X, W U * (A (plaquetteHolonomy4D U p) * A (plaquetteHolonomy4D U q)) ∂μX) /
    (∫ U : X, W U ∂μX) = _
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl]
    have hi := integral_hol_mul_of_offPlane hn (f := fun g ↦ A g ^ 2) (ha.pow 2)
      hw hfree (incident_off hn he hp)
    simp_rw [mul_comm (W _), ← sq]
    exact (congrArg (· / (∫ U, W U ∂μX)) hi).trans (mul_div_cancel_right₀ _ hw₀.ne')
  · rw [ite_eq_right h]
    have hi := integral_hol_mul_hol_mul_of_offPlane hn ha ha hw hfree
      (incident_off hn he hp) (incident_off hn he hq) h
    simp_rw [mul_comm (W _), mul_assoc]
    rw [hi, hz, zero_mul, zero_div]

private lemma flip_hit (W : X → ℝ) (e : Link4D N) (f g : X → ℝ) :
    hit μH W e f g = hit μH W e g f := by
  unfold hit
  exact congrArg (Aperanton.Measure.gibbs μH W) (funext fun _ ↦ mul_comm _ _)

theorem initial_hit (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    {s : G → ℝ} (hs : Continuous s) (b : ℝ) :
    hit μH (tilted s b (moveEnergy M s b) 1) e (moveEnergy M s b) (moveEnergy M s b) =
      6 * spread (fun g ↦ b * s g) := by
  let H : X → ℝ := moveEnergy M s b
  let W : X → ℝ := tilted s b H 1
  let F := fun g ↦ b * s g
  let f := fun (p : Plaquette4D N) (U : X) ↦ F (plaquetteHolonomy4D U p)
  have hw (U : X) : W U = Real.exp (4 * b * coarsePlaneSum M s U) := by
    unfold W tilted H
    rw [Aperanton.Klitys.wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, moveEnergy]
    congr 1
    ring
  have hpw (U : X) : 0 < W U := by rw [hw]; exact Real.exp_pos _
  have hwc : Continuous W := by
    rw [funext hw]
    exact (continuous_const.mul (continuous_coarsePlaneSum hs)).rexp
  have hw₀ : 0 < ∫ U, W U ∂μX := by
    rw [funext hw]
    exact integral_exp_pos (integrable_continuous_linkHaar4D G
      ((continuous_const.mul (continuous_coarsePlaneSum hs)).rexp))
  have hfree (l : Link4D N) (hl : TwoOddLink l) : NoFeel l W := by
    intro c U
    rw [hw, hw, coarsePlaneSum_linkMul_of_twoOdd hn s hl]
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hwc.continuousOn
  obtain ⟨w, _, hw'⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hwc.continuousOn
  have hW : Aperanton.Measure.Weight W (W v) (W w) :=
    ⟨hwc.measurable, hpw v, fun U ↦ hv (Set.mem_univ U), fun U ↦ hw' (Set.mem_univ U)⟩
  have obs {g : X → ℝ} (hg : Continuous g) : ∃ K, Aperanton.Measure.Obs g K := by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.abs.continuousOn
    exact ⟨_, hg.measurable, fun U ↦ ha (Set.mem_univ U)⟩
  obtain ⟨_, hH⟩ := obs (show Continuous H from continuous_moveEnergy hs b)
  have hf : Continuous F := continuous_const.mul hs
  have hr (p : Plaquette4D N) (hp : p ∈ linkStaplePlaquettes N e) :
      charge p * hit μH W e H (f p) = spread F := by
    obtain ⟨_, ho⟩ := obs (show Continuous (f p) from hf.comp (continuous_plaquetteHolonomy4D G p))
    have hm : p ∈ offPlaneSet N := mem_filter.mpr ⟨mem_univ _, incident_off hn he hp⟩
    rw [flip_hit]
    unfold H
    rw [hit_move hW hn hs b e ho, Finset.sum_eq_single_of_mem p hp]
    · have hd : hit μH W e (f p) (f p) = spread F :=
        (diagonal hn he hwc hw₀ hpw hfree hf hp hp).trans (ite_eq_left rfl)
      change charge p * (charge p * hit μH W e (f p) (f p)) = spread F
      rw [hd, charge, ite_eq_left hm]
      ring
    · intro q hq hne
      have hz : hit μH W e (f p) (f q) = 0 :=
        (diagonal hn he hwc hw₀ hpw hfree hf hp hq).trans (ite_eq_right hne.symm)
      exact (congrArg (charge q * ·) hz).trans (mul_zero _)
  rw [hit_move hW hn hs b e hH]
  change (∑ p ∈ linkStaplePlaquettes N e, charge p * hit μH W e H (f p)) = 6 * spread F
  rw [Finset.sum_congr rfl hr, Finset.sum_const, nsmul_eq_mul,
    card_linkStaplePlaquettes (sides hn)]
  norm_num

theorem blocked_hit (hn : ∀ i, N i = 2 * M i) {e : Link4D N} (he : TwoOddLink e)
    (β : ℝ) (k : ℕ) :
    let s := levelFun χ β (k + 1)
    let b := levelSet β (k + 1)
    hit μH (tilted s b (moveEnergy M s b) 1) e (moveEnergy M s b) (moveEnergy M s b) =
      6 * spread s := by
  dsimp only
  simpa only [levelSet_succ, one_mul] using
    initial_hit hn he (continuous_levelFun continuous_chi β (k + 1)) (levelSet β (k + 1))

end Aperanton.WilsonBlockedHit
