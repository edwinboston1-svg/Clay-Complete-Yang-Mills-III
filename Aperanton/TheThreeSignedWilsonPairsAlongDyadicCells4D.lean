/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D
import Aperanton.OneJointCapForAllLaterWilsonBallAndAnnulusPredictions4D

/-!
# One angular comparison for the three signed Wilson pairs

The time-like cone enters at the initial rung only. Keep the radial
normalization independent of the auxiliary length used for the chart.
-/

namespace Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D

open Filter Topology
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.WeitzenbockLatticeGreenTent4D (SiteZ4 infNormZ4)
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.TwoPointClauseOfSU2FromTheCarryOfItsTwoPointFunctionBeyondTheScaleOfTheLattice4D
  (cellGap idxSite_one_eq)
open Aperanton.LawsOfThePseudoscalarFieldAndOfAStressComponent4D
open Aperanton.SignedWilsonRowsAndMasks4D
open Aperanton.SummableSignedWilsonRowErrorsOnThePowerWindow4D
open Aperanton.EveryMaskOfTheTwoLoopWilsonPowerWindow4D
open scoped Real
open Aperanton.DyadicCellAnglesOfSignedWilsonPairs4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D (pseudoPair stressPair PairCarry)
open Aperanton.ClayCompleteJaffeWittenTarget4D (oneLoopBetaSlope4D)
open Aperanton.SignedWilsonMasksOnTheTwoLoopSchedule4D (schedule_step)
open Aperanton.SignedWilsonPairsAcrossAGrowingNumberOfRungs4D
open Aperanton.FourKindTowerDifferencePairCarryOfSU2
  (su2_curvDiff_mean_zero diffPair DiffPairCarry)
open Aperanton.CompactSimpleGaugeData4D (FaithfulGaugeCarrier)
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D (su2_carrier_faithful)
open Aperanton.EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D
  (su2_carrier_wilsonPlaq)
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.WeightedAngularLawsForThreeSignedWilsonPairs4D

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful

/-- The extra case, none, is the single-corner difference, with no clover averaging. -/
def field {M : ℕ} [NeZero M] (o : Option Channel) (z : Site4D (cube4 M)) :
    (Link4D (cube4 M) → G₂) → ℝ :=
  match o with
  | some c => mark c z
  | none => ivfsWeylCurvDiff su2FundRep z

def signedPair {M : ℕ} [NeZero M] (o : Option Channel) (β : ℝ)
    (z : Site4D (cube4 M)) (x : SiteZ4) : ℝ :=
  -(β^2 * ymExpect4D G₂ χ β (cube4 M) (fun U ↦ field o z U * field o (atSite z x) U))

theorem signedPair_eq {M : ℕ} [NeZero M] (o : Option Channel) (β : ℝ)
    (z : Site4D (cube4 M)) (x : SiteZ4) :
    signedPair o β z x = -(β^2 * wCov χ β (cube4 M) (field o z) (field o (atSite z x))) := by
  cases o with
  | some c => exact signal_eq c β z x
  | none =>
    simp only [signedPair,field,wCov,su2_curvDiff_mean_zero su2IsCompactConnectedSimpleLieGroup
      F₂ rfl (su2_carrier_wilsonPlaq su2_carrier_faithful) β z,zero_mul,sub_zero]

def sector : Option Channel → SiteZ4 → Prop
  | some o => cone o
  | none => cone .stress

def angular (o : Option Channel) (y : SiteZ4) : ℝ :=
  match o with
  | some c => angle c y
  | none => -diffLimit y

def shape (o : Option Channel) (v : Fin 4 → ℝ) : ℝ :=
  match o with
  | some c => profile c v
  | none => -(3 * (256 * (v 0 ^ 2 * v 3 ^ 2 + v 1 ^ 2 * v 2 ^ 2) -
    32 * ((v 0 ^ 2 + v 3 ^ 2) ^ 2 + (v 1 ^ 2 + v 2 ^ 2) ^ 2)) /
      (π ^ 4 * quad v ^ 2)) / quad v ^ 4

def floorSize : Option Channel → ℝ
  | some c => base c
  | none => (102 / π ^ 4) / (4 * (1024:ℝ)^4)

theorem floorSize_pos (o : Option Channel) : 0 < floorSize o := by
  cases o with
  | some c => exact base_pos c
  | none => unfold floorSize; positivity

theorem shape_lip (o : Option Channel) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ v ∈ region, ∀ u ∈ region, |shape o v - shape o u| ≤ K * dist v u := by
  cases o
  case some c => exact profile_lip c
  have hq : ContDiff ℝ 1 quad := by
    unfold quad
    simp only [Fin.sum_univ_four]
    fun_prop
  have hc : IsCompact region := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hq.continuous)
  have h : LocallyLipschitzOn region (shape none) := by
    intro v hv
    have hp : 0 < quad v := lt_of_lt_of_le zero_lt_one hv.2
    have hd : ContDiffAt ℝ 1 (shape none) v := by
      unfold shape
      fun_prop (disch := positivity)
    obtain ⟨K,s,hs,hK⟩ := hd.exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hK⟩
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith_of_compact hc
  refine ⟨K,K.coe_nonneg,fun v hv u hu ↦ ?_⟩
  simpa only [Real.dist_eq] using hK.dist_le_mul v hv u hu

set_option maxHeartbeats 900000 in
-- Match the homogeneous rational angular functions at an integer displacement.
theorem shape_eq (o : Option Channel) {r : ℕ} {y : SiteZ4} (hr : 0 < r) (hy : 0 < normSq y) :
    shape o (unitGap r y) = angular o y * ((r:ℝ)^8 / normSq y ^ 4) := by
  cases o with
  | some c => exact profile_eq c hr hy
  | none =>
    simp only [shape, quad_unit, angular, diffLimit, unitGap]
    field_simp

theorem shape_lower (o : Option Channel) {r : ℕ} {y : SiteZ4} (hr : 0 < r)
    (hl : r ≤ infNormZ4 y) (hu : infNormZ4 y ≤ 16 * r) (h : sector o y) :
    2 * floorSize o ≤ shape o (unitGap r y) := by
  cases o
  case some c => exact profile_lower c hr hl hu h
  have hy : (r:ℝ)^2 ≤ normSq y :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (r:ℝ) ≤ infNormZ4 y) 2).trans
      (sq_infNorm_le_normSq y)
  have hp : 0 < normSq y := lt_of_lt_of_le (by positivity) hy
  have ha : (102 / π^4)/2 ≤ angular none y := by
    change (102 / π^4)/2 ≤ -diffLimit y
    linarith only [diffLimit_cone hp h,show (102:ℝ)/π^4/2 = -(-51/π^4) by ring]
  have hq : normSq y ≤ 1024 * (r:ℝ)^2 := by
    have h₁ : (infNormZ4 y:ℝ) ≤ 16*(r:ℝ) := by exact_mod_cast hu
    nlinarith only [normSq_le y, pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2]
  have hv : 1/(1024:ℝ)^4 ≤ (r:ℝ)^8 / normSq y ^ 4 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le hq 4]
  rw [shape_eq none hr hp]
  exact le_trans (by unfold floorSize; linarith)
    (mul_le_mul ha hv (by norm_num) (le_trans (by positivity) ha))

set_option maxHeartbeats 850000 in
-- Pass from the angular limit at the actual cell norm to the dyadic radius.
/-- Uniform at every starting site. The cone is only needed for the initial lower bound. -/
theorem shape_price (o : Option Channel) :
    ∃ T : ℕ, ∀ {N r t : ℕ} [NeZero N] {β : ℝ}, Even N → 0 < r → T ≤ r → r ≤ t →
      16*t^18 ≤ N → (t:ℝ)^126 ≤ β →
      ∀ (z : Site4D (cube4 N)) (y : SiteZ4), t ≤ infNormZ4 y → infNormZ4 y + 1 ≤ 8*t →
      |(r:ℝ)^8 * signedPair o β z y - shape o (unitGap r y)| ≤ decay r := by
  obtain ⟨T,hT⟩ := pseudo_law zero_lt_one
  obtain ⟨R,hR⟩ := stress_law zero_lt_one
  obtain ⟨W,hW⟩ := difference_law zero_lt_one
  refine ⟨max (max T R) W,?_⟩
  rintro N r t _ β ⟨l,hl⟩ hr ht hrt hM hβ z y h₁ h₃
  have ht' : 0 < t := hr.trans_le hrt
  have he : N = 2*l := hl.trans (two_mul l).symm
  have hl' : 2 ≤ l := by
    have h : 0 < t^18 := by positivity
    omega
  have H : |normSq y ^ 4 * signedPair o β z y - angular o y| ≤ decay t := by
    unfold decay
    rw [le_div_iff₀ (by positivity), mul_comm, signedPair_eq, ← abs_neg]
    rcases o with _ | (_ | _)
    · have h := hW he hl' (by omega : W ≤ t) hM hβ z (x := y) h₁ h₃
      simp only [field,angular]
      convert h using 3
      ring
    · have h := hT he hl' (by omega : T ≤ t) hM hβ z (x := y) h₁ h₃
      simp only [field,mark,angular,angle,coeff]
      convert h using 3
      ring
    · have h := hR he hl' (by omega : R ≤ t) hM hβ z (x := y) h₁ h₃
      simp only [field,mark,angular,angle]
      convert h using 3
      ring
  have hq := (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (hrt.trans h₁) : (r:ℝ) ≤ infNormZ4 y)
    2).trans (sq_infNorm_le_normSq y)
  have hp : 0 < normSq y := lt_of_lt_of_le (by positivity) hq
  have h₄ : (r:ℝ)^8 / normSq y ^ 4 ≤ 1 := by
    rw [div_le_one (by positivity), show (r:ℝ)^8 = ((r:ℝ)^2)^4 by ring]
    exact pow_le_pow_left₀ (by positivity) hq 4
  rw [shape_eq o hr hp, show (r:ℝ)^8 * signedPair o β z y - angular o y * ((r:ℝ)^8 / normSq y ^ 4) =
    (normSq y ^ 4 * signedPair o β z y - angular o y) * ((r:ℝ)^8 / normSq y ^ 4) by field_simp,
    abs_mul, abs_of_nonneg (show 0 ≤ (r:ℝ)^8 / normSq y ^ 4 by positivity)]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₄).trans (H.trans (decay_anti hr hrt))

end
end Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D
