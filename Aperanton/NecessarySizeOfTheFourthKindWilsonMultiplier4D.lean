/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D

/-!
# A necessary size of the fourth-kind multiplier

Use the actual coincident Wilson estimate and Cauchy-Schwarz only
for an upper bound excluding excessively small multipliers. This is
independent of the signed lower comparison for the other channels.
-/

namespace Aperanton.NecessarySizeOfTheFourthKindWilsonMultiplier4D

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

open Aperanton.TheThreeSignedWilsonPairsAlongDyadicCells4D
open Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D
open Aperanton.FiniteHaarPriceForSignedWilsonPairs4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.ClayCompleteJaffeWittenTarget4D (orientedPlaqHolonomy4D)

open Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D
open Filter MeasureTheory
open Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.FloorsOfTheReflectedPairsOfSU2FromACarry4D
  (axisBump OnSupport cellGap_axis axisBump_support)

open Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D
open Aperanton.PhysicalFloorsFromOneSmearedWilsonComparison4D
  (persistent remaining remaining_iff initial)
open Aperanton.FourKindTowerDifferencePairCarryOfSU2 (su2_curvDiff_floor_of_carry)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D (atSite_zero)
open Aperanton.TowerWithFourKindsOfCurvatureRows4D (fourKindGrowth)
open Aperanton.AlignedRows4D (twoLoopSpacing_le_first)
open Aperanton.ThreeWilsonPairsAtCouplingPower126InOneChart4D (short_difference)
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D (ymExpect4D_cauchy_schwarz_sq)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D (bilPairCost)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

local notation "L₂" => su2IsCompactConnectedSimpleLieGroup
local notation "F₂" =>
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful
local notation "W" => ivfsWeylCurvDiff su2FundRep
local notation "c₀" => (fun _ : Fin 4 ↦ false)

def localCost :=
  1 + |cornerWordKernel c₀ c₀ diffWord diffWord 0| + |16 * bilPairCost 1 6 1|

theorem cost_pos : 0 < localCost := by
  unfold localCost
  positivity

variable {N l : ℕ} [NeZero N] {b : ℝ}

theorem local_variance (he : N = 2 * l) (hn : 16 * 2 ^ 18 ≤ N) (hb : (2 : ℝ) ^ 126 ≤ b)
    (z : Site4D (cube4 N)) :
    |b^2 * ymExpect4D G₂ χ b (cube4 N) (fun U ↦ (W z U)^2)| ≤ localCost := by
  have hx : infNormZ4 0 + 1 ≤ 8*2 := by simp [infNormZ4]
  have h := short_difference he (by omega) (le_refl 2) hn (by simpa using hb) z hx
  rw [atSite_zero,wCov,su2_curvDiff_mean_zero L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) b z,zero_mul,sub_zero] at h
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
  let v := b^2 * ymExpect4D G₂ χ b (cube4 N) (fun U ↦ W z U * W z U)
  let k := cornerWordKernel c₀ c₀ diffWord diffWord 0
  change 512 * |v-k| ≤ _ at h
  have h₁ := abs_le.mp (show |v-k| ≤ |16*bilPairCost 1 6 1| by
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 512)).trans
      (h.trans (le_abs_self _)))
  simp only [sq (W z _)]
  change |v| ≤ 1 + |k| + |16*bilPairCost 1 6 1|
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,le_abs_self k,neg_le_abs k]

theorem uniform_pair (he : N = 2 * l) (hn : 16 * 2 ^ 18 ≤ N) (hb : (2 : ℝ) ^ 126 ≤ b)
    (y z : Site4D (cube4 N)) :
    |b^2 * ymExpect4D G₂ χ b (cube4 N) (fun U ↦ W y U * W z U)| ≤ localCost := by
  have h := ymExpect4D_cauchy_schwarz_sq (continuous_charPlaq G₂ su2FundRep)
    b (continuous_diff y) (continuous_diff z)
  have h₁ := mul_le_mul (local_variance he hn hb y) (local_variance he hn hb z)
    (abs_nonneg _) cost_pos.le
  rw [← abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h (sq_nonneg (b^2))
  rw [← mul_pow] at h₂
  have h₃ := (le_abs_self _).trans h₁
  rw [← sq localCost] at h₃
  rw [← sq_le_sq₀ (abs_nonneg _) cost_pos.le,sq_abs]
  exact h₂.trans (by linarith only [h₃])

variable {M : ℕ} [NeZero M] {ℓ : ℝ} {K : ℕ → ℕ} {β ζ : ℕ → ℝ}

def strength (ℓ : ℝ) (M : ℕ) [NeZero M] (β ζ : ℕ → ℝ) (m : ℕ) :=
  ζ m * (twoLoopSpacing ℓ M m)⁻¹^4 / β m

theorem uniform_physical (hβ : Tendsto β atTop atTop) (ζ : ℕ → ℝ)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) :
    ∀ᶠ m in atTop, ∀ x, |diffPair ζ ℓ M K β m x| ≤ strength ℓ M β ζ m ^ 2 * localCost := by
  filter_upwards [hβ.eventually_ge_atTop ((2:ℝ)^126),eventually_ge_atTop (16*2^18:ℕ)]
    with m hb hm x
  obtain ⟨l,hl⟩ := twoLoopTorusSide_even M K m
  have hm' : m ≤ twoLoopTorusSide M K m := by
    unfold twoLoopTorusSide dyadicConfBase
    exact Nat.lt_two_pow_self.le.trans
      ((Nat.le_mul_of_pos_right _ (NeZero.pos M)).trans
        ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have hp : 0 < β m := lt_of_lt_of_le (by norm_num) hb
  have he : twoLoopTorusSide M K m = 2*l := hl.trans (two_mul _).symm
  let a := twoLoopSpacing ℓ M m
  have h := uniform_pair he (hm.trans hm') hb (idxSite _ (cellIdx a 2 x 0))
    (idxSite _ (cellIdx a 2 x 1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have e : (ζ m)^2 * a⁻¹^8 = strength ℓ M β ζ m ^ 2 * (β m)^2 := by
    unfold strength a
    field_simp
  unfold diffPair
  rw [e,mul_assoc,abs_mul,abs_of_nonneg (sq_nonneg _)]

theorem mean_bounds (B : TimePositiveSchwartz4D) (ζ : ℕ → ℝ)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (β : ℕ → ℝ) (m : ℕ) {c : ℝ} :
    (∀ x, OnSupport B x → c ≤ -diffPair ζ ℓ M K β m x) →
      c * total B ≤ smear B (diffPair ζ ℓ M K β) m := by
  intro h
  let a := twoLoopSpacing ℓ M m
  let F := term (N := twoLoopTorusSide M K m) none (ζ m ^ 2 * a⁻¹^8) (β m)
  have he : ∀ x, F (cells (twoLoopTorusSide M K m) a x) = -diffPair ζ ℓ M K β m x :=
    fun _ ↦ rfl
  have H := average_mono B a F (c := c) (fun x hx ↦ (h x hx).trans_eq (he x).symm)
  rw [OneFixedSmearingOfTheThreeWilsonContractions4D.average_eq] at H
  exact H

theorem necessary_size (hβ : Tendsto β atTop atTop) (B : TimePositiveSchwartz4D)
    (h : persistent B (diffPair ζ ℓ M K β)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ strength ℓ M β ζ m ^ 2 := by
  obtain ⟨c,hc,hc'⟩ := h
  have ht := total_pos B
  have hp := cost_pos
  refine ⟨c / (localCost * total B),by positivity,?_⟩
  filter_upwards [hc',uniform_physical hβ ζ ℓ M K] with m hm hu
  let a := twoLoopSpacing ℓ M m
  let F := term (N := twoLoopTorusSide M K m) none (ζ m ^ 2 * a⁻¹^8) (β m)
  have H := average_mono B a (fun y ↦ -F y)
    (c := -(strength ℓ M β ζ m ^ 2 * localCost)) (fun x _ ↦ by
      change _ ≤ - -diffPair ζ ℓ M K β m x
      rw [neg_neg]
      exact (abs_le.mp (hu x)).1)
  rw [OneFixedSmearingOfTheThreeWilsonContractions4D.average_eq] at H
  simp only [neg_mul,integral_neg] at H
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  exact hm.trans (le_of_neg_le_neg H)

theorem carry_requires_size (hℓ : 0 < ℓ) (hβ : Tendsto β atTop atTop)
    (hz : ∀ m, 0 < ζ m) {θ : ℝ} (hθ : 0 < θ) (h : DiffPairCarry θ ζ ℓ M K β) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ strength ℓ M β ζ m ^ 2 := by
  obtain ⟨B,c,hc,hc'⟩ := su2_curvDiff_floor_of_carry L₂ F₂ rfl
    (su2_carrier_wilsonPlaq su2_carrier_faithful) hℓ M K β ζ hz hθ h
  exact necessary_size hβ B ⟨c * total B,mul_pos hc (total_pos B),
    hc'.mono fun m hm ↦ mean_bounds B ζ ℓ M K β m hm⟩

/-- This multiplier is positive and has the stipulated polynomial upper
growth with the three other mixings set to zero. It kills the difference
pair in the real Wilson law, even before smearing. -/
theorem fourth_power_obstruction (hℓ : 0 < ℓ) (hβ : Tendsto β atTop atTop)
    (M : ℕ) [NeZero M] (K : ℕ → ℕ) :
    let z := fun m ↦ twoLoopSpacing ℓ M m ^ 4
    (∀ m, 0 < z m) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ m, fourKindGrowth (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) z m ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ x, |diffPair z ℓ M K β m x| < ε) ∧
    (∀ θ : ℝ, 0 < θ → ¬DiffPairCarry θ z ℓ M K β) ∧
    (∀ B, ¬persistent B (diffPair z ℓ M K β)) := by
  intro z
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1
  have hz (m : ℕ) : 0 < z m := pow_pos (ha m) 4
  have ht : Tendsto (fun m ↦ strength ℓ M β z m ^ 2) atTop (𝓝 0) := by
    have he (m : ℕ) : strength ℓ M β z m = (β m)⁻¹ := by
      unfold strength z
      rw [inv_pow,mul_inv_cancel₀ (pow_pos (ha m) 4).ne',one_div]
    simp_rw [he]
    simpa using (hβ.inv_tendsto_atTop.pow 2)
  have hn : ¬∃ d : ℝ, 0 < d ∧ ∀ᶠ m in atTop, d ≤ strength ℓ M β z m ^ 2 := by
    rintro ⟨d,hd,hh⟩
    obtain ⟨m,hl,hu⟩ := (hh.and (ht.eventually (gt_mem_nhds hd))).exists
    exact (not_lt_of_ge hl) hu
  refine ⟨hz,⟨1+twoLoopSpacing ℓ M 0 ^ 4,by positivity,?_⟩,?_,?_,?_⟩
  · intro m
    simpa [fourKindGrowth,z] using add_le_add_right
      (pow_le_pow_left₀ (ha m).le (twoLoopSpacing_le_first hℓ M m) 4) (1:ℝ)
  · intro ε hε
    have hlim := ht.mul_const localCost
    rw [zero_mul] at hlim
    filter_upwards [uniform_physical hβ z ℓ M K,hlim.eventually (gt_mem_nhds hε)]
      with m h h' x
    exact (h x).trans_lt h'
  · exact fun θ hθ h ↦ hn (carry_requires_size hℓ hβ hz hθ h)
  · exact fun B h ↦ hn (necessary_size hβ B h)

end
end Aperanton.NecessarySizeOfTheFourthKindWilsonMultiplier4D
