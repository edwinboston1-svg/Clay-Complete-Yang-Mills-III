/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.WilsonPairRetentionAtEveryCoveredEndpoint4D

/-!
# Finite signed Wilson tests with a polynomial partition on each torus

The comparison uses the full Wilson expectation and a separately normalized
finite polynomial density. A common absolute precision across the two tori
charges three endpoint errors regardless of the length of the path.
-/

namespace Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D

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

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

variable {N : ℕ} [NeZero N]
local notation "S" => Site4D (cube4 N)
local notation "Ω" => (Link4D (cube4 N) → G₂)

theorem field_bound (o : Option Channel) (z : S) (U : Ω) : |field o z U| ≤ 16 := by
  cases o with
  | some c => exact (mark_bound c z U).trans (by norm_num)
  | none =>
    have h₀ : χ 1 = 2 := by
      unfold charPlaq ContUnitaryRep.char su2FundRep
      simp [Matrix.trace, Matrix.diag]
    have hc : ∀ g, |χ g| ≤ χ 1 := by
      intro g
      rw [h₀]
      simpa using abs_charPlaq_le_dim G₂ su2FundRep g
    have h (g h : G₂) : |2 * curvBilinear χ g h| ≤ 8 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h' := abs_curvBilinear_le χ hc g h
      rw [h₀] at h'
      linarith
    rw [field,diff_eq]
    exact (abs_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans (by norm_num))

theorem field_cont (o : Option Channel) (z : S) : Continuous (field o z) := by
  cases o with
  | some c => exact mark_cont c z
  | none => exact continuous_diff z

def productField (o : Option Channel) (z : S) (y : SiteZ4) (U : Ω) : ℝ :=
  field o z U * field o (atSite z y) U

theorem product_bound (o : Option Channel) (z : S) (y : SiteZ4) (U : Ω) :
    |productField o z y U| ≤ 256 := by
  rw [productField,abs_mul]
  exact (mul_le_mul (field_bound o _ _) (field_bound o _ _) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem expect_bound {F : Ω → ℝ} (hf : ∀ U, |F U| ≤ 256) (β : ℝ) :
    |ymExpect4D G₂ χ β (cube4 N) F| ≤ 256 := by
  have hc := continuous_charPlaq G₂ su2FundRep
  exact (Aperanton.Peristrophe.abs_ymExpect4D_le hc β F (H := fun _ ↦ 256)
    continuous_const hf).trans_eq
    (Aperanton.Peristrophe.ymExpect4D_const hc β 256)

/-- The first threshold pays for the cut partition. The second prices
the scaled numerator together with motion of the denominator. -/
def order (N : ℕ) [NeZero N] (β A E : ℝ) :=
  ⌈max (8*Real.exp 1*β)
    (Real.log (max (2*(faces N:ℝ)) (1024*A*(faces N:ℝ)/E)) / Real.log 2)⌉₊

theorem order_spec {A E β : ℝ} (hE : 0 < E) (N : ℕ) [NeZero N] :
    let D := order N β A E
    let d := (faces N:ℝ) * (1/2:ℝ)^D
    8*Real.exp 1*β ≤ D ∧ d ≤ 1/2 ∧ 1024*A*d ≤ E := by
  intro D d
  let x := max (2*(faces N:ℝ)) (1024*A*(faces N:ℝ)/E)
  have h₀ : max (8*Real.exp 1*β) (Real.log x / Real.log 2) ≤ (D:ℝ) := Nat.le_ceil _
  have h₁ := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp ((le_max_right _ _).trans h₀)
  have h₂ : x ≤ (2:ℝ)^D := by
    by_cases h : 0 < x
    · rw [← Real.exp_log h]
      simpa only [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] using
        Real.exp_le_exp.mpr h₁
    · exact le_trans (le_of_not_gt h) (by positivity)
  have h₃ := (le_max_left _ _).trans h₂
  have h₄ := (div_le_iff₀ hE).mp ((le_max_right _ _).trans h₂)
  refine ⟨(le_max_left _ _).trans h₀,?_,?_⟩
  · unfold d
    rw [div_pow,one_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₃]
  · unfold d
    rw [div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₄]

theorem normalize {x y z d : ℝ} (hx : |x| ≤ 256) (hy : |x - y| ≤ 256 * d)
    (hz : |1 - z| ≤ d) (hd : d ≤ 1 / 2) :
    0 < z ∧ |x-y/z| ≤ 1024*d := by
  have h : 1/2 ≤ z := by linarith only [(abs_le.mp hz).2,hd]
  have hp : 0 < z := lt_of_lt_of_le (by norm_num) h
  have hn := (abs_nonneg _).trans hz
  refine ⟨hp,?_⟩
  rw [show x-y/z = (x*z-y)/z by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp,
    show x*z-y = (x-y)-x*(1-z) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [hy,mul_le_mul hx hz (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 256),
    mul_le_mul_of_nonneg_left h hn]

def partition (N : ℕ) [NeZero N] (D : ℕ) (β : ℝ) :=
  Q (N := N) D β (fun _ ↦ 1)

set_option maxHeartbeats 1000000 in
-- The polynomial denominator is local to this torus and this coupling.
theorem polynomial_price {β A E : ℝ} (hb : 0 ≤ β) (ha : 0 ≤ A) (he : 0 < E)
    {F : Ω → ℝ} (hf : Continuous F) (h : ∀ U, |F U| ≤ 256) :
    let D := order N β A E
    0 < partition N D β ∧
      |-(A * ymExpect4D G₂ χ β (cube4 N) F) - -(A * Q D β F / partition N D β)| ≤ E := by
  intro D
  obtain ⟨hd,h₀,h₁⟩ := order_spec (A := A) (β := β) he N
  have hn := haar_price hb hd hf h
  rw [mul_assoc (256:ℝ)] at hn
  have hz := haar_price (N := N) hb hd (F := fun _ ↦ 1)
    continuous_const (fun _ ↦ le_of_eq (abs_one : |(1:ℝ)| = 1))
  rw [Aperanton.Peristrophe.ymExpect4D_const (continuous_charPlaq G₂ su2FundRep), one_mul] at hz
  obtain ⟨hp,hq⟩ := normalize (expect_bound h β) hn hz h₀
  have hZ := shiftedZ_pos N β
  rw [lt_div_iff₀ hZ, zero_mul] at hp
  refine ⟨hp,?_⟩
  rw [div_div_div_cancel_right₀ hZ.ne'] at hq
  rw [neg_sub_neg,abs_sub_comm,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hq ha).trans (by
    change A * (1024 * _) ≤ _
    linarith only [h₁])

def mass (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (j w i : ℕ) (x : SpacetimeN 2) : ℝ :=
  factor o ζ β (j+i)^2 * reduced o ℓ M K β j w i x

def scaleAt (o : Option Channel) (ζ β : ℕ → ℝ) (j w i : ℕ) : ℝ :=
  factor o ζ β (j+i)^2 * (β j)^2 * (radius w i:ℝ)^8

def tolerance (o : Option Channel) (ζ β : ℕ → ℝ) (j p : ℕ) :=
  factor o ζ β j ^ 2 * floorSize o / 1024 * (1/2:ℝ)^p

theorem tolerance_pos (o : Option Channel) {ζ β : ℕ → ℝ}
    (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m) (j p : ℕ) : 0 < tolerance o ζ β j p := by
  have hp := factor_pos o hz hb j
  have hc := floorSize_pos o
  unfold tolerance
  positivity

def poly (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (j w p i : ℕ) (x : SpacetimeN 2) : ℝ :=
  let n := twoLoopTorusSide M K (j+i)
  let b := β (j+i)
  let a := twoLoopSpacing ℓ M (j+i)
  let z := idxSite (cube4 n) (cellIdx a 2 x 0)
  let A := scaleAt o ζ β j w i
  let D := order n b A (tolerance o ζ β j p)
  Neg.neg (A * Q D b (productField o z (cellGap a x)) / partition n D b)

variable {ζ β : ℕ → ℝ} {ℓ : ℝ} {M : ℕ} [NeZero M] {K : ℕ → ℕ} {j w : ℕ}

theorem price (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (j w p i : ℕ) (x : SpacetimeN 2) :
    |mass o ζ ℓ M K β j w i x - poly o ζ ℓ M K β j w p i x| ≤ tolerance o ζ β j p := by
  let a := twoLoopSpacing ℓ M (j+i)
  let z := idxSite (cube4 (twoLoopTorusSide M K (j+i))) (cellIdx a 2 x 0)
  let y := cellGap a x
  have h := (polynomial_price (hb (j+i)).le
    (show 0 ≤ scaleAt o ζ β j w i by unfold scaleAt; positivity)
    (tolerance_pos o hz hb j p) (F := productField o z y)
    ((field_cont o z).mul (field_cont o (atSite z y))) (product_bound o z y)).2
  have eq : mass o ζ ℓ M K β j w i x =
      -(scaleAt o ζ β j w i * ymExpect4D G₂ χ (β (j+i)) _ (productField o z y)) := by
    have hh : β j ^ 2 = (β j / β (j+i))^2 * β (j+i)^2 := by
      rw [← mul_pow,div_mul_cancel₀ _ (hb _).ne']
    unfold mass reduced level signedPair scaleAt productField
    dsimp only [z,y,a]
    rw [hh]
    ring
  rw [eq]
  exact h

/-- Signed total along a contiguous path. No assertion for arbitrary masks. -/
def charge (C : ℕ → ℝ) (i : ℕ) :=
  2 * (∑ k ∈ Finset.range i, (C k - C (k+1))) - C 0

theorem charge_eq (C : ℕ → ℝ) (i : ℕ) : charge C i = C 0 - 2*C i := by
  have h := Finset.sum_range_sub C i
  rw [charge,show (∑ k ∈ Finset.range i, (C k-C (k+1))) = -(C i - C 0) by
    rw [← h,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

theorem charge_error (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (j w p i : ℕ) (x : SpacetimeN 2) :
    |charge (fun k ↦ mass o ζ ℓ M K β j w k x) i -
      charge (fun k ↦ poly o ζ ℓ M K β j w p k x) i| ≤ 3 * tolerance o ζ β j p := by
  have h := abs_le.mp (price o hz hb ℓ M K j w p 0 x)
  have h' := abs_le.mp (price o hz hb ℓ M K j w p i x)
  rw [charge_eq,charge_eq,abs_le]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

theorem half_iff (o : Option Channel) (hb : ∀ m, 0 < β m) (hℓ : 0 < ℓ)
    (hw : 0 < w) (i : ℕ) (x : SpacetimeN 2) :
    pair o ζ ℓ M K β (j+i) x ≤ 1/2 * pair o ζ ℓ M K β j x ↔
      charge (fun k ↦ mass o ζ ℓ M K β j w k x) i ≤ 0 := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 j
  have hr := radius_pos hw 0
  have hp : 0 < ((radius w 0:ℝ)*twoLoopSpacing ℓ M j)^8 * β j^2 :=
    mul_pos (by positivity) (pow_pos (hb j) 2)
  rw [charge_eq]
  simp only [mass,reduced_eq o hℓ K ζ hb]
  simp only [Nat.add_zero]
  rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith only [h]

theorem half_iff_finite (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    (hℓ : 0 < ℓ) (hw : 0 < w) (i : ℕ) (x : SpacetimeN 2) :
    pair o ζ ℓ M K β (j+i) x ≤ 1/2 * pair o ζ ℓ M K β j x ↔
      ∀ p : ℕ, charge (fun k ↦ poly o ζ ℓ M K β j w p k x) i ≤ 3 * tolerance o ζ β j p := by
  rw [half_iff o hb hℓ hw]
  have h p := abs_le.mp (charge_error o hz hb ℓ M K j w p i x)
  constructor
  · intro hc p
    linarith only [hc,(h p).1]
  intro hc
  have ht : Tendsto (fun p ↦ 6 * tolerance o ζ β j p) atTop (𝓝 0) := by
    simpa only [tolerance,mul_zero] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (factor o ζ β j ^ 2 * floorSize o / 1024)).const_mul 6)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun p ↦ ?_)
  linarith only [hc p,(h p).2]

end
end Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D
