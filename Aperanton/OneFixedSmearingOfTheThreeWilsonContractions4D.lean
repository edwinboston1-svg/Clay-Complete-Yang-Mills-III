/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.FiniteHaarTestsBeyondTheNewWilsonWindow4D

/-!
# One fixed reflected smearing as a finite sum over ordered cell pairs

Use the true periodic cell map, including coincidences. Integrate its fibres
once per torus. Each atom has nonnegative weight and the total is independent
of the spacing. The contraction price is therefore independent of the number
of cells hit by the support.
-/

namespace Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D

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

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep

def test (B : TimePositiveSchwartz4D) :=
  (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1

def weight (B : TimePositiveSchwartz4D) (x : SpacetimeN 2) := (test B x).re

def total (B : TimePositiveSchwartz4D) := ((∫ v : Spacetime4, B.f v).re)^2

theorem total_pos (B : TimePositiveSchwartz4D) : 0 < total B := sq_pos_of_pos B.hf_int_pos

theorem test_laws (B : TimePositiveSchwartz4D) :
    (∀ x, 0 ≤ weight B x) ∧ (∀ x, (test B x).im = 0) ∧
      (∫ x, weight B x) = total B := by
  set P := (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := fun x ↦ by
    dsimp only [P]; rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) =
        B.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B.hf_re_nonneg _) (B.hf_re_nonneg _)
  have hP_im : ∀ x : SpacetimeN 2, (P x).im = 0 := fun x ↦ by
    dsimp only [P]; rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) =
        B.f (timeReflEquiv4 (x 0)) := Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
  have hP_int : (∫ x : SpacetimeN 2, (P x).re) =
      ((∫ v : Spacetime4, B.f v).re) ^ 2 := by
    have h1 := integral_reflPair B.R B.hR B.t₀ B.ht₀ B.f
      B.hf_bdd B.hf_pos
    have hre := congrArg Complex.re h1
    have hre_comm := (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    change (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re at hre_comm
    rw [← hre_comm, hre]
    have hfim : (∫ v : Spacetime4, B.f v).im = 0 := by
      have hc := (Complex.imCLM.integral_comp_comm (B.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B.f v).im = ∫ v : Spacetime4, (B.f v).im at hc
      rw [hc]; simp [B.hf_im]
    have hfc : (starRingEnd ℂ) (∫ v : Spacetime4, B.f v) =
        ∫ v : Spacetime4, B.f v := Complex.conj_eq_iff_im.mpr hfim
    rw [hfc, Complex.mul_re, hfim, mul_zero, sub_zero, sq]
  exact ⟨hP_nn,hP_im,hP_int⟩

theorem weight_int (B : TimePositiveSchwartz4D) : Integrable (weight B) volume :=
  Complex.reCLM.integrable_comp ((test B).integrable (μ := volume))

variable {N : ℕ} [NeZero N]
local notation "Y" => (Fin 2 → Site4D (cube4 N))

def cells (N : ℕ) (a : ℝ) (x : SpacetimeN 2) (k : Fin 2) :=
  idxSite (cube4 N) (cellIdx a 2 x k)

omit [NeZero N] in
theorem cells_measurable (a : ℝ) (y : Y) : MeasurableSet {x | cells N a x = y} := by
  let H := {u : Fin 2 → Fin 4 → ℤ | (fun k ↦ idxSite (cube4 N) (u k)) = y}
  exact (measurable_cellIdx a 2) (Set.to_countable H).measurableSet

def atom (B : TimePositiveSchwartz4D) (a : ℝ) (y : Y) : ℝ :=
  ∫ x, Set.indicator {x | cells N a x = y} (weight B) x

def average (B : TimePositiveSchwartz4D) (a : ℝ) (F : Y → ℝ) : ℝ :=
  ∑ y, atom B a y * F y

omit [NeZero N] in
theorem atom_nn (B : TimePositiveSchwartz4D) (a : ℝ) (y : Y) : 0 ≤ atom B a y :=
  integral_nonneg fun x ↦ Set.indicator_nonneg (fun z _ ↦ (test_laws B).1 z) x

theorem average_eq (B : TimePositiveSchwartz4D) (a : ℝ) (F : Y → ℝ) :
    average B a F = ∫ x : SpacetimeN 2, F (cells N a x) * weight B x := by
  classical
  let f (y : Y) (x : SpacetimeN 2) := Set.indicator {x | cells N a x = y} (weight B) x * F y
  have hi (y : Y) : Integrable (f y) volume :=
    ((weight_int B).indicator (cells_measurable a y)).mul_const _
  have h : average B a F = ∫ x, ∑ y, f y x := by
    rw [integral_finsetSum _ (fun y _ ↦ hi y)]
    exact Finset.sum_congr rfl fun y _ ↦ (integral_mul_const (F y) _).symm
  rw [h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [Finset.sum_eq_single (cells N a x)]
  · unfold f
    rw [Set.indicator_of_mem (show x ∈ {u | cells N a u = cells N a x} from rfl),mul_comm]
  · intro y _ hy
    unfold f
    rw [Set.indicator_of_notMem (show x ∉ {x | cells N a x = y} from Ne.symm hy),zero_mul]
  · simp

theorem atom_sum (B : TimePositiveSchwartz4D) (N : ℕ) [NeZero N] (a : ℝ) :
    ∑ y : (Fin 2 → Site4D (cube4 N)), atom B a y = total B := by
  have h := average_eq (N := N) B a (fun _ ↦ 1)
  simpa only [average,mul_one,one_mul,(test_laws B).2.2] using h

omit [NeZero N] in
theorem witnessed (B : TimePositiveSchwartz4D) (a : ℝ) (y : Y) (h : 0 < atom B a y) :
    ∃ x, cells N a x = y ∧ OnSupport B x := by
  by_contra! he
  have h₀ : Set.indicator {x | cells N a x = y} (weight B) = 0 := by
    funext x
    by_cases hx : cells N a x = y
    · rw [Set.indicator_of_mem (show x ∈ {x | cells N a x = y} from hx)]
      have h' : test B x = 0 := not_ne_iff.mp (he x hx)
      simp [weight,h']
    · exact Set.indicator_of_notMem (show x ∉ {x | cells N a x = y} from hx) _
  unfold atom at h
  rw [h₀] at h
  change 0 < ∫ _x : SpacetimeN 2, (0:ℝ) at h
  rw [integral_zero] at h
  exact (lt_irrefl _ h)

theorem average_mono (B : TimePositiveSchwartz4D) (a : ℝ) (F : Y → ℝ) {c : ℝ}
    (h : ∀ x, OnSupport B x → c ≤ F (cells N a x)) : c * total B ≤ average B a F := by
  rw [← atom_sum B N a,mul_comm,Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases (atom_nn B a y).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  obtain ⟨x,rfl,hx⟩ := witnessed B a y e
  exact mul_le_mul_of_nonneg_left (h x hx) e.le

def term (o : Option Channel) (A b : ℝ) (y : Y) : ℝ :=
  -(A * ymExpect4D G₂ χ b (cube4 N) (fun U ↦ field o (y 0) U * field o (y 1) U))

def termCut (o : Option Channel) (A b E : ℝ) (y : Y) : ℝ :=
  let D := order N b A E
  Neg.neg (A * Q D b (fun U ↦ field o (y 0) U * field o (y 1) U) / partition N D b)

theorem average_price (o : Option Channel) (B : TimePositiveSchwartz4D) (a : ℝ)
    (N : ℕ) [NeZero N] {A b E : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (he : 0 < E) :
    |average (N := N) B a (term o A b) - average (N := N) B a (termCut o A b E)| ≤
      E * total B := by
  rw [average,average,← atom_sum B N a,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  have h (U : Link4D (cube4 N) → G₂) : |field o (y 0) U * field o (y 1) U| ≤ 256 := by
    rw [abs_mul]
    exact (mul_le_mul (field_bound o _ _) (field_bound o _ _) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [← mul_sub,abs_mul,abs_of_nonneg (atom_nn _ _ _),mul_comm E]
  exact mul_le_mul_of_nonneg_left
    (polynomial_price hb ha he ((field_cont o _).mul (field_cont o _)) h).2 (atom_nn _ _ _)

def amount (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (j w i : ℕ) :=
  average (N := twoLoopTorusSide M K (j+i)) B (twoLoopSpacing ℓ M (j+i))
    (term o (scaleAt o ζ β j w i) (β (j+i)))

def amountCut (o : Option Channel) (ζ : ℕ → ℝ) (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ)
    (β : ℕ → ℝ) (B : TimePositiveSchwartz4D) (j w p i : ℕ) :=
  average (N := twoLoopTorusSide M K (j+i)) B (twoLoopSpacing ℓ M (j+i))
    (termCut o (scaleAt o ζ β j w i) (β (j+i)) (tolerance o ζ β j p))

variable {M : ℕ} [NeZero M] {ℓ : ℝ} {K : ℕ → ℕ} {ζ β : ℕ → ℝ}

theorem cut_error (o : Option Channel) (hz : ∀ m, 0 < ζ m) (hb : ∀ m, 0 < β m)
    (ℓ : ℝ) (M : ℕ) [NeZero M] (K : ℕ → ℕ) (B : TimePositiveSchwartz4D) (j w p i : ℕ) :
    |amount o ζ ℓ M K β B j w i - amountCut o ζ ℓ M K β B j w p i| ≤
      tolerance o ζ β j p * total B :=
  average_price o B _ _ (by unfold scaleAt; positivity) (hb _).le (tolerance_pos o hz hb _ _)

def smear (B : TimePositiveSchwartz4D) (S : ℕ → SpacetimeN 2 → ℝ) (m : ℕ) :=
  ∫ x, -S m x * weight B x

def unitScale (ℓ : ℝ) (M : ℕ) [NeZero M] (β : ℕ → ℝ) (j w : ℕ) :=
  ((radius w 0:ℝ)*twoLoopSpacing ℓ M j)^8 * β j^2

theorem amount_eq (o : Option Channel) (ζ β : ℕ → ℝ) (hℓ : 0 < ℓ) (M : ℕ) [NeZero M]
    (K : ℕ → ℕ) (B : TimePositiveSchwartz4D) (j w i : ℕ) :
    amount o ζ ℓ M K β B j w i =
      unitScale ℓ M β j w * smear B (pair o ζ ℓ M K β) (j+i) := by
  have ha := (twoLoopSpacing_properties hℓ (NeZero.pos M)).1 (j+i)
  have hc : ((radius w 0:ℝ)*twoLoopSpacing ℓ M j)^8 * (twoLoopSpacing ℓ M (j+i))⁻¹^8 =
      (radius w i:ℝ)^8 := by
    rw [← fixed_length hℓ M j w i, ← mul_pow, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
  rw [amount,average_eq,smear,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  rcases o with _|(_|_) <;>
    simp only [unitScale,term,scaleAt,cells,field,mark,pair,factor,physical,pseudoPair,stressPair,
      diffPair] <;> rw [← hc] <;> ring

end
end Aperanton.OneFixedSmearingOfTheThreeWilsonContractions4D
