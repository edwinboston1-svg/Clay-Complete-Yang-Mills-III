import Aperanton.SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D
import Aperanton.MeanOverSeparatedRunsOfAWalkOfTheSliceIsAProductOfLevelsTimesAMember4D

/-!
# Raised degrees of the Wilson slice on the second interval

The exponent is total temporal degree. The cutoff N+1 is per link.
The law of the slice stays fixed. The signed square charges each ordered
pair once, including the common high-high part.
-/

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace Aperanton.RaisedWilsonPairs4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
open Aperanton.FirstRungOfSU2FromTheStartOneTenthOnAnIntervalOfCouplings4D
open Aperanton.TrialWaveProjectedOutOfTheWilsonSliceAtTheTimeTwo4D
open Aperanton.SwapDefectEnlargement Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4 spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D
open Aperanton.CentredFormFromNearPairsAndConditionalMeans4D (wcov cenForm_rankOne_sum_eq_wcov)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (Idx ft continuous_ft)
open Aperanton.CutLayerLessTheFourLinkWalks4D (restCoef restCoef_nonneg)
open Aperanton.SecondRungAtTheMirrorBar4D (su2_second_rung_of_other_choices_mirrors)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "su2Car" =>
  (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    su2_carrier_faithful)

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

local notation "μ₄" => sliceHaar3D SU2Group M4

abbrev Choice (N : ℕ) := Idx M4 (N + 1)

def degree {N : ℕ} (i : Choice N) : ℕ := ∑ e : Link3D M4, (i.1 e : ℕ)

def density (β : ℝ) : (Link3D M4 → SU2Group) → ℝ := spatW SU2Group (wilsonP χ β)

def mass (β : ℝ) : ℝ := ∫ V, density β V ∂μ₄

def pairs (β : ℝ) {N : ℕ} (x : Choice N → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * wcov μ₄ (density β) (ft i) (ft j) ^ 2

def low (β : ℝ) (N : ℕ) (i : Choice N) : ℝ :=
  if degree i < 12 then restCoef β N i else 0

def raised (β : ℝ) (N : ℕ) (i : Choice N) : ℝ :=
  (119 / 80 : ℝ) ^ degree i * restCoef β N i

variable {β : ℝ} {N : ℕ}

/-- Coefficients may have different signs at different choices of spins. -/
theorem pairs_nonneg (β : ℝ) (x : Choice N → ℝ) : 0 ≤ pairs β x := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hρ : Continuous (density β) := continuous_spatW SU2Group hw
  have hn : ∀ V, 0 ≤ density β V :=
    spatW_nonneg SU2Group (w := wilsonP χ β) (fun _ _ ↦ (Real.exp_pos _).le)
  unfold pairs
  rw [← cenForm_rankOne_sum_eq_wcov μ₄ hρ x ft (fun i ↦ continuous_ft i)]
  apply cenForm_self_nonneg μ₄ hρ hn
  · exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((continuous_ft i).comp continuous_fst).mul ((continuous_ft i).comp continuous_snd))
  · intro a b
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (ft i a) (ft i b)]

theorem pairs_mono {x y : Choice N → ℝ} (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    pairs β x ≤ pairs β y := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h i) (h j) (hx j) ((hx i).trans (h i))) (sq_nonneg _)

private theorem scale_pairs (β c : ℝ) (x : Choice N → ℝ) :
    c ^ 2 * pairs β x = pairs β (fun i ↦ c * x i) := by
  unfold pairs
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem balance (β u v c : ℝ) (x y : Choice N → ℝ) :
    u * v * pairs β (fun i ↦ x i + c * y i) +
      c * pairs β (fun i ↦ v * x i - u * y i) =
    (u + c * v) * v * pairs β x + (u + c * v) * c * u * pairs β y := by
  unfold pairs
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem sum_bound (x y : Choice N → ℝ) {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hc : 0 ≤ c) (hx : pairs β x ≤ u ^ 2 * mass β ^ 4)
    (hy : pairs β y ≤ v ^ 2 * mass β ^ 4) :
    pairs β (fun i ↦ x i + c * y i) ≤ (u + c * v) ^ 2 * mass β ^ 4 := by
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  calc
    _ ≤ u * v * pairs β (fun i ↦ x i + c * y i) +
        c * pairs β (fun i ↦ v * x i - u * y i) :=
      le_add_of_nonneg_right (mul_nonneg hc (pairs_nonneg _ _))
    _ = _ := balance β u v c x y
    _ ≤ (u + c * v) * v * (u ^ 2 * mass β ^ 4) +
        (u + c * v) * c * u * (v ^ 2 * mass β ^ 4) :=
      add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
        (mul_le_mul_of_nonneg_left hy (by positivity))
    _ = _ := by ring

private theorem power_lb {m d : ℕ} {x : ℝ} (h : m ≤ d) (h0 : x ≤ (119 / 80 : ℝ) ^ m) :
    x ≤ (119 / 80 : ℝ) ^ d := h0.trans (pow_le_pow_right₀ (by norm_num) h)

/-- A single estimate of the entire rest, including all cross terms and coincident loops. -/
theorem all_rest_bound (hβ : 0 ≤ β)
    (hl : pairs β (low β N) ≤ (13534 / 100000 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (8067 / 1000 : ℝ) ^ 2 * mass β ^ 4) :
    pairs β (restCoef β N) ≤ 41263 / 1000000 * mass β ^ 4 := by
  have he (i : Choice N) :
      117 * restCoef β N i ≤ raised β N i + 116 * low β N i := by
    have hn := restCoef_nonneg hβ N i
    unfold raised low
    split
    · have h : (1 : ℝ) ≤ (119 / 80 : ℝ) ^ degree i := one_le_pow₀ (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right h hn]
    · next h =>
      rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (power_lb (le_of_not_gt h) (by norm_num)) hn
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 117 ^ 2)
  rw [scale_pairs]
  refine (pairs_mono (fun i ↦ mul_nonneg (by norm_num) (restCoef_nonneg hβ N i)) he).trans ?_
  refine (sum_bound _ _ (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 116) hz hl).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem su2_second_rung_of_low_and_raised
    (hl : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (low β N) ≤ (13534 / 100000 : ℝ) ^ 2 * mass β ^ 4)
    (hz : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (raised β N) ≤ (8067 / 1000 : ℝ) ^ 2 * mass β ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_other_choices_mirrors fun β h₁ h₂ N ↦ ?_
  exact (all_rest_bound (by linarith) (hl β h₁ h₂ N) (hz β h₁ h₂ N)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- Above a total degree, keeping the same per-link cutoff. -/
def above (β : ℝ) (N d : ℕ) (i : Choice N) : ℝ :=
  if d ≤ degree i then restCoef β N i else 0

/-- Both orders are present. Two high members contribute once per ordered pair. -/
def ordered (β : ℝ) (N d : ℕ) : ℝ :=
  ∑ i : Choice N, ∑ j : Choice N,
    (if 6 ≤ degree i ∧ 6 ≤ degree j ∧ (d ≤ degree i ∨ d ≤ degree j)
      then restCoef β N i * restCoef β N j else 0) *
      wcov μ₄ (density β) (ft i) (ft j) ^ 2

private theorem count_pair {d : ℕ} (hd : 6 ≤ d) (β : ℝ) (i j : Choice N) :
    (if 6 ≤ degree i ∧ 6 ≤ degree j ∧ (d ≤ degree i ∨ d ≤ degree j)
      then restCoef β N i * restCoef β N j else 0) =
    above β N 6 i * above β N d j + above β N d i * above β N 6 j -
      above β N d i * above β N d j := by
  unfold above
  by_cases hi : d ≤ degree i
  · by_cases hj : d ≤ degree j
    · simp [hi, hj, hd.trans hi, hd.trans hj]
    · by_cases h : 6 ≤ degree j <;> simp [hi, hj, hd.trans hi, h]
  · by_cases hj : d ≤ degree j
    · by_cases h : 6 ≤ degree i <;> simp [hi, hj, hd.trans hj, h]
    · simp [hi, hj]

private theorem charge_point {p u x y a b r s : ℝ} (hp : 0 ≤ 2 * u - p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : p * x + (u - p) * a ≤ r) (hs : p * y + (u - p) * b ≤ s) :
    (2 * u - p)*p*(x*b+a*y-a*b) + (r-(2 * u - p)*a)*(s-(2 * u - p)*b) ≤ r*s := by
  have hc := mul_le_mul_of_nonneg_left hr (mul_nonneg hp hb)
  have he := mul_le_mul_of_nonneg_left hs (mul_nonneg hp ha)
  linarith only [hc, he]

/-- Retain the subtracted square on the true slice before estimating its sign. -/
theorem ordered_with_credit (hβ : 0 ≤ β) {d : ℕ} (hd : 6 ≤ d) (p u : ℝ)
    (hp : 0 ≤ 2 * u - p) (Y : Choice N → ℝ)
    (hY : ∀ i, p * above β N 6 i + (u - p) * above β N d i ≤ Y i) :
    (2 * u - p)*p * ordered β N d +
      pairs β (fun i ↦ Y i - (2 * u - p) * above β N d i) ≤ pairs β Y := by
  have hH (i : Choice N) : 0 ≤ above β N d i := by
    unfold above
    split
    · exact restCoef_nonneg hβ N i
    · exact le_rfl
  unfold ordered pairs
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [count_pair hd, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (charge_point hp (hH i) (hH j) (hY i) (hY j)) (sq_nonneg _)

private theorem ordered_bound {d : ℕ} (hd : 12 ≤ d) {p u : ℝ} (hp : 108 / 10 ≤ p)
    (hp' : p ≤ 117) (hu : u ≤ (119 / 80 : ℝ) ^ d) (hu' : p < 2 * u)
    (hβ : 0 ≤ β)
    (hl : pairs β (low β N) ≤ (13534 / 100000 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (8067 / 1000 : ℝ) ^ 2 * mass β ^ 4)
    {C : ℝ} (hC : (8067 / 1000 + (p - 108 / 10) * (13534 / 100000)) ^ 2 ≤ (2 * u - p) * p * C) :
    ordered β N d ≤ C * mass β ^ 4 := by
  have hc := sub_nonneg.mpr hp
  have hY (i : Choice N) :
      p * above β N 6 i + (u - p) * above β N d i ≤
      raised β N i + (p - 108 / 10) * low β N i := by
    have ha := restCoef_nonneg hβ N i
    unfold above raised low
    by_cases hi : d ≤ degree i
    · have h₁ : 6 ≤ degree i := by omega
      have h₂ : ¬ degree i < 12 := by omega
      rw [ite_eq_left h₁, ite_eq_left hi, ite_eq_right h₂, mul_zero, add_zero]
      linarith only [mul_le_mul_of_nonneg_right (power_lb hi hu) ha]
    · rw [ite_eq_right hi, mul_zero, add_zero]
      by_cases h₁ : 6 ≤ degree i
      · rw [ite_eq_left h₁]
        split
        · have h : (108 / 10 : ℝ) ≤ (119 / 80 : ℝ)^degree i := power_lb h₁ (by norm_num)
          linarith only [mul_le_mul_of_nonneg_right h ha]
        · next h =>
          rw [mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_right
            (hp'.trans (power_lb (le_of_not_gt h) (by norm_num))) ha
      · rw [ite_eq_right h₁, ite_eq_left (by omega : degree i < 12), mul_zero]
        exact add_nonneg (mul_nonneg (by positivity) ha) (mul_nonneg hc ha)
  have hp0 : 0 < p := by linarith only [hp]
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hu') hp0)
  refine (le_add_of_nonneg_right (pairs_nonneg _ _)).trans
    ((ordered_with_credit hβ (by omega : 6 ≤ d) p u (sub_nonneg.mpr hu'.le) _ hY).trans ?_)
  refine (sum_bound _ _ (by norm_num) (by norm_num) hc hz hl).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- All spins, all overlaps, with no independence between two uses of one bond. -/
theorem both_orders_twelve_fourteen (hβ : 0 ≤ β)
    (hl : pairs β (low β N) ≤ (13534 / 100000 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (8067 / 1000 : ℝ) ^ 2 * mass β ^ 4) :
    ordered β N 12 ≤ 18470 / 1000000 * mass β ^ 4 ∧
    ordered β N 14 ≤ 7554 / 1000000 * mass β ^ 4 :=
  ⟨ordered_bound (p := 34) (u := 117) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hβ hl hz (by norm_num),
   ordered_bound (p := 41) (u := 259) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hβ hl hz (by norm_num)⟩

/-- The low prefixes include every admissible assignment through the indicated
cut. Odd degrees have not been removed by hand. -/
def prefixBelow (β : ℝ) (N k : ℕ) (i : Choice N) : ℝ :=
  if degree i < k then restCoef β N i else 0

private theorem two_prefix_majorant (hβ : 0 ≤ β) (i : Choice N) :
    36.19 * above β N 6 i + (117.35-36.19) * above β N 12 i ≤
    raised β N i + 13.1365 * prefixBelow β N 8 i + 12.2207 * prefixBelow β N 10 i := by
  have h := restCoef_nonneg hβ N i
  unfold above raised prefixBelow
  by_cases h6 : 6 ≤ degree i
  · rw [ite_eq_left h6]
    by_cases h8 : degree i < 8
    · rw [ite_eq_right (by omega : ¬ 12 ≤ degree i), ite_eq_left h8,
        ite_eq_left (by omega : degree i < 10)]
      have he : (10.8328 : ℝ) ≤ (119 / 80 : ℝ)^degree i := power_lb h6 (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right he h]
    rw [ite_eq_right h8]
    by_cases h10 : degree i < 10
    · rw [ite_eq_right (by omega : ¬ 12 ≤ degree i), ite_eq_left h10]
      have he : (23.9693 : ℝ) ≤ (119 / 80 : ℝ)^degree i :=
        power_lb (le_of_not_gt h8) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right he h]
    rw [ite_eq_right h10]
    by_cases h12 : 12 ≤ degree i
    · rw [ite_eq_left h12]
      have he : (117.35 : ℝ) ≤ (119 / 80 : ℝ)^degree i := power_lb h12 (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right he h]
    · rw [ite_eq_right h12]
      have he : (36.19 : ℝ) ≤ (119 / 80 : ℝ)^degree i :=
        power_lb (le_of_not_gt h10) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_right he h]
  · rw [ite_eq_right h6, ite_eq_right (by omega : ¬ 12 ≤ degree i),
      ite_eq_left (by omega : degree i < 8),
      ite_eq_left (by omega : degree i < 10), mul_zero, mul_zero, add_zero]
    positivity

/-- The whole ordered upper triangle and its transpose, counting their intersection once. -/
theorem ordered_twelve_with_norm (hβ : 0 ≤ β) {z : ℝ} (hz₀ : 0 < z)
    (h₆ : pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ z ^ 2 * mass β ^ 4) :
    (36.19 : ℝ) * (2*117.35-36.19) * ordered β N 12 ≤
      (z + 13.1365 * 0.059280 + 12.2207 * 0.115934) ^ 2 * mass β ^ 4 := by
  have h₁ := sum_bound _ _ hz₀ (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 13.1365) hz h₆
  have h₂ := sum_bound _ _ (by positivity) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 12.2207) h₁ h₈
  have h₃ := ordered_with_credit hβ (by decide : 6 ≤ 12) 36.19 117.35
    (by norm_num) _ (two_prefix_majorant (N := N) hβ)
  rw [mul_comm (36.19 : ℝ) (2*117.35-36.19)]
  exact (le_add_of_nonneg_right (pairs_nonneg _ _)).trans (h₃.trans h₂)

/-- The whole ordered upper triangle and its transpose, counting their intersection once. -/
theorem ordered_twelve_of_two_prefixes (hβ : 0 ≤ β)
    (h₆ : pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (8.0661 : ℝ) ^ 2 * mass β ^ 4) :
    ordered β N 12 ≤ 0.014658 * mass β ^ 4 := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 36.19 * (2*117.35-36.19))
  refine (ordered_twelve_with_norm hβ (by norm_num) h₆ h₈ hz).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The marked near pairs in the upper band can be restricted in any way.
In particular, this covers the binary cutoff and arbitrary repeated indices.
The lower pairs and exterior cost are in units of the probability law. -/
theorem remaining_budget_of_two_prefixes (hβ : 0 ≤ β)
    (h₆ : pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (8.0661 : ℝ) ^ 2 * mass β ^ 4)
    (mark : Choice N → Choice N → Bool) {m s s₁₂ s₁₄ : ℝ}
    (hlo : m + 0.2428 * s ≤ 0.015077)
    (hm : s₁₂ ≤ 0.005650 + 0.01062) (ht : s₁₄ ≤ 0.03841) :
    (∑ i : Choice N, ∑ j : Choice N,
      (if mark i j then
        (if 6 ≤ degree i ∧ 6 ≤ degree j ∧ (12 ≤ degree i ∨ 12 ≤ degree j)
         then restCoef β N i * restCoef β N j else 0) *
           wcov μ₄ (density β) (ft i) (ft j) ^ 2 else 0)) +
      (m + 0.2428 * (s + s₁₂ + s₁₄)) * mass β ^ 4 ≤ 0.043011304 * mass β ^ 4 := by
  have h := ordered_twelve_of_two_prefixes hβ h₆ h₈ hz
  have hh : m + 0.2428 * (s + s₁₂ + s₁₄) ≤ 0.043011304 - 0.014658 := by
    linarith only [hlo, hm, ht]
  rw [← sub_add_cancel (0.043011304 : ℝ) 0.014658,
    add_mul ((0.043011304 : ℝ) - 0.014658) 0.014658, add_comm
    ((0.043011304 - 0.014658) * mass β ^ 4)]
  refine add_le_add (le_trans ?_ h) (mul_le_mul_of_nonneg_right hh (by positivity))
  unfold ordered
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  split
  · exact le_rfl
  · apply mul_nonneg _ (sq_nonneg _)
    split
    · exact mul_nonneg (restCoef_nonneg hβ N i) (restCoef_nonneg hβ N j)
    · exact le_rfl

open Aperanton.SquareOfTheSlice4D (condList sqLinks)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_square_mean_bounds_second)
open Aperanton.RunsOfAWalk4D (condList_congr_on)
open Aperanton.ChoiceWithASectorOfRankOne4D (condList_const_mul)

/-- An isolated elementary square saves at least 38 percent of its four-turn
matching charge, with the rest of the observable on its actual exterior. -/
theorem isolated_square_charge (h₁ : 48890 / 100000 ≤ β) (h₂ : β ≤ 48892 / 100000)
    (p : Plaquette3D M4) (F : (Link3D M4 → SU2Group) → ℝ) (V : Link3D M4 → SU2Group)
    (hout : ∀ U : Link3D M4 → SU2Group, (∀ e, e ∉ sqLinks p → U e = V e) → F U = F V) :
    condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun U ↦ F U * χ (plaquetteHolonomy3D U p)) V ^ 2 ≤
        0.62 * (4 * 0.407 ^ 2) * F V ^ 2 := by
  obtain ⟨hlo, hhi, _, _⟩ :=
    su2_square_mean_bounds_second (M := M4) (fun _ ↦ by decide) (fun _ ↦ by decide) h₁ h₂ p V
  have he : condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun U ↦ F U * χ (plaquetteHolonomy3D U p)) V =
      condList SU2Group (wilsonP χ β) (sqLinks p)
      (fun U ↦ F V * χ (plaquetteHolonomy3D U p)) V :=
    condList_congr_on _ _ V fun U hU ↦ congrArg (fun c ↦ c * χ (plaquetteHolonomy3D U p))
      (hout U hU)
  rw [he, condList_const_mul, mul_pow, mul_comm (F V ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 2716 / 10000).trans hlo) hhi 2).trans
    (by norm_num)

/-- A second route to the budget using just one tail from total degree twelve.
It includes both orders with the lower degrees, independently of a list of
degree-twelve supports. The upper band may include all contacts. -/
theorem budget_of_single_tail (hβ : 0 ≤ β)
    (h₆ : pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (raised β N) ≤ (7.551 : ℝ) ^ 2 * mass β ^ 4)
    {m s t : ℝ} (hlo : m + 0.2428 * s ≤ 0.015077) (ht : t ≤ 0.058266) :
    ordered β N 12 + (m + 0.2428 * (s + t)) * mass β ^ 4 ≤
      0.0424469848 * mass β ^ 4 := by
  have hh : ordered β N 12 ≤ 0.013223 * mass β ^ 4 := by
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 36.19 * (2*117.35-36.19))
    refine (ordered_twelve_with_norm hβ (by norm_num) h₆ h₈ hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine (add_le_add hh le_rfl).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hlo, ht]) (by positivity)

/-- The second evaluation of the raised partition uses 1.46. -/
def secondRaise (β : ℝ) (N : ℕ) (i : Choice N) : ℝ :=
  (146 / 100 : ℝ) ^ degree i * restCoef β N i

/-- Count the portion of each low prefix already present in the raised sum.
The first prefix gets the trivial multiplier one even at degree zero. -/
theorem all_rest_through_eight (hβ : 0 ≤ β)
    (h₆ : pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (secondRaise β N) ≤ (5.084 : ℝ) ^ 2 * mass β ^ 4) :
    pairs β (restCoef β N) ≤ 0.041436 * mass β ^ 4 := by
  have hb : (1 : ℝ) ≤ 146/100 := by norm_num
  have he (i : Choice N) :
      44 * restCoef β N i ≤ secondRaise β N i +
        19.64 * prefixBelow β N 8 i + 23.36 * prefixBelow β N 10 i := by
    have h := restCoef_nonneg hβ N i
    unfold secondRaise prefixBelow
    by_cases hi : degree i < 8
    · rw [ite_eq_left hi, ite_eq_left (by omega : degree i < 10)]
      have ht : (1 : ℝ) ≤ (146/100 : ℝ) ^ degree i := one_le_pow₀ hb
      linarith only [mul_le_mul_of_nonneg_right ht h]
    rw [ite_eq_right hi, mul_zero, add_zero]
    split
    · have ht : (20.64 : ℝ) ≤ (146/100 : ℝ) ^ degree i :=
        le_trans (by norm_num : (20.64 : ℝ) ≤ (146/100 : ℝ) ^ 8)
          (pow_le_pow_right₀ hb (le_of_not_gt hi))
      linarith only [mul_le_mul_of_nonneg_right ht h]
    · next hj =>
      rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (44 : ℝ) ≤ (146/100 : ℝ) ^ 10)
          (pow_le_pow_right₀ hb (le_of_not_gt hj))) h
  have h₁ := sum_bound _ _ (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 19.64) hz h₆
  have h₂ := sum_bound _ _ (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 23.36) h₁ h₈
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 44 ^ 2)
  rw [scale_pairs]
  refine (pairs_mono (fun i ↦ mul_nonneg (by norm_num) (restCoef_nonneg hβ N i)) he).trans
    (h₂.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- The second coupling via the mirror theorem with no prefix of degree ten. -/
theorem su2_second_rung_of_prefixes_through_eight
    (h₆ : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (prefixBelow β N 8) ≤ (0.059280 : ℝ) ^ 2 * mass β ^ 4)
    (h₈ : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (secondRaise β N) ≤ (5.084 : ℝ) ^ 2 * mass β ^ 4) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_other_choices_mirrors fun β h₁ h₂ N ↦ ?_
  have hβ : 0 ≤ β := by linarith only [h₁]
  exact (all_rest_through_eight hβ (h₆ β h₁ h₂ N) (h₈ β h₁ h₂ N) (hz β h₁ h₂ N)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- One low prefix suffices for the ordered residual with the 1.46 raise.
The charge is for all indices from degree twelve, with no upper degree. -/
theorem ordered_twelve_second_raise (hβ : 0 ≤ β)
    (h₈ : pairs β (prefixBelow β N 10) ≤ (0.115934 : ℝ) ^ 2 * mass β ^ 4)
    (hz : pairs β (secondRaise β N) ≤ (5.084 : ℝ) ^ 2 * mass β ^ 4) :
    ordered β N 12 ≤ 0.011578 * mass β ^ 4 := by
  have hb : (1 : ℝ) ≤ 146/100 := by norm_num
  have he (i : Choice N) :
      25 * above β N 6 i + (93.8-25) * above β N 12 i ≤
      secondRaise β N i + 15.32 * prefixBelow β N 10 i := by
    have h := restCoef_nonneg hβ N i
    unfold above secondRaise prefixBelow
    by_cases h₁ : 12 ≤ degree i
    · rw [ite_eq_left (by omega : 6 ≤ degree i), ite_eq_left h₁,
        ite_eq_right (by omega : ¬ degree i < 10)]
      have ht : (93.8 : ℝ) ≤ (146/100 : ℝ) ^ degree i :=
        le_trans (by norm_num : (93.8 : ℝ) ≤ (146/100 : ℝ) ^ 12)
          (pow_le_pow_right₀ hb h₁)
      linarith only [mul_le_mul_of_nonneg_right ht h]
    rw [ite_eq_right h₁, mul_zero, add_zero]
    by_cases h₂ : 6 ≤ degree i
    · rw [ite_eq_left h₂]
      split
      · have ht : (9.68 : ℝ) ≤ (146/100 : ℝ) ^ degree i :=
          le_trans (by norm_num : (9.68 : ℝ) ≤ (146/100 : ℝ) ^ 6)
            (pow_le_pow_right₀ hb h₂)
        linarith only [mul_le_mul_of_nonneg_right ht h]
      · next h₃ =>
        rw [mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by norm_num : (25 : ℝ) ≤ (146/100 : ℝ) ^ 10)
            (pow_le_pow_right₀ hb (le_of_not_gt h₃))) h
    · rw [ite_eq_right h₂, mul_zero, ite_eq_left (by omega : degree i < 10)]
      positivity
  have hr := ordered_with_credit hβ (by decide : 6 ≤ 12) 25 93.8 (by norm_num) _ he
  have ht := sum_bound _ _ (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 15.32) hz h₈
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < (2*93.8-25)*25)
  refine (le_add_of_nonneg_right (pairs_nonneg _ _)).trans (hr.trans (ht.trans ?_))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

open Aperanton.SpinExpansionOfTheCutLayerOfSU2 (cf)
open Aperanton.CentredQuantityAtARaisedTimeCoupling4D (cf_nonneg)
open Aperanton.CentredFormsOfTwoExpansionsOverTheSameFunctions4D (cenForm_rankOne_sum_le)
open Aperanton.VanishingInTheSpinExpansionOfTheLayerOfSU2
open Aperanton.SecondRungOfSU2FromARaisedTimeCoupling4D (four_le_card_of_not_pendant)

/-- Keep the entire raised layer, including the vacuum and the four-link walks. -/
def fullRaise (β : ℝ) (N : ℕ) (i : Choice N) : ℝ :=
  (146 / 100 : ℝ) ^ degree i * cf β i

def raisedLayer (β : ℝ) (N : ℕ) (V W : Link3D M4 → SU2Group) : ℝ :=
  ∑ i : Choice N, fullRaise β N i * (ft i V * ft i W)

/-- Remove the constant matrix entry before using the estimate at the raised weight.
The two one-sided means are computed with the same spatial Wilson weight. -/
theorem raised_credit (β : ℝ) (N : ℕ) :
    pairs β (fullRaise β N) +
      (wint μ₄ (density β) (rowMean μ₄ (density β) (raisedLayer β N))) ^ 2 ≤
    mass β ^ 2 * dblInt μ₄ (density β)
      (fun V W ↦ raisedLayer β N V W * raisedLayer β N V W) := by
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hρ : Continuous (density β) := continuous_spatW SU2Group hw
  have hn : ∀ V, 0 ≤ density β V :=
    spatW_nonneg SU2Group (w := wilsonP χ β) (fun _ _ ↦ (Real.exp_pos _).le)
  have hc : Continuous fun p : (Link3D M4 → SU2Group) × (Link3D M4 → SU2Group) ↦
      raisedLayer β N p.1 p.2 :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (((continuous_ft i).comp continuous_fst).mul ((continuous_ft i).comp continuous_snd))
  have h := wint_sq_le μ₄ hρ hn (continuous_rowMean μ₄ hρ (raisedLayer β N) hc)
  have he : pairs β (fullRaise β N) =
      cenForm μ₄ (density β) (raisedLayer β N) (raisedLayer β N) :=
    (cenForm_rankOne_sum_eq_wcov μ₄ hρ (fullRaise β N) ft (fun i ↦ continuous_ft i)).symm
  rw [he]
  unfold cenForm mass
  linarith only [h]

/-- A constant feature is killed by centering. Every other feature sees at least
four powers of the raise on the periodic spatial lattice. -/
theorem four_or_constant (i : Choice N) :
    4 ≤ degree i ∨ ∃ c : ℝ, ∀ V, ft i V = c := by
  by_cases h0 : ∀ e : Link3D M4, (i.1 e : ℕ) = 0
  · exact Or.inr (ft_const_of_spins_zero i h0)
  by_cases hp : Pendant fun e : Link3D M4 ↦ (i.1 e : ℕ)
  · exact Or.inr ⟨0, fun V ↦ ft_eq_zero_of_pendant i hp V⟩
  left
  have ht := four_le_card_of_not_pendant (M := M4) (fun _ ↦ by decide)
    (fun _ ↦ by decide) (fun e ↦ (i.1 e : ℕ)) (not_forall.mp h0) hp
  rw [Finset.card_filter] at ht
  refine ht.trans (Finset.sum_le_sum fun e _ ↦ ?_)
  split <;> omega

/-- The rest from one prefix and the full layer. No classification of the
four-cycles is needed in the support lower bound. -/
theorem all_rest_one_prefix (hβ : 0 ≤ β)
    (hl : pairs β (prefixBelow β N 10) ≤ (0.11226 : ℝ) ^ 2 * mass β ^ 4)
    (hf : pairs β (fullRaise β N) ≤ (4.557 : ℝ) ^ 2 * mass β ^ 4) :
    pairs β (restCoef β N) ≤ 0.041717 * mass β ^ 4 := by
  have hb : (1 : ℝ) ≤ 146/100 := by norm_num
  let y : Choice N → ℝ := fun i ↦ fullRaise β N i + 39.46 * prefixBelow β N 10 i
  have hw : ∀ p, Continuous (wilsonP χ β p) := fun p ↦ continuous_wilsonP β p
  have hρ : Continuous (density β) := continuous_spatW SU2Group hw
  have he (i : Choice N) :
      44 * restCoef β N i ≤ 1 * y i ∨ ∃ c : ℝ, ∀ V, ft i V = c := by
    rcases four_or_constant i with hi | hi
    · left
      have hr : restCoef β N i ≤ cf β i := by
        unfold restCoef
        split
        · exact cf_nonneg hβ i
        · exact le_rfl
      have hn := restCoef_nonneg hβ N i
      have hx := mul_le_mul_of_nonneg_left hr (by positivity :
        (0 : ℝ) ≤ (146/100 : ℝ) ^ degree i)
      dsimp only [y, fullRaise, prefixBelow]
      split
      · have ht : (4.54 : ℝ) ≤ (146/100 : ℝ) ^ degree i :=
          le_trans (by norm_num : (4.54 : ℝ) ≤ (146/100 : ℝ) ^ 4)
            (pow_le_pow_right₀ hb hi)
        linarith only [hx, mul_le_mul_of_nonneg_right ht hn]
      · next hj =>
        have ht : (44 : ℝ) ≤ (146/100 : ℝ) ^ degree i :=
          le_trans (by norm_num : (44 : ℝ) ≤ (146/100 : ℝ) ^ 10)
            (pow_le_pow_right₀ hb (le_of_not_gt hj))
        linarith only [hx, mul_le_mul_of_nonneg_right ht hn]
    · exact Or.inr hi
  have hh := cenForm_rankOne_sum_le μ₄ hρ (fun i ↦ 44 * restCoef β N i) y ft
    (fun i ↦ continuous_ft i) (c := 1)
    (fun i ↦ mul_nonneg (by norm_num) (restCoef_nonneg hβ N i)) he
  rw [cenForm_rankOne_sum_eq_wcov μ₄ hρ _ ft (fun i ↦ continuous_ft i),
    cenForm_rankOne_sum_eq_wcov μ₄ hρ y ft (fun i ↦ continuous_ft i), one_pow, one_mul] at hh
  have ht := sum_bound _ _ (by norm_num) (by norm_num)
    (by norm_num : (0 : ℝ) ≤ 39.46) hf hl
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 44 ^ 2)
  rw [scale_pairs]
  refine hh.trans (ht.trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem all_rest_from_raw (hβ : 0 ≤ β)
    (hl : pairs β (prefixBelow β N 10) ≤ (0.11226 : ℝ) ^ 2 * mass β ^ 4)
    (hsq : dblInt μ₄ (density β)
      (fun V W ↦ raisedLayer β N V W * raisedLayer β N V W) ≤ 23.7084 * mass β ^ 2)
    (ha : 1.716 * mass β ^ 2 ≤
      wint μ₄ (density β) (rowMean μ₄ (density β) (raisedLayer β N))) :
    pairs β (restCoef β N) ≤ 0.041717 * mass β ^ 4 := by
  refine all_rest_one_prefix hβ hl ?_
  have ha' := pow_le_pow_left₀ (by positivity) ha 2
  have hu := mul_le_mul_of_nonneg_left hsq (sq_nonneg (mass β))
  linarith only [raised_credit β N, ha', hu, show 0 ≤ mass β ^ 4 by positivity]

/-- Use uncentered second moments and one prefix to reach the second coupling. -/
theorem su2_second_rung_of_one_prefix_and_raw
    (hl : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      pairs β (prefixBelow β N 10) ≤ (0.11226 : ℝ) ^ 2 * mass β ^ 4)
    (hsq : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      dblInt μ₄ (density β)
        (fun V W ↦ raisedLayer β N V W * raisedLayer β N V W) ≤ 23.7084 * mass β ^ 2)
    (ha : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ N : ℕ,
      1.716 * mass β ^ 2 ≤ wint μ₄ (density β) (rowMean μ₄ (density β) (raisedLayer β N))) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_other_choices_mirrors fun β h₁ h₂ N ↦ ?_
  have hβ : 0 ≤ β := by linarith only [h₁]
  exact (all_rest_from_raw hβ (hl β h₁ h₂ N) (hsq β h₁ h₂ N) (ha β h₁ h₂ N)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

open Aperanton.CutLayerLessTheFourLinkWalks4D (walkJ walkLinks walkJ_val_of_mem
  walkJ_val_of_not_mem)

/-- Change only the ambient cutoff, keeping labels and matrix entries together. -/
private def moveChoice (K : ℕ) (i : Choice N) : Choice K :=
  if h : ∀ e, (i.1 e : ℕ) < K + 2 then
    ⟨fun e ↦ ⟨(i.1 e : ℕ), h e⟩, i.2⟩
  else ⟨fun _ ↦ ⟨0, by omega⟩, (fun _ ↦ (0, 0)), false⟩

private lemma move_inj (K : ℕ) {i j : Choice N}
    (hi : ∀ e, (i.1 e : ℕ) < K + 2) (hj : ∀ e, (j.1 e : ℕ) < K + 2)
    (he : moveChoice K i = moveChoice K j) : i = j := by
  unfold moveChoice at he
  rw [dite_eq_left hi, dite_eq_left hj] at he
  apply Sigma.ext
  · exact funext fun e ↦ Fin.ext (congrArg (@Fin.val (K + 2)) (congrFun (Sigma.mk.inj he).1 e))
  · exact (Sigma.mk.inj he).2

private lemma move_data (K : ℕ) (β : ℝ) {i : Choice N}
    (hi : ∀ e, (i.1 e : ℕ) < K + 2) :
    ft (moveChoice K i) = ft i ∧ degree (moveChoice K i) = degree i ∧
      restCoef β K (moveChoice K i) = restCoef β N i := by
  classical
  have ha : (moveChoice K i).1 ∈ Set.range (walkJ K) ↔ i.1 ∈ Set.range (walkJ N) := by
    have h (e : Link3D M4) : ((moveChoice K i).1 e : ℕ) = (i.1 e : ℕ) := by
      unfold moveChoice
      rw [dite_eq_left hi]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, funext fun e ↦ Fin.ext ?_⟩
      rw [← h e, ← hw]
      by_cases he : e ∈ walkLinks w
      · rw [walkJ_val_of_mem he, walkJ_val_of_mem he]
      · rw [walkJ_val_of_not_mem he, walkJ_val_of_not_mem he]
    · rintro ⟨w, hw⟩
      refine ⟨w, funext fun e ↦ Fin.ext ?_⟩
      rw [h e, ← hw]
      by_cases he : e ∈ walkLinks w
      · rw [walkJ_val_of_mem he, walkJ_val_of_mem he]
      · rw [walkJ_val_of_not_mem he, walkJ_val_of_not_mem he]
  simp only [restCoef, ha]
  unfold moveChoice
  rw [dite_eq_left hi]
  exact ⟨rfl, rfl, rfl⟩

private theorem pairs_subsum {K : ℕ} (s : Finset (Choice N)) (x : Choice N → ℝ)
    (y : Choice K → ℝ) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, i ∉ s → x i = 0)
    (hi : ∀ i ∈ s, ∀ e, (i.1 e : ℕ) < K + 2)
    (he : ∀ i ∈ s, x i = y (moveChoice K i)) :
    pairs β x ≤ pairs β y := by
  classical
  have hin : Set.InjOn (moveChoice K) (s : Set (Choice N)) :=
    fun _ h _ k ↦ move_inj K (hi _ h) (hi _ k)
  have nn (i j : Choice K) :
      0 ≤ y i * y j * wcov μ₄ (density β) (ft i) (ft j) ^ 2 :=
    mul_nonneg (mul_nonneg (hy _) (hy _)) (sq_nonneg _)
  unfold pairs
  rw [← Finset.sum_subset (f := fun i ↦ ∑ j : Choice N,
    x i * x j * wcov μ₄ (density β) (ft i) (ft j) ^ 2)
    (Finset.subset_univ s) (fun i _ h ↦ by simp [hs i h])]
  refine Finset.sum_le_sum_of_injOn (moveChoice K) hin (Finset.subset_univ _) ?_
    (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ nn i j)
  intro i h
  rw [← Finset.sum_subset (f := fun j ↦ x i * x j * wcov μ₄ (density β) (ft i) (ft j) ^ 2)
    (Finset.subset_univ s) (fun j _ hj ↦ by simp [hs j hj])]
  refine Finset.sum_le_sum_of_injOn (moveChoice K) hin (Finset.subset_univ _) ?_
    (fun j _ _ ↦ nn _ j)
  intro j hj
  rw [he i h, he j hj, (move_data K β (hi i h)).1, (move_data K β (hi j hj)).1]

set_option maxRecDepth 4096 in
/-- The prefix can always be checked at a single cutoff. -/
theorem prefix_single_cut (hβ : 0 ≤ β) (N K k : ℕ) (hk : k ≤ K + 2) :
    pairs β (prefixBelow β N k) ≤ pairs β (prefixBelow β K k) := by
  let s := Finset.univ.filter fun i : Choice N ↦ degree i < k
  have hi (i : Choice N) (h : i ∈ s) (e : Link3D M4) : (i.1 e : ℕ) < K + 2 := by
    have hle : (i.1 e : ℕ) ≤ degree i := by
      unfold degree
      exact Finset.single_le_sum (f := fun j ↦ (i.1 j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ e)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Finset.mem_filter.mp h).2 hk)
  refine pairs_subsum (β := β) s (prefixBelow β N k) (prefixBelow β K k) ?_ ?_ hi ?_
  · intro i
    unfold prefixBelow
    split
    · exact restCoef_nonneg hβ K i
    · exact le_rfl
  · intro i h
    have hn : ¬ degree i < k := fun ha ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)
    exact ite_eq_right hn
  · intro i h
    obtain ⟨_, hd, hr⟩ := move_data K β (hi i h)
    unfold prefixBelow
    rw [hd, hr]

set_option maxRecDepth 4096 in
theorem rest_cut_mono (hβ : 0 ≤ β) {K : ℕ} (hk : N ≤ K) :
    pairs β (restCoef β N) ≤ pairs β (restCoef β K) := by
  have hi (i : Choice N) (e : Link3D M4) : (i.1 e : ℕ) < K + 2 :=
    lt_of_lt_of_le (i.1 e).isLt (Nat.add_le_add_right hk 2)
  exact pairs_subsum (β := β) Finset.univ (restCoef β N) (restCoef β K) (restCoef_nonneg hβ K)
    (fun i h ↦ (h (Finset.mem_univ i)).elim) (fun i _ ↦ hi i)
    (fun i _ ↦ (move_data K β (hi i)).2.2.symm)

/-- A single finite prefix at labels zero through nine. For the raw transfer
and its constant entry the cutoff must be common and arbitrarily large,
after fixing the coupling. No interchange of the two quantifiers is needed. -/
theorem su2_second_rung_single_cut_and_cofinal_raw
    (hl : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 →
      pairs β (prefixBelow β 8 10) ≤ (0.11226 : ℝ) ^ 2 * mass β ^ 4)
    (hr : ∀ β : ℝ, 48890 / 100000 ≤ β → β ≤ 48892 / 100000 → ∀ n : ℕ, ∃ K : ℕ, n ≤ K ∧
      dblInt μ₄ (density β)
        (fun V W ↦ raisedLayer β K V W * raisedLayer β K V W) ≤ 23.7084 * mass β ^ 2 ∧
      1.716 * mass β ^ 2 ≤ wint μ₄ (density β) (rowMean μ₄ (density β) (raisedLayer β K))) :
    ColdCoupling (swapDefect4D SU2Group (su2Car).wilsonPlaq)
      (carrierTwoLoopStep su2Car (carrierTwoLoopStep su2Car (1 / 10))) := by
  refine su2_second_rung_of_other_choices_mirrors fun β h₁ h₂ N ↦ ?_
  have hβ : 0 ≤ β := by linarith only [h₁]
  obtain ⟨K, hK, hu, ha⟩ := hr β h₁ h₂ N
  have hp := (prefix_single_cut hβ K 8 10 (by decide)).trans (hl β h₁ h₂)
  exact (rest_cut_mono hβ hK).trans ((all_rest_from_raw hβ hp hu ha).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

/-- The original per-face exponential through degree twelve. -/
def faceTwelve (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 13, x ^ j / (j.factorial : ℝ)

private theorem faceTwelve_bound {x : ℝ} (hx : |x| ≤ 1) :
    0 < faceTwelve x ∧ Real.exp x ≤ Real.exp (1 / 1000000000) * faceTwelve x ∧
      faceTwelve x ≤ Real.exp (1 / 1000000000) * Real.exp x := by
  have e : |Real.exp x - faceTwelve x| ≤ 1 / 5000000000 := by
    refine (Real.exp_bound hx (by decide : 0 < 13)).trans ?_
    have hm : |x| ^ 13 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have hl : (1 : ℝ) / 3 ≤ Real.exp x := by
    have hu : Real.exp (-x) ≤ 3 := (Real.exp_le_exp.mpr
      (by linarith only [(abs_le.mp hx).1] : -x ≤ 1)).trans
        (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h := mul_le_mul_of_nonneg_right hu (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  obtain ⟨el, er⟩ := abs_le.mp e
  have hp : 0 < faceTwelve x := by linarith
  have he := Real.add_one_le_exp (1 / 1000000000)
  exact ⟨hp, by linarith only [hl, er, mul_le_mul_of_nonneg_right he hp.le],
    by linarith only [hl, el, mul_le_mul_of_nonneg_right he (Real.exp_pos x).le]⟩

/-- A single configuration is used throughout the product, including across
the time seam of period two. -/
def taylorTotal (β : ℝ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] : ℝ :=
  ∫ U : Link4D B → SU2Group, ∏ p : Plaquette4D B,
    faceTwelve (β * χ (plaquetteHolonomy4D U p)) ∂(linkHaar4D SU2Group B)

/-- Both sides of the relative estimate, before any half/full division. -/
theorem taylorTotal_error (hβ : |β| ≤ 1 / 2) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] :
    0 < taylorTotal β B ∧
    |Real.log (wilsonPartition4D SU2Group χ β B) - Real.log (taylorTotal β B)| ≤
      (Fintype.card (Plaquette4D B) : ℝ) * (1 / 1000000000) := by
  let x (U : Link4D B → SU2Group) (p : Plaquette4D B) := β * χ (plaquetteHolonomy4D U p)
  have hc := continuous_charPlaq SU2Group su2FundRep
  have hx (U : Link4D B → SU2Group) (p : Plaquette4D B) : |x U p| ≤ 1 := by
    have h : |χ (plaquetteHolonomy4D U p)| ≤ 2 := by
      simpa using abs_charPlaq_le_dim SU2Group su2FundRep (plaquetteHolonomy4D U p)
    unfold x
    rw [abs_mul]
    exact (mul_le_mul hβ h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hi : Integrable (fun U : Link4D B → SU2Group ↦
      ∏ p : Plaquette4D B, faceTwelve (x U p)) (linkHaar4D SU2Group B) := by
    apply integrable_continuous_linkHaar4D
    refine continuous_finsetProd _ fun p _ ↦ ?_
    have hp : Continuous (fun U ↦ x U p) :=
      continuous_const.mul (hc.comp (continuous_plaquetteHolonomy4D SU2Group p))
    unfold faceTwelve
    exact continuous_finsetSum _ fun j _ ↦ (hp.pow j).div_const _
  have hw := integrable_continuous_linkHaar4D SU2Group (continuous_wilsonBoltzmann4D
    SU2Group (N := B) hc β)
  let d := (Fintype.card (Plaquette4D B) : ℝ) * (1 / 1000000000)
  have hm (U : Link4D B → SU2Group) : wilsonBoltzmann4D χ β U =
      ∏ p : Plaquette4D B, Real.exp (x U p) := by
    rw [← Real.exp_sum]
    unfold x wilsonBoltzmann4D wilsonAction4D
    rw [Finset.mul_sum]
  have hprod : (∏ _ : Plaquette4D B, Real.exp (1 / 1000000000)) = Real.exp d := by
    rw [← Real.exp_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ha : wilsonPartition4D SU2Group χ β B ≤ Real.exp d * taylorTotal β B := by
    unfold wilsonPartition4D taylorTotal
    rw [← integral_const_mul]
    refine integral_mono hw (hi.const_mul _) fun U ↦ ?_
    change wilsonBoltzmann4D χ β U ≤ Real.exp d * ∏ p : Plaquette4D B, faceTwelve (x U p)
    rw [hm, ← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le)
      (fun p _ ↦ (faceTwelve_bound (hx U p)).2.1)
  have hb : taylorTotal β B ≤ Real.exp d * wilsonPartition4D SU2Group χ β B := by
    unfold wilsonPartition4D taylorTotal
    rw [← integral_const_mul]
    refine integral_mono hi (hw.const_mul _) fun U ↦ ?_
    change (∏ p : Plaquette4D B, faceTwelve (x U p)) ≤ Real.exp d * wilsonBoltzmann4D χ β U
    rw [hm, ← hprod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ (faceTwelve_bound (hx U p)).1.le)
      (fun p _ ↦ (faceTwelve_bound (hx U p)).2.2)
  have hw0 := wilsonPartition4D_pos SU2Group hc β B
  have ht : 0 < taylorTotal β B :=
    pos_of_mul_pos_right (hw0.trans_le ha) (Real.exp_pos d).le
  have h₁ := Real.log_le_log hw0 ha
  have h₂ := Real.log_le_log ht hb
  rw [Real.log_mul (Real.exp_pos d).ne' ht.ne', Real.log_exp] at h₁
  rw [Real.log_mul (Real.exp_pos d).ne' hw0.ne', Real.log_exp] at h₂
  dsimp only [d] at h₁ h₂
  exact ⟨ht, abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩⟩

/-- The two original periodic boxes, with the negative full term kept. -/
theorem original_two_periods_error (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) :
    |swapDefect4D SU2Group χ β 2 -
      (2 * Real.log (taylorTotal β (boxHalf4D 2)) - Real.log (taylorTotal β (boxFull4D 2)))| ≤
        0.000003072 := by
  have h : |β| ≤ 1 / 2 := by rwa [abs_of_nonneg hβ]
  have hH := (taylorTotal_error h (boxHalf4D 2)).2
  have hF := (taylorTotal_error h (boxFull4D 2)).2
  rw [card_plaquette4D_half] at hH
  rw [card_plaquette4D_full] at hF
  unfold swapDefect4D
  rw [dite_eq_left (by decide : 0 < (2 : ℕ)), max_eq_left hβ]
  rw [abs_le] at hH hF ⊢
  constructor <;> linarith only [hH.1, hH.2, hF.1, hF.2]

end

end Aperanton.RaisedWilsonPairs4D
