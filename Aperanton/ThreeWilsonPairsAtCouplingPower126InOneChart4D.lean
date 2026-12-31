/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.LawOfTheDifferenceOfTwoCurvatureComponentsOfSU2AtTheScaleOfTheLattice4D

/-!
# A shorter chart for three actual SU(2) Wilson pairs

Reprice the simultaneous Wick and projection estimates. The smoothed term
costs six powers of the chart radius divided by beta. Balancing it with
one inverse radius costs seven powers. Radius t^18 retains t^-9 after
the square root, leaving one inverse power after physical rescaling.
The constants include both contact terms.
-/

namespace Aperanton.ThreeWilsonPairsAtCouplingPower126InOneChart4D

open Aperanton Aperanton.Peristrophe Aperanton.Klitys Aperanton.Psychrotes
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.TheConditionalDivergenceOfWilsonCurvatureInOneAxialFrame4D
  (lengthBound thirdBound thirdBound_nn fluxBound)
open Aperanton.TheSignedBianchiEstimateForConditionalWilsonCurvature4D (bianchiCost)
open Aperanton.TheLaplacianOfTheCenteredConditionalWilsonTwoPointFunction4D
  (width atSite divCost cycleCost)
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (smoothingCost)
open Aperanton.CubicResponseOfAnAxialPlaquetteAverageInTheWilsonLaw4D
  (productPrice secondPrice changePrice)
open Aperanton.WickEstimateForTwoWilsonPlaquettesInAnAxialChart4D (mixConstant)
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (freeError projectionPrice)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D (Scale)
open Aperanton.WickEstimateForFourSignedWilsonCurrentsOfTwoColoursInAnAxialChart4D
  (framePrice localPrice tripleRowPrice crossRowPrice tripleTail crossTail tripleLapPrice
    tripleContactPrice crossLapPrice crossContactPrice)
open Aperanton.GaugeCurvatureDualAndStress4D
  (plaqDualPseudoscalarField plaqStressTensorField)
open Aperanton.DialIdentityOfTheMeansAndTheCovariancesOfWilsonsMeasureAndOfTheCubeField4D
  (wCov)
open Aperanton.PairOfTwoCornerBilinearsAndTheLatticeProjection4D
  (lawCov cornerPrice bilPairCost)
open Aperanton.PairOfTwoWordsOfCornerBilinears4D

open Aperanton.TheFourthMomentOfAWilsonShellAverageByLines4D (lineLength)
open Aperanton.LawOfTheDifferenceOfTwoCurvatureComponents4D
open Aperanton.IdentityCoverVarianceFloorsAndContinuumSO4Discharge4D (ivfsWeylCurvDiff)

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {t : ℕ} {β : ℝ}
local notation "c₀" => (fun _ : Fin 4 ↦ false)

def outer (t : ℕ) := t ^ 18
def reach (t : ℕ) := 6 * outer t

theorem coupling_inv (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) : Scale t (-126) β⁻¹ 1 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  refine ⟨ht',by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat]
  exact inv_anti₀ (by positivity) hb

theorem outer_scale (ht : 1 ≤ t) : Scale t 18 (outer t) 1 := by
  have h := (Scale.radius ht).pow 18
  rw [one_pow,one_mul] at h
  rw [outer,Nat.cast_pow]
  exact h

theorem width_scale (ht : 1 ≤ t) : Scale t 18 (width (reach t)) 16 := by
  have h := (((outer_scale ht).left 6 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 4 by norm_num)).up 18 (by decide))
  unfold width reach
  push_cast
  rw [show (16 : ℝ) = 2 * (6 * 1) + 4 by norm_num]
  exact h

theorem len_scale (ht : 1 ≤ t) :
    Scale t 18 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach t)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 16) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((width_scale ht).left 4 (by norm_num)).add
    ((Scale.fixed ht zero_le_one).up 18 (by decide))

theorem flux_length (ht : 1 ≤ t) :
    Scale t 18 (lengthBound (width (reach t))) (lengthBound 16) := by
  unfold lengthBound
  push_cast
  exact ((width_scale ht).left 8 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 5 by norm_num)).up 18 (by decide))

theorem flux_scale (ht : 1 ≤ t) :
    Scale t 36 (fluxBound (width (reach t))) (fluxBound 16) :=
  (((flux_length ht).pow 2).left 9216 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)

theorem div_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (divCost β (width (reach t))) (divCost 1 16) := by
  have h := coupling_inv ht hb
  have h₁ := ((flux_scale ht).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-90) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach t)) = 2 * fluxBound (width (reach t)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 16 = 2 * fluxBound 16 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

theorem cycle_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (cycleCost β (width (reach t))) (cycleCost 1 16) := by
  have h : Scale t 36 (bianchiCost (width (reach t))) (bianchiCost 16) :=
    ((Scale.fixed ht (show (0 : ℝ) ≤ 1440 by norm_num)).up 36 (by decide)).add
      ((((len_scale ht).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)).mul (coupling_inv ht hb))

theorem product_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

theorem second_nn : 0 ≤ secondPrice := by
  unfold secondPrice
  positivity

theorem reciprocal (ht : 1 ≤ t) : Scale t (-18) (outer t : ℝ)⁻¹ 1 := by
  refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat,outer,Nat.cast_pow]

theorem smooth_scale (ht : 1 ≤ t) {x c : ℝ} (h : Scale t (-90) x c) :
    Scale t (-18) (smoothingCost (outer t) x) (smoothingCost 1 c) := by
  unfold smoothingCost
  rw [Nat.cast_one]
  exact (((((outer_scale ht).pow 2).div 2 (by norm_num)).pow 2).mul h).up _ (by decide)

/-! ## Section 2. The prices of the Wick estimate for four currents on the window -/

theorem free_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-18) (freeError β (reach t) (outer t)) (freeError 1 6 1) := by
  have h : Scale t (-90) (projectionPrice β (width (reach t))) (projectionPrice 1 16) :=
    ((div_scale ht hb).left 32 (by norm_num)).add ((cycle_scale ht hb).left 128 (by norm_num))
  have h₁ : Scale t (-18) (mixConstant / outer t) (mixConstant / (1 : ℕ)) := by
    rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
    exact (reciprocal ht).left _ (Real.sqrt_nonneg _)
  have h₂ : Scale t (-18) (64 / (outer t : ℝ) ^ 4) (64 / ((1 : ℕ) : ℝ) ^ 4) := by
    simp only [Nat.cast_one,div_eq_mul_inv,← inv_pow,inv_one]
    exact (((reciprocal ht).pow 4).left 64 (by norm_num)).up _ (by decide)
  exact ((h₁.add (h₂.left 4 (by norm_num))).left 4 (by norm_num)).add
    ((smooth_scale ht h).left 2 (by norm_num))

/-- The price of a change of frames over the coupling. -/
theorem change_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (changePrice (width (reach t)) / β) (changePrice 16 / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact ((((flux_length ht).pow 2).left 256 (by norm_num)).mul
    (Scale.fixed ht thirdBound_nn)).mul (coupling_inv ht hb)

/-- The flux bound over the coupling. -/
theorem fluxOver_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (fluxBound (width (reach t)) / β) (fluxBound 16 / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (flux_scale ht).mul (coupling_inv ht hb)

/-- A fixed number over the square of the coupling. -/
theorem invSq_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) {c : ℝ} (hc : 0 ≤ c) :
    Scale t (-90) (c / β ^ 2) (c / 1 ^ 2) := by
  simp only [div_eq_mul_inv,← inv_pow,inv_one]
  exact (((coupling_inv ht hb).pow 2).left _ hc).up _ (by decide)

/-- A fixed number over the coupling. -/
theorem inv_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) {c : ℝ} (hc : 0 ≤ c) :
    Scale t (-90) (c / β) (c / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact ((coupling_inv ht hb).left _ hc).up _ (by decide)

theorem frame_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (framePrice β (width (reach t))) (framePrice 1 16) := by
  have h36 : (0 : ℝ) ≤ 36 * productPrice := mul_nonneg (by norm_num) product_nn
  unfold framePrice
  exact ((((change_scale ht hb).mul (Scale.fixed ht h36)).up (-90) (by decide)).add
    ((fluxOver_scale ht hb).left _ product_nn)).left 2 (by norm_num)

theorem local_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (localPrice β (width (reach t))) (localPrice 1 16) := by
  unfold localPrice
  exact ((((change_scale ht hb).left 4 (by norm_num)).add
    (invSq_scale ht hb (mul_nonneg second_nn product_nn))).add
      ((div_scale ht hb).left _ product_nn)).left 3 (by norm_num)

theorem tripleRow_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (tripleRowPrice β (width (reach t))) (tripleRowPrice 1 16) := by
  unfold tripleRowPrice
  exact ((((frame_scale ht hb).add (local_scale ht hb)).add (local_scale ht hb)).add
    (local_scale ht hb)).left 4 (by norm_num)

theorem crossRow_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (crossRowPrice β (width (reach t))) (crossRowPrice 1 16) := by
  have h2 : (0 : ℝ) ≤ 2 * (secondPrice + 1) := by linarith only [second_nn]
  have hs := (inv_scale ht hb h2).left _ product_nn
  unfold crossRowPrice
  exact ((((frame_scale ht hb).add hs).add hs).add (local_scale ht hb)).left 4 (by norm_num)

theorem tripleLap_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (tripleLapPrice β (width (reach t))) (tripleLapPrice 1 16) := by
  unfold tripleLapPrice
  exact ((tripleRow_scale ht hb).left 32 (by norm_num)).add
    ((((cycle_scale ht hb).left _ product_nn).left 16 (by norm_num)).left 128 (by norm_num))

theorem crossLap_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (crossLapPrice β (width (reach t))) (crossLapPrice 1 16) := by
  unfold crossLapPrice
  exact ((crossRow_scale ht hb).left 32 (by norm_num)).add
    ((((cycle_scale ht hb).left _ product_nn).left 4 (by norm_num)).left 128 (by norm_num))

/-- The price of the Wick estimate for four currents of one colour on the window. -/
theorem tripleContact_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-18) (tripleContactPrice β (reach t) (outer t)) (tripleContactPrice 1 6 1) := by
  have h : 0 ≤ tripleTail := by
    have h₁ := product_nn
    unfold tripleTail mixConstant
    positivity
  unfold tripleContactPrice
  rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((reciprocal ht).left _ h).add (smooth_scale ht (tripleLap_scale ht hb))).left 2
    (by norm_num)

/-- The price of the Wick estimate for four currents of two colours on the window. -/
theorem crossContact_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-18) (crossContactPrice β (reach t) (outer t)) (crossContactPrice 1 6 1) := by
  have h : 0 ≤ crossTail := by
    have h₁ := product_nn
    unfold crossTail mixConstant
    positivity
  unfold crossContactPrice
  rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((reciprocal ht).left _ h).add (smooth_scale ht (crossLap_scale ht hb))).left 2
    (by norm_num)

/-! ## Section 3. The cost of the pair of two corner bilinears on the window -/

theorem corner_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-90) (cornerPrice β (reach t)) (cornerPrice 1 6) := by
  unfold cornerPrice
  exact (change_scale ht hb).left 9 (by norm_num)

theorem bil_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    Scale t (-9) (bilPairCost β (reach t) (outer t)) (bilPairCost 1 6 1) := by
  have h9 : (0 : ℝ) ≤ 9 * productPrice := mul_nonneg (by norm_num) product_nn
  have hc := corner_scale ht hb
  have h₁ := (Scale.root (e := -9) (tripleContact_scale ht hb)).left 3 (by norm_num)
  have h₂ := (Scale.root (e := -9) (crossContact_scale ht hb)).left 6 (by norm_num)
  have h₃ := (((Scale.root (e := -9) (free_scale ht hb)).mul
    (Scale.fixed ht (show 0 ≤ Real.sqrt productPrice + 2 by positivity))).up
      (-9) (by decide)).left 6 (by norm_num)
  have h₄ := (Scale.root (e := -45)
    ((hc.mul (Scale.fixed ht h9)).left 4 (by norm_num))).up (-9) (by decide)
  have h₅ := (Scale.root (e := -45)
    (((((Scale.fixed ht h9).add (hc.up 0 (by decide))).left 2 (by norm_num)).mul hc).left 4
      (by norm_num))).up (-9) (by decide)
  unfold bilPairCost
  exact ((h₁.add h₂).add h₃).add (h₄.add h₅)

/-- **The cost of the pair of two corner bilinears on the power window.** -/
theorem bil_bound (ht : 1 ≤ t) (hb : (t : ℝ) ^ 126 ≤ β) :
    (t : ℝ) ^ 9 * bilPairCost β (reach t) (outer t) ≤ bilPairCost 1 6 1 := by
  have hh := (bil_scale ht hb).bound
  rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

theorem chart_sizes {M : ℕ} (ht : 2 ≤ t) (hM : 16 * t ^ 18 ≤ M) (hb : (t : ℝ) ^ 126 ≤ β) :
    width (reach t) ≤ M ∧ 1 ≤ outer t ∧ 2 * (4 * t) + 2 * outer t + 1 < reach t ∧
    32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
  have hk : 4 * t ≤ outer t := by
    have h : 4 ≤ t ^ 2 := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_left ht 2)
    refine (Nat.mul_le_mul_right t h).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide : 2 + 1 ≤ 18)
  have hr : 2 * (4 * t) + 2 * outer t + 1 < reach t := by unfold reach; omega
  have hs : width (reach t) ≤ M := by unfold width reach; unfold outer at hk; unfold outer; omega
  have hc : 32 * (lineLength (outer t) : ℝ) ^ 3 ≤ β := by
    have h₂ : (2 : ℝ) ≤ t := by exact_mod_cast ht
    have h₁ : (1 : ℝ) ≤ t := by linarith only [h₂]
    have hl : (lineLength (outer t) : ℝ) ≤ 5 * (t : ℝ) ^ 18 := by
      unfold lineLength outer
      push_cast
      linarith only [one_le_pow₀ h₁ (n := 18)]
    have hv : 4000 ≤ (t : ℝ) ^ 12 :=
      le_trans (by norm_num : (4000 : ℝ) ≤ 2 ^ 12) (pow_le_pow_left₀ (by norm_num) h₂ 12)
    refine le_trans ?_ ((pow_le_pow_right₀ h₁ (show 66 ≤ 126 by decide)).trans hb)
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3,
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (t : ℝ) ^ 54 by positivity)]
  exact ⟨hs,by omega,hr,hc⟩

variable {M m : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "S" => Site4D N

/-- **The pair of two pseudoscalar fields of SU(2) on the power window.** -/
theorem short_pseudo (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 18 ≤ M) (hb : (t : ℝ) ^ 126 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 9 *
        |β ^ 2 * wCov χ β N (plaqDualPseudoscalarField χ (atSite z x))
          (plaqDualPseudoscalarField χ z) - wordKernel pseudoWord pseudoWord x| ≤
      bilPairCost 1 6 1 / 16 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := pseudoscalar_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 9)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bil_bound (by omega) hb) (by norm_num)

/-- **The pair of two components `(0, 1)` of the stress field of SU(2) on the power
window.** -/
theorem short_stress (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 18 ≤ M) (hb : (t : ℝ) ^ 126 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 9 *
        |β ^ 2 * wCov χ β N (plaqStressTensorField χ 0 1 (atSite z x))
          (plaqStressTensorField χ 0 1 z) - wordKernel offWord offWord x| ≤
      bilPairCost 1 6 1 / 16 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := offdiag_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 9)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bil_bound (by omega) hb) (by norm_num)

theorem short_difference {t : ℕ} (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 18 ≤ M) (hb : (t : ℝ) ^ 126 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 9 *
        |β ^ 2 * wCov χ β N (ivfsWeylCurvDiff su2FundRep (atSite z x))
          (ivfsWeylCurvDiff su2FundRep z) - cornerWordKernel c₀ c₀ diffWord diffWord x| ≤
      16 * bilPairCost 1 6 1 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := diff_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 9)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bil_bound (show 1 ≤ t by omega) hb) (by norm_num)

end
end Aperanton.ThreeWilsonPairsAtCouplingPower126InOneChart4D
