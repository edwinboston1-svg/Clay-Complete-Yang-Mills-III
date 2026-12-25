/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PairOfTwoWordsOfCornerBilinearsOfSU2InOneChartWithItsKernel4D
import Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D

/-!
# The scale of the pair of two words of corner bilinears of SU(2) on the power window

Namespace `Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The power window of root 1800: a number `t ≥ 2`, an even side `M ≥ 16 t³⁶`, a coupling
`β ≥ t³⁰⁰`, the chart radius `reach t = 6 t³⁶`, the smoothing radius `outer t = t³⁶` and the
displacements of sup norm below `8 t`; the calculus `Scale t e x c` of that window (`x ≤ c tᵉ`
with `c` the value at `t = 1`, `β = 1`); the prices of the Wick estimate for four currents
(root 2501), the frame price `cornerPrice` and the cost `bilPairCost` of the pair of two corner
bilinears; the pair of two words in one chart (`word_pair`, the module before this one).

## What it proves

* `frame_scale`, `local_scale`, `tripleRow_scale`, `crossRow_scale`, `tripleLap_scale`,
  `crossLap_scale`: each price of root 2501 on the chart box of the window is at most its
  value at `β = 1` on the box of side `16`, times `t⁻²²⁸`.
* `tripleContact_scale`, `crossContact_scale`: the two prices of the Wick estimate for four
  currents on the window are at most their values at `(1, 6, 1)` times `t⁻³⁶`.
* `corner_scale`, `bil_scale`, `bil_bound`: `cornerPrice` at most its value at `(1, 6)` times
  `t⁻²²⁸`, and

      t¹⁸ · bilPairCost β (reach t) (outer t) ≤ bilPairCost 1 6 1.

* `all_word_pairs`: THE PAIR OF TWO WORDS ON THE POWER WINDOW. For two words `w`, `w'`, every
  site `z` and every displacement `x` of sup norm below `8 t`:

      t¹⁸ · |lawCov (wordField w at z + x) (wordField w' at z) - wordKernel w w' x| ≤
        wordSize w · wordSize w' · bilPairCost 1 6 1.

* `all_pseudoscalar_pairs`, `all_offdiag_pairs`: for the pseudoscalar field and for the
  component `(0, 1)` of the stress field, `t¹⁸` times the distance of `β² wCov` from the kernel
  is at most `bilPairCost 1 6 1 / 16`.

## The constants at the values their hypotheses force

`bilPairCost 1 6 1` is a fixed number, the cost at the coupling `1` in the chart of radius `6`
with the smoothing radius `1`. It holds the constant of the fourth moment on lines under two
square roots (`lineConstant = 5¹⁴ · 9 · 64⁴ · cutConstant`, `cutConstant = 16 e⁵⁴`, about
`4.2 · 10⁴²`; `mixConstant` about `2.4 · 10²²`): the two prices of the four-current estimate
are about `1.1 · 10²⁶` and `2.7 · 10²⁵`, and the cost is of the order `10¹⁴`. The kernels are
of the order `|x|⁻⁸`, so at the displacements `t ≤ |x| ≤ 8 t` the error `t⁻¹⁸` against a
kernel that does not vanish is a relative error of the order `10¹⁵ t⁻¹⁰`: under one from `t`
of the order `35` on, and `t⁻¹⁰` in the scale, as for the pair of two cube fields (root 1800).

## The controls

The same calculus gives `pair_scale` of root 1800 for the cost of the cube pair; the prices of
the four-current estimate carry one more factor of the frame change and scale by the same
exponents. At `t = 1` the two sides of `bil_bound` are the same number.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), the argument
`hfb` of the end theorems: its conjuncts 41 and 42. The pair of two pseudoscalar fields and of
two components `(0, 1)` of the stress field at the scale of the lattice is its kernel up to
`t⁻¹⁸` on the window. It concludes no clause of the tower statement.
-/

namespace Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D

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
open Aperanton.TheSignedWilsonPairAndTheLatticeProjection4D (freeError)
open Aperanton.UniformApproximationOfTheWilsonShellEnergyByTheHarmonicKernel4D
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

set_option autoImplicit false
noncomputable section

local notation "G₂" => SU2Group
local notation "χ" => charPlaq G₂ su2FundRep
variable {t : ℕ} {β : ℝ}

/-! ## Section 1. The sizes of the chart of the window -/

theorem outer_scale (ht : 1 ≤ t) : Scale t 36 (outer t) 1 := by
  have h := (Scale.radius ht).pow 36
  rw [one_pow,one_mul] at h
  rw [outer,Nat.cast_pow]
  exact h

theorem width_scale (ht : 1 ≤ t) : Scale t 36 (width (reach t)) 16 := by
  have h := (((outer_scale ht).left 6 (by norm_num)).left 2 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 4 by norm_num)).up 36 (by decide))
  unfold width reach
  push_cast
  rw [show (16 : ℝ) = 2 * (6 * 1) + 4 by norm_num]
  exact h

theorem len_scale (ht : 1 ≤ t) :
    Scale t 36 (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length (width (reach t)))
      (TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length 16) := by
  unfold TheSignedBianchiEstimateForConditionalWilsonCurvature4D.length
  push_cast
  exact ((width_scale ht).left 4 (by norm_num)).add
    ((Scale.fixed ht zero_le_one).up 36 (by decide))

theorem flux_length (ht : 1 ≤ t) :
    Scale t 36 (lengthBound (width (reach t))) (lengthBound 16) := by
  unfold lengthBound
  push_cast
  exact ((width_scale ht).left 8 (by norm_num)).add
    ((Scale.fixed ht (show (0 : ℝ) ≤ 5 by norm_num)).up 36 (by decide))

theorem flux_scale (ht : 1 ≤ t) :
    Scale t 72 (fluxBound (width (reach t))) (fluxBound 16) :=
  (((flux_length ht).pow 2).left 9216 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)

theorem div_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (divCost β (width (reach t))) (divCost 1 16) := by
  have h := Scale.inv ht hb
  have h₁ := ((flux_scale ht).left 2 (by norm_num)).mul h
  have h₂ := ((h.pow 2).left (128 / Real.exp 1 ^ 2) (by positivity)).up (-228) (by decide)
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  rw [show divCost β (width (reach t)) = 2 * fluxBound (width (reach t)) * β⁻¹ +
        128 / Real.exp 1 ^ 2 * (β⁻¹) ^ 2 by unfold divCost; field_simp,
      show divCost 1 16 = 2 * fluxBound 16 * 1 + 128 / Real.exp 1 ^ 2 * 1 ^ 2 by
        unfold divCost; ring]
  exact h₁.add h₂

theorem cycle_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (cycleCost β (width (reach t))) (cycleCost 1 16) := by
  have h : Scale t 72 (bianchiCost (width (reach t))) (bianchiCost 16) :=
    ((Scale.fixed ht (show (0 : ℝ) ≤ 1440 by norm_num)).up 72 (by decide)).add
      ((((len_scale ht).pow 2).left 16 (by norm_num)).left 596 (by norm_num))
  unfold cycleCost
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((h.left 4 (by norm_num)).mul (Scale.fixed ht thirdBound_nn)).mul (Scale.inv ht hb))

theorem product_nn : 0 ≤ productPrice := by
  unfold productPrice secondPrice
  positivity

theorem second_nn : 0 ≤ secondPrice := by
  unfold secondPrice
  positivity

theorem reciprocal (ht : 1 ≤ t) : Scale t (-36) (outer t : ℝ)⁻¹ 1 := by
  refine ⟨by exact_mod_cast ht,by positivity,zero_le_one,?_⟩
  rw [one_mul,zpow_neg,zpow_ofNat,outer,Nat.cast_pow]

theorem smooth_scale (ht : 1 ≤ t) {x c : ℝ} (h : Scale t (-228) x c) :
    Scale t (-36) (smoothingCost (outer t) x) (smoothingCost 1 c) := by
  unfold smoothingCost
  rw [Nat.cast_one]
  exact (((((outer_scale ht).pow 2).div 2 (by norm_num)).pow 2).mul h).up _ (by decide)

/-! ## Section 2. The prices of the Wick estimate for four currents on the window -/

/-- The price of a change of frames over the coupling. -/
theorem change_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (changePrice (width (reach t)) / β) (changePrice 16 / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact ((((flux_length ht).pow 2).left 256 (by norm_num)).mul
    (Scale.fixed ht thirdBound_nn)).mul (Scale.inv ht hb)

/-- The flux bound over the coupling. -/
theorem fluxOver_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (fluxBound (width (reach t)) / β) (fluxBound 16 / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (flux_scale ht).mul (Scale.inv ht hb)

/-- A fixed number over the square of the coupling. -/
theorem invSq_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) {c : ℝ} (hc : 0 ≤ c) :
    Scale t (-228) (c / β ^ 2) (c / 1 ^ 2) := by
  simp only [div_eq_mul_inv,← inv_pow,inv_one]
  exact (((Scale.inv ht hb).pow 2).left _ hc).up _ (by decide)

/-- A fixed number over the coupling. -/
theorem inv_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) {c : ℝ} (hc : 0 ≤ c) :
    Scale t (-228) (c / β) (c / 1) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact ((Scale.inv ht hb).left _ hc).up _ (by decide)

theorem frame_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (framePrice β (width (reach t))) (framePrice 1 16) := by
  have h36 : (0 : ℝ) ≤ 36 * productPrice := mul_nonneg (by norm_num) product_nn
  unfold framePrice
  exact ((((change_scale ht hb).mul (Scale.fixed ht h36)).up (-228) (by decide)).add
    ((fluxOver_scale ht hb).left _ product_nn)).left 2 (by norm_num)

theorem local_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (localPrice β (width (reach t))) (localPrice 1 16) := by
  unfold localPrice
  exact ((((change_scale ht hb).left 4 (by norm_num)).add
    (invSq_scale ht hb (mul_nonneg second_nn product_nn))).add
      ((div_scale ht hb).left _ product_nn)).left 3 (by norm_num)

theorem tripleRow_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (tripleRowPrice β (width (reach t))) (tripleRowPrice 1 16) := by
  unfold tripleRowPrice
  exact ((((frame_scale ht hb).add (local_scale ht hb)).add (local_scale ht hb)).add
    (local_scale ht hb)).left 4 (by norm_num)

theorem crossRow_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (crossRowPrice β (width (reach t))) (crossRowPrice 1 16) := by
  have h2 : (0 : ℝ) ≤ 2 * (secondPrice + 1) := by linarith only [second_nn]
  have hs := (inv_scale ht hb h2).left _ product_nn
  unfold crossRowPrice
  exact ((((frame_scale ht hb).add hs).add hs).add (local_scale ht hb)).left 4 (by norm_num)

theorem tripleLap_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (tripleLapPrice β (width (reach t))) (tripleLapPrice 1 16) := by
  unfold tripleLapPrice
  exact ((tripleRow_scale ht hb).left 32 (by norm_num)).add
    ((((cycle_scale ht hb).left _ product_nn).left 16 (by norm_num)).left 128 (by norm_num))

theorem crossLap_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (crossLapPrice β (width (reach t))) (crossLapPrice 1 16) := by
  unfold crossLapPrice
  exact ((crossRow_scale ht hb).left 32 (by norm_num)).add
    ((((cycle_scale ht hb).left _ product_nn).left 4 (by norm_num)).left 128 (by norm_num))

/-- The price of the Wick estimate for four currents of one colour on the window. -/
theorem tripleContact_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-36) (tripleContactPrice β (reach t) (outer t)) (tripleContactPrice 1 6 1) := by
  have h : 0 ≤ tripleTail := by
    have h₁ := product_nn
    unfold tripleTail mixConstant
    positivity
  unfold tripleContactPrice
  rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((reciprocal ht).left _ h).add (smooth_scale ht (tripleLap_scale ht hb))).left 2
    (by norm_num)

/-- The price of the Wick estimate for four currents of two colours on the window. -/
theorem crossContact_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-36) (crossContactPrice β (reach t) (outer t)) (crossContactPrice 1 6 1) := by
  have h : 0 ≤ crossTail := by
    have h₁ := product_nn
    unfold crossTail mixConstant
    positivity
  unfold crossContactPrice
  rw [Nat.cast_one,div_eq_mul_inv,div_eq_mul_inv,inv_one]
  exact (((reciprocal ht).left _ h).add (smooth_scale ht (crossLap_scale ht hb))).left 2
    (by norm_num)

/-! ## Section 3. The cost of the pair of two corner bilinears on the window -/

theorem corner_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-228) (cornerPrice β (reach t)) (cornerPrice 1 6) := by
  unfold cornerPrice
  exact (change_scale ht hb).left 9 (by norm_num)

theorem bil_scale (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    Scale t (-18) (bilPairCost β (reach t) (outer t)) (bilPairCost 1 6 1) := by
  have h9 : (0 : ℝ) ≤ 9 * productPrice := mul_nonneg (by norm_num) product_nn
  have hc := corner_scale ht hb
  have h₁ := (Scale.root (e := -18) (tripleContact_scale ht hb)).left 3 (by norm_num)
  have h₂ := (Scale.root (e := -18) (crossContact_scale ht hb)).left 6 (by norm_num)
  have h₃ := (((Scale.root (e := -18) (free_scale ht hb)).mul
    (Scale.fixed ht (show 0 ≤ Real.sqrt productPrice + 2 by positivity))).up
      (-18) (by decide)).left 6 (by norm_num)
  have h₄ := (Scale.root (e := -114)
    ((hc.mul (Scale.fixed ht h9)).left 4 (by norm_num))).up (-18) (by decide)
  have h₅ := (Scale.root (e := -114)
    (((((Scale.fixed ht h9).add (hc.up 0 (by decide))).left 2 (by norm_num)).mul hc).left 4
      (by norm_num))).up (-18) (by decide)
  unfold bilPairCost
  exact ((h₁.add h₂).add h₃).add (h₄.add h₅)

/-- **The cost of the pair of two corner bilinears on the power window.** -/
theorem bil_bound (ht : 1 ≤ t) (hb : (t : ℝ) ^ 300 ≤ β) :
    (t : ℝ) ^ 18 * bilPairCost β (reach t) (outer t) ≤ bilPairCost 1 6 1 := by
  have hh := (bil_scale ht hb).bound
  rw [zpow_neg,zpow_ofNat,← div_eq_mul_inv] at hh
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hh)

/-! ## Section 4. The pairs on the power window -/

variable {M m : ℕ} [NeZero M]
local notation "N" => cube4 M
local notation "Ω" => (Link4D N → G₂)
local notation "S" => Site4D N
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

/-- **The pair of two words of corner bilinears on the power window.** -/
theorem all_word_pairs (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t) (hM : 16 * t ^ 36 ≤ M)
    (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4} (hx : infNormZ4 x + 1 ≤ 8 * t)
    (w : Word κ) (w' : Word κ') :
    (t : ℝ) ^ 18 *
        |lawCov β (wordField β w (atSite z x)) (wordField β w' z) - wordKernel w w' x| ≤
      wordSize w * wordSize w' * bilPairCost 1 6 1 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := word_pair he hm hp hw hk hr hc z (x := x) (by omega) w w'
  have hs := bil_bound (show 1 ≤ t by omega) hb
  have hnn : 0 ≤ wordSize w * wordSize w' :=
    mul_nonneg (wordSize_nonneg w) (wordSize_nonneg w')
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hs hnn

/-- **The pair of two pseudoscalar fields of SU(2) on the power window.** -/
theorem all_pseudoscalar_pairs (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 18 *
        |β ^ 2 * wCov χ β N (plaqDualPseudoscalarField χ (atSite z x))
          (plaqDualPseudoscalarField χ z) - wordKernel pseudoWord pseudoWord x| ≤
      bilPairCost 1 6 1 / 16 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := pseudoscalar_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bil_bound (by omega) hb) (by norm_num)

/-- **The pair of two components `(0, 1)` of the stress field of SU(2) on the power
window.** -/
theorem all_offdiag_pairs (he : M = 2 * m) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hM : 16 * t ^ 36 ≤ M) (hb : (t : ℝ) ^ 300 ≤ β) (z : S) {x : SiteZ4}
    (hx : infNormZ4 x + 1 ≤ 8 * t) :
    (t : ℝ) ^ 18 *
        |β ^ 2 * wCov χ β N (plaqStressTensorField χ 0 1 (atSite z x))
          (plaqStressTensorField χ 0 1 z) - wordKernel offWord offWord x| ≤
      bilPairCost 1 6 1 / 16 := by
  have hp : 0 < β := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hw,hk,hr,hc⟩ := chart_sizes ht hM hb
  have h := offdiag_pair he hm hp hw hk hr hc z (x := x) (by omega)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t : ℝ) ^ 18)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bil_bound (by omega) hb) (by norm_num)

end

end Aperanton.ScaleOfThePairOfTwoWordsOnThePowerWindow4D
