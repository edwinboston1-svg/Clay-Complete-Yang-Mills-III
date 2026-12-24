/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
import Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
import Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
import Aperanton.ColdSetStructure4D
import Aperanton.WilsonSeamAndBulkInvariance4D

/-!
# One zoom of the hierarchy in the square mean, and the cold end of a chain on every side

Namespace
`Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D`.

For a continuous `V` on a compact group and a real `τ`, `zoomSq G V τ` is the square mean from
one of the normalised weight: the Haar integral of `(exp (τ V) / ∫ exp (τ V) - 1)²`. One zoom of
the hierarchy takes `V` to `convLog V τ 0 = log ((e ⋆ e) ⋆ (e ⋆ e))` with `e = exp (τ V)`.

* `hconv_eq_one_add_of_integral_one`: for continuous `W`, `W'` of Haar mean one,
  `W ⋆ W' = 1 + (W - 1) ⋆ (W' - 1)`.
* `abs_hconv_self_le`: `|(a ⋆ a)(x)| ≤ ∫ a²`.
* `abs_conv4_sub_one_le`: THE ZOOM IN THE SQUARE MEAN. For a continuous `W` of Haar mean one:
  `|((W ⋆ W) ⋆ (W ⋆ W))(x) - 1| ≤ (∫ (W - 1)²)²` at every `x`.
* `abs_convLog_sub_le`: for `zoomSq G V τ < 1`, the function `convLog V τ 0` is within
  `-log (1 - (zoomSq G V τ)²)` of the constant `log ((∫ exp (τ V))⁴)` at every point.
* `abs_swapDefect4D_one_le_of_abs_le`: for a continuous `r` with `|r| ≤ B` and a side `L > 0`:
  `|swapDefect4D G r 1 L| ≤ 192 B L⁴`.
* `abs_swapDefect4D_convLog_le`: THE COLD END. For `zoomSq G V τ < 1` and a side `L > 0`:
  `|swapDefect4D G (convLog V τ 0) 1 L| ≤ 192 (-log (1 - (zoomSq G V τ)²)) L⁴`.
* `zoomSq_le_of_abs_sub_le`, `zoomSq_convLog_le`: a function within `B` of a constant has
  `zoomSq G r τ ≤ (exp (2 τ B) - 1)²` for `τ ≥ 0`; so the square mean of the level after is at
  most `(exp (8 (-log (1 - E²))) - 1)²` with `E` the square mean of the level before.
* `abs_levelDefect_succ_le`, `zoomSq_levelFun_succ_le`: the two statements at the levels of the
  hierarchy of root 2443.
* `neg_log_one_sub_le_two_mul`: `-log (1 - x) ≤ 2 x` on `[0, 1/2]`.
* `coldChainAt_of_zoomSq`: A COLD CHAIN WHOSE END IS READ FROM THE SQUARE MEAN OF THE LEVEL
  BEFORE IT. With the bound of the curvature at the levels `j ≤ k` on the boxes of the chain
  of `k + 1` zooms and end side `N`, `∑ (w j)² ≤ S`, `E = zoomSq` of the level `k` below one
  and `exp S * (192 (-log (1 - E²)) N⁴) ≤ 1 / 80`: `ColdChainAt s β` (root 2443).

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE (desk values, no kernel statements). For the
weight `1 + 2 u χ` of SU(2) with the coefficient `u` of the fundamental character, the fourth
power has the square mean `E` near `64 u²`, and the end on the side one costs `192 E²`, near
`786432 u⁴`: `0.0096` at `u = 0.0105` (below the bar `1/80 = 0.0125`), `0.00058` at
`u = 0.0052`. The same end from the oscillation of the level before (`E ≤ (exp (4 osc) - 1)²`,
`osc` near `8 u`) costs `192 (exp (32 u) - 1)⁴`: `4.9` at `u = 0.0105`. The level after has
`E` at most `((1 - E²)⁻⁸ - 1)²`, near `64 E⁴`: from `E ≤ 1/5` on the square means fall.

THE CONTROLS: for `W = 1` both sides of the zoom are `0`; for the circle group and
`W = 1 + 2 ε cos` the fourfold convolution is `1 + 2 ε⁴ cos`, with `|· - 1| ≤ 2 ε⁴` against the
bound `(2 ε²)² = 4 ε⁴`; `abs_swapDefect4D_one_le_of_abs_le` at `B = 0` reads
`swapDefect4D G 0 1 L = 0`.

THE FIELD IT WORKS TOWARDS: the cold level at the end of a chain (`levelDefect s β n N ≤ δ` in
`ColdChainAt`, root 2443), FROM a number: the square mean of the normalised weight of the level
before the end. The bound of the curvature on the chain stays a hypothesis.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (hconv continuous_hconv)
open Aperanton.FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D
  (conv4 convLog continuous_convLog)
open Aperanton.SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D
  (haarMean haarMean_pos integral_mul_inv_mul)
open Aperanton.Psychrotes (abs_log_wilsonPartition4D_sub_le)
open Aperanton.WilsonSeamAndBulkInvariance4D (swapDefect4D_add_const_eq)
open Aperanton.ComparisonStepFromTheLogarithmsOfTheTwoTotals4D (swapDefect4D_eq_logs)
open Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
  (integral_hconv_eq_mul)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveDefect moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D

noncomputable section

private lemma ozInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 1. The convolution of functions of Haar mean one -/

/-- The Haar integral of `y ↦ F (x * y⁻¹)` is the Haar integral of `F`. -/
theorem integral_comp_mul_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (F : G → ℝ) (x : G) :
    ∫ y, F (x * y⁻¹) ∂(probHaar G) = ∫ g, F g ∂(probHaar G) := by
  have h := integral_mul_inv_mul G F x 1
  simp only [mul_one] at h
  exact h

/-- **The convolution of two functions of Haar mean one.** For continuous `W`, `W'` with Haar
integral one: `W ⋆ W' = 1 + (W - 1) ⋆ (W' - 1)` at every point. -/
theorem hconv_eq_one_add_of_integral_one {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {W W' : G → ℝ} (hW : Continuous W)
    (hW' : Continuous W') (h1 : ∫ g, W g ∂(probHaar G) = 1)
    (h1' : ∫ g, W' g ∂(probHaar G) = 1) (x : G) :
    hconv G W W' x = 1 + hconv G (fun g ↦ W g - 1) (fun g ↦ W' g - 1) x := by
  have hc1 : Continuous fun y : G ↦ W (x * y⁻¹) :=
    hW.comp (continuous_const.mul continuous_inv)
  have hinv : ∫ y, W (x * y⁻¹) ∂(probHaar G) = 1 := (integral_comp_mul_inv W x).trans h1
  have hone : ∫ _ : G, (1 : ℝ) ∂(probHaar G) = 1 := by simp
  have hIa : Integrable (fun y : G ↦ W (x * y⁻¹)) (probHaar G) := ozInt _ hc1
  have hIb : Integrable (fun y : G ↦ W' y) (probHaar G) := ozInt _ hW'
  have hIc : Integrable (fun y : G ↦ (W (x * y⁻¹) - 1) * (W' y - 1)) (probHaar G) :=
    ozInt _ ((hc1.sub continuous_const).mul (hW'.sub continuous_const))
  have hIca : Integrable (fun y : G ↦ (W (x * y⁻¹) - 1) * (W' y - 1) + W (x * y⁻¹))
      (probHaar G) :=
    ozInt _ (((hc1.sub continuous_const).mul (hW'.sub continuous_const)).add hc1)
  have hIcab : Integrable
      (fun y : G ↦ (W (x * y⁻¹) - 1) * (W' y - 1) + W (x * y⁻¹) + W' y) (probHaar G) :=
    ozInt _ ((((hc1.sub continuous_const).mul (hW'.sub continuous_const)).add hc1).add hW')
  have e : (fun y : G ↦ W (x * y⁻¹) * W' y) =
      fun y ↦ (W (x * y⁻¹) - 1) * (W' y - 1) + W (x * y⁻¹) + W' y - 1 := by
    funext y
    ring
  have hsum : ∫ y, W (x * y⁻¹) * W' y ∂(probHaar G) =
      1 + ∫ y, (W (x * y⁻¹) - 1) * (W' y - 1) ∂(probHaar G) := by
    rw [e, integral_sub hIcab (integrable_const (1 : ℝ)), integral_add hIca hIb,
      integral_add hIc hIa, hinv, h1', hone]
    ring
  unfold hconv
  exact hsum

/-- **The convolution of a function with itself is at most its square mean**:
`|(a ⋆ a)(x)| ≤ ∫ a²`. -/
theorem abs_hconv_self_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {a : G → ℝ} (ha : Continuous a) (x : G) :
    |hconv G a a x| ≤ ∫ g, a g ^ 2 ∂(probHaar G) := by
  have hc1 : Continuous fun y : G ↦ a (x * y⁻¹) :=
    ha.comp (continuous_const.mul continuous_inv)
  have hinv : ∫ y, a (x * y⁻¹) ^ 2 ∂(probHaar G) = ∫ g, a g ^ 2 ∂(probHaar G) :=
    integral_comp_mul_inv (fun g ↦ a g ^ 2) x
  have hI1 : Integrable (fun y : G ↦ a (x * y⁻¹) ^ 2) (probHaar G) := ozInt _ (hc1.pow 2)
  have hI2 : Integrable (fun y : G ↦ a y ^ 2) (probHaar G) := ozInt _ (ha.pow 2)
  have hI3 : Integrable (fun y : G ↦ |a (x * y⁻¹) * a y|) (probHaar G) :=
    ozInt _ (hc1.mul ha).abs
  have hI4 : Integrable (fun y : G ↦ (a (x * y⁻¹) ^ 2 + a y ^ 2) / 2) (probHaar G) :=
    ozInt _ (((hc1.pow 2).add (ha.pow 2)).div_const 2)
  have hpt : ∀ y : G, |a (x * y⁻¹) * a y| ≤ (a (x * y⁻¹) ^ 2 + a y ^ 2) / 2 := by
    intro y
    rw [abs_mul]
    nlinarith [sq_nonneg (|a (x * y⁻¹)| - |a y|), sq_abs (a (x * y⁻¹)), sq_abs (a y)]
  have hsum : ∫ y, (a (x * y⁻¹) ^ 2 + a y ^ 2) / 2 ∂(probHaar G) =
      ∫ g, a g ^ 2 ∂(probHaar G) := by
    rw [integral_div, integral_add hI1 hI2, hinv]
    ring
  have hmain : |∫ y, a (x * y⁻¹) * a y ∂(probHaar G)| ≤ ∫ g, a g ^ 2 ∂(probHaar G) :=
    calc |∫ y, a (x * y⁻¹) * a y ∂(probHaar G)|
        ≤ ∫ y, |a (x * y⁻¹) * a y| ∂(probHaar G) := abs_integral_le_integral_abs
      _ ≤ ∫ y, (a (x * y⁻¹) ^ 2 + a y ^ 2) / 2 ∂(probHaar G) := integral_mono hI3 hI4 hpt
      _ = ∫ g, a g ^ 2 ∂(probHaar G) := hsum
  unfold hconv
  exact hmain

/-- **The zoom in the square mean.** For a continuous `W` of Haar mean one, the fourfold
convolution `(W ⋆ W) ⋆ (W ⋆ W)` is within `(∫ (W - 1)²)²` of one at every point. -/
theorem abs_conv4_sub_one_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {W : G → ℝ} (hW : Continuous W) (h1 : ∫ g, W g ∂(probHaar G) = 1)
    (x : G) :
    |conv4 W x - 1| ≤ (∫ g, (W g - 1) ^ 2 ∂(probHaar G)) ^ 2 := by
  generalize hE : (∫ g, (W g - 1) ^ 2 ∂(probHaar G)) = E
  have hη : Continuous fun g : G ↦ W g - 1 := hW.sub continuous_const
  have hW2 : Continuous (hconv G W W) := continuous_hconv G hW hW
  have hW2η : Continuous fun g : G ↦ hconv G W W g - 1 := hW2.sub continuous_const
  have h12 : ∫ g, hconv G W W g ∂(probHaar G) = 1 := by
    rw [integral_hconv_eq_mul hW hW, h1, one_mul]
  have hK : ∀ g : G, |hconv G W W g - 1| ≤ E := by
    intro g
    rw [hconv_eq_one_add_of_integral_one hW hW h1 h1 g, add_sub_cancel_left]
    exact (abs_hconv_self_le hη g).trans hE.le
  have hsq : ∫ g, (hconv G W W g - 1) ^ 2 ∂(probHaar G) ≤ E ^ 2 := by
    have hI : Integrable (fun g : G ↦ (hconv G W W g - 1) ^ 2) (probHaar G) :=
      ozInt _ (hW2η.pow 2)
    have hle : ∀ g : G, (hconv G W W g - 1) ^ 2 ≤ E ^ 2 := fun g ↦ by
      rw [← sq_abs (hconv G W W g - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK g) 2
    have hmono := integral_mono hI (integrable_const (E ^ 2)) hle
    have hconst : ∫ _ : G, E ^ 2 ∂(probHaar G) = E ^ 2 := by simp
    exact hmono.trans hconst.le
  have hsplit : conv4 W x =
      1 + hconv G (fun g ↦ hconv G W W g - 1) (fun g ↦ hconv G W W g - 1) x :=
    hconv_eq_one_add_of_integral_one hW2 hW2 h12 h12 x
  rw [hsplit, add_sub_cancel_left]
  exact (abs_hconv_self_le hW2η x).trans hsq

/-- The convolution of multiples: `(a F) ⋆ (b H) = a b (F ⋆ H)`. -/
theorem hconv_const_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (a b : ℝ) (F H : G → ℝ) (x : G) :
    hconv G (fun g ↦ a * F g) (fun g ↦ b * H g) x = a * b * hconv G F H x := by
  have h : ∫ y, a * F (x * y⁻¹) * (b * H y) ∂(probHaar G) =
      a * b * ∫ y, F (x * y⁻¹) * H y ∂(probHaar G) := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  unfold hconv
  exact h

/-- The fourfold convolution of a multiple: `conv4 (m W) = m⁴ conv4 W`. -/
theorem conv4_const_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (m : ℝ) (W : G → ℝ) (x : G) :
    conv4 (fun g ↦ m * W g) x = m ^ 4 * conv4 W x := by
  have h2 : hconv G (fun g ↦ m * W g) (fun g ↦ m * W g) =
      fun y ↦ m * m * hconv G W W y := by
    funext y
    exact hconv_const_mul m m W W y
  unfold conv4
  rw [h2, hconv_const_mul (m * m) (m * m) (hconv G W W) (hconv G W W) x]
  ring

/-! ## Section 2. One zoom in the square mean -/

/-- The square mean from one of the normalised weight `exp (τ V) / ∫ exp (τ V)`. -/
def zoomSq (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (V : G → ℝ) (τ : ℝ) : ℝ :=
  ∫ g, (Real.exp (τ * V g) / haarMean G V τ - 1) ^ 2 ∂(probHaar G)

theorem zoomSq_nonneg (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (V : G → ℝ) (τ : ℝ) : 0 ≤ zoomSq G V τ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **One zoom brings the class function to a constant within the square of the square
mean.** For a continuous `V` with `zoomSq G V τ < 1`: at every point `convLog V τ 0` is within
`-log (1 - (zoomSq G V τ)²)` of `log ((∫ exp (τ V))⁴)`. -/
theorem abs_convLog_sub_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {V : G → ℝ} (hV : Continuous V) (τ : ℝ) (hE : zoomSq G V τ < 1) (g : G) :
    |convLog V τ 0 g - Real.log (haarMean G V τ ^ 4)| ≤
      -Real.log (1 - zoomSq G V τ ^ 2) := by
  have hm : 0 < haarMean G V τ := haarMean_pos G hV τ
  have hm0 : haarMean G V τ ≠ 0 := hm.ne'
  have hE0 : 0 ≤ zoomSq G V τ := zoomSq_nonneg G V τ
  have hE2 : zoomSq G V τ ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hE) (add_pos_of_pos_of_nonneg one_pos hE0)]
  have hf : Continuous fun y : G ↦ Real.exp (τ * V y) :=
    Real.continuous_exp.comp (continuous_const.mul hV)
  have hW : Continuous fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ := hf.div_const _
  have h1 : ∫ y, Real.exp (τ * V y) / haarMean G V τ ∂(probHaar G) = 1 := by
    rw [integral_div]
    exact div_self hm0
  have hc : |conv4 (fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ) g - 1| ≤
      zoomSq G V τ ^ 2 := abs_conv4_sub_one_le hW h1 g
  have hcW := abs_le.mp hc
  have hcpos : 0 < conv4 (fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ) g := by
    linarith [hcW.1]
  have hm4 : 0 < haarMean G V τ ^ 4 := pow_pos hm 4
  have hscale : conv4 (fun y : G ↦ Real.exp (τ * V y)) g =
      haarMean G V τ ^ 4 * conv4 (fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ) g := by
    have e : (fun y : G ↦ Real.exp (τ * V y)) =
        fun y ↦ haarMean G V τ * (Real.exp (τ * V y) / haarMean G V τ) := by
      funext y
      field_simp
    rw [e]
    exact conv4_const_mul _ _ g
  have hval : convLog V τ 0 g - Real.log (haarMean G V τ ^ 4) =
      Real.log (conv4 (fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ) g) := by
    unfold convLog
    rw [hscale, Real.log_mul hm4.ne' hcpos.ne']
    ring
  rw [hval, abs_le]
  constructor
  · rw [neg_neg]
    exact Real.log_le_log (by linarith) (by linarith [hcW.1])
  · have hu : Real.log (conv4 (fun y : G ↦ Real.exp (τ * V y) / haarMean G V τ) g) ≤
        Real.log (1 + zoomSq G V τ ^ 2) := Real.log_le_log hcpos (by linarith [hcW.2])
    have hpos1 : (0 : ℝ) < 1 + zoomSq G V τ ^ 2 := by positivity
    have hpos2 : (0 : ℝ) < 1 - zoomSq G V τ ^ 2 := by linarith
    have h2 : Real.log (1 + zoomSq G V τ ^ 2) + Real.log (1 - zoomSq G V τ ^ 2) ≤ 0 := by
      rw [← Real.log_mul hpos1.ne' hpos2.ne']
      exact Real.log_nonpos (mul_nonneg hpos1.le hpos2.le)
        (by nlinarith [sq_nonneg (zoomSq G V τ ^ 2)])
    linarith

/-- **The comparison of the boxes for a small class function at the setting one.** For a
continuous `r` with `|r| ≤ B` and a side `L > 0`: `|swapDefect4D G r 1 L| ≤ 192 B L⁴`. -/
theorem abs_swapDefect4D_one_le_of_abs_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {r : G → ℝ} (hr : Continuous r) {B : ℝ}
    (hB : ∀ u : G, |r u| ≤ B) (L : ℕ) [NeZero L] :
    |swapDefect4D G r 1 L| ≤ 192 * B * (L : ℝ) ^ 4 := by
  have hh := abs_log_wilsonPartition4D_sub_le hr hB 0 1 (boxHalf4D L)
  have hf := abs_log_wilsonPartition4D_sub_le hr hB 0 1 (boxFull4D L)
  have hprod_half : (∏ μ : Fin 4, (boxHalf4D L μ : ℝ)) = 8 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxHalf4D]
    ring
  have hprod_full : (∏ μ : Fin 4, (boxFull4D L μ : ℝ)) = 16 * (L : ℝ) ^ 4 := by
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  have e1 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [hprod_half, wilsonPartition4D_beta_zero, Real.log_one, sub_zero, e1] at hh
  rw [hprod_full, wilsonPartition4D_beta_zero, Real.log_one, sub_zero, e1] at hf
  rw [swapDefect4D_eq_logs (G := G) r zero_le_one L]
  have ha := abs_le.mp hh
  have hb := abs_le.mp hf
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- **The cold end.** For a continuous `V` with `zoomSq G V τ < 1` and a side `L > 0`: the
comparison of the boxes of the side `L` for the class function after one zoom, at the setting
one, is at most `192 (-log (1 - (zoomSq G V τ)²)) L⁴` in absolute value. -/
theorem abs_swapDefect4D_convLog_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {V : G → ℝ} (hV : Continuous V) (τ : ℝ)
    (hE : zoomSq G V τ < 1) (L : ℕ) [NeZero L] :
    |swapDefect4D G (convLog V τ 0) 1 L| ≤
      192 * (-Real.log (1 - zoomSq G V τ ^ 2)) * (L : ℝ) ^ 4 := by
  have hr : Continuous fun g : G ↦ convLog V τ 0 g - Real.log (haarMean G V τ ^ 4) :=
    (continuous_convLog hV τ 0).sub continuous_const
  have e : (fun g : G ↦ convLog V τ 0 g - Real.log (haarMean G V τ ^ 4) +
      Real.log (haarMean G V τ ^ 4)) = convLog V τ 0 := by
    funext g
    ring
  have hshift : swapDefect4D G (convLog V τ 0) 1 L =
      swapDefect4D G (fun g : G ↦ convLog V τ 0 g - Real.log (haarMean G V τ ^ 4)) 1 L :=
    (congrArg (fun F : G → ℝ ↦ swapDefect4D G F 1 L) e.symm).trans
      (swapDefect4D_add_const_eq G hr (Real.log (haarMean G V τ ^ 4)) 1 L)
  rw [hshift]
  exact abs_swapDefect4D_one_le_of_abs_le hr (fun u ↦ abs_convLog_sub_le hV τ hE u) L

/-! ## Section 3. The square mean of the level after -/

/-- **The square mean of a function near a constant.** For a continuous `r` within `B` of a
constant `c` at every point and `τ ≥ 0`: `zoomSq G r τ ≤ (exp (2 τ B) - 1)²`. -/
theorem zoomSq_le_of_abs_sub_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {r : G → ℝ} (hr : Continuous r) {c B : ℝ}
    (hB : ∀ g : G, |r g - c| ≤ B) {τ : ℝ} (hτ : 0 ≤ τ) :
    zoomSq G r τ ≤ (Real.exp (2 * (τ * B)) - 1) ^ 2 := by
  have hm : 0 < haarMean G r τ := haarMean_pos G hr τ
  have hf : Continuous fun y : G ↦ Real.exp (τ * r y) :=
    Real.continuous_exp.comp (continuous_const.mul hr)
  have hup : ∀ g : G, Real.exp (τ * r g) ≤ Real.exp (τ * c + τ * B) := fun g ↦ by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hB g)).2 hτ
    exact Real.exp_le_exp.mpr (by linarith)
  have hlo : ∀ g : G, Real.exp (τ * c - τ * B) ≤ Real.exp (τ * r g) := fun g ↦ by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hB g)).1 hτ
    exact Real.exp_le_exp.mpr (by linarith)
  have hmup : haarMean G r τ ≤ Real.exp (τ * c + τ * B) := by
    have h := integral_mono (ozInt (probHaar G) hf)
      (integrable_const (Real.exp (τ * c + τ * B))) hup
    have hc : ∫ _ : G, Real.exp (τ * c + τ * B) ∂(probHaar G) = Real.exp (τ * c + τ * B) := by
      simp
    exact h.trans hc.le
  have hmlo : Real.exp (τ * c - τ * B) ≤ haarMean G r τ := by
    have h := integral_mono (integrable_const (Real.exp (τ * c - τ * B)))
      (ozInt (probHaar G) hf) hlo
    have hc : ∫ _ : G, Real.exp (τ * c - τ * B) ∂(probHaar G) = Real.exp (τ * c - τ * B) := by
      simp
    exact hc.symm.le.trans h
  have hinv : Real.exp (-(2 * (τ * B))) * Real.exp (2 * (τ * B)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hneg : 2 - Real.exp (2 * (τ * B)) ≤ Real.exp (-(2 * (τ * B))) := by
    nlinarith [sq_nonneg (Real.exp (2 * (τ * B)) - 1), Real.exp_pos (-(2 * (τ * B))),
      Real.exp_pos (2 * (τ * B))]
  have hpt : ∀ g : G, (Real.exp (τ * r g) / haarMean G r τ - 1) ^ 2 ≤
      (Real.exp (2 * (τ * B)) - 1) ^ 2 := by
    intro g
    have hWup : Real.exp (τ * r g) / haarMean G r τ ≤ Real.exp (2 * (τ * B)) := by
      rw [div_le_iff₀ hm]
      have e : Real.exp (τ * c + τ * B) =
          Real.exp (2 * (τ * B)) * Real.exp (τ * c - τ * B) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (τ * r g) ≤ Real.exp (τ * c + τ * B) := hup g
        _ = Real.exp (2 * (τ * B)) * Real.exp (τ * c - τ * B) := e
        _ ≤ Real.exp (2 * (τ * B)) * haarMean G r τ :=
            mul_le_mul_of_nonneg_left hmlo (Real.exp_pos _).le
    have hWlo : Real.exp (-(2 * (τ * B))) ≤ Real.exp (τ * r g) / haarMean G r τ := by
      rw [le_div_iff₀ hm]
      have e : Real.exp (-(2 * (τ * B))) * Real.exp (τ * c + τ * B) =
          Real.exp (τ * c - τ * B) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-(2 * (τ * B))) * haarMean G r τ
          ≤ Real.exp (-(2 * (τ * B))) * Real.exp (τ * c + τ * B) :=
            mul_le_mul_of_nonneg_left hmup (Real.exp_pos _).le
        _ = Real.exp (τ * c - τ * B) := e
        _ ≤ Real.exp (τ * r g) := hlo g
    have habs : |Real.exp (τ * r g) / haarMean G r τ - 1| ≤ Real.exp (2 * (τ * B)) - 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [← sq_abs (Real.exp (τ * r g) / haarMean G r τ - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hI : Integrable (fun g : G ↦ (Real.exp (τ * r g) / haarMean G r τ - 1) ^ 2)
      (probHaar G) := ozInt _ (((hf.div_const _).sub continuous_const).pow 2)
  have h := integral_mono hI (integrable_const ((Real.exp (2 * (τ * B)) - 1) ^ 2)) hpt
  have hc : ∫ _ : G, (Real.exp (2 * (τ * B)) - 1) ^ 2 ∂(probHaar G) =
      (Real.exp (2 * (τ * B)) - 1) ^ 2 := by simp
  unfold zoomSq
  exact h.trans hc.le

/-- **The square mean of the level after one zoom.** For a continuous `V` with
`zoomSq G V τ < 1`: the square mean of `convLog V τ 0` at the tilt `4` is at most
`(exp (8 (-log (1 - (zoomSq G V τ)²))) - 1)²`. -/
theorem zoomSq_convLog_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {V : G → ℝ} (hV : Continuous V) (τ : ℝ) (hE : zoomSq G V τ < 1) :
    zoomSq G (convLog V τ 0) 4 ≤
      (Real.exp (2 * (4 * -Real.log (1 - zoomSq G V τ ^ 2))) - 1) ^ 2 :=
  zoomSq_le_of_abs_sub_le (continuous_convLog hV τ 0)
    (fun g ↦ abs_convLog_sub_le hV τ hE g) (by norm_num)

/-! ## Section 4. The levels of the hierarchy and the cold end of a chain -/

/-- **The comparison at the level after a level of small square mean.** For a continuous `s`,
a level `k` with `E = zoomSq G (levelFun s β k) (4 * levelSet β k) < 1` and a side `L > 0`:
`|levelDefect s β (k + 1) L| ≤ 192 (-log (1 - E²)) L⁴`. -/
theorem abs_levelDefect_succ_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) < 1) (L : ℕ) [NeZero L] :
    |levelDefect s β (k + 1) L| ≤
      192 * (-Real.log (1 - zoomSq G (levelFun s β k) (4 * levelSet β k) ^ 2)) *
        (L : ℝ) ^ 4 := by
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ]
  exact abs_swapDefect4D_convLog_le (continuous_levelFun hs β k) (4 * levelSet β k) hE L

/-- **The square mean at the level after a level of small square mean.** -/
theorem zoomSq_levelFun_succ_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (β : ℝ) (k : ℕ)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) < 1) :
    zoomSq G (levelFun s β (k + 1)) (4 * levelSet β (k + 1)) ≤
      (Real.exp (2 * (4 *
        -Real.log (1 - zoomSq G (levelFun s β k) (4 * levelSet β k) ^ 2))) - 1) ^ 2 := by
  rw [levelFun_succ, levelSet_succ, mul_one]
  exact zoomSq_convLog_le (continuous_levelFun hs β k) (4 * levelSet β k) hE

/-- `-log (1 - x) ≤ 2 x` for `0 ≤ x ≤ 1/2`. -/
theorem neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1 : Real.exp (-(2 * x)) ≤ 1 / (1 + 2 * x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * x)])
  have h2 : 1 / (1 + 2 * x) ≤ 1 - x := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * x)]
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  have h3 : Real.log (Real.exp (-(2 * x))) ≤ Real.log (1 - x) :=
    Real.log_le_log (Real.exp_pos _) (h1.trans h2)
  rw [Real.log_exp] at h3
  linarith

/-- **A cold chain whose end is read from the square mean of the level before it.** For a
continuous class function `s`: with numbers `0 < w j ≤ 1`, a side `N > 0`, the bound of the
curvature along the move at the levels `j ≤ k` on the boxes of the chain of `k + 1` zooms,
`∑ j ≤ k, (w j)² ≤ S`, the square mean `E` of the level `k` below one, and
`exp S * (192 (-log (1 - E²)) N⁴) ≤ 1 / 80`: there is a cold chain at `β`. -/
theorem coldChainAt_of_zoomSq {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {β : ℝ}
    {w : ℕ → ℝ} (hw0 : ∀ j, 0 < w j) (hw1 : ∀ j, w j ≤ 1) (k : ℕ) {N : ℕ} (hN : 0 < N)
    (hw : ∀ j, j < k + 1 → ∀ [NeZero (2 ^ (k + 1 - 1 - j) * N)], ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -(w j ^ 2) *
          moveDefect G (levelFun s β j) (levelSet β j) (2 ^ (k + 1 - 1 - j) * N) t ≤
        moveCurv G (levelFun s β j) (levelSet β j) (2 ^ (k + 1 - 1 - j) * N) t)
    {S : ℝ} (hS : ∑ j ∈ Finset.range (k + 1), w j ^ 2 ≤ S)
    (hE : zoomSq G (levelFun s β k) (4 * levelSet β k) < 1)
    (hbar : Real.exp S *
      (192 * (-Real.log (1 - zoomSq G (levelFun s β k) (4 * levelSet β k) ^ 2)) *
        (N : ℝ) ^ 4) ≤ 1 / 80) :
    ColdChainAt s β := by
  have : NeZero N := ⟨hN.ne'⟩
  have hend := abs_levelDefect_succ_le hs β k hE N
  exact ⟨w, k + 1, N, S, _, hN, hw0, hw1, hw, hS, (abs_nonneg _).trans hend,
    (le_abs_self _).trans hend, hbar⟩

end

end Aperanton.OneZoomOfTheHierarchyInTheSquareMeanAndTheColdEndOfAChainOnEverySide4D
