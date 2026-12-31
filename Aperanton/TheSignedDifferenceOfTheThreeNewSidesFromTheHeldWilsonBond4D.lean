/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.APrivateLinkVarianceFloorForTheSignedWilsonExchangeRows4D

/-!
# Subtracting the unrefreshed link in a three-side conditional response

Use the fourth link as a predictor for all orientations of the test.
The weight stays fixed through the rotation of the test argument. The
common Haar integration and the small rotation below follow
`ThreeSidesOfASquareAgainstEveryMember4D`. The signed estimate keeps the
radial part of the first harmonic together with its normalization.
-/

set_option maxRecDepth 8192
set_option Elab.async false
set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.WilsonHaarContraction4D.HeldDifference
open Aperanton.ThreeSidesOfASquareAgainstEveryMember4D
open Aperanton.CentreFluxSU2Sectors4D (su2NegOne_mem_center charPlaq_negOne_mul charPlaq_one)

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.SomeLinksOfASquare4D
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)
open Aperanton.LinkOfSU2OnTheSlice4D (class_comm')
open Aperanton.Su2OneLinkSharpRow4D (pr pr_rho qn qn_rho qn_pair qShape_rho qShape_one
  qShape_add qShape_smul qShape_sub_re sub_re_re exists_traceless_polar exists_rho_eq det_eq_qn)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

set_option maxHeartbeats 4800000 in
-- Rational bounds for the chord of the normalized difference.
private lemma signed_core {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    {c r X0 Y0 L1 L2 : ℝ} (hcr : c ^ 2 + r ^ 2 = 1) (hr : 0 ≤ r) (hXY : X0 ^ 2 + Y0 ^ 2 ≤ 4)
    (hL1 : |L1| ≤ 17617 / 100000) (hL2 : |L2| ≤ 1310 / 100000)
    {t t' : ℕ → ℝ} (ht0 : t 0 = 1) (ht0' : t' 0 = 1)
    (ht1 : t 1 = L1 * X0) (ht1' : t' 1 = L1 * (399 / 401 * X0 + 40 / 401 * Y0))
    (ht2 : t 2 = L2 * (X0 ^ 2 - 1))
    (ht2' : t' 2 = L2 * ((399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - 1))
    (ht3 : |t 3| ≤ 1936721771 / 1000000000000) (ht4 : |t 4| ≤ 50150909 / 1000000000000)
    (ht5 : |t 5| ≤ 762671 / 1000000000000) (ht6 : |t 6| ≤ 7407 / 1000000000000)
    (ht7 : |t 7| ≤ 51 / 1000000000000) (ht8 : |t 8| ≤ 1 / 1000000000000)
    (ht9 : |t 9| ≤ 1 / 1000000000000)
    (ht3' : |t' 3| ≤ 1936721771 / 1000000000000) (ht4' : |t' 4| ≤ 50150909 / 1000000000000)
    (ht5' : |t' 5| ≤ 762671 / 1000000000000) (ht6' : |t' 6| ≤ 7407 / 1000000000000)
    (ht7' : |t' 7| ≤ 51 / 1000000000000) (ht8' : |t' 8| ≤ 1 / 1000000000000)
    (ht9' : |t' 9| ≤ 1 / 1000000000000)
    {e0 e0' e1 : ℝ} (he0 : |e0| ≤ 414622 / 10000000000)
    (he0' : |e0'| ≤ 414622 / 10000000000) (he1 : |e1| ≤ 2 * (414622 / 10000000000)) :
    β * (40 / 401 * c + 2 / 401 * r) *
          (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1) +
        r * ((∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
          (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0)) ≤
      40 / 401 * (0.408 + 0.4*c) * β * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) := by
  have h0 : (0 : ℝ) ≤ β := by linarith
  obtain ⟨-, u01, u02, u03, u04, u05, u06, u07, u08, u09, u10, u11, u12, u13, u14, u15, u16,
    u17, u18, u19, -, -, -, -, -, -, -, -, -, -⟩ := shiftPoly_upper_second h0 hβ2
  obtain ⟨l00, l01, l02, l10, l11, l12, -, -, -⟩ := shiftPoly_lower_second hβ1
  have hn : ∀ k m, 0 ≤ shiftPoly 8 k m β := fun k m ↦ shiftPoly_nonneg 8 k m h0
  obtain ⟨hcm, hcp⟩ := circle_bounds hcr
  have hr1 : r ≤ 1 := (circle_bounds (c := r) (r := c) (by linarith)).2
  obtain ⟨he0a, he0b⟩ := abs_le.mp he0
  obtain ⟨he0a', he0b'⟩ := abs_le.mp he0'
  obtain ⟨he1a, he1b⟩ := abs_le.mp he1
  -- the tails of the three sums
  have q13 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 3) u13 ht3)
  have q14 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 4) u14 ht4)
  have q15 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 5) u15 ht5)
  have q16 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 6) u16 ht6)
  have q17 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 7) u17 ht7)
  have q18 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 8) u18 ht8)
  have q19 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 1 9) u19 ht9)
  have q03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3)
  have q04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4)
  have q05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5)
  have q06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6)
  have q07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7)
  have q08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8)
  have q09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9)
  have p03 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 3) u03 ht3')
  have p04 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 4) u04 ht4')
  have p05 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 5) u05 ht5')
  have p06 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 6) u06 ht6')
  have p07 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 7) u07 ht7')
  have p08 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 8) u08 ht8')
  have p09 := abs_le.mp (abs_mul_le_of_nonneg_le (hn 0 9) u09 ht9')
  obtain ⟨T1, hT1⟩ : ∃ T : ℝ, T = shiftPoly 8 1 3 β * t 3 + shiftPoly 8 1 4 β * t 4 +
      shiftPoly 8 1 5 β * t 5 + shiftPoly 8 1 6 β * t 6 + shiftPoly 8 1 7 β * t 7 +
      shiftPoly 8 1 8 β * t 8 + shiftPoly 8 1 9 β * t 9 + e1 := ⟨_, rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t 3 + shiftPoly 8 0 4 β * t 4 +
      shiftPoly 8 0 5 β * t 5 + shiftPoly 8 0 6 β * t 6 + shiftPoly 8 0 7 β * t 7 +
      shiftPoly 8 0 8 β * t 8 + shiftPoly 8 0 9 β * t 9 + e0 := ⟨_, rfl⟩
  obtain ⟨T0', hT0'⟩ : ∃ T : ℝ, T = shiftPoly 8 0 3 β * t' 3 + shiftPoly 8 0 4 β * t' 4 +
      shiftPoly 8 0 5 β * t' 5 + shiftPoly 8 0 6 β * t' 6 + shiftPoly 8 0 7 β * t' 7 +
      shiftPoly 8 0 8 β * t' 8 + shiftPoly 8 0 9 β * t' 9 + e0' := ⟨_, rfl⟩
  have hT1b : |T1| ≤ 334401457 / 1000000000000 := by
    rw [hT1, abs_le]
    constructor <;> linarith only [q13.1, q13.2, q14.1, q14.2, q15.1, q15.2, q16.1, q16.2,
      q17.1, q17.2, q18.1, q18.2, q19.1, q19.2, he1a, he1b]
  have hT0b : |T0| ≤ 10143883 / 125000000000 := by
    rw [hT0, abs_le]
    constructor <;> linarith only [q03.1, q03.2, q04.1, q04.2, q05.1, q05.2, q06.1, q06.2,
      q07.1, q07.2, q08.1, q08.2, q09.1, q09.2, he0a, he0b]
  have hT0b' : |T0'| ≤ 10143883 / 125000000000 := by
    rw [hT0', abs_le]
    constructor <;> linarith only [p03.1, p03.2, p04.1, p04.2, p05.1, p05.2, p06.1, p06.2,
      p07.1, p07.2, p08.1, p08.2, p09.1, p09.2, he0a', he0b']
  have hN1 : ∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1 =
      shiftPoly 8 1 0 β + shiftPoly 8 1 1 β * t 1 + shiftPoly 8 1 2 β * t 2 + T1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT1]
    ring
  have hD : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0 =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t 1 + shiftPoly 8 0 2 β * t 2 + T0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0, mul_one]
    rw [hT0]
    ring
  have hD' : ∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0' =
      shiftPoly 8 0 0 β + shiftPoly 8 0 1 β * t' 1 + shiftPoly 8 0 2 β * t' 2 + T0' := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ht0', mul_one]
    rw [hT0']
    ring
  rw [hN1, hD, hD', ht1, ht1', ht2, ht2']
  -- the products of the coupling with the first coefficients
  have hU1 : 2586453041 / 10000000000 ≤ β * shiftPoly 8 1 0 β :=
    (by norm_num : (2586453041 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l10 (by norm_num) h0)
  have hU2 : β * shiftPoly 8 1 0 β ≤ 2586681197 / 10000000000 :=
    (mul_le_mul hβ2 u10 (hn 1 0) (by norm_num)).trans (by norm_num)
  have hV1 : 5497032441 / 10000000000 ≤ β * shiftPoly 8 0 0 β :=
    (by norm_num : (5497032441 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (11243674455 / 10000000000)).trans
      (mul_le_mul hβ1 l00 (by norm_num) h0)
  have hP1 : 244682963 / 400000000 ≤ β * shiftPoly 8 1 1 β :=
    (by norm_num : (244682963 / 400000000 : ℝ) ≤ 48890 / 100000 * (12511912610 / 10000000000)).trans
      (mul_le_mul hβ1 l11 (by norm_num) h0)
  have hP2 : β * shiftPoly 8 1 1 β ≤ 6117429771 / 10000000000 :=
    (mul_le_mul hβ2 u11 (hn 1 1) (by norm_num)).trans (by norm_num)
  have hE1 : 2586453041 / 10000000000 ≤ β * shiftPoly 8 0 1 β :=
    (by norm_num : (2586453041 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (5290351896 / 10000000000)).trans
      (mul_le_mul hβ1 l01 (by norm_num) h0)
  have hE2 : β * shiftPoly 8 0 1 β ≤ 2586681197 / 10000000000 :=
    (mul_le_mul hβ2 u01 (hn 0 1) (by norm_num)).trans (by norm_num)
  have hW1 : 1343157917 / 5000000000 ≤ β * shiftPoly 8 1 2 β :=
    (by norm_num : (1343157917 / 5000000000 : ℝ) ≤ 48890 / 100000 *
        (5494612057 / 10000000000)).trans
      (mul_le_mul hβ1 l12 (by norm_num) h0)
  have hW2 : β * shiftPoly 8 1 2 β ≤ 2686560719 / 10000000000 :=
    (mul_le_mul hβ2 u12 (hn 1 2) (by norm_num)).trans (by norm_num)
  have hZ1 : 620041633 / 10000000000 ≤ β * shiftPoly 8 0 2 β :=
    (by norm_num : (620041633 / 10000000000 : ℝ) ≤ 48890 / 100000 *
        (1268238155 / 10000000000)).trans
      (mul_le_mul hβ1 l02 (by norm_num) h0)
  have hZ2 : β * shiftPoly 8 0 2 β ≤ 310060363 / 5000000000 :=
    (mul_le_mul hβ2 u02 (hn 0 2) (by norm_num)).trans (by norm_num)
  have hca : |c| ≤ 1 := abs_le.mpr ⟨hcm, hcp⟩
  have hγ : |40 / 401 * c + 2 / 401 * r| ≤ 42 / 401 :=
    abs_le.mpr ⟨by linarith only [hcm, hr], by linarith only [hcp, hr1]⟩
  have hβa : |β| ≤ 48892 / 100000 := by
    rw [abs_of_nonneg h0]
    exact hβ2
  let K : ℝ := 40 / 401 * (0.408 + 0.4 * c)
  have hK : 0 ≤ K := by unfold K; linarith only [hcm]
  have hKa : |K| ≤ 0.081 := by rw [abs_of_nonneg hK]; unfold K; linarith only [hcp]
  have hG0 : β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 0 β -
      K * β * shiftPoly 8 0 0 β ≤ 0.003868*c + 0.001291*r - 0.022369 := by
    have h1 : (β * shiftPoly 8 1 0 β - 0.258657) * c ≤ 0.000012 * 1 :=
      mul_le_of_abs_two (abs_le.mpr ⟨by linarith only [hU1],by linarith only [hU2]⟩) hca
    have h2 := mul_le_mul_of_nonneg_right hU2 hr
    have h3 := mul_le_mul_of_nonneg_left hV1 hK
    unfold K at h3 ⊢
    linarith only [h1,h2,h3,hcm,hcp,hr]
  have hG3 : β * (40 / 401 * c + 2 / 401 * r) * T1 + r * (T0' - T0) - K * β * T0 ≤
      0.000021 + 0.000163*r := by
    have h1 := mul_le_of_abs_three hβa hγ hT1b
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub (abs_le.mp hT0b').2 (abs_le.mp hT0b).1) hr
    have h3 := mul_le_of_abs_three hKa hβa (by rwa [abs_neg] : |-T0| ≤ 10143883 / 125000000000)
    linarith only [h1,h2,h3,hr]
  let A : ℝ := β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 2 β -
      K * β * shiftPoly 8 0 2 β
  have hA : |A| ≤ 0.0244 * |c| + 0.004 := by
    have h1 : |(40/401 * (β * shiftPoly 8 1 2 β) - 40/401*0.4*(β * shiftPoly 8 0 2 β))*c|
        ≤ 0.0244*|c| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hW1,hZ2],
        by linarith only [hW2,hZ1]⟩) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hW2 hr
    have h3 := mul_le_mul_of_nonneg_right hW1 hr
    unfold A K
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,hZ1,hZ2,h2,h3,hr,hr1]
  have hX3 : |X0 ^ 2 - 1| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [sq_nonneg X0], by linarith only [sq_nonneg Y0, hXY]⟩
  have h2xy : 2 * (X0 * Y0) ≤ X0 ^ 2 + Y0 ^ 2 := by
    linarith only [sq_nonneg (X0 - Y0)]
  have h2xy' : -(X0 ^ 2 + Y0 ^ 2) ≤ 2 * (X0 * Y0) := by
    linarith only [sq_nonneg (X0 + Y0)]
  have hΔ : |(399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - X0 ^ 2| ≤ 44 / 100 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg X0, sq_nonneg Y0, h2xy, h2xy', hXY]
  have hs02a : |shiftPoly 8 0 2 β| ≤ 1268348044 / 10000000000 := by
    rw [abs_of_nonneg (hn 0 2)]
    exact u02
  have hra : |r| ≤ r := le_of_eq (abs_of_nonneg hr)
  have hG2 : L2 * (A * (X0 ^ 2 - 1) + r * shiftPoly 8 0 2 β *
      ((399 / 401 * X0 + 40 / 401 * Y0) ^ 2 - X0 ^ 2)) ≤
      0.00096*|c| + 0.000158 + 0.000732*r := by
    have h1 := mul_le_of_abs_three hL2 hA hX3
    have h2 := mul_le_of_abs_two hL2 (abs_mul_mul_le_sizes hra hs02a hΔ)
    linarith only [h1,h2,hr, abs_nonneg c]
  -- Keep the joint spin-one-half reading in the disc until after the subtraction.
  let a : ℝ := β * (40 / 401 * c + 2 / 401 * r) * shiftPoly 8 1 1 β -
      K * β * shiftPoly 8 0 1 β - 2 / 401 * r * shiftPoly 8 0 1 β
  let b : ℝ := 40 / 401 * r * shiftPoly 8 0 1 β
  have hsq : (L1 * (a * X0 + b * Y0)) ^ 2 ≤ (17617 / 100000) ^ 2 * (4 * (a ^ 2 + b ^ 2)) := by
    rw [mul_pow]
    exact mul_le_mul (sq_le_sq' (abs_le.mp hL1).1 (abs_le.mp hL1).2)
      (cauchy_two_four a b X0 Y0 hXY) (sq_nonneg _) (sq_nonneg _)
  let a0 : ℝ := 0.0507*c - 0.01053
  have ha : |a - a0| ≤ 0.000425 := by
    have h1 : |(40/401 * (β * shiftPoly 8 1 1 β) - 40/401*0.4*(β * shiftPoly 8 0 1 β)
        - 0.0507)*c| ≤ 0.000003*1 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hP1,hE2],
        by linarith only [hP2,hE1]⟩) hca (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (sub_le_sub hP2 l01) hr
    have h3 := mul_le_mul_of_nonneg_right (sub_le_sub hP1 u01) hr
    unfold a a0 K
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,h2,h3,hE1,hE2,hr,hr1]
  have ha2 : a^2 ≤ a0^2 + 0.000054 := by
    have hz : |a0| ≤ 0.062 := by unfold a0; rw [abs_le]; constructor <;> linarith only [hcm,hcp]
    linarith only [sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2, mul_le_of_abs_two hz ha]
  have hb2 : b^2 ≤ 0.05278^2*r^2 := by
    have h1 := mul_le_mul_of_nonneg_right u01 hr
    have h2 := hn 0 1
    have hz : b ≤ 0.05278*r := by unfold b; linarith only [h1,hr]
    exact (pow_le_pow_left₀ (show 0 ≤ b by unfold b; positivity) hz 2).trans_eq (mul_pow _ _ _)
  have hG1 : L1 * (a * X0 + b * Y0) ≤ 0.01915 - 0.003496*c := by
    unfold a0 at ha2
    linarith only [sq_nonneg (L1 * (a * X0 + b * Y0) - 0.01896),hsq,
      ha2,hb2,hcr,sq_nonneg c,hcm,hcp]
  have final : 0.00134*|c| + 0.00219*r ≤ 0.00258 := by
    linarith only [sq_nonneg (|c| - 0.00134/0.00258),
      sq_nonneg (r - 0.00219/0.00258),hcr,sq_abs c]
  unfold A K at hG2
  unfold a b K at hG1
  unfold K at hG0 hG3
  linarith only [hG0,hG1,hG2,hG3,final,le_abs_self c,abs_nonneg c,hr]

set_option maxHeartbeats 3500000 in
-- The three exterior tilts are shared by the two chord endpoints.
theorem shifted_pairing {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (p : Plaquette3D M) (V : Link3D M → SU2Group)
    {is : List (Fin 4)} (hnd : is.Nodup) (hlen : is.length = 3) {i0 : Fin 4} (hi0 : i0 ∉ is)
    (y : SU2Group) :
    condList SU2Group (wilsonP χ β) (someLinks p is)
        (fun U ↦ χ (plaquetteHolonomy3D (Function.update U (plaqLinks3D p i0) y) p)) V ≤
      0.408 + 0.2 * χ (y * (V (plaqLinks3D p i0))⁻¹) := by
  have hβ : (0 : ℝ) ≤ β := by linarith
  have hβpos : (0 : ℝ) < β := by linarith
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have he0 : plaqLinks3D p i0 ∉ someLinks p is := by
    intro h
    obtain ⟨i, hi, hii⟩ := mem_someLinks.mp h
    by_cases hc : i = i0
    · exact hi0 (hc ▸ hi)
    · exact plaqLinks3D_ne hM p hc hii
  -- the fourth side, the split of `y` at it and the small rotation toward `y`
  obtain ⟨x0, hx0⟩ : ∃ x0 : SU2Group, x0 = V (plaqLinks3D p i0) := ⟨_, rfl⟩
  obtain ⟨a, c, r, ha, hr, hcr, hb⟩ := exists_split (y * x0⁻¹)
  have dot : χ (y * x0⁻¹) = 2*c := by
    have h0 := hb
    rw [← su2FundRep.ρ_one] at h0
    have he := chi_mul_of_rho_eq h0 (1 : SU2Group)
    simp only [one_mul, charPlaq_one, ha] at he
    linarith only [he]
  rw [← hx0,dot,show 0.2 * (2*c) = 0.4*c by ring]
  have hy : su2FundRep.ρ y =
      (c : ℂ) • su2FundRep.ρ x0 + (r : ℂ) • su2FundRep.ρ (a * x0) := by
    have h1 : su2FundRep.ρ (y * x0⁻¹) * su2FundRep.ρ x0 = su2FundRep.ρ y := by
      rw [← su2FundRep.ρ_mul, inv_mul_cancel_right]
    rw [← h1, hb, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      ← su2FundRep.ρ_mul a x0]
  obtain ⟨u, hu⟩ := exists_rot ha (p := 399 / 401) (q := 40 / 401) (by norm_num)
  have hy' : su2FundRep.ρ (u * x0) = ((399 / 401 : ℝ) : ℂ) • su2FundRep.ρ x0 +
      ((40 / 401 : ℝ) : ℂ) • su2FundRep.ρ (a * x0) := by
    rw [su2FundRep.ρ_mul u x0, hu, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, ← su2FundRep.ρ_mul a x0]
  -- the pairings: linear in the member, and the chord at the rotated member
  have f1 := sidesPair_linear hM β p is i0 V hy
  have f2 := sidesPair_linear hM β p is i0 V hy'
  have f3 := sidesPair_chord hM3 β p is hi0 he0 V (u * x0)
  have f4 := sidesPair_self β p is he0 V
  rw [← hx0] at f3 f4
  -- the chain rule at the field and at the field with the rotated fourth side
  obtain ⟨κ, s, hκ, hch⟩ := su2_some_chain hM hM3 hβ p V is hnd
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∏ i ∈ is.toFinset, tiltZ χ (κ i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.prod_pos fun i _ ↦ tiltZ_pos hχc (κ i)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, ∀ m, L m = ∏ i ∈ is.toFinset, spinLevel m (κ i) :=
    ⟨fun m ↦ ∏ i ∈ is.toFinset, spinLevel m (κ i), fun _ ↦ rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin 4 → SU2Group, ξ = subst4 is s (tupOf p V) := ⟨_, rfl⟩
  have hξ0 : ξ i0 = x0 := by
    rw [hξ, hx0]
    unfold subst4
    exact ite_eq_right hi0
  obtain ⟨k, hk⟩ := exists_word4_pairing ξ i0
  have hv : χ (word4 ξ) = χ (k * x0) := by
    have h := hk x0
    rwa [← hξ0, Function.update_eq_self, hξ0] at h
  have hv' : χ (word4 (Function.update ξ i0 (u * x0))) =
      399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0)) := by
    rw [hk, chi_mul_of_rho_eq hy' k]
  have hXY : χ (k * x0) ^ 2 + χ (k * (a * x0)) ^ 2 ≤ 4 := chi_sq_add_chi_sq_le ha k x0
  have hchV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      Z * (L m * spinChar m (word4 ξ)) := by
    intro m
    have h := hch m (tupOf p V)
    rw [tupField_tupOf hM, ← hξ, Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      L m * Z * spinChar m (word4 ξ) from h]
    ring
  have hchV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) =
      Z * (L m * spinChar m (word4 (Function.update ξ i0 (u * x0)))) := by
    intro m
    have h := hch m (Function.update (tupOf p V) i0 (u * x0))
    rw [← update_tupField hM, tupField_tupOf hM, subst4_update_of_not_mem hi0, ← hξ,
      Finset.prod_mul_distrib, ← hZdef, ← hL m] at h
    rw [show someE SU2Group (wilsonP χ β) p is (spinChar m)
        (Function.update V (plaqLinks3D p i0) (u * x0)) =
      L m * Z * spinChar m (word4 (Function.update ξ i0 (u * x0))) from h]
    ring
  -- the levels
  have hL0 : L 0 = 1 := by
    rw [hL]
    exact Finset.prod_eq_one fun i _ ↦ spinLevel_zero (κ i)
  have hLb : ∀ (m : ℕ) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) → |L m| ≤ ρ ^ 3 := by
    intro m ρ h
    rw [hL, Finset.abs_prod]
    calc ∏ i ∈ is.toFinset, |spinLevel m (κ i)| ≤ ∏ _i ∈ is.toFinset, ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
            (fun i _ ↦ h (κ i) (hκ i).1 (by linarith only [(hκ i).2, hβ2]))
      _ = ρ ^ 3 := by
          rw [Finset.prod_const, List.toFinset_card_of_nodup hnd, hlen]
  have htb : ∀ (m : ℕ) (g : SU2Group) (ρ : ℝ),
      (∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 146676 / 100000 → |spinLevel m κ'| ≤ ρ) →
        |L m * spinChar m g| ≤ ((m : ℝ) + 1) * ρ ^ 3 := by
    intro m g ρ h
    rw [abs_mul, mul_comm ((m : ℝ) + 1)]
    exact mul_le_mul (hLb m ρ h) (abs_spinChar_le m g) (abs_nonneg _)
      ((abs_nonneg _).trans (hLb m ρ h))
  have hL1 : |L 1| ≤ 17617 / 100000 :=
    (hLb 1 (56058 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).1).trans (by norm_num)
  have hL2 : |L 2| ≤ 1310 / 100000 :=
    (hLb 2 (23570 / 100000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.1).trans (by norm_num)
  -- the two families of terms
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ m, t m = L m * spinChar m (word4 ξ) :=
    ⟨fun m ↦ L m * spinChar m (word4 ξ), fun _ ↦ rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℝ,
      ∀ m, t' m = L m * spinChar m (word4 (Function.update ξ i0 (u * x0))) :=
    ⟨fun m ↦ L m * spinChar m (word4 (Function.update ξ i0 (u * x0))), fun _ ↦ rfl⟩
  have hsqV : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V = Z * t m :=
    fun m ↦ by rw [hchV m, ht m]
  have hsqV' : ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z * t' m :=
    fun m ↦ by rw [hchV' m, ht' m]
  have ht0 : t 0 = 1 := by rw [ht 0, hL0, spinChar_zero, mul_one]
  have ht0' : t' 0 = 1 := by rw [ht' 0, hL0, spinChar_zero, mul_one]
  have e0s : spinChar 0 = fun _ : SU2Group ↦ (1 : ℝ) := funext spinChar_zero
  have honeV : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1) V = Z := by
    have h := hsqV 0
    rw [e0s, ht0, mul_one] at h
    exact h
  have honeV' : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1)
      (Function.update V (plaqLinks3D p i0) (u * x0)) = Z := by
    have h := hsqV' 0
    rw [e0s, ht0', mul_one] at h
    exact h
  have hs2 : ∀ g : SU2Group, spinChar 2 g = χ g ^ 2 - 1 := by
    intro g
    have h : spinChar 2 g = χ g * spinChar 1 g - spinChar 0 g := spinChar_add_two 0 g
    rw [h, spinChar_one, spinChar_zero]
    ring
  have ht1 : t 1 = L 1 * χ (k * x0) := by rw [ht 1, spinChar_one, hv]
  have ht1' : t' 1 = L 1 * (399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) := by
    rw [ht' 1, spinChar_one, hv']
  have ht2 : t 2 = L 2 * (χ (k * x0) ^ 2 - 1) := by rw [ht 2, hs2, hv]
  have ht2' : t' 2 =
      L 2 * ((399 / 401 * χ (k * x0) + 40 / 401 * χ (k * (a * x0))) ^ 2 - 1) := by
    rw [ht' 2, hs2, hv']
  have hb3 : ∀ g : SU2Group, |L 3 * spinChar 3 g| ≤ 1936721771 / 1000000000000 := fun g ↦
    (htb 3 g (78524 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.1).trans
      (by norm_num)
  have hb4 : ∀ g : SU2Group, |L 4 * spinChar 4 g| ≤ 50150909 / 1000000000000 := fun g ↦
    (htb 4 g (21566 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.1).trans
      (by norm_num)
  have hb5 : ∀ g : SU2Group, |L 5 * spinChar 5 g| ≤ 762671 / 1000000000000 := fun g ↦
    (htb 5 g (5028 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.1).trans
      (by norm_num)
  have hb6 : ∀ g : SU2Group, |L 6 * spinChar 6 g| ≤ 7407 / 1000000000000 := fun g ↦
    (htb 6 g (1019 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.1).trans
      (by norm_num)
  have hb7 : ∀ g : SU2Group, |L 7 * spinChar 7 g| ≤ 51 / 1000000000000 := fun g ↦
    (htb 7 g (185 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb8 : ∀ g : SU2Group, |L 8 * spinChar 8 g| ≤ 1 / 1000000000000 := fun g ↦
    (htb 8 g (33 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.1).trans
      (by norm_num)
  have hb9 : ∀ g : SU2Group, |L 9 * spinChar 9 g| ≤ 1 / 1000000000000 := fun g ↦
    (htb 9 g (8 / 1000000) fun κ' h0 h1 ↦ (level_second_le h0 h1).2.2.2.2.2.2.2.2).trans
      (by norm_num)
  -- the three expansions
  have hK : 2 * β ≤ (((8 : ℕ) : ℝ) + 1) / 2 := by
    norm_num
    linarith
  have hε : 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ) ≤ 414622 / 10000000000 := by
    have hp : (2 * β) ^ 8 ≤ (2 * (48892 / 100000)) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc 2 * (2 * β) ^ 8 / ((8 : ℕ).factorial : ℝ)
        ≤ 2 * (2 * (48892 / 100000)) ^ 8 / ((8 : ℕ).factorial : ℝ) :=
          div_factorial_le (by linarith) 8
      _ ≤ 414622 / 10000000000 := by norm_num [Nat.factorial]
  obtain ⟨e0, he0, hD0⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 0
  obtain ⟨e1, he1, hD1⟩ := su2_someE_pow_exp_of_levels hβ p V is hK hZ hsqV honeV 1
  obtain ⟨e0', he0', hD0'⟩ := su2_someE_pow_exp_of_levels hβ p
    (Function.update V (plaqLinks3D p i0) (u * x0)) is hK hZ hsqV' honeV' 0
  have hD := hD0 10 (by norm_num)
  have hI := hD1 10 (by norm_num)
  have hD' := hD0' 10 (by norm_num)
  have he0b : |e0| ≤ 414622 / 10000000000 := by
    refine he0.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he0b' : |e0'| ≤ 414622 / 10000000000 := by
    refine he0'.trans ?_
    rw [pow_zero, one_mul]
    exact hε
  have he1b : |e1| ≤ 2 * (414622 / 10000000000) := by
    refine he1.trans ?_
    rw [pow_one]
    linarith only [hε]
  -- the numeric core
  have hcore := signed_core hβ1 hβ2 hcr hr hXY hL1 hL2 ht0 ht0' ht1 ht1' ht2 ht2'
    (by rw [ht 3]; exact hb3 _) (by rw [ht 4]; exact hb4 _) (by rw [ht 5]; exact hb5 _)
    (by rw [ht 6]; exact hb6 _) (by rw [ht 7]; exact hb7 _) (by rw [ht 8]; exact hb8 _)
    (by rw [ht 9]; exact hb9 _)
    (by rw [ht' 3]; exact hb3 _) (by rw [ht' 4]; exact hb4 _) (by rw [ht' 5]; exact hb5 _)
    (by rw [ht' 6]; exact hb6 _) (by rw [ht' 7]; exact hb7 _) (by rw [ht' 8]; exact hb8 _)
    (by rw [ht' 9]; exact hb9 _) he0b he0b' he1b
  -- the assembly
  have hφpos : ∀ g : SU2Group, 0 < χ g ^ 0 * Real.exp (β * χ g) := fun g ↦ by
    rw [pow_zero, one_mul]
    exact Real.exp_pos _
  have hDpos : 0 < someE SU2Group (wilsonP χ β) p is
      (fun g ↦ χ g ^ 0 * Real.exp (β * χ g)) V :=
    listInt_pos SU2Group (someLinks p is)
      (continuous_someIntegrand SU2Group hw p is
        (φ := fun g ↦ χ g ^ 0 * Real.exp (β * χ g))
        ((hχc.pow 0).mul (Real.continuous_exp.comp (continuous_const.mul hχc))))
      (fun U ↦ mul_pos (hφpos _)
        (someOuter_pos SU2Group (fun _ _ ↦ Real.exp_pos _) p is U)) V
  rw [condList_updPairing_eq hM3 β p is i0 V y, div_le_iff₀ hDpos]
  rw [f2] at f3
  rw [hD] at f3 ⊢
  rw [hD'] at f3
  rw [f4, hI] at f3 f1
  rw [f1]
  have h1 : 40 / 401 * β * sidesPair β p is i0 V (a * x0) ≤
      Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t' m + e0') -
        Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0) +
        2 / 401 * β * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) := by
    linarith only [f3]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 := mul_le_mul_of_nonneg_left hcore hZ.le
  have h4 : 40 / 401 * β *
      (c * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 1 m β * t m + e1)) +
        r * sidesPair β p is i0 V (a * x0)) ≤
      40 / 401 * β *
        ((0.408 + 0.4*c) * (Z * (∑ m ∈ Finset.range 10, shiftPoly 8 0 m β * t m + e0))) := by
    linarith only [h2, h3]
  exact le_of_mul_le_mul_left h4 (mul_pos (by norm_num) hβpos)

open Aperanton.WilsonHaarContraction4D.EndpointCycles
open Aperanton.ThreeAndTwoLinksOfASquare4D (othersOf othersOf_spec mem_othersOf)
open Aperanton.ClayYangMillsDefs

local notation "Λ" => (fun _ : Fin 3 ↦ 2 * 2)
local notation "Ω" => (Link3D Λ → SU2Group)
local notation "P" => Plaquette3D Λ
local notation "μ₃" => sliceHaar3D SU2Group Λ
local notation "W₀" => wilsonP χ (endpoint : ℝ)

/-- The deleted detour is replaced by the original bond at the same orientation. -/
def shorter (p : P) (i : Fin 4) (y : Ω → SU2Group) (X : Ω) : ℝ :=
  χ (y X * (X (plaqLinks3D p i))⁻¹)

set_option maxHeartbeats 1500000 in
-- The lower bound reverses the test only, leaving the field and the normalizer fixed.
theorem shifted_exp (p : P) (i : Fin 4) (V : Ω) (x : SU2Group) :
    |condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i (fun _ ↦ x)) V -
      0.2 * shorter p i (fun _ ↦ x) V| ≤ 0.408 := by
  have ub (z : SU2Group) :
      condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i (fun _ ↦ z)) V ≤
      0.408 + 0.2 * χ (z * (V (plaqLinks3D p i))⁻¹) :=
    shifted_pairing (M := Λ) (fun _ ↦ by decide) (fun _ ↦ by decide)
      (by norm_num [endpoint]) (by norm_num [endpoint]) p V
      (othersOf_spec i).1 (othersOf_spec i).2 (i0 := i) (fun h ↦ (mem_othersOf i i).mp h rfl) z
  have h := ub (su2NegOne * x)
  obtain ⟨a,u,_,_,hu⟩ := fixed_exterior_completion p i V
  have hx (z : SU2Group) : heldAt (someLinks p (othersOf i)) (fun _ : Ω ↦ z) :=
    fun _ _ _ ↦ rfl
  rw [hu _ (hx (su2NegOne*x)),mul_assoc,charPlaq_negOne_mul] at h
  have he : u * (su2NegOne * x) = su2NegOne * (u*x) := by
    rw [← mul_assoc,Subgroup.mem_center_iff.mp su2NegOne_mem_center u,mul_assoc]
  rw [he,charPlaq_negOne_mul] at h
  unfold shorter
  rw [abs_le]
  constructor
  · rw [hu _ (hx x)]
    linarith only [h]
  · linarith only [ub x]

theorem shifted_polynomial (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous (completion p i y)) (V : Ω) :
    |condList SU2Group endpointPlane (someLinks p (othersOf i)) (completion p i y) V -
      0.2 * shorter p i y V| ≤ 0.408000552 := by
  obtain ⟨a,u,_,_,hu⟩ := fixed_exterior_completion p i V
  have hz := shifted_exp p i V (y V)
  rw [hu _ (show heldAt (someLinks p (othersOf i)) (fun _ : Ω ↦ y V) from fun _ _ _ ↦ rfl),
    ← hu y hy] at hz
  exact (abs_sub_le _
    (condList SU2Group W₀ (someLinks p (othersOf i)) (completion p i y) V) _).trans
    ((add_le_add (completion_transfer p i hy hc V).2 hz).trans (by norm_num))

open Aperanton.WilsonHaarContraction4D.SeparatedPanel (held)
open private replace_mean from
  Aperanton.TheDoubleConditionalMeanOnTheSeparatedSixStepWilsonRows4D
open private plane_ct plane_pos fluctuation_cost sp_ct cInt from
  Aperanton.RationalWilsonContractionAndTheParityOfSharedSpinReadings4D
open private variance_range from
  Aperanton.AllDisjointRowsOfTheListedWilsonWalksAgainstTheHigherSpinSquare4D

def remainder (p : P) (i : Fin 4) (y : Ω → SU2Group) (V : Ω) :=
  condList SU2Group endpointPlane (someLinks p (othersOf i)) (completion p i y) V -
    0.2 * shorter p i y V

private theorem ct_shorter (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hc : Continuous y) : Continuous (shorter p i y) :=
  (continuous_charPlaq SU2Group su2FundRep).comp
    (hc.mul (continuous_apply (plaqLinks3D p i)).inv)

private theorem ct_remainder (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hc : Continuous y) (hg : Continuous (completion p i y)) :
    Continuous (remainder p i y) :=
  (continuous_condList SU2Group plane_ct plane_pos (someLinks p (othersOf i)) hg).sub
    (continuous_const.mul (ct_shorter p i hc))

theorem residual_energy (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous y) (hg : Continuous (completion p i y)) :
    sliceVariance (remainder p i y) ≤ 0.166464451 := by
  refine (variance_range (ct_remainder p i hc hg) 0 0.408000552 ?_).trans (by norm_num)
  intro V
  rw [sub_zero]
  exact shifted_polynomial p i hy hg V

private lemma read_linear {f g h : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    (∫ X, source f X * (g X - 0.2 * h X) ∂μ₃) =
      (∫ X, source f X * g X ∂μ₃) - 0.2 * ∫ X, source f X * h X ∂μ₃ := by
  have hs : Continuous (source f) :=
    (show Continuous density from sp_ct.1.div_const _).mul (hf.sub continuous_const)
  rw [← integral_const_mul]
  erw [← integral_sub (cInt μ₃ (hs.mul hg)) ((cInt μ₃ (hs.mul hh)).const_mul (0.2:ℝ))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun X ↦ by simp only [Pi.mul_apply]; ring

/-- The common density is used once. Only the second read changes.
No assertion about the sign of the discarded cross product is needed. -/
theorem covariance_difference (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hc : Continuous y) (hg : Continuous (completion p i y))
    {f : Ω → ℝ} (hf : Continuous f) (hh : held (someLinks p (othersOf i)) f) :
    (∫ X, source f X * completion p i y X ∂μ₃) -
      0.2 * (∫ X, source f X * shorter p i y X ∂μ₃) =
      ∫ X, source f X * remainder p i y X ∂μ₃ := by
  rw [replace_mean _ hg hf hh]
  exact (read_linear hf (continuous_condList SU2Group plane_ct plane_pos _ hg)
    (ct_shorter p i hc)).symm

theorem deviation (p : P) (i : Fin 4) {y : Ω → SU2Group}
    (hy : heldAt (someLinks p (othersOf i)) y)
    (hc : Continuous y) (hg : Continuous (completion p i y))
    {f : Ω → ℝ} (hf : Continuous f) (hh : held (someLinks p (othersOf i)) f) :
    ((∫ X, source f X * completion p i y X ∂μ₃) -
      0.2 * (∫ X, source f X * shorter p i y X ∂μ₃)) ^ 2 ≤
      sliceVariance f * 0.166464451 := by
  rw [covariance_difference p i hc hg hf hh]
  refine (signed_spatial_cauchy hf (ct_remainder p i hc hg)).trans
    (mul_le_mul_of_nonneg_left (residual_energy p i hy hc hg) ?_)
  rw [← fluctuation_cost hf]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

end
end Aperanton.WilsonHaarContraction4D.HeldDifference
