/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
import Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D
import Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D
import Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D
/-!
# The action of a level is near its sum of squares at the fields near the unit field

Namespace `Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D`.

## What it binds

A real function `F` of the link fields of SU(2) on a torus that no gauge transformation changes, the
action of a level, and the sum over all moves of the torus of the squares of weighted sums of the
links of one box, `moveSum (boxSquares w c)`. `unitChart` is the one chart round the unit field, and
`hess` the table of second derivatives. `rowEnergy w c` is the quadratic form of the sum of squares
for real fields: the sum over all moves and rows of the squares of the linear parts of the rows.

## What it proves

1. `chartLin`, `norm_dev_chartE_sub_le`: THE LINEAR PART OF THE CHART in quaternions, and the chart
   is its linear part up to twice the square. `two_mul_sq_chartLin`: IT KEEPS LENGTHS, exactly, up
   to the factor of the two norms.
2. `sq_rowForm_chart`, `sum_sq_rowForm_chart`: THE SQUARES OF THE LINEAR PARTS add up to half the
   sum over the three colours of the quadratic form.
3. `moveSum_unit`: the sum of squares is zero at the unit field.
4. `abs_sub_squares_le`: THE ACTION NEAR THE UNIT FIELD. If the rows of the second derivatives of
   `F` change by at most `h s` over the box with the half side `s`, and their form at the unit field
   is the quadratic form of the squares up to `ε` times the square of the point, then at a field
   with links within `ρ` of the unit `F` is its value at the unit field and the sum of squares, up
   to third powers of `ρ` and `9 / 2 ε ρ ^ 2` for each link.
5. `smallNearUnit_sub_squares`: the same as the one number `restNumber` that the comparison of two
   clean fields asks for (set 1222tp).

## The proof

The exact length follows from the two square norms of an element of the group less the unit, along a
line to the unit. A row is a linear form of the links, so its square on the three colours is the sum
of the squares on each. The action is taken to the second order at its critical point (set 1222th),
and the sum of squares to the second order by its combs (set 1222tk).

## The row

This is where the class of the levels is used: one quadratic form at the unit field and one bound of
the change of the second derivatives in one chart. The quadratic form of a level with its rows in
one box is what the chain of block averages above the level gives.

## The constants at the values the hypotheses force

With `h = κ X ^ C` and `ε = κ ^ (3 / 4)`, and links of the size `r t`, `r` the number of the sites
of a tile and `t` below an inverse power of `X`, all three parts of `restNumber` are a small
multiple of `κ`: the first and the last carry one more factor `t`, the middle one `κ ^ (- 1 / 4)`.

## The controls

The unit field: both sides are zero. The forged claim leaves out the distance of the two forms at
the unit field: it fails for an action that is twice the sum of squares.

## The field it works towards

The comparison of the action of a level with its quadratic part on clean fields, for the chance of a
rough place at the next level and the exchange of outsides (roots 2982, 3002) in the second
hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`norm_quatLin_le`; `chartLin`; `chartLin_apply`; `norm_chartLin_le`; `quatLin_one`;
`frobNorm_chartE_sub_le`; `norm_dev_chartE_sub_le`; `abs_tied_le`; `two_mul_sq_chartLin`;
`linkPart`; `norm_sq_linkPart`; `rowEnergy`; `rowEnergy_nonneg`; `sq_rowForm_chart`;
`sum_sq_rowForm_chart`; `moveSum_unit`; `second_chart`; `abs_sub_squares_le`; `restNumber`;
`smallNearUnit_sub_squares`.

## The domain of the statements

Every torus in four dimensions, every finite set of rows on a box of every side; fields with links
within `ρ` of the unit, `ρ` at most `1 / 6` and at most the inverse of `85` times the side of the
box, and below the radius of the logarithm of the group.
-/

set_option autoImplicit false

namespace Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D (lieTangent frobNorm frobNorm_nonneg frobNorm_add_le
  frobNorm_sub_rev frobInner_apply_sum frobInner_self_eq_frobNorm_sq)
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D (frobLogRadius)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_one)
open Aperanton.DividedDifferencesOfAOneParameterCurveOfACoarseLinkAreBounded4D
  (frobNorm_exp_sub_one_sub_self_le)
open Aperanton.TwistedSecondDerivative4D (hess)
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D (Tangent2 chartE
  mat two_mul_dist_sq)
open Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D (quatLin quat_eq_quatLin)
open Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D (dim2)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (num
  quatHom)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (offOne)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (SmallNearUnit)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (rowForm_map)
open Aperanton.AFunctionWithoutAPreferredGaugeIsSmallNearTheUnitFieldByItsSecondDerivatives4D

/-! ## Section 1. The linear part of the exponential chart in quaternions -/

section Linear

theorem norm_quatLin_le (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖quatLin M‖ ≤ frobNorm M := by
  refine le_of_sq_le_sq ?_ (frobNorm_nonneg M)
  have h1 : ‖quatLin M‖ ^ 2 =
      (M 0 0).re ^ 2 + (-(M 1 0).im) ^ 2 + (M 1 0).re ^ 2 + (-(M 0 0).im) ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rfl
  rw [h1, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  simp only [Fin.sum_univ_two]
  linarith only [mul_self_nonneg (M 0 1).re, mul_self_nonneg (M 0 1).im,
    mul_self_nonneg (M 1 1).re, mul_self_nonneg (M 1 1).im]

/-- The linear part of the exponential chart of SU(2), in quaternions. -/
def chartLin : Tangent2 →ₗ[ℝ] ℍ :=
  quatLin ∘ₗ (lieTangent su2Subgroup isClosed_su2Subgroup).subtype ∘ₗ
    (chartToLie su2Subgroup isClosed_su2Subgroup).toLinearEquiv.toLinearMap

theorem chartLin_apply (x : Tangent2) :
    chartLin x = quatLin (chartToLie su2Subgroup isClosed_su2Subgroup x).1 := rfl

theorem norm_chartLin_le (x : Tangent2) : ‖chartLin x‖ ≤ ‖x‖ := by
  rw [chartLin_apply]
  refine (norm_quatLin_le _).trans (le_of_eq ?_)
  exact frobNorm_chartToLie su2Subgroup isClosed_su2Subgroup x

theorem quatLin_one : quatLin (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have h := quat_eq_quatLin 1
  rw [quat_one] at h
  exact h.symm

/-- The matrix of a point of the chart less the unit and the linear part. -/
theorem frobNorm_chartE_sub_le {x : Tangent2} (hx : ‖x‖ ≤ 1 / 2) :
    frobNorm (mat (chartE x) - 1 - (chartToLie su2Subgroup isClosed_su2Subgroup x).1) ≤
      2 * ‖x‖ ^ 2 := by
  have h1 : frobNorm (chartToLie su2Subgroup isClosed_su2Subgroup x).1 = ‖x‖ :=
    frobNorm_chartToLie su2Subgroup isClosed_su2Subgroup x
  have h2 := frobNorm_exp_sub_one_sub_self_le
    (A := (chartToLie su2Subgroup isClosed_su2Subgroup x).1) (by rw [h1]; exact hx)
  rw [h1] at h2
  exact h2

/-- **THE CHART IS ITS LINEAR PART UP TO A SQUARE.** -/
theorem norm_dev_chartE_sub_le {x : Tangent2} (hx : ‖x‖ ≤ 1 / 2) :
    ‖dev (chartE x) - chartLin x‖ ≤ 2 * ‖x‖ ^ 2 := by
  have h1 : dev (chartE x) - chartLin x =
      quatLin (mat (chartE x) - 1 - (chartToLie su2Subgroup isClosed_su2Subgroup x).1) := by
    rw [map_sub, map_sub, quatLin_one, ← quat_eq_quatLin, ← chartLin_apply]
    rfl
  rw [h1]
  exact (norm_quatLin_le _).trans (frobNorm_chartE_sub_le hx)

/-- Four numbers near each other whose squares are tied. -/
theorem abs_tied_le {p q D E : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1 / 2) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (h1 : 2 * D ^ 2 = E ^ 2) (h2 : |D - q| ≤ 2 * p ^ 2) (h3 : |E - p| ≤ 2 * p ^ 2) :
    |2 * q ^ 2 - p ^ 2| ≤ 18 * p ^ 3 := by
  have hp0 : 0 ≤ p := hq.trans hqp
  have h4 : 2 * p ^ 2 ≤ p := by
    have h := mul_le_mul_of_nonneg_left hp hp0
    linarith only [h]
  have hD2 : D ≤ 2 * p := by
    have h := (abs_le.mp h2).2
    linarith only [h, h4, hqp]
  have hE2 : E ≤ 2 * p := by
    have h := (abs_le.mp h3).2
    linarith only [h, h4]
  have a1 : |(q - D) * (q + D)| ≤ 2 * p ^ 2 * (3 * p) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg hq hD)]
    exact mul_le_mul h2 (by linarith only [hqp, hD2]) (add_nonneg hq hD) (by positivity)
  have a2 : |(p - E) * (p + E)| ≤ 2 * p ^ 2 * (3 * p) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg hp0 hE)]
    exact mul_le_mul h3 (by linarith only [hE2]) (add_nonneg hp0 hE) (by positivity)
  have e : 2 * q ^ 2 - p ^ 2 = 2 * ((q - D) * (q + D)) - (p - E) * (p + E) := by
    linear_combination h1
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [a1, a2]

/-- **THE LINEAR PART OF THE CHART KEEPS LENGTHS**, up to the factor of the two norms. -/
theorem two_mul_sq_chartLin (x : Tangent2) : 2 * ‖chartLin x‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = ‖chartLin x‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ‖x‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by
    rw [ha]
    exact norm_nonneg _
  have b0 : 0 ≤ b := by
    rw [hb]
    exact norm_nonneg _
  have hab : a ≤ b := by
    rw [ha, hb]
    exact norm_chartLin_le x
  rw [← ha, ← hb]
  have key : ∀ t : ℝ, 0 < t → t * b ≤ 1 / 2 → |2 * a ^ 2 - b ^ 2| ≤ 18 * b ^ 3 * t := by
    intro t ht htb
    have hn : ‖t • x‖ = t * b := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, hb]
    have hl : chartLin (t • x) = t • chartLin x := map_smul chartLin t x
    have hs : ‖t • x‖ ≤ 1 / 2 := by
      rw [hn]
      exact htb
    obtain ⟨D, hD⟩ : ∃ D, D = ‖dev (chartE (t • x))‖ := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = frobNorm (mat (chartE (t • x)) - 1) := ⟨_, rfl⟩
    have h1 : 2 * D ^ 2 = E ^ 2 := by
      have h := two_mul_dist_sq (chartE (t • x)) 1
      rw [quat_one] at h
      rw [hD, hE]
      exact h
    have h2 : |D - t * a| ≤ 2 * (t * b) ^ 2 := by
      have h := norm_dev_chartE_sub_le hs
      have h' := abs_norm_sub_norm_le (dev (chartE (t • x))) (chartLin (t • x))
      have h'' : ‖chartLin (t • x)‖ = t * a := by
        rw [hl, norm_smul, Real.norm_of_nonneg ht.le, ha]
      rw [h'', ← hD] at h'
      rw [hn] at h
      exact h'.trans h
    have h3 : |E - t * b| ≤ 2 * (t * b) ^ 2 := by
      have h := frobNorm_chartE_sub_le hs
      rw [hn] at h
      obtain ⟨X, hX⟩ : ∃ X, X = mat (chartE (t • x)) - 1 := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (chartToLie su2Subgroup isClosed_su2Subgroup (t • x)).1 := ⟨_, rfl⟩
      have hY1 : frobNorm Y = t * b := by
        rw [hY, ← hn]
        exact frobNorm_chartToLie su2Subgroup isClosed_su2Subgroup (t • x)
      rw [← hX, ← hY] at h
      rw [← hX] at hE
      have k1 := frobNorm_add_le (X - Y) Y
      rw [sub_add_cancel] at k1
      have k2 := frobNorm_add_le (Y - X) X
      rw [sub_add_cancel, frobNorm_sub_rev Y X] at k2
      rw [hE, abs_le]
      exact ⟨by linarith only [k2, h, hY1], by linarith only [k1, h, hY1]⟩
    have hD0 : 0 ≤ D := by
      rw [hD]
      exact norm_nonneg _
    have hE0 : 0 ≤ E := by
      rw [hE]
      exact frobNorm_nonneg _
    have h4 := abs_tied_le (mul_nonneg ht.le a0) (mul_le_mul_of_nonneg_left hab ht.le) htb hD0 hE0
      h1 h2 h3
    have e : 2 * (t * a) ^ 2 - (t * b) ^ 2 = t ^ 2 * (2 * a ^ 2 - b ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg t)] at h4
    refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) (by positivity : 0 < t ^ 2)
    ring
  have h0 : |2 * a ^ 2 - b ^ 2| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / (2 * (b + 1))) (ε / (18 * b ^ 3 + 1)) := ⟨_, rfl⟩
    have t0 : 0 < t := by
      rw [ht]
      exact lt_min (by positivity) (by positivity)
    have t1 : t * (2 * (b + 1)) ≤ 1 := by
      have h : t ≤ 1 / (2 * (b + 1)) := by
        rw [ht]
        exact min_le_left _ _
      exact (le_div_iff₀ (by positivity)).mp h
    have t2 : t * (18 * b ^ 3 + 1) ≤ ε := by
      have h : t ≤ ε / (18 * b ^ 3 + 1) := by
        rw [ht]
        exact min_le_right _ _
      exact (le_div_iff₀ (by positivity)).mp h
    have h := key t t0 (by linarith only [t0, t1])
    linarith only [h, t0, t2]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end Linear
/-! ## Section 2. The quadratic form of the sum of squares in the coordinates of the chart -/

section Form

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

/-- The coordinates of one link as a tangent vector. -/
def linkPart (z : Link4D N × Fin dim2 → ℝ) (e : Link4D N) : Tangent2 :=
  WithLp.toLp 2 fun k ↦ z (e, k)

omit [∀ μ, NeZero (N μ)] in
theorem norm_sq_linkPart (z : Link4D N × Fin dim2 → ℝ) (e : Link4D N) :
    ‖linkPart z e‖ ^ 2 = ∑ k, z (e, k) ^ 2 := EuclideanSpace.real_norm_sq_eq _

/-- **THE QUADRATIC FORM OF THE SQUARES** for real fields: the sum over all moves and rows of the
    squares of the linear parts of the rows. -/
def rowEnergy (w : α → Fin 4 → Fin n) (c : α → Place n → ℝ) (A : Link4D N → ℝ) : ℝ :=
  ∑ p : (Fin 4 → Bool) × Site4D N, ∑ a, rowForm w c p A a ^ 2

theorem rowEnergy_nonneg (A : Link4D N → ℝ) : 0 ≤ rowEnergy w c A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype α] [∀ μ, NeZero (N μ)] in
/-- **ONE ROW OF THE LINEAR PARTS OF A POINT OF THE CHART**: its square is half the sum over the
    colours of the squares of the rows of the coordinates. -/
theorem sq_rowForm_chart (z : Link4D N × Fin dim2 → ℝ) (p : (Fin 4 → Bool) × Site4D N) (a : α) :
    ‖rowForm w c p (fun e ↦ chartLin (linkPart z e)) a‖ ^ 2 =
      1 / 2 * ∑ k, rowForm w c p (fun e ↦ z (e, k)) a ^ 2 := by
  have h1 := two_mul_sq_chartLin (rowForm w c p (linkPart z) a)
  have h2 : ‖rowForm w c p (linkPart z) a‖ ^ 2 =
      ∑ k, rowForm w c p (fun e ↦ z (e, k)) a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine sum_congr rfl fun k _ ↦ congrArg (· ^ 2) ?_
    obtain ⟨L, hL⟩ : ∃ L : Tangent2 →ₗ[ℝ] ℝ, ∀ x, L x = x k :=
      ⟨{ toFun := fun x ↦ x k
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩
    have h3 := rowForm_map w c L p (linkPart z) a
    have h4 : (fun e ↦ L (linkPart z e)) = fun e ↦ z (e, k) := funext fun e ↦ hL _
    rw [h4, hL] at h3
    exact h3.symm
  rw [rowForm_map w c chartLin p (linkPart z) a]
  linarith only [h1, h2]

/-- **THE SQUARES OF THE LINEAR PARTS OF A POINT OF THE CHART** add up to half the sum over the
    colours of the quadratic form. -/
theorem sum_sq_rowForm_chart (z : Link4D N × Fin dim2 → ℝ) :
    ∑ p : (Fin 4 → Bool) × Site4D N, ∑ a, ‖rowForm w c p (fun e ↦ chartLin (linkPart z e)) a‖ ^ 2 =
      1 / 2 * ∑ k, rowEnergy w c fun e ↦ z (e, k) := by
  have h1 : ∑ k, rowEnergy w c (fun e ↦ z (e, k)) =
      ∑ p : (Fin 4 → Bool) × Site4D N, ∑ a, ∑ k, rowForm w c p (fun e ↦ z (e, k)) a ^ 2 := by
    unfold rowEnergy
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_comm]
  rw [h1, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ ↦ sq_rowForm_chart z p a

end Form

/-! ## Section 3. The action of a level near the unit field -/

section Near

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} {α : Type*} [Fintype α]
  {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}

/-- The sum of squares is zero at the unit field. -/
theorem moveSum_unit : moveSum (boxSquares w c) (fun _ : Link4D N ↦ (1 : SU2Group)) = 0 := by
  unfold moveSum
  refine sum_eq_zero fun p _ ↦ ?_
  have h1 : pullBack (isoMap p.1 p.2) (fun _ : Link4D N ↦ (1 : SU2Group)) = fun _ ↦ 1 :=
    funext fun e ↦ pullBack_map (1 : SU2Group →* SU2Group) (isoMap p.1 p.2) (fun _ ↦ 1) e
  rw [h1]
  unfold boxSquares
  refine sum_eq_zero fun a _ ↦ ?_
  have h2 : boxRow w c (fun _ : Link4D N ↦ (1 : SU2Group)) a = 0 := by
    unfold boxRow
    refine sum_eq_zero fun q _ ↦ ?_
    have h3 : combLink (fun _ : Link4D N ↦ (1 : SU2Group)) 0 (num (w a)) (num q.1) q.2 = 1 :=
      combLink_map (1 : SU2Group →* SU2Group) (fun _ ↦ 1) 0 (num (w a)) (num q.1) q.2
    rw [h3, dev_one, smul_zero]
  rw [h2, norm_zero, sq, zero_mul]

omit [∀ μ, NeZero (N μ)] in
/-- A link of a point of the chart is its linear part to the second order. -/
theorem second_chart {z : Link4D N × Fin dim2 → ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h6 : 6 * ρ ≤ 1)
    (e : Link4D N) (hz : ∑ k, z (e, k) ^ 2 ≤ (3 * ρ) ^ 2) (hd : ‖dev (unitChart z e)‖ ≤ ρ) :
    Second (5 * ρ) 1 (unitChart z e) (chartLin (linkPart z e)) := by
  have h1 : ‖linkPart z e‖ ^ 2 ≤ (3 * ρ) ^ 2 := by
    rw [norm_sq_linkPart]
    exact hz
  have h2 : ‖linkPart z e‖ ≤ 1 / 2 :=
    (le_of_sq_le_sq h1 (by positivity)).trans (by linarith only [h6])
  have h3 : ‖dev (unitChart z e) - chartLin (linkPart z e)‖ ≤ 18 * ρ ^ 2 := by
    refine (norm_dev_chartE_sub_le h2).trans ?_
    linarith only [h1]
  have h4 : ‖dev (unitChart z e)‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have h5 : (0 : ℝ) ≤ ρ ^ 2 := sq_nonneg ρ
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]
    linarith only [hd, h0]
  · rw [Nat.cast_one, one_mul]
    linarith only [h3, h5]
  · have h7 : dev (unitChart z e)⁻¹ + chartLin (linkPart z e) =
        dev (unitChart z e)⁻¹ + dev (unitChart z e) -
          (dev (unitChart z e) - chartLin (linkPart z e)) := by abel
    rw [Nat.cast_one, one_mul, h7]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_dev_inv_add]
    linarith only [h3, h4, h5]

/-- **THE ACTION OF A LEVEL IS NEAR ITS SUM OF SQUARES AT THE FIELDS NEAR THE UNIT FIELD.** Let no
    gauge transformation change `F`, let the rows of its second derivatives in the chart of the unit
    field change by at most `h s` over the box with the half side `s`, and let the form of its
    second derivatives at the unit field be the quadratic form of the squares up to `ε` times the
    square of the point. Then at a field with links within `ρ` of the unit `F` is its value at the
    unit field and the sum of squares, up to third powers of `ρ` and `9 / 2 ε ρ ^ 2` for each
    link. -/
theorem abs_sub_squares_le {F : (Link4D N → SU2Group) → ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V) {R h ε : ℝ}
    (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    (h0 : 0 ≤ h) (hε0 : 0 ≤ ε)
    (hq : ∀ y : Link4D N × Fin dim2 → ℝ, |∑ i, ∑ j,
      hess (fun z : Link4D N × Fin dim2 → ℝ ↦ F (unitChart z)) 0 i j * (y i * y j) -
        ∑ k, rowEnergy w c fun e ↦ y (e, k)| ≤ ε * ∑ i, y i ^ 2)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hR : 3 * ρ ≤ R)
    (hρ : 3 / 2 * ρ < frobLogRadius su2Subgroup isClosed_su2Subgroup) (h6 : 6 * ρ ≤ 1)
    (hn : 85 * (n : ℝ) * ρ ≤ 1) {V : Link4D N → SU2Group} (hV : ∀ e, ‖dev (V e)‖ ≤ ρ) :
    |F V - moveSum (boxSquares w c) V - F fun _ ↦ 1| ≤
      (27 * h * ρ ^ 3 + 9 / 2 * ε * ρ ^ 2 +
        12 * (∑ a, (∑ q, |c a q|) ^ 2) * (85 * n * ρ) ^ 3) * Fintype.card (Link4D N) := by
  classical
  obtain ⟨z, hz, hz2, m1⟩ := exists_second_order hg hd hh h0 hρ0 hR hρ hV
  obtain ⟨f, hf⟩ : ∃ f : (Link4D N × Fin dim2 → ℝ) → ℝ, f = fun z ↦ F (unitChart z) := ⟨_, rfl⟩
  rw [← hf] at hq m1
  -- the two forms of the second order
  have m2 := hq z
  have m4 := mul_le_mul_of_nonneg_left (sum_sq_links_le hz2) hε0
  -- the sum of squares
  have hsec : ∀ e, Second (5 * ρ) 1 (V e) (chartLin (linkPart z e)) := by
    intro e
    rw [← hz]
    refine second_chart hρ0 h6 e (hz2 e) ?_
    rw [hz]
    exact hV e
  have e17 : ((17 * n : ℕ) : ℝ) * (5 * ρ) = 85 * n * ρ := by
    push_cast
    ring
  have m5 := abs_moveSum_sub_form_le (w := w) (c := c) (by positivity : (0 : ℝ) ≤ 5 * ρ)
    (by rw [e17]; exact hn) hsec
  rw [e17, sum_sq_rowForm_chart] at m5
  have hcard : (Fintype.card ((Fin 4 → Bool) × Site4D N) : ℝ) = 4 * Fintype.card (Link4D N) := by
    have k1 : Fintype.card ((Fin 4 → Bool) × Site4D N) = 4 * Fintype.card (Link4D N) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      ring
    exact_mod_cast k1
  have m6 : (Fintype.card ((Fin 4 → Bool) × Site4D N) : ℝ) *
      ∑ a, 3 * (∑ q, |c a q|) ^ 2 * (85 * n * ρ) ^ 3 =
        12 * (∑ a, (∑ q, |c a q|) ^ 2) * (85 * n * ρ) ^ 3 * Fintype.card (Link4D N) := by
    rw [hcard, ← sum_mul, ← mul_sum]
    ring
  rw [m6] at m5
  -- the three parts together
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i, ∑ j, hess f 0 i j * (z i * z j) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ k, rowEnergy w c fun e ↦ z (e, k) := ⟨_, rfl⟩
  rw [← hA] at m1
  rw [← hA, ← hB] at m2
  rw [← hB] at m5
  have u1 := abs_le.mp m1
  have u2 := abs_le.mp (m2.trans m4)
  have u3 := abs_le.mp m5
  rw [abs_le]
  constructor
  · linarith only [u1.1, u2.1, u3.2]
  · linarith only [u1.2, u2.2, u3.1]

/-- The number that `SmallNearUnit` asks for, from the change `h` of the second derivatives, their
    distance `ε` from the quadratic form at the unit field, and the rows. -/
def restNumber (n : ℕ) (h ε r t W : ℝ) : ℝ :=
  27 * h * r ^ 3 * t + 9 / 2 * ε * r ^ 2 + 12 * W * (85 * n * r) ^ 3 * t

/-- **WHAT THE ACTION IS BESIDE ITS SUM OF SQUARES IS SMALL NEAR THE UNIT FIELD.** -/
theorem smallNearUnit_sub_squares {F : (Link4D N → SU2Group) → ℝ}
    (hg : ∀ (g : Site4D N → SU2Group) V, F (gaugeTransform4D g V) = F V) {R h ε : ℝ}
    (hd : ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ R) →
      ContDiffAt ℝ 2 (fun z ↦ F (unitChart z)) z)
    (hh : ∀ s, s ≤ R → ∀ z : Link4D N × Fin dim2 → ℝ, (∀ i, |z i| ≤ s) → ∀ i,
      ∑ j, |hess (fun z ↦ F (unitChart z)) z i j - hess (fun z ↦ F (unitChart z)) 0 i j| ≤ h * s)
    (h0 : 0 ≤ h) (hε0 : 0 ≤ ε)
    (hq : ∀ y : Link4D N × Fin dim2 → ℝ, |∑ i, ∑ j,
      hess (fun z : Link4D N × Fin dim2 → ℝ ↦ F (unitChart z)) 0 i j * (y i * y j) -
        ∑ k, rowEnergy w c fun e ↦ y (e, k)| ≤ ε * ∑ i, y i ^ 2)
    {r t : ℝ} (hr : 0 ≤ r) (hR : 3 * (r * t) ≤ R)
    (hρ : 3 / 2 * (r * t) < frobLogRadius su2Subgroup isClosed_su2Subgroup)
    (h6 : 6 * (r * t) ≤ 1) (hn : 85 * (n : ℝ) * (r * t) ≤ 1) :
    SmallNearUnit (offOne quatHom) (fun V ↦ F V - moveSum (boxSquares w c) V)
      (restNumber n h ε r t (∑ a, (∑ q, |c a q|) ^ 2)) r t := by
  intro V s s0 st _ hV
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ∑ a, (∑ q, |c a q|) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hst : r * s ≤ r * t := mul_le_mul_of_nonneg_left st hr
  have h1 := abs_sub_squares_le hg hd hh h0 hε0 hq (mul_nonneg hr s0)
    ((mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 3)).trans hR)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 3 / 2)) hρ)
    ((mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 6)).trans h6)
    ((mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ 85 * n)).trans hn) (V := V)
    fun e ↦ by
      rw [norm_dev_eq]
      exact hV e
  have h2 : F V - moveSum (boxSquares w c) V -
      (F (fun _ ↦ 1) - moveSum (boxSquares w c) fun _ : Link4D N ↦ (1 : SU2Group)) =
        F V - moveSum (boxSquares w c) V - F fun _ ↦ 1 := by
    rw [moveSum_unit, sub_zero]
  change |F V - moveSum (boxSquares w c) V -
      (F (fun _ ↦ 1) - moveSum (boxSquares w c) fun _ : Link4D N ↦ (1 : SU2Group))| ≤ _
  rw [h2]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [← hW]
  have s3 : s ^ 3 ≤ t * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right st (sq_nonneg s)
    linarith only [h]
  have p1 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 27 * h * r ^ 3)
  have p2 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 12 * W * (85 * n * r) ^ 3)
  unfold restNumber
  linarith only [p1, p2]

end Near

end

end Aperanton.TheActionOfALevelIsNearItsSumOfSquaresAtTheFieldsNearTheUnitField4D
