/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D
import Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
import Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D
/-!
# The difference of two plaquettes is seen by the differences of the rows near it

Namespace `Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D`.

## What it binds

Two SU(2) link fields `U₁`, `U₂` on a torus of four dimensions, one plaquette `P` and the box
`around m P.1` round it, the moves of the torus that take the box with `n` places a side into it
(`nearMoves`, set 1222tn), and a family of rows whose squares see the plaquette for real fields
(`SeesPlaquette`, set 1222tm). In the box the plaquettes of both fields have the size `q ≤ 1`, the
links of the two fields part by at most `β` and their plaquettes by at most `γ`.

## What it proves

1. `exists_pair_gauge`: TWO FIELDS IN THE GAUGES OF THEIR OWN COMBS IN ONE BOX with `L` links a side
   are within `4 L q` of the unit field and part by at most `4 L (γ + 8 L β q)`; the two gauges part
   by at most `4 L β`. No smallness of `β` or `γ` is asked.
2. `wordLaw_pair`, `pair_rows_le`, `pair_plaquette_le`: the words of two such fields to the second
   order. The difference of two rows is the row of the difference field up to a size times a
   difference.
3. `one_gap_le`: THE DIFFERENCE OF ONE PLAQUETTE. Its square is at most four times the weighted sum
   of the squares of the differences of the rows near it, plus `gapError` times `γ ^ 2` and
   `gapRest` times `(q β) ^ 2`.
4. `gaps_le_rows`: THE SAME SUMMED WITH WEIGHTS over all plaquettes, where the weight of a plaquette
   is at most the weights of the plaquettes and of the moves near it.

## The proof

One gauge for the pair of fields comes from the comb paths alone (set 1222ub): a link in it is a
product of at most `4 L` plaquettes carried along walks, and a conjugate sees the difference of the
two walks only beside the plaquette. The two fields in their gauges are cut off outside the box, and
the linear statement on the rows is applied to their difference. Each row and the plaquette turn by
one element of each gauge, so that the difference of the turns stands beside their sizes.

## The row

Set 1222tn has this for one field against the unit field. Here two fields that are both far from the
unit field are compared, and the difference of the links enters only with the size of the plaquettes
in front. The statement turns the gain of an exchange of parts, which is a sum of squares of
differences of rows (set 1222ug), into squares of differences of plaquettes.

## The constants at the values the hypotheses force

`gapError n m W τ t = (8 W + 4) M ^ 2 t ^ 2 + 256 τ (2 m + 2) ^ 4 (2 m + 1) ^ 2` with
`M = 10 ^ 5 n ^ 2 (2 m + 1) ^ 3`: powers of the radius times the square of the clean threshold and
times the number `τ`, which falls exponentially in `m`. The factor of the sum over the plaquettes is
this number times `6 (2 m + 2) ^ 4`, and it is below one half for a clean threshold that is a high
negative power of the radius.

## The controls

Equal fields: `β = γ = 0`, all sides are zero. One field and its gauge transform: the plaquettes
part by their size times the difference of the gauges, which is the last term. The forged claim
leaves the size out of the difference of the links in the gauges.

## The field it works towards

Two pairs that cannot save over the action of a level are one in one gauge, and with it the exchange
of outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`norm_quat_mul_sub_le`; `norm_quat_inv_sub`; `dev_sub_dev`; `norm_turns_sub_le`; `walk_pair_le`;
`loops_pair_le`; `exists_pair_gauge`; `PairNear`; `PairWord`; `pairNear_mul`; `pairNear_mono`;
`pairNear_one`; `wordLaw_pair`; `pairWord_letter`; `pair_comb_eq`; `pair_rows_le`;
`pair_plaquette_le`; `boxRow_gauge`; `loops_of_plaquettes`; `gapNumber`; `gapError`; `gapRest`;
`gapNumber_nonneg`; `gapError_nonneg`; `gapRest_nonneg`; `gapError_mono`; `gap_numbers`;
`sq_two_le`; `one_gap_le`; `gaps_le_rows`.

## The domain of the statements

Every torus of four dimensions with more than `2 m + 2` sites on every axis, SU(2), every finite
family of rows with weights that are zero at the links that leave the box.
-/

set_option autoImplicit false

namespace Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D



noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (loop loop_swap)
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (quat_inv_star)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt num
  num_lt)
open Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
open Aperanton.TheChangeOfAFunctionInABoxIsReadOffItsTilesByCopiesOfTheBox4D (isoMap isoMap_fit)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (baseBox squaresIn)
open Aperanton.TheSumOfALocalFunctionOverAllMovesOfATorusSeesTwoFarChangesSeparately4D (movedLink
  pullBack_isoMap_congr)
open Aperanton.ALinkInTheGaugeOfACombNearTheUnitIsASumOfLinksUpToASquare4D (dev dev_one dev_mul
  norm_dev_inv norm_dev_mul_le dev_conj combSum sumField combLink combLink_gauge combLink_map
  pullBack_map)
open Aperanton.TheSquaresOfWeightedSumsOfTheLinksOfABoxAreBoundedByThePlaquettesNearIt4D
open Aperanton.APlaquetteOfACleanFieldIsBoundedByTheSquaresOfTheBoxesNearIt4D (plaqSum plaqSum_eq
  SeesPlaquette sees_quat norm_dev_conj linksOf)
open Aperanton.TheEnergyOfACleanFieldIsBoundedByTheSquaresOfTheMovesNearIt4D (around linksIn
  nearMoves movedLink_near linksOf_near card_linksIn_le card_filter_around_le squaresIn_around)
open Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D (Walk Loops
  exists_gauge_loops)
open Aperanton.FourFieldsNearTheUnitFieldInTheCoordinatesOfTheChartAndTheirWordsToSecondOrder4D
  (WordLaw word_place)

/-! ## Section 1. Two fields in the gauges of their own combs -/

section Gauge

theorem norm_quat_mul_sub_le (a b a' b' : SU2Group) :
    ‖quat (a * b) - quat (a' * b')‖ ≤ ‖quat a - quat a'‖ + ‖quat b - quat b'‖ := by
  have e : quat (a * b) - quat (a' * b') =
      (quat a - quat a') * quat b + quat a' * (quat b - quat b') := by
    rw [quat_mul, quat_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]

theorem norm_quat_inv_sub (a b : SU2Group) : ‖quat a⁻¹ - quat b⁻¹‖ = ‖quat a - quat b‖ := by
  rw [quat_inv_star, quat_inv_star, ← star_sub, Quaternion.norm_star]

theorem dev_sub_dev (a b : SU2Group) : dev a - dev b = quat a - quat b :=
  sub_sub_sub_cancel_right _ _ _

/-- **TWO QUATERNIONS TURNED BY TWO ELEMENTS**: the difference sees that of the two turns only
    beside the quaternions themselves. -/
theorem norm_turns_sub_le (a b : SU2Group) (x y : ℍ) :
    ‖quat a * x * quat a⁻¹ - quat b * y * quat b⁻¹‖ ≤
      ‖x - y‖ + 2 * (‖quat a - quat b‖ * ‖y‖) := by
  have e : quat a * x * quat a⁻¹ - quat b * y * quat b⁻¹ =
      quat a * (x - y) * quat a⁻¹ + (quat a - quat b) * y * quat a⁻¹ +
        quat b * y * (quat a⁻¹ - quat b⁻¹) := by noncomm_ring
  rw [e]
  have h1 := norm_add_le (quat a * (x - y) * quat a⁻¹ + (quat a - quat b) * y * quat a⁻¹)
    (quat b * y * (quat a⁻¹ - quat b⁻¹))
  have h2 := norm_add_le (quat a * (x - y) * quat a⁻¹) ((quat a - quat b) * y * quat a⁻¹)
  have e1 : ‖quat a * (x - y) * quat a⁻¹‖ = ‖x - y‖ := by
    rw [norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]
  have e2 : ‖(quat a - quat b) * y * quat a⁻¹‖ = ‖quat a - quat b‖ * ‖y‖ := by
    rw [norm_mul, norm_mul, norm_quat, mul_one]
  have e3 : ‖quat b * y * (quat a⁻¹ - quat b⁻¹)‖ = ‖quat a - quat b‖ * ‖y‖ := by
    rw [norm_mul, norm_mul, norm_quat, one_mul, norm_quat_inv_sub, mul_comm]
  linarith only [h1, h2, e1, e2, e3]

variable {N : Fin 4 → ℕ} {W : Link4D N → SU2Group × SU2Group} {A : Set (Site4D N)} {β γ q : ℝ}

/-- **TWO FIELDS ALONG ONE WALK** part by at most the sum of the differences of their links. -/
theorem walk_pair_le (hU : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A →
      ‖quat (W (z, ν)).2 - quat (W (z, ν)).1‖ ≤ β) {m : ℕ} {g : SU2Group × SU2Group}
    (h : Walk W A m g) : ‖quat g.2 - quat g.1‖ ≤ m * β := by
  induction h with
  | nil =>
    refine le_of_eq ?_
    change ‖quat 1 - quat 1‖ = ((0 : ℕ) : ℝ) * β
    rw [sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | @out m g _ z ν hz hz' ih =>
    have h1 := norm_quat_mul_sub_le g.2 (W (z, ν)).2 g.1 (W (z, ν)).1
    have h2 := hU z ν hz hz'
    change ‖quat (g.2 * (W (z, ν)).2) - quat (g.1 * (W (z, ν)).1)‖ ≤ ((m + 1 : ℕ) : ℝ) * β
    rw [Nat.cast_add_one, add_mul, one_mul]
    linarith only [h1, h2, ih]
  | @back m g _ z ν hz hz' ih =>
    have h1 := norm_quat_mul_sub_le g.2 (W (z, ν)).2⁻¹ g.1 (W (z, ν)).1⁻¹
    have h2 := hU z ν hz hz'
    rw [norm_quat_inv_sub (W (z, ν)).2] at h1
    change ‖quat (g.2 * (W (z, ν)).2⁻¹) - quat (g.1 * (W (z, ν)).1⁻¹)‖ ≤ ((m + 1 : ℕ) : ℝ) * β
    rw [Nat.cast_add_one, add_mul, one_mul]
    linarith only [h1, h2, ih]

/-- **TWO FIELDS IN ONE PRODUCT OF CARRIED PLAQUETTES.** Both products are near one by the sizes of
    the plaquettes, and they part by the differences of the plaquettes and by those of the walks
    beside the plaquettes. -/
theorem loops_pair_le (hβ : 0 ≤ β) (hU : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A →
      ‖quat (W (z, ν)).2 - quat (W (z, ν)).1‖ ≤ β)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ A → shiftSite4D z μ ∈ A → shiftSite4D z ν ∈ A →
      shiftSite4D (shiftSite4D z μ) ν ∈ A → ‖dev (loop W z μ ν).1‖ ≤ q ∧
        ‖dev (loop W z μ ν).2‖ ≤ q ∧ ‖quat (loop W z μ ν).2 - quat (loop W z μ ν).1‖ ≤ γ)
    {Λ c : ℕ} {g : SU2Group × SU2Group} (h : Loops W A Λ c g) :
    ‖dev g.1‖ ≤ c * q ∧ ‖dev g.2‖ ≤ c * q ∧
      ‖quat g.2 - quat g.1‖ ≤ c * (γ + 2 * (Λ * β * q)) := by
  induction h with
  | nil =>
    have e : ‖dev 1‖ ≤ ((0 : ℕ) : ℝ) * q :=
      le_of_eq (by rw [dev_one, norm_zero, Nat.cast_zero, zero_mul])
    refine ⟨e, e, le_of_eq ?_⟩
    change ‖quat 1 - quat 1‖ = ((0 : ℕ) : ℝ) * (γ + 2 * (Λ * β * q))
    rw [sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | @cons c k g p _ hw hk z μ ν hμν h1 h2 h3 h4 ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨p1, p2, p3⟩ := hp z μ ν hμν h1 h2 h3 h4
    have w1 : ‖quat p.2 - quat p.1‖ ≤ Λ * β :=
      (walk_pair_le hU hw).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hβ)
    have e1 : ∀ a b d : SU2Group, ‖dev (a * b * a⁻¹ * d)‖ ≤ ‖dev b‖ + ‖dev d‖ := fun a b d ↦ by
      refine (norm_dev_mul_le _ _).trans (le_of_eq ?_)
      rw [norm_dev_conj]
    have c1 : ((c + 1 : ℕ) : ℝ) = c + 1 := Nat.cast_add_one c
    rw [c1]
    refine ⟨(e1 p.1 (loop W z μ ν).1 g.1).trans ?_, (e1 p.2 (loop W z μ ν).2 g.2).trans ?_, ?_⟩
    · linarith only [p1, i1]
    · linarith only [p2, i2]
    · have h5 := norm_quat_mul_sub_le (p.2 * (loop W z μ ν).2 * p.2⁻¹) g.2
        (p.1 * (loop W z μ ν).1 * p.1⁻¹) g.1
      have h6 := norm_turns_sub_le p.2 p.1 (dev (loop W z μ ν).2) (dev (loop W z μ ν).1)
      rw [← dev_conj, ← dev_conj, dev_sub_dev, dev_sub_dev] at h6
      have h7 : ‖quat p.2 - quat p.1‖ * ‖dev (loop W z μ ν).1‖ ≤ Λ * β * q :=
        mul_le_mul w1 p1 (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hβ)
      change ‖quat (p.2 * (loop W z μ ν).2 * p.2⁻¹ * g.2) -
        quat (p.1 * (loop W z μ ν).1 * p.1⁻¹ * g.1)‖ ≤ _
      linarith only [h5, h6, h7, p3, i3]

/-- **TWO FIELDS IN THE GAUGES OF THEIR OWN COMBS IN ONE BOX.** With plaquettes of the size `q`,
    differences of the plaquettes of at most `γ` and differences of the links of at most `β`, the
    links in the two gauges are within `4 L q` of one, they part by at most `4 L (γ + 8 L β q)`, and
    the two gauges part by at most `4 L β`. The difference of the links stands beside the size of
    the plaquettes only. -/
theorem exists_pair_gauge (U₁ U₂ : Link4D N → SU2Group) (x₀ : Site4D N) {n : Fin 4 → ℕ} {L : ℕ}
    (hn : ∀ κ, n κ + 1 < N κ) (hL : ∀ κ, n κ ≤ L) (hβ : 0 ≤ β) (hq : 0 ≤ q) (hγ : 0 ≤ γ)
    (hU : ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
      ‖quat (U₂ (z, ν)) - quat (U₁ (z, ν))‖ ≤ β)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ baseBox x₀ n → shiftSite4D z μ ∈ baseBox x₀ n →
      shiftSite4D z ν ∈ baseBox x₀ n → shiftSite4D (shiftSite4D z μ) ν ∈ baseBox x₀ n →
        ‖dev (loop U₁ z μ ν)‖ ≤ q ∧ ‖dev (loop U₂ z μ ν)‖ ≤ q ∧
          ‖quat (loop U₂ z μ ν) - quat (loop U₁ z μ ν)‖ ≤ γ) :
    ∃ g₁ g₂ : Site4D N → SU2Group,
      (∀ z ∈ baseBox x₀ n, ‖quat (g₂ z) - quat (g₁ z)‖ ≤ 4 * L * β) ∧
        ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
          ‖dev (gaugeTransform4D g₁ U₁ (z, ν))‖ ≤ 4 * L * q ∧
            ‖dev (gaugeTransform4D g₂ U₂ (z, ν))‖ ≤ 4 * L * q ∧
              ‖dev (gaugeTransform4D g₂ U₂ (z, ν)) - dev (gaugeTransform4D g₁ U₁ (z, ν))‖ ≤
                4 * L * (γ + 8 * (L * β * q)) := by
  obtain ⟨W, hW⟩ : ∃ W : Link4D N → SU2Group × SU2Group, W = fun l ↦ (U₁ l, U₂ l) := ⟨_, rfl⟩
  have hU' : ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
      ‖quat (W (z, ν)).2 - quat (W (z, ν)).1‖ ≤ β := by
    rw [hW]
    exact hU
  have hp' : ∀ z μ ν, μ ≠ ν → z ∈ baseBox x₀ n → shiftSite4D z μ ∈ baseBox x₀ n →
      shiftSite4D z ν ∈ baseBox x₀ n → shiftSite4D (shiftSite4D z μ) ν ∈ baseBox x₀ n →
        ‖dev (loop W z μ ν).1‖ ≤ q ∧ ‖dev (loop W z μ ν).2‖ ≤ q ∧
          ‖quat (loop W z μ ν).2 - quat (loop W z μ ν).1‖ ≤ γ := by
    rw [hW]
    exact hp
  obtain ⟨g, hw, hl⟩ := exists_gauge_loops W x₀ hn hL
  have cast4 : ((4 * L : ℕ) : ℝ) = 4 * L := by rw [Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨fun z ↦ (g z).1, fun z ↦ (g z).2, fun z hz ↦ ?_, fun z ν hz hz' ↦ ?_⟩
  · obtain ⟨m, hm, h1⟩ := hw z hz
    refine (walk_pair_le hU' h1).trans ?_
    rw [← cast4]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hβ
  · obtain ⟨c, hc, h1⟩ := hl z ν hz hz'
    obtain ⟨a1, a2, a3⟩ := loops_pair_le hβ hU' hp' h1
    rw [hW] at a1 a2 a3
    have b1 : ‖dev (gaugeTransform4D (fun z ↦ (g z).1) U₁ (z, ν))‖ ≤ c * q := a1
    have b2 : ‖dev (gaugeTransform4D (fun z ↦ (g z).2) U₂ (z, ν))‖ ≤ c * q := a2
    have b3 : ‖quat (gaugeTransform4D (fun z ↦ (g z).2) U₂ (z, ν)) -
        quat (gaugeTransform4D (fun z ↦ (g z).1) U₁ (z, ν))‖ ≤
          c * (γ + 2 * (((4 * L : ℕ) : ℝ) * β * q)) := a3
    have hc' : (c : ℝ) ≤ 4 * L := by
      rw [← cast4]
      exact Nat.cast_le.mpr hc
    refine ⟨b1.trans (mul_le_mul_of_nonneg_right hc' hq),
      b2.trans (mul_le_mul_of_nonneg_right hc' hq), ?_⟩
    rw [dev_sub_dev]
    refine b3.trans ?_
    rw [cast4]
    have h2 : 0 ≤ γ + 2 * (4 * (L : ℝ) * β * q) := by positivity
    refine (mul_le_mul_of_nonneg_right hc' h2).trans (le_of_eq ?_)
    ring

end Gauge

/-! ## Section 2. The words of two fields near the unit field and near each other -/

section Words

variable {σ δ : ℝ}

/-- Two elements near one, near each other, and their difference beside a linear part. -/
structure PairNear (σ δ : ℝ) (m : ℕ) (g : SU2Group × SU2Group) (v : ℍ) : Prop where
  /-- The first element is near one. -/
  one : ‖dev g.1‖ ≤ m * σ
  /-- The second element is near one. -/
  two : ‖dev g.2‖ ≤ m * σ
  /-- The two elements are near each other. -/
  gap : ‖dev g.2 - dev g.1‖ ≤ m * δ
  /-- The difference and its linear part. -/
  rest : ‖dev g.2 - dev g.1 - v‖ ≤ 2 * (m : ℝ) ^ 2 * (σ * δ)

/-- **THE LAW OF THE WORDS OF TWO FIELDS**: an element and its inverse. -/
def PairWord (σ δ : ℝ) (m : ℕ) (g : SU2Group × SU2Group) (v : ℍ) : Prop :=
  PairNear σ δ m g v ∧ PairNear σ δ m g⁻¹ (-v)

theorem pairNear_mul {m m' : ℕ} (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) {g g' : SU2Group × SU2Group} {v v' : ℍ}
    (h : PairNear σ δ m g v) (h' : PairNear σ δ m' g' v') :
    PairNear σ δ (m + m') (g * g') (v + v') := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm' : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
  have c1 : ((m + m' : ℕ) : ℝ) = m + m' := Nat.cast_add m m'
  constructor
  · rw [c1, add_mul]
    exact (norm_dev_mul_le g.1 g'.1).trans (add_le_add h.one h'.one)
  · rw [c1, add_mul]
    exact (norm_dev_mul_le g.2 g'.2).trans (add_le_add h.two h'.two)
  · rw [c1, add_mul]
    have h1 := norm_quat_mul_sub_le g.2 g'.2 g.1 g'.1
    rw [← dev_sub_dev, ← dev_sub_dev, ← dev_sub_dev] at h1
    exact h1.trans (add_le_add h.gap h'.gap)
  · change ‖dev (g.2 * g'.2) - dev (g.1 * g'.1) - (v + v')‖ ≤ _
    have e : dev (g.2 * g'.2) - dev (g.1 * g'.1) - (v + v') =
        dev g.2 - dev g.1 - v + (dev g'.2 - dev g'.1 - v') +
          ((dev g.2 - dev g.1) * dev g'.2 + dev g.1 * (dev g'.2 - dev g'.1)) := by
      rw [dev_mul, dev_mul]
      noncomm_ring
    rw [e]
    have a1 := norm_add_le (dev g.2 - dev g.1 - v + (dev g'.2 - dev g'.1 - v'))
      ((dev g.2 - dev g.1) * dev g'.2 + dev g.1 * (dev g'.2 - dev g'.1))
    have a2 := norm_add_le (dev g.2 - dev g.1 - v) (dev g'.2 - dev g'.1 - v')
    have a3 := norm_add_le ((dev g.2 - dev g.1) * dev g'.2) (dev g.1 * (dev g'.2 - dev g'.1))
    have a4 : ‖(dev g.2 - dev g.1) * dev g'.2‖ ≤ m * δ * (m' * σ) := by
      rw [norm_mul]
      exact mul_le_mul h.gap h'.two (norm_nonneg _) (mul_nonneg hm hδ)
    have a5 : ‖dev g.1 * (dev g'.2 - dev g'.1)‖ ≤ m * σ * (m' * δ) := by
      rw [norm_mul]
      exact mul_le_mul h.one h'.gap (norm_nonneg _) (mul_nonneg hm hσ)
    have a6 : 0 ≤ (m : ℝ) * m' * (σ * δ) := mul_nonneg (mul_nonneg hm hm') (mul_nonneg hσ hδ)
    have e2 : 2 * ((m + m' : ℕ) : ℝ) ^ 2 * (σ * δ) = 2 * (m : ℝ) ^ 2 * (σ * δ) +
        2 * (m' : ℝ) ^ 2 * (σ * δ) + (m * δ * (m' * σ) + m * σ * (m' * δ)) +
          2 * ((m : ℝ) * m' * (σ * δ)) := by
      rw [c1]
      ring
    rw [e2]
    have a7 := h.rest
    have a8 := h'.rest
    linarith only [a1, a2, a3, a4, a5, a6, a7, a8]

theorem pairNear_mono {m m' : ℕ} (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hm : m ≤ m')
    {g : SU2Group × SU2Group} {v : ℍ} (h : PairNear σ δ m g v) : PairNear σ δ m' g v := by
  have h1 : (m : ℝ) ≤ m' := Nat.cast_le.mpr hm
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 2
  exact ⟨h.one.trans (mul_le_mul_of_nonneg_right h1 hσ),
    h.two.trans (mul_le_mul_of_nonneg_right h1 hσ), h.gap.trans (mul_le_mul_of_nonneg_right h1 hδ),
    h.rest.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (mul_nonneg hσ hδ))⟩

theorem pairNear_one : PairNear σ δ 0 1 0 := by
  have e : ∀ t : ℝ, ((0 : ℕ) : ℝ) * t = 0 := fun t ↦ by rw [Nat.cast_zero, zero_mul]
  constructor
  · change ‖dev 1‖ ≤ _
    rw [dev_one, norm_zero, e]
  · change ‖dev 1‖ ≤ _
    rw [dev_one, norm_zero, e]
  · change ‖dev 1 - dev 1‖ ≤ _
    rw [sub_self, norm_zero, e]
  · change ‖dev 1 - dev 1 - 0‖ ≤ _
    rw [sub_self, sub_zero, norm_zero]
    exact le_of_eq (by rw [Nat.cast_zero]; ring)

/-- **THE WORDS OF TWO FIELDS OBEY A LAW OF WORDS.** -/
theorem wordLaw_pair (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) : WordLaw (PairWord σ δ) where
  one := by
    have h : PairNear σ δ 0 (1 : SU2Group × SU2Group)⁻¹ (-0) := by
      rw [inv_one, neg_zero]
      exact pairNear_one
    exact ⟨pairNear_one, h⟩
  mul := fun {m m' g g' v v'} h h' ↦ by
    have h1 := pairNear_mul hσ hδ h'.2 h.2
    rw [← mul_inv_rev, ← neg_add_rev, add_comm m' m] at h1
    exact ⟨pairNear_mul hσ hδ h.1 h'.1, h1⟩
  inv := fun {m g v} h ↦ by
    have h1 : PairNear σ δ m g⁻¹⁻¹ (- -v) := by
      rw [inv_inv, neg_neg]
      exact h.1
    exact ⟨h.2, h1⟩
  mono := fun hm h ↦ ⟨pairNear_mono hσ hδ hm h.1, pairNear_mono hσ hδ hm h.2⟩

/-- **ONE LINK OF TWO FIELDS** with the difference itself as its linear part. For the inverses the
    linear part misses a product of a size and a difference. -/
theorem pairWord_letter (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) {x y : SU2Group} (h1 : ‖dev x‖ ≤ σ)
    (h2 : ‖dev y‖ ≤ σ) (h3 : ‖dev y - dev x‖ ≤ δ) : PairWord σ δ 1 (x, y) (dev y - dev x) := by
  have c1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have p0 : 0 ≤ σ * δ := mul_nonneg hσ hδ
  have k1 : ‖dev x⁻¹‖ ≤ σ := by rwa [norm_dev_inv]
  have k2 : ‖dev y⁻¹‖ ≤ σ := by rwa [norm_dev_inv]
  have k3 : ‖dev y⁻¹ - dev x⁻¹‖ ≤ δ := by
    rw [dev_sub_dev, norm_quat_inv_sub, ← dev_sub_dev]
    exact h3
  have key : ∀ g : SU2Group, dev g + dev g⁻¹ + dev g * dev g⁻¹ = 0 := fun g ↦ by
    rw [← dev_mul, mul_inv_cancel, dev_one]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c1, one_mul]
      exact h1
    · rw [c1, one_mul]
      exact h2
    · rw [c1, one_mul]
      exact h3
    · change ‖dev y - dev x - (dev y - dev x)‖ ≤ _
      rw [sub_self, norm_zero, c1]
      linarith only [p0]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c1, one_mul]
      exact k1
    · rw [c1, one_mul]
      exact k2
    · rw [c1, one_mul]
      exact k3
    · change ‖dev y⁻¹ - dev x⁻¹ - -(dev y - dev x)‖ ≤ _
      have e : dev y⁻¹ - dev x⁻¹ - -(dev y - dev x) =
          (dev y + dev y⁻¹ + dev y * dev y⁻¹) - (dev x + dev x⁻¹ + dev x * dev x⁻¹) -
            ((dev y - dev x) * dev y⁻¹ + dev x * (dev y⁻¹ - dev x⁻¹)) := by noncomm_ring
      rw [e, key, key, sub_self, zero_sub, norm_neg, c1]
      have a1 : ‖(dev y - dev x) * dev y⁻¹‖ ≤ δ * σ := by
        rw [norm_mul]
        exact mul_le_mul h3 k2 (norm_nonneg _) hδ
      have a2 : ‖dev x * (dev y⁻¹ - dev x⁻¹)‖ ≤ σ * δ := by
        rw [norm_mul]
        exact mul_le_mul h1 k3 (norm_nonneg _) hσ
      have a3 := norm_add_le ((dev y - dev x) * dev y⁻¹) (dev x * (dev y⁻¹ - dev x⁻¹))
      linarith only [a1, a2, a3]

end Words

/-! ## Section 3. The rows and a plaquette of two fields near the unit field -/

section Rows

variable {N : Fin 4 → ℕ} {n : ℕ} {α : Type*} {w : α → Fin 4 → Fin n} {c : α → Place n → ℝ}
  {V₁ V₂ : Link4D N → SU2Group} {σ δ : ℝ}

/-- The comb link of a pair of fields is the pair of the comb links. -/
theorem pair_comb_eq (V : Link4D N → SU2Group × SU2Group) (p : (Fin 4 → Bool) × Site4D N)
    (s : Fin 4 → Fin n) (q : Place n) :
    combLink (pullBack (isoMap p.1 p.2) V) 0 (num s) (num q.1) q.2 =
      (combLink (pullBack (isoMap p.1 p.2) fun l ↦ (V l).1) 0 (num s) (num q.1) q.2,
        combLink (pullBack (isoMap p.1 p.2) fun l ↦ (V l).2) 0 (num s) (num q.1) q.2) := by
  have h1 := combLink_map (MonoidHom.fst SU2Group SU2Group) (pullBack (isoMap p.1 p.2) V) 0
    (num s) (num q.1) q.2
  have h2 := combLink_map (MonoidHom.snd SU2Group SU2Group) (pullBack (isoMap p.1 p.2) V) 0
    (num s) (num q.1) q.2
  have e1 : (fun e ↦ MonoidHom.fst SU2Group SU2Group (pullBack (isoMap p.1 p.2) V e)) =
      pullBack (isoMap p.1 p.2) fun l ↦ (V l).1 :=
    funext fun e ↦ (pullBack_map (MonoidHom.fst SU2Group SU2Group) (isoMap p.1 p.2) V e).symm
  have e2 : (fun e ↦ MonoidHom.snd SU2Group SU2Group (pullBack (isoMap p.1 p.2) V e)) =
      pullBack (isoMap p.1 p.2) fun l ↦ (V l).2 :=
    funext fun e ↦ (pullBack_map (MonoidHom.snd SU2Group SU2Group) (isoMap p.1 p.2) V e).symm
  rw [e1] at h1
  rw [e2] at h2
  exact Prod.ext h1.symm h2.symm

/-- **THE ROWS OF TWO FIELDS NEAR THE UNIT FIELD AND NEAR EACH OTHER.** The difference of two rows
    is the row of the difference, up to a size times a difference. -/
theorem pair_rows_le (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (h1 : ∀ e, ‖dev (V₁ e)‖ ≤ σ)
    (h2 : ∀ e, ‖dev (V₂ e)‖ ≤ σ) (h3 : ∀ e, ‖dev (V₂ e) - dev (V₁ e)‖ ≤ δ)
    (p : (Fin 4 → Bool) × Site4D N) (r : α) :
    ‖boxRow w c (pullBack (isoMap p.1 p.2) V₁) r‖ ≤
        (∑ q, |c r q|) * (((17 * n : ℕ) : ℝ) * σ) ∧
      ‖boxRow w c (pullBack (isoMap p.1 p.2) V₂) r - boxRow w c (pullBack (isoMap p.1 p.2) V₁) r -
          rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) r‖ ≤
        (∑ q, |c r q|) * (2 * ((17 * n : ℕ) : ℝ) ^ 2 * (σ * δ)) := by
  obtain ⟨V, hV⟩ : ∃ V : Link4D N → SU2Group × SU2Group, V = fun l ↦ (V₁ l, V₂ l) := ⟨_, rfl⟩
  have letter : ∀ e, PairWord σ δ 1 (V e) ((fun e ↦ dev (V₂ e) - dev (V₁ e)) e) := by
    rw [hV]
    exact fun e ↦ pairWord_letter hσ hδ (h1 e) (h2 e) (h3 e)
  have key : ∀ q : Place n, PairWord σ δ (17 * n)
      (combLink (pullBack (isoMap p.1 p.2) V₁) 0 (num (w r)) (num q.1) q.2,
        combLink (pullBack (isoMap p.1 p.2) V₂) 0 (num (w r)) (num q.1) q.2)
      (combSum (moveField p fun e ↦ dev (V₂ e) - dev (V₁ e)) 0 (num (w r)) (num q.1) q.2) := by
    intro q
    have h4 := word_place (wordLaw_pair hσ hδ) letter p (w r) q
    rw [pair_comb_eq, hV] at h4
    exact h4
  constructor
  · unfold boxRow
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun q _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (key q).1.one (abs_nonneg _)
  · have e : boxRow w c (pullBack (isoMap p.1 p.2) V₂) r -
        boxRow w c (pullBack (isoMap p.1 p.2) V₁) r -
          rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) r =
        ∑ q, c r q • (dev (combLink (pullBack (isoMap p.1 p.2) V₂) 0 (num (w r)) (num q.1) q.2) -
          dev (combLink (pullBack (isoMap p.1 p.2) V₁) 0 (num (w r)) (num q.1) q.2) -
            combSum (moveField p fun e ↦ dev (V₂ e) - dev (V₁ e)) 0 (num (w r)) (num q.1) q.2) := by
      unfold boxRow rowForm
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun q _ ↦ by rw [← smul_sub, ← smul_sub]
    rw [e, sum_mul]
    refine norm_sum_le_of_le _ fun q _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (key q).1.rest (abs_nonneg _)

/-- **ONE PLAQUETTE OF TWO FIELDS NEAR THE UNIT FIELD AND NEAR EACH OTHER.** -/
theorem pair_plaquette_le (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (h1 : ∀ e, ‖dev (V₁ e)‖ ≤ σ)
    (h2 : ∀ e, ‖dev (V₂ e)‖ ≤ σ) (h3 : ∀ e, ‖dev (V₂ e) - dev (V₁ e)‖ ≤ δ)
    (P : Plaquette4D N) :
    ‖dev (plaquetteHolonomy4D V₂ P) - dev (plaquetteHolonomy4D V₁ P) -
        plaqSum (fun e ↦ dev (V₂ e) - dev (V₁ e)) P‖ ≤ 32 * (σ * δ) := by
  have L := wordLaw_pair hσ hδ
  obtain ⟨A, hA⟩ : ∃ A : Link4D N → ℍ, ∀ e, A e = dev (V₂ e) - dev (V₁ e) := ⟨_, fun _ ↦ rfl⟩
  have letter : ∀ e, PairWord σ δ 1 (V₁ e, V₂ e) (A e) := fun e ↦ by
    rw [hA]
    exact pairWord_letter hσ hδ (h1 e) (h2 e) (h3 e)
  have h4 := L.mul (L.mul (L.mul (letter (P.1, P.2.1.1))
    (letter (shiftSite4D P.1 P.2.1.1, P.2.1.2)))
      (L.inv (letter (shiftSite4D P.1 P.2.1.2, P.2.1.1)))) (L.inv (letter (P.1, P.2.1.2)))
  have h5 := h4.1.rest
  have e1 : (fun e ↦ dev (V₂ e) - dev (V₁ e)) = A := funext fun e ↦ (hA e).symm
  have c4 : 2 * ((1 + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 * (σ * δ) = 32 * (σ * δ) := by norm_num
  rw [e1, plaqSum_eq, ← c4]
  exact h5

/-- A row in another gauge is the row turned at the start of its comb. -/
theorem boxRow_gauge (h : Site4D N → SU2Group) (U : Link4D N → SU2Group) (r : α) :
    boxRow w c (gaugeTransform4D h U) r = quat (h (pt 0 (num (w r)))) * boxRow w c U r *
      quat (h (pt 0 (num (w r))))⁻¹ := by
  unfold boxRow
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [combLink_gauge, dev_conj, mul_smul_comm, smul_mul_assoc]

/-- The products round the squares of a set from its plaquettes, in both orientations. -/
theorem loops_of_plaquettes {A : Set (Site4D N)} {U₁ U₂ : Link4D N → SU2Group} {q γ : ℝ}
    (h : ∀ P', squaresIn A P' → ‖dev (plaquetteHolonomy4D U₁ P')‖ ≤ q ∧
      ‖dev (plaquetteHolonomy4D U₂ P')‖ ≤ q ∧
        ‖dev (plaquetteHolonomy4D U₂ P') - dev (plaquetteHolonomy4D U₁ P')‖ ≤ γ)
    (z : Site4D N) (μ ν : Fin 4) (hμν : μ ≠ ν) (h1 : z ∈ A) (h2 : shiftSite4D z μ ∈ A)
    (h3 : shiftSite4D z ν ∈ A) (h4 : shiftSite4D (shiftSite4D z μ) ν ∈ A) :
    ‖dev (loop U₁ z μ ν)‖ ≤ q ∧ ‖dev (loop U₂ z μ ν)‖ ≤ q ∧
      ‖quat (loop U₂ z μ ν) - quat (loop U₁ z μ ν)‖ ≤ γ := by
  rcases lt_or_gt_of_ne hμν with hlt | hlt
  · have h5 := h (z, ⟨(μ, ν), hlt⟩) ⟨h1, h2, h3, h4⟩
    rw [dev_sub_dev] at h5
    exact h5
  · have h5 := h (z, ⟨(ν, μ), hlt⟩) ⟨h1, h3, h2, by
      change shiftSite4D (shiftSite4D z ν) μ ∈ A
      rw [← shiftSite4D_comm z hμν]
      exact h4⟩
    rw [dev_sub_dev] at h5
    obtain ⟨k1, k2, k3⟩ := h5
    have e : ∀ U : Link4D N → SU2Group,
        loop U z μ ν = (plaquetteHolonomy4D U (z, ⟨(ν, μ), hlt⟩))⁻¹ := fun U ↦ loop_swap U z ν μ
    rw [e, e, norm_dev_inv, norm_dev_inv, norm_quat_inv_sub]
    exact ⟨k1, k2, k3⟩

end Rows

/-! ## Section 4. The difference of one plaquette of two clean fields -/

section Plaquette

/-- The number of the products of a size and a difference. -/
def gapNumber (n m : ℕ) : ℝ := 100000 * (n : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ^ 3

/-- What the rows leave of the squares of the differences of the plaquettes. -/
def gapError (n m : ℕ) (W τ t : ℝ) : ℝ :=
  (8 * W + 4) * gapNumber n m ^ 2 * t ^ 2 +
    256 * τ * (2 * (m : ℝ) + 2) ^ 4 * (2 * (m : ℝ) + 1) ^ 2

/-- What the rows leave of the squares of a size times a difference of the links. -/
def gapRest (n m : ℕ) (W τ : ℝ) : ℝ :=
  (8 * W + 4) * gapNumber n m ^ 2 +
    16384 * τ * (2 * (m : ℝ) + 2) ^ 4 * (2 * (m : ℝ) + 1) ^ 4

variable {n m : ℕ} {W τ : ℝ}

theorem gapNumber_nonneg (n m : ℕ) : 0 ≤ gapNumber n m := by
  unfold gapNumber
  positivity

theorem gapError_nonneg (hW : 0 ≤ W) (hτ : 0 ≤ τ) (t : ℝ) : 0 ≤ gapError n m W τ t := by
  unfold gapError
  positivity

theorem gapRest_nonneg (hW : 0 ≤ W) (hτ : 0 ≤ τ) : 0 ≤ gapRest n m W τ := by
  unfold gapRest
  positivity

theorem gapError_mono (hW : 0 ≤ W) {q t : ℝ} (hq : 0 ≤ q) (hqt : q ≤ t) :
    gapError n m W τ q ≤ gapError n m W τ t := by
  unfold gapError
  have h1 := pow_le_pow_left₀ hq hqt 2
  have h2 : 0 ≤ (8 * W + 4) * gapNumber n m ^ 2 :=
    mul_nonneg (by linarith only [hW]) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  linarith only [h3]

/-- The two errors of the second order in the size and the difference, in one number. -/
theorem gap_numbers {β γ q : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) {L : ℝ} (hL : L = 2 * (m : ℝ) + 1) :
    8 * (L * β) * (17 * n * (4 * L * q)) +
        2 * (17 * (n : ℝ)) ^ 2 * (4 * L * q * (4 * L * (γ + 8 * (L * β * q)))) ≤
      gapNumber n m * (q * (γ + β)) ∧
    32 * (4 * L * q * (4 * L * (γ + 8 * (L * β * q)))) + 8 * (L * β * q) ≤
      gapNumber n m * (q * (γ + β)) := by
  have hL1 : 1 ≤ L := by
    rw [hL]
    have h := Nat.cast_nonneg (α := ℝ) m
    linarith only [h]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hM : gapNumber n m = 100000 * ((n : ℝ) ^ 2 * L ^ 3) := by
    unfold gapNumber
    rw [hL]
    ring
  rw [hM]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (n : ℝ) ^ 2 * L ^ 3 := ⟨_, rfl⟩
  rw [← hT]
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn1 two_ne_zero
  have l0 : 0 ≤ L := zero_le_one.trans hL1
  have l1 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have l2 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have l3 : 0 ≤ L ^ 3 := pow_nonneg l0 3
  have t1 : (n : ℝ) ^ 2 * L ^ 2 ≤ T := by
    rw [hT]
    exact mul_le_mul_of_nonneg_left l1 (sq_nonneg _)
  have t2 : (n : ℝ) * L ^ 2 ≤ T := by
    rw [hT]
    exact mul_le_mul hn3 l1 (sq_nonneg _) (sq_nonneg _)
  have t3 : L ^ 3 ≤ T := by
    rw [hT]
    have h := mul_le_mul_of_nonneg_right hn2 l3
    rwa [one_mul] at h
  have t0 : 0 ≤ T := l3.trans t3
  have g0 : 0 ≤ q * γ := mul_nonneg hq hγ
  have b0 : 0 ≤ q * β := mul_nonneg hq hβ
  have b1 : q * β * q ≤ q * β := mul_le_of_le_one_right b0 hq1
  have p1 := mul_le_mul_of_nonneg_right t1 g0
  have p2 := mul_le_mul_of_nonneg_right t2 b0
  have p3 := mul_le_mul_of_nonneg_left b1 t0
  have p4 := mul_nonneg t0 g0
  have p5 := mul_nonneg t0 b0
  have p6 := mul_le_mul_of_nonneg_right (l1.trans t3) g0
  have p7 := mul_le_mul_of_nonneg_right t3 b0
  have p8 := mul_le_mul_of_nonneg_right (l2.trans t3) b0
  have p9 := mul_le_mul_of_nonneg_left b1 l3
  constructor
  · have e : 8 * (L * β) * (17 * n * (4 * L * q)) +
        2 * (17 * (n : ℝ)) ^ 2 * (4 * L * q * (4 * L * (γ + 8 * (L * β * q)))) =
        544 * ((n : ℝ) * L ^ 2 * (q * β)) + 9248 * ((n : ℝ) ^ 2 * L ^ 2 * (q * γ)) +
          73984 * (T * (q * β * q)) := by
      rw [hT]
      ring
    rw [e]
    linarith only [p1, p2, p3, p4, p5]
  · have e : 32 * (4 * L * q * (4 * L * (γ + 8 * (L * β * q)))) + 8 * (L * β * q) =
        512 * (L ^ 2 * (q * γ)) + 4096 * (L ^ 3 * (q * β * q)) + 8 * (L * (q * β)) := by ring
    rw [e]
    linarith only [p4, p5, p6, p7, p8, p9]

/-- The square of a size below one times the sum of two differences. -/
theorem sq_two_le {M q β γ E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ M * (q * (γ + β))) :
    E ^ 2 ≤ 2 * (M ^ 2 * q ^ 2 * γ ^ 2) + 2 * (M ^ 2 * (q * β) ^ 2) := by
  refine (pow_le_pow_left₀ hE0 hE 2).trans ?_
  have h := mul_nonneg (sq_nonneg (M * q)) (sq_nonneg (γ - β))
  have e : 2 * (M ^ 2 * q ^ 2 * γ ^ 2) + 2 * (M ^ 2 * (q * β) ^ 2) - (M * (q * (γ + β))) ^ 2 =
      (M * q) ^ 2 * (γ - β) ^ 2 := by ring
  linarith only [h, e]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {α : Type*} [Fintype α] {w : α → Fin 4 → Fin n}
  {c : α → Place n → ℝ}

open Classical in
/-- **THE DIFFERENCE OF ONE PLAQUETTE OF TWO CLEAN FIELDS** is seen by the differences of the rows
    near it, each in the gauge of its own comb: up to a small part of the differences of the
    plaquettes near it, and up to the size of the plaquettes times the difference of the links. -/
theorem one_gap_le (hc : Inside c) (hτ : 0 ≤ τ) (hN : ∀ κ, 2 * m + 2 < N κ) (hn : 1 ≤ n)
    {P : Plaquette4D N} {ω : (Fin 4 → Bool) × Site4D N → α → ℝ} (hω : ∀ p a, 0 ≤ ω p a)
    (hS : SeesPlaquette w c ω (nearMoves n m P) τ P)
    (hW : ∑ p ∈ nearMoves n m P, ∑ a, ω p a * (∑ q, |c a q|) ^ 2 ≤ W)
    {U₁ U₂ : Link4D N → SU2Group} {β γ q : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (hU : ∀ l ∈ linksIn (around m P.1), ‖quat (U₂ l) - quat (U₁ l)‖ ≤ β)
    (h1 : ∀ P', squaresIn (around m P.1) P' → ‖dev (plaquetteHolonomy4D U₁ P')‖ ≤ q ∧
      ‖dev (plaquetteHolonomy4D U₂ P')‖ ≤ q ∧
        ‖dev (plaquetteHolonomy4D U₂ P') - dev (plaquetteHolonomy4D U₁ P')‖ ≤ γ) :
    ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 ≤
      4 * ∑ p ∈ nearMoves n m P, ∑ a, ω p a *
          ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
            boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2 +
        gapError n m W τ q * γ ^ 2 + gapRest n m W τ * (q * β) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 * (m : ℝ) + 1 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    positivity
  have castL : ((2 * m + 1 : ℕ) : ℝ) = L := by
    rw [hL, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat]
  have hU' : ∀ z ν, z ∈ around m P.1 → shiftSite4D z ν ∈ around m P.1 →
      ‖quat (U₂ (z, ν)) - quat (U₁ (z, ν))‖ ≤ β :=
    fun z ν hz hz' ↦ hU (z, ν) (mem_filter.mpr ⟨mem_univ _, hz, hz'⟩)
  obtain ⟨g₁, g₂, G0, G1⟩ := exists_pair_gauge U₁ U₂ (fun κ ↦ P.1 κ - (m : ZMod (N κ)))
    (n := fun _ ↦ 2 * m + 1) (L := 2 * m + 1) hN (fun _ ↦ le_rfl) hβ hq hγ hU'
    (loops_of_plaquettes h1)
  rw [castL] at G0 G1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 4 * L * q := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 4 * L * (γ + 8 * (L * β * q)) := ⟨_, rfl⟩
  rw [← hσ, ← hδ] at G1
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    positivity
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  -- the two fields in their gauges, one off the box
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Link4D N → SU2Group, ∀ e, V₁ e =
      if e ∈ linksIn (around m P.1) then gaugeTransform4D g₁ U₁ e else 1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V₂ : Link4D N → SU2Group, ∀ e, V₂ e =
      if e ∈ linksIn (around m P.1) then gaugeTransform4D g₂ U₂ e else 1 := ⟨_, fun _ ↦ rfl⟩
  have on₁ : ∀ e ∈ linksIn (around m P.1), V₁ e = gaugeTransform4D g₁ U₁ e :=
    fun e he ↦ by rw [hV₁, ite_eq_left he]
  have on₂ : ∀ e ∈ linksIn (around m P.1), V₂ e = gaugeTransform4D g₂ U₂ e :=
    fun e he ↦ by rw [hV₂, ite_eq_left he]
  have off₁ : ∀ e, e ∉ linksIn (around m P.1) → V₁ e = 1 :=
    fun e he ↦ by rw [hV₁, ite_eq_right he]
  have off₂ : ∀ e, e ∉ linksIn (around m P.1) → V₂ e = 1 :=
    fun e he ↦ by rw [hV₂, ite_eq_right he]
  have v₁ : ∀ e, ‖dev (V₁ e)‖ ≤ σ := by
    intro e
    by_cases he : e ∈ linksIn (around m P.1)
    · rw [on₁ e he]
      have h2 := (mem_filter.mp he).2
      exact (G1 e.1 e.2 h2.1 h2.2).1
    · rw [off₁ e he, dev_one, norm_zero]
      exact hσ0
  have v₂ : ∀ e, ‖dev (V₂ e)‖ ≤ σ := by
    intro e
    by_cases he : e ∈ linksIn (around m P.1)
    · rw [on₂ e he]
      have h2 := (mem_filter.mp he).2
      exact (G1 e.1 e.2 h2.1 h2.2).2.1
    · rw [off₂ e he, dev_one, norm_zero]
      exact hσ0
  have v₃ : ∀ e, ‖dev (V₂ e) - dev (V₁ e)‖ ≤ δ := by
    intro e
    by_cases he : e ∈ linksIn (around m P.1)
    · rw [on₁ e he, on₂ e he]
      have h2 := (mem_filter.mp he).2
      exact (G1 e.1 e.2 h2.1 h2.2).2.2
    · rw [off₁ e he, off₂ e he, sub_self, norm_zero]
      exact hδ0
  -- the square of the difference field
  have sumA : ∑ e, ‖dev (V₂ e) - dev (V₁ e)‖ ^ 2 ≤ 4 * (2 * (m : ℝ) + 2) ^ 4 * δ ^ 2 := by
    have e1 : ∑ e ∈ linksIn (around m P.1), ‖dev (V₂ e) - dev (V₁ e)‖ ^ 2 =
        ∑ e, ‖dev (V₂ e) - dev (V₁ e)‖ ^ 2 := by
      refine sum_subset (subset_univ _) fun e _ he ↦ ?_
      rw [off₁ e he, off₂ e he, sub_self, norm_zero]
      norm_num
    have k1 : ((linksIn (around m P.1)).card : ℝ) ≤ 4 * (2 * (m : ℝ) + 2) ^ 4 := by
      have k2 := card_linksIn_le m P.1
      exact_mod_cast k2
    rw [← e1]
    refine (sum_le_card_nsmul _ _ (δ ^ 2) fun e _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (v₃ e) 2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right k1 (sq_nonneg δ)
  have see := sees_quat hS fun e ↦ dev (V₂ e) - dev (V₁ e)
  -- the rows
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 8 * (L * β) * (17 * n * σ) +
      2 * (17 * (n : ℝ)) ^ 2 * (σ * δ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have c17 : ((17 * n : ℕ) : ℝ) = 17 * n := by rw [Nat.cast_mul, Nat.cast_ofNat]
  have rows : ∀ p ∈ nearMoves n m P, ∀ a, ‖rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) a‖ ≤
      ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
        boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ + (∑ q, |c a q|) * E := by
    intro p hp a
    have hx : onSites (isoMap p.1 p.2) (pt 0 (num (w a))) ∈ around m P.1 :=
      (mem_filter.mp hp).2 _ (num_lt (w a))
    have s₁ : boxRow w c (pullBack (isoMap p.1 p.2) V₁) a =
        boxRow w c (pullBack (isoMap p.1 p.2) (gaugeTransform4D g₁ U₁)) a :=
      boxRow_congr hc (fun e he ↦ pullBack_isoMap_congr p.1 p.2
        (on₁ _ (movedLink_near hp he))) a
    have s₂ : boxRow w c (pullBack (isoMap p.1 p.2) V₂) a =
        boxRow w c (pullBack (isoMap p.1 p.2) (gaugeTransform4D g₂ U₂)) a :=
      boxRow_congr hc (fun e he ↦ pullBack_isoMap_congr p.1 p.2
        (on₂ _ (movedLink_near hp he))) a
    have r₁ : boxRow w c (pullBack (isoMap p.1 p.2) V₁) a =
        quat (g₁ (onSites (isoMap p.1 p.2) (pt 0 (num (w a))))) *
          boxRow w c (pullBack (isoMap p.1 p.2) U₁) a *
            quat (g₁ (onSites (isoMap p.1 p.2) (pt 0 (num (w a)))))⁻¹ := by
      rw [s₁, pullBack_gauge (isoMap_fit p.1 p.2), boxRow_gauge]
    have r₂ : boxRow w c (pullBack (isoMap p.1 p.2) V₂) a =
        quat (g₂ (onSites (isoMap p.1 p.2) (pt 0 (num (w a))))) *
          boxRow w c (pullBack (isoMap p.1 p.2) U₂) a *
            quat (g₂ (onSites (isoMap p.1 p.2) (pt 0 (num (w a)))))⁻¹ := by
      rw [s₂, pullBack_gauge (isoMap_fit p.1 p.2), boxRow_gauge]
    obtain ⟨b1, b2⟩ := pair_rows_le (w := w) (c := c) hσ0 hδ0 v₁ v₂ v₃ p a
    have b3 := norm_turns_sub_le (g₂ (onSites (isoMap p.1 p.2) (pt 0 (num (w a)))))
      (g₁ (onSites (isoMap p.1 p.2) (pt 0 (num (w a)))))
      (boxRow w c (pullBack (isoMap p.1 p.2) U₂) a) (boxRow w c (pullBack (isoMap p.1 p.2) U₁) a)
    rw [← r₁, ← r₂] at b3
    have b4 : ‖boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ ≤
        (∑ q, |c a q|) * (((17 * n : ℕ) : ℝ) * σ) := by
      refine le_trans (le_of_eq ?_) b1
      rw [r₁, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]
    have b5 := G0 _ hx
    have hC : 0 ≤ ∑ q, |c a q| := sum_nonneg fun q _ ↦ abs_nonneg _
    have b6 := mul_le_mul b5 b4 (norm_nonneg _) (by positivity)
    rw [c17] at b6 b2
    have b7 := norm_sub_norm_le (rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) a)
      (boxRow w c (pullBack (isoMap p.1 p.2) V₂) a - boxRow w c (pullBack (isoMap p.1 p.2) V₁) a)
    rw [norm_sub_rev (rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) a)] at b7
    have e2 : (∑ q, |c a q|) * E = 2 * (4 * L * β * ((∑ q, |c a q|) * (17 * n * σ))) +
        (∑ q, |c a q|) * (2 * (17 * (n : ℝ)) ^ 2 * (σ * δ)) := by
      rw [hE]
      ring
    rw [e2]
    linarith only [b2, b3, b6, b7]
  have sumR : ∑ p ∈ nearMoves n m P, ∑ a, ω p a *
      ‖rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) a‖ ^ 2 ≤
      2 * ∑ p ∈ nearMoves n m P, ∑ a, ω p a * ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
        boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2 + 2 * (W * E ^ 2) := by
    have k1 : ∑ p ∈ nearMoves n m P, ∑ a, ω p a *
        ‖rowForm w c p (fun e ↦ dev (V₂ e) - dev (V₁ e)) a‖ ^ 2 ≤
        ∑ p ∈ nearMoves n m P, ∑ a, (2 * (ω p a *
          ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
            boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2) +
              2 * (ω p a * (∑ q, |c a q|) ^ 2 * E ^ 2)) := by
      refine sum_le_sum fun p hp ↦ sum_le_sum fun a _ ↦ ?_
      have k2 := pow_le_pow_left₀ (norm_nonneg _) (rows p hp a) 2
      have k3 := mul_le_mul_of_nonneg_left (k2.trans add_sq_le) (hω p a)
      refine k3.trans (le_of_eq ?_)
      ring
    refine k1.trans ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
    have k4 := mul_le_mul_of_nonneg_right hW (sq_nonneg E)
    linarith only [k4]
  -- the plaquette
  have pl : ∀ {g : Site4D N → SU2Group} {U V : Link4D N → SU2Group},
      (∀ e ∈ linksIn (around m P.1), V e = gaugeTransform4D g U e) →
        plaquetteHolonomy4D V P = g P.1 * plaquetteHolonomy4D U P * (g P.1)⁻¹ := by
    intro g U V on
    have k1 := on _ (linksOf_near m P (e := (P.1, P.2.1.1)) (by unfold linksOf; simp))
    have k2 := on _ (linksOf_near m P (e := (shiftSite4D P.1 P.2.1.1, P.2.1.2))
      (by unfold linksOf; simp))
    have k3 := on _ (linksOf_near m P (e := (shiftSite4D P.1 P.2.1.2, P.2.1.1))
      (by unfold linksOf; simp))
    have k4 := on _ (linksOf_near m P (e := (P.1, P.2.1.2)) (by unfold linksOf; simp))
    rw [← plaquetteHolonomy4D_gaugeTransform]
    change V (P.1, P.2.1.1) * V (shiftSite4D P.1 P.2.1.1, P.2.1.2) *
      (V (shiftSite4D P.1 P.2.1.2, P.2.1.1))⁻¹ * (V (P.1, P.2.1.2))⁻¹ = _
    rw [k1, k2, k3, k4]
    rfl
  have back : ∀ g h : SU2Group, quat g⁻¹ * dev (g * h * g⁻¹) * quat g⁻¹⁻¹ = dev h := by
    intro g h
    rw [← dev_conj]
    congr 1
    group
  have gap : ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ≤
      ‖plaqSum (fun e ↦ dev (V₂ e) - dev (V₁ e)) P‖ + (32 * (σ * δ) + 8 * (L * β * q)) := by
    have k1 := norm_turns_sub_le (g₂ P.1)⁻¹ (g₁ P.1)⁻¹ (dev (plaquetteHolonomy4D V₂ P))
      (dev (plaquetteHolonomy4D V₁ P))
    have k2 := pair_plaquette_le hσ0 hδ0 v₁ v₂ v₃ P
    have k3 := squaresIn_around m P
    have k4 : ‖quat (g₂ P.1)⁻¹ - quat (g₁ P.1)⁻¹‖ ≤ 4 * L * β := by
      rw [norm_quat_inv_sub]
      exact G0 _ k3.1
    have k5 : ‖dev (plaquetteHolonomy4D V₁ P)‖ ≤ q := by
      rw [pl on₁, norm_dev_conj]
      exact (h1 P k3).1
    have k6 := mul_le_mul k4 k5 (norm_nonneg _) (by positivity)
    have k7 := norm_sub_norm_le
      (dev (plaquetteHolonomy4D V₂ P) - dev (plaquetteHolonomy4D V₁ P))
      (plaqSum (fun e ↦ dev (V₂ e) - dev (V₁ e)) P)
    have k8 : quat (g₂ P.1)⁻¹ * dev (plaquetteHolonomy4D V₂ P) * quat (g₂ P.1)⁻¹⁻¹ =
        dev (plaquetteHolonomy4D U₂ P) := by rw [pl on₂, back]
    have k9 : quat (g₁ P.1)⁻¹ * dev (plaquetteHolonomy4D V₁ P) * quat (g₁ P.1)⁻¹⁻¹ =
        dev (plaquetteHolonomy4D U₁ P) := by rw [pl on₁, back]
    rw [k8, k9] at k1
    linarith only [k1, k2, k6, k7]
  -- the numbers
  obtain ⟨n1, n2⟩ := gap_numbers (n := n) (m := m) hn hβ hγ hq hq1 hL
  rw [← hσ, ← hδ] at n1 n2
  rw [← hE] at n1
  have hY0 : 0 ≤ 32 * (σ * δ) + 8 * (L * β * q) := by positivity
  have s1 := sq_two_le hE0 n1
  have s2 := sq_two_le hY0 n2
  have s3 : δ ^ 2 ≤ 32 * (L ^ 2 * γ ^ 2) + 2048 * (L ^ 4 * (q * β) ^ 2) := by
    rw [hδ]
    have h2 := sq_nonneg (4 * L * γ - 32 * (L ^ 2 * (β * q)))
    have e : 32 * (L ^ 2 * γ ^ 2) + 2048 * (L ^ 4 * (q * β) ^ 2) -
        (4 * L * (γ + 8 * (L * β * q))) ^ 2 = (4 * L * γ - 32 * (L ^ 2 * (β * q))) ^ 2 := by ring
    linarith only [h2, e]
  have hW0 : 0 ≤ W := le_trans
    (sum_nonneg fun p _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hω p a) (sq_nonneg _)) hW
  have m1 := (pow_le_pow_left₀ (norm_nonneg _) gap 2).trans add_sq_le
  have m2 := mul_le_mul_of_nonneg_left s1 hW0
  have m3 := mul_le_mul_of_nonneg_left (sumA.trans (mul_le_mul_of_nonneg_left s3
    (by positivity : (0 : ℝ) ≤ 4 * (2 * (m : ℝ) + 2) ^ 4))) hτ
  have e3 : gapError n m W τ q * γ ^ 2 + gapRest n m W τ * (q * β) ^ 2 =
      4 * (W * (2 * (gapNumber n m ^ 2 * q ^ 2 * γ ^ 2) +
        2 * (gapNumber n m ^ 2 * (q * β) ^ 2))) +
      2 * (2 * (gapNumber n m ^ 2 * q ^ 2 * γ ^ 2) + 2 * (gapNumber n m ^ 2 * (q * β) ^ 2)) +
      2 * (τ * (4 * (2 * (m : ℝ) + 2) ^ 4 *
        (32 * (L ^ 2 * γ ^ 2) + 2048 * (L ^ 4 * (q * β) ^ 2)))) := by
    unfold gapError gapRest
    rw [hL]
    ring
  linarith only [see, sumR, m1, m2, m3, s2, e3]

/-! ### The differences of all plaquettes, weighted -/

open Classical in
/-- **THE DIFFERENCES OF THE PLAQUETTES OF TWO FIELDS ARE SEEN BY THE DIFFERENCES OF THEIR ROWS**,
    summed with weights. The weight `v` of a plaquette is at most the weights `u` of the
    plaquettes near it and the weights `k` of the moves near it; where it is not zero the two
    fields are clean near the plaquette with the local size `q`, and near each other within
    `β`. -/
theorem gaps_le_rows (hc : Inside c) (hτ : 0 ≤ τ) (hN : ∀ κ, 2 * m + 2 < N κ) (hn : 1 ≤ n)
    {ω : Plaquette4D N → (Fin 4 → Bool) × Site4D N → α → ℝ} (hω : ∀ P p a, 0 ≤ ω P p a)
    (hsee : ∀ P, SeesPlaquette w c (ω P) (nearMoves n m P) τ P) (hW0 : 0 ≤ W)
    (hW : ∀ P, ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * (∑ q, |c a q|) ^ 2 ≤ W) {C : ℝ}
    (hC : ∀ p a, ∑ P, ω P p a ≤ C) {U₁ U₂ : Link4D N → SU2Group}
    {v u q β : Plaquette4D N → ℝ} {k : (Fin 4 → Bool) × Site4D N → ℝ} {t : ℝ}
    (hv : ∀ P, 0 ≤ v P) (hu : ∀ P, 0 ≤ u P) (hk : ∀ p, 0 ≤ k p)
    (hvu : ∀ P P', squaresIn (around m P.1) P' → v P ≤ u P')
    (hvk : ∀ P, ∀ p ∈ nearMoves n m P, v P ≤ k p) (ht : t ≤ 1)
    (hq : ∀ P, 0 < v P → 0 ≤ q P ∧ q P ≤ t) (hβ : ∀ P, 0 < v P → 0 ≤ β P)
    (hU : ∀ P, 0 < v P → ∀ l ∈ linksIn (around m P.1), ‖quat (U₂ l) - quat (U₁ l)‖ ≤ β P)
    (hcl : ∀ P, 0 < v P → ∀ P', squaresIn (around m P.1) P' →
      ‖dev (plaquetteHolonomy4D U₁ P')‖ ≤ q P ∧ ‖dev (plaquetteHolonomy4D U₂ P')‖ ≤ q P) :
    ∑ P, v P * ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 ≤
      4 * C * ∑ p, k p * ∑ a, ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
          boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ ^ 2 +
        gapError n m W τ t * (6 * (2 * (m : ℝ) + 2) ^ 4) *
          ∑ P, u P * ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ ^ 2 +
          gapRest n m W τ * ∑ P, v P * (q P * β P) ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : Plaquette4D N → ℝ, ∀ P, g P =
      ‖dev (plaquetteHolonomy4D U₂ P) - dev (plaquetteHolonomy4D U₁ P)‖ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (Fin 4 → Bool) × Site4D N → α → ℝ, ∀ p a, D p a =
      ‖boxRow w c (pullBack (isoMap p.1 p.2) U₂) a -
        boxRow w c (pullBack (isoMap p.1 p.2) U₁) a‖ := ⟨_, fun _ _ ↦ rfl⟩
  have hg0 : ∀ P, 0 ≤ g P ^ 2 := fun P ↦ sq_nonneg _
  have hD0 : ∀ p a, 0 ≤ D p a ^ 2 := fun p a ↦ sq_nonneg _
  have one : ∀ P, v P * g P ^ 2 ≤ 4 * ∑ p, ∑ a, k p * (ω P p a * D p a ^ 2) +
      gapError n m W τ t * ∑ P', (if squaresIn (around m P.1) P' then u P' * g P' ^ 2 else 0) +
        gapRest n m W τ * (v P * (q P * β P) ^ 2) := by
    intro P
    have s1 : 0 ≤ ∑ p, ∑ a, k p * (ω P p a * D p a ^ 2) := sum_nonneg fun p _ ↦
      sum_nonneg fun a _ ↦ mul_nonneg (hk p) (mul_nonneg (hω P p a) (hD0 p a))
    have s2 : 0 ≤ ∑ P', (if squaresIn (around m P.1) P' then u P' * g P' ^ 2 else 0) :=
      sum_nonneg fun P' _ ↦ by
        split_ifs
        · exact mul_nonneg (hu P') (hg0 P')
        · exact le_rfl
    have s3 := mul_nonneg (gapError_nonneg (n := n) (m := m) hW0 hτ t) s2
    have s4 := mul_nonneg (gapRest_nonneg (n := n) (m := m) hW0 hτ)
      (mul_nonneg (hv P) (sq_nonneg (q P * β P)))
    rcases (hv P).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      rw [← h0] at s4
      linarith only [s1, s3, s4]
    · obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = √(∑ P' ∈ univ.filter (squaresIn (around m P.1)),
        g P' ^ 2) := ⟨_, rfl⟩
      have g1 : 0 ≤ ∑ P' ∈ univ.filter (squaresIn (around m P.1)), g P' ^ 2 :=
        sum_nonneg fun P' _ ↦ hg0 P'
      have g2 : γ ^ 2 = ∑ P' ∈ univ.filter (squaresIn (around m P.1)), g P' ^ 2 := by
        rw [hγ, Real.sq_sqrt g1]
      have g3 : ∀ P', squaresIn (around m P.1) P' → g P' ≤ γ := by
        intro P' hP'
        rw [hγ]
        refine Real.le_sqrt_of_sq_le ?_
        exact single_le_sum (f := fun P' ↦ g P' ^ 2) (fun P' _ ↦ hg0 P')
          (mem_filter.mpr ⟨mem_univ P', hP'⟩)
      obtain ⟨q0, qt⟩ := hq P h0
      have main := one_gap_le hc hτ hN hn (hω P) (hsee P) (hW P) (hβ P h0)
        (γ := γ) (by rw [hγ]; exact Real.sqrt_nonneg _) q0 (qt.trans ht) (hU P h0)
        fun P' hP' ↦ ⟨(hcl P h0 P' hP').1, (hcl P h0 P' hP').2, by
          rw [← hg]
          exact g3 P' hP'⟩
      simp only [← hg, ← hD] at main
      have k1 := mul_le_mul_of_nonneg_left main (hv P)
      have k2 : v P * ∑ p ∈ nearMoves n m P, ∑ a, ω P p a * D p a ^ 2 ≤
          ∑ p, ∑ a, k p * (ω P p a * D p a ^ 2) := by
        rw [mul_sum]
        refine (sum_le_sum fun p hp ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
          (subset_univ (nearMoves n m P)) fun p _ _ ↦ sum_nonneg fun a _ ↦
            mul_nonneg (hk p) (mul_nonneg (hω P p a) (hD0 p a)))
        rw [mul_sum]
        exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hvk P p hp)
          (mul_nonneg (hω P p a) (hD0 p a))
      have k3 : v P * γ ^ 2 ≤
          ∑ P', (if squaresIn (around m P.1) P' then u P' * g P' ^ 2 else 0) := by
        rw [g2, mul_sum, ← sum_filter]
        exact sum_le_sum fun P' hP' ↦ mul_le_mul_of_nonneg_right
          (hvu P P' (mem_filter.mp hP').2) (hg0 P')
      have k4 := mul_le_mul_of_nonneg_left k3 (gapError_nonneg (n := n) (m := m) hW0 hτ t)
      have k5 := mul_le_mul_of_nonneg_right (gapError_mono (n := n) (m := m) (τ := τ) hW0 q0 qt)
        (mul_nonneg (hv P) (sq_nonneg γ))
      linarith only [k1, k2, k4, k5]
  have h4 : ∑ P, ∑ p, ∑ a, k p * (ω P p a * D p a ^ 2) ≤ C * ∑ p, k p * ∑ a, D p a ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun p _ ↦ ?_
    rw [sum_comm, mul_sum, mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [← mul_sum, ← sum_mul]
    have h5 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hC p a) (hD0 p a)) (hk p)
    refine h5.trans (le_of_eq ?_)
    ring
  have h5 : ∑ P : Plaquette4D N, ∑ P', (if squaresIn (around m P.1) P' then
      u P' * g P' ^ 2 else 0) ≤ (6 * (2 * (m : ℝ) + 2) ^ 4) * ∑ P', u P' * g P' ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun P' _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hu P') (hg0 P'))
    have h6 := card_filter_around_le m P'.1 univ (fun P ↦ squaresIn (around m P.1) P')
      fun P h ↦ h.1
    exact_mod_cast h6
  simp only [← hg, ← hD]
  refine (sum_le_sum fun P _ ↦ one P).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have h8 := mul_le_mul_of_nonneg_left h5 (gapError_nonneg (n := n) (m := m) hW0 hτ t)
  linarith only [h4, h8]

end Plaquette

end

end Aperanton.TheDifferenceOfTwoPlaquettesIsSeenByTheDifferencesOfTheRowsNearIt4D
