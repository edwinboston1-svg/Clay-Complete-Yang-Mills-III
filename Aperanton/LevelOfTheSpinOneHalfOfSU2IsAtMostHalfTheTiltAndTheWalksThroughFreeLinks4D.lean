/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PartOfAClosedWalkIsAtMostALevelPowerTimesTheVarianceOfItsConditionalMean4D
import Aperanton.MeanSquareOfTheMeanOfAWalkOfSU2OverFreeLinksFromTheMeanOfASquareOfTheSlice4D
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D

/-!
# The level of the spin one half of SU(2) is at most half the tilt, and the part of a closed
# walk through free links at the window of the second rung

WHAT IT BINDS. `ballot`, the ballot triangle, `tiltB`, `tiltPoly`, `abs_tiltB_sub_le`,
`spinLevel_one_le` (root 1999); `ballot_tab` (root 2005); `spinLevel`, the level of a spin of
SU(2) at a tilt; `su2_integral_condList_walk_sq_le_of_square_mean`, the mean square of the mean
of a walk over free links from a line of the level and the mean of a square (root 2456);
`su2_integral_square_moments_le_second`, the mean of a square at the window of the second rung
(root 2280);
`choicePart`, `choicePart_walkChoice_le_second_moment` (root 2641).

WHAT IT PROVES.
* `ballot_le_succ`, `ballot_add_two_le`, `ballot_succ_succ_le`: in the ballot triangle
  `ballot n (m + 2) ≤ n * ballot n m` and `ballot (n + 1) (m + 1) ≤ (n + 1) * ballot n m`.
* `tiltPoly_succ_one_le`: for `κ ≥ 0` the Taylor polynomial of order `K + 1` of the integral of
  the tilt against the character of the spin one half is at most `κ` times the Taylor polynomial
  of order `K` of the integral of the tilt.
* `tiltB_one_le_mul`: for `κ ≥ 0`: `tiltB 1 κ ≤ κ * tiltB 0 κ`.
* `spinLevel_one_le_half_mul`: THE LEVEL OF THE SPIN ONE HALF IS AT MOST HALF THE TILT: for every
  `κ ≥ 0`, `spinLevel 1 κ ≤ κ / 2`.
* `level_one_four_second_le`: on `0 ≤ κ ≤ 1.95568` the level of the spin one half is at most
  `0.654`.
* `level_line_second`: THE LINE. For `f ≥ 1` and `β ≤ 0.48892`, on `0 ≤ κ ≤ 4 β`:
  `spinLevel 1 κ ^ (2 f) ≤ 0 + (0.654 ^ (2 f − 2) / 2) (κ spinLevel 1 κ)`.
* `integral_square_le_second`: at the window of the second rung the integral of the character of
  a square against the weight of the slice is at most `0.6353` times the integral of the weight.
* `choicePart_walkChoice_le_of_free`: ON THE SLICE OF SIDE FOUR, for
  `48890/100000 ≤ β ≤ 48892/100000`, every cut, every closed walk `g` through different sites
  with no link twice, and every nonempty set `T` of links of the walk of which no square holds
  two: the part of the choice of `g` in the sum of the conditional means of the second rung is
  at most `t ^ n · 4 (2 (0.654 ^ (2 card T − 2) / 2) β · 0.6353) · q²`, with NO HYPOTHESIS ON A
  CEILING of the mean of the character of the walk.

THE PROOF. The two inequalities of the ballot triangle go by induction on the row. They give the
inequality of the Taylor polynomials term by term; the two integrals are within
`2 (2 κ)^K / K!` of their polynomials, which tends to zero. The line: the level is not negative,
at most `0.654` on the interval and at most half the tilt, so its power `2 f` is at most
`0.654 ^ (2 f − 2)` times `(κ / 2)` times the level. The last statement is root 2456 at this
line, the list of the links of the walk and the mean of a square, in the bound of root 2641.

THE CONSTANTS AT THE VALUES THEIR HYPOTHESES FORCE. The factor `4 (2 b β π)` at `β = 0.48892`,
`π = 0.6353`, `b = 0.654 ^ (2 f − 2) / 2` is `0.5314`, `0.2273`, `0.0972` for `f = 2, 3, 4`
free links; the square of the ceiling of the mean through `f` free links, `4 · 0.654 ^ (2 f)`,
is `0.7318`, `0.3130`, `0.1339`. The line with the slope `0.654 ^ (2 f − 1) / (4 β)`, which is
not proved here, would give `0.3554`, `0.1520`, `0.0650`.

THE CONTROLS. At `κ = 0` both sides of `spinLevel 1 κ ≤ κ / 2` are zero, and the first order of
the level at zero is `κ / 2`: the constant `1 / 2` cannot be lowered. With `f = 1` the line is
`spinLevel 1 κ ^ 2 ≤ (κ / 2) spinLevel 1 κ`.

THE FIELD IT WORKS TOWARDS. The second rung of SU(2) from the start `1/10`
(`su2_second_rung_from_tenth_of_near_and_means`, root 2476): its hypothesis on the sum of the
conditional means; the part of every closed walk with a free set is bounded here in the mean.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.LevelAtMostHalfTheTilt4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D (MutuallyFree)
open Aperanton.CentredTotalsOfASliceAreASumOfSquaresOverAnExpansionOfTheLayer4D (wint)
open Aperanton.SquareOfTheSlice4D (condList)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (ballot_tab)
open Aperanton.SquareMeanOfSU2AtTheSecondWindow4D (su2_integral_square_moments_le_second)
open Aperanton.SpinsOfSU2OnTheLattice4D (spinLevel)
open Aperanton.BallotMomentsOfSU2 (ballot ballot_zero_succ ballot_succ_zero ballot_succ_succ
  tiltB tiltB_zero tiltPoly abs_tiltB_sub_le spinLevel_eq one_le_tiltZ spinLevel_one_nonneg
  spinLevel_one_le)
open Aperanton.LevelOfSU2Rises4D (tiltZ)
open Aperanton.TelescopedSplitOfTheCutLayer4D (spinLevel_nonneg)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (spatW_nonneg)
open Aperanton.CharactersOfClosedWalksAreEigenfunctionsOfTheLayerOfSU2OnTheSlice4D (stepSrc
  Chained)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D (walkVal)
open Aperanton.ChoiceWithASectorOfRankOne4D (suppOf walkChoice mem_suppOf_walkChoice)
open Aperanton.PartOfAWalkInTheMean4D (choicePart choicePart_walkChoice_le_second_moment)
open Aperanton.MeanSquareOfTheMeanOfAWalkOverFreeLinks4D
  (su2_integral_condList_walk_sq_le_of_square_mean)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. Two inequalities of the ballot triangle -/

/-- An entry of the ballot triangle is at most the entry one row down and one place to the
left. -/
theorem ballot_le_succ (n : ℕ) : ∀ m : ℕ, ballot n (m + 1) ≤ ballot (n + 1) m
  | 0 => (ballot_succ_zero n).ge
  | k + 1 => by
      rw [ballot_succ_succ n k]
      exact Nat.le_add_left _ _

/-- In the ballot triangle the entry two places to the right is at most the number of the row
times the entry. -/
theorem ballot_add_two_le : ∀ n m : ℕ, ballot n (m + 2) ≤ n * ballot n m
  | 0, m => by
      have e0 : ballot 0 (m + 2) = 0 := ballot_zero_succ (m + 1)
      rw [e0]
      exact Nat.zero_le _
  | n + 1, m => by
      have e : ballot (n + 1) (m + 2) = ballot n (m + 1) + ballot n (m + 3) :=
        ballot_succ_succ n (m + 1)
      have h3 : ballot n (m + 3) ≤ n * ballot n (m + 1) := ballot_add_two_le n (m + 1)
      have h1 : ballot n (m + 1) ≤ ballot (n + 1) m := ballot_le_succ n m
      calc ballot (n + 1) (m + 2) = ballot n (m + 1) + ballot n (m + 3) := e
        _ ≤ ballot n (m + 1) + n * ballot n (m + 1) := Nat.add_le_add_left h3 _
        _ = (n + 1) * ballot n (m + 1) := by ring
        _ ≤ (n + 1) * ballot (n + 1) m := Nat.mul_le_mul_left _ h1

/-- **An entry of the ballot triangle is at most the number of its row times the entry one row
up and one place to the left.** -/
theorem ballot_succ_succ_le (n m : ℕ) : ballot (n + 1) (m + 1) ≤ (n + 1) * ballot n m := by
  rw [ballot_succ_succ n m]
  calc ballot n m + ballot n (m + 2) ≤ ballot n m + n * ballot n m :=
        Nat.add_le_add_left (ballot_add_two_le n m) _
    _ = (n + 1) * ballot n m := by ring

/-! ## Section 2. The level of the spin one half is at most half the tilt -/

/-- For `κ ≥ 0` the Taylor polynomial of order `K + 1` against the spin one half is at most `κ`
times the Taylor polynomial of order `K` against the spin zero. -/
theorem tiltPoly_succ_one_le {κ : ℝ} (hκ : 0 ≤ κ) (K : ℕ) :
    tiltPoly (K + 1) 1 κ ≤ κ * tiltPoly K 0 κ := by
  have hsplit : tiltPoly (K + 1) 1 κ =
      ∑ n ∈ Finset.range K,
        κ ^ (n + 1) / ((n + 1).factorial : ℝ) * (ballot (n + 1) 1 : ℝ) := by
    have e01 : ballot 0 1 = 0 := ballot_zero_succ 0
    unfold tiltPoly
    rw [Finset.sum_range_succ', e01]
    simp
  rw [hsplit]
  unfold tiltPoly
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hF : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hF1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hb : (ballot (n + 1) 1 : ℝ) ≤ ((n : ℝ) + 1) * (ballot n 0 : ℝ) := by
    have h := ballot_succ_succ_le n 0
    exact_mod_cast h
  have hA : κ ^ (n + 1) / ((n + 1).factorial : ℝ) * (ballot (n + 1) 1 : ℝ) =
      κ ^ (n + 1) * (ballot (n + 1) 1 : ℝ) / ((n + 1).factorial : ℝ) :=
    div_mul_eq_mul_div _ _ _
  have hB : κ * (κ ^ n / (n.factorial : ℝ) * (ballot n 0 : ℝ)) =
      κ * κ ^ n * (ballot n 0 : ℝ) / (n.factorial : ℝ) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  have hc : 0 ≤ κ ^ n * κ * (n.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hκ n) hκ) hF.le
  have hm := mul_le_mul_of_nonneg_left hb hc
  rw [hA, hB, div_le_div_iff₀ hF1 hF, hfac, pow_succ]
  linarith [hm]

/-- **For `κ ≥ 0` the integral of the tilt against the character of the spin one half is at
most `κ` times the integral of the tilt.** -/
theorem tiltB_one_le_mul {κ : ℝ} (hκ : 0 ≤ κ) : tiltB 1 κ ≤ κ * tiltB 0 κ := by
  have habs : |κ| = κ := abs_of_nonneg hκ
  have hx : Filter.Tendsto (fun K : ℕ ↦ (2 * κ) ^ K / (K.factorial : ℝ)) Filter.atTop
      (nhds 0) := FloorSemiring.tendsto_pow_div_factorial_atTop (2 * κ)
  have hx1 : Filter.Tendsto (fun K : ℕ ↦ (2 * κ) ^ (K + 1) / ((K + 1).factorial : ℝ))
      Filter.atTop (nhds 0) := hx.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun K : ℕ ↦ κ * (2 * ((2 * κ) ^ K / (K.factorial : ℝ))) +
      2 * ((2 * κ) ^ (K + 1) / ((K + 1).factorial : ℝ))) Filter.atTop (nhds 0) := by
    have h := ((hx.const_mul 2).const_mul κ).add (hx1.const_mul 2)
    simpa using h
  have hev : ∀ᶠ K : ℕ in Filter.atTop, tiltB 1 κ - κ * tiltB 0 κ ≤
      κ * (2 * ((2 * κ) ^ K / (K.factorial : ℝ))) +
        2 * ((2 * κ) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨⌈4 * κ⌉₊, fun K hK ↦ ?_⟩
    have hK' : 4 * κ ≤ (K : ℝ) := (Nat.le_ceil (4 * κ)).trans (Nat.cast_le.mpr hK)
    have hc0 : 2 * |κ| ≤ ((K : ℝ) + 1) / 2 := by
      rw [habs]
      linarith
    have hc1 : 2 * |κ| ≤ (((K + 1 : ℕ) : ℝ) + 1) / 2 := by
      rw [habs, Nat.cast_succ]
      linarith
    have h1 := (abs_le.mp (abs_tiltB_sub_le 1 hc1)).2
    have h0 := (abs_le.mp (abs_tiltB_sub_le 0 hc0)).1
    rw [habs] at h1 h0
    have hp := tiltPoly_succ_one_le hκ K
    have e0 : 2 * (2 * κ) ^ K / (K.factorial : ℝ) =
        2 * ((2 * κ) ^ K / (K.factorial : ℝ)) := mul_div_assoc _ _ _
    have e1 : 2 * (2 * κ) ^ (K + 1) / ((K + 1).factorial : ℝ) =
        2 * ((2 * κ) ^ (K + 1) / ((K + 1).factorial : ℝ)) := mul_div_assoc _ _ _
    rw [e1] at h1
    rw [e0] at h0
    have hm : κ * tiltPoly K 0 κ ≤
        κ * (tiltB 0 κ + 2 * ((2 * κ) ^ K / (K.factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ
    linarith
  exact sub_nonpos.mp (ge_of_tendsto hlim hev)

/-- **The level of the spin one half of SU(2) is at most half the tilt.** -/
theorem spinLevel_one_le_half_mul {κ : ℝ} (hκ : 0 ≤ κ) : spinLevel 1 κ ≤ κ / 2 := by
  have hZ : 0 < tiltZ χ κ := lt_of_lt_of_le one_pos (one_le_tiltZ κ)
  have hden : (0 : ℝ) < (((1 : ℕ) : ℝ) + 1) * tiltZ χ κ := mul_pos (by norm_num) hZ
  have h := tiltB_one_le_mul hκ
  rw [tiltB_zero] at h
  rw [spinLevel_eq, div_le_iff₀ hden, Nat.cast_one]
  linarith

/-! ## Section 3. The line of the level at the window of the second rung -/

/-- On `0 ≤ κ ≤ 1.95568` the level of the spin one half is at most `0.654`. -/
theorem level_one_four_second_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 195568 / 100000) :
    spinLevel 1 κ ≤ 654 / 1000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

/-- **The line of the level at the window of the second rung.** For `f ≥ 1` and
`β ≤ 0.48892`, on `0 ≤ κ ≤ 4 β` the power `2 f` of the level of the spin one half is at most
`0.654 ^ (2 f − 2) / 2` times `κ` times the level. -/
theorem level_line_second {f : ℕ} (hf : 1 ≤ f) {β : ℝ} (hβ2 : β ≤ 48892 / 100000) :
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β →
      spinLevel 1 κ ^ (2 * f) ≤
        0 + (654 / 1000) ^ (2 * f - 2) / 2 * (κ * spinLevel 1 κ) := by
  intro κ h0 h4
  have hL0 : 0 ≤ spinLevel 1 κ := spinLevel_one_nonneg h0
  have hLu : spinLevel 1 κ ≤ 654 / 1000 := level_one_four_second_le h0 (by linarith)
  have hLh : spinLevel 1 κ ≤ κ / 2 := spinLevel_one_le_half_mul h0
  have hpow : spinLevel 1 κ ^ (2 * f) = spinLevel 1 κ ^ (2 * f - 2) * spinLevel 1 κ ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * f)]
  have h1 : spinLevel 1 κ ^ (2 * f - 2) ≤ (654 / 1000 : ℝ) ^ (2 * f - 2) :=
    pow_le_pow_left₀ hL0 hLu _
  have h2 : spinLevel 1 κ ^ 2 ≤ κ / 2 * spinLevel 1 κ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hLh hL0
  rw [zero_add, hpow]
  calc spinLevel 1 κ ^ (2 * f - 2) * spinLevel 1 κ ^ 2
      ≤ (654 / 1000 : ℝ) ^ (2 * f - 2) * (κ / 2 * spinLevel 1 κ) :=
        mul_le_mul h1 h2 (sq_nonneg _) (pow_nonneg (by norm_num) _)
    _ = (654 / 1000) ^ (2 * f - 2) / 2 * (κ * spinLevel 1 κ) := by ring

/-! ## Section 4. The mean of a square, and the part of a closed walk through free links -/

/-- **At the window of the second rung the integral of the character of a square against the
weight of the slice is at most `0.6353` times the integral of the weight.** -/
theorem integral_square_le_second {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] (hM : ∀ a, 2 ∣ M a)
    (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ1 : 48890 / 100000 ≤ β) (hβ2 : β ≤ 48892 / 100000)
    (p : Plaquette3D M) :
    ∫ V, χ (plaquetteHolonomy3D V p) * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      6353 / 10000 * ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := (su2_integral_square_moments_le_second hM hM3 hβ1 hβ2 p
    (Φ := fun _ ↦ 1) continuous_const (fun _ _ _ _ ↦ rfl) fun _ ↦ zero_le_one).2.1
  simpa using h

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-- **The part of a closed walk through different sites with a set of free links, at the
window of the second rung, with no hypothesis on a ceiling.** -/
theorem choicePart_walkChoice_le_of_free {β : ℝ} (hβ1 : 48890 / 100000 ≤ β)
    (hβ2 : β ≤ 48892 / 100000) (N : ℕ) {a : Site3D M4} {g : List (Link3D M4 × Bool)}
    (hne : g ≠ []) (hch : Chained a g a) (hs : (g.map stepSrc).Nodup)
    (hl : (g.map Prod.fst).Nodup) {T : Finset (Link3D M4)} (hT : MutuallyFree T)
    (hTne : T.Nonempty) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    choicePart β N (walkChoice N g) ≤
      spinLevel 1 β ^ g.length *
          (4 * (2 * ((654 / 1000) ^ (2 * T.card - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
  have hβ : 0 ≤ β := le_trans (by norm_num) hβ1
  have hM : ∀ _a : Fin 3, 2 ∣ (2 * 2 : ℕ) := fun _ ↦ ⟨2, rfl⟩
  have hM3 : ∀ _a : Fin 3, 3 ≤ (2 * 2 : ℕ) := fun _ ↦ by norm_num
  have hf : 1 ≤ T.card := Finset.card_pos.mpr hTne
  have hq0 : 0 ≤ ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) :=
    integral_nonneg fun V ↦ spatW_nonneg β V
  have ht : 0 ≤ spinLevel 1 β ^ g.length := pow_nonneg (spinLevel_nonneg 1 hβ) _
  have h1 := choicePart_walkChoice_le_second_moment hβ N hne hch hs hl
  have h2 := su2_integral_condList_walk_sq_le_of_square_mean (M := M4) hM hβ hT hTne hl hTg
    (suppOf (walkChoice N g)) (fun e he ↦ mem_suppOf_walkChoice.mpr (hTg e he))
    (a := 0) (b := (654 / 1000) ^ (2 * T.card - 2) / 2) (π := 6353 / 10000)
    (by positivity) (by norm_num) (level_line_second hf hβ2)
    (fun p ↦ integral_square_le_second hM hM3 hβ1 hβ2 p)
  have h3 : wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
      (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
          (fun U ↦ χ (walkVal g U)) V *
        condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
          (fun U ↦ χ (walkVal g U)) V) ≤
      4 * (0 + 2 * ((654 / 1000) ^ (2 * T.card - 2) / 2) * β * (6353 / 10000)) *
        ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) := by
    refine le_of_eq_of_le ?_ h2
    unfold wint
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    beta_reduce
    ring
  calc choicePart β N (walkChoice N g)
      ≤ spinLevel 1 β ^ g.length *
          ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
            wint (sliceHaar3D SU2Group M4) (spatW SU2Group (wilsonP χ β))
              (fun V ↦ condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
                  (fun U ↦ χ (walkVal g U)) V *
                condList SU2Group (wilsonP χ β) (suppOf (walkChoice N g))
                  (fun U ↦ χ (walkVal g U)) V)) := h1
    _ ≤ spinLevel 1 β ^ g.length *
          ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
            (4 * (0 + 2 * ((654 / 1000) ^ (2 * T.card - 2) / 2) * β * (6353 / 10000)) *
              ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hq0) ht
    _ = spinLevel 1 β ^ g.length *
          (4 * (2 * ((654 / 1000) ^ (2 * T.card - 2) / 2) * β * (6353 / 10000))) *
        (∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2 := by ring

end

end Aperanton.LevelAtMostHalfTheTilt4D
