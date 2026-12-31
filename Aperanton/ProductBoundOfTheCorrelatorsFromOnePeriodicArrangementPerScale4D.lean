/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EndTheoremFromThreeStatementsOnTheCorrelatorsOfTheCubeField4D
import Aperanton.SignedProductsOfCellFieldsFromOnePeriodicArrangementAtTheScaleOfEachPoint4D

/-!
# The product bound of the correlators from one periodic arrangement per scale

Namespace `Aperanton.ProductBoundFromPeriodicArrangements4D`.

## What it binds

Wilson's expectation `ymExpect4D` of the rescaled cube field of a faithful carrier at the rungs of a
schedule (`rungField`, root 2703), the arrangements `ArrangementBound` of the copies of one place in
all tiles of one side with the chessboard that has a side of the tiles for each point, and the
statement `CorrelatorProductBound` of the second premise of the end theorems.

## What it proves

1. `sum_depth_le`, `exists_shift`: ONE SHIFT OF THE TORUS FOR ALL POINTS. A cell is central at the
   level `l + 1` when it lies in the six inner slabs, of the eight, of its tile of the side
   `8 ^ (l + 1)` on every axis. For every family of cells with levels `n i` there is a shift after
   which the numbers of the levels lost before a central place is met have a sum at most three times
   the number of the cells.
2. `abs_ymExpect4D_prod_le_of_scales`: MANY POINTS AT ANY DISTANCES FROM ONE PERIODIC ARRANGEMENT
   PER SCALE. For every cell field with signs, every compact group and every real coupling: when
   every other point is at least `8 ^ n i` away from the point `x i` on one axis,

       |ymExpect4D (∏ i, O (x i))| ≤ A ^ (3 k) ∏ i, W (n i),

   where `W (l + 1)` bounds the arrangement of one central place at the side `8 ^ (l + 1)`, `W 0`
   bounds the field and `W l ≤ A W (l + 1)`.
3. `correlatorProductBound_of_periodicArrangements`: THE PRODUCT BOUND OF THE CORRELATORS AT EVERY
   NUMBER OF POINTS AND EVERY CONFIGURATION. The bound `C (L a)⁻⁴` per tile of the periodic
   arrangements at the sides `L` with `L a ≤ δ₀` gives `CorrelatorProductBound` with the constant
   `8 ^ 16 (C + 2 / c_R) (16 + δ₀⁻⁴)`.
4. `complete_of_cold_schedule_and_arrangements_base`: THE END THEOREM with the product bound read
   from one periodic arrangement per scale up to a physical length `δ₀`, for every simply connected
   compact simple group with a faithful carrier.

## The row

The moment clause of root 2371 has the moments of all orders of the mean of one cell given the field
outside a ball, each with one factorial, and it gives the bound off the diagonal with one separation
for all points. Here each point is read at its own distance from the others, the bound has no
factorial, and at each scale one number is asked: the mean of the product over the copies of one
place, one in each tile. Every scale is asked up to a physical length `δ₀` alone, which may be as
small as one likes: there the coupling of the scale is as weak as one likes.

## The constants

The factor `A = 8 ^ 4` is the loss of one level, `A ^ 3` the mean loss of a point under the best
shift, and one more `A` is the rounding of a distance to a power of eight. At points a distance
`r ≥ 1` apart, with `δ₀ = 1`, the bound is `(17 * 8 ^ 16 (C + 2 / c_R) (1 + k)) ^ k` at the most,
AGAINST the bound of the correlators by the size of the field, `(2 / (c_R a ^ 4)) ^ k`, which grows
without end as the spacing `a` tends to zero.

## The controls

For a field with independent values at cells of different tiles and the mean zero every arrangement
is zero, and so are all correlators at separated points: the statement reads `0 ≤ …`. At one point
the correlator is zero, and the statement asks two points at the least. For a point that has another
point in its neighbouring cell the level is zero and the bound is the one by the size of the field.

## The field it works towards

`CoverCorrelatorsLayer2AHyp`, the second premise on the correlators, its first statement; the
arrangement of one place per tile is the object the class of the levels (the ingredient (iii-a) of
root 845) is read on, with one source in each tile.

## The proofs

Statement 1: a shift by a multiple of `8 ^ l` keeps the lower digits of the coordinates and moves
the digit at the place `l`; of the `8 ^ 4` shifts, `6 ^ 4` lead to a central digit on every axis, so
the sum of the depths over the torus satisfies `4 s (l + 1) ≤ 3 (s l + |torus|)`. Statement 2: after
the shift each point is taken at its largest central level, and the tile of that side holds no other
point. Statement 3: the level of a point is the largest with `8 ^ n a` at most half the distance to
the nearest other point and at most `δ₀`; in the ball of a quarter of the side no distance is
shortened by the torus.

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN)
open Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ContinuumO4Restoration4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MidpointClauseFromTheProductBound4D (half_le_norm)
open Aperanton.LimitsHaveTwoMirrors4D (rungField abs_rungField_le continuous_rungField)
open Aperanton.LatticeGroup4D (reflLinkConfigAxis)
open Aperanton.GaugeCurvatureDualAndStress4D (cellReflAxis)
open Aperanton.ThreeChannelsReadFromTheTilesAndTheCouplingsOfTheAllTileTilt4D
open Aperanton.SignedProductsFromPeriodicArrangements4D
open Aperanton.ThreeStatementsOnTheCorrelators4D

namespace Aperanton.ProductBoundFromPeriodicArrangements4D

noncomputable section

/-! ## 1. Central places and the largest level at which a cell is central -/

section Levels

/-- The cell with the coordinates `v` is central in its tile of the side `8 ^ (l + 1)`: on every
    axis it lies in one of the six inner slabs among the eight slabs of the width `8 ^ l`. -/
def Central (l : ℕ) (v : Fin 4 → ℕ) : Prop :=
  ∀ κ, 1 ≤ v κ / 8 ^ l % 8 ∧ v κ / 8 ^ l % 8 ≤ 6

instance instDecidableCentral (l : ℕ) (v : Fin 4 → ℕ) : Decidable (Central l v) :=
  inferInstanceAs (Decidable (∀ κ, 1 ≤ v κ / 8 ^ l % 8 ∧ v κ / 8 ^ l % 8 ≤ 6))

/-- The largest level `k ≤ n` such that the cell is central in its tile of the side `8 ^ k`, and
    `0` when there is none. -/
def topLevel : ℕ → (Fin 4 → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, v => if Central n v then n + 1 else topLevel n v

/-- The number of the levels from the largest one at which the cell is central up to `n`. -/
def depth : ℕ → (Fin 4 → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, v => if Central n v then 0 else depth n v + 1

theorem topLevel_succ (n : ℕ) (v : Fin 4 → ℕ) :
    topLevel (n + 1) v = if Central n v then n + 1 else topLevel n v := rfl

theorem depth_succ (n : ℕ) (v : Fin 4 → ℕ) :
    depth (n + 1) v = if Central n v then 0 else depth n v + 1 := rfl

theorem topLevel_le (n : ℕ) (v : Fin 4 → ℕ) : topLevel n v ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [topLevel_succ]
    by_cases hc : Central n v
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      exact ih.trans (Nat.le_succ n)

theorem central_of_topLevel {n l : ℕ} {v : Fin 4 → ℕ} (h : topLevel n v = l + 1) :
    Central l v := by
  induction n with
  | zero => exact absurd (show 0 = l + 1 from h) (Nat.succ_ne_zero l).symm
  | succ n ih =>
    rw [topLevel_succ] at h
    by_cases hc : Central n v
    · rw [ite_eq_left hc] at h
      obtain rfl : n = l := Nat.succ.inj h
      exact hc
    · rw [ite_eq_right hc] at h
      exact ih h

/-- When one level costs at most a factor `A`, the weight at the largest level at which the cell is
    central is at most `A` to the depth times the weight at the level `n`. -/
theorem weight_topLevel_le {W : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hW : ∀ l, W l ≤ A * W (l + 1))
    (n : ℕ) (v : Fin 4 → ℕ) : W (topLevel n v) ≤ A ^ depth n v * W n := by
  induction n with
  | zero =>
    change W 0 ≤ A ^ 0 * W 0
    exact le_of_eq (by rw [pow_zero, one_mul])
  | succ n ih =>
    rw [topLevel_succ, depth_succ]
    by_cases hc : Central n v
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact le_of_eq (by rw [pow_zero, one_mul])
    · rw [ite_eq_right hc, ite_eq_right hc]
      calc W (topLevel n v) ≤ A ^ depth n v * W n := ih
        _ ≤ A ^ depth n v * (A * W (n + 1)) :=
          mul_le_mul_of_nonneg_left (hW n) (pow_nonneg hA _)
        _ = A ^ (depth n v + 1) * W (n + 1) := by rw [pow_succ, mul_assoc]

/-! ### The digits -/

theorem div_mod_eight (l a : ℕ) : a / 8 ^ l % 8 = a % 8 ^ (l + 1) / 8 ^ l := by
  rw [pow_succ, Nat.mod_mul_right_div_self]

theorem central_congr {l : ℕ} {v v' : Fin 4 → ℕ}
    (h : ∀ κ, v κ % 8 ^ (l + 1) = v' κ % 8 ^ (l + 1)) : Central l v ↔ Central l v' := by
  refine forall_congr' fun κ ↦ ?_
  rw [div_mod_eight l (v κ), div_mod_eight l (v' κ), h κ]

/-- The depth from the level `n` depends on the coordinates modulo `8 ^ n` alone. -/
theorem depth_congr {n : ℕ} {v v' : Fin 4 → ℕ} (h : ∀ κ, v κ % 8 ^ n = v' κ % 8 ^ n) :
    depth n v = depth n v' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : 8 ^ n ∣ 8 ^ (n + 1) := pow_dvd_pow 8 (Nat.le_succ n)
    have h' : ∀ κ, v κ % 8 ^ n = v' κ % 8 ^ n := fun κ ↦ by
      rw [← Nat.mod_mod_of_dvd (v κ) hd, h κ, Nat.mod_mod_of_dvd (v' κ) hd]
    rw [depth_succ, depth_succ, ih h']
    by_cases hc : Central n v
    · rw [ite_eq_left hc, ite_eq_left ((central_congr h).mp hc)]
    · rw [ite_eq_right hc, ite_eq_right fun hc' ↦ hc ((central_congr h).mpr hc')]

variable {M : ℕ} [NeZero M]

theorem val_add_natCast_mod {n : ℕ} (h : 8 ^ (n + 1) ∣ M) (a : ZMod M) (e : ℕ) :
    (a + ((8 ^ n * e : ℕ) : ZMod M)).val % 8 ^ (n + 1) = (a.val + 8 ^ n * e) % 8 ^ (n + 1) := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h, Nat.add_mod,
    Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

/-- The shift by `8 ^ n * e` adds `e` to the digit at the place `n`. -/
theorem digit_shift {n : ℕ} (h : 8 ^ (n + 1) ∣ M) (a : ZMod M) (e : ℕ) :
    (a + ((8 ^ n * e : ℕ) : ZMod M)).val / 8 ^ n % 8 = (a.val / 8 ^ n + e) % 8 := by
  rw [div_mod_eight, val_add_natCast_mod h, ← div_mod_eight,
    Nat.add_mul_div_left _ _ (pow_pos (by norm_num) n)]

/-- The shift by `8 ^ n * e` keeps the lower digits. -/
theorem mod_shift {n : ℕ} (h : 8 ^ (n + 1) ∣ M) (a : ZMod M) (e : ℕ) :
    (a + ((8 ^ n * e : ℕ) : ZMod M)).val % 8 ^ n = a.val % 8 ^ n := by
  have hd : 8 ^ n ∣ 8 ^ (n + 1) := pow_dvd_pow 8 (Nat.le_succ n)
  rw [← Nat.mod_mod_of_dvd (a + ((8 ^ n * e : ℕ) : ZMod M)).val hd, val_add_natCast_mod h,
    Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_left]

end Levels

/-! ## 2. The average over the shifts of the torus -/

section Shifts

/-- The shift `e` leads the digits `d` to digits from one to six on every axis. -/
def GoodShift (d : Fin 4 → ℕ) (e : Fin 4 → Fin 8) : Prop :=
  ∀ κ, 1 ≤ (d κ + (e κ : ℕ)) % 8 ∧ (d κ + (e κ : ℕ)) % 8 ≤ 6

instance instDecidableGoodShift (d : Fin 4 → ℕ) (e : Fin 4 → Fin 8) : Decidable (GoodShift d e) :=
  inferInstanceAs (Decidable (∀ κ, 1 ≤ (d κ + (e κ : ℕ)) % 8 ∧ (d κ + (e κ : ℕ)) % 8 ≤ 6))

/-- Six of the eight shifts of one digit lead to a digit from one to six. -/
theorem card_good_digits (c : ℕ) :
    (Finset.univ.filter fun e : Fin 8 ↦
      1 ≤ (c + (e : ℕ)) % 8 ∧ (c + (e : ℕ)) % 8 ≤ 6).card = 6 := by
  have h : ∀ r : Fin 8, (Finset.univ.filter fun e : Fin 8 ↦
      1 ≤ ((r : ℕ) + (e : ℕ)) % 8 ∧ ((r : ℕ) + (e : ℕ)) % 8 ≤ 6).card = 6 := by decide
  refine (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)).trans
    (h ⟨c % 8, Nat.mod_lt _ (by norm_num)⟩)
  change _ ↔ 1 ≤ (c % 8 + (e : ℕ)) % 8 ∧ (c % 8 + (e : ℕ)) % 8 ≤ 6
  rw [Nat.mod_add_mod]

/-- Of the `4096` shifts of four digits, `1296` lead to digits from one to six on every axis. -/
theorem card_goodShift (d : Fin 4 → ℕ) : (Finset.univ.filter (GoodShift d)).card = 1296 := by
  have h : Finset.univ.filter (GoodShift d) =
      Fintype.piFinset fun κ ↦ Finset.univ.filter fun e : Fin 8 ↦
        1 ≤ (d κ + (e : ℕ)) % 8 ∧ (d κ + (e : ℕ)) % 8 ≤ 6 := by
    ext e
    rw [Fintype.mem_piFinset, Finset.mem_filter]
    exact ⟨fun h κ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 κ⟩,
      fun h ↦ ⟨Finset.mem_univ _, fun κ ↦ (Finset.mem_filter.mp (h κ)).2⟩⟩
  rw [h, Fintype.card_piFinset]
  exact (Finset.prod_congr rfl fun κ _ ↦ card_good_digits (d κ)).trans (by simp)

/-- The coordinates of a cell of the torus as numbers. -/
def coords {N : Fin 4 → ℕ} (y : Site4D N) : Fin 4 → ℕ := fun κ ↦ (y κ).val

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **ONE LEVEL OF THE AVERAGE OVER THE SHIFTS**: the sum of the depths from the level `n + 1` is at
    most three quarters of the sum of the depths from the level `n` plus one. -/
theorem four_mul_sum_depth_le {n : ℕ} (h : ∀ κ, 8 ^ (n + 1) ∣ N κ) :
    4 * ∑ y : Site4D N, depth (n + 1) (coords y) ≤
      3 * ∑ y : Site4D N, (depth n (coords y) + 1) := by
  have hcard : Fintype.card (Fin 4 → Fin 8) = 4096 := by simp
  obtain ⟨sh, hsh⟩ : ∃ sh : (Fin 4 → Fin 8) → Site4D N, ∀ e κ,
      sh e κ = ((8 ^ n * (e κ : ℕ) : ℕ) : ZMod (N κ)) :=
    ⟨fun e κ ↦ ((8 ^ n * (e κ : ℕ) : ℕ) : ZMod (N κ)), fun _ _ ↦ rfl⟩
  have h1 : ∀ e : Fin 4 → Fin 8, ∑ y : Site4D N, depth (n + 1) (coords y) =
      ∑ y : Site4D N, if GoodShift (fun κ ↦ (y κ).val / 8 ^ n) e then 0
        else depth n (coords y) + 1 := by
    intro e
    refine (Equiv.sum_comp (Equiv.addRight (sh e))
      fun y : Site4D N ↦ depth (n + 1) (coords y)).symm.trans
        (Finset.sum_congr rfl fun y _ ↦ ?_)
    change depth (n + 1) (coords (y + sh e)) = _
    have hc : Central n (coords (y + sh e)) ↔ GoodShift (fun κ ↦ (y κ).val / 8 ^ n) e := by
      refine forall_congr' fun κ ↦ ?_
      have e1 : (y κ + sh e κ).val / 8 ^ n % 8 = ((y κ).val / 8 ^ n + (e κ : ℕ)) % 8 := by
        rw [hsh, digit_shift (h κ)]
      change 1 ≤ (y κ + sh e κ).val / 8 ^ n % 8 ∧ (y κ + sh e κ).val / 8 ^ n % 8 ≤ 6 ↔ _
      rw [e1]
    have hd : depth n (coords (y + sh e)) = depth n (coords y) := depth_congr fun κ ↦ by
      change (y κ + sh e κ).val % 8 ^ n = (y κ).val % 8 ^ n
      rw [hsh, mod_shift (h κ)]
    rw [depth_succ, hd]
    by_cases hP : Central n (coords (y + sh e))
    · rw [ite_eq_left hP, ite_eq_left (hc.mp hP)]
    · rw [ite_eq_right hP, ite_eq_right fun h' ↦ hP (hc.mpr h')]
  have h2 : ∀ y : Site4D N, ∑ e : Fin 4 → Fin 8,
      (if GoodShift (fun κ ↦ (y κ).val / 8 ^ n) e then 0 else depth n (coords y) + 1) =
      2800 * (depth n (coords y) + 1) := by
    intro y
    have h3 := card_goodShift fun κ ↦ (y κ).val / 8 ^ n
    have h4 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4 → Fin 8))) (GoodShift fun κ ↦ (y κ).val / 8 ^ n)
    rw [h3, Finset.card_univ, hcard] at h4
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    congr 1
    omega
  have h5 : 4096 * ∑ y : Site4D N, depth (n + 1) (coords y) =
      2800 * ∑ y : Site4D N, (depth n (coords y) + 1) := by
    calc 4096 * ∑ y : Site4D N, depth (n + 1) (coords y)
        = ∑ _e : Fin 4 → Fin 8, ∑ y : Site4D N, depth (n + 1) (coords y) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
      _ = ∑ e : Fin 4 → Fin 8, ∑ y : Site4D N,
            (if GoodShift (fun κ ↦ (y κ).val / 8 ^ n) e then 0 else depth n (coords y) + 1) :=
          Finset.sum_congr rfl fun e _ ↦ h1 e
      _ = ∑ y : Site4D N, ∑ e : Fin 4 → Fin 8,
            (if GoodShift (fun κ ↦ (y κ).val / 8 ^ n) e then 0 else depth n (coords y) + 1) :=
          Finset.sum_comm
      _ = ∑ y : Site4D N, 2800 * (depth n (coords y) + 1) := Finset.sum_congr rfl fun y _ ↦ h2 y
      _ = 2800 * ∑ y : Site4D N, (depth n (coords y) + 1) := (Finset.mul_sum _ _ _).symm
  omega

/-- **THE MEAN DEPTH IS AT MOST THREE** at every level, on every torus whose sides are divisible by
    the largest side of the tiles. -/
theorem sum_depth_le {J : ℕ} (h : ∀ κ, 8 ^ J ∣ N κ) {n : ℕ} (hn : n ≤ J) :
    ∑ y : Site4D N, depth n (coords y) ≤ 3 * Fintype.card (Site4D N) := by
  induction n with
  | zero => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le (Nat.zero_le _)
  | succ n ih =>
    have h1 := four_mul_sum_depth_le (N := N) (n := n) fun κ ↦ (pow_dvd_pow 8 hn).trans (h κ)
    have h2 := ih (Nat.le_of_succ_le hn)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h1
    omega

/-- **ONE SHIFT FOR ALL POINTS**: for every family of cells with levels there is a shift of the
    torus after which the sum of the depths is at most three times the number of the cells. -/
theorem exists_shift {J : ℕ} (h : ∀ κ, 8 ^ J ∣ N κ) {ι : Type*} [Fintype ι] (x : ι → Site4D N)
    {n : ι → ℕ} (hn : ∀ i, n i ≤ J) :
    ∃ v : Site4D N, ∑ i, depth (n i) (coords (x i + v)) ≤ 3 * Fintype.card ι := by
  have h1 : ∑ v : Site4D N, ∑ i, depth (n i) (coords (x i + v)) ≤
      ∑ _v : Site4D N, 3 * Fintype.card ι := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    calc ∑ i, ∑ v : Site4D N, depth (n i) (coords (x i + v))
        ≤ ∑ _i : ι, 3 * Fintype.card (Site4D N) := Finset.sum_le_sum fun i _ ↦
          le_trans (le_of_eq (Equiv.sum_comp (Equiv.addLeft (x i))
            fun y : Site4D N ↦ depth (n i) (coords y))) (sum_depth_le h (hn i))
      _ = Fintype.card (Site4D N) * (3 * Fintype.card ι) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h1
  exact ⟨v, hv⟩

end Shifts

/-! ## 3. Many points at any distances on the torus -/

section Torus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The place of a central cell in the base tile is away from the walls of the tile. -/
theorem foldN_central {l n : ℕ} (h : 1 ≤ n / 8 ^ l % 8 ∧ n / 8 ^ l % 8 ≤ 6) :
    8 ^ l ≤ foldN (8 ^ (l + 1)) n ∧ foldN (8 ^ (l + 1)) n < 7 * 8 ^ l := by
  obtain ⟨q, hq⟩ : ∃ q, q = 8 ^ l := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact pow_pos (by norm_num) l
  have e : 8 ^ (l + 1) = 8 * q := by rw [hq, pow_succ, mul_comm]
  rw [div_mod_eight, e, ← hq] at h
  obtain ⟨r, hr⟩ : ∃ r, r = n % (8 * q) := ⟨_, rfl⟩
  rw [← hr] at h
  have h1 : 1 * q ≤ r := (Nat.le_div_iff_mul_le hq0).mp h.1
  have h2 : r < 7 * q := (Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_succ_of_le h.2)
  unfold foldN
  rw [e, ← hr, ← hq]
  split_ifs <;> omega

/-- Two numbers of one tile of the side `q` differ by less than `q`. -/
theorem abs_sub_lt_of_div_eq {a b q : ℕ} (hq : 0 < q) (h : a / q = b / q) :
    |(a : ℤ) - b| < q := by
  have h1 := Nat.div_add_mod a q
  have h2 := Nat.div_add_mod b q
  have h3 := Nat.mod_lt a hq
  have h4 := Nat.mod_lt b hq
  rw [h] at h1
  obtain ⟨t, ht⟩ : ∃ t, t = q * (b / q) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = a % q := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = b % q := ⟨_, rfl⟩
  rw [← ht, ← hu] at h1
  rw [← ht, ← hu'] at h2
  rw [← hu] at h3
  rw [← hu'] at h4
  rw [abs_lt]
  omega

/-- **MANY POINTS AT ANY DISTANCES FROM ONE PERIODIC ARRANGEMENT PER SCALE.** Let `O` be a cell
    field with signs, `W l` weights with `W l ≤ A W (l + 1)`, where `W 0` bounds the field and, at
    every central place of the base tile of the side `8 ^ (l + 1)`, `W (l + 1)` bounds the
    arrangement of the copies of that place. Let each point `x i` have a level `n i` such that every
    other point is at least `8 ^ n i` away from it on one axis of the torus. Then the mean of the
    product of the field at all points is at most `A ^ (3 k)` times the product of the weights at
    the levels of the points, `k` the number of the points. -/
theorem abs_ymExpect4D_prod_le_of_scales {J : ℕ} (hdvd : ∀ μ, 2 * 8 ^ J ∣ N μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {σ : Fin 4 → ℝ}
    {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel σ O) (hc : ∀ y, Continuous (O y))
    (hr : ReadsCell O) {W : ℕ → ℝ} {A : ℝ} (hA : 1 ≤ A) (hW : ∀ l, 0 < W l)
    (hWA : ∀ l, W l ≤ A * W (l + 1)) (h0 : ∀ y U, |O y U| ≤ W 0) {ι : Type} [Fintype ι]
    (x : ι → Site4D N) {n : ι → ℕ} (hn : ∀ i, n i ≤ J)
    (harr : ∀ i l, l + 1 ≤ n i → ∀ p : Site4D N,
      (∀ κ, 8 ^ l ≤ (p κ).val ∧ (p κ).val < 7 * 8 ^ l) →
      ArrangementBound s β O (8 ^ (l + 1)) p (W (l + 1)))
    (hsep : ∀ i i', i' ≠ i → ∃ κ, ∀ r : ℤ, (r : ZMod (N κ)) = x i κ - x i' κ →
      (8 : ℤ) ^ n i ≤ |r|) :
    |ymExpect4D G s β N fun U ↦ ∏ i, O (x i) U| ≤
      A ^ (3 * Fintype.card ι) * ∏ i, W (n i) := by
  have hd : ∀ μ, 8 ^ J ∣ N μ := fun μ ↦ (Dvd.intro_left 2 rfl).trans (hdvd μ)
  obtain ⟨v, hv⟩ := exists_shift hd x hn
  obtain ⟨j, hj⟩ : ∃ j : ι → ℕ, ∀ i, j i = topLevel (n i) (coords (x i + v)) :=
    ⟨fun i ↦ topLevel (n i) (coords (x i + v)), fun _ ↦ rfl⟩
  have hjn : ∀ i, j i ≤ n i := fun i ↦ by
    rw [hj]
    exact topLevel_le _ _
  have hshift : ymExpect4D G s β N (fun U ↦ ∏ i, O (x i) U) =
      ymExpect4D G s β N fun U ↦ ∏ i, O (x i + v) U := by
    rw [← ymExpect4D_shiftConfig s β v fun U ↦ ∏ i, O (x i + v) U]
    congr 1
    funext U
    exact Finset.prod_congr rfl fun i _ ↦ (hO.shift (x i) v U).symm
  rw [hshift]
  refine (abs_ymExpect4D_prod_le_of_levels (b := 8) (by norm_num) hs hs_conj hs_inv β J hdvd
    (fun _ : ι ↦ σ) (fun _ ↦ O) (fun i ↦ x i + v) j (fun i ↦ W (j i)) (fun _ ↦ hO)
    (fun _ ↦ hc) (fun _ ↦ hr) (fun i ↦ hW (j i)) (fun i ↦ (hjn i).trans (hn i)) ?_ ?_ ?_).trans ?_
  · intro i hi y U
    rw [hi]
    exact h0 y U
  · intro i _ i' hne
    obtain ⟨κ, hκ⟩ := hsep i i' hne
    refine ⟨κ, fun heq ↦ ?_⟩
    change ((x i' + v) κ).val / 8 ^ j i = ((x i + v) κ).val / 8 ^ j i at heq
    have h1 := hκ ((((x i + v) κ).val : ℤ) - ((x i' + v) κ).val) (by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      exact add_sub_add_right_eq_sub _ _ _)
    have h2 : (8 : ℤ) ^ j i ≤ 8 ^ n i := pow_le_pow_right₀ (by norm_num) (hjn i)
    have h3 : |(((x i + v) κ).val : ℤ) - ((x i' + v) κ).val| < 8 ^ j i := by
      have h4 := abs_sub_lt_of_div_eq (pow_pos (by norm_num) (j i)) heq.symm
      exact_mod_cast h4
    exact absurd (h1.trans_lt (h3.trans_le h2)) (lt_irrefl _)
  · intro i hi
    obtain ⟨l, hl⟩ : ∃ l, j i = l + 1 := ⟨j i - 1, by omega⟩
    have hcen : Central l (coords (x i + v)) := central_of_topLevel ((hj i).symm.trans hl)
    have hln : l + 1 ≤ n i := hl.symm.trans_le (hjn i)
    have hdl : ∀ μ, 8 ^ (l + 1) ∣ N μ := fun μ ↦
      (pow_dvd_pow 8 (hln.trans (hn i))).trans (hd μ)
    rw [hl]
    refine harr i l hln _ fun κ ↦ ?_
    rw [foldCell_val (pow_pos (by norm_num) _) hdl]
    exact foldN_central (hcen κ)
  · calc ∏ i, W (j i) ≤ ∏ i, A ^ depth (n i) (coords (x i + v)) * W (n i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hW _).le) fun i _ ↦ by
            rw [hj]
            exact weight_topLevel_le (zero_le_one.trans hA) hWA _ _
      _ = A ^ (∑ i, depth (n i) (coords (x i + v))) * ∏ i, W (n i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ A ^ (3 * Fintype.card ι) * ∏ i, W (n i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hv)
            (Finset.prod_nonneg fun i _ ↦ (hW _).le)

end Torus

/-! ## 4. The rungs in physical units -/

section Physical

/-- On an axis on which two points of the ball of a quarter of the side of the torus are at least
    `2 q a` apart, every number whose class is the difference of their cells has the size at least
    `q`. -/
theorem le_abs_of_cast_eq {L q : ℕ} {a t t' : ℝ} (ha : 0 < a) (hq : 1 ≤ q)
    (ht : |t| ≤ L * a / 4) (ht' : |t'| ≤ L * a / 4) (h : 2 * q * a ≤ |t - t'|) {r : ℤ}
    (hr : (r : ZMod L) = ((⌊t / a⌋ : ℤ) : ZMod L) - ((⌊t' / a⌋ : ℤ) : ZMod L)) :
    (q : ℤ) ≤ |r| := by
  obtain ⟨u, hu⟩ : ∃ u, u = t / a := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = t' / a := ⟨_, rfl⟩
  have b1 : |u| ≤ L / 4 := by
    rw [hu, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  have b2 : |u'| ≤ L / 4 := by
    rw [hu', abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  have b3 : 2 * (q : ℝ) ≤ |u - u'| := by
    rw [hu, hu', ← sub_div, abs_div, abs_of_pos ha, le_div_iff₀ ha]
    exact h
  have b4 : |u - u'| ≤ L / 2 := (abs_sub u u').trans (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← hu, ← hu'] at hr
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊u⌋ - ⌊u'⌋ := ⟨_, rfl⟩
  have hzr : (z : ℝ) = (⌊u⌋ : ℝ) - ⌊u'⌋ := by
    rw [hz]
    push_cast
    ring
  have hf : |(z : ℝ) - (u - u')| ≤ 1 := by
    have h1 := Int.floor_le u
    have h2 := Int.lt_floor_add_one u
    have h3 := Int.floor_le u'
    have h4 := Int.lt_floor_add_one u'
    rw [hzr]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have c1 : |(z : ℝ)| ≤ |u - u'| + 1 := by
    have e : (z : ℝ) = (u - u') + (z - (u - u')) := by ring
    calc |(z : ℝ)| = |(u - u') + ((z : ℝ) - (u - u'))| := congrArg abs e
      _ ≤ |u - u'| + |(z : ℝ) - (u - u')| := abs_add_le _ _
      _ ≤ |u - u'| + 1 := by linarith
  have c2 : |u - u'| ≤ |(z : ℝ)| + 1 := by
    have e : u - u' = (z : ℝ) - (z - (u - u')) := by ring
    calc |u - u'| = |(z : ℝ) - ((z : ℝ) - (u - u'))| := congrArg abs e
      _ ≤ |(z : ℝ)| + |(z : ℝ) - (u - u')| := abs_sub _ _
      _ ≤ |(z : ℝ)| + 1 := by linarith
  have hdvd : (L : ℤ) ∣ z - r := (ZMod.intCast_eq_intCast_iff_dvd_sub r z L).mp (by
    rw [hr, hz, Int.cast_sub])
  obtain ⟨c, hc⟩ := hdvd
  have hcr : (z : ℝ) - r = L * c := by exact_mod_cast hc
  have key : (q : ℝ) ≤ |(r : ℝ)| := by
    by_cases hc0 : c = 0
    · have e : (r : ℝ) = z := by
        rw [hc0, Int.cast_zero, mul_zero] at hcr
        linarith
      rw [e]
      linarith
    · have h1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
      have h2 : (L : ℝ) ≤ |(z : ℝ) - r| := by
        rw [hcr, abs_mul, abs_of_nonneg (Nat.cast_nonneg L)]
        exact le_mul_of_one_le_right (Nat.cast_nonneg L) h1
      have h3 := h2.trans (abs_sub (z : ℝ) r)
      linarith
  exact_mod_cast key

/-- The side of the torus of a rung is divisible by twice the largest power of eight that divides
    `2 ^ (K m + m)`. -/
theorem two_mul_pow_dvd_side (M₁ : ℕ) (K : ℕ → ℕ) (m : ℕ) :
    2 * 8 ^ ((K m + m) / 3) ∣ twoLoopTorusSide M₁ K m := by
  have h1 : 8 ^ ((K m + m) / 3) = 2 ^ (3 * ((K m + m) / 3)) := by
    rw [pow_mul]
    norm_num
  have h2 : 2 ^ (3 * ((K m + m) / 3)) ∣ 2 ^ (K m + m) := pow_dvd_pow 2 (Nat.mul_div_le _ 3)
  unfold twoLoopTorusSide dyadicConfBase
  rw [h1]
  refine Nat.mul_dvd_mul_left 2 (h2.trans ⟨M₁, ?_⟩)
  rw [pow_add]
  ring

/-- The sides of the tiles with a physical length at most `δ₀` divide the side of the torus as soon
    as the physical side of the torus is large. -/
theorem level_le {ℓ δ₀ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {m : ℕ}
    (h : δ₀ * M₁ ≤ 2 ^ K m * ℓ) {n : ℕ} (hn : (8 : ℝ) ^ n * twoLoopSpacing ℓ M₁ m ≤ δ₀) :
    n ≤ (K m + m) / 3 := by
  by_contra hcon
  have hM : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hprop := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have ha := hprop.1 m
  have hlt : K m + m < 3 * n := by omega
  have h1 : (2 : ℝ) ^ (K m + m) < 8 ^ n := by
    have e : (8 : ℝ) ^ n = 2 ^ (3 * n) := by
      rw [pow_mul]
      norm_num
    rw [e]
    exact pow_lt_pow_right₀ (by norm_num) hlt
  have e2 : (2 : ℝ) ^ m * M₁ * twoLoopSpacing ℓ M₁ m = ℓ := by
    have h2 := hprop.2.1 m
    unfold dyadicConfBase at h2
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  have h3 : 2 ^ K m * ℓ < 8 ^ n * twoLoopSpacing ℓ M₁ m * M₁ :=
    calc 2 ^ K m * ℓ = 2 ^ K m * (2 ^ m * M₁ * twoLoopSpacing ℓ M₁ m) := by rw [e2]
      _ = 2 ^ (K m + m) * (twoLoopSpacing ℓ M₁ m * M₁) := by
          rw [pow_add]
          ring
      _ < 8 ^ n * (twoLoopSpacing ℓ M₁ m * M₁) := mul_lt_mul_of_pos_right h1 (mul_pos ha hM)
      _ = 8 ^ n * twoLoopSpacing ℓ M₁ m * M₁ := by ring
  have h4 := mul_le_mul_of_nonneg_right hn hM.le
  linarith

/-- A field that reads its cell reads it after a constant is subtracted and it is rescaled. -/
theorem readsCell_rescaled {G : Type*} {N : Fin 4 → ℕ} {O : Site4D N → (Link4D N → G) → ℝ}
    (hO : ReadsCell O) (c κ' : ℝ) : ReadsCell (aff c κ' O) := fun x U V h ↦ by
  change c * (O x U - κ') = c * (O x V - κ')
  rw [hO x U V h]

/-- A channel with the sign `1` on every axis stays one when a constant is subtracted from it and
    it is rescaled. -/
theorem isCellChannel_rescaled {G : Type*} [Group G] [MeasurableSpace G] {N : Fin 4 → ℕ}
    {O : Site4D N → (Link4D N → G) → ℝ} (hO : IsCellChannel (fun _ ↦ 1) O) (c κ' : ℝ) :
    IsCellChannel (fun _ ↦ 1) (aff c κ' O) where
  sign_mul_self _ := one_mul 1
  shift x v U := by
    change c * (O (x + v) (shiftConfig v U) - κ') = c * (O x U - κ')
    rw [hO.shift]
  refl μ x U := by
    change c * (O (cellReflAxis μ x) (reflLinkConfigAxis μ U) - κ') = 1 * (c * (O x U - κ'))
    rw [show O (cellReflAxis μ x) (reflLinkConfigAxis μ U) = O x U from
      (hO.refl μ x U).trans (one_mul _), one_mul]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

theorem readsCell_rungField (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (m : ℕ) : ReadsCell (rungField F ℓ M₁ K β m) :=
  readsCell_rescaled (readsCell_plaqCubeCellField F.wilsonPlaq) _ _

theorem isCellChannel_rungField (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (m : ℕ) :
    IsCellChannel (fun _ ↦ 1) (rungField F ℓ M₁ K β m) :=
  isCellChannel_rescaled
    (isCellChannel_plaqCubeCellField (charPlaq_conj G F.rep) (charPlaq_inv G F.rep)) _ _

/-- **ONE PERIODIC ARRANGEMENT PER SCALE**: eventually in the rung, at every side `L = 8 ^ (l + 1)`
    of the tiles whose physical length `L a` is at most `δ₀`, and at every cell `p` of the base tile
    whose distance from the walls of the tile is at least an eighth of the side, the mean of the
    product of the rescaled cube field over the copies of `p`, one in each tile of the torus, has
    the size at most `C (L a)⁻⁴` to the power of the number of the tiles. -/
def PeriodicArrangementBound (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β : ℕ → ℝ) (C δ₀ : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, (8 : ℝ) ^ (l + 1) * twoLoopSpacing ℓ M₁ m ≤ δ₀ →
    ∀ p : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      (∀ κ, 8 ^ l ≤ (p κ).val ∧ (p κ).val < 7 * 8 ^ l) →
      ArrangementBound F.wilsonPlaq (β m)
        (faithfulRescaledCubeField F (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁) m) (β m)
          (cube4 (twoLoopTorusSide M₁ K m))) (8 ^ (l + 1)) p
        (C * ((8 : ℝ) ^ (l + 1) * twoLoopSpacing ℓ M₁ m)⁻¹ ^ 4)

/-- **THE PRODUCT BOUND OF THE CORRELATORS AT EVERY NUMBER OF POINTS AND EVERY CONFIGURATION, FROM
    ONE PERIODIC ARRANGEMENT PER SCALE.** On tori whose physical side tends to infinity: the bound
    of the periodic arrangements by `C (L a)⁻⁴` per tile, at the sides `L` of a physical length at
    most `δ₀`, gives `CorrelatorProductBound` with the constant
    `8 ^ 16 (C + 2 / c_R) (16 + δ₀⁻⁴)`. -/
theorem correlatorProductBound_of_periodicArrangements (F : FaithfulGaugeCarrier G d) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) {β : ℕ → ℝ}
    {C δ₀ : ℝ} (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) (h : PeriodicArrangementBound F ℓ M₁ K β C δ₀) :
    CorrelatorProductBound F ℓ M₁ K β
      (8 ^ 16 * (C + 2 * F.c_R⁻¹) * (16 + δ₀⁻¹ ^ 4)) := by
  intro k hk δ hδ
  have hprop := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have hir := twoLoopTorusSide_physical_ir hℓ (NeZero.pos M₁) hK
  have hcR := F.hc_R_pos
  have hC' : 0 < C + 2 * F.c_R⁻¹ := add_pos_of_nonneg_of_pos hC (by positivity)
  have hρ : 0 < min (δ / 4) δ₀ := lt_min (by linarith) hδ₀
  filter_upwards [h, hprop.2.2.2.eventually (eventually_le_nhds hρ),
    hir.2.eventually (eventually_ge_atTop (2 * (δ₀ * M₁)))] with m hm h1 h2 y hy hyb
  obtain ⟨a, haeq⟩ : ∃ a, a = twoLoopSpacing ℓ M₁ m := ⟨_, rfl⟩
  have ha : 0 < a := by
    rw [haeq]
    exact hprop.1 m
  rw [hir.1 m] at h2
  have h2' : δ₀ * M₁ ≤ 2 ^ K m * ℓ := by linarith
  -- the nearest other point of each point
  have hnear : ∀ i : Fin k, ∃ c, c ≠ i ∧ ∀ j, j ≠ i → ‖y i - y c‖ ≤ ‖y i - y j‖ := fun i ↦ by
    have hne : (Finset.univ.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image _ (fun j ↦ ‖y i - y j‖) hne
    exact ⟨c, Finset.ne_of_mem_erase hc, fun j hj ↦
      hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩
  choose c hci hcmin using hnear
  obtain ⟨R, hR⟩ : ∃ R : Fin k → ℝ, ∀ i, R i = ‖y i - y (c i)‖ := ⟨fun i ↦ ‖y i - y (c i)‖,
    fun _ ↦ rfl⟩
  have hRδ : ∀ i, δ / 2 ≤ R i := fun i ↦ by
    rw [hR]
    exact half_le_norm hδ (hy i (c i) (hci i).symm)
  have hR0 : ∀ i, 0 < R i := fun i ↦ (half_pos hδ).trans_le (hRδ i)
  obtain ⟨ρ, hρi⟩ : ∃ ρ : Fin k → ℝ, ∀ i, ρ i = min (R i / 2) δ₀ := ⟨fun i ↦ min (R i / 2) δ₀,
    fun _ ↦ rfl⟩
  have hρ0 : ∀ i, 0 < ρ i := fun i ↦ by
    rw [hρi]
    exact lt_min (half_pos (hR0 i)) hδ₀
  have haρ : ∀ i, a ≤ ρ i := fun i ↦ by
    rw [hρi, haeq]
    exact h1.trans (min_le_min (by linarith [hRδ i]) le_rfl)
  -- the level of each point
  have hlev : ∀ i, ∃ n : ℕ, (8 : ℝ) ^ n * a ≤ ρ i ∧ ρ i < 8 ^ (n + 1) * a := fun i ↦ by
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div ha).mpr (haρ i))
      (by norm_num : (1 : ℝ) < 8)
    exact ⟨n, (le_div_iff₀ ha).mp hn1, (div_lt_iff₀ ha).mp hn2⟩
  choose n hn1 hn2 using hlev
  have hnδ : ∀ i, (8 : ℝ) ^ n i * a ≤ δ₀ := fun i ↦ (hn1 i).trans (by
    rw [hρi]
    exact min_le_right _ _)
  have hnR : ∀ i, (8 : ℝ) ^ n i * a ≤ R i / 2 := fun i ↦ (hn1 i).trans (by
    rw [hρi]
    exact min_le_left _ _)
  -- the weights
  obtain ⟨W, hWl⟩ : ∃ W : ℕ → ℝ, ∀ l, W l = (C + 2 * F.c_R⁻¹) * ((8 : ℝ) ^ l * a)⁻¹ ^ 4 :=
    ⟨fun l ↦ (C + 2 * F.c_R⁻¹) * ((8 : ℝ) ^ l * a)⁻¹ ^ 4, fun _ ↦ rfl⟩
  have hu : ∀ l : ℕ, 0 < ((8 : ℝ) ^ l * a)⁻¹ := fun l ↦ by positivity
  have hW0 : ∀ l, 0 < W l := fun l ↦ by
    rw [hWl]
    exact mul_pos hC' (pow_pos (hu l) 4)
  have hWA : ∀ l, W l ≤ 8 ^ 4 * W (l + 1) := fun l ↦ by
    have e : ((8 : ℝ) ^ (l + 1) * a)⁻¹ = 8⁻¹ * ((8 : ℝ) ^ l * a)⁻¹ := by
      rw [← mul_inv, pow_succ', mul_assoc]
    rw [hWl, hWl, e]
    exact le_of_eq (by ring)
  have hyb' : y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * a / 4) := by
    rw [haeq]
    exact hyb
  have hside : ∀ i κ, |y i κ| ≤ (twoLoopTorusSide M₁ K m : ℝ) * a / 4 := fun i κ ↦ by
    have h3 : (y i κ) ^ 2 ≤ euclidNormSq4 (y i) :=
      Finset.single_le_sum (f := fun ν : Fin 4 ↦ (y i ν) ^ 2) (fun ν _ ↦ sq_nonneg _)
        (Finset.mem_univ κ)
    exact abs_le_of_sq_le_sq (h3.trans (hyb' i)) (by positivity)
  have key := abs_ymExpect4D_prod_le_of_scales
    (N := cube4 (twoLoopTorusSide M₁ K m)) (J := (K m + m) / 3)
    (fun _ ↦ two_mul_pow_dvd_side M₁ K m) (s := F.wilsonPlaq) (continuous_charPlaq G F.rep)
    (charPlaq_conj G F.rep) (charPlaq_inv G F.rep) (β m) (isCellChannel_rungField F ℓ M₁ K β m)
    (continuous_rungField F ℓ M₁ K β m) (readsCell_rungField F ℓ M₁ K β m) (W := W)
    (A := 8 ^ 4) (by norm_num) hW0 hWA (fun x U ↦ by
      refine (abs_rungField_le F ℓ M₁ K β m x U).trans ?_
      unfold canonicalCubeScale
      rw [hWl, pow_zero, one_mul, ← haeq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC)
        (pow_nonneg (inv_nonneg.mpr ha.le) 4))
    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m)) (cellIdx (twoLoopSpacing ℓ M₁ m) k y i))
    (n := n) (fun i ↦ level_le hℓ h2' (by
      rw [← haeq]
      exact hnδ i))
    (fun i l hl p hp ↦ by
      have h3 : (8 : ℝ) ^ (l + 1) * twoLoopSpacing ℓ M₁ m ≤ δ₀ := by
        rw [← haeq]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) ha.le).trans
          (hnδ i)
      refine (hm l h3 p hp).mono ?_ ?_
      · rw [← haeq]
        exact mul_nonneg hC (pow_nonneg (hu _).le 4)
      · rw [hWl, ← haeq]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (pow_nonneg (hu _).le 4))
    (fun i i' hne ↦ by
      have h3 : 2 * (8 : ℝ) ^ n i * a ≤ ‖y i - y i'‖ := by
        have h4 := hcmin i i' hne
        rw [← hR] at h4
        linarith [hnR i]
      have h5 : 0 < 2 * (8 : ℝ) ^ n i * a := by positivity
      obtain ⟨κ, hκ⟩ : ∃ κ, 2 * (8 : ℝ) ^ n i * a ≤ |y i κ - y i' κ| := by
        by_contra hcon
        refine absurd h3 (not_le.mpr ((pi_norm_lt_iff h5).mpr fun κ ↦ ?_))
        exact not_le.mp fun h6 ↦ hcon ⟨κ, h6⟩
      refine ⟨κ, fun r hr ↦ ?_⟩
      have h7 := le_abs_of_cast_eq (L := twoLoopTorusSide M₁ K m) (q := 8 ^ n i) ha
        (Nat.one_le_pow _ _ (by norm_num)) (hside i κ) (hside i' κ) (by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact hκ) (r := r) (by
          rw [haeq]
          exact hr)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h7)
  rw [Fintype.card_fin] at key
  change |ymExpect4D G F.wilsonPlaq (β m) (cube4 (twoLoopTorusSide M₁ K m)) fun U ↦
    ∏ i, rungField F ℓ M₁ K β m (idxSite (cube4 (twoLoopTorusSide M₁ K m))
      (cellIdx (twoLoopSpacing ℓ M₁ m) k y i)) U| ≤ _
  refine key.trans ?_
  -- the weight of a point against the sum over the other points
  have hWi : ∀ i, W (n i) ≤ (C + 2 * F.c_R⁻¹) * 8 ^ 4 * (16 + δ₀⁻¹ ^ 4) *
      (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ))) := fun i ↦ by
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)) := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hRS : (R i)⁻¹ ^ 4 ≤ S := by
      have e : (R i)⁻¹ ^ 4 = ‖y i - y (c i)‖ ^ (-(4 : ℝ)) := by
        have h4 : (R i) ^ (4 : ℝ) = (R i) ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast (R i) 4
        rw [← hR, Real.rpow_neg (hR0 i).le, h4, inv_pow]
      rw [e, hS]
      exact Finset.single_le_sum (f := fun j ↦ ‖y i - y j‖ ^ (-(4 : ℝ)))
        (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.mem_erase.mpr ⟨hci i, Finset.mem_univ _⟩)
    have h3 : ((8 : ℝ) ^ n i * a)⁻¹ ≤ 8 * (ρ i)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (hρ0 i), one_mul]
      calc ρ i ≤ 8 ^ (n i + 1) * a := (hn2 i).le
        _ = 8 * (8 ^ n i * a) := by
          rw [pow_succ]
          ring
    have hinv : (ρ i)⁻¹ ^ 4 ≤ 16 * S + δ₀⁻¹ ^ 4 := by
      have hδ4 : 0 ≤ δ₀⁻¹ ^ 4 := by positivity
      rcases min_choice (R i / 2) δ₀ with h4 | h4
      · rw [hρi, h4]
        have e : (R i / 2)⁻¹ ^ 4 = 16 * (R i)⁻¹ ^ 4 := by
          rw [inv_div, div_eq_mul_inv]
          ring
        rw [e]
        linarith
      · rw [hρi, h4]
        linarith
    have h5 : ((8 : ℝ) ^ n i * a)⁻¹ ^ 4 ≤ 8 ^ 4 * (16 * S + δ₀⁻¹ ^ 4) :=
      calc ((8 : ℝ) ^ n i * a)⁻¹ ^ 4 ≤ (8 * (ρ i)⁻¹) ^ 4 := pow_le_pow_left₀ (hu _).le h3 4
        _ = 8 ^ 4 * (ρ i)⁻¹ ^ 4 := mul_pow _ _ _
        _ ≤ 8 ^ 4 * (16 * S + δ₀⁻¹ ^ 4) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    have h6 : 16 * S + δ₀⁻¹ ^ 4 ≤ (16 + δ₀⁻¹ ^ 4) * (1 + S) := by
      have hδ4 : 0 ≤ δ₀⁻¹ ^ 4 := by positivity
      nlinarith [mul_nonneg hδ4 hS0]
    rw [← hS, hWl]
    calc (C + 2 * F.c_R⁻¹) * ((8 : ℝ) ^ n i * a)⁻¹ ^ 4
        ≤ (C + 2 * F.c_R⁻¹) * (8 ^ 4 * ((16 + δ₀⁻¹ ^ 4) * (1 + S))) :=
          mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h6 (by norm_num))) hC'.le
      _ = (C + 2 * F.c_R⁻¹) * 8 ^ 4 * (16 + δ₀⁻¹ ^ 4) * (1 + S) := by ring
  calc ((8 : ℝ) ^ 4) ^ (3 * k) * ∏ i, W (n i)
      ≤ ((8 : ℝ) ^ 4) ^ (3 * k) * ∏ i : Fin k, ((C + 2 * F.c_R⁻¹) * 8 ^ 4 * (16 + δ₀⁻¹ ^ 4) *
          (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun i _ ↦ (hW0 _).le) fun i _ ↦ hWi i) (by positivity)
    _ = (8 ^ 16 * (C + 2 * F.c_R⁻¹) * (16 + δ₀⁻¹ ^ 4)) ^ k *
          ∏ i, (1 + ∑ j ∈ Finset.univ.erase i, ‖y i - y j‖ ^ (-(4 : ℝ))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          pow_mul, ← mul_assoc, ← mul_pow]
        congr 2
        ring

end Physical

/-! ## 5. The second premise and the end theorem with one periodic arrangement per scale -/

section EndTheorem

open scoped InnerProductSpace
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.SignedWilsonIntervals4D (ColdSchedule)
open Aperanton.UVShortDistanceAFAndAnnulus4D (cAFCube)
open Aperanton.SimpleLieSharpRateAndE8Group4D (simpleLieDim)
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.TowerStatementWithGrowthAtABaseExponent4D
open Aperanton.EndTheoremsAtTheTowerStatementWithGrowthAtABaseExponent4D

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SECOND PREMISE WITH ONE PERIODIC ARRANGEMENT PER SCALE**, in three statements: the bound
    of the periodic arrangements of one place per tile at every scale up to a physical length, the
    law of the two-point functions near the axis of the time, and a four-point cumulant that stays
    away from zero. -/
def CoverArrangementsLayer2AHyp {d : ℕ} (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) (ℓ : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ) : Prop :=
  (∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ PeriodicArrangementBound F ℓ M₁ K β C δ₀) ∧
  TwoPointAxisLaw F ℓ M₁ K β (cAFCube d F.c_R (simpleLieDim L)) ∧
  ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧ ∀ᶠ m : ℕ in atTop, δ4 ≤ ‖ursellCumulant4
    (faithfulRescaledCubeFam F (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ M₁) β
      (canonicalCubeScale F.c_R (twoLoopSpacing ℓ M₁)) m) T₀‖

/-- The second premise on the correlators from one periodic arrangement per scale. -/
theorem coverCorrelators_of_arrangements {d : ℕ} (L : IsCompactConnectedSimpleLieGroup G)
    (F : FaithfulGaugeCarrier G d) {ℓ : ℝ} (hℓ : 0 < ℓ) {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ}
    (hK : Tendsto K atTop atTop) {β : ℕ → ℝ} (h : CoverArrangementsLayer2AHyp L F ℓ M₁ K β) :
    CoverCorrelatorsLayer2AHyp L F ℓ M₁ K β := by
  obtain ⟨⟨C, δ₀, hC, hδ₀, hA⟩, hlat, hU⟩ := h
  have hc := F.hc_R_pos
  exact ⟨⟨_, by positivity, correlatorProductBound_of_periodicArrangements F hℓ hK hC hδ₀ hA⟩,
    hlat, hU⟩

/-- **THE END THEOREM WITH ONE PERIODIC ARRANGEMENT PER SCALE.** For a simply connected compact
    simple group with a faithful carrier: from one cold schedule; the bound of the periodic
    arrangements of the rescaled cube field with one place per tile, at every scale up to a physical
    length, the law of the two-point functions near the axis of the time and one four-point cumulant
    that stays away from zero; and the tower statement with growing curvature multipliers at a base
    exponent: the three structures exist. -/
theorem complete_of_cold_schedule_and_arrangements_base [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M : ℕ} [NeZero M] {b : ℝ} {e : ℕ → ℝ}
    (hcs : ColdSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) M b e)
    (K : ℕ → ℕ) (hK : ∀ m : ℕ, m ≤ K m)
    (h2A : CoverArrangementsLayer2AHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M K
      (faithfulTwoLoopBetaSchedule (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) b e))
    (hfb : FreeBaseTowerClassWithGrowthAtBaseAtScheduleLimitHyp L
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) ℓ_conf M b e K) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G
      (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)) :=
  complete_of_cold_schedule_and_correlators_base L hfaith hℓ hcs K hK
    (coverCorrelators_of_arrangements L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ
      (tendsto_atTop_mono hK tendsto_id) h2A) hfb

end EndTheorem

end

end Aperanton.ProductBoundFromPeriodicArrangements4D
