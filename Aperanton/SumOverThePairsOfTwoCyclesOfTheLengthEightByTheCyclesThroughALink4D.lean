/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CeilingsOfTheEntriesOfThePairsWithACycleOfTheLengthEight4D

/-!
# The sum over the pairs of two cycles of the length eight, by the cycles through a link

## What it binds
`m2O`, `m2O_le`, `tN8`, `tN8_ge`, `entry_le_triv_gen`, `entry_le_walk_gen` of the ceilings with
a cycle of the length eight; `descsO`, `shapesO`, `good_of_mem_descsO`, `valid_of_mem_descsO`,
`shape_of_mem_descsO`, `code_decomp` of the cycles of the length eight; `lsum`, `sumAcc`,
`shiftD`, `Valid`, `sc`, `codesD_shiftD`, `mem_map_sc`, `ofShapes_shift_perm` of the sum over
the pairs of the lengths four and six (root 2053); `wSel`, `kOff`, `entry`, `qTot`,
`two_level_sq_le` of the ceilings of the pairs of the lengths four and six (root 2047); `maskD`,
`tcodesD` of root 2045; `maskOf`, `testBit_maskOf` of the walks by moves.

## The statement it supplies
For SU(2) at Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`, `t` the
level of the spin one half and `q = qTot β`:

    ∑_{d, d′ ∈ descsO}  t^{8} t^{8} · entry β (walkD d) (walkD d′)   ≤   N / 10⁴⁴ · q⁴,
    N = 7159416507955065637741686909440371826688

(`oo_sum_le`; `N / 10⁴⁴` is `7.1594… · 10⁻⁵`), the sums over the list `descsO` of the 39360
cycles of the length eight. The product of the two second-moment ceilings over all the pairs is
`3.5058 · 10⁻⁴`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: this is the block of two cycles of the length eight in the sum
over the pairs of the index set in `centred_le_of_expansion_posType` (root 2026).

## What it proves
* `entry_le_wSel`: the entry of two descriptors with the truth value, with the first peeled, is
  at most the walk rule at the number of the free links of the first that the second does not
  hold, times a ceiling of the second moment of the second.
* `pairT_le`: for two cycles of the length eight the weighted entry is at most `pairT`: the walk
  rule at all the free links of the first when the second holds none of them, the product of
  the two ceilings otherwise.
* `incO_shift`, `incO_base`, `incO_le`: the number `incO c` of the cycles of the length eight
  through the link of the code `c` does not change under the shifts, and it is 1640 at the three
  links of the origin (the kernel counts), so it is at most 1640 at every link.
* `hit_le`, `hit_le_const`: the cycles that hold a free link of a cycle `d` are at most the sum
  over its free links of `incO`, at most `1640` times the number of its free links.
* `row_le`, `sum_ooRow_eq`, `oo_nat_le`: the sum of `pairT` over the pairs is at most `N`.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.OctagonPairsSum4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D
open Aperanton.PairSumFourSix4D
open Aperanton.CyclesEightOnTheTorus4D
open Aperanton.PairCeilingsEight4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulOP8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. Sums over lists -/

theorem lsum_nil {α : Type} (f : α → ℕ) : lsum f [] = 0 := by
  have h : lsum f [] = ([] : List α).length * 0 :=
    lsum_const fun a ha ↦ absurd ha List.not_mem_nil
  rw [h, List.length_nil, Nat.zero_mul]

theorem lsum_cons {α : Type} (f : α → ℕ) (a : α) (l : List α) :
    lsum f (a :: l) = f a + lsum f l := by
  have h1 : lsum f [a] = [a].length * f a :=
    lsum_const fun b hb ↦ by rw [List.mem_singleton.mp hb]
  have h2 : lsum f ([a] ++ l) = lsum f [a] + lsum f l := lsum_append f [a] l
  rw [h1, List.length_singleton, Nat.one_mul] at h2
  exact h2

theorem lsum_mono {α : Type} {f g : α → ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → lsum f l ≤ lsum g l
  | [], _ => by rw [lsum_nil, lsum_nil]
  | a :: l, h => by
      have ih := lsum_mono (l := l) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      rw [lsum_cons, lsum_cons]
      exact Nat.add_le_add ha ih

theorem lsum_le_length_mul {α : Type} {f : α → ℕ} {B : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ B) → lsum f l ≤ l.length * B
  | [], _ => by
      rw [lsum_nil]
      exact Nat.zero_le _
  | a :: l, h => by
      have ih := lsum_le_length_mul (l := l) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      rw [lsum_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add ih ha

/-- The members of a list that fail a test and the members that pass it are all its members. -/
theorem countP_not_add_lsum {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP (fun a ↦ !p a) + lsum (fun a ↦ if p a then 1 else 0) l = l.length
  | [] => by
      rw [lsum_nil]
      rfl
  | a :: l => by
      have ih := countP_not_add_lsum p l
      rw [lsum_cons, List.countP_cons, List.length_cons]
      cases hp : p a
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        omega

/-- A sum of products with one of two factors by a test. -/
theorem lsum_ite_mul_le {α : Type} (p : α → Prop) [DecidablePred p] (a b M : ℕ) (w : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, w x ≤ M) →
      lsum (fun x ↦ (if p x then a else b) * w x) l ≤
        a * lsum w l + b * M * lsum (fun x ↦ if p x then 0 else 1) l
  | [], _ => by
      rw [lsum_nil, lsum_nil, lsum_nil]
      exact Nat.zero_le _
  | x :: l, h => by
      have ih := lsum_ite_mul_le p a b M w l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
      have hx := h x (List.mem_cons.mpr (Or.inl rfl))
      rw [lsum_cons, lsum_cons, lsum_cons]
      by_cases hp : p x
      · simp only [hp, ↓reduceIte]
        refine (Nat.add_le_add_left ih (a * w x)).trans (le_of_eq ?_)
        ring
      · simp only [hp, ↓reduceIte]
        refine (Nat.add_le_add (Nat.mul_le_mul_left b hx) ih).trans ?_
        refine le_trans (Nat.le_add_left _ (a * w x)) (le_of_eq ?_)
        ring

theorem length_tcodesD (d : Desc) : (tcodesD d).length = d.fr.length := by
  unfold tcodesD
  exact List.length_map _

/-! ## Section 2. The entry of two descriptors with the first peeled -/

/-- The walk rule is at most the value with no rule. -/
theorem wSel_le_self {m : ℕ} (hm : 304108153659 ≤ m) (k : ℕ) : wSel k m ≤ m := by
  obtain h0 | h1 | h2 | h3 | h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  · rw [h0]
    exact le_refl m
  · rw [h1]
    exact Nat.min_le_right _ _
  · rw [h2]
    exact hm
  · rw [h3]
    change 83851744250 ≤ m
    omega
  · rw [wSel_ge_four h4]
    omega

/-- **The entry of two descriptors with the truth value, with the first peeled**: the walk rule
at the number of the free links of the first that the second does not hold, from ceilings of
the two second moments. -/
theorem entry_le_wSel {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hg : goodD d = true) (hg' : goodD d' = true) {m m' : ℕ}
    (hm : ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ (m : ℝ) / 10 ^ 12 * qTot β)
    (hm' : ∫ V, χ (walkVal (walkD d') V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ (m' : ℝ) / 10 ^ 12 * qTot β) :
    entry β (walkD d) (walkD d') ≤
      ((wSel (kOff d d') m * m' : ℕ) : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have hm0 : (0 : ℝ) ≤ (m' : ℝ) / 10 ^ 12 := by positivity
  have hw := entry_le_walk_gen hβ1 hβ2 hg hg' hm'
  have ht := entry_le_triv_gen (walkD d) (walkD d') hm hm'
  have hfin : ∀ c : ℝ, entry β (walkD d) (walkD d') ≤
      c * ((m' : ℝ) / 10 ^ 12) * qTot β ^ 4 →
      c ≤ (wSel (kOff d d') m : ℝ) / 10 ^ 12 →
      entry β (walkD d) (walkD d') ≤
        ((wSel (kOff d d') m * m' : ℕ) : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
    intro c h1 h2
    refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hm0)
      hq4)).trans (le_of_eq ?_)
    push_cast
    ring
  obtain h0 | h1 | h2 | h3 | h4 : kOff d d' = 0 ∨ kOff d d' = 1 ∨ kOff d d' = 2 ∨
      kOff d d' = 3 ∨ 4 ≤ kOff d d' := by omega
  · refine hfin _ ht (le_of_eq ?_)
    rw [h0]
    rfl
  · rw [h1] at hw
    rcases le_total (1102920040000 : ℕ) m with hle | hle
    · refine hfin _ hw ?_
      rw [h1]
      have e : wSel 1 m = 1102920040000 := Nat.min_eq_left hle
      rw [e]
      norm_num
    · refine hfin _ ht (le_of_eq ?_)
      rw [h1]
      have e : wSel 1 m = m := Nat.min_eq_right hle
      rw [e]
  · rw [h2] at hw
    refine hfin _ hw ?_
    rw [h2]
    norm_num [wSel]
  · rw [h3] at hw
    refine hfin _ hw ?_
    rw [h3]
    norm_num [wSel]
  · refine hfin _ hw ?_
    rw [wSel_ge_four h4]
    exact (two_level_sq_le h4).trans (le_of_eq (by norm_num))

/-- The ceilings of the second moments of the cycles of the length eight lie between two
numbers. -/
theorem m2O_bounds {d : Desc} (hd : d ∈ descsO) :
    304108153659 ≤ m2O d ∧ m2O d ≤ 1025282178625 := by
  unfold m2O
  rcases (shape_of_mem_descsO hd).2 with h | h | h <;> rw [h] <;>
    exact ⟨by norm_num [m2W8], by norm_num [m2W8]⟩

/-- The ceiling of the weighted entry of two cycles of the length eight, in the units `10⁻⁴⁴`:
the walk rule at all the free links of the first when the second holds none of them, the
product of the two ceilings otherwise. -/
def pairT (d d' : Desc) : ℕ :=
  tN8 16 * ((if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) * m2O d')

/-- **The weighted entry of two cycles of the length eight** is at most `pairT d d′ / 10⁴⁴`
times the fourth power of the total. -/
theorem pairT_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descsO) (hd' : d' ∈ descsO) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length *
        entry β (walkD d) (walkD d') ≤ (pairT d d' : ℝ) / 10 ^ 44 * qTot β ^ 4 := by
  have h0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg (by linarith)
  have hτ : spinLevel 1 β ≤ 161882 / 1000000 := level_one_window_le (by linarith) hβ2
  have hw : spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length ≤
      (tN8 16 : ℝ) / 10 ^ 20 := by
    rw [length_walkD_of_mem_descsO hd, length_walkD_of_mem_descsO hd', ← pow_add]
    exact (pow_le_pow_left₀ h0 hτ _).trans (tN8_ge (Or.inr (Or.inr rfl)))
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have he := entry_le_wSel hβ1 hβ2 (good_of_mem_descsO hd) (good_of_mem_descsO hd')
    (m2O_le hβ1 hβ2 hd) (m2O_le hβ1 hβ2 hd')
  have hsel : wSel (kOff d d') (m2O d) ≤
      (if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) := by
    split_ifs with h
    · exact le_of_eq (by rw [h])
    · exact wSel_le_self (m2O_bounds hd).1 _
  have hnat : wSel (kOff d d') (m2O d) * m2O d' ≤
      (if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) * m2O d' :=
    Nat.mul_le_mul_right _ hsel
  have hcast : ((wSel (kOff d d') (m2O d) * m2O d' : ℕ) : ℝ) ≤
      (((if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) * m2O d' : ℕ) :
        ℝ) := by
    exact_mod_cast hnat
  have he2 : entry β (walkD d) (walkD d') ≤
      (((if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) * m2O d' : ℕ) :
        ℝ) / 10 ^ 24 * qTot β ^ 4 :=
    he.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcast (by positivity)) hq4)
  have he0 : 0 ≤ entry β (walkD d) (walkD d') := by
    unfold entry
    exact sq_nonneg _
  refine (mul_le_mul hw he2 he0 (by positivity)).trans (le_of_eq ?_)
  rw [pairT]
  push_cast
  ring

/-! ## Section 3. The cycles of the length eight through a link -/

/-- The bit of a shifted code in the mask of a shifted descriptor in range. -/
theorem testBit_maskD_shiftD (y : ℕ × ℕ × ℕ) {d : Desc} (hd : Valid d) {c : ℕ}
    (hc : c < 192) :
    (maskD (shiftD y d)).testBit (sc y.1 y.2.1 y.2.2 c) = (maskD d).testBit c := by
  unfold maskD
  rw [codesD_shiftD y hd, testBit_maskOf, testBit_maskOf]
  exact decide_eq_decide.mpr (mem_map_sc hc hd.2.2.2.2.1)

/-- The cycles of the length eight shifted are the same list in another order. -/
theorem descsO_shift_perm (y : ℕ × ℕ × ℕ) : (descsO.map (shiftD y)).Perm descsO :=
  ofShapes_shift_perm y shapesO

/-- The number of the cycles of the length eight through the link of a code. -/
def incO (c : ℕ) : ℕ := lsum (fun d ↦ if (maskD d).testBit c then 1 else 0) descsO

theorem incO_def (c : ℕ) :
    incO c = lsum (fun d ↦ if (maskD d).testBit c then 1 else 0) descsO := rfl

-- the number is read through `incO_def` from here on
attribute [irreducible] incO

/-- **The number of the cycles through a link does not change when the link is shifted.** -/
theorem incO_shift (y : ℕ × ℕ × ℕ) {c : ℕ} (hc : c < 192) :
    incO (sc y.1 y.2.1 y.2.2 c) = incO c :=
  calc incO (sc y.1 y.2.1 y.2.2 c)
      = lsum (fun d ↦ if (maskD d).testBit (sc y.1 y.2.1 y.2.2 c) then 1 else 0) descsO :=
        incO_def _
    _ = lsum (fun d ↦ if (maskD d).testBit (sc y.1 y.2.1 y.2.2 c) then 1 else 0)
          (descsO.map (shiftD y)) := (lsum_perm _ (descsO_shift_perm y)).symm
    _ = lsum (fun d ↦ if (maskD (shiftD y d)).testBit (sc y.1 y.2.1 y.2.2 c) then 1 else 0)
          descsO := lsum_map _ _ _
    _ = lsum (fun d ↦ if (maskD d).testBit c then 1 else 0) descsO := lsum_congr fun d hd ↦ by
        rw [testBit_maskD_shiftD y (valid_of_mem_descsO hd) hc]
    _ = incO c := (incO_def c).symm

set_option maxHeartbeats 4000000 in
-- the kernel counts the cycles of the length eight through the three links at the origin
theorem incO_base : incO 0 = 1640 ∧ incO 1 = 1640 ∧ incO 2 = 1640 := by
  have h : sumAcc (fun d ↦ if (maskD d).testBit 0 then 1 else 0) descsO 0 = 1640 ∧
      sumAcc (fun d ↦ if (maskD d).testBit 1 then 1 else 0) descsO 0 = 1640 ∧
      sumAcc (fun d ↦ if (maskD d).testBit 2 then 1 else 0) descsO 0 = 1640 := by
    decide +kernel
  simp only [sumAcc_eq, Nat.zero_add] at h
  rw [incO_def, incO_def, incO_def]
  exact h

/-- **At most 1640 cycles of the length eight pass through a link.** -/
theorem incO_le {c : ℕ} (hc : c < 192) : incO c ≤ 1640 := by
  obtain ⟨a0, a1, a2, r, h0, h1, h2, hr, rfl⟩ := code_decomp c hc
  have e : sc a0 a1 a2 r = 3 * (a0 + 4 * a1 + 16 * a2) + r := by
    unfold sc sh
    omega
  have hr' : r < 192 := by omega
  have hs : incO (sc a0 a1 a2 r) = incO r := incO_shift (a0, a1, a2) hr'
  rw [← e, hs]
  obtain ⟨b0, b1, b2⟩ := incO_base
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact le_of_eq b0
  · exact le_of_eq b1
  · exact le_of_eq b2

/-- **The cycles of the length eight that hold a free link of a descriptor** are at most the
sum over its free links of the numbers of the cycles through them. -/
theorem hit_le (d : Desc) :
    lsum (fun d' ↦ if kOff d d' = d.fr.length then 0 else 1) descsO ≤
      lsum (fun c ↦ incO c) (tcodesD d) := by
  have hpt : ∀ d' ∈ descsO, (if kOff d d' = d.fr.length then 0 else 1) ≤
      lsum (fun c ↦ if (maskD d').testBit c then 1 else 0) (tcodesD d) := by
    intro d' _
    have hc := countP_not_add_lsum (fun c ↦ (maskD d').testBit c) (tcodesD d)
    rw [length_tcodesD] at hc
    have hk : kOff d d' = (tcodesD d).countP fun c ↦ !(maskD d').testBit c := rfl
    split_ifs with h
    · exact Nat.zero_le _
    · omega
  have h1 := lsum_mono hpt
  have h2 : lsum (fun d' ↦ lsum (fun c ↦ if (maskD d').testBit c then 1 else 0) (tcodesD d))
      descsO =
      lsum (fun c ↦ lsum (fun d' ↦ if (maskD d').testBit c then 1 else 0) descsO)
        (tcodesD d) :=
    lsum_comm (fun d' c ↦ if (maskD d').testBit c then 1 else 0) (tcodesD d) descsO
  have h3 : lsum (fun c ↦ lsum (fun d' ↦ if (maskD d').testBit c then 1 else 0) descsO)
      (tcodesD d) = lsum (fun c ↦ incO c) (tcodesD d) :=
    lsum_congr fun c _ ↦ (incO_def c).symm
  exact h1.trans (le_of_eq (h2.trans h3))

theorem hit_le_const {d : Desc} (hd : d ∈ descsO) :
    lsum (fun d' ↦ if kOff d d' = d.fr.length then 0 else 1) descsO ≤ d.fr.length * 1640 := by
  have hv := valid_of_mem_descsO hd
  have h := lsum_le_length_mul (f := fun c ↦ incO c) (B := 1640) (l := tcodesD d)
    fun c hc ↦ incO_le (hv.2.2.2.2.2.1 c hc)
  rw [length_tcodesD] at h
  exact (hit_le d).trans h

/-! ## Section 4. The sum over the pairs -/

set_option maxHeartbeats 4000000 in
-- the kernel adds the second-moment ceilings of the 39360 cycles
theorem sum_m2O_eq : lsum m2O descsO = 39701151602121792 := by
  have h : sumAcc m2O descsO 0 = 39701151602121792 := by decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact h

/-- The ceiling of the sum of `pairT` over the second cycle. -/
def ooRow (d : Desc) : ℕ :=
  tN8 16 * (wSel d.fr.length (m2O d) * 39701151602121792 +
    m2O d * 1025282178625 * (d.fr.length * 1640))

theorem row_le {d : Desc} (hd : d ∈ descsO) : lsum (fun d' ↦ pairT d d') descsO ≤ ooRow d := by
  have h1 : lsum (fun d' ↦ pairT d d') descsO = tN8 16 * lsum (fun d' ↦
      (if kOff d d' = d.fr.length then wSel d.fr.length (m2O d) else m2O d) * m2O d')
        descsO := by
    rw [← lsum_mul_left]
    exact lsum_congr fun d' _ ↦ rfl
  have h2 := lsum_ite_mul_le (fun d' ↦ kOff d d' = d.fr.length) (wSel d.fr.length (m2O d))
    (m2O d) 1025282178625 m2O descsO fun d' hd' ↦ (m2O_bounds hd').2
  rw [sum_m2O_eq] at h2
  have h3 := hit_le_const hd
  rw [h1, ooRow]
  refine Nat.mul_le_mul_left _ (h2.trans ?_)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _

set_option maxHeartbeats 4000000 in
-- the kernel adds the ceilings of the rows of the 39360 cycles
theorem sum_ooRow_eq : lsum ooRow descsO =
    7159416507955065637741686909440371826688 := by
  have h : sumAcc ooRow descsO 0 =
      7159416507955065637741686909440371826688 := by decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  exact h

/-- **The sum of the ceilings over the pairs of two cycles of the length eight.** -/
theorem oo_nat_le : lsum (fun d ↦ lsum (fun d' ↦ pairT d d') descsO) descsO ≤
    7159416507955065637741686909440371826688 :=
  (lsum_mono fun _ hd ↦ row_le hd).trans (le_of_eq sum_ooRow_eq)

/-- **The sum over the pairs of two cycles of the length eight.** For SU(2) at Wilson's weight
on the slice of side four with `0.32956 ≤ β ≤ 0.32957`: the sum over the pairs of the 39360
cycles of the weights of the two lengths times the entries is at most `N / 10⁴⁴` times the
fourth power of the total of the slice. -/
theorem oo_sum_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    (descsO.map fun d ↦ (descsO.map fun d' ↦
        spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length *
          entry β (walkD d) (walkD d')).sum).sum ≤
      7159416507955065637741686909440371826688 / 10 ^ 44 * qTot β ^ 4 := by
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have key : ∀ d ∈ descsO,
      (descsO.map fun d' ↦ spinLevel 1 β ^ (walkD d).length *
        spinLevel 1 β ^ (walkD d').length * entry β (walkD d) (walkD d')).sum ≤
        ((lsum (fun d' ↦ pairT d d') descsO : ℕ) : ℝ) * (qTot β ^ 4 / 10 ^ 44) := by
    intro d hd
    refine sum_map_le_lsum _ _ _ descsO fun d' hd' ↦ ?_
    refine (pairT_le hβ1 hβ2 hd hd').trans (le_of_eq ?_)
    ring
  have key2 := sum_map_le_lsum _ _ _ descsO key
  have hn : ((lsum (fun d ↦ lsum (fun d' ↦ pairT d d') descsO) descsO : ℕ) : ℝ) ≤
      ((7159416507955065637741686909440371826688 : ℕ) : ℝ) := by
    exact_mod_cast oo_nat_le
  refine (key2.trans (mul_le_mul_of_nonneg_right hn (div_nonneg hq4 (by positivity)))).trans
    (le_of_eq ?_)
  push_cast
  ring

end

end Aperanton.OctagonPairsSum4D
