/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CeilingsOfTheEntriesOfThePairsOfTheCyclesOfTheLengthsFourAndSix4D

/-!
# The sum over the pairs of the cycles of the lengths four and six, by the translations of the torus

## What it binds
`pairN`, `pair_le`, `entry`, `qTot` of the ceilings of the entries of the pairs; `descs`,
`descsP`, `descsL`, `descsH`, `ofShapes`, `sites64`, `shapesP`, `shapesH`, `codesD`, `tcodesD`,
`maskD`, `fam` of the family of the cycles of the lengths four and six; `linkCodes`, `stepLink`,
`maskOf` of the walks by moves; `mv` of root 2029.

## The statement it supplies
For SU(2) at Wilson's weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`, `t` the
level of the spin one half and `q = qTot β`:

    ∑_{g, g′ ∈ fam}  t^{|g|} t^{|g′|} · entry β g g′   ≤   K / 10⁴⁴ · q⁴,
    K = 82463065558009846608612696096898126963200

(`pair_sum_le`; `K / 10⁴⁴` is `8.2463… · 10⁻⁴`), and the square root of the sum is at most
`0.02872 q²` (`sqrt_pair_sum_le`).

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: this is the sum over the pairs of the index set in
`centred_le_of_expansion_posType` (root 2026), with the family of the cycles of the lengths four
and six as the index set.

## What it proves
* Sums over lists (`lsum` and its rules; `sumAcc`, the same sum with the partial sum brought to
  its value at every member, the form the kernel evaluates). After their rules the sums are
  closed to unfolding, so that no closed term of them is evaluated outside the kernel.
* The shift of the codes: a walk from a shifted site has the shifted codes (`linkCodes_sh`),
  and the shift of the codes is one to one under `192` (`sc_inj`); hence the numbers `sHit`,
  `kOff`, `b1N`, `pairN` of two descriptors do not change when both are shifted
  (`pairN_shiftD`).
* The 64 sites shifted are the 64 sites in another order (`sites64_shift_perm`), so the squares
  and the cycles of the length six shifted are the same list in another order
  (`PH_shift_perm`), and the sum `G r` of `pairN d r` over them does not change when `r` is
  shifted (`G_shiftD`).
* Hence the sum over the 2800 × 2800 pairs is `64` times the sum of `G` over the 43 shapes at
  the origin, plus `32` times that over the three lines at the origin, plus the sum over the
  pairs of lines (`total_eq`); the 46 sums at the representatives and the sum over the pairs of
  lines are evaluated by the kernel on natural numbers (`gs_0` to `gs_42`, `gl_0` to `gl_2`,
  `sLL_eq`).

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairSumFourSix4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.PairCeilingsFourSix4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulPSF (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. Sums over lists -/

/-- The sum of a function with values in the natural numbers over a list. -/
def lsum {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => f a + lsum f l

theorem lsum_append {α : Type} (f : α → ℕ) :
    ∀ l l' : List α, lsum f (l ++ l') = lsum f l + lsum f l'
  | [], l' => by simp only [List.nil_append, lsum, Nat.zero_add]
  | a :: l, l' => by
      have ih := lsum_append f l l'
      simp only [List.cons_append, lsum, ih]
      omega

theorem lsum_congr {α : Type} {f g : α → ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → lsum f l = lsum g l
  | [], _ => rfl
  | a :: l, h => by
      have ih := lsum_congr (l := l) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      simp only [lsum, ih, ha]

theorem lsum_map {α β : Type} (f : β → ℕ) (h : α → β) :
    ∀ l : List α, lsum f (l.map h) = lsum (fun a ↦ f (h a)) l
  | [] => rfl
  | a :: l => by
      have ih := lsum_map f h l
      simp only [List.map_cons, lsum, ih]

theorem lsum_flatMap {α β : Type} (f : β → ℕ) (h : α → List β) :
    ∀ l : List α, lsum f (l.flatMap h) = lsum (fun a ↦ lsum f (h a)) l
  | [] => rfl
  | a :: l => by
      have ih := lsum_flatMap f h l
      simp only [List.flatMap_cons, lsum_append, lsum, ih]

theorem lsum_perm {α : Type} (f : α → ℕ) {l l' : List α} (h : l.Perm l') :
    lsum f l = lsum f l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum, ih]
  | swap a b l =>
      simp only [lsum]
      omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lsum_const {α : Type} {f : α → ℕ} {c : ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a = c) → lsum f l = l.length * c
  | [], _ => by simp only [lsum, List.length_nil, Nat.zero_mul]
  | a :: l, h => by
      have ih := lsum_const (l := l) fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      simp only [lsum, ih, ha, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem lsum_add {α : Type} (f g : α → ℕ) :
    ∀ l : List α, lsum (fun a ↦ f a + g a) l = lsum f l + lsum g l
  | [] => rfl
  | a :: l => by
      have ih := lsum_add f g l
      simp only [lsum, ih]
      omega

theorem lsum_mul_left {α : Type} (c : ℕ) (f : α → ℕ) :
    ∀ l : List α, lsum (fun a ↦ c * f a) l = c * lsum f l
  | [] => rfl
  | a :: l => by
      have ih := lsum_mul_left c f l
      simp only [lsum, ih, Nat.mul_add]

theorem lsum_comm {α β : Type} (f : α → β → ℕ) (l' : List β) :
    ∀ l : List α, lsum (fun a ↦ lsum (fun b ↦ f a b) l') l =
      lsum (fun b ↦ lsum (fun a ↦ f a b) l) l'
  | [] => by
      have h : lsum (fun _ : β ↦ 0) l' = l'.length * 0 := lsum_const fun _ _ ↦ rfl
      simp only [lsum, h, Nat.mul_zero]
  | a :: l => by
      have ih := lsum_comm f l' l
      simp only [lsum, ih, lsum_add]

/-- A sum of real numbers over a list, each at most a natural number times `c`, is at most the
sum of the natural numbers times `c`. -/
theorem sum_map_le_lsum {α : Type} (F : α → ℝ) (N : α → ℕ) (c : ℝ) :
    ∀ l : List α, (∀ a ∈ l, F a ≤ (N a : ℝ) * c) → (l.map F).sum ≤ (lsum N l : ℝ) * c
  | [], _ => by simp [lsum]
  | a :: l, h => by
      have ih := sum_map_le_lsum F N c l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
      have ha := h a (List.mem_cons.mpr (Or.inl rfl))
      rw [List.map_cons, List.sum_cons, lsum, Nat.cast_add, add_mul]
      exact add_le_add ha ih

/-- A number brought to its value before it is handed on. -/
def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by
  cases n <;> rfl

/-- The sum over a list from a first value, the partial sum brought to its value at every
member. -/
def sumAcc {α : Type} (f : α → ℕ) : List α → ℕ → ℕ
  | [], acc => acc
  | a :: l, acc => forceN (acc + f a) (sumAcc f l)

theorem sumAcc_eq {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (acc : ℕ), sumAcc f l acc = acc + lsum f l
  | [], _ => rfl
  | a :: l, acc => by
      rw [sumAcc, forceN_eq, sumAcc_eq f l, lsum]
      omega

-- the rules above are the only way into the two sums from here on: the elaborator would evaluate
-- a closed term of them on the 2800 descriptors
attribute [irreducible] lsum sumAcc

/-! ## Section 2. The shift of the codes of the links -/

/-- A coordinate after a shift by `y` on the circle of four sites. -/
def sh (y c : ℕ) : ℕ := (c + y) % 4

/-- The code of a link after a shift of its site by `y0`, `y1`, `y2`. -/
def sc (y0 y1 y2 c : ℕ) : ℕ :=
  3 * (sh y0 (c / 3 % 4) + 4 * sh y1 (c / 12 % 4) + 16 * sh y2 (c / 48 % 4)) + c % 3

theorem sh_lt (y c : ℕ) : sh y c < 4 := Nat.mod_lt _ (by norm_num)

theorem mv_sh (i j y c : ℕ) : mv i j (sh y c) = sh y (mv i j c) := by
  unfold mv sh
  split_ifs <;> omega

theorem mv_lt (i j : ℕ) {c : ℕ} (h : c < 4) : mv i j c < 4 := by
  unfold mv
  split_ifs <;> omega

theorem code_parts {a0 a1 a2 r : ℕ} (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (hr : r < 3) :
    (3 * (a0 + 4 * a1 + 16 * a2) + r) / 3 % 4 = a0 ∧
      (3 * (a0 + 4 * a1 + 16 * a2) + r) / 12 % 4 = a1 ∧
      (3 * (a0 + 4 * a1 + 16 * a2) + r) / 48 % 4 = a2 ∧
      (3 * (a0 + 4 * a1 + 16 * a2) + r) % 3 = r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The shifted code of the link of the axis `r` at the site of the coordinates `a0`, `a1`,
`a2`. -/
theorem sc_code {a0 a1 a2 r : ℕ} (h0 : a0 < 4) (h1 : a1 < 4) (h2 : a2 < 4) (hr : r < 3)
    (y0 y1 y2 : ℕ) :
    sc y0 y1 y2 (3 * (a0 + 4 * a1 + 16 * a2) + r) =
      3 * (sh y0 a0 + 4 * sh y1 a1 + 16 * sh y2 a2) + r := by
  obtain ⟨e0, e1, e2, e3⟩ := code_parts h0 h1 h2 hr
  unfold sc
  rw [e0, e1, e2, e3]

theorem stepLink_sh {c0 c1 c2 j : ℕ} (h0 : c0 < 4) (h1 : c1 < 4) (h2 : c2 < 4) (hj : j < 6)
    (y0 y1 y2 : ℕ) :
    stepLink (sh y0 c0) (sh y1 c1) (sh y2 c2) j = sc y0 y1 y2 (stepLink c0 c1 c2 j) := by
  have hr : j / 2 < 3 := by omega
  unfold stepLink
  split_ifs with hp
  · rw [sc_code h0 h1 h2 hr]
  · rw [mv_sh, mv_sh, mv_sh, sc_code (mv_lt 0 j h0) (mv_lt 1 j h1) (mv_lt 2 j h2) hr]

/-- **The codes of the links of a walk from a shifted site are the shifted codes.** -/
theorem linkCodes_sh : ∀ (js : List ℕ) (c0 c1 c2 : ℕ), c0 < 4 → c1 < 4 → c2 < 4 →
    (∀ j ∈ js, j < 6) → ∀ y0 y1 y2 : ℕ,
      linkCodes (sh y0 c0) (sh y1 c1) (sh y2 c2) js =
        (linkCodes c0 c1 c2 js).map (sc y0 y1 y2)
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | j :: js, c0, c1, c2, h0, h1, h2, hj, y0, y1, y2 => by
      rw [linkCodes_cons, linkCodes_cons, List.map_cons,
        stepLink_sh h0 h1 h2 (hj j (List.mem_cons.mpr (Or.inl rfl))) y0 y1 y2, mv_sh, mv_sh,
        mv_sh, linkCodes_sh js _ _ _ (mv_lt 0 j h0) (mv_lt 1 j h1) (mv_lt 2 j h2)
          (fun i hi ↦ hj i (List.mem_cons_of_mem _ hi)) y0 y1 y2]

/-- **The shift of the codes is one to one under 192.** -/
theorem sc_inj {y0 y1 y2 c c' : ℕ} (hc : c < 192) (hc' : c' < 192)
    (h : sc y0 y1 y2 c = sc y0 y1 y2 c') : c = c' := by
  have key : ∀ x : ℕ, x < 192 → ∃ a0 a1 a2 r : ℕ, a0 < 4 ∧ a1 < 4 ∧ a2 < 4 ∧ r < 3 ∧
      x = 3 * (a0 + 4 * a1 + 16 * a2) + r := fun x hx ↦
    ⟨x / 3 % 4, x / 12 % 4, x / 48 % 4, x % 3, by omega, by omega, by omega, by omega,
      by omega⟩
  obtain ⟨a0, a1, a2, r, ha0, ha1, ha2, hr, rfl⟩ := key c hc
  obtain ⟨b0, b1, b2, s, hb0, hb1, hb2, hs, rfl⟩ := key c' hc'
  rw [sc_code ha0 ha1 ha2 hr, sc_code hb0 hb1 hb2 hs] at h
  have hA := sh_lt y0 a0
  have hB := sh_lt y1 a1
  have hC := sh_lt y2 a2
  have hA' := sh_lt y0 b0
  have hB' := sh_lt y1 b1
  have hC' := sh_lt y2 b2
  have e0 : sh y0 a0 = sh y0 b0 := by omega
  have e1 : sh y1 a1 = sh y1 b1 := by omega
  have e2 : sh y2 a2 = sh y2 b2 := by omega
  have er : r = s := by omega
  unfold sh at e0 e1 e2
  have f0 : a0 = b0 := by omega
  have f1 : a1 = b1 := by omega
  have f2 : a2 = b2 := by omega
  rw [f0, f1, f2, er]

theorem mem_map_sc {y0 y1 y2 c : ℕ} {cs : List ℕ} (hc : c < 192) (hcs : ∀ a ∈ cs, a < 192) :
    sc y0 y1 y2 c ∈ cs.map (sc y0 y1 y2) ↔ c ∈ cs := by
  constructor
  · intro h
    obtain ⟨a, ha, hac⟩ := List.mem_map.mp h
    rw [← sc_inj (hcs a ha) hc hac]
    exact ha
  · exact fun h ↦ List.mem_map.mpr ⟨c, h, rfl⟩

/-! ## Section 3. The shift of a descriptor -/

/-- A descriptor with its first site shifted by `y`. -/
def shiftD (y : ℕ × ℕ × ℕ) (d : Desc) : Desc :=
  ⟨sh y.1 d.c0, sh y.2.1 d.c1, sh y.2.2 d.c2, d.mvs, d.fr⟩

/-- A descriptor in range: its coordinates under four, its codes of moves under six, the codes
of its links and of its free links under 192, its free positions on its walk. -/
def Valid (d : Desc) : Prop :=
  d.c0 < 4 ∧ d.c1 < 4 ∧ d.c2 < 4 ∧ (∀ j ∈ d.mvs, j < 6) ∧ (∀ c ∈ codesD d, c < 192) ∧
    (∀ c ∈ tcodesD d, c < 192) ∧ ∀ i ∈ d.fr, i < d.mvs.length

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the positions of the free links of the 2800 descriptors
theorem descs_fr :
    descs.all (fun d ↦ d.fr.all fun i ↦ decide (i < d.mvs.length)) = true := by
  decide +kernel

theorem valid_of_mem {d : Desc} (hd : d ∈ descs) : Valid d := by
  have hg := good_of_mem hd
  obtain ⟨h0, h1, h2, h3, -, -, -, -, h8, -⟩ := goodD_spec hg
  have hcode : ∀ c ∈ codesD d, c < 192 := by
    intro c hc
    rw [← map_lcode_walkD hg] at hc
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    exact lcode_lt s.1
  refine ⟨h0, h1, h2, h3, hcode, fun c hc ↦ hcode c (h8 c hc), ?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp descs_fr d hd) i hi)

theorem codesD_shiftD (y : ℕ × ℕ × ℕ) {d : Desc} (hd : Valid d) :
    codesD (shiftD y d) = (codesD d).map (sc y.1 y.2.1 y.2.2) :=
  linkCodes_sh d.mvs d.c0 d.c1 d.c2 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 y.1 y.2.1 y.2.2

theorem tcodesD_shiftD (y : ℕ × ℕ × ℕ) {d : Desc} (hd : Valid d) :
    tcodesD (shiftD y d) = (tcodesD d).map (sc y.1 y.2.1 y.2.2) := by
  have hfr := hd.2.2.2.2.2.2
  have h1 : tcodesD (shiftD y d) =
      d.fr.map fun i ↦ ((codesD d).map (sc y.1 y.2.1 y.2.2)).getD i 0 := by
    rw [← codesD_shiftD y hd]
    rfl
  rw [h1, tcodesD, List.map_map]
  refine List.map_congr_left fun i hi ↦ ?_
  have hl : i < (codesD d).length := by
    rw [codesD, length_linkCodes]
    exact hfr i hi
  have hl' : i < ((codesD d).map (sc y.1 y.2.1 y.2.2)).length := by
    rw [List.length_map]
    exact hl
  change ((codesD d).map (sc y.1 y.2.1 y.2.2)).getD i 0 =
    sc y.1 y.2.1 y.2.2 ((codesD d).getD i 0)
  rw [List.getD_eq_getElem _ _ hl', List.getD_eq_getElem _ _ hl, List.getElem_map]

/-- The number of the links of a descriptor that another holds does not change when both are
shifted. -/
theorem sHit_shiftD (y : ℕ × ℕ × ℕ) {d d' : Desc} (hd : Valid d) (hd' : Valid d') :
    sHit (shiftD y d) (shiftD y d') = sHit d d' := by
  unfold sHit maskD
  rw [codesD_shiftD y hd, codesD_shiftD y hd', List.countP_map]
  refine List.countP_congr fun c hc ↦ ?_
  simp only [Function.comp_apply, testBit_maskOf, decide_eq_true_eq]
  exact mem_map_sc (hd.2.2.2.2.1 c hc) hd'.2.2.2.2.1

/-- The number of the free links of a descriptor that another does not hold does not change
when both are shifted. -/
theorem kOff_shiftD (y : ℕ × ℕ × ℕ) {d d' : Desc} (hd : Valid d) (hd' : Valid d') :
    kOff (shiftD y d) (shiftD y d') = kOff d d' := by
  unfold kOff maskD
  rw [tcodesD_shiftD y hd, codesD_shiftD y hd', List.countP_map]
  refine List.countP_congr fun c hc ↦ ?_
  simp only [Function.comp_apply, testBit_maskOf, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [mem_map_sc (hd.2.2.2.2.2.1 c hc) hd'.2.2.2.2.1]

theorem b1N_shiftD (y : ℕ × ℕ × ℕ) {d d' : Desc} (hd : Valid d) (hd' : Valid d') :
    b1N (shiftD y d) (shiftD y d') = b1N d d' := by
  unfold b1N
  rw [sHit_shiftD y hd hd', kOff_shiftD y hd hd']
  rfl

/-- **The ceiling of two descriptors does not change when both are shifted.** -/
theorem pairN_shiftD (y : ℕ × ℕ × ℕ) {d d' : Desc} (hd : Valid d) (hd' : Valid d') :
    pairN (shiftD y d) (shiftD y d') = pairN d d' := by
  unfold pairN
  rw [b1N_shiftD y hd hd', b1N_shiftD y hd' hd]
  rfl

/-! ## Section 4. The family under a shift -/

theorem mem_sites64 {c : ℕ × ℕ × ℕ} : c ∈ sites64 ↔ c.1 < 4 ∧ c.2.1 < 4 ∧ c.2.2 < 4 := by
  obtain ⟨a, b, e⟩ := c
  simp only [sites64, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c0, h0, c1, h1, c2, h2, rfl, rfl, rfl⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨a, h0, b, h1, e, h2, rfl, rfl, rfl⟩

theorem sites64_nodup : sites64.Nodup := by decide +kernel

theorem length_sites64 : sites64.length = 64 := by decide +kernel

/-- The shift of the coordinates of a site. -/
def shS (y c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (sh y.1 c.1, sh y.2.1 c.2.1, sh y.2.2 c.2.2)

/-- **The 64 sites shifted are the 64 sites in another order.** -/
theorem sites64_shift_perm (y : ℕ × ℕ × ℕ) : (sites64.map (shS y)).Perm sites64 := by
  refine List.Subperm.perm_of_length_le (List.subperm_of_subset ?_ ?_) ?_
  · refine sites64_nodup.map_on ?_
    rintro ⟨x0, x1, x2⟩ ha ⟨z0, z1, z2⟩ hb hab
    obtain ⟨a0, a1, a2⟩ : x0 < 4 ∧ x1 < 4 ∧ x2 < 4 := mem_sites64.mp ha
    obtain ⟨b0, b1, b2⟩ : z0 < 4 ∧ z1 < 4 ∧ z2 < 4 := mem_sites64.mp hb
    simp only [shS, sh, Prod.mk.injEq] at hab
    obtain ⟨e0, e1, e2⟩ := hab
    have f0 : x0 = z0 := by omega
    have f1 : x1 = z1 := by omega
    have f2 : x2 = z2 := by omega
    rw [f0, f1, f2]
  · intro c hc
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hc
    exact mem_sites64.mpr ⟨sh_lt _ _, sh_lt _ _, sh_lt _ _⟩
  · simp

theorem ofShapes_shift_perm (y : ℕ × ℕ × ℕ) (shp : List (List ℕ × List ℕ)) :
    ((ofShapes shp).map (shiftD y)).Perm (ofShapes shp) := by
  have h1 : (ofShapes shp).map (shiftD y) = shp.flatMap fun s ↦
      (sites64.map (shS y)).map fun c : ℕ × ℕ × ℕ ↦
        (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc) := by
    unfold ofShapes
    rw [List.map_flatMap]
    refine List.flatMap_congr fun s _ ↦ ?_
    rw [List.map_map, List.map_map]
    rfl
  rw [h1]
  unfold ofShapes
  exact List.Perm.flatMap_left shp fun s _ ↦ (sites64_shift_perm y).map _

/-- The squares and the cycles of the length six of the family. -/
def PH : List Desc := descsP ++ descsH

theorem mem_descs_of_mem_PH {d : Desc} (hd : d ∈ PH) : d ∈ descs := by
  rcases List.mem_append.mp hd with h | h
  · exact mem_descs_of_mem_descsP h
  · exact mem_descs_of_mem_descsH h

/-- **The squares and the cycles of the length six shifted are the same list in another
order.** -/
theorem PH_shift_perm (y : ℕ × ℕ × ℕ) : (PH.map (shiftD y)).Perm PH := by
  unfold PH
  rw [List.map_append]
  exact (ofShapes_shift_perm y shapesP).append (ofShapes_shift_perm y shapesH)

/-- The sum of the ceilings of the pairs of the squares and the cycles of the length six with
one descriptor. -/
def G (r : Desc) : ℕ := lsum (fun d ↦ pairN d r) PH

theorem G_def (r : Desc) : G r = lsum (fun d ↦ pairN d r) PH := rfl

/-- The sum of the ceilings of the pairs of the lines with one descriptor. -/
def GLin (r : Desc) : ℕ := lsum (fun d ↦ pairN d r) descsL

theorem GLin_def (r : Desc) : GLin r = lsum (fun d ↦ pairN d r) descsL := rfl

/-- The descriptor of a shape at the origin. -/
def rep (s : List ℕ × List ℕ) : Desc := ⟨0, 0, 0, s.1, s.2⟩

/-- The sum `G` at the descriptor of a shape at the origin. -/
def GS (s : List ℕ × List ℕ) : ℕ := G (rep s)

theorem GS_def (s : List ℕ × List ℕ) : GS s = G (rep s) := rfl

-- the three sums are read through `G_def`, `GLin_def`, `GS_def` from here on
attribute [irreducible] G GLin GS

/-- **The sum `G` does not change when its descriptor is shifted.** -/
theorem G_shiftD (y : ℕ × ℕ × ℕ) {r : Desc} (hr : Valid r) : G (shiftD y r) = G r :=
  calc G (shiftD y r)
      = lsum (fun d ↦ pairN d (shiftD y r)) PH := G_def _
    _ = lsum (fun d ↦ pairN d (shiftD y r)) (PH.map (shiftD y)) :=
        (lsum_perm _ (PH_shift_perm y)).symm
    _ = lsum (fun d ↦ pairN (shiftD y d) (shiftD y r)) PH := lsum_map _ _ _
    _ = lsum (fun d ↦ pairN d r) PH := lsum_congr fun _ hd ↦
        pairN_shiftD y (valid_of_mem (mem_descs_of_mem_PH hd)) hr
    _ = G r := (G_def r).symm

theorem GS_eq (s : List ℕ × List ℕ) : GS s = sumAcc (fun d ↦ pairN d (rep s)) PH 0 := by
  rw [GS_def, G_def, sumAcc_eq, Nat.zero_add]

theorem shiftD_zero_coords (y : ℕ × ℕ × ℕ) (h0 : y.1 < 4) (h1 : y.2.1 < 4) (h2 : y.2.2 < 4)
    (s : List ℕ × List ℕ) : shiftD y (rep s) = ⟨y.1, y.2.1, y.2.2, s.1, s.2⟩ := by
  have e0 : sh y.1 0 = y.1 := by
    unfold sh
    omega
  have e1 : sh y.2.1 0 = y.2.1 := by
    unfold sh
    omega
  have e2 : sh y.2.2 0 = y.2.2 := by
    unfold sh
    omega
  change (⟨sh y.1 0, sh y.2.1 0, sh y.2.2 0, s.1, s.2⟩ : Desc) = _
  rw [e0, e1, e2]

theorem rep_mem {shp : List (List ℕ × List ℕ)} {s : List ℕ × List ℕ} (hs : s ∈ shp) :
    rep s ∈ ofShapes shp := by
  unfold ofShapes
  refine List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨(0, 0, 0), ?_, rfl⟩⟩
  exact mem_sites64.mpr ⟨by norm_num, by norm_num, by norm_num⟩

/-- **The sum of `G` over the descriptors of a list of shapes at the 64 sites** is `64` times
the sum over the shapes at the origin. -/
theorem lsum_G_ofShapes {shp : List (List ℕ × List ℕ)}
    (hsub : ∀ d ∈ ofShapes shp, d ∈ descs) : lsum G (ofShapes shp) = 64 * lsum GS shp := by
  have h1 : lsum G (ofShapes shp) = lsum (fun s ↦ lsum G (sites64.map fun c : ℕ × ℕ × ℕ ↦
      (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc))) shp := by
    unfold ofShapes
    exact lsum_flatMap G _ shp
  rw [h1, ← lsum_mul_left]
  refine lsum_congr fun s hs ↦ ?_
  have hv : Valid (rep s) := valid_of_mem (hsub _ (rep_mem hs))
  have h2 : lsum G (sites64.map fun c : ℕ × ℕ × ℕ ↦
      (⟨c.1, c.2.1, c.2.2, s.1, s.2⟩ : Desc)) = sites64.length * G (rep s) := by
    rw [lsum_map]
    refine lsum_const fun c hc ↦ ?_
    obtain ⟨a0, a1, a2⟩ := mem_sites64.mp hc
    rw [← shiftD_zero_coords c a0 a1 a2 s]
    exact G_shiftD c hv
  rw [length_sites64] at h2
  rw [GS_def]
  exact h2

/-- The sum of `G` over a list of shifts of one descriptor. -/
theorem lsum_G_of_shifts {l : List Desc} {r : Desc} {n : ℕ} (hv : Valid r)
    (hn : l.length = n) (h : ∀ d ∈ l, ∃ y : ℕ × ℕ × ℕ, d = shiftD y r) :
    lsum G l = n * G r := by
  rw [← hn]
  exact lsum_const fun d hd ↦ by
    obtain ⟨y, rfl⟩ := h d hd
    exact G_shiftD y hv

/-- **The sum of `G` over the 48 lines** is `16` times the sum over the three lines at the
origin. -/
theorem lsum_G_descsL :
    lsum G descsL = 16 * GS ([0, 0, 0, 0], [0, 1, 2, 3]) +
      (16 * GS ([2, 2, 2, 2], [0, 1, 2, 3]) + 16 * GS ([4, 4, 4, 4], [0, 1, 2, 3])) := by
  have v0 : Valid (rep ([0, 0, 0, 0], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have v1 : Valid (rep ([2, 2, 2, 2], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have v2 : Valid (rep ([4, 4, 4, 4], [0, 1, 2, 3])) := by
    unfold Valid
    decide +kernel
  have b0 : lsum G ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨0, u, v, [0, 0, 0, 0], [0, 1, 2, 3]⟩ : Desc)) =
      16 * GS ([0, 0, 0, 0], [0, 1, 2, 3]) := by
    rw [GS_def]
    refine lsum_G_of_shifts v0 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨0, u, v, [0, 0, 0, 0], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(0, u, v),
      (shiftD_zero_coords (0, u, v) (by norm_num) hu hv ([0, 0, 0, 0], [0, 1, 2, 3])).symm⟩
  have b1 : lsum G ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨u, 0, v, [2, 2, 2, 2], [0, 1, 2, 3]⟩ : Desc)) =
      16 * GS ([2, 2, 2, 2], [0, 1, 2, 3]) := by
    rw [GS_def]
    refine lsum_G_of_shifts v1 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨u, 0, v, [2, 2, 2, 2], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(u, 0, v),
      (shiftD_zero_coords (u, 0, v) hu (by norm_num) hv ([2, 2, 2, 2], [0, 1, 2, 3])).symm⟩
  have b2 : lsum G ((List.range 4).flatMap fun u ↦ (List.range 4).map fun v ↦
      (⟨u, v, 0, [4, 4, 4, 4], [0, 1, 2, 3]⟩ : Desc)) =
      16 * GS ([4, 4, 4, 4], [0, 1, 2, 3]) := by
    rw [GS_def]
    refine lsum_G_of_shifts v2 (by decide +kernel) ?_
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u < 4, ∃ v < 4,
        (⟨u, v, 0, [4, 4, 4, 4], [0, 1, 2, 3]⟩ : Desc) = d := by
      simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hd
    exact ⟨(u, v, 0),
      (shiftD_zero_coords (u, v, 0) hu hv (by norm_num) ([4, 4, 4, 4], [0, 1, 2, 3])).symm⟩
  unfold descsL
  rw [lsum_append, lsum_append, b0, b1, b2]

/-! ## Section 5. The sums at the representatives, evaluated by the kernel -/

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_0 : GS ([0, 2, 1, 3], [0]) =
    151127958117708199514934128980168450000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_1 : GS ([0, 4, 1, 5], [0]) =
    151127958117708199514934128980168450000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_2 : GS ([2, 4, 3, 5], [0]) =
    151127958117708199514934128980168450000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_3 : GS ([0, 0, 2, 1, 1, 3], [0, 1]) =
    20753822801954183873116900488981308588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_4 : GS ([0, 0, 4, 1, 1, 5], [0, 1]) =
    20811994940242275188151771778492308588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_5 : GS ([0, 2, 1, 4, 3, 5], [0, 3]) =
    20953326489126072638304925180398069000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_6 : GS ([0, 2, 1, 5, 3, 4], [0, 3]) =
    20894378173978841681976469185887069000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_7 : GS ([0, 2, 2, 1, 3, 3], [0, 2]) =
    20609565570286647470727725016168297088 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_8 : GS ([0, 2, 4, 1, 5, 3], [0, 2]) =
    20914368239663570482611152449192813250 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_9 : GS ([0, 2, 4, 3, 1, 5], [0, 2]) =
    20866577671385137588610443710616824750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_10 : GS ([0, 2, 5, 1, 4, 3], [0, 2]) =
    21029936339380613471387310323214813250 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_11 : GS ([0, 3, 4, 1, 5, 2], [0, 2]) =
    20914368239663570482611152449192813250 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_12 : GS ([0, 3, 4, 2, 1, 5], [0, 2]) =
    20923973632814089262351730295127824750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_13 : GS ([0, 3, 5, 1, 4, 2], [0, 2]) =
    21029936339380613471387310323214813250 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_14 : GS ([0, 4, 1, 2, 5, 3], [0, 3]) =
    21140986181591816057434155471331801750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_15 : GS ([0, 4, 1, 3, 5, 2], [0, 3]) =
    20994779659012448128553392542554301750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_16 : GS ([0, 4, 2, 5, 1, 3], [0, 2]) =
    20909272273895366560540464041270046000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_17 : GS ([0, 4, 4, 1, 5, 5], [0, 2]) =
    20665788417662907259271008849714808588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_18 : GS ([0, 5, 2, 4, 1, 3], [0, 2]) =
    20937582166180272576764314981025546000 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_19 : GS ([2, 2, 4, 3, 3, 5], [0, 1]) =
    20433099864510541999131523691670808588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_20 : GS ([2, 4, 4, 3, 5, 5], [0, 2]) =
    20463160579110503419894753064408552838 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_21 : GS ([0, 2, 4, 1, 3, 5], [0, 2, 4]) =
    9121418576175000126227297208872345750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_22 : GS ([0, 2, 5, 1, 3, 4], [0, 2, 4]) =
    9098350154205060526497063211140822750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_23 : GS ([0, 3, 4, 1, 2, 5], [0, 2, 4]) =
    9100473729068994660927166673543322750 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_24 : GS ([0, 3, 5, 1, 2, 4], [0, 2, 4]) =
    9076430661643139297951138947829555500 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_25 : GS ([0, 0, 0, 2, 0, 3], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_26 : GS ([0, 0, 0, 3, 0, 2], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_27 : GS ([0, 0, 0, 4, 0, 5], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_28 : GS ([0, 0, 0, 5, 0, 4], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_29 : GS ([0, 0, 2, 0, 0, 3], [0, 1, 3, 4]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_30 : GS ([0, 0, 4, 0, 0, 5], [0, 1, 3, 4]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_31 : GS ([0, 2, 1, 2, 2, 2], [1, 3, 4, 5]) =
    4712263952408009519058924099612927240 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_32 : GS ([0, 2, 2, 1, 2, 2], [1, 2, 4, 5]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_33 : GS ([0, 2, 2, 2, 1, 2], [1, 2, 3, 5]) =
    4709917980795636282239078549930298588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_34 : GS ([0, 4, 1, 4, 4, 4], [1, 3, 4, 5]) =
    4712263952408009519058924099612927240 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_35 : GS ([0, 4, 4, 1, 4, 4], [1, 2, 4, 5]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_36 : GS ([0, 4, 4, 4, 1, 4], [1, 2, 3, 5]) =
    4709917980795636282239078549930298588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_37 : GS ([2, 2, 2, 4, 2, 5], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_38 : GS ([2, 2, 2, 5, 2, 4], [0, 1, 2, 4]) =
    4711090966601822900649001324771612914 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_39 : GS ([2, 2, 4, 2, 2, 5], [0, 1, 3, 4]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_40 : GS ([2, 4, 3, 4, 4, 4], [1, 3, 4, 5]) =
    4712263952408009519058924099612927240 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_41 : GS ([2, 4, 4, 3, 4, 4], [1, 2, 4, 5]) =
    4759729345149703373946572239512739556 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one representative
theorem gs_42 : GS ([2, 4, 4, 4, 3, 4], [1, 2, 3, 5]) =
    4709917980795636282239078549930298588 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one line
theorem gl_0 : GS ([0, 0, 0, 0], [0, 1, 2, 3]) =
    175997416057722698942228179446097535560 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one line
theorem gl_1 : GS ([2, 2, 2, 2], [0, 1, 2, 3]) =
    175997416057722698942228179446097535560 :=
  (GS_eq _).trans (by decide +kernel)

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 2752 members against one line
theorem gl_2 : GS ([4, 4, 4, 4], [0, 1, 2, 3]) =
    175997416057722698942228179446097535560 :=
  (GS_eq _).trans (by decide +kernel)

theorem lsum_GS_shapesP : lsum GS shapesP =
    453383874353124598544802386940505350000 := by
  simp only [shapesP, lsum, gs_0, gs_1, gs_2, Nat.add_zero, Nat.reduceAdd]

theorem lsum_GS_shapesH : lsum GS shapesH =
    496735058371051761275896619218184659332 := by
  simp only [shapesH, lsum, gs_3, gs_4, gs_5, gs_6, gs_7, gs_8, gs_9, gs_10, gs_11, gs_12, gs_13,
    gs_14, gs_15, gs_16, gs_17, gs_18, gs_19, gs_20, gs_21, gs_22, gs_23, gs_24, gs_25, gs_26,
    gs_27, gs_28, gs_29, gs_30, gs_31, gs_32, gs_33, gs_34, gs_35, gs_36, gs_37, gs_38, gs_39,
    gs_40, gs_41, gs_42, Nat.add_zero, Nat.reduceAdd]

set_option maxHeartbeats 4000000 in
-- the kernel evaluates the sum over the 48 x 48 pairs of lines
theorem sLL_eq : lsum GLin descsL =
    4759701922121180481634054475916602952192 := by
  have h : sumAcc (fun r ↦ sumAcc (fun d ↦ pairN d r) descsL 0) descsL 0 =
      4759701922121180481634054475916602952192 := by
    decide +kernel
  rw [sumAcc_eq, Nat.zero_add] at h
  rw [← h]
  refine lsum_congr fun r _ ↦ ?_
  rw [GLin_def, sumAcc_eq, Nat.zero_add]

/-! ## Section 6. The sum over the pairs -/

/-- **The sum of the ceilings over the 2800 × 2800 pairs of the family.** -/
theorem total_eq :
    lsum (fun d ↦ lsum (fun d' ↦ pairN d d') descs) descs =
      82463065558009846608612696096898126963200 := by
  have hsplit : ∀ f : Desc → ℕ, lsum f descs = lsum f PH + lsum f descsL := by
    intro f
    unfold descs PH
    rw [lsum_append, lsum_append, lsum_append]
    omega
  have h1 : ∀ d : Desc, lsum (fun d' ↦ pairN d d') descs = G d + GLin d := by
    intro d
    have e1 : lsum (fun d' ↦ pairN d d') PH = lsum (fun d' ↦ pairN d' d) PH :=
      lsum_congr fun d' _ ↦ pairN_comm d d'
    have e2 : lsum (fun d' ↦ pairN d d') descsL = lsum (fun d' ↦ pairN d' d) descsL :=
      lsum_congr fun d' _ ↦ pairN_comm d d'
    rw [hsplit, G_def, GLin_def, e1, e2]
  have h2 : lsum GLin PH = lsum G descsL :=
    calc lsum GLin PH
        = lsum (fun r ↦ lsum (fun d ↦ pairN d r) descsL) PH :=
          lsum_congr fun r _ ↦ GLin_def r
      _ = lsum (fun d ↦ lsum (fun r ↦ pairN d r) PH) descsL :=
          lsum_comm (fun r d ↦ pairN d r) descsL PH
      _ = lsum G descsL := lsum_congr fun d _ ↦
          (lsum_congr fun r _ ↦ pairN_comm d r).trans (G_def d).symm
  have h3 : lsum (fun d ↦ lsum (fun d' ↦ pairN d d') descs) descs =
      lsum G descs + lsum GLin descs :=
    (lsum_congr (l := descs) fun d _ ↦ h1 d).trans (lsum_add G GLin descs)
  have hP : lsum G descsP = 64 * lsum GS shapesP :=
    lsum_G_ofShapes fun d hd ↦ mem_descs_of_mem_descsP hd
  have hH : lsum G descsH = 64 * lsum GS shapesH :=
    lsum_G_ofShapes fun d hd ↦ mem_descs_of_mem_descsH hd
  have hPH : lsum G PH = lsum G descsP + lsum G descsH := lsum_append G descsP descsH
  calc lsum (fun d ↦ lsum (fun d' ↦ pairN d d') descs) descs
      = lsum G descsP + lsum G descsH + lsum G descsL +
          (lsum G descsL + lsum GLin descsL) := by
        rw [h3, hsplit G, hsplit GLin, h2, hPH]
    _ = 64 * 453383874353124598544802386940505350000 +
          64 * 496735058371051761275896619218184659332 +
          (16 * 175997416057722698942228179446097535560 +
            (16 * 175997416057722698942228179446097535560 +
              16 * 175997416057722698942228179446097535560)) +
          (16 * 175997416057722698942228179446097535560 +
            (16 * 175997416057722698942228179446097535560 +
              16 * 175997416057722698942228179446097535560) +
            4759701922121180481634054475916602952192) := by
        rw [hP, hH, lsum_GS_shapesP, lsum_GS_shapesH, lsum_G_descsL, gl_0, gl_1, gl_2, sLL_eq]
    _ = 82463065558009846608612696096898126963200 := by norm_num

/-- **The sum over the pairs of the cycles of the lengths four and six.** For SU(2) at Wilson's
weight on the slice of side four with `0.32956 ≤ β ≤ 0.32957`: the sum over the pairs of the
family of the weights of the two lengths times the entries is at most
`82463065558009846608612696096898126963200 / 10⁴⁴` times the fourth power of the total of the
slice. -/
theorem pair_sum_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    ∑ g ∈ fam.toFinset, ∑ g' ∈ fam.toFinset,
        spinLevel 1 β ^ g.length * spinLevel 1 β ^ g'.length * entry β g g' ≤
      82463065558009846608612696096898126963200 / 10 ^ 44 * qTot β ^ 4 := by
  have e1 : ∀ F : List (Step M4) → ℝ,
      ∑ g ∈ fam.toFinset, F g = (descs.map fun d ↦ F (walkD d)).sum := by
    intro F
    rw [List.sum_toFinset F fam_nodup, fam, List.map_map]
    rfl
  simp only [e1]
  have key : ∀ d ∈ descs,
      (descs.map fun d' ↦ spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length *
        entry β (walkD d) (walkD d')).sum ≤
        ((lsum (fun d' ↦ pairN d d') descs : ℕ) : ℝ) * (qTot β ^ 4 / 10 ^ 44) := by
    intro d hd
    refine sum_map_le_lsum _ _ _ descs fun d' hd' ↦ ?_
    refine (pair_le hβ1 hβ2 hd hd').trans (le_of_eq ?_)
    ring
  have key2 := sum_map_le_lsum _ _ _ descs key
  rw [total_eq] at key2
  refine key2.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The square root of the sum over the pairs** is at most `0.02872` times the square of the
total of the slice. -/
theorem sqrt_pair_sum_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) :
    Real.sqrt (∑ g ∈ fam.toFinset, ∑ g' ∈ fam.toFinset,
        spinLevel 1 β ^ g.length * spinLevel 1 β ^ g'.length * entry β g g') ≤
      2872 / 100000 * qTot β ^ 2 := by
  have h := pair_sum_le hβ1 hβ2
  have hq := qTot_nonneg β
  have h4 : (0 : ℝ) ≤ qTot β ^ 4 := pow_nonneg hq 4
  have h2 : (82463065558009846608612696096898126963200 : ℝ) / 10 ^ 44 * qTot β ^ 4 ≤
      (2872 / 100000 * qTot β ^ 2) ^ 2 := by
    have e : (2872 / 100000 * qTot β ^ 2) ^ 2 = (2872 / 100000 : ℝ) ^ 2 * qTot β ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by norm_num) h4
  calc Real.sqrt _ ≤ Real.sqrt ((2872 / 100000 * qTot β ^ 2) ^ 2) :=
        Real.sqrt_le_sqrt (h.trans h2)
    _ = 2872 / 100000 * qTot β ^ 2 := Real.sqrt_sq (by positivity)

end

end Aperanton.PairSumFourSix4D
