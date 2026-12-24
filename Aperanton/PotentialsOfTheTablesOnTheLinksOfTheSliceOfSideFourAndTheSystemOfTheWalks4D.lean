/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PotentialsOfTheWalksOfABondWithTheBranchOnTheTorusOfSideFourCheckedByTheKernel4D
import Aperanton.FirstRungOfSU2FromTheSpinsAboveOneAloneByTheTwoStrandsOfTheSpinOneInItsSea4D
import Aperanton.WalksFromASiteByMovesAndTheirCodesOnTheTorusOfSideFour4D

/-!
# The potentials of the tables on the links of the slice of side four, and the system of the
walks

Namespace `Aperanton.PotentialsOfTheTablesOnTheLinks4D`.

The tables of the potentials on the torus of side four are checked by the kernel as
inequalities of natural numbers on the states (the coordinates of a site, the code of a move).
Here they are read on the slice: for a marked link `g`, the potential of a table at a site `c`
and a link `i` at `c` is the entry at the coordinates of `c − g.1` and at the code of the move
of `i` from `c`, in the unit one; and the inequalities of the tables become the system of the
sums over the links of the slice that bounds the sum over the walks with the branch.

* `relc g c r`, `mcode c i`, `pot g T c i`: the coordinates of a site from the base of `g`, the
  code of the move of a link from a site, the potential of a table.
* `relc_base`, `relc_far`, `relc_oth`, `stB_oth`, `mcode_oth`, `mem_atS_oth`,
  `site_eq_iff_relc`: the base and the far site of `g`, the other site of a link, and the
  equality of two sites by their coordinates.
* `sum_erase_code`, `sum_pot_erase_le`, `sum_pot_next_le`: a sum over the moves but one by the
  six codes; the sum of the potential over the links at a site but one, and at the other site
  of a link but the link, is at most the sum of the table over the codes but one.
* `isGA_false`: a link at a site that is not the marked link is not one of the two states of
  the marked link.
* `sea_real`, `g_real`: the inequalities of the tables over the real numbers.
* `sea_system`: THE SYSTEM OF THE STEPS OF THE SEA. For a table that satisfies `SeaOK` with the
  target `a`, at every link `i ≠ g` at a site `c`:
  `[oth c i = a] 4 b R + (b / 2) Σ_{k ≠ i at oth c i} pot (oth c i) k
  + eps Σ_{k ≠ i at c} pot c k + [c = a] lam2 R ≤ pot c i`, with `b = bn / bd`,
  `eps = en / ed`, `lam2 = ln / ld`, `R = Rn / Rd`.
* `g_system`: THE SYSTEM OF THE STEPS THROUGH THE MARKED LINK. For two tables that satisfy
  `GOK`: `[oth c g = a] 4 R_low + (1 / 2) (kap Σ_{k ≠ g at oth c g} pot_low (oth c g) k)
  ≤ pot c g`, at the two sites of `g`, with `kap = kn / kd`, `R_low = rn / rd`.
* `sum_links_le_sum_all`, `sum_pot_all_le`, `start_real`, `start_X`: THE START OF `X`. The
  sum of the potential over all the links at a site is at most the sum of the table over the
  six codes; with the number of the start of the kernel,
  `(i4n / i4d) Σ_{i at far g} pot (far g) i ≤ D1n / 10⁹`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no number is chosen here: the statements carry
the numbers of the tables. A sum over the links at a site but one is bounded by the sum over
the five other moves; on the slice of side four the links at a site are its six moves, so
nothing is lost.

THE CONTROLS: the two states of the marked link are left out of `SeaOK` and no statement is
made at them here (`isGA_false` asks `i ≠ g`); the tables are read through the axis of `g`
(`tvA g.2.val`), and the kernel checks them for the three axes.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_closing_sums_fifteen` (root 2278): the densities of the spins from
three halves at a link of the weight cut at the spin three, pointwise in the field.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

namespace Aperanton.PotentialsOfTheTablesOnTheLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step Move moveOf opp disp coord code mv oppN
  coord_add_disp coord_lt code_lt code_opp code_injective sum_code coord_zero)
open Aperanton.WalksByMovesOnTheTorus4D (site_ext_coord)
open Aperanton.SpinOneAtOneLinkOnTheSliceOfSideFour4D (oth_eq_add far_eq_add)
open Aperanton.ValuesOfTheTwoStrandsOnTheSliceOfSideFour4D (mgOf)
open Aperanton.FirstRungFromTheSpinsAboveOne4D (sum_links_le_sum_moves moveOf_stepB_inj
  mem_atS_far_self mem_atS_base_self moveOf_far_self moveOf_base_self)
open Aperanton.PotentialsWithTheBranchOnTheSideFour4D

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB
local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The coordinates from the base of the marked link, and the move of a link -/

/-- The coordinate `r` of a site from the base of the marked link. -/
def relc (g : Link3D M4) (c : Site3D M4) (r : Fin 3) : ℕ := coord (c - g.1) r

/-- The code of the move of a link from a site. -/
def mcode (c : Site3D M4) (i : Link3D M4) : ℕ := code (moveOf ((i, stB c i) : Step M4))

/-- The potential of a table at a site and a link, in the unit one. -/
def pot (g : Link3D M4) (T : Tab) (c : Site3D M4) (i : Link3D M4) : ℝ :=
  ((tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) (mcode c i) : ℕ) : ℝ) / 10 ^ 12

theorem pot_nonneg (g : Link3D M4) (T : Tab) (c : Site3D M4) (i : Link3D M4) :
    0 ≤ pot g T c i := by
  unfold pot
  positivity

theorem relc_lt (g : Link3D M4) (c : Site3D M4) (r : Fin 3) : relc g c r < 4 :=
  coord_lt _ r

theorem mcode_lt (c : Site3D M4) (i : Link3D M4) : mcode c i < 6 := code_lt _

theorem relc_base (g : Link3D M4) (r : Fin 3) : relc g g.1 r = 0 := by
  unfold relc
  rw [sub_self]
  exact coord_zero r

/-- The forward move along the axis `ag` from the origin, in one coordinate. -/
theorem mv_fwd_un (ag r : ℕ) : mv r (2 * ag) 0 = un ag r := by
  unfold mv un
  split_ifs <;> omega

theorem code_fwd (a : Fin 3) : code ((a, false) : Move) = 2 * a.val := by simp [code]

theorem code_bwd (a : Fin 3) : code ((a, true) : Move) = 2 * a.val + 1 := by simp [code]

theorem relc_far (g : Link3D M4) (r : Fin 3) : relc g (far g) r = un g.2.val r.val := by
  unfold relc
  rw [far_eq_add g, add_sub_cancel_left]
  have h := coord_add_disp (0 : Site3D M4) ((g.2, false) : Move) r
  rw [zero_add, coord_zero, code_fwd] at h
  rw [h]
  exact mv_fwd_un g.2.val r.val

set_option maxRecDepth 8000 in
/-- The coordinates of the other site of a link at a site. -/
theorem relc_oth (g : Link3D M4) {c : Site3D M4} {i : Link3D M4}
    (hi : i ∈ atS Finset.univ c) (r : Fin 3) :
    relc g (oth c i) r = mv r.val (mcode c i) (relc g c r) := by
  unfold relc mcode
  rw [oth_eq_add hi, add_sub_right_comm]
  exact coord_add_disp (c - g.1) (moveOf ((i, stB c i) : Step M4)) r

/-- From the other site a link is walked in the other direction. -/
theorem stB_oth (c : Site3D M4) (i : Link3D M4) : stB (oth c i) i = !stB c i := by
  have hne : ¬ i.1 = far i := fun e ↦ far_ne_of_two_le (fun _ ↦ by norm_num) i e.symm
  unfold SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB oth
  by_cases h : i.1 = c
  · subst h
    simp [hne]
  · simp [h]

theorem mcode_oth (c : Site3D M4) (i : Link3D M4) :
    mcode (oth c i) i = oppN (mcode c i) := by
  unfold mcode
  rw [stB_oth]
  exact code_opp (moveOf ((i, stB c i) : Step M4))

set_option maxRecDepth 8000 in
/-- A link at a site is a link at its other site. -/
theorem mem_atS_oth (c : Site3D M4) (i : Link3D M4) : i ∈ atS Finset.univ (oth c i) := by
  unfold atS
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  unfold oth
  by_cases h1 : i.1 = c
  · right
    rw [ite_eq_left h1]
  · left
    rw [ite_eq_right h1]

/-- Two sites are equal where their coordinates from the base of the marked link are. -/
theorem site_eq_iff_relc (g : Link3D M4) (x y : Site3D M4) :
    x = y ↔ relc g x 0 = relc g y 0 ∧ relc g x 1 = relc g y 1 ∧ relc g x 2 = relc g y 2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    have h : x - g.1 = y - g.1 := site_ext_coord h0 h1 h2
    exact sub_left_injective h

/-! ## Section 2. Sums over the moves and over the links at a site -/

/-- A function of the codes, set to zero at one code. -/
def offCode (G : ℕ → ℕ) (j0 j : ℕ) : ℕ := if j = j0 then 0 else G j

/-- **A sum over the moves but one, by the six codes.** -/
theorem sum_erase_code (G : ℕ → ℕ) (m₀ : Move) :
    ∑ m ∈ Finset.univ.erase m₀, G (code m) = sumOther G (code m₀) := by
  have h1 : ∑ m ∈ Finset.univ.erase m₀, G (code m) =
      ∑ m ∈ Finset.univ.erase m₀, offCode G (code m₀) (code m) :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hne : code m ≠ code m₀ := fun e ↦ Finset.ne_of_mem_erase hm (code_injective e)
      unfold offCode
      rw [ite_eq_right hne]
  have h0 : offCode G (code m₀) (code m₀) = 0 := by
    unfold offCode
    rw [ite_eq_left rfl]
  have h2 : ∑ m ∈ Finset.univ.erase m₀, offCode G (code m₀) (code m) =
      ∑ m : Move, offCode G (code m₀) (code m) := Finset.sum_erase Finset.univ h0
  rw [h1, h2, sum_code (offCode G (code m₀))]
  rfl

set_option maxRecDepth 8000 in
/-- **The sum of the potential over the links at a site but one** is at most the sum of the
table over the codes but one. -/
theorem sum_pot_erase_le (g : Link3D M4) (T : Tab) {c : Site3D M4} {i : Link3D M4}
    (hi : i ∈ atS Finset.univ c) :
    ∑ k ∈ (atS Finset.univ c).erase i, pot g T c k ≤
      ((sumOther (fun j' ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j')
        (mcode c i) : ℕ) : ℝ) / 10 ^ 12 := by
  have h := sum_links_le_sum_moves c hi
    (fun m ↦ ((tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) (code m) : ℕ) : ℝ) /
      10 ^ 12)
    (fun m ↦ by positivity)
  have e1 : ∑ m ∈ Finset.univ.erase (moveOf ((i, stB c i) : Step M4)),
        ((tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) (code m) : ℕ) : ℝ) / 10 ^ 12 =
      ((sumOther (fun j' ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j')
        (mcode c i) : ℕ) : ℝ) / 10 ^ 12 := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / 10 ^ 12)
      (sum_erase_code (fun j' ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j')
        (moveOf ((i, stB c i) : Step M4)))
  exact le_of_le_of_eq h e1

set_option maxRecDepth 8000 in
/-- **The sum of the potential over the links at the other site of a link but the link** is at
most the sum of the table at the moved coordinates over the codes but the code back. -/
theorem sum_pot_next_le (g : Link3D M4) (T : Tab) {c : Site3D M4} {i : Link3D M4}
    (hi : i ∈ atS Finset.univ c) :
    ∑ k ∈ (atS Finset.univ (oth c i)).erase i, pot g T (oth c i) k ≤
      ((sumOther (fun j' ↦ tvA g.2.val T (mv 0 (mcode c i) (relc g c 0))
        (mv 1 (mcode c i) (relc g c 1)) (mv 2 (mcode c i) (relc g c 2)) j')
        (oppN (mcode c i)) : ℕ) : ℝ) / 10 ^ 12 := by
  have h := sum_pot_erase_le g T (mem_atS_oth c i)
  rw [mcode_oth, relc_oth g hi 0, relc_oth g hi 1, relc_oth g hi 2] at h
  exact h

/-! ## Section 3. A link that is not the marked link -/

/-- The two states of the marked link, as a statement. -/
theorem isGA_eq_true_iff (ag x0 x1 x2 j : ℕ) :
    isGA ag x0 x1 x2 j = true ↔
      (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ j = 2 * ag) ∨
        (x0 = un ag 0 ∧ x1 = un ag 1 ∧ x2 = un ag 2 ∧ j = 2 * ag + 1) := by
  unfold isGA
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

set_option maxRecDepth 8000 in
/-- **A link at a site that is not the marked link** is not one of the two states of the marked
link. -/
theorem isGA_false (g : Link3D M4) {c : Site3D M4} {i : Link3D M4}
    (hi : i ∈ atS Finset.univ c) (hig : i ≠ g) :
    isGA g.2.val (relc g c 0) (relc g c 1) (relc g c 2) (mcode c i) = false := by
  cases hb : isGA g.2.val (relc g c 0) (relc g c 1) (relc g c 2) (mcode c i) with
  | false => rfl
  | true =>
    exfalso
    rcases (isGA_eq_true_iff _ _ _ _ _).mp hb with ⟨h0, h1, h2, hj⟩ | ⟨h0, h1, h2, hj⟩
    · have hc : c = g.1 := (site_eq_iff_relc g c g.1).mpr
        ⟨h0.trans (relc_base g 0).symm, h1.trans (relc_base g 1).symm,
          h2.trans (relc_base g 2).symm⟩
      subst hc
      have hm : moveOf ((i, stB g.1 i) : Step M4) = moveOf ((g, stB g.1 g) : Step M4) := by
        rw [moveOf_base_self]
        exact code_injective (hj.trans (code_fwd g.2).symm)
      exact hig (moveOf_stepB_inj hi (mem_atS_base_self g) hm)
    · have hc : c = far g := (site_eq_iff_relc g c (far g)).mpr
        ⟨h0.trans (relc_far g 0).symm, h1.trans (relc_far g 1).symm,
          h2.trans (relc_far g 2).symm⟩
      subst hc
      have hm : moveOf ((i, stB (far g) i) : Step M4) =
          moveOf ((g, stB (far g) g) : Step M4) := by
        rw [moveOf_far_self]
        exact code_injective (hj.trans (code_bwd g.2).symm)
      exact hig (moveOf_stepB_inj hi (mem_atS_far_self g) hm)

/-! ## Section 4. The inequalities of the tables over the real numbers -/

/-- A conditional with one condition for another that is equivalent to it. -/
theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (x y : ℝ) :
    (if p then x else y) = if q then x else y := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq ↦ hp (h.mpr hq)]

/-- The cast of a conditional natural number that is a multiple of a real number. -/
theorem ite_cast_eq {p : Prop} [Decidable p] {C : ℕ} {r D : ℝ} (h : (C : ℝ) = r * D) :
    (((if p then C else 0 : ℕ) : ℕ) : ℝ) = (if p then r else 0) * D := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h
  · rw [ite_eq_right hp, ite_eq_right hp, Nat.cast_zero, zero_mul]

/-- A quotient of two natural numbers times its denominator. -/
theorem cast_div_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b * b = a :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr hb).ne'

/-- A number over the unit of the tables times the unit. -/
theorem div_unit_mul (x : ℝ) : x / 10 ^ 12 * 10 ^ 12 = x :=
  div_mul_cancel₀ _ (by norm_num)

/-- The inequality of a step of the sea over the real numbers, with the two closing terms as
given multiples. -/
theorem sea_real_core {bn bd en ed ld Rd S1 S2 T C1 C2 : ℕ} {r1 r2 : ℝ} (hbd : 0 < bd)
    (hed : 0 < ed) (hld : 0 < ld) (hRd : 0 < Rd)
    (h1 : (C1 : ℝ) = r1 * (2 * bd * ed * ld * Rd * 10 ^ 12))
    (h2 : (C2 : ℝ) = r2 * (2 * bd * ed * ld * Rd * 10 ^ 12))
    (h : C1 + bn * ed * ld * Rd * S1 + 2 * en * bd * ld * Rd * S2 + C2 ≤
      T * (2 * bd * ed * ld * Rd)) :
    r1 + (bn : ℝ) / bd / 2 * ((S1 : ℝ) / 10 ^ 12) + (en : ℝ) / ed * ((S2 : ℝ) / 10 ^ 12) +
      r2 ≤ (T : ℝ) / 10 ^ 12 := by
  have hbd' : (0 : ℝ) < bd := Nat.cast_pos.mpr hbd
  have hed' : (0 : ℝ) < ed := Nat.cast_pos.mpr hed
  have hld' : (0 : ℝ) < ld := Nat.cast_pos.mpr hld
  have hRd' : (0 : ℝ) < Rd := Nat.cast_pos.mpr hRd
  have hc : (C1 : ℝ) + bn * ed * ld * Rd * S1 + 2 * en * bd * ld * Rd * S2 + C2 ≤
      T * (2 * bd * ed * ld * Rd) := by
    exact_mod_cast h
  rw [h1, h2] at hc
  have hD : (0 : ℝ) < 2 * bd * ed * ld * Rd * 10 ^ 12 :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hbd') hed') hld') hRd')
      (by norm_num)
  have e : (r1 + (bn : ℝ) / bd / 2 * ((S1 : ℝ) / 10 ^ 12) +
        (en : ℝ) / ed * ((S2 : ℝ) / 10 ^ 12) + r2) * (2 * bd * ed * ld * Rd * 10 ^ 12) =
      r1 * (2 * bd * ed * ld * Rd * 10 ^ 12) +
        ((bn : ℝ) / bd * bd) * ((S1 : ℝ) / 10 ^ 12 * 10 ^ 12) * (ed * ld * Rd) +
        ((en : ℝ) / ed * ed) * ((S2 : ℝ) / 10 ^ 12 * 10 ^ 12) * (2 * bd * ld * Rd) +
        r2 * (2 * bd * ed * ld * Rd * 10 ^ 12) := by
    ring
  have e' : (T : ℝ) / 10 ^ 12 * (2 * bd * ed * ld * Rd * 10 ^ 12) =
      ((T : ℝ) / 10 ^ 12 * 10 ^ 12) * (2 * bd * ed * ld * Rd) := by
    ring
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul bn hbd, cast_div_mul en hed, div_unit_mul, div_unit_mul,
    div_unit_mul]
  linarith

/-- **The inequality of a step of the sea over the real numbers.** -/
theorem sea_real {bn bd en ed ln ld Rn Rd S1 S2 T : ℕ} {p q : Prop} [Decidable p]
    [Decidable q] (hbd : 0 < bd) (hed : 0 < ed) (hld : 0 < ld) (hRd : 0 < Rd)
    (h : (if p then 8 * bn * Rn * (ed * ld * U) else 0) + bn * ed * ld * Rd * S1 +
        2 * en * bd * ld * Rd * S2 + (if q then 2 * ln * Rn * (bd * ed * U) else 0) ≤
      T * (2 * bd * ed * ld * Rd)) :
    (if p then 4 * ((bn : ℝ) / bd) * ((Rn : ℝ) / Rd) else 0) +
        (bn : ℝ) / bd / 2 * ((S1 : ℝ) / 10 ^ 12) + (en : ℝ) / ed * ((S2 : ℝ) / 10 ^ 12) +
        (if q then (ln : ℝ) / ld * ((Rn : ℝ) / Rd) else 0) ≤ (T : ℝ) / 10 ^ 12 := by
  have hL1 : ((8 * bn * Rn * (ed * ld * U) : ℕ) : ℝ) =
      8 * (bn : ℝ) * Rn * (ed * ld * 10 ^ 12) := by
    unfold U
    push_cast
    ring
  have hL2 : ((2 * ln * Rn * (bd * ed * U) : ℕ) : ℝ) =
      2 * (ln : ℝ) * Rn * (bd * ed * 10 ^ 12) := by
    unfold U
    push_cast
    ring
  have e1 : 4 * ((bn : ℝ) / bd) * ((Rn : ℝ) / Rd) * (2 * bd * ed * ld * Rd * 10 ^ 12) =
      8 * ((bn : ℝ) / bd * bd) * ((Rn : ℝ) / Rd * Rd) * (ed * ld * 10 ^ 12) := by
    ring
  have e2 : (ln : ℝ) / ld * ((Rn : ℝ) / Rd) * (2 * bd * ed * ld * Rd * 10 ^ 12) =
      2 * ((ln : ℝ) / ld * ld) * ((Rn : ℝ) / Rd * Rd) * (bd * ed * 10 ^ 12) := by
    ring
  have c1 : ((8 * bn * Rn * (ed * ld * U) : ℕ) : ℝ) =
      4 * ((bn : ℝ) / bd) * ((Rn : ℝ) / Rd) * (2 * bd * ed * ld * Rd * 10 ^ 12) := by
    rw [hL1, e1, cast_div_mul bn hbd, cast_div_mul Rn hRd]
  have c2 : ((2 * ln * Rn * (bd * ed * U) : ℕ) : ℝ) =
      (ln : ℝ) / ld * ((Rn : ℝ) / Rd) * (2 * bd * ed * ld * Rd * 10 ^ 12) := by
    rw [hL2, e2, cast_div_mul ln hld, cast_div_mul Rn hRd]
  exact sea_real_core hbd hed hld hRd (ite_cast_eq c1) (ite_cast_eq c2) h

/-- The inequality of a step through the marked link over the real numbers, with the closing
term as a given multiple. -/
theorem g_real_core {kn kd rd S T C1 : ℕ} {r1 : ℝ} (hkd : 0 < kd) (hrd : 0 < rd)
    (h1 : (C1 : ℝ) = r1 * (2 * kd * rd * 10 ^ 12))
    (h : C1 + kn * rd * S ≤ T * (2 * kd * rd)) :
    r1 + 1 / 2 * ((kn : ℝ) / kd * ((S : ℝ) / 10 ^ 12)) ≤ (T : ℝ) / 10 ^ 12 := by
  have hkd' : (0 : ℝ) < kd := Nat.cast_pos.mpr hkd
  have hrd' : (0 : ℝ) < rd := Nat.cast_pos.mpr hrd
  have hc : (C1 : ℝ) + kn * rd * S ≤ T * (2 * kd * rd) := by
    exact_mod_cast h
  rw [h1] at hc
  have hD : (0 : ℝ) < 2 * kd * rd * 10 ^ 12 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hkd') hrd') (by norm_num)
  have e : (r1 + 1 / 2 * ((kn : ℝ) / kd * ((S : ℝ) / 10 ^ 12))) *
        (2 * kd * rd * 10 ^ 12) =
      r1 * (2 * kd * rd * 10 ^ 12) +
        ((kn : ℝ) / kd * kd) * ((S : ℝ) / 10 ^ 12 * 10 ^ 12) * rd := by
    ring
  have e' : (T : ℝ) / 10 ^ 12 * (2 * kd * rd * 10 ^ 12) =
      ((T : ℝ) / 10 ^ 12 * 10 ^ 12) * (2 * kd * rd) := by
    ring
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul kn hkd, div_unit_mul, div_unit_mul]
  linarith

/-- **The inequality of a step through the marked link over the real numbers.** -/
theorem g_real {kn kd rn rd S T : ℕ} {p : Prop} [Decidable p] (hkd : 0 < kd) (hrd : 0 < rd)
    (h : (if p then 8 * rn * (kd * U) else 0) + kn * rd * S ≤ T * (2 * kd * rd)) :
    (if p then 4 * ((rn : ℝ) / rd) else 0) + 1 / 2 * ((kn : ℝ) / kd * ((S : ℝ) / 10 ^ 12)) ≤
      (T : ℝ) / 10 ^ 12 := by
  have hL1 : ((8 * rn * (kd * U) : ℕ) : ℝ) = 8 * (rn : ℝ) * (kd * 10 ^ 12) := by
    unfold U
    push_cast
    ring
  have e1 : 4 * ((rn : ℝ) / rd) * (2 * kd * rd * 10 ^ 12) =
      8 * ((rn : ℝ) / rd * rd) * (kd * 10 ^ 12) := by
    ring
  have c1 : ((8 * rn * (kd * U) : ℕ) : ℝ) = 4 * ((rn : ℝ) / rd) * (2 * kd * rd * 10 ^ 12) := by
    rw [hL1, e1, cast_div_mul rn hrd]
  exact g_real_core hkd hrd (ite_cast_eq c1) h

/-! ## Section 5. The system on the links of the slice -/

set_option maxRecDepth 8000 in
/-- **THE SYSTEM OF THE STEPS OF THE SEA**, for the potential of a table that satisfies the
inequalities of the kernel with the target `a`. -/
theorem sea_system (g : Link3D M4) (a : Site3D M4) {bn bd en ed ln ld Rn Rd : ℕ}
    (hbd : 0 < bd) (hed : 0 < ed) (hld : 0 < ld) (hRd : 0 < Rd) (T : Tab)
    (hT : SeaOK g.2.val bn bd en ed ln ld T (relc g a 0) (relc g a 1) (relc g a 2) Rn Rd)
    {c : Site3D M4} {i : Link3D M4} (hi : i ∈ atS Finset.univ c) (hig : i ≠ g) :
    (if oth c i = a then 4 * ((bn : ℝ) / bd) * ((Rn : ℝ) / Rd) else 0) +
        (bn : ℝ) / bd / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, pot g T (oth c i) k +
        (en : ℝ) / ed * ∑ k ∈ (atS Finset.univ c).erase i, pot g T c k +
        (if c = a then (ln : ℝ) / ld * ((Rn : ℝ) / Rd) else 0) ≤ pot g T c i := by
  have h0 := hT (relc g c 0) (relc_lt g c 0) (relc g c 1) (relc_lt g c 1) (relc g c 2)
    (relc_lt g c 2) (mcode c i) (mcode_lt c i)
  have hng : ¬ isGA g.2.val (relc g c 0) (relc g c 1) (relc g c 2) (mcode c i) = true := by
    rw [isGA_false g hi hig]
    exact Bool.false_ne_true
  have hnat := h0.resolve_left hng
  unfold seaL seaR at hnat
  have hreal := sea_real hbd hed hld hRd hnat
  have hc1 : oth c i = a ↔
      (mv 0 (mcode c i) (relc g c 0) = relc g a 0 ∧
        mv 1 (mcode c i) (relc g c 1) = relc g a 1 ∧
        mv 2 (mcode c i) (relc g c 2) = relc g a 2) := by
    have h := site_eq_iff_relc g (oth c i) a
    rw [relc_oth g hi 0, relc_oth g hi 1, relc_oth g hi 2] at h
    exact h
  have hc2 := site_eq_iff_relc g c a
  have hk1 : (0 : ℝ) ≤ (bn : ℝ) / bd / 2 :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hk2 : (0 : ℝ) ≤ (en : ℝ) / ed := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (sum_pot_next_le g T hi) hk1
  have h4 := mul_le_mul_of_nonneg_left (sum_pot_erase_le g T hi) hk2
  rw [ite_iff hc1, ite_iff hc2]
  exact le_trans (add_le_add (add_le_add (add_le_add le_rfl h3) h4) le_rfl) hreal

set_option maxRecDepth 8000 in
/-- The system of a step through the marked link at a site with given coordinates and code. -/
theorem g_system_at (g : Link3D M4) (a : Site3D M4) {kn kd rn rd : ℕ} (hkd : 0 < kd)
    (hrd : 0 < rd) (T Tlow : Tab) {c : Site3D M4} (hc : g ∈ atS Finset.univ c)
    {x0 x1 x2 j : ℕ} (hx0 : relc g c 0 = x0) (hx1 : relc g c 1 = x1) (hx2 : relc g c 2 = x2)
    (hj : mcode c g = j)
    (hnat : gL g.2.val kn kd rn rd Tlow (relc g a 0) (relc g a 1) (relc g a 2) x0 x1 x2 j ≤
      tvA g.2.val T x0 x1 x2 j * (2 * kd * rd)) :
    (if oth c g = a then 4 * ((rn : ℝ) / rd) else 0) +
        1 / 2 * ((kn : ℝ) / kd *
          ∑ k ∈ (atS Finset.univ (oth c g)).erase g, pot g Tlow (oth c g) k) ≤
      pot g T c g := by
  subst hx0 hx1 hx2 hj
  unfold gL at hnat
  have hreal := g_real hkd hrd hnat
  have hc1 : oth c g = a ↔
      (mv 0 (mcode c g) (relc g c 0) = relc g a 0 ∧
        mv 1 (mcode c g) (relc g c 1) = relc g a 1 ∧
        mv 2 (mcode c g) (relc g c 2) = relc g a 2) := by
    have h := site_eq_iff_relc g (oth c g) a
    rw [relc_oth g hc 0, relc_oth g hc 1, relc_oth g hc 2] at h
    exact h
  have hk : (0 : ℝ) ≤ (kn : ℝ) / kd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_pot_next_le g Tlow hc) hk) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ite_iff hc1]
  exact le_trans (add_le_add le_rfl h3) hreal

set_option maxRecDepth 8000 in
/-- **THE SYSTEM OF THE STEPS THROUGH THE MARKED LINK**, for the potentials of two tables that
satisfy the inequalities of the kernel with the target `a`. -/
theorem g_system (g : Link3D M4) (a : Site3D M4) {kn kd rn rd : ℕ} (hkd : 0 < kd)
    (hrd : 0 < rd) (T Tlow : Tab)
    (hT : GOK g.2.val kn kd rn rd T Tlow (relc g a 0) (relc g a 1) (relc g a 2))
    {c : Site3D M4} (hc : g ∈ atS Finset.univ c) :
    (if oth c g = a then 4 * ((rn : ℝ) / rd) else 0) +
        1 / 2 * ((kn : ℝ) / kd *
          ∑ k ∈ (atS Finset.univ (oth c g)).erase g, pot g Tlow (oth c g) k) ≤
      pot g T c g := by
  have hends : g.1 = c ∨ far g = c := by
    unfold atS at hc
    exact (Finset.mem_filter.mp hc).2
  rcases hends with h | h
  · subst h
    have hj : mcode g.1 g = 2 * g.2.val := by
      unfold mcode
      rw [moveOf_base_self]
      exact code_fwd g.2
    exact g_system_at g a hkd hrd T Tlow hc (relc_base g 0) (relc_base g 1) (relc_base g 2)
      hj hT.1
  · subst h
    have hj : mcode (far g) g = 2 * g.2.val + 1 := by
      unfold mcode
      rw [moveOf_far_self]
      exact code_bwd g.2
    exact g_system_at g a hkd hrd T Tlow hc (relc_far g 0) (relc_far g 1) (relc_far g 2)
      hj hT.2

/-! ## Section 6. The start of `X` at the marked link -/

set_option maxRecDepth 8000 in
/-- A sum over the links at a site, by the sum over the six moves. -/
theorem sum_links_le_sum_all (c : Site3D M4) (f : Move → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k ∈ atS Finset.univ c, f (moveOf ((k, stB c k) : Step M4)) ≤ ∑ m : Move, f m := by
  have hinj : ∀ k ∈ atS Finset.univ c, ∀ k' ∈ atS Finset.univ c,
      moveOf ((k, stB c k) : Step M4) = moveOf ((k', stB c k') : Step M4) → k = k' :=
    fun k hk k' hk' h ↦ moveOf_stepB_inj hk hk' h
  have himg : ∑ m ∈ (atS Finset.univ c).image (fun k ↦ moveOf ((k, stB c k) : Step M4)), f m =
      ∑ k ∈ atS Finset.univ c, f (moveOf ((k, stB c k) : Step M4)) :=
    Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hf m

set_option maxRecDepth 8000 in
/-- **The sum of the potential over all the links at a site** is at most the sum of the table
over the six codes. -/
theorem sum_pot_all_le (g : Link3D M4) (T : Tab) (c : Site3D M4) :
    ∑ k ∈ atS Finset.univ c, pot g T c k ≤
      ((sumAll (fun j ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j) : ℕ) : ℝ) /
        10 ^ 12 := by
  have h := sum_links_le_sum_all c
    (fun m ↦ ((tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) (code m) : ℕ) : ℝ) /
      10 ^ 12)
    (fun m ↦ by positivity)
  have e1 : ∑ m : Move,
        ((tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) (code m) : ℕ) : ℝ) / 10 ^ 12 =
      ((sumAll (fun j ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j) : ℕ) : ℝ) /
        10 ^ 12 := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / 10 ^ 12)
      (sum_code (fun j ↦ tvA g.2.val T (relc g c 0) (relc g c 1) (relc g c 2) j))
  exact le_of_le_of_eq h e1

/-- The number of a start over the real numbers. -/
theorem start_real {i4n i4d S D1n : ℕ} (hd : 0 < i4d)
    (h : i4n * S * 10 ^ 9 ≤ D1n * (i4d * U)) :
    (i4n : ℝ) / i4d * ((S : ℝ) / 10 ^ 12) ≤ (D1n : ℝ) / 10 ^ 9 := by
  have hd' : (0 : ℝ) < i4d := Nat.cast_pos.mpr hd
  have hc : (i4n : ℝ) * S * 10 ^ 9 ≤ D1n * (i4d * 10 ^ 12) := by
    unfold U at h
    exact_mod_cast h
  have hD : (0 : ℝ) < i4d * 10 ^ 12 * 10 ^ 9 :=
    mul_pos (mul_pos hd' (by norm_num)) (by norm_num)
  have e : (i4n : ℝ) / i4d * ((S : ℝ) / 10 ^ 12) * (i4d * 10 ^ 12 * 10 ^ 9) =
      ((i4n : ℝ) / i4d * i4d) * ((S : ℝ) / 10 ^ 12 * 10 ^ 12) * 10 ^ 9 := by
    ring
  have e' : (D1n : ℝ) / 10 ^ 9 * (i4d * 10 ^ 12 * 10 ^ 9) =
      ((D1n : ℝ) / 10 ^ 9 * 10 ^ 9) * (i4d * 10 ^ 12) := by
    ring
  have e9 : (D1n : ℝ) / 10 ^ 9 * 10 ^ 9 = D1n := div_mul_cancel₀ _ (by norm_num)
  refine le_of_mul_le_mul_right ?_ hD
  rw [e, e', cast_div_mul i4n hd, div_unit_mul, e9]
  exact hc

set_option maxRecDepth 8000 in
/-- **THE START OF `X`.** With the number of the start of the kernel, the sum of the potential
with the target at the base of the marked link over the links at its far site, times
`1 / (4 − θ) = i4n / i4d`, is at most the density `D1n / 10⁹`. -/
theorem start_X (g : Link3D M4) (A1 : Tab) {i4n i4d D1n : ℕ} (hd : 0 < i4d)
    (h : i4n * sOne g.2.val A1 * 10 ^ 9 ≤ D1n * (i4d * U)) :
    (i4n : ℝ) / i4d * ∑ i ∈ atS Finset.univ (far g), pot g A1 (far g) i ≤
      (D1n : ℝ) / 10 ^ 9 := by
  have h1 := sum_pot_all_le g A1 (far g)
  have e0 : relc g (far g) 0 = un g.2.val 0 := relc_far g 0
  have e1 : relc g (far g) 1 = un g.2.val 1 := relc_far g 1
  have e2 : relc g (far g) 2 = un g.2.val 2 := relc_far g 2
  rw [e0, e1, e2] at h1
  have h2 : (i4n : ℝ) / i4d * (((sOne g.2.val A1 : ℕ) : ℝ) / 10 ^ 12) ≤ (D1n : ℝ) / 10 ^ 9 :=
    start_real hd h
  have hk : (0 : ℝ) ≤ (i4n : ℝ) / i4d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_left h1 hk) h2

end

end Aperanton.PotentialsOfTheTablesOnTheLinks4D
