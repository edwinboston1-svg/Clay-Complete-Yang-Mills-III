/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthsFourAndSixOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D
import Aperanton.EntriesOfTheSumOfSquaresFromTheCovarianceRulesOfSU2OnTheSlice4D

/-!
# Ceilings of the entries of the pairs of the cycles of the lengths four and six

## What it binds
`descs`, `walkD`, `freeD`, `plaqD`, `codesD`, `tcodesD`, `maskD` of the family of the cycles of
the lengths four and six on the slice of side four; the entries of root 2038
(`su2_sq_cov_walk_le`, `su2_sq_cov_square_le`, `su2_sq_cov_square_one_link_le`,
`su2_sq_cov_square_two_links_le`, `sq_cov_le_mul_of_sq_le`, the two second moments);
`spinLevel_one_le` of root 1999; `spatW`, `wilsonP`, `sliceHaar3D`.

## The statement it supplies
For SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957`, `t` the level of the spin one half at
`β`, `q = qTot β` the total of the slice, and `entry β g g′` the square of
`q ⟨χ_g χ_g′⟩ − ⟨χ_g⟩ ⟨χ_g′⟩`: for every two members `d`, `d′` of the family,

    t^{|d|} t^{|d′|} · entry β (walkD d) (walkD d′)   ≤   pairN d d′ / 10⁴⁴ · q⁴

(`pair_le`), with `pairN d d′` a natural number computed from the two descriptors: the weight
`tN` of the two lengths times the smaller of `b1N d d′` and `b1N d′ d`. The number `b1N d d′` is
the ceiling with `d` as the peeled member, in the units `10⁻²⁴`: for a square `d`, the square
rule by the number `sHit d d′` of its links that `d′` holds (`0.06485²`, `0.15925²`, `0.41605²`
at zero, one, two; with no rule from three on); for another member, the walk rule
`(2 (0.5251)^k)²` at the number `k = kOff d d′` of its free links that `d′` does not hold (with
no rule at `k = 0`); each times the second moment of `d′` at its upper end `m2N d′`.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the sum over the pairs in `centred_le_of_expansion_posType`
(root 2026) is at most the sum of the numbers `pairN` over `10⁴⁴`, a sum of natural numbers
that the kernel evaluates.

## What it proves
* `level_one_window_le`: `t ≤ 0.161882` on the window.
* `m2_le`: the second moment of a member is at most `m2N d / 10¹²` times the total.
* `entry_le_walk`, `entry_le_square`, `entry_le_triv`, `entry_le_b1N`: the ceilings of an entry.
* `weight_le`, `pair_le`: the weight of two lengths and the weighted entry.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairCeilingsFourSix4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D (sqLinks mem_sqLinks)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP ballot_tab)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SecondMomentOfAFamily4D (walkVal_update_of_not_mem)
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.GramEntriesFromTheRules4D
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulPCF (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The numbers -/

/-- A descriptor of a square: four moves and one free position. -/
def isP (d : Desc) : Bool := d.mvs.length == 4 && d.fr.length == 1

/-- The second moment of a walk with `k` free links at its upper end,
`1 + 3 (0.2035)^k`, in the units `10⁻¹²` and rounded up, at `k = 2, 3, 4`. -/
def m2W : ℕ → ℕ
  | 2 => 1124236750000
  | 3 => 1025282178625
  | 4 => 1005144923351
  | _ => 4000000000000

/-- The second moment of a member at its upper end, in the units `10⁻¹²`: `1.0747` for a
square. -/
def m2N (d : Desc) : ℕ := if isP d then 1074700000000 else m2W d.fr.length

/-- The square rule by the number of common links, in the units `10⁻¹²`: `0.06485²`,
`0.15925²`, `0.41605²`, and the value with no rule from three on. -/
def omSel : ℕ → ℕ → ℕ
  | 0, _ => 4205522500
  | 1, _ => 25360562500
  | 2, _ => 173097602500
  | _, m => m

/-- The walk rule `(2 (0.5251)^k)²` by the number `k` of free links off the other member, in
the units `10⁻¹²` and rounded up; the value with no rule at `k = 0`. -/
def wSel : ℕ → ℕ → ℕ
  | 0, m => m
  | 1, m => min 1102920040000 m
  | 2, _ => 304108153659
  | 3, _ => 83851744250
  | _, _ => 23120442281

/-- The number of the links of `d` that `d'` holds. -/
def sHit (d d' : Desc) : ℕ := (codesD d).countP fun c ↦ (maskD d').testBit c

/-- The number of the free links of `d` that `d'` does not hold. -/
def kOff (d d' : Desc) : ℕ := (tcodesD d).countP fun c ↦ !(maskD d').testBit c

/-- The ceiling of the entry of two members with the first peeled, in the units `10⁻²⁴`. -/
def b1N (d d' : Desc) : ℕ :=
  (if isP d then omSel (sHit d d') (m2N d) else wSel (kOff d d') (m2N d)) * m2N d'

/-- The weight `t^e` at `t = 0.161882`, in the units `10⁻²⁰` and rounded up, at
`e = 8, 10, 12`. -/
def tN : ℕ → ℕ
  | 8 => 47161595663088
  | 10 => 1235906491135
  | 12 => 32387895986
  | _ => 100000000000000000000

/-- The ceiling of the weighted entry of two members, in the units `10⁻⁴⁴`. -/
def pairN (d d' : Desc) : ℕ := tN (d.mvs.length + d'.mvs.length) * min (b1N d d') (b1N d' d)

theorem pairN_comm (d d' : Desc) : pairN d d' = pairN d' d := by
  unfold pairN
  rw [Nat.add_comm, Nat.min_comm]

theorem m2N_of_isP {d : Desc} (h : isP d = true) : m2N d = 1074700000000 := by
  simp [m2N, h]

theorem m2N_of_not_isP {d : Desc} (h : isP d = false) : m2N d = m2W d.fr.length := by
  simp [m2N, h]

theorem omSel_ge_three {s : ℕ} (h : 3 ≤ s) (m : ℕ) : omSel s m = m := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 3 := ⟨s - 3, by omega⟩
  rfl

theorem wSel_ge_four {k : ℕ} (h : 4 ≤ k) (m : ℕ) : wSel k m = 23120442281 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  rfl

/-! ## Section 2. The members by their kind -/

theorem mem_descs_cases {d : Desc} (hd : d ∈ descs) : d ∈ descsP ∨ d ∈ descsL ∨ d ∈ descsH := by
  rcases List.mem_append.mp hd with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

theorem shape_of_mem_descsP {d : Desc} (hd : d ∈ descsP) :
    d.mvs.length = 4 ∧ d.fr.length = 1 := by
  have h := List.all_eq_true.mp descsP_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_, h.2⟩
  rcases h.1 with h1 | h1 | h1 <;> rw [h1] <;> rfl

theorem shape_of_mem_descsL {d : Desc} (hd : d ∈ descsL) :
    d.mvs.length = 4 ∧ d.fr.length = 4 := by
  have h := List.all_eq_true.mp descsL_shape d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem shape_of_mem_descsH {d : Desc} (hd : d ∈ descsH) :
    d.mvs.length = 6 ∧ (d.fr.length = 2 ∨ d.fr.length = 3 ∨ d.fr.length = 4) := by
  have h := List.all_eq_true.mp descsH_shape d hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem isP_of_mem_descsP {d : Desc} (hd : d ∈ descsP) : isP d = true := by
  obtain ⟨h1, h2⟩ := shape_of_mem_descsP hd
  unfold isP
  rw [h1, h2]
  rfl

theorem isP_of_mem_descsL {d : Desc} (hd : d ∈ descsL) : isP d = false := by
  obtain ⟨h1, h2⟩ := shape_of_mem_descsL hd
  unfold isP
  rw [h1, h2]
  rfl

theorem isP_of_mem_descsH {d : Desc} (hd : d ∈ descsH) : isP d = false := by
  obtain ⟨h1, -⟩ := shape_of_mem_descsH hd
  unfold isP
  rw [h1]
  rfl

/-- A member that is not a square has two, three or four free links. -/
theorem fr_length_of_not_isP {d : Desc} (hd : d ∈ descs) (h : isP d = false) :
    d.fr.length = 2 ∨ d.fr.length = 3 ∨ d.fr.length = 4 := by
  rcases mem_descs_cases hd with hP | hL | hH
  · rw [isP_of_mem_descsP hP] at h
    exact absurd h (by decide)
  · exact Or.inr (Or.inr (shape_of_mem_descsL hL).2)
  · exact (shape_of_mem_descsH hH).2

theorem mvs_length_of_mem {d : Desc} (hd : d ∈ descs) : d.mvs.length = 4 ∨ d.mvs.length = 6 := by
  rcases mem_descs_cases hd with hP | hL | hH
  · exact Or.inl (shape_of_mem_descsP hP).1
  · exact Or.inl (shape_of_mem_descsL hL).1
  · exact Or.inr (shape_of_mem_descsH hH).1

/-! ## Section 3. The total, the entry, the level and the second moments -/

/-- The total of the slice of side four at Wilson's weight. -/
def qTot (β : ℝ) : ℝ := ∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)

/-- The entry of two walks in the sum of squares: the square of
`q ⟨χ_g χ_g′⟩ − ⟨χ_g⟩ ⟨χ_g′⟩`. -/
def entry (β : ℝ) (g g' : List (Step M4)) : ℝ :=
  ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
        ∫ V, χ (walkVal g V) * χ (walkVal g' V) * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4) -
      (∫ V, χ (walkVal g V) * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
        ∫ V, χ (walkVal g' V) * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 2

theorem even_side : ∀ a : Fin 3, 2 ∣ M4 a := fun _ ↦ dvd_mul_right 2 2

theorem three_le_side : ∀ a : Fin 3, 3 ≤ M4 a := fun _ ↦ by norm_num

theorem qTot_nonneg (β : ℝ) : 0 ≤ qTot β :=
  integral_nonneg fun V ↦ weight_nonneg SU2Group (fun p x ↦ (wilsonP_pos β p x).le) V

theorem continuous_chi_walk (g : List (Step M4)) :
    Continuous fun V : Link3D M4 → SU2Group ↦ χ (walkVal g V) :=
  (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal g)

theorem entry_comm (β : ℝ) (g g' : List (Step M4)) : entry β g g' = entry β g' g := by
  have e : (fun V : Link3D M4 → SU2Group ↦
      χ (walkVal g V) * χ (walkVal g' V) * spatW SU2Group (wilsonP χ β) V) = fun V ↦
      χ (walkVal g' V) * χ (walkVal g V) * spatW SU2Group (wilsonP χ β) V := by
    funext V
    ring
  unfold entry
  rw [e]
  ring

/-- The level of the spin one half is at most `0.161882` on `0 ≤ κ ≤ 0.32957`. -/
theorem level_one_window_le {κ : ℝ} (h0 : 0 ≤ κ) (h : κ ≤ 32957 / 100000) :
    spinLevel 1 κ ≤ 161882 / 1000000 :=
  spinLevel_one_le (K := 14) h0 h (by norm_num)
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])
    (by norm_num [tiltPoly, Finset.sum_range_succ, ballot_tab, Nat.factorial])

theorem m2W_ge {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    1 + 3 * (2035 / 10000 : ℝ) ^ k ≤ (m2W k : ℝ) / 10 ^ 12 := by
  rcases hk with rfl | rfl | rfl <;> norm_num [m2W]

/-- **The second moment of a member of the family** is at most `m2N d / 10¹²` times the
total. -/
theorem m2_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d : Desc}
    (hd : d ∈ descs) :
    ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ (m2N d : ℝ) / 10 ^ 12 * qTot β := by
  have hg := good_of_mem hd
  by_cases hP : isP d = true
  · have hP' : d ∈ descsP := by
      rcases mem_descs_cases hd with h | h | h
      · exact h
      · rw [isP_of_mem_descsL h] at hP
        exact absurd hP (by decide)
      · rw [isP_of_mem_descsH h] at hP
        exact absurd hP (by decide)
    have h := su2_integral_square_sq_le_total even_side three_le_side hβ1 hβ2 (plaqD d)
    simp only [walkVal_walkD_of_mem_descsP hP']
    rw [m2N_of_isP hP]
    unfold qTot
    refine h.trans (le_of_eq ?_)
    norm_num
  · have hP0 : isP d = false := by
      cases h : isP d
      · rfl
      · exact absurd h hP
    have hnd : (((walkD d).map Prod.fst).filter (· ∈ freeD d)).Nodup :=
      (nodup_links_walkD hg).filter _
    have h := su2_integral_walk_sq_le_total even_side hβ1 hβ2 (mutuallyFree_freeD hg) hnd
      (fun e he ↦ freeD_subset he)
    rw [card_freeD hg] at h
    rw [m2N_of_not_isP hP0]
    unfold qTot
    exact h.trans (mul_le_mul_of_nonneg_right (m2W_ge (fr_length_of_not_isP hd hP0))
      (qTot_nonneg β))

/-! ## Section 4. The ceilings of an entry -/

/-- **The entry of two members with no rule.** -/
theorem entry_le_triv {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs) :
    entry β (walkD d) (walkD d') ≤
      (m2N d : ℝ) / 10 ^ 12 * ((m2N d' : ℝ) / 10 ^ 12) * qTot β ^ 4 :=
  sq_cov_le_mul_of_sq_le SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) (continuous_chi_walk (walkD d))
    (continuous_chi_walk (walkD d')) (m2_le hβ1 hβ2 hd) (m2_le hβ1 hβ2 hd')

/-- A member free of a link does not change with it. -/
theorem chi_walkD_update {d' : Desc} (hg' : goodD d' = true) {e : Link3D M4}
    (he : (maskD d').testBit (lcode e) = false) (V : Link3D M4 → SU2Group) (x : SU2Group) :
    χ (walkVal (walkD d') (Function.update V e x)) = χ (walkVal (walkD d') V) := by
  have h2 : e ∉ (walkD d').map Prod.fst := by
    intro hmem
    have h3 := (mem_walkD_iff_testBit hg' e).mp hmem
    rw [maskD, h3] at he
    exact absurd he (by decide)
  rw [walkVal_update_of_not_mem h2]

/-- **The entry of two members by the walk rule**: with `k` the number of the free links of the
first that the second does not hold, at most `(2 (0.5251)^k)²` times the second moment of the
second. -/
theorem entry_le_walk {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs) :
    entry β (walkD d) (walkD d') ≤
      (2 * (5251 / 10000) ^ kOff d d') ^ 2 * ((m2N d' : ℝ) / 10 ^ 12) * qTot β ^ 4 := by
  have hg := good_of_mem hd
  have hg' := good_of_mem hd'
  obtain ⟨-, -, -, -, -, -, -, h7, h8, -⟩ := goodD_spec hg
  have hk : kOff d d' =
      ((tcodesD d).filter fun c ↦ !(maskD d').testBit c).length := List.countP_eq_length_filter
  have hsub : linksIn (walkD d) ((tcodesD d).filter fun c ↦ !(maskD d').testBit c) ⊆
      freeD d := by
    intro e he
    exact mem_linksIn.mpr ⟨(mem_linksIn.mp he).1, (List.mem_filter.mp (mem_linksIn.mp he).2).1⟩
  have hT := mutuallyFree_mono hsub (mutuallyFree_freeD hg)
  have hcard : (linksIn (walkD d) ((tcodesD d).filter fun c ↦ !(maskD d').testBit c)).card =
      ((tcodesD d).filter fun c ↦ !(maskD d').testBit c).length :=
    card_linksIn (map_lcode_walkD hg) (h7.filter _) (fun c hc ↦ h8 c (List.mem_filter.mp hc).1)
  have hnd : (((walkD d).map Prod.fst).filter
      (· ∈ linksIn (walkD d) ((tcodesD d).filter fun c ↦ !(maskD d').testBit c))).Nodup :=
    (nodup_links_walkD hg).filter _
  have hH : ∀ e ∈ linksIn (walkD d) ((tcodesD d).filter fun c ↦ !(maskD d').testBit c),
      ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
        χ (walkVal (walkD d') (Function.update V e x)) = χ (walkVal (walkD d') V) := by
    intro e he V x
    have h1 := (List.mem_filter.mp (mem_linksIn.mp he).2).2
    exact chi_walkD_update hg' (by simpa using h1) V x
  have hrule := su2_sq_cov_walk_le even_side hβ1 hβ2 hT hnd (fun e he ↦ (mem_linksIn.mp he).1)
    (continuous_chi_walk (walkD d')) hH
  rw [hcard, ← hk] at hrule
  have hm := m2_le hβ1 hβ2 hd'
  have hq := qTot_nonneg β
  unfold entry
  unfold qTot at hm hq ⊢
  refine hrule.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (pow_nonneg hq 3))
    (sq_nonneg (2 * (5251 / 10000 : ℝ) ^ kOff d d'))
  refine h3.trans (le_of_eq ?_)
  ring

/-- Four truth values with none true. -/
theorem count_zero_spec : ∀ b0 b1 b2 b3 : Bool, [b0, b1, b2, b3].countP id = 0 →
    ∀ i : Fin 4, ![b0, b1, b2, b3] i = false := by
  decide

/-- Four truth values with one true. -/
theorem count_one_spec : ∀ b0 b1 b2 b3 : Bool, [b0, b1, b2, b3].countP id = 1 →
    ∃ j : Fin 4, ∀ i : Fin 4, i ≠ j → ![b0, b1, b2, b3] i = false := by
  decide

/-- Four truth values with two true. -/
theorem count_two_spec : ∀ b0 b1 b2 b3 : Bool, [b0, b1, b2, b3].countP id = 2 →
    ∃ j₁ j₂ : Fin 4, j₁ ≠ j₂ ∧ ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ![b0, b1, b2, b3] i = false := by
  decide

theorem vec4_apply (f : Fin 4 → Bool) (i : Fin 4) : ![f 0, f 1, f 2, f 3] i = f i := by
  fin_cases i <;> rfl

/-- **The entry of a square and a member by the square rules**: by the number of the links of
the square that the member holds. -/
theorem entry_le_square {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hP : d ∈ descsP) (hd' : d' ∈ descs) :
    entry β (walkD d) (walkD d') ≤
      (omSel (sHit d d') (m2N d) : ℝ) / 10 ^ 12 * ((m2N d' : ℝ) / 10 ^ 12) * qTot β ^ 4 := by
  have hd := mem_descs_of_mem_descsP hP
  have hg := good_of_mem hd
  have hg' := good_of_mem hd'
  have hm := m2_le hβ1 hβ2 hd'
  have hq := qTot_nonneg β
  -- the truth value of a link of the square on the other member
  have hfree : ∀ i : Fin 4, (maskD d').testBit (lcode (plaqLinks3D (plaqD d) i)) = false →
      ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
        χ (walkVal (walkD d') (Function.update V (plaqLinks3D (plaqD d) i) x)) =
          χ (walkVal (walkD d') V) := fun i hi V x ↦ chi_walkD_update hg' hi V x
  have hcodes : codesD d = [plaqLinks3D (plaqD d) 0, plaqLinks3D (plaqD d) 1,
      plaqLinks3D (plaqD d) 2, plaqLinks3D (plaqD d) 3].map lcode := by
    rw [← map_lcode_walkD hg, ← links_walkD_of_mem_descsP hP, List.map_map]
    rfl
  have hs : sHit d d' = [(maskD d').testBit (lcode (plaqLinks3D (plaqD d) 0)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 1)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 2)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 3))].countP id := by
    rw [sHit, hcodes]
    simp only [List.countP_cons, List.countP_nil, List.map_cons, List.map_nil, id]
  have hvec : ∀ i : Fin 4, ![(maskD d').testBit (lcode (plaqLinks3D (plaqD d) 0)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 1)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 2)),
      (maskD d').testBit (lcode (plaqLinks3D (plaqD d) 3))] i =
        (maskD d').testBit (lcode (plaqLinks3D (plaqD d) i)) :=
    fun i ↦ vec4_apply (fun i ↦ (maskD d').testBit (lcode (plaqLinks3D (plaqD d) i))) i
  -- the entry in the form of the rules
  have hform : entry β (walkD d) (walkD d') =
      ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) *
          ∫ V, χ (plaquetteHolonomy3D V (plaqD d)) * χ (walkVal (walkD d') V) *
            spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4) -
        (∫ V, χ (plaquetteHolonomy3D V (plaqD d)) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4)) *
          ∫ V, χ (walkVal (walkD d') V) * spatW SU2Group (wilsonP χ β) V
            ∂(sliceHaar3D SU2Group M4)) ^ 2 := by
    unfold entry
    simp only [walkVal_walkD_of_mem_descsP hP]
  -- from a rule with the constant `ω` to the ceiling `ω² m′ q⁴`
  have hstep : ∀ ω : ℝ, entry β (walkD d) (walkD d') ≤ ω ^ 2 *
      ((∫ V, spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M4)) ^ 3 *
        ∫ V, χ (walkVal (walkD d') V) ^ 2 * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M4)) →
      entry β (walkD d) (walkD d') ≤ ω ^ 2 * ((m2N d' : ℝ) / 10 ^ 12) * qTot β ^ 4 := by
    intro ω h
    unfold qTot at hm hq ⊢
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (pow_nonneg hq 3))
      (sq_nonneg ω)
    refine (h.trans h3).trans (le_of_eq ?_)
    ring
  obtain h0 | h1 | h2 | h3 : sHit d d' = 0 ∨ sHit d d' = 1 ∨ sHit d d' = 2 ∨ 3 ≤ sHit d d' := by
    omega
  · -- no common link
    have hall := count_zero_spec _ _ _ _ (hs ▸ h0)
    have hH : ∀ e ∈ sqLinks (plaqD d), ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
        χ (walkVal (walkD d') (Function.update V e x)) = χ (walkVal (walkD d') V) := by
      intro e he V x
      obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
      exact hfree i ((hvec i).symm.trans (hall i)) V x
    have hrule := su2_sq_cov_square_le even_side three_le_side hβ1 hβ2 (plaqD d)
      (continuous_chi_walk (walkD d')) hH
    rw [← hform] at hrule
    have h := hstep _ hrule
    rw [h0]
    refine h.trans (le_of_eq ?_)
    norm_num [omSel]
  · -- one common link
    obtain ⟨j, hj⟩ := count_one_spec _ _ _ _ (hs ▸ h1)
    have hH : ∀ i : Fin 4, i ≠ j → ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
        χ (walkVal (walkD d') (Function.update V (plaqLinks3D (plaqD d) i) x)) =
          χ (walkVal (walkD d') V) :=
      fun i hi V x ↦ hfree i ((hvec i).symm.trans (hj i hi)) V x
    have hrule := su2_sq_cov_square_one_link_le even_side three_le_side hβ1 hβ2 (plaqD d) j
      (continuous_chi_walk (walkD d')) hH
    rw [← hform] at hrule
    have h := hstep _ hrule
    rw [h1]
    refine h.trans (le_of_eq ?_)
    norm_num [omSel]
  · -- two common links
    obtain ⟨j₁, j₂, hj12, hj⟩ := count_two_spec _ _ _ _ (hs ▸ h2)
    have hH : ∀ i : Fin 4, i ≠ j₁ → i ≠ j₂ → ∀ (V : Link3D M4 → SU2Group) (x : SU2Group),
        χ (walkVal (walkD d') (Function.update V (plaqLinks3D (plaqD d) i) x)) =
          χ (walkVal (walkD d') V) :=
      fun i hi1 hi2 V x ↦ hfree i ((hvec i).symm.trans (hj i hi1 hi2)) V x
    have hrule := su2_sq_cov_square_two_links_le even_side three_le_side hβ1 hβ2 (plaqD d) hj12
      (continuous_chi_walk (walkD d')) hH
    rw [← hform] at hrule
    have h := hstep _ hrule
    rw [h2]
    refine h.trans (le_of_eq ?_)
    norm_num [omSel]
  · -- three or four common links: no rule
    rw [omSel_ge_three h3]
    exact entry_le_triv hβ1 hβ2 hd hd'

theorem two_level_sq_le {k : ℕ} (hk : 4 ≤ k) :
    (2 * (5251 / 10000 : ℝ) ^ k) ^ 2 ≤ 23120442281 / 10 ^ 12 := by
  have h1 : (5251 / 10000 : ℝ) ^ k ≤ (5251 / 10000 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h0 : (0 : ℝ) ≤ (5251 / 10000 : ℝ) ^ k := by positivity
  calc (2 * (5251 / 10000 : ℝ) ^ k) ^ 2 ≤ (2 * (5251 / 10000 : ℝ) ^ 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ 23120442281 / 10 ^ 12 := by norm_num

/-- **The ceiling of an entry with the first member peeled.** -/
theorem entry_le_b1N {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs) :
    entry β (walkD d) (walkD d') ≤ (b1N d d' : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have hm0 : (0 : ℝ) ≤ (m2N d' : ℝ) / 10 ^ 12 := by positivity
  rcases mem_descs_cases hd with hP | hL | hH
  · have h := entry_le_square hβ1 hβ2 hP hd'
    rw [b1N, isP_of_mem_descsP hP]
    simp only [↓reduceIte]
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  all_goals
    have hnp : isP d = false := by
      first
        | exact isP_of_mem_descsL hL
        | exact isP_of_mem_descsH hH
    have hw := entry_le_walk hβ1 hβ2 hd hd'
    have ht := entry_le_triv hβ1 hβ2 hd hd'
    have hfin : ∀ c : ℝ, entry β (walkD d) (walkD d') ≤
        c * ((m2N d' : ℝ) / 10 ^ 12) * qTot β ^ 4 →
        c ≤ (wSel (kOff d d') (m2N d) : ℝ) / 10 ^ 12 →
        entry β (walkD d) (walkD d') ≤ (b1N d d' : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
      intro c h1 h2
      rw [b1N, hnp]
      simp only [Bool.false_eq_true, ↓reduceIte]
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
      rcases le_total (1102920040000 : ℕ) (m2N d) with hle | hle
      · refine hfin _ hw ?_
        rw [h1]
        have e : wSel 1 (m2N d) = 1102920040000 := Nat.min_eq_left hle
        rw [e]
        norm_num
      · refine hfin _ ht (le_of_eq ?_)
        rw [h1]
        have e : wSel 1 (m2N d) = m2N d := Nat.min_eq_right hle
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

/-! ## Section 5. The weighted entry -/

theorem tN_ge {e : ℕ} (he : e = 8 ∨ e = 10 ∨ e = 12) :
    (161882 / 1000000 : ℝ) ^ e ≤ (tN e : ℝ) / 10 ^ 20 := by
  rcases he with rfl | rfl | rfl <;> norm_num [tN]

/-- **The weight of two members.** -/
theorem weight_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descs) (hd' : d' ∈ descs) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length ≤
      (tN (d.mvs.length + d'.mvs.length) : ℝ) / 10 ^ 20 := by
  have h0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg (by linarith)
  have hτ : spinLevel 1 β ≤ 161882 / 1000000 := level_one_window_le (by linarith) hβ2
  rw [length_walkD, length_walkD, ← pow_add]
  have he : d.mvs.length + d'.mvs.length = 8 ∨ d.mvs.length + d'.mvs.length = 10 ∨
      d.mvs.length + d'.mvs.length = 12 := by
    rcases mvs_length_of_mem hd with h | h <;> rcases mvs_length_of_mem hd' with h' | h' <;>
      omega
  exact (pow_le_pow_left₀ h0 hτ _).trans (tN_ge he)

/-- **The weighted entry of two members of the family** is at most `pairN d d′ / 10⁴⁴` times
the fourth power of the total. -/
theorem pair_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d d' : Desc}
    (hd : d ∈ descs) (hd' : d' ∈ descs) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length *
        entry β (walkD d) (walkD d') ≤ (pairN d d' : ℝ) / 10 ^ 44 * qTot β ^ 4 := by
  have hw := weight_le hβ1 hβ2 hd hd'
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have h1 := entry_le_b1N hβ1 hβ2 hd hd'
  have h2 := entry_le_b1N hβ1 hβ2 hd' hd
  rw [entry_comm] at h2
  have he0 : 0 ≤ entry β (walkD d) (walkD d') := by
    unfold entry
    exact sq_nonneg _
  have hmin : entry β (walkD d) (walkD d') ≤
      ((min (b1N d d') (b1N d' d) : ℕ) : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
    rcases le_total (b1N d d') (b1N d' d) with hle | hle
    · rw [Nat.min_eq_left hle]
      exact h1
    · rw [Nat.min_eq_right hle]
      exact h2
  have h0 : 0 ≤ spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length := by
    have ht : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg (by linarith)
    positivity
  have hB : (0 : ℝ) ≤ ((min (b1N d d') (b1N d' d) : ℕ) : ℝ) / 10 ^ 24 * qTot β ^ 4 :=
    mul_nonneg (by positivity) hq4
  refine (mul_le_mul hw hmin he0 (by positivity)).trans (le_of_eq ?_)
  rw [pairN]
  push_cast
  ring

end

end Aperanton.PairCeilingsFourSix4D
