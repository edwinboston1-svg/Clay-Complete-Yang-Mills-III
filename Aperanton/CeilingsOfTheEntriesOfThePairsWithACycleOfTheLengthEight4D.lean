/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CyclesOfTheLengthEightOnTheTorusOfSideFourAsWalksWithTheirFreeLinks4D

/-!
# Ceilings of the entries of the pairs with a cycle of the length eight

## What it binds
`descsO`, `good_of_mem_descsO`, `shape_of_mem_descsO` of the cycles of the length eight;
`descs`, `walkD`, `freeD`, `codesD`, `tcodesD`, `maskD` of the family of the lengths four and
six; `entry`, `qTot`, `m2N`, `m2_le`, `sHit`, `kOff`, `omSel`, `wSel`, `level_one_window_le` of
the ceilings of the entries of the pairs (root 2047); the entries of root 2038.

## The statement it supplies
For SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957`, `t` the level of the spin one half
and `q = qTot β`: for a cycle `d` of the length eight of the list `descsO` and a member `x` of
the family of the lengths four and six,

    t^8 t^{|x|} · entry β (walkD d) (walkD x)   ≤   pairX d x / 10⁴⁴ · q⁴

(`pairX_le`; `pairX_le'` with the two walks in the other order), where `pairX d x` is the
weight `tN8` of the two lengths times the smaller of `bOX d x` (the walk rule with the cycle
peeled, at the number of its free links that `x` does not hold) and `bXO x d` (the rule with
`x` peeled: the square rule for a square, the walk rule for another member); and for two cycles
of the length eight

    t^8 t^8 · entry β (walkD d) (walkD d′)   ≤   pairOO d d′ / 10⁴⁴ · q⁴

(`pairOO_le`), the product of the two second-moment ceilings with no rule.

The line works toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976)
and its forms with a greater bar: the sum over the pairs in `centred_le_of_expansion_posType`
(root 2026) with the length eight in the index set.

## What it proves
* `m2O_le`: the second moment of a cycle of the length eight is at most `m2O d / 10¹²` times
  the total (`1 + 3 (0.2035)^k` rounded up, `k = 3, 4, 5` free links).
* `entry_le_walk_gen`, `entry_le_square_gen`, `entry_le_triv_gen`: the ceilings of an entry for
  admitted descriptors, with the second-moment ceiling of the other member as a hypothesis.
* `entry_le_bOX`, `entry_le_bXO`, `weight8_le`, `pairX_le`, `pairX_le'`, `pairOO_le`.

## From which hypotheses
The window `32956/100000 ≤ β ≤ 32957/100000`.

## The domain of the theorems
SU(2) at Wilson's weight on the slice `fun _ ↦ 2 * 2`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.PairCeilingsEight4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.SquareOfTheSlice4D (sqLinks mem_sqLinks)
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.WalksByMovesOnTheTorus4D
open Aperanton.CyclesFourSixOnTheTorus4D
open Aperanton.GramEntriesFromTheRules4D
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (wilsonP_pos)
open Aperanton.PairCeilingsFourSix4D
open Aperanton.CyclesEightOnTheTorus4D

noncomputable section

/-- An even number of sites on a side is not zero. -/
local instance instNeZeroTwoMulPC8 (L : ℕ) [NeZero L] : NeZero (2 * L) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne L)⟩

local notation "χ" => charPlaq SU2Group su2FundRep

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

/-! ## Section 1. The numbers -/

/-- The second moment of a walk with `k` free links at its upper end,
`1 + 3 (0.2035)^k`, in the units `10⁻¹²` and rounded up, at `k = 3, 4, 5`. -/
def m2W8 : ℕ → ℕ
  | 3 => 1025282178625
  | 4 => 1005144923351
  | 5 => 1001046991902
  | _ => 4000000000000

/-- The second moment of a cycle of the length eight at its upper end, in the units
`10⁻¹²`. -/
def m2O (d : Desc) : ℕ := m2W8 d.fr.length

/-- The weight `t^e` at `t = 0.161882`, in the units `10⁻²⁰` and rounded up, at
`e = 12, 14, 16`. -/
def tN8 : ℕ → ℕ
  | 12 => 32387895986
  | 14 => 848750140
  | 16 => 22242162
  | _ => 100000000000000000000

/-- The ceiling of the entry of a cycle of the length eight and a member with the cycle peeled,
in the units `10⁻²⁴`. -/
def bOX (d x : Desc) : ℕ := wSel (kOff d x) (m2O d) * m2N x

/-- The ceiling of the entry of a member and a cycle of the length eight with the member
peeled, in the units `10⁻²⁴`. -/
def bXO (x d : Desc) : ℕ :=
  (if isP x then omSel (sHit x d) (m2N x) else wSel (kOff x d) (m2N x)) * m2O d

/-- The ceiling of the weighted entry of a cycle of the length eight and a member, in the units
`10⁻⁴⁴`. -/
def pairX (d x : Desc) : ℕ := tN8 (d.mvs.length + x.mvs.length) * min (bOX d x) (bXO x d)

/-- The ceiling of the weighted entry of two cycles of the length eight, in the units
`10⁻⁴⁴`. -/
def pairOO (d d' : Desc) : ℕ := tN8 16 * (m2O d * m2O d')

theorem m2W8_ge {k : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    1 + 3 * (2035 / 10000 : ℝ) ^ k ≤ (m2W8 k : ℝ) / 10 ^ 12 := by
  rcases hk with rfl | rfl | rfl <;> norm_num [m2W8]

theorem tN8_ge {e : ℕ} (he : e = 12 ∨ e = 14 ∨ e = 16) :
    (161882 / 1000000 : ℝ) ^ e ≤ (tN8 e : ℝ) / 10 ^ 20 := by
  rcases he with rfl | rfl | rfl <;> norm_num [tN8]

/-! ## Section 2. The second moment of a cycle of the length eight -/

/-- **The second moment of a cycle of the length eight of the list** is at most
`m2O d / 10¹²` times the total. -/
theorem m2O_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d : Desc}
    (hd : d ∈ descsO) :
    ∫ V, χ (walkVal (walkD d) V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ (m2O d : ℝ) / 10 ^ 12 * qTot β := by
  have hg := good_of_mem_descsO hd
  have hnd : (((walkD d).map Prod.fst).filter (· ∈ freeD d)).Nodup :=
    (nodup_links_walkD hg).filter _
  have h := su2_integral_walk_sq_le_total even_side hβ1 hβ2 (mutuallyFree_freeD hg) hnd
    (fun e he ↦ freeD_subset he)
  rw [card_freeD hg] at h
  unfold qTot
  exact h.trans (mul_le_mul_of_nonneg_right (m2W8_ge (shape_of_mem_descsO hd).2)
    (qTot_nonneg β))

/-! ## Section 3. The ceilings of an entry for admitted descriptors -/

/-- **The entry of two walks with no rule**, from the two second-moment ceilings. -/
theorem entry_le_triv_gen {β : ℝ} (g g' : List (Step M4)) {m m' : ℝ}
    (hm : ∫ V, χ (walkVal g V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ m * qTot β)
    (hm' : ∫ V, χ (walkVal g' V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ m' * qTot β) :
    entry β g g' ≤ m * m' * qTot β ^ 4 :=
  sq_cov_le_mul_of_sq_le SU2Group (fun q ↦ continuous_wilsonP β q)
    (fun p x ↦ (wilsonP_pos β p x).le) (continuous_chi_walk g) (continuous_chi_walk g') hm hm'

/-- **The entry of two admitted descriptors by the walk rule**: with `k` the number of the free
links of the first that the second does not hold, at most `(2 (0.5251)^k)²` times a ceiling of
the second moment of the second. -/
theorem entry_le_walk_gen {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hg : goodD d = true) (hg' : goodD d' = true) {m' : ℝ}
    (hm : ∫ V, χ (walkVal (walkD d') V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ m' * qTot β) :
    entry β (walkD d) (walkD d') ≤
      (2 * (5251 / 10000) ^ kOff d d') ^ 2 * m' * qTot β ^ 4 := by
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
  have hq := qTot_nonneg β
  unfold entry
  unfold qTot at hm hq ⊢
  refine hrule.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (pow_nonneg hq 3))
    (sq_nonneg (2 * (5251 / 10000 : ℝ) ^ kOff d d'))
  refine h3.trans (le_of_eq ?_)
  ring

/-- **The entry of a square and an admitted descriptor by the square rules**: by the number of
the links of the square that the descriptor holds, times a ceiling of its second moment. -/
theorem entry_le_square_gen {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hP : d ∈ descsP) (hg' : goodD d' = true) {m' : ℝ}
    (hm : ∫ V, χ (walkVal (walkD d') V) ^ 2 * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M4) ≤ m' * qTot β) :
    entry β (walkD d) (walkD d') ≤
      (omSel (sHit d d') (m2N d) : ℝ) / 10 ^ 12 * m' * qTot β ^ 4 := by
  have hd := mem_descs_of_mem_descsP hP
  have hg := good_of_mem hd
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
      entry β (walkD d) (walkD d') ≤ ω ^ 2 * m' * qTot β ^ 4 := by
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
    exact entry_le_triv_gen (walkD d) (walkD d') (m2_le hβ1 hβ2 hd) hm

/-! ## Section 4. A cycle of the length eight and a member of the family -/

/-- **The ceiling of the entry with the cycle of the length eight peeled.** -/
theorem entry_le_bOX {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d x : Desc} (hd : d ∈ descsO) (hx : x ∈ descs) :
    entry β (walkD d) (walkD x) ≤ (bOX d x : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have hm0 : (0 : ℝ) ≤ (m2N x : ℝ) / 10 ^ 12 := by positivity
  have hw := entry_le_walk_gen hβ1 hβ2 (good_of_mem_descsO hd) (good_of_mem hx)
    (m2_le hβ1 hβ2 hx)
  have ht := entry_le_triv_gen (walkD d) (walkD x) (m2O_le hβ1 hβ2 hd) (m2_le hβ1 hβ2 hx)
  have hfin : ∀ c : ℝ, entry β (walkD d) (walkD x) ≤
      c * ((m2N x : ℝ) / 10 ^ 12) * qTot β ^ 4 →
      c ≤ (wSel (kOff d x) (m2O d) : ℝ) / 10 ^ 12 →
      entry β (walkD d) (walkD x) ≤ (bOX d x : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
    intro c h1 h2
    rw [bOX]
    refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hm0)
      hq4)).trans (le_of_eq ?_)
    push_cast
    ring
  obtain h0 | h1 | h2 | h3 | h4 : kOff d x = 0 ∨ kOff d x = 1 ∨ kOff d x = 2 ∨
      kOff d x = 3 ∨ 4 ≤ kOff d x := by omega
  · refine hfin _ ht (le_of_eq ?_)
    rw [h0]
    rfl
  · rw [h1] at hw
    rcases le_total (1102920040000 : ℕ) (m2O d) with hle | hle
    · refine hfin _ hw ?_
      rw [h1]
      have e : wSel 1 (m2O d) = 1102920040000 := Nat.min_eq_left hle
      rw [e]
      norm_num
    · refine hfin _ ht (le_of_eq ?_)
      rw [h1]
      have e : wSel 1 (m2O d) = m2O d := Nat.min_eq_right hle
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

/-- **The ceiling of the entry with the member of the family peeled.** -/
theorem entry_le_bXO {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {x d : Desc} (hx : x ∈ descs) (hd : d ∈ descsO) :
    entry β (walkD x) (walkD d) ≤ (bXO x d : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have hm0 : (0 : ℝ) ≤ (m2O d : ℝ) / 10 ^ 12 := by positivity
  have hmO := m2O_le hβ1 hβ2 hd
  rcases mem_descs_cases hx with hP | hL | hH
  · have h := entry_le_square_gen hβ1 hβ2 hP (good_of_mem_descsO hd) hmO
    rw [bXO, isP_of_mem_descsP hP]
    simp only [↓reduceIte]
    refine h.trans (le_of_eq ?_)
    push_cast
    ring
  all_goals
    have hnp : isP x = false := by
      first
        | exact isP_of_mem_descsL hL
        | exact isP_of_mem_descsH hH
    have hw := entry_le_walk_gen hβ1 hβ2 (good_of_mem hx) (good_of_mem_descsO hd) hmO
    have ht := entry_le_triv_gen (walkD x) (walkD d) (m2_le hβ1 hβ2 hx) hmO
    have hfin : ∀ c : ℝ, entry β (walkD x) (walkD d) ≤
        c * ((m2O d : ℝ) / 10 ^ 12) * qTot β ^ 4 →
        c ≤ (wSel (kOff x d) (m2N x) : ℝ) / 10 ^ 12 →
        entry β (walkD x) (walkD d) ≤ (bXO x d : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
      intro c h1 h2
      rw [bXO, hnp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hm0)
        hq4)).trans (le_of_eq ?_)
      push_cast
      ring
    obtain h0 | h1 | h2 | h3 | h4 : kOff x d = 0 ∨ kOff x d = 1 ∨ kOff x d = 2 ∨
        kOff x d = 3 ∨ 4 ≤ kOff x d := by omega
    · refine hfin _ ht (le_of_eq ?_)
      rw [h0]
      rfl
    · rw [h1] at hw
      rcases le_total (1102920040000 : ℕ) (m2N x) with hle | hle
      · refine hfin _ hw ?_
        rw [h1]
        have e : wSel 1 (m2N x) = 1102920040000 := Nat.min_eq_left hle
        rw [e]
        norm_num
      · refine hfin _ ht (le_of_eq ?_)
        rw [h1]
        have e : wSel 1 (m2N x) = m2N x := Nat.min_eq_right hle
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

/-- **The weight of a cycle of the length eight and a member of the family.** -/
theorem weight8_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d x : Desc} (hd : d ∈ descsO) (hx : x ∈ descs) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD x).length ≤
      (tN8 (d.mvs.length + x.mvs.length) : ℝ) / 10 ^ 20 := by
  have h0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg (by linarith)
  have hτ : spinLevel 1 β ≤ 161882 / 1000000 := level_one_window_le (by linarith) hβ2
  rw [length_walkD, length_walkD, ← pow_add]
  have h8 := (shape_of_mem_descsO hd).1
  have he : d.mvs.length + x.mvs.length = 12 ∨ d.mvs.length + x.mvs.length = 14 ∨
      d.mvs.length + x.mvs.length = 16 := by
    rcases mvs_length_of_mem hx with h | h <;> omega
  exact (pow_le_pow_left₀ h0 hτ _).trans (tN8_ge he)

/-- **The weighted entry of a cycle of the length eight and a member of the family** is at
most `pairX d x / 10⁴⁴` times the fourth power of the total. -/
theorem pairX_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d x : Desc}
    (hd : d ∈ descsO) (hx : x ∈ descs) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD x).length *
        entry β (walkD d) (walkD x) ≤ (pairX d x : ℝ) / 10 ^ 44 * qTot β ^ 4 := by
  have hw := weight8_le hβ1 hβ2 hd hx
  have hq4 : 0 ≤ qTot β ^ 4 := pow_nonneg (qTot_nonneg β) 4
  have h1 := entry_le_bOX hβ1 hβ2 hd hx
  have h2 := entry_le_bXO hβ1 hβ2 hx hd
  rw [entry_comm] at h2
  have he0 : 0 ≤ entry β (walkD d) (walkD x) := by
    unfold entry
    exact sq_nonneg _
  have hmin : entry β (walkD d) (walkD x) ≤
      ((min (bOX d x) (bXO x d) : ℕ) : ℝ) / 10 ^ 24 * qTot β ^ 4 := by
    rcases le_total (bOX d x) (bXO x d) with hle | hle
    · rw [Nat.min_eq_left hle]
      exact h1
    · rw [Nat.min_eq_right hle]
      exact h2
  refine (mul_le_mul hw hmin he0 (by positivity)).trans (le_of_eq ?_)
  rw [pairX]
  push_cast
  ring

/-- The same with the two walks in the other order. -/
theorem pairX_le' {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {d x : Desc}
    (hd : d ∈ descsO) (hx : x ∈ descs) :
    spinLevel 1 β ^ (walkD x).length * spinLevel 1 β ^ (walkD d).length *
        entry β (walkD x) (walkD d) ≤ (pairX d x : ℝ) / 10 ^ 44 * qTot β ^ 4 := by
  rw [entry_comm, mul_comm (spinLevel 1 β ^ (walkD x).length)]
  exact pairX_le hβ1 hβ2 hd hx

/-- **The weighted entry of two cycles of the length eight** is at most
`pairOO d d′ / 10⁴⁴` times the fourth power of the total. -/
theorem pairOO_le {β : ℝ} (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    {d d' : Desc} (hd : d ∈ descsO) (hd' : d' ∈ descsO) :
    spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length *
        entry β (walkD d) (walkD d') ≤ (pairOO d d' : ℝ) / 10 ^ 44 * qTot β ^ 4 := by
  have h0 : 0 ≤ spinLevel 1 β := spinLevel_one_nonneg (by linarith)
  have hτ : spinLevel 1 β ≤ 161882 / 1000000 := level_one_window_le (by linarith) hβ2
  have hw : spinLevel 1 β ^ (walkD d).length * spinLevel 1 β ^ (walkD d').length ≤
      (tN8 16 : ℝ) / 10 ^ 20 := by
    rw [length_walkD_of_mem_descsO hd, length_walkD_of_mem_descsO hd', ← pow_add]
    exact (pow_le_pow_left₀ h0 hτ _).trans (tN8_ge (Or.inr (Or.inr rfl)))
  have ht := entry_le_triv_gen (walkD d) (walkD d') (m2O_le hβ1 hβ2 hd) (m2O_le hβ1 hβ2 hd')
  have he0 : 0 ≤ entry β (walkD d) (walkD d') := by
    unfold entry
    exact sq_nonneg _
  refine (mul_le_mul hw ht he0 (by positivity)).trans (le_of_eq ?_)
  rw [pairOO]
  push_cast
  ring

end

end Aperanton.PairCeilingsEight4D
