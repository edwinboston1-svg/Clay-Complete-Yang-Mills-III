/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.DensityOfTheSpinOneHalfAtALinkOfASeaOfSU2ByThePotentialOfTheWalksWithTheBranch4D
import Aperanton.PotentialsOfTheTablesOnTheLinksOfTheSliceOfSideFourAndTheSystemOfTheWalks4D

/-!
# The density of the spin one half at a link of the slice of side four, from the tables of the
potentials

Namespace `Aperanton.DensityOfTheSpinOneHalfOnTheSideFour4D`.

On the slice of side four the numbers that the bound of the sum over the walks with the branch
asks are the potentials of the tables that the kernel has checked. Here the two are joined for
the first density: the character `X` at one link of a sea.

* `linkPP_X_le_of_table`: THE STATEMENT. For members with the constants of the rule (`Chain`),
  a sea of members with multipliers, and a table `A1` that satisfies the inequalities of the
  steps of the sea for the three axes with the target at the base of the marked link
  (`SeaOK ag bn bd en ed ln ld A1 0 0 0 1 1`) and the inequality of the start
  (`i4n · sOne ag A1 · 10⁹ ≤ D1n · i4d · 10¹²`): where a step of the sea multiplies the
  multiplier by at most `bn / bd`, a branch by at most `ln / (2 ld)`, with
  `ln / (2 ld) ≤ (en / ed) (4 − θ)` and `1 / (4 − θ) ≤ i4n / i4d`, at every field `V` and every
  link `g`: `linkPP (sea with X at g) V ≤ (D1n / 10⁹) · linkPP (sea) V`.
* `linkPP_X_le_full`: with the table `fA1`, `θ = 1 / 25`, the step `3297 / 10000` and the
  branch `192 / 100000`: the density `107312360 / 10⁹`.
* `linkPP_X_le_cut`: with the table `cA1`, `θ = 0`, the step `3267 / 10000` and no branch:
  the density `98527497 / 10⁹`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: `0.10731236` for the weight cut at the spin
three on the window of the first rung and `0.098527497` for the weight cut at the spin one; the
tables are the least solutions of the systems times `1 + 10⁻⁷`, rounded up. The density of
`X` enters the systems of the levels above it: the passage of `S₂` at the marked link leaves
`2 X`, whose density is twice this number.

THE CONTROLS: with `en = 0` and `ln = 0` the system has no branch term and the statement is the
one of the closing terms of the walks alone; the hypothesis `SNN (Q0 − 1)` is used once, for
the family with `1` at the marked link against the family of the sea.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359), through the eight densities of
`su2_first_rung_from_tenth_of_densities`: the densities of the spins from three halves take the
density of `X` at the level under `S₂`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.DensityOfTheSpinOneHalfOnTheSideFour4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SumOverTheWalksWithTheBranch4D
open Aperanton.DensityOfTheSpinOneHalfAtALink4D
open Aperanton.PotentialsWithTheBranchOnTheSideFour4D
open Aperanton.PotentialsOfTheTablesOnTheLinks4D

noncomputable section

local notation "M4" => (fun _ : Fin 3 ↦ 2 * 2)

set_option maxRecDepth 8000 in
/-- **THE STATEMENT. The density of `X` at a link of the slice of side four from a table that
the kernel has checked.** -/
theorem linkPP_X_le_of_table {κ : Type} {θ : ℝ} (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1))
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    {bn bd en ed ln ld i4n i4d D1n : ℕ} (hbd : 0 < bd) (hed : 0 < ed) (hld : 0 < ld)
    (hi4d : 0 < i4d) (heps : (ln : ℝ) / ld / 2 ≤ (en : ℝ) / ed * (4 - θ))
    (hi4 : 1 / (4 - θ) ≤ (i4n : ℝ) / i4d)
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ (bn : ℝ) / bd * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ (ln : ℝ) / ld / 2 * ml x)
    (hbf : ∀ x, sea x → K.flat (K.brn x))
    {x0 one : κ} (hx0 : sea x0) (hml : ml x0 = 1) (hpx : K.poly x0 = Q0) (hone : K.adm one)
    (hpone : K.poly one = 1) (hfone : K.flat one) (A1 : Tab)
    (hT : ∀ ag < 3, SeaOK ag bn bd en ed ln ld A1 0 0 0 1 1)
    (hS : ∀ ag < 3, i4n * sOne ag A1 * 10 ^ 9 ≤ D1n * (i4d * U))
    (g : Link3D M4) (V : Link3D M4 → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M4 ↦ Q0) g X) V ≤
      (D1n : ℝ) / 10 ^ 9 * linkPP (fun _ : Link3D M4 ↦ Q0) V := by
  have hloop : ∀ e : Link3D M4, far e ≠ e.1 := fun e ↦
    far_ne_of_two_le (fun _ ↦ by norm_num) e
  have hTg : SeaOK g.2.val bn bd en ed ln ld A1 (relc g g.1 0) (relc g g.1 1) (relc g g.1 2)
      1 1 := by
    rw [relc_base g 0, relc_base g 1, relc_base g 2]
    exact hT g.2.val g.2.isLt
  have e11 : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  have hl0 : (0 : ℝ) ≤ (ln : ℝ) / ld / 2 :=
    div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hsys : ∀ (c : Site3D M4) (i : Link3D M4), i ∈ atS Finset.univ c → i ≠ g →
      (if oth c i = g.1 then 4 * ((bn : ℝ) / bd) * 1 else 0) +
          (bn : ℝ) / bd / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, pot g A1 (oth c i) k +
          (en : ℝ) / ed * ∑ k ∈ (atS Finset.univ c).erase i, pot g A1 c k +
          (if c = g.1 then 2 * ((ln : ℝ) / ld / 2) * 1 else 0) ≤ pot g A1 c i := by
    intro c i hi hig
    have h := sea_system g g.1 hbd hed hld Nat.one_pos A1 hTg hi hig
    rw [e11] at h
    split_ifs at h ⊢ <;> linarith
  have hsum0 : 0 ≤ ∑ i ∈ atS Finset.univ (far g), pot g A1 (far g) i :=
    Finset.sum_nonneg fun i _ ↦ pot_nonneg g A1 (far g) i
  have hD : 1 / (4 - θ) * ∑ i ∈ atS Finset.univ (far g), pot g A1 (far g) i ≤
      (D1n : ℝ) / 10 ^ 9 :=
    le_trans (mul_le_mul_of_nonneg_right hi4 hsum0)
      (start_X g A1 hi4d (hS g.2.val g.2.isLt))
  exact linkPP_X_le_of_potential hloop K hθ0 hθ1 hfn hfb Q0 hQ0 hQ1 g sea ml hsa hsn hsb hm0
    hdom hl0 heps hmn hmb hbf hx0 hml hpx hone hpone hfone (pot g A1) (pot_nonneg g A1) hsys hD V

/-- **The density of `X` at a link of the weight cut at the spin three on the window of the
first rung**: at most `107312360 / 10⁹`. -/
theorem linkPP_X_le_full {κ : Type} (K : Chain κ (1 / 25))
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1))
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ 3297 / 10000 * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ 192 / 100000 * ml x)
    (hbf : ∀ x, sea x → K.flat (K.brn x))
    {x0 one : κ} (hx0 : sea x0) (hml : ml x0 = 1) (hpx : K.poly x0 = Q0) (hone : K.adm one)
    (hpone : K.poly one = 1) (hfone : K.flat one) (g : Link3D M4)
    (V : Link3D M4 → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M4 ↦ Q0) g X) V ≤
      107312360 / 10 ^ 9 * linkPP (fun _ : Link3D M4 ↦ Q0) V := by
  have eb : ((3297 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 3297 / 10000 := by norm_num
  have el : ((384 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) / 2 = 192 / 100000 := by norm_num
  have eD : ((fD1 : ℕ) : ℝ) = 107312360 := by
    unfold fD1
    norm_num
  have h := linkPP_X_le_of_table K (by norm_num) (by norm_num) hfn hfb Q0 hQ0 hQ1 sea ml hsa
    hsn hsb hm0 hdom (bn := 3297) (bd := 10000) (en := 192) (ed := 396000) (ln := 384)
    (ld := 100000) (i4n := 25) (i4d := 99) (D1n := fD1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ le_of_le_of_eq (hmn x hx) (congrArg (fun r : ℝ ↦ r * ml x) eb.symm))
    (fun x hx ↦ le_of_le_of_eq (hmb x hx) (congrArg (fun r : ℝ ↦ r * ml x) el.symm))
    hbf hx0 hml hpx hone hpone hfone fA1 (fun ag hag ↦ (full_ok ag hag).1)
    (fun ag hag ↦ (full_starts ag hag).1) g V
  rw [eD] at h
  exact h

/-- **The density of `X` at a link of the weight cut at the spin one on the window of the first
rung**: at most `98527497 / 10⁹`. -/
theorem linkPP_X_le_cut {κ : Type} (K : Chain κ 0)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1))
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ 3267 / 10000 * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ 0)
    (hbf : ∀ x, sea x → K.flat (K.brn x))
    {x0 one : κ} (hx0 : sea x0) (hml : ml x0 = 1) (hpx : K.poly x0 = Q0) (hone : K.adm one)
    (hpone : K.poly one = 1) (hfone : K.flat one) (g : Link3D M4)
    (V : Link3D M4 → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M4 ↦ Q0) g X) V ≤
      98527497 / 10 ^ 9 * linkPP (fun _ : Link3D M4 ↦ Q0) V := by
  have eb : ((3267 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) = 3267 / 10000 := by norm_num
  have el : ∀ r : ℝ, ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) / 2 * r = 0 := by
    intro r
    norm_num
  have eD : ((cD1 : ℕ) : ℝ) = 98527497 := by
    unfold cD1
    norm_num
  have h := linkPP_X_le_of_table K le_rfl zero_le_one hfn hfb Q0 hQ0 hQ1 sea ml hsa
    hsn hsb hm0 hdom (bn := 3267) (bd := 10000) (en := 0) (ed := 1) (ln := 0)
    (ld := 1) (i4n := 1) (i4d := 4) (D1n := cD1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx ↦ le_of_le_of_eq (hmn x hx) (congrArg (fun r : ℝ ↦ r * ml x) eb.symm))
    (fun x hx ↦ le_of_le_of_eq (hmb x hx) (el (ml x)).symm)
    hbf hx0 hml hpx hone hpone hfone cA1 (fun ag hag ↦ (cut_ok ag hag).1)
    (fun ag hag ↦ (cut_starts ag hag).1) g V
  rw [eD] at h
  exact h

end

end Aperanton.DensityOfTheSpinOneHalfOnTheSideFour4D
