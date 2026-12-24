/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SumOverTheWalksWithTheBranchOfABondOfSU2ByAPotentialOfNumbers4D

/-!
# The density of the spin one half at a link of a sea of SU(2) by the potential of the walks
with the branch

Namespace `Aperanton.DensityOfTheSpinOneHalfAtALink4D`.

The integral of the family of a sea with the character `X` at one link `g` is the bond along
`g` in the family with `1` at `g`; the start bounds `4 − θ` times that bond by the sums over the
walks with the branch from the far site of `g`, and those are bounded by a potential of numbers
with the first site at the base of `g`.

* `linkPP_update_one_le`: the integral of the family of the sea with `1` at a link is at most
  the integral of the family of the sea, where the member of the sea is at least `1` in the
  order of the cone.
* `linkPP_X_le_of_potential`: THE STATEMENT. For a sea of members with multipliers (as in the
  module of the potential of numbers), a member `x0` of the sea with the polynomial `Q0` and the
  multiplier one, a flat member `one` with the polynomial `1`, and numbers `A0 c i ≥ 0` that
  satisfy the system of the steps of the sea with the first site `g.1` and `R = 1`: if
  `(1 / (4 − θ)) Σ_{i at far g} A0 (far g) i ≤ D`, then at every field
  `linkPP (sea with X at g) V ≤ D · linkPP (sea) V`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: for the weight cut at the spin three on the
window of the first rung (`b = 0.3297`, `θ = 1 / 25`, `lamc = 0.00192`) the table of the
potential with the target at the base of the marked link gives `D = 0.10731236`; for the weight
cut at the spin one (`b = 0.3267`, no branch) `D = 0.098527497`.

THE CONTROLS: the link `g` carries the member `1` along the whole walk (it is flat, the sum
through it is zero), so `g` has one state and nothing is asked at `g`; the first
site of the bond is the base of `g` and its site is the far site, which is another site, so the
start is the start at a site that is not the first site.

THE FIELD IT WORKS TOWARDS: the hypothesis `hB` of
`su2_first_rung_from_tenth_of_spins_above_one` (root 2359): the densities of the spins from
three halves at a link, whose systems take the density of `X` at the level under `S₂`.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open MeasureTheory Polynomial

namespace Aperanton.DensityOfTheSpinOneHalfAtALink4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.FamilyOfBondsThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.ClosedWalksOnTheTorus4D (Step)
open Aperanton.PolynomialsOfTheBondsOfAFamily4D
open Aperanton.ConeOfTheSpinCharacters4D
open Aperanton.BondThroughASeaOfSpinCharacters4D
open Aperanton.RulesOfABondThroughTheLinks4D
open Aperanton.SumOverTheWalksWithTheBranch4D
open Aperanton.BranchSumByAPotentialOfNumbers4D

noncomputable section

/-- The integral of the family of the sea with `1` at a link is at most the integral of the
family of the sea, where the member of the sea is at least `1` in the order of the cone. -/
theorem linkPP_update_one_le {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {Q0 : ℝ[X]} (hQ0 : SNN Q0)
    (hQ1 : SNN (Q0 - 1)) (g : Link3D M) (V : Link3D M → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M ↦ Q0) g 1) V ≤
      linkPP (fun _ : Link3D M ↦ Q0) V := by
  refine linkPP_mono (fun e ↦ ?_) (fun _ ↦ hQ0) (fun e ↦ ?_) V
  · by_cases he : e = g
    · rw [he, Function.update_self]
      exact SNN.one_mem
    · rw [Function.update_of_ne he]
      exact hQ0
  · by_cases he : e = g
    · rw [he, Function.update_self]
      exact hQ1
    · rw [Function.update_of_ne he, sub_self]
      exact SNN.zero

/-- **THE STATEMENT. The density of `X` at a link of a sea by a potential of numbers.** -/
theorem linkPP_X_le_of_potential {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {κ : Type} {θ : ℝ}
    (hloop : ∀ e : Link3D M, far e ≠ e.1) (K : Chain κ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfn : ∀ x, K.adm x → K.flat x → K.flat (K.nxt x))
    (hfb : ∀ x, K.adm x → K.flat x → K.flat (K.brn x))
    (Q0 : ℝ[X]) (hQ0 : SNN Q0) (hQ1 : SNN (Q0 - 1)) (g : Link3D M)
    (sea : κ → Prop) (ml : κ → ℝ) (hsa : ∀ x, sea x → K.adm x)
    (hsn : ∀ x, sea x → sea (K.nxt x)) (hsb : ∀ x, sea x → sea (K.brn x))
    (hm0 : ∀ x, sea x → 0 ≤ ml x) (hdom : ∀ x, sea x → SNN (C (ml x) * Q0 - K.poly x))
    {b lamc eps : ℝ} (hl0 : 0 ≤ lamc) (heps : lamc ≤ eps * (4 - θ))
    (hmn : ∀ x, sea x → ml (K.nxt x) ≤ b * ml x)
    (hmb : ∀ x, sea x → ml (K.brn x) ≤ lamc * ml x) (hbf : ∀ x, sea x → K.flat (K.brn x))
    {x0 one : κ} (hx0 : sea x0) (hml : ml x0 = 1) (hpx : K.poly x0 = Q0) (hone : K.adm one)
    (hpone : K.poly one = 1) (hfone : K.flat one)
    (A0 : Site3D M → Link3D M → ℝ) (hA0 : ∀ c i, 0 ≤ A0 c i)
    (hsys : ∀ (c : Site3D M) (i : Link3D M), i ∈ atS Finset.univ c → i ≠ g →
      (if oth c i = g.1 then 4 * b * 1 else 0) +
          b / 2 * ∑ k ∈ (atS Finset.univ (oth c i)).erase i, A0 (oth c i) k +
          eps * ∑ k ∈ (atS Finset.univ c).erase i, A0 c k +
          (if c = g.1 then 2 * lamc * 1 else 0) ≤ A0 c i)
    {D : ℝ} (hD : 1 / (4 - θ) * ∑ i ∈ atS Finset.univ (far g), A0 (far g) i ≤ D)
    (V : Link3D M → SU2Group) :
    linkPP (Function.update (fun _ : Link3D M ↦ Q0) g X) V ≤
      D * linkPP (fun _ : Link3D M ↦ Q0) V := by
  have hZ0 : 0 ≤ linkPP (fun _ : Link3D M ↦ Q0) V :=
    linkPP_nonneg (fun _ : Link3D M ↦ Q0) (fun _ ↦ hQ0) V
  have h5 : 0 < 4 - θ := by linarith [hθ1]
  -- the family with `X` at `g` is the bond along `g` in the family with `1` at `g`
  have h1 := linkPP_eq_linkTP_of_X (Function.update (fun _ : Link3D M ↦ Q0) g X) g
    (Function.update_self g _ _) V
  rw [Function.update_idem] at h1
  -- the state with `one` at `g` and the member of the sea at the other links
  have e0 : fam K (fun _ : Link3D M ↦ x0) = fun _ : Link3D M ↦ Q0 := funext fun _ ↦ hpx
  have efam : fam K (Function.update (fun _ : Link3D M ↦ x0) g one) =
      Function.update (fun _ : Link3D M ↦ Q0) g 1 := by
    rw [fam_update, hpone, e0]
  have hst : ∀ e, K.adm (Function.update (fun _ : Link3D M ↦ x0) g one e) := by
    intro e
    by_cases he : e = g
    · rw [he, Function.update_self]
      exact hone
    · rw [Function.update_of_ne he]
      exact hsa _ hx0
  have hsg : Function.update (fun _ : Link3D M ↦ x0) g one g = one := by
    rw [Function.update_self]
  have hss : ∀ e, e ≠ g → sea (Function.update (fun _ : Link3D M ↦ x0) g one e) := by
    intro e he
    rw [Function.update_of_ne he]
    exact hx0
  have hR : ∀ s : Unit, ∀ W : Link3D M → SU2Group,
      linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly ((fun _ : Unit ↦ one) s))) W ≤
        (fun _ : Unit ↦ (1 : ℝ)) s * linkPP (fun _ : Link3D M ↦ Q0) W := by
    intro _ W
    change linkPP (Function.update (fun _ : Link3D M ↦ Q0) g (K.poly one)) W ≤
      1 * linkPP (fun _ : Link3D M ↦ Q0) W
    rw [hpone, one_mul]
    exact linkPP_update_one_le hQ0 hQ1 g W
  -- the start at the far site of `g`
  have hstart := linkTP_le_brSum_open hloop K hθ0 hθ1 V
    (stRk K (Function.update (fun _ : Link3D M ↦ x0) g one))
    (Function.update (fun _ : Link3D M ↦ x0) g one) hst le_rfl (hloop g) [(g, false)]
  rw [efam] at hstart
  -- the sums over the walks by the numbers
  have hpot : ∀ i ∈ atS Finset.univ (far g),
      brSum K (stRk K (Function.update (fun _ : Link3D M ↦ x0) g one))
          (Function.update (fun _ : Link3D M ↦ x0) g one) g.1 (far g) [(g, false)] i V ≤
        A0 (far g) i * linkPP (fun _ : Link3D M ↦ Q0) V := by
    intro i hi
    have h := brSum_le_potential K hθ0 hθ1 hfn hfb Q0 hQ0 g g.1 sea ml hsa hsn hsb hm0 hdom hl0
      heps (by linarith [hθ1] : (1 : ℝ) ≤ 1 * (4 - θ)) hmn hmb hbf (fun _ : Unit ↦ one) id id
      (fun _ ↦ hone) (fun _ h ↦ absurd hfone h) (fun _ h ↦ absurd hfone h) (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) hR (fun _ ↦ A0) (fun _ c i ↦ hA0 c i)
      (fun _ c i hi hig ↦ hsys c i hi hig) (fun _ h ↦ absurd hfone h) V
      (stRk K (Function.update (fun _ : Link3D M ↦ x0) g one))
      (Function.update (fun _ : Link3D M ↦ x0) g one) () hsg hss (far g) [(g, false)] i hi
    rw [seaWt_const g ml hml one, one_mul] at h
    exact h
  have hsum : ∑ i ∈ atS Finset.univ (far g),
      brSum K (stRk K (Function.update (fun _ : Link3D M ↦ x0) g one))
        (Function.update (fun _ : Link3D M ↦ x0) g one) g.1 (far g) [(g, false)] i V ≤
      (∑ i ∈ atS Finset.univ (far g), A0 (far g) i) * linkPP (fun _ : Link3D M ↦ Q0) V := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hpot
  have hT : linkTP (Function.update (fun _ : Link3D M ↦ Q0) g 1) g.1 (far g) [(g, false)] V ≤
      1 / (4 - θ) * ((∑ i ∈ atS Finset.univ (far g), A0 (far g) i) *
        linkPP (fun _ : Link3D M ↦ Q0) V) :=
    le_inv_mul_of_mul_le h5 (le_trans hstart hsum)
  have hD2 := mul_le_mul_of_nonneg_right hD hZ0
  rw [h1]
  linarith

end

end Aperanton.DensityOfTheSpinOneHalfAtALink4D
