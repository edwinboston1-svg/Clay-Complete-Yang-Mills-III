/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.UVMultiscalePolymerDescent4D
import Aperanton.WilsonLatticeGroup4D

/-!
# The covariance of the stapled block kernel under the permutations of the axes

Namespace `Aperanton.StapledBlockKernelUnderThePermutationsOfTheAxes4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The stapled block kernel `stapledBlockKer` of root 469 between a fine and a coarse isotropic
torus (the sides `Lf` and `Lc` in every direction), with its paths `fwdTransPath`,
`longTwoStep`, `stapledPathHolonomy`, its link action `stapledLinkAct` and its link kernel
`stapledLinkKer`; the step weight `stepStapledWeight` of root 491; the action `actConfIso` of
the signed permutations on the configurations of an isotropic torus, at the permutations
`ofPerm τ` of the axes, with the Haar invariance `measurePreserving_actConf`.

## What it proves

* `pushSite τ x`, `pushSite_apply`, `pushSite_shift`, `pushSite_dbl`, `pushSite_block`: the
  site whose coordinate `μ` is the coordinate `τ μ` of `x` (it is `actSite (ofPerm τ) x`); a
  step of `x` in the direction `τ a` is a step of the pushed site in the direction `a`; the
  doubled site and the sites of a block of the pushed site are the pushed ones, with the
  offset `η` read at `τ`.
* `actConfIso_ofPerm_push`: the permuted configuration at the link of the pushed site `y` in
  the direction `ν` is the configuration at the link of `y` in the direction `τ ν`.
* `condStepHol_push`, `condStepSite_push`, `fwdTransPath_push`, `longTwoStep_push`,
  `stapledPathHolonomy_push`: the path of the offset `η ∘ τ` in the order `σ` in the permuted
  fine configuration, over the coarse link of the pushed site in the direction `ν`, is the
  path of the offset `η` in the order `τ * σ` in the configuration, over the coarse link in
  the direction `τ ν`.
* `stapledLinkAct_push`, `stapledLinkKer_push`: the link action and the link kernel of the
  permuted fine configuration at the pushed coarse link are those of the configuration at the
  coarse link in the direction `τ ν`: the sum over the eight offsets and the twenty-four
  orders is carried to itself.
* `stapledBlockKer_perm_covariant`: THE COVARIANCE. For every permutation `τ` of the axes,

      stapledBlockKer (τ U) (τ V) = stapledBlockKer U V,

  with `τ U = actConfIso G (ofPerm τ) U` on the fine and on the coarse torus.
* `stepStapledWeight_perm`: THE STEP. If a fine weight `W` is unchanged by `τ`, its block
  step `stepStapledWeight G s a W` is unchanged by `τ`.

## The constants at the values their hypotheses force

There is no constant. The statements hold for every function `s`, every sharpness `a`, every
pair of sides `Lf`, `Lc` (the relation `Lf = 2 Lc` is not used), every group `G` with a Haar
probability measure, and all `24` permutations.

## The controls

The reflections of the axes are not covered and the statement is false for them as it
stands: the eight wires of a coarse link start at the base corner of its block, and a
reflection carries that corner to another corner of the block. The offsets enter through
`η ∘ τ`, a bijection of the eight offsets `η` with `η (τ ν) = false` onto the eight with
`η ν = false`, and the orders through `τ * σ`, a bijection of the twenty-four orders: with
one of the two sums dropped from the kernel the proof of `stapledLinkAct_push` has no
reindexing to use.

## The field it works towards

The tower statement `FreeBaseTowerClassLayer3BAtScheduleLimitHyp` (root 937), through the
carry of the pair of a word of two plaquettes over the levels of a ladder: the class of a
level asks the weight of every level to be unchanged by the permutations of the axes
(`proofplan_1219/vf/LEVEL_CLASS_STRUCTURE_1224.md`, section 9, member (S)), and
`stepStapledWeight_perm` is the step of that member from one level to the next. Under the
permutations the pseudoscalar bilinear is the one bilinear of two plaquettes of the sign
character. It concludes no clause of the tower statement.
-/

namespace Aperanton.StapledBlockKernelUnderThePermutationsOfTheAxes4D

open MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D (stepStapledWeight)
open Aperanton.LatticeGroup4D
open SignedPerm4

set_option autoImplicit false
noncomputable section

/-! ## Section 1. The push of a site -/

/-- The push of a site of an isotropic torus by a permutation of the axes: the coordinate `μ`
of the new site is the coordinate `τ μ` of the old one. -/
def pushSite {L : ℕ} (τ : Equiv.Perm (Fin 4)) (x : Site4D (fun _ : Fin 4 ↦ L)) :
    Site4D (fun _ : Fin 4 ↦ L) :=
  actSite (ofPerm τ) (isoCompat L (ofPerm τ)) x

theorem pushSite_apply {L : ℕ} (τ : Equiv.Perm (Fin 4)) (x : Site4D (fun _ : Fin 4 ↦ L))
    (μ : Fin 4) : pushSite τ x μ = x (τ μ) :=
  rfl

/-- A step of the site in the direction `τ a` is a step of the pushed site in the direction
`a`. -/
theorem pushSite_shift {L : ℕ} (τ : Equiv.Perm (Fin 4)) (y : Site4D (fun _ : Fin 4 ↦ L))
    (a : Fin 4) : pushSite τ (shiftSite4D y (τ a)) = shiftSite4D (pushSite τ y) a := by
  funext κ
  rw [pushSite_apply]
  unfold shiftSite4D
  by_cases h : κ = a
  · subst h
    rw [Function.update_self, Function.update_self, pushSite_apply]
  · have h' : τ κ ≠ τ a := fun e ↦ h (τ.injective e)
    rw [Function.update_of_ne h', Function.update_of_ne h, pushSite_apply]

/-- The doubled site of the pushed site is the pushed doubled site. -/
theorem pushSite_dbl {Lf Lc : ℕ} (τ : Equiv.Perm (Fin 4))
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) :
    dblSite4D (Nf := fun _ : Fin 4 ↦ Lf) (pushSite τ x) =
      pushSite τ (dblSite4D (Nf := fun _ : Fin 4 ↦ Lf) x) :=
  rfl

/-- The site of a block of the pushed site at the offset `η ∘ τ` is the pushed site of the
block at the offset `η`. -/
theorem pushSite_block {Lf Lc : ℕ} (τ : Equiv.Perm (Fin 4))
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) (η : Fin 4 → Bool) :
    blockSite4D (Nf := fun _ : Fin 4 ↦ Lf) (pushSite τ x) (fun κ ↦ η (τ κ)) =
      pushSite τ (blockSite4D (Nf := fun _ : Fin 4 ↦ Lf) x η) :=
  rfl

/-! ## Section 2. The permuted configuration on the paths of a block -/

/-- The permuted configuration at the link of the pushed site `y` in the direction `ν` is the
configuration at the link of `y` in the direction `τ ν`. -/
theorem actConfIso_ofPerm_push {G : Type*} [Group G] {L : ℕ} (τ : Equiv.Perm (Fin 4))
    (U : Link4D (fun _ : Fin 4 ↦ L) → G) (y : Site4D (fun _ : Fin 4 ↦ L)) (ν : Fin 4) :
    actConfIso G (ofPerm τ) U (pushSite τ y, ν) = U (y, τ ν) := by
  have hlink : pullLink (ofPerm τ) (isoCompat L (ofPerm τ)) (pushSite τ y, ν) = (y, τ ν) := by
    unfold pullLink pushSite
    simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, ofPerm_perm,
      actSite_inv_left]
  unfold actConfIso actConf
  simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte]
  rw [hlink]

theorem condStepHol_push {G : Type*} [Group G] {L : ℕ} (τ : Equiv.Perm (Fin 4))
    (U : Link4D (fun _ : Fin 4 ↦ L) → G) (y : Site4D (fun _ : Fin 4 ↦ L)) (ν : Fin 4)
    (b : Bool) :
    condStepHol (actConfIso G (ofPerm τ) U) (pushSite τ y) ν b = condStepHol U y (τ ν) b := by
  unfold condStepHol
  rw [actConfIso_ofPerm_push]

theorem condStepSite_push {L : ℕ} (τ : Equiv.Perm (Fin 4)) (y : Site4D (fun _ : Fin 4 ↦ L))
    (ν : Fin 4) (b : Bool) :
    condStepSite (pushSite τ y) ν b = pushSite τ (condStepSite y (τ ν) b) := by
  cases b
  · rfl
  · exact (pushSite_shift τ y ν).symm

/-- The path of the offset `η ∘ τ` in the order `σ` from the pushed site, in the permuted
configuration, is the path of the offset `η` in the order `τ * σ` from the site. -/
theorem fwdTransPath_push {G : Type*} [Group G] {L : ℕ} (τ : Equiv.Perm (Fin 4))
    (U : Link4D (fun _ : Fin 4 ↦ L) → G) (z : Site4D (fun _ : Fin 4 ↦ L))
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (actConfIso G (ofPerm τ) U) (pushSite τ z) (fun κ ↦ η (τ κ)) σ =
      fwdTransPath U z η (τ * σ) := by
  unfold fwdTransPath
  simp only [Equiv.Perm.mul_apply, condStepSite_push, condStepHol_push]

theorem longTwoStep_push {G : Type*} [Group G] {L : ℕ} (τ : Equiv.Perm (Fin 4))
    (U : Link4D (fun _ : Fin 4 ↦ L) → G) (z : Site4D (fun _ : Fin 4 ↦ L)) (ν : Fin 4) :
    longTwoStep (actConfIso G (ofPerm τ) U) (pushSite τ z) ν = longTwoStep U z (τ ν) := by
  unfold longTwoStep
  rw [← pushSite_shift, actConfIso_ofPerm_push, actConfIso_ofPerm_push]

/-- The stapled path of the permuted fine configuration over the pushed coarse link. -/
theorem stapledPathHolonomy_push {G : Type*} [Group G] {Lf Lc : ℕ}
    (τ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ : Fin 4 ↦ Lf) → G)
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) (ν : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    stapledPathHolonomy (actConfIso G (ofPerm τ) U)
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) (fun κ ↦ η (τ κ)) σ =
      stapledPathHolonomy U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) η (τ * σ) := by
  unfold stapledPathHolonomy
  simp only [pushSite_dbl, pushSite_block, ← pushSite_shift, fwdTransPath_push,
    longTwoStep_push]

/-! ## Section 3. The link action, the link kernel and the block kernel -/

/-- The link action of the permuted fine configuration at the pushed coarse link. -/
theorem stapledLinkAct_push {G : Type*} [Group G] {Lf Lc : ℕ} (s : G → ℝ) (a : ℝ)
    (τ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ : Fin 4 ↦ Lf) → G)
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) (ν : Fin 4) (v : G) :
    stapledLinkAct s a (actConfIso G (ofPerm τ) U)
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) v =
      stapledLinkAct s a U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) v := by
  rw [stapledLinkAct_def, stapledLinkAct_def]
  congr 1
  symm
  refine Finset.sum_nbij' (fun η κ ↦ η (τ κ)) (fun η' κ ↦ η' (τ⁻¹ κ)) ?_ ?_ ?_ ?_ ?_
  · intro η hη
    simp only [faceOffsets4D, Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
    exact hη
  · intro η' hη'
    simp only [faceOffsets4D, Finset.mem_filter, Finset.mem_univ, true_and] at hη' ⊢
    exact (congrArg η' (τ.symm_apply_apply ν)).trans hη'
  · intro η _
    funext κ
    exact congrArg η (τ.apply_symm_apply κ)
  · intro η' _
    funext κ
    exact congrArg η' (τ.symm_apply_apply κ)
  · intro η _
    refine (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_).symm
    change s ((stapledPathHolonomy (actConfIso G (ofPerm τ) U)
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) (fun κ ↦ η (τ κ)) σ)⁻¹ * v) =
      s ((stapledPathHolonomy U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) η (τ * σ))⁻¹ * v)
    rw [stapledPathHolonomy_push]

/-- The link kernel of the permuted fine configuration at the pushed coarse link. -/
theorem stapledLinkKer_push {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Lf Lc : ℕ}
    (s : G → ℝ) (a : ℝ) (τ : Equiv.Perm (Fin 4)) (U : Link4D (fun _ : Fin 4 ↦ Lf) → G)
    (x : Site4D (fun _ : Fin 4 ↦ Lc)) (ν : Fin 4) (v : G) :
    stapledLinkKer G s a (actConfIso G (ofPerm τ) U)
        ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc)) v =
      stapledLinkKer G s a U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) v := by
  unfold stapledLinkKer stapledLinkNorm
  simp_rw [stapledLinkAct_push]

/-- **THE COVARIANCE OF THE STAPLED BLOCK KERNEL UNDER THE PERMUTATIONS OF THE AXES.** The
kernel between a fine and a coarse isotropic torus is unchanged when one permutation of the
axes acts on the fine and on the coarse configuration. -/
theorem stapledBlockKer_perm_covariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {Lf Lc : ℕ}
    [NeZero Lc] (s : G → ℝ) (a : ℝ) (τ : Equiv.Perm (Fin 4))
    (U : Link4D (fun _ : Fin 4 ↦ Lf) → G) (V : Link4D (fun _ : Fin 4 ↦ Lc) → G) :
    stapledBlockKer G s a (actConfIso G (ofPerm τ) U) (actConfIso G (ofPerm τ) V) =
      stapledBlockKer G s a U V := by
  unfold stapledBlockKer
  rw [← Equiv.prod_comp
      (Equiv.prodCongr
        (actSiteEquiv (N := fun _ : Fin 4 ↦ Lc) (N' := fun _ : Fin 4 ↦ Lc) (ofPerm τ)
          (isoCompat Lc (ofPerm τ)))
        (Equiv.refl (Fin 4)))
      (fun ℓ : Link4D (fun _ : Fin 4 ↦ Lc) ↦ stapledLinkKer G s a
        (actConfIso G (ofPerm τ) U) ℓ (actConfIso G (ofPerm τ) V ℓ)),
    ← Equiv.prod_comp (Equiv.prodCongr (Equiv.refl (Site4D (fun _ : Fin 4 ↦ Lc))) τ)
      (fun ℓ : Link4D (fun _ : Fin 4 ↦ Lc) ↦ stapledLinkKer G s a U ℓ (V ℓ))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  obtain ⟨x, ν⟩ := p
  change stapledLinkKer G s a (actConfIso G (ofPerm τ) U)
      ((pushSite τ x, ν) : Link4D (fun _ : Fin 4 ↦ Lc))
      (actConfIso G (ofPerm τ) V (pushSite τ x, ν)) =
    stapledLinkKer G s a U ((x, τ ν) : Link4D (fun _ : Fin 4 ↦ Lc)) (V (x, τ ν))
  rw [actConfIso_ofPerm_push, stapledLinkKer_push]

/-- **THE STEP OF A WEIGHT THAT IS UNCHANGED BY A PERMUTATION OF THE AXES.** If the fine
weight `W` is unchanged by the permutation `τ` of the axes, its block step is unchanged by
`τ`. -/
theorem stepStapledWeight_perm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {Lf Lc : ℕ} [NeZero Lf] [NeZero Lc] (s : G → ℝ) (a : ℝ)
    (τ : Equiv.Perm (Fin 4)) {W : (Link4D (fun _ : Fin 4 ↦ Lf) → G) → ℝ}
    (hW : ∀ U, W (actConfIso G (ofPerm τ) U) = W U) (V : Link4D (fun _ : Fin 4 ↦ Lc) → G) :
    stepStapledWeight G s a W (actConfIso G (ofPerm τ) V) = stepStapledWeight G s a W V := by
  unfold stepStapledWeight
  have hmp : MeasurePreserving
      (actConfEquiv G (N := fun _ : Fin 4 ↦ Lf) (N' := fun _ : Fin 4 ↦ Lf) (ofPerm τ)
        (isoCompat Lf (ofPerm τ)))
      (linkHaar4D G (fun _ : Fin 4 ↦ Lf)) (linkHaar4D G (fun _ : Fin 4 ↦ Lf)) :=
    measurePreserving_actConf G (N := fun _ : Fin 4 ↦ Lf) (N' := fun _ : Fin 4 ↦ Lf)
      (ofPerm τ) (isoCompat Lf (ofPerm τ))
  have hcv : ∫ U : Link4D (fun _ : Fin 4 ↦ Lf) → G,
        stapledBlockKer G s a (actConfIso G (ofPerm τ) U) (actConfIso G (ofPerm τ) V) *
          W (actConfIso G (ofPerm τ) U) ∂(linkHaar4D G (fun _ : Fin 4 ↦ Lf)) =
      ∫ U : Link4D (fun _ : Fin 4 ↦ Lf) → G,
        stapledBlockKer G s a U (actConfIso G (ofPerm τ) V) * W U
          ∂(linkHaar4D G (fun _ : Fin 4 ↦ Lf)) :=
    hmp.integral_comp'
      (fun U ↦ stapledBlockKer G s a U (actConfIso G (ofPerm τ) V) * W U)
  rw [← hcv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change stapledBlockKer G s a (actConfIso G (ofPerm τ) U) (actConfIso G (ofPerm τ) V) *
      W (actConfIso G (ofPerm τ) U) = stapledBlockKer G s a U V * W U
  rw [stapledBlockKer_perm_covariant, hW]

end

end Aperanton.StapledBlockKernelUnderThePermutationsOfTheAxes4D
