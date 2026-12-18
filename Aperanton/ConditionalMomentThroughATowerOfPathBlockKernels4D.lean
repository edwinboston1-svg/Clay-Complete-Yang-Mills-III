/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D

/-!
# The conditional moment through a tower of path block kernels

Namespace `Aperanton.ConditionalMomentThroughATowerOfPathBlockKernels4D`.

The step of the comparison after common block steps reads the two lattices through the coarse
weights of composite kernels. Here the kernel is the composite of the soft kernels of the path
block map along a sequence of lattices `N 0, N 1, …` with `N (j + 1) = 2 * N j`, and the energy
is the deficit of a class of squares of the coarsest lattice `N 0`. The plaquette function `s`
is a class function with `s (u⁻¹) = s u`, greatest at `1`, with
`s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`.

* `fineSquares p q Y`: the sites of the four fine squares of the plane `(p, q)` inside each
  coarse square at a site of `Y`, as one set; `card_fineSquares` (`4 * Y.card` sites),
  `fineSquares_val_mod_two` (the coordinates outside the plane are even),
  `classDeficit_fineSquares` (its deficit as a sum over `Y`).
* `classDeficit_pathBlockConf_le_fineSquares`: the deficit of `Y` at the blocked configuration
  is at most four times the deficit of `fineSquares p q Y` at the fine configuration.
* `integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le`: ONE STEP, at every fine
  configuration `U`:
  `∫ K U V exp (θ D_Y V) dV ≤ linkMoment (16 θ) ^ #links * exp (8 θ D_(fineSquares Y) U)`.
* `integral_compKer_mul_le`: a bound of the conditional mean of `F ≥ 0` under a kernel passes
  through a kernel that precedes it.
* `towerKer N s a J`: the composite of the `J + 1` soft kernels from `N (J + 1)` down to `N 0`
  (`continuous_towerKer`, `towerKer_nonneg`, `integral_towerKer`); `towerSquares N p q Y J`:
  the class `Y` carried up `J` lattices (`card_towerSquares`: `4 ^ J * Y.card` sites);
  `towerConst N s a θ J`: the product of the link moments of the `J + 1` steps.
* `integral_towerKer_mul_exp_classDeficit_le`: THE TOWER, at every configuration `U` of the
  lattice `N (J + 1)`:
  `∫ towerKer U V exp (θ D_Y V) dV ≤ towerConst * exp (8 ^ (J + 1) θ D_(towerSquares (J + 1)) U)`.
* `tower_coarse_class_expCut_part`, `tower_coarse_classes_expCut_part`: for
  `8 ^ (J + 1) θ ≤ β` on a finest lattice whose sides are multiples of four, the exponential
  cut-off of the deficit of a class of squares of `N 0` (the product of the cut-offs of
  finitely many classes) keeps the part
  `1 - towerConst * K ^ (4 ^ (J + 1) * Y.card) * exp (-(θ t))` (one minus the sum of these) of
  the total of the lattice `N (J + 1)` under the coarse weight of the tower.
-/

set_option autoImplicit false

namespace Aperanton.ConditionalMomentThroughATowerOfPathBlockKernels4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.PlaquetteChessboard4D Aperanton.PlaquetteLargeFieldRate4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D
open Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D
open Aperanton.ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D
open Aperanton.SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D
  (shiftSite4D_inj shiftSite4D_apply_of_ne val_dblSite4D dblSite4D_injective
    deficit_plaqVal_pathBlockConf_le)

noncomputable section

/-! ## Section 1. The fine squares of a class of coarse squares, as one set -/

private lemma val_shiftSite4D_self_mod_two {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (x : Site4D Nf) (μ : Fin 4) :
    ((shiftSite4D x μ) μ).val % 2 = ((x μ).val + 1) % 2 := by
  have hpos : 0 < Nc μ := Nat.pos_of_ne_zero (NeZero.ne (Nc μ))
  have h2 := hNf μ
  have : Fact (1 < Nf μ) := ⟨by omega⟩
  have : NeZero (Nf μ) := ⟨by omega⟩
  have hs : (shiftSite4D x μ) μ = x μ + 1 := by
    unfold shiftSite4D
    exact Function.update_self _ _ _
  rw [hs, ZMod.val_add, ZMod.val_one]
  exact Nat.mod_mod_of_dvd _ ⟨Nc μ, h2⟩

private lemma disjoint_image_image {α β : Type*} [DecidableEq β] (Y : Finset α)
    {φ ψ : α → β} (h : ∀ y y', φ y ≠ ψ y') : Disjoint (Y.image φ) (Y.image ψ) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', _, h'⟩ := Finset.mem_image.mp hx'
  exact h y y' h'.symm

section FineSquares

variable {Nc Nf : Fin 4 → ℕ}

/-- The sites of the fine squares of the plane `(p, q)` inside the coarse squares at the sites
    of `Y`: the doubled site of each `y ∈ Y` and its neighbours in the direction `p`, in the
    direction `q`, and in both. -/
def fineSquares (p q : Fin 4) (Y : Finset (Site4D Nc)) : Finset (Site4D Nf) :=
  ((Y.image fun y ↦ dblSite4D (Nf := Nf) y) ∪
      (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p)) ∪
    ((Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q) ∪
      (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q))

variable [∀ μ, NeZero (Nc μ)]

private lemma par_A (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nc) (ν : Fin 4) :
    ((dblSite4D (Nf := Nf) y) ν).val % 2 = 0 := by
  rw [val_dblSite4D hNf]
  omega

private lemma par_B_self (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nc) (p : Fin 4) :
    ((shiftSite4D (dblSite4D (Nf := Nf) y) p) p).val % 2 = 1 := by
  rw [val_shiftSite4D_self_mod_two hNf, val_dblSite4D hNf]
  omega

private lemma par_B_ne (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nc) {p ν : Fin 4}
    (h : ν ≠ p) : ((shiftSite4D (dblSite4D (Nf := Nf) y) p) ν).val % 2 = 0 := by
  rw [shiftSite4D_apply_of_ne _ h]
  exact par_A hNf y ν

private lemma par_D_fst (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nc) {p q : Fin 4}
    (h : p ≠ q) :
    ((shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) p).val % 2 = 1 := by
  rw [shiftSite4D_apply_of_ne _ h]
  exact par_B_self hNf y p

private lemma par_D_snd (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (y : Site4D Nc) {p q : Fin 4}
    (h : p ≠ q) :
    ((shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) q).val % 2 = 1 := by
  rw [val_shiftSite4D_self_mod_two hNf, shiftSite4D_apply_of_ne _ h.symm, val_dblSite4D hNf]
  omega

private lemma fine_disjoint (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {p q : Fin 4} (h : p ≠ q)
    (Y : Finset (Site4D Nc)) :
    Disjoint ((Y.image fun y ↦ dblSite4D (Nf := Nf) y) ∪
        (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p))
      ((Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q) ∪
        (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q)) ∧
    Disjoint (Y.image fun y ↦ dblSite4D (Nf := Nf) y)
      (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p) ∧
    Disjoint (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q)
      (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) := by
  have hAB : Disjoint (Y.image fun y ↦ dblSite4D (Nf := Nf) y)
      (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_A hNf y p
      rw [e] at h1
      have h2 := par_B_self hNf y' p
      omega
  have hAC : Disjoint (Y.image fun y ↦ dblSite4D (Nf := Nf) y)
      (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_A hNf y q
      rw [e] at h1
      have h2 := par_B_self hNf y' q
      omega
  have hAD : Disjoint (Y.image fun y ↦ dblSite4D (Nf := Nf) y)
      (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_A hNf y p
      rw [e] at h1
      have h2 := par_D_fst hNf y' h
      omega
  have hBC : Disjoint (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p)
      (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_B_self hNf y p
      rw [e] at h1
      have h2 := par_B_ne hNf y' h
      omega
  have hBD : Disjoint (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p)
      (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_B_ne hNf y h.symm
      rw [e] at h1
      have h2 := par_D_snd hNf y' h
      omega
  have hCD : Disjoint (Y.image fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q)
      (Y.image fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q) :=
    disjoint_image_image Y fun y y' e ↦ by
      have h1 := par_B_ne hNf y h
      rw [e] at h1
      have h2 := par_D_fst hNf y' h
      omega
  refine ⟨?_, hAB, hCD⟩
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨hAC, hAD⟩, hBC, hBD⟩

private lemma inj_B (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p : Fin 4) :
    Function.Injective fun y : Site4D Nc ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p :=
  fun _ _ e ↦ dblSite4D_injective hNf (shiftSite4D_inj p e)

private lemma inj_D (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (p q : Fin 4) :
    Function.Injective fun y : Site4D Nc ↦
      shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q :=
  fun _ _ e ↦ dblSite4D_injective hNf (shiftSite4D_inj p (shiftSite4D_inj q e))

/-- Each site of `Y` gives four fine squares. -/
theorem card_fineSquares (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {p q : Fin 4} (h : p ≠ q)
    (Y : Finset (Site4D Nc)) : (fineSquares (Nf := Nf) p q Y).card = 4 * Y.card := by
  obtain ⟨h1, h2, h3⟩ := fine_disjoint hNf h Y
  unfold fineSquares
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2,
    Finset.card_union_of_disjoint h3,
    Finset.card_image_of_injective Y (dblSite4D_injective hNf),
    Finset.card_image_of_injective Y (inj_B hNf p),
    Finset.card_image_of_injective Y (inj_B hNf q),
    Finset.card_image_of_injective Y (inj_D hNf p q)]
  ring

/-- The coordinates outside the plane of the sites of the fine squares are even. -/
theorem fineSquares_val_mod_two (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {p q ν : Fin 4}
    (hνp : ν ≠ p) (hνq : ν ≠ q) (Y : Finset (Site4D Nc)) :
    ∀ x ∈ fineSquares (Nf := Nf) p q Y, (x ν).val % 2 = 0 := by
  intro x hx
  unfold fineSquares at hx
  simp only [Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) | (⟨y, _, rfl⟩ | ⟨y, _, rfl⟩)
  · exact par_A hNf y ν
  · exact par_B_ne hNf y hνp
  · exact par_B_ne hNf y hνq
  · rw [shiftSite4D_apply_of_ne _ hνq]
    exact par_B_ne hNf y hνp

variable {G : Type} [Group G]

/-- **The deficit of the fine squares of a class as a sum over the class.** -/
theorem classDeficit_fineSquares (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (s : G → ℝ)
    {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U =
      ∑ y ∈ Y, ((s 1 - plaqVal s p q hpq U (dblSite4D (Nf := Nf) y)) +
        (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) p)) +
        (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) q)) +
        (s 1 - plaqVal s p q hpq U
          (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q))) := by
  obtain ⟨h1, h2, h3⟩ := fine_disjoint hNf (ne_of_lt hpq) Y
  have hA : ∑ x ∈ Y.image (fun y ↦ dblSite4D (Nf := Nf) y), (s 1 - plaqVal s p q hpq U x) =
      ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (dblSite4D (Nf := Nf) y)) :=
    Finset.sum_image fun y _ y' _ e ↦ dblSite4D_injective hNf e
  have hB : ∑ x ∈ Y.image (fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) p),
      (s 1 - plaqVal s p q hpq U x) =
      ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) p)) :=
    Finset.sum_image fun y _ y' _ e ↦ inj_B hNf p e
  have hC : ∑ x ∈ Y.image (fun y ↦ shiftSite4D (dblSite4D (Nf := Nf) y) q),
      (s 1 - plaqVal s p q hpq U x) =
      ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) q)) :=
    Finset.sum_image fun y _ y' _ e ↦ inj_B hNf q e
  have hD : ∑ x ∈ Y.image
      (fun y ↦ shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q),
      (s 1 - plaqVal s p q hpq U x) =
      ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U
        (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q)) :=
    Finset.sum_image fun y _ y' _ e ↦ inj_D hNf p q e
  have hsum : ∑ y ∈ Y, ((s 1 - plaqVal s p q hpq U (dblSite4D (Nf := Nf) y)) +
        (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) p)) +
        (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) q)) +
        (s 1 - plaqVal s p q hpq U
          (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q))) =
      ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (dblSite4D (Nf := Nf) y)) +
        ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) p)) +
        ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U (shiftSite4D (dblSite4D (Nf := Nf) y) q)) +
        ∑ y ∈ Y, (s 1 - plaqVal s p q hpq U
          (shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) y) p) q)) := by
    simp only [Finset.sum_add_distrib]
  unfold classDeficit fineSquares
  rw [Finset.sum_union h1, Finset.sum_union h2, Finset.sum_union h3, hA, hB, hC, hD, hsum]
  ring

/-- **The deficit of a class of squares at the path-blocked configuration against one class of
    fine squares.** On lattices `Nf = 2 Nc`, the deficit of the squares of the plane `(p, q)` at
    the sites of `Y` in the blocked configuration is at most four times the deficit of the fine
    squares of `Y` in the fine configuration. -/
theorem classDeficit_pathBlockConf_le_fineSquares (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc)) (U : Link4D Nf → G) :
    classDeficit s p q hpq Y (pathBlockConf G (Nf := Nf) (Nc := Nc) U) ≤
      4 * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U := by
  rw [classDeficit_fineSquares hNf s hpq Y U, Finset.mul_sum]
  unfold classDeficit
  exact Finset.sum_le_sum fun y _ ↦
    deficit_plaqVal_pathBlockConf_le hNf s hs_conj hq p q hpq U y

end FineSquares

/-! ## Section 2. One block step, at every fine configuration -/

section OneStep

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **The conditional moment of the soft kernel of the path block map, at every fine
    configuration.** On lattices `Nf = 2 Nc`, for `s` continuous, a class function, even,
    greatest at `1`, with `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`, `θ ≥ 0` and a set
    `Y` of coarse sites: the integral of the kernel against `exp (θ D_Y V)` is at most the link
    moment at `16 θ` to the power of the number of coarse links, times
    `exp (8 θ D_(fineSquares Y) U)`. -/
theorem integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) {p q : Fin 4} (hpq : p < q) (Y : Finset (Site4D Nc))
    (U : Link4D Nf → G) :
    ∫ V : Link4D Nc → G, softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc)) U V *
        Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G Nc) ≤
      linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
        Real.exp (8 * θ * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U) := by
  have h1 := integral_softBlockKer_mul_exp_classDeficit_le hs hs_conj hs_inv hmax hq a
    (pathBlockConf G (Nf := Nf) (Nc := Nc)) hθ hpq Y U
  have h2 := classDeficit_pathBlockConf_le_fineSquares hNf hs_conj hq hpq Y U
  have h3 : 2 * θ * classDeficit s p q hpq Y (pathBlockConf G (Nf := Nf) (Nc := Nc) U) ≤
      8 * θ * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U := by
    have h' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ)
    have e : 2 * θ * (4 * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U) =
        8 * θ * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U := by ring
    rw [e] at h'
    exact h'
  have hL0 : 0 ≤ linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) :=
    pow_nonneg (zero_le_one.trans (one_le_linkMoment hs hmax a (mul_nonneg (by norm_num) hθ))) _
  calc ∫ V : Link4D Nc → G, softBlockKer G s a (pathBlockConf G (Nf := Nf) (Nc := Nc)) U V *
        Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G Nc)
      ≤ Real.exp (2 * θ * classDeficit s p q hpq Y (pathBlockConf G (Nf := Nf) (Nc := Nc) U)) *
          linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) := h1
    _ ≤ Real.exp (8 * θ * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U) *
          linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3) hL0
    _ = linkMoment s a (16 * θ) ^ Fintype.card (Link4D Nc) *
          Real.exp (8 * θ * classDeficit s p q hpq (fineSquares (Nf := Nf) p q Y) U) :=
        mul_comm _ _

/-- **A bound of a conditional mean passes through a kernel that precedes it.** Let `Q`, `Q₂`
    be continuous kernels `≥ 0`, `F ≥ 0` a continuous function of the coarsest configurations
    and `g` a continuous function of the middle configurations with
    `∫ Q₂ W V * F V dV ≤ g W` at every `W`. Then at every `U`,
    `∫ compKer Q Q₂ U V * F V dV ≤ ∫ Q U W * g W dW`. -/
theorem integral_compKer_mul_le {Nf Nm Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nm μ)]
    [∀ μ, NeZero (Nc μ)] {Q : (Link4D Nf → G) → (Link4D Nm → G) → ℝ}
    {Q₂ : (Link4D Nm → G) → (Link4D Nc → G) → ℝ} (hQ : Continuous (Function.uncurry Q))
    (hQ0 : ∀ U W, 0 ≤ Q U W) (hQ₂ : Continuous (Function.uncurry Q₂))
    (hQ₂0 : ∀ W V, 0 ≤ Q₂ W V) {F : (Link4D Nc → G) → ℝ} (hF : Continuous F)
    (hF0 : ∀ V, 0 ≤ F V) {g : (Link4D Nm → G) → ℝ} (hg : Continuous g)
    (h : ∀ W, ∫ V, Q₂ W V * F V ∂(linkHaar4D G Nc) ≤ g W) (U : Link4D Nf → G) :
    ∫ V, compKer Q Q₂ U V * F V ∂(linkHaar4D G Nc) ≤
      ∫ W, Q U W * g W ∂(linkHaar4D G Nm) := by
  have hQU : Continuous fun W : Link4D Nm → G ↦ Q U W :=
    hQ.comp (continuous_const.prodMk continuous_id)
  have hjoint : Continuous (Function.uncurry fun (V : Link4D Nc → G) (W : Link4D Nm → G) ↦
      Q₂ W V * Q U W * F V) :=
    ((hQ₂.comp (continuous_snd.prodMk continuous_fst)).mul (hQU.comp continuous_snd)).mul
      (hF.comp continuous_fst)
  have hInt : Integrable (Function.uncurry fun (V : Link4D Nc → G) (W : Link4D Nm → G) ↦
      Q₂ W V * Q U W * F V) ((linkHaar4D G Nc).prod (linkHaar4D G Nm)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun W : Link4D Nm → G ↦ Q U W * g W) (linkHaar4D G Nm) :=
    (hQU.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ V, compKer Q Q₂ U V * F V ∂(linkHaar4D G Nc)
      = ∫ V, ∫ W, Q₂ W V * Q U W * F V ∂(linkHaar4D G Nm) ∂(linkHaar4D G Nc) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change compKer Q Q₂ U V * F V = ∫ W, Q₂ W V * Q U W * F V ∂(linkHaar4D G Nm)
        unfold compKer pushWeight
        exact (integral_mul_const (F V) _).symm
    _ = ∫ W, ∫ V, Q₂ W V * Q U W * F V ∂(linkHaar4D G Nc) ∂(linkHaar4D G Nm) :=
        integral_integral_swap hInt
    _ = ∫ W, Q U W * ∫ V, Q₂ W V * F V ∂(linkHaar4D G Nc) ∂(linkHaar4D G Nm) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
        change ∫ V, Q₂ W V * Q U W * F V ∂(linkHaar4D G Nc) =
          Q U W * ∫ V, Q₂ W V * F V ∂(linkHaar4D G Nc)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change Q₂ W V * Q U W * F V = Q U W * (Q₂ W V * F V)
        ring
    _ ≤ ∫ W, Q U W * g W ∂(linkHaar4D G Nm) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun W ↦ ?_) hi
          (Filter.Eventually.of_forall fun W ↦ ?_)
        · exact mul_nonneg (hQ0 U W)
            (integral_nonneg fun V ↦ mul_nonneg (hQ₂0 W V) (hF0 V))
        · exact mul_le_mul_of_nonneg_left (h W) (hQ0 U W)

end OneStep

/-! ## Section 3. The tower -/

/-- The class `Y` of sites of the lattice `N 0` carried up `J` lattices: at each lattice the
    fine squares of the class below. -/
def towerSquares (N : ℕ → Fin 4 → ℕ) (p q : Fin 4) (Y : Finset (Site4D (N 0))) :
    (J : ℕ) → Finset (Site4D (N J))
  | 0 => Y
  | J + 1 => fineSquares (Nc := N J) (Nf := N (J + 1)) p q (towerSquares N p q Y J)

/-- The class carried up `J` lattices has `4 ^ J` sites for each site of `Y`. -/
theorem card_towerSquares (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]
    (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) {p q : Fin 4} (h : p ≠ q)
    (Y : Finset (Site4D (N 0))) (J : ℕ) :
    (towerSquares N p q Y J).card = 4 ^ J * Y.card := by
  induction J with
  | zero => simp [towerSquares]
  | succ J ih =>
    change (fineSquares (Nc := N J) (Nf := N (J + 1)) p q (towerSquares N p q Y J)).card =
      4 ^ (J + 1) * Y.card
    rw [card_fineSquares (hN J) h, ih]
    ring

section Tower

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable (N : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (N j μ)]

/-- The kernel of `J + 1` block steps: the composite of the soft kernels of the path block map
    from the lattice `N (J + 1)` down to the lattice `N 0`, with the stiffness `a j` at the step
    that lands on `N j`. -/
def towerKer (s : G → ℝ) (a : ℕ → ℝ) :
    (J : ℕ) → (Link4D (N (J + 1)) → G) → (Link4D (N 0) → G) → ℝ
  | 0 => softBlockKer G s (a 0) (pathBlockConf G (Nf := N 1) (Nc := N 0))
  | J + 1 => compKer (softBlockKer G s (a (J + 1))
      (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1)))) (towerKer s a J)

/-- The product of the link moments of the `J + 1` steps of the tower: at the step that lands
    on `N j` the moment at `16 * 8 ^ j * θ`, to the power of the number of links of `N j`. -/
def towerConst (s : G → ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℕ → ℝ
  | 0 => linkMoment s (a 0) (16 * θ) ^ Fintype.card (Link4D (N 0))
  | J + 1 => towerConst s a θ J *
      linkMoment s (a (J + 1)) (16 * (8 ^ (J + 1) * θ)) ^ Fintype.card (Link4D (N (J + 1)))

/-- The kernel of the tower is continuous. -/
theorem continuous_towerKer {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ) (J : ℕ) :
    Continuous (Function.uncurry (towerKer N s a J)) := by
  induction J with
  | zero =>
    exact continuous_softBlockKer G hs (a 0)
      (continuous_pathBlockConf G (Nf := N 1) (Nc := N 0))
  | succ J ih =>
    exact continuous_compKer (continuous_softBlockKer G hs (a (J + 1))
      (continuous_pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1)))) ih

omit [T2Space G] [SecondCountableTopology G] in
/-- The kernel of the tower is `≥ 0`. -/
theorem towerKer_nonneg {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ) (J : ℕ) :
    ∀ (U : Link4D (N (J + 1)) → G) (V : Link4D (N 0) → G), 0 ≤ towerKer N s a J U V := by
  induction J with
  | zero =>
    exact softBlockKer_nonneg G hs (a 0) (pathBlockConf G (Nf := N 1) (Nc := N 0))
  | succ J ih =>
    exact compKer_nonneg (softBlockKer_nonneg G hs (a (J + 1))
      (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1)))) ih

/-- The kernel of the tower has unit integral. -/
theorem integral_towerKer {s : G → ℝ} (hs : Continuous s) (a : ℕ → ℝ) (J : ℕ) :
    ∀ U : Link4D (N (J + 1)) → G,
      ∫ V : Link4D (N 0) → G, towerKer N s a J U V ∂(linkHaar4D G (N 0)) = 1 := by
  induction J with
  | zero =>
    exact integral_softBlockKer G hs (a 0) (pathBlockConf G (Nf := N 1) (Nc := N 0))
  | succ J ih =>
    exact integral_compKer (continuous_softBlockKer G hs (a (J + 1))
        (continuous_pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))))
      (integral_softBlockKer G hs (a (J + 1))
        (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))))
      (continuous_towerKer N hs a J) ih

omit [T2Space G] [SecondCountableTopology G] in
/-- The constant of the tower is `≥ 0`. -/
theorem towerConst_nonneg {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g, s g ≤ s 1)
    (a : ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (J : ℕ) : 0 ≤ towerConst N s a θ J := by
  induction J with
  | zero =>
    exact pow_nonneg (zero_le_one.trans
      (one_le_linkMoment hs hmax (a 0) (mul_nonneg (by norm_num) hθ))) _
  | succ J ih =>
    exact mul_nonneg ih (pow_nonneg (zero_le_one.trans
      (one_le_linkMoment hs hmax (a (J + 1))
        (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _) hθ)))) _)

/-- **The conditional moment through the tower, at every configuration of the finest
    lattice.** Along lattices `N (j + 1) = 2 * N j`, for `s` continuous, a class function,
    even, greatest at `1`, with `s 1 - s (x y) ≤ 2 (s 1 - s x) + 2 (s 1 - s y)`, `θ ≥ 0` and a
    set `Y` of sites of `N 0`: the integral of the kernel of the tower against `exp (θ D_Y V)`
    is at most the constant of the tower times
    `exp (8 ^ (J + 1) θ D_(towerSquares (J + 1)) U)`. -/
theorem integral_towerKer_mul_exp_classDeficit_le (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    (a : ℕ → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) {p q : Fin 4} (hpq : p < q)
    (Y : Finset (Site4D (N 0))) (J : ℕ) :
    ∀ U : Link4D (N (J + 1)) → G,
      ∫ V : Link4D (N 0) → G, towerKer N s a J U V *
          Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G (N 0)) ≤
        towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
          classDeficit s p q hpq (towerSquares N p q Y (J + 1)) U) := by
  induction J with
  | zero =>
    intro U
    have h := integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le (hN 0) hs hs_conj
      hs_inv hmax hq (a 0) hθ hpq Y U
    have e : (8 : ℝ) ^ (0 + 1) * θ = 8 * θ := by norm_num
    rw [e]
    exact h
  | succ J ih =>
    intro U
    have hθJ : 0 ≤ 8 ^ (J + 1) * θ := mul_nonneg (pow_nonneg (by norm_num) _) hθ
    have hc0 := towerConst_nonneg N hs hmax a hθ J
    have hcF : Continuous fun V : Link4D (N 0) → G ↦
        Real.exp (θ * classDeficit s p q hpq Y V) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_classDeficit hs p q hpq Y))
    have hcE : Continuous fun W : Link4D (N (J + 1)) → G ↦ Real.exp (8 ^ (J + 1) * θ *
        classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W) :=
      Real.continuous_exp.comp (continuous_const.mul
        (continuous_classDeficit hs p q hpq (towerSquares N p q Y (J + 1))))
    have hcg : Continuous fun W : Link4D (N (J + 1)) → G ↦
        towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
          classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W) :=
      continuous_const.mul hcE
    have hA := integral_compKer_mul_le
      (continuous_softBlockKer G hs (a (J + 1))
        (continuous_pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))))
      (softBlockKer_nonneg G hs (a (J + 1))
        (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))))
      (continuous_towerKer N hs a J) (towerKer_nonneg N hs a J) hcF
      (fun V ↦ (Real.exp_pos _).le) hcg ih U
    have hB := integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le (hN (J + 1)) hs
      hs_conj hs_inv hmax hq (a (J + 1)) hθJ hpq (towerSquares N p q Y (J + 1)) U
    have e1 : ∫ W : Link4D (N (J + 1)) → G, softBlockKer G s (a (J + 1))
        (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
        (towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
          classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W))
        ∂(linkHaar4D G (N (J + 1))) =
        towerConst N s a θ J * ∫ W : Link4D (N (J + 1)) → G, softBlockKer G s (a (J + 1))
          (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
          Real.exp (8 ^ (J + 1) * θ *
            classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W)
          ∂(linkHaar4D G (N (J + 1))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
      change softBlockKer G s (a (J + 1))
          (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
          (towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
            classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W)) =
        towerConst N s a θ J * (softBlockKer G s (a (J + 1))
          (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
          Real.exp (8 ^ (J + 1) * θ *
            classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W))
      ring
    have e2 : (8 : ℝ) * (8 ^ (J + 1) * θ) = 8 ^ (J + 1 + 1) * θ := by ring
    rw [e2] at hB
    change ∫ V : Link4D (N 0) → G, compKer (softBlockKer G s (a (J + 1))
        (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1)))) (towerKer N s a J) U V *
        Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G (N 0)) ≤
      towerConst N s a θ J * linkMoment s (a (J + 1)) (16 * (8 ^ (J + 1) * θ)) ^
          Fintype.card (Link4D (N (J + 1))) *
        Real.exp (8 ^ (J + 1 + 1) * θ * classDeficit s p q hpq
          (fineSquares (Nc := N (J + 1)) (Nf := N (J + 1 + 1)) p q
            (towerSquares N p q Y (J + 1))) U)
    calc ∫ V : Link4D (N 0) → G, compKer (softBlockKer G s (a (J + 1))
          (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1)))) (towerKer N s a J) U V *
          Real.exp (θ * classDeficit s p q hpq Y V) ∂(linkHaar4D G (N 0))
        ≤ ∫ W : Link4D (N (J + 1)) → G, softBlockKer G s (a (J + 1))
            (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
            (towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
              classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W))
            ∂(linkHaar4D G (N (J + 1))) := hA
      _ = towerConst N s a θ J * ∫ W : Link4D (N (J + 1)) → G, softBlockKer G s (a (J + 1))
            (pathBlockConf G (Nf := N (J + 1 + 1)) (Nc := N (J + 1))) U W *
            Real.exp (8 ^ (J + 1) * θ *
              classDeficit s p q hpq (towerSquares N p q Y (J + 1)) W)
            ∂(linkHaar4D G (N (J + 1))) := e1
      _ ≤ towerConst N s a θ J * (linkMoment s (a (J + 1)) (16 * (8 ^ (J + 1) * θ)) ^
            Fintype.card (Link4D (N (J + 1))) *
          Real.exp (8 ^ (J + 1 + 1) * θ * classDeficit s p q hpq
            (fineSquares (Nc := N (J + 1)) (Nf := N (J + 1 + 1)) p q
              (towerSquares N p q Y (J + 1))) U)) :=
          mul_le_mul_of_nonneg_left hB hc0
      _ = towerConst N s a θ J * linkMoment s (a (J + 1)) (16 * (8 ^ (J + 1) * θ)) ^
            Fintype.card (Link4D (N (J + 1))) *
          Real.exp (8 ^ (J + 1 + 1) * θ * classDeficit s p q hpq
            (fineSquares (Nc := N (J + 1)) (Nf := N (J + 1 + 1)) p q
              (towerSquares N p q Y (J + 1))) U) := (mul_assoc _ _ _).symm

/-- **The part the exponential cut-off of the deficit of a class of squares of the coarsest
    lattice keeps under the coarse weight of the tower.** Along lattices `N (j + 1) = 2 * N j`
    with `N J = 2 n'`, for `s` as before, an open `W ∋ 1` with `s (a b c⁻¹ d⁻¹) ≥ m` on `W`,
    `0 ≤ θ` and `8 ^ (J + 1) θ ≤ β`:
    `(1 - towerConst * K ^ #(towerSquares (J + 1)) * exp (-(θ t))) * Z ≤
      ∫ max 0 (1 - exp (θ (D_Y V - t))) * coarse weight of the tower at V dV`,
    `K` the one-square constant and `Z` the total of the lattice `N (J + 1)` at `β`. -/
theorem tower_coarse_class_expCut_part (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (J : ℕ)
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, N J μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    (a : ℕ → ℝ) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 8 ^ (J + 1) * θ ≤ β) {p q : Fin 4}
    (hpq : p < q) (Y : Finset (Site4D (N 0))) (t : ℝ) :
    (1 - towerConst N s a θ J *
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^
          (towerSquares N p q Y (J + 1)).card * Real.exp (-(θ * t))) *
        wilsonPartition4D G s β (N (J + 1)) ≤
      ∫ V : Link4D (N 0) → G, expCut θ t (classDeficit s p q hpq Y V) *
        coarseBoltzmann4D G (towerKer N s a J) s β V ∂(linkHaar4D G (N 0)) := by
  obtain ⟨σ, hσ1, hσ0⟩ := exists_perm_plane p q hpq
  have h2p : σ 2 ≠ p := by
    rw [← hσ1]
    exact σ.injective.ne (by decide)
  have h2q : σ 2 ≠ q := by
    rw [← hσ0]
    exact σ.injective.ne (by decide)
  have h3p : σ 3 ≠ p := by
    rw [← hσ1]
    exact σ.injective.ne (by decide)
  have h3q : σ 3 ≠ q := by
    rw [← hσ0]
    exact σ.injective.ne (by decide)
  have hY : ∀ y ∈ towerSquares N p q Y (J + 1),
      (y (σ 2)).val % 2 = 0 ∧ (y (σ 3)).val % 2 = 0 := fun y hy ↦
    ⟨fineSquares_val_mod_two (hN J) h2p h2q (towerSquares N p q Y J) y hy,
      fineSquares_val_mod_two (hN J) h3p h3q (towerSquares N p q Y J) y hy⟩
  have hθJ : 0 ≤ 8 ^ (J + 1) * θ := mul_nonneg (pow_nonneg (by norm_num) _) hθ0
  have hc0 := towerConst_nonneg N hs hmax a hθ0 J
  have hfine := integral_exp_classDeficit_mul_wilson_le (N := N (J + 1)) (N J) (hN J) n' hn'
    hs hs_conj hs_inv hmax hW h1W hm hθJ hθβ hpq σ hσ1 hσ0 Nat.zero_lt_two Nat.zero_lt_two
    (towerSquares N p q Y (J + 1)) hY
  have hcg : Continuous fun U : Link4D (N (J + 1)) → G ↦
      towerConst N s a θ J * Real.exp (8 ^ (J + 1) * θ *
        classDeficit s p q hpq (towerSquares N p q Y (J + 1)) U) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_classDeficit hs p q hpq (towerSquares N p q Y (J + 1)))))
  have hfine' : ∫ U : Link4D (N (J + 1)) → G, towerConst N s a θ J *
      Real.exp (8 ^ (J + 1) * θ * classDeficit s p q hpq (towerSquares N p q Y (J + 1)) U) *
      wilsonBoltzmann4D s β U ∂(linkHaar4D G (N (J + 1))) ≤
      towerConst N s a θ J *
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^
          (towerSquares N p q Y (J + 1)).card * wilsonPartition4D G s β (N (J + 1)) := by
    have e : (fun U : Link4D (N (J + 1)) → G ↦ towerConst N s a θ J *
        Real.exp (8 ^ (J + 1) * θ *
          classDeficit s p q hpq (towerSquares N p q Y (J + 1)) U) *
        wilsonBoltzmann4D s β U) =
        fun U ↦ towerConst N s a θ J * (Real.exp (8 ^ (J + 1) * θ *
          classDeficit s p q hpq (towerSquares N p q Y (J + 1)) U) *
          wilsonBoltzmann4D s β U) := by
      funext U
      ring
    rw [e, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hfine hc0
  exact coarse_expCut_part (continuous_towerKer N hs a J) (integral_towerKer N hs a J)
    (towerKer_nonneg N hs a J) hs β (continuous_classDeficit hs p q hpq Y) hcg (t := t)
    (integral_towerKer_mul_exp_classDeficit_le N hN hs hs_conj hs_inv hmax hq a hθ0 hpq Y J)
    hfine'

/-- **The product of the cut-offs of finitely many classes of squares of the coarsest lattice
    under the coarse weight of the tower.** For classes `i` of a finite index type, each a
    plane `(p_i, q_i)` with its set `Y_i` of sites of `N 0`, and levels `t_i`: the product of
    the cut-offs keeps the part
    `1 - ∑_i towerConst * K ^ #(towerSquares_i (J + 1)) * exp (-(θ t_i))` of the total of the
    lattice `N (J + 1)`. -/
theorem tower_coarse_classes_expCut_part (hN : ∀ j μ, N (j + 1) μ = 2 * N j μ) (J : ℕ)
    (n' : Fin 4 → ℕ) (hn' : ∀ μ, N J μ = 2 * n' μ) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g, s g ≤ s 1)
    (hq : ∀ x y : G, s 1 - s (x * y) ≤ 2 * (s 1 - s x) + 2 * (s 1 - s y))
    {W : Set G} (hW : IsOpen W) (h1W : (1 : G) ∈ W) {mfl : ℝ}
    (hm : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, mfl ≤ s (a * b * c⁻¹ * d⁻¹))
    (a : ℕ → ℝ) {β θ : ℝ} (hθ0 : 0 ≤ θ) (hθβ : 8 ^ (J + 1) * θ ≤ β) {ι : Type*}
    [Fintype ι] (p q : ι → Fin 4) (hpq : ∀ i, p i < q i)
    (Y : ι → Finset (Site4D (N 0))) (t : ι → ℝ) :
    (1 - ∑ i, towerConst N s a θ J *
        ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^
          (towerSquares N (p i) (q i) (Y i) (J + 1)).card * Real.exp (-(θ * t i))) *
        wilsonPartition4D G s β (N (J + 1)) ≤
      ∫ V : Link4D (N 0) → G,
        (∏ i, expCut θ (t i) (classDeficit s (p i) (q i) (hpq i) (Y i) V)) *
        coarseBoltzmann4D G (towerKer N s a J) s β V ∂(linkHaar4D G (N 0)) := by
  have hK := continuous_towerKer N hs a J
  have hcC : Continuous (coarseBoltzmann4D G (towerKer N s a J) s β) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hK hs β
  have hZ : ∫ V : Link4D (N 0) → G, coarseBoltzmann4D G (towerKer N s a J) s β V
      ∂(linkHaar4D G (N 0)) = wilsonPartition4D G s β (N (J + 1)) :=
    wilsonPartition4D_soft_block_eq G hK (integral_towerKer N hs a J) hs β
  have hcχ : ∀ i, Continuous fun V : Link4D (N 0) → G ↦
      expCut θ (t i) (classDeficit s (p i) (q i) (hpq i) (Y i) V) := fun i ↦
    (continuous_expCut θ (t i)).comp (continuous_classDeficit hs (p i) (q i) (hpq i) (Y i))
  have h := one_sub_sum_mul_integral_le_integral_prod (linkHaar4D G (N 0)) Finset.univ
    (P := coarseBoltzmann4D G (towerKer N s a J) s β)
    (χ := fun i V ↦ expCut θ (t i) (classDeficit s (p i) (q i) (hpq i) (Y i) V))
    (ε := fun i ↦ towerConst N s a θ J *
      ((((probHaar G) W).toReal)⁻¹ ^ 16 * Real.exp (24 * β * (s 1 - mfl))) ^
        (towerSquares N (p i) (q i) (Y i) (J + 1)).card * Real.exp (-(θ * t i)))
    (fun V ↦ coarseBoltzmann4D_nonneg (towerKer_nonneg N hs a J) s β V)
    (hcC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun i _ V ↦ expCut_nonneg _ _ _) (fun i _ V ↦ expCut_le_one _ _ _)
    (fun i _ ↦ ((hcχ i).mul hcC).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_finsetProd _ fun i _ ↦ hcχ i).mul hcC).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun i _ ↦ by
      rw [hZ]
      exact tower_coarse_class_expCut_part N hN J n' hn' hs hs_conj hs_inv hmax hq hW h1W hm
        a hθ0 hθβ (hpq i) (Y i) (t i))
  rw [hZ] at h
  exact h

end Tower

end

end Aperanton.ConditionalMomentThroughATowerOfPathBlockKernels4D
