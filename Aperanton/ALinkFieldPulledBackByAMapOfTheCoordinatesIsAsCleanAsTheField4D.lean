/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACleanChangeInABoxCostsAGaugeInvariantPotentialLittleByAMovingMirror4D
/-!
# A link field pulled back by a map of the coordinates is as clean as the field

Namespace `Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D`.

## What it binds

Two tori and a map between them that moves every coordinate by itself (`CoordMap`): neighbouring
places go to neighbouring places or to the same place (`FitMap`), and `dir` says which of the three
it is. The PULL-BACK of a link field with values in any group (`pullBack`) has along a link the link
of the image, its inverse if the image is run through backwards, and the unit if the map stays
there. A field is `s`-clean on a set of sites (`CleanOn`) if the product round every square with its
corners in the set has a length of at most `s`, for a length of the group as in root 2983.

## What it proves

1. `cleanOn_pullBack`: THE PULL-BACK OF A CLEAN FIELD IS CLEAN, with the same number: if the field
   is `s`-clean on a set and the map goes to this set, the pull-back is `s`-clean.
2. `pullBack_gauge`: the pull-back of a gauge transform is the gauge transform of the pull-back;
   `pullBack_comp`: one pull-back after another is the pull-back by the composed map;
   `pullBack_moveBy`: a translation moves the links.
3. `pullBack_eq_of_eq_on`: the pull-back reads the field on the image only; `pullBack_congr`: its
   value on a link reads the map at the two ends of the link only.
4. `length_lowered`: ONE STEP OF ONE LAYER. If a map is lowered by one step at one place of one axis
   (`Lowers`), then after a gauge transformation (`layerGauge`) the pulled-back field moves on the
   links of that layer alone, and there by the length of one square of the field.

## The proof

The product round a square of the torus is taken to a product round a square whose sides are moves
(`moveLoop`). If one of the two axes stays, it is the unit. In the four other cases it is a
conjugate of the product round a square of the lattice with the same four corners, or of its inverse
(`length_moveLoop`). For statement 4 the gauge transformation is the link from the lower image to
the upper one. Then the link of one field times the inverse of the link of the other one is again a
product round a square of moves.

## The row

Maps that run up and down in the cells of a torus read a field in a chosen box, at every side of the
torus. The comparison of the actions of two fields that agree off a box takes them as they are: the
pulled-back fields are clean on the whole torus. A word of such runs is changed into another one by
steps of layers, so by moves of single links between clean fields; for each of them the exchange of
outsides pays for one link, and the sum pays for the number of the links and not for its square.

## The constants at the values the hypotheses force

There is no constant: the number `s` of the field is the number of the pull-back, for any four sides
of both tori. In statement 4 the axis has more than one place.

## The controls

The constant map gives the unit field; the identity gives the field. For the mirror (`dir` is `down`
at every place) the pull-back is the field of the moving mirror of root 2983. The forged claim that
a step of a layer moves no link is refused.

## The field it works towards

The comparison of the actions of two clean fields of a level that agree off a box, with constants
that read neither the box nor the level, for the chance of a rough place at the next level and the
exchange of outsides (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root
2935).

## The names it supplies

`Move`; `backMove`; `Fits`; `CoordMap`; `FitMap`; `Goes`; `onSites`; `shift_self_apply`;
`shift_apply_of_ne`; `onSites_shift`; `goes_onSites`; `dir_shift_of_ne`; `compMap`; `onSites_comp`;
`moveBy`; `moveBy_fit`; `moveVal`; `pullBack`; `moveVal_gauge`; `pullBack_gauge`; `moveVal_back`;
`pullBack_comp`; `pullBack_moveBy`; `CleanOn`; `cleanOn_univ`; `cleanOn_mono`; `moveLoop`;
`moveLoop_stay_left`; `moveLoop_stay_right`; `length_moveLoop`; `cleanOn_pullBack`;
`pullBack_eq_of_eq_on`; `pullBack_congr`; `onAxis`; `onAxis_val_self`; `onAxis_dir_self`;
`onAxis_val_of_ne`; `onAxis_dir_of_ne`; `onAxis_fit`; `Lowers`; `shift_inj`; `onSites_of_lowers`;
`onSites_at_layer`; `layerGauge`; `layerGauge_at`; `layerGauge_off`; `lowered_eq_axis`;
`lowered_eq_off`; `length_lowered_layer`; `length_lowered`.

## The domain of the statements

Link fields with values in any group on tori with four sides; a length function `IsLength` as in
root 2983; every map of the coordinates that fits.
-/

set_option autoImplicit false

namespace Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D



noncomputable section

open Aperanton.LatticeGaugeModel4D
open Aperanton.MovingMirror4D (IsLength loop loop_swap Clean clean_iff)

/-! ## Section 1. Maps that move every coordinate by itself -/

section Maps

/-- What a map does along one link: one step up, nothing, or one step down. -/
inductive Move
  | up
  | stay
  | down

/-- The move backwards. -/
def backMove : Move → Move
  | Move.up => Move.down
  | Move.stay => Move.stay
  | Move.down => Move.up

/-- The move `d` takes the place `a` to the place `b`. -/
def Fits {n : ℕ} (d : Move) (a b : ZMod n) : Prop :=
  match d with
  | Move.up => b = a + 1
  | Move.stay => b = a
  | Move.down => a = b + 1

/-- A map between two tori that moves every coordinate by itself: the image of a place, and what the
    map does along the link that starts there. -/
structure CoordMap (N' N : Fin 4 → ℕ) where
  val : (μ : Fin 4) → ZMod (N' μ) → ZMod (N μ)
  dir : (μ : Fin 4) → ZMod (N' μ) → Move

/-- **THE MAP FITS**: neighbouring places go to neighbouring places or to the same place, as `dir`
    says. -/
def FitMap {N' N : Fin 4 → ℕ} (φ : CoordMap N' N) : Prop :=
  ∀ μ i, Fits (φ.dir μ i) (φ.val μ i) (φ.val μ (i + 1))

/-- The move `d` in the direction `μ` takes the site `a` to the site `b`. -/
def Goes {N : Fin 4 → ℕ} (d : Move) (a b : Site4D N) (μ : Fin 4) : Prop :=
  match d with
  | Move.up => b = shiftSite4D a μ
  | Move.stay => b = a
  | Move.down => a = shiftSite4D b μ

variable {N'' N' N : Fin 4 → ℕ}

/-- The image of a site. -/
def onSites (φ : CoordMap N' N) (x : Site4D N') : Site4D N := fun μ ↦ φ.val μ (x μ)

theorem shift_self_apply (x : Site4D N) (μ : Fin 4) : shiftSite4D x μ μ = x μ + 1 := by
  unfold shiftSite4D
  rw [Function.update_self]

theorem shift_apply_of_ne (x : Site4D N) {μ κ : Fin 4} (h : κ ≠ μ) :
    shiftSite4D x μ κ = x κ := by
  unfold shiftSite4D
  rw [Function.update_of_ne h]

theorem onSites_shift (φ : CoordMap N' N) (x : Site4D N') (μ : Fin 4) :
    onSites φ (shiftSite4D x μ) = Function.update (onSites φ x) μ (φ.val μ (x μ + 1)) := by
  funext κ
  by_cases h : κ = μ
  · subst h
    rw [Function.update_self]
    exact congrArg (φ.val κ) (shift_self_apply x κ)
  · rw [Function.update_of_ne h]
    exact congrArg (φ.val κ) (shift_apply_of_ne x h)

/-- The ends of a link go to the ends of its image. -/
theorem goes_onSites {φ : CoordMap N' N} (hφ : FitMap φ) (x : Site4D N') (μ : Fin 4) :
    Goes (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ := by
  have h1 := hφ μ (x μ)
  rw [onSites_shift]
  cases h : φ.dir μ (x μ) with
  | up =>
    rw [h] at h1
    exact congrArg (Function.update (onSites φ x) μ) h1
  | stay =>
    rw [h] at h1
    exact (congrArg (Function.update (onSites φ x) μ) h1).trans (Function.update_eq_self μ _)
  | down =>
    rw [h] at h1
    have h2 : onSites φ x μ = φ.val μ (x μ + 1) + 1 := h1
    change onSites φ x = shiftSite4D (Function.update (onSites φ x) μ (φ.val μ (x μ + 1))) μ
    unfold shiftSite4D
    rw [Function.update_self, Function.update_idem, ← h2, Function.update_eq_self]

/-- A step along another axis does not change the move. -/
theorem dir_shift_of_ne (φ : CoordMap N' N) (x : Site4D N') {μ ν : Fin 4} (h : μ ≠ ν) :
    φ.dir μ (shiftSite4D x ν μ) = φ.dir μ (x μ) :=
  congrArg (φ.dir μ) (shift_apply_of_ne x h)

/-- One map after the other: first `ψ`, then `φ`. -/
def compMap (φ : CoordMap N' N) (ψ : CoordMap N'' N') : CoordMap N'' N where
  val μ i := φ.val μ (ψ.val μ i)
  dir μ i := match ψ.dir μ i with
    | Move.up => φ.dir μ (ψ.val μ i)
    | Move.stay => Move.stay
    | Move.down => backMove (φ.dir μ (ψ.val μ (i + 1)))

theorem onSites_comp (φ : CoordMap N' N) (ψ : CoordMap N'' N') (x : Site4D N'') :
    onSites (compMap φ ψ) x = onSites φ (onSites ψ x) := rfl

/-- The translation of a torus by `v`. -/
def moveBy (v : Site4D N) : CoordMap N N where
  val μ i := i + v μ
  dir _ _ := Move.up

theorem moveBy_fit (v : Site4D N) : FitMap (moveBy v) := by
  intro μ i
  change i + 1 + v μ = i + v μ + 1
  exact add_right_comm i 1 (v μ)

end Maps

/-! ## Section 2. The pull-back of a link field -/

section Pull

variable {N'' N' N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- What a field has along a move from `a` to `b` in the direction `μ`. -/
def moveVal (U : Link4D N → G) (d : Move) (a b : Site4D N) (μ : Fin 4) : G :=
  match d with
  | Move.up => U (a, μ)
  | Move.stay => 1
  | Move.down => (U (b, μ))⁻¹

/-- **THE PULL-BACK OF A LINK FIELD** by a map that moves every coordinate by itself: the link of
    the image, its inverse if the image is run through backwards, and the unit where the map
    stays. -/
def pullBack (φ : CoordMap N' N) (U : Link4D N → G) : Link4D N' → G := fun e ↦
  moveVal U (φ.dir e.2 (e.1 e.2)) (onSites φ e.1) (onSites φ (shiftSite4D e.1 e.2)) e.2

/-- The pull-back of a gauge transform is the gauge transform of the pull-back. -/
theorem moveVal_gauge (g : Site4D N → G) (U : Link4D N → G) {d : Move} {a b : Site4D N}
    {μ : Fin 4} (h : Goes d a b μ) :
    moveVal (gaugeTransform4D g U) d a b μ = g a * moveVal U d a b μ * (g b)⁻¹ := by
  cases d with
  | up =>
    have e : b = shiftSite4D a μ := h
    rw [e]
    rfl
  | stay =>
    have e : b = a := h
    rw [e]
    change (1 : G) = g a * 1 * (g a)⁻¹
    rw [mul_one, mul_inv_cancel]
  | down =>
    have e : a = shiftSite4D b μ := h
    rw [e]
    change (g b * U (b, μ) * (g (shiftSite4D b μ))⁻¹)⁻¹ =
      g (shiftSite4D b μ) * (U (b, μ))⁻¹ * (g b)⁻¹
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

theorem pullBack_gauge {φ : CoordMap N' N} (hφ : FitMap φ) (g : Site4D N → G) (U : Link4D N → G) :
    pullBack φ (gaugeTransform4D g U) =
      gaugeTransform4D (fun x ↦ g (onSites φ x)) (pullBack φ U) := by
  funext e
  exact moveVal_gauge g U (goes_onSites hφ e.1 e.2)

/-- A move run through backwards. -/
theorem moveVal_back (U : Link4D N → G) (d : Move) (a b : Site4D N) (μ : Fin 4) :
    moveVal U (backMove d) b a μ = (moveVal U d a b μ)⁻¹ := by
  cases d with
  | up => rfl
  | stay => exact inv_one.symm
  | down => exact (inv_inv _).symm

/-- **ONE PULL-BACK AFTER THE OTHER.** -/
theorem pullBack_comp (φ : CoordMap N' N) {ψ : CoordMap N'' N'} (hψ : FitMap ψ)
    (U : Link4D N → G) : pullBack ψ (pullBack φ U) = pullBack (compMap φ ψ) U := by
  funext e
  obtain ⟨x, μ⟩ := e
  have h1 := goes_onSites hψ x μ
  have e1 : onSites ψ (shiftSite4D x μ) μ = ψ.val μ (x μ + 1) :=
    congrArg (ψ.val μ) (shift_self_apply x μ)
  change moveVal (pullBack φ U) (ψ.dir μ (x μ)) (onSites ψ x) (onSites ψ (shiftSite4D x μ)) μ =
    moveVal U (match ψ.dir μ (x μ) with
      | Move.up => φ.dir μ (ψ.val μ (x μ))
      | Move.stay => Move.stay
      | Move.down => backMove (φ.dir μ (ψ.val μ (x μ + 1)))) (onSites φ (onSites ψ x))
        (onSites φ (onSites ψ (shiftSite4D x μ))) μ
  cases h : ψ.dir μ (x μ) with
  | up =>
    rw [h] at h1
    have e2 : onSites ψ (shiftSite4D x μ) = shiftSite4D (onSites ψ x) μ := h1
    rw [e2]
    rfl
  | stay => rfl
  | down =>
    rw [h] at h1
    have e2 : onSites ψ x = shiftSite4D (onSites ψ (shiftSite4D x μ)) μ := h1
    change (moveVal U (φ.dir μ (onSites ψ (shiftSite4D x μ) μ))
      (onSites φ (onSites ψ (shiftSite4D x μ)))
      (onSites φ (shiftSite4D (onSites ψ (shiftSite4D x μ)) μ)) μ)⁻¹ =
        moveVal U (backMove (φ.dir μ (ψ.val μ (x μ + 1)))) (onSites φ (onSites ψ x))
          (onSites φ (onSites ψ (shiftSite4D x μ))) μ
    rw [moveVal_back, e1, ← e2]

/-- A translation of the torus moves the links. -/
theorem pullBack_moveBy (v : Site4D N) (U : Link4D N → G) :
    pullBack (moveBy v) U = fun e ↦ U (e.1 + v, e.2) := rfl

end Pull

/-! ## Section 3. The pull-back of a clean field is clean -/

section Squares

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ}

/-- A field is `s`-CLEAN ON a set of sites if the product round every square with its corners in the
    set has a length of at most `s`. -/
def CleanOn (δ : G → ℝ) (s : ℝ) (A : Set (Site4D N)) (U : Link4D N → G) : Prop :=
  ∀ x μ ν, μ ≠ ν → x ∈ A → shiftSite4D x μ ∈ A → shiftSite4D x ν ∈ A →
    shiftSite4D (shiftSite4D x μ) ν ∈ A → δ (loop U x μ ν) ≤ s

theorem cleanOn_univ (hδ : IsLength δ) {s : ℝ} {U : Link4D N → G} :
    CleanOn δ s Set.univ U ↔ Clean δ s U := by
  rw [clean_iff hδ]
  exact ⟨fun h x μ ν hne ↦ h x μ ν hne trivial trivial trivial trivial,
    fun h x μ ν hne _ _ _ _ ↦ h x μ ν hne⟩

theorem cleanOn_mono {s : ℝ} {A B : Set (Site4D N)} (h : B ⊆ A) {U : Link4D N → G}
    (hU : CleanOn δ s A U) : CleanOn δ s B U :=
  fun x μ ν hne h1 h2 h3 h4 ↦ hU x μ ν hne (h h1) (h h2) (h h3) (h h4)

/-- The product round a square whose sides are moves of a map. -/
def moveLoop (U : Link4D N → G) (m n : Move) (a b c d : Site4D N) (μ ν : Fin 4) : G :=
  moveVal U m a b μ * moveVal U n b d ν * (moveVal U m c d μ)⁻¹ * (moveVal U n a c ν)⁻¹

theorem moveLoop_stay_left (U : Link4D N → G) (n : Move) {a b c d : Site4D N} (μ ν : Fin 4)
    (h1 : b = a) (h3 : d = c) : moveLoop U Move.stay n a b c d μ ν = 1 := by
  rw [h1, h3]
  change 1 * moveVal U n a c ν * (1 : G)⁻¹ * (moveVal U n a c ν)⁻¹ = 1
  rw [one_mul, inv_one, mul_one, mul_inv_cancel]

theorem moveLoop_stay_right (U : Link4D N → G) (m : Move) {a b c d : Site4D N} (μ ν : Fin 4)
    (h2 : d = b) (h4 : c = a) : moveLoop U m Move.stay a b c d μ ν = 1 := by
  rw [h2, h4]
  change moveVal U m a b μ * 1 * (moveVal U m a b μ)⁻¹ * (1 : G)⁻¹ = 1
  rw [mul_one, inv_one, mul_one, mul_inv_cancel]

/-- **THE SQUARE OF THE IMAGE.** The product round a square whose sides are moves is the unit, or it
    has the length of the product round a square of the lattice with the same four corners. -/
theorem length_moveLoop (hδ : IsLength δ) (U : Link4D N → G) {m n : Move} {a b c d : Site4D N}
    {μ ν : Fin 4} {A : Set (Site4D N)} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h1 : Goes m a b μ) (h2 : Goes n b d ν) (h3 : Goes m c d μ) (h4 : Goes n a c ν) :
    δ (moveLoop U m n a b c d μ ν) = 0 ∨
      ∃ z, z ∈ A ∧ shiftSite4D z μ ∈ A ∧ shiftSite4D z ν ∈ A ∧
        shiftSite4D (shiftSite4D z μ) ν ∈ A ∧
          δ (moveLoop U m n a b c d μ ν) = δ (loop U z μ ν) := by
  cases m with
  | stay => exact Or.inl ((congrArg δ (moveLoop_stay_left U n μ ν h1 h3)).trans hδ.one)
  | up =>
    have e1 : b = shiftSite4D a μ := h1
    have e3 : d = shiftSite4D c μ := h3
    cases n with
    | stay => exact Or.inl ((congrArg δ (moveLoop_stay_right U Move.up μ ν h2 h4)).trans hδ.one)
    | up =>
      have e2 : d = shiftSite4D b ν := h2
      have e4 : c = shiftSite4D a ν := h4
      have e5 : loop U a μ ν = U (a, μ) * U (b, ν) * (U (c, μ))⁻¹ * (U (a, ν))⁻¹ := by
        unfold loop
        rw [← e1, ← e4]
      exact Or.inr ⟨a, ha, by rw [← e1]; exact hb, by rw [← e4]; exact hc,
        by rw [← e1, ← e2]; exact hd, congrArg δ e5.symm⟩
    | down =>
      have e2 : b = shiftSite4D d ν := h2
      have e4 : a = shiftSite4D c ν := h4
      have e5 : loop U c μ ν = U (c, μ) * U (d, ν) * (U (a, μ))⁻¹ * (U (c, ν))⁻¹ := by
        unfold loop
        rw [← e3, ← e4]
      have e6 : moveLoop U Move.up Move.down a b c d μ ν =
          (U (c, ν))⁻¹ * (loop U c μ ν)⁻¹ * ((U (c, ν))⁻¹)⁻¹ := by
        rw [e5]
        change U (a, μ) * (U (d, ν))⁻¹ * (U (c, μ))⁻¹ * ((U (c, ν))⁻¹)⁻¹ = _
        group
      exact Or.inr ⟨c, hc, by rw [← e3]; exact hd, by rw [← e4]; exact ha,
        by rw [← e3, ← e2]; exact hb,
        (congrArg δ e6).trans ((hδ.conj _ _).trans (hδ.inv _))⟩
  | down =>
    have e1 : a = shiftSite4D b μ := h1
    have e3 : c = shiftSite4D d μ := h3
    cases n with
    | stay =>
      exact Or.inl ((congrArg δ (moveLoop_stay_right U Move.down μ ν h2 h4)).trans hδ.one)
    | up =>
      have e2 : d = shiftSite4D b ν := h2
      have e4 : c = shiftSite4D a ν := h4
      have e5 : loop U b μ ν = U (b, μ) * U (a, ν) * (U (d, μ))⁻¹ * (U (b, ν))⁻¹ := by
        unfold loop
        rw [← e1, ← e2]
      have e6 : moveLoop U Move.down Move.up a b c d μ ν =
          (U (b, μ))⁻¹ * (loop U b μ ν)⁻¹ * ((U (b, μ))⁻¹)⁻¹ := by
        rw [e5]
        change (U (b, μ))⁻¹ * U (b, ν) * ((U (d, μ))⁻¹)⁻¹ * (U (a, ν))⁻¹ = _
        group
      exact Or.inr ⟨b, hb, by rw [← e1]; exact ha, by rw [← e2]; exact hd,
        by rw [← e1, ← e4]; exact hc,
        (congrArg δ e6).trans ((hδ.conj _ _).trans (hδ.inv _))⟩
    | down =>
      have e2 : b = shiftSite4D d ν := h2
      have e4 : a = shiftSite4D c ν := h4
      have e5 : loop U d μ ν = U (d, μ) * U (c, ν) * (U (b, μ))⁻¹ * (U (d, ν))⁻¹ := by
        unfold loop
        rw [← e3, ← e2]
      have e6 : moveLoop U Move.down Move.down a b c d μ ν =
          (U (d, μ) * U (c, ν))⁻¹ * loop U d μ ν * ((U (d, μ) * U (c, ν))⁻¹)⁻¹ := by
        rw [e5]
        change (U (b, μ))⁻¹ * (U (d, ν))⁻¹ * ((U (d, μ))⁻¹)⁻¹ * ((U (c, ν))⁻¹)⁻¹ = _
        group
      exact Or.inr ⟨d, hd, by rw [← e3]; exact hc, by rw [← e2]; exact hb,
        by rw [← e3, ← e4]; exact ha, (congrArg δ e6).trans (hδ.conj _ _)⟩

/-- **THE PULL-BACK OF A CLEAN FIELD IS CLEAN**, where the map goes to a set on which the field is
    clean. -/
theorem cleanOn_pullBack (hδ : IsLength δ) {s : ℝ} (h0 : 0 ≤ s) {A : Set (Site4D N)}
    {B : Set (Site4D N')} {U : Link4D N → G} (hU : CleanOn δ s A U) {φ : CoordMap N' N}
    (hφ : FitMap φ) (hB : ∀ x ∈ B, onSites φ x ∈ A) : CleanOn δ s B (pullBack φ U) := by
  intro x μ ν hne hx h1 h2 h3
  have e0 := shiftSite4D_comm x hne
  have g1 := goes_onSites hφ x μ
  have g2 := goes_onSites hφ (shiftSite4D x μ) ν
  have g3 := goes_onSites hφ (shiftSite4D x ν) μ
  have g4 := goes_onSites hφ x ν
  rw [dir_shift_of_ne φ x hne.symm] at g2
  rw [dir_shift_of_ne φ x hne, ← e0] at g3
  have e1 : loop (pullBack φ U) x μ ν = moveLoop U (φ.dir μ (x μ)) (φ.dir ν (x ν))
      (onSites φ x) (onSites φ (shiftSite4D x μ)) (onSites φ (shiftSite4D x ν))
      (onSites φ (shiftSite4D (shiftSite4D x μ) ν)) μ ν := by
    unfold loop pullBack moveLoop
    dsimp only
    rw [dir_shift_of_ne φ x hne.symm, dir_shift_of_ne φ x hne, ← e0]
  rw [e1]
  rcases length_moveLoop hδ U (hB x hx) (hB _ h1) (hB _ h2) (hB _ h3) g1 g2 g3 g4 with
    h | ⟨z, z1, z2, z3, z4, h⟩
  · exact h.le.trans h0
  · exact h.le.trans (hU z μ ν hne z1 z2 z3 z4)

end Squares

/-! ## Section 4. What a pull-back reads -/

section Reads

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **THE PULL-BACK READS THE FIELD ON THE IMAGE ONLY.** -/
theorem pullBack_eq_of_eq_on {φ : CoordMap N' N} (hφ : FitMap φ) {A : Set (Site4D N)}
    (hA : ∀ x, onSites φ x ∈ A) {U U' : Link4D N → G}
    (h : ∀ x μ, x ∈ A → shiftSite4D x μ ∈ A → U (x, μ) = U' (x, μ)) :
    pullBack φ U = pullBack φ U' := by
  funext e
  obtain ⟨x, μ⟩ := e
  have g := goes_onSites hφ x μ
  have h1 := hA x
  have h2 := hA (shiftSite4D x μ)
  change moveVal U (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ =
    moveVal U' (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ
  cases hd : φ.dir μ (x μ) with
  | up =>
    rw [hd] at g
    have e1 : onSites φ (shiftSite4D x μ) = shiftSite4D (onSites φ x) μ := g
    exact h _ μ h1 (by rw [← e1]; exact h2)
  | stay => rfl
  | down =>
    rw [hd] at g
    have e1 : onSites φ x = shiftSite4D (onSites φ (shiftSite4D x μ)) μ := g
    exact congrArg (fun u : G ↦ u⁻¹) (h _ μ h2 (by rw [← e1]; exact h1))

/-- The value on a link reads the map at the two ends of the link only. -/
theorem pullBack_congr {φ ψ : CoordMap N' N} (U : Link4D N → G) {x : Site4D N'} {μ : Fin 4}
    (h1 : onSites φ x = onSites ψ x)
    (h2 : onSites φ (shiftSite4D x μ) = onSites ψ (shiftSite4D x μ))
    (h3 : φ.dir μ (x μ) = ψ.dir μ (x μ)) : pullBack φ U (x, μ) = pullBack ψ U (x, μ) := by
  change moveVal U (φ.dir μ (x μ)) (onSites φ x) (onSites φ (shiftSite4D x μ)) μ =
    moveVal U (ψ.dir μ (x μ)) (onSites ψ x) (onSites ψ (shiftSite4D x μ)) μ
  rw [h1, h2, h3]

/-- The map with other functions on the axis `μ`. -/
def onAxis (φ : CoordMap N' N) (μ : Fin 4) (v : ZMod (N' μ) → ZMod (N μ))
    (d : ZMod (N' μ) → Move) : CoordMap N' N where
  val := Function.update φ.val μ v
  dir := Function.update φ.dir μ d

theorem onAxis_val_self (φ : CoordMap N' N) (μ : Fin 4) (v : ZMod (N' μ) → ZMod (N μ))
    (d : ZMod (N' μ) → Move) : (onAxis φ μ v d).val μ = v := by
  change Function.update φ.val μ v μ = v
  rw [Function.update_self]

theorem onAxis_dir_self (φ : CoordMap N' N) (μ : Fin 4) (v : ZMod (N' μ) → ZMod (N μ))
    (d : ZMod (N' μ) → Move) : (onAxis φ μ v d).dir μ = d := by
  change Function.update φ.dir μ d μ = d
  rw [Function.update_self]

theorem onAxis_val_of_ne (φ : CoordMap N' N) {μ κ : Fin 4} (h : κ ≠ μ)
    (v : ZMod (N' μ) → ZMod (N μ)) (d : ZMod (N' μ) → Move) :
    (onAxis φ μ v d).val κ = φ.val κ := by
  change Function.update φ.val μ v κ = φ.val κ
  rw [Function.update_of_ne h]

theorem onAxis_dir_of_ne (φ : CoordMap N' N) {μ κ : Fin 4} (h : κ ≠ μ)
    (v : ZMod (N' μ) → ZMod (N μ)) (d : ZMod (N' μ) → Move) :
    (onAxis φ μ v d).dir κ = φ.dir κ := by
  change Function.update φ.dir μ d κ = φ.dir κ
  rw [Function.update_of_ne h]

theorem onAxis_fit {φ : CoordMap N' N} (hφ : FitMap φ) (μ : Fin 4)
    {v : ZMod (N' μ) → ZMod (N μ)} {d : ZMod (N' μ) → Move}
    (h : ∀ i, Fits (d i) (v i) (v (i + 1))) : FitMap (onAxis φ μ v d) := by
  intro κ
  by_cases hκ : κ = μ
  · subst hκ
    rw [onAxis_val_self, onAxis_dir_self]
    exact h
  · rw [onAxis_val_of_ne φ hκ, onAxis_dir_of_ne φ hκ]
    exact hφ κ

end Reads

/-! ## Section 5. One place of one axis is lowered by one step -/

section Lower

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} {φ ψ : CoordMap N' N}
  {μ : Fin 4} {s : ZMod (N' μ)}

/-- `ψ` is `φ`, LOWERED BY ONE STEP at the place `s` of the axis `μ`. -/
structure Lowers (φ ψ : CoordMap N' N) (μ : Fin 4) (s : ZMod (N' μ)) : Prop where
  val_other : ∀ κ, κ ≠ μ → ψ.val κ = φ.val κ
  dir_other : ∀ κ, κ ≠ μ → ψ.dir κ = φ.dir κ
  val_off : ∀ i, i ≠ s → ψ.val μ i = φ.val μ i
  dir_off : ∀ i, i ≠ s → i + 1 ≠ s → ψ.dir μ i = φ.dir μ i
  val_at : φ.val μ s = ψ.val μ s + 1
  dir_at : (φ.dir μ s = Move.stay ∧ ψ.dir μ s = Move.up) ∨
    (φ.dir μ s = Move.down ∧ ψ.dir μ s = Move.stay)
  dir_before : ∀ i, i + 1 = s → (φ.dir μ i = Move.up ∧ ψ.dir μ i = Move.stay) ∨
    (φ.dir μ i = Move.stay ∧ ψ.dir μ i = Move.down)

theorem shift_inj {x y : Site4D N} {κ : Fin 4} (h : shiftSite4D x κ = shiftSite4D y κ) :
    x = y := by
  have h1 : x κ = y κ := by
    have h2 := congrFun h κ
    unfold shiftSite4D at h2
    rw [Function.update_self, Function.update_self] at h2
    exact add_right_cancel h2
  funext ν
  by_cases hν : ν = κ
  · rw [hν]
    exact h1
  · have h2 := congrFun h ν
    unfold shiftSite4D at h2
    rwa [Function.update_of_ne hν, Function.update_of_ne hν] at h2

/-- Off the layer the two images are the same. -/
theorem onSites_of_lowers (L : Lowers φ ψ μ s) {x : Site4D N'} (hx : x μ ≠ s) :
    onSites ψ x = onSites φ x := by
  funext κ
  by_cases h : κ = μ
  · subst h
    exact L.val_off _ hx
  · exact congrFun (L.val_other κ h) (x κ)

/-- On the layer the image is one step lower. -/
theorem onSites_at_layer (L : Lowers φ ψ μ s) {x : Site4D N'} (hx : x μ = s) :
    onSites φ x = shiftSite4D (onSites ψ x) μ := by
  funext κ
  unfold shiftSite4D
  by_cases h : κ = μ
  · subst h
    rw [Function.update_self]
    change φ.val κ (x κ) = ψ.val κ (x κ) + 1
    rw [hx]
    exact L.val_at
  · rw [Function.update_of_ne h]
    exact (congrFun (L.val_other κ h) (x κ)).symm

/-- The gauge transformation that belongs to the step: on the layer the link from the lower image to
    the upper one. -/
def layerGauge (U : Link4D N → G) (ψ : CoordMap N' N) (μ : Fin 4) (s : ZMod (N' μ)) :
    Site4D N' → G :=
  open Classical in fun x ↦ if x μ = s then U (onSites ψ x, μ) else 1

theorem layerGauge_at (U : Link4D N → G) {x : Site4D N'} (h : x μ = s) :
    layerGauge U ψ μ s x = U (onSites ψ x, μ) := by
  unfold layerGauge
  exact ite_eq_left h

theorem layerGauge_off (U : Link4D N → G) {x : Site4D N'} (h : x μ ≠ s) :
    layerGauge U ψ μ s x = 1 := by
  unfold layerGauge
  exact ite_eq_right h

end Lower

/-! ## Section 6. After a gauge transformation a step moves every link by one square -/

section Step

variable {N' N : Fin 4 → ℕ} {G : Type*} [Group G] {δ : G → ℝ} {φ ψ : CoordMap N' N}
  {μ : Fin 4} {s : ZMod (N' μ)}

/-- The links along the axis do not move. -/
theorem lowered_eq_axis (hφ : FitMap φ) (L : Lowers φ ψ μ s) (h1 : s + 1 ≠ s)
    (U : Link4D N → G) (x : Site4D N') :
    gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) (x, μ) = pullBack ψ U (x, μ) := by
  have e0 := shift_self_apply x μ
  have g1 := goes_onSites hφ x μ
  change layerGauge U ψ μ s x * moveVal U (φ.dir μ (x μ)) (onSites φ x)
    (onSites φ (shiftSite4D x μ)) μ * (layerGauge U ψ μ s (shiftSite4D x μ))⁻¹ =
      moveVal U (ψ.dir μ (x μ)) (onSites ψ x) (onSites ψ (shiftSite4D x μ)) μ
  by_cases hx : x μ = s
  · have hx' : shiftSite4D x μ μ ≠ s := by
      rw [e0, hx]
      exact h1
    have b1 := onSites_at_layer L hx
    rw [layerGauge_at U hx, layerGauge_off U hx', inv_one, mul_one, hx]
    rw [hx] at g1
    rcases L.dir_at with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · rw [d1, d2]
      exact mul_one _
    · rw [d1] at g1
      have g2 : onSites φ x = shiftSite4D (onSites φ (shiftSite4D x μ)) μ := g1
      have e1 : onSites φ (shiftSite4D x μ) = onSites ψ x := shift_inj (g2.symm.trans b1)
      rw [d1, d2]
      change U (onSites ψ x, μ) * (U (onSites φ (shiftSite4D x μ), μ))⁻¹ = 1
      rw [e1, mul_inv_cancel]
  · by_cases hy : x μ + 1 = s
    · have hx' : shiftSite4D x μ μ = s := e0.trans hy
      have b2 := onSites_at_layer L hx'
      rw [layerGauge_off U hx, layerGauge_at U hx', one_mul]
      rcases L.dir_before (x μ) hy with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · rw [d1] at g1
        have g2 : onSites φ (shiftSite4D x μ) = shiftSite4D (onSites φ x) μ := g1
        have e1 : onSites φ x = onSites ψ (shiftSite4D x μ) := shift_inj (g2.symm.trans b2)
        rw [d1, d2]
        change U (onSites φ x, μ) * (U (onSites ψ (shiftSite4D x μ), μ))⁻¹ = 1
        rw [e1, mul_inv_cancel]
      · rw [d1, d2]
        exact one_mul _
    · have hx' : shiftSite4D x μ μ ≠ s := by
        rw [e0]
        exact hy
      rw [layerGauge_off U hx, layerGauge_off U hx', one_mul, inv_one, mul_one,
        L.dir_off _ hx hy, onSites_of_lowers L hx, onSites_of_lowers L hx']

/-- The links off the layer do not move. -/
theorem lowered_eq_off (L : Lowers φ ψ μ s) (U : Link4D N → G) {x : Site4D N'} {ν : Fin 4}
    (hν : ν ≠ μ) (hx : x μ ≠ s) :
    gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) (x, ν) = pullBack ψ U (x, ν) := by
  have hx' : shiftSite4D x ν μ ≠ s := by
    rw [shift_apply_of_ne x hν.symm]
    exact hx
  change layerGauge U ψ μ s x * moveVal U (φ.dir ν (x ν)) (onSites φ x)
    (onSites φ (shiftSite4D x ν)) ν * (layerGauge U ψ μ s (shiftSite4D x ν))⁻¹ =
      moveVal U (ψ.dir ν (x ν)) (onSites ψ x) (onSites ψ (shiftSite4D x ν)) ν
  rw [layerGauge_off U hx, layerGauge_off U hx', one_mul, inv_one, mul_one,
    congrFun (L.dir_other ν hν) (x ν), onSites_of_lowers L hx, onSites_of_lowers L hx']

/-- A link on the layer moves by the product round one square of the field. -/
theorem length_lowered_layer (hδ : IsLength δ) {t : ℝ} (h0 : 0 ≤ t) {A : Set (Site4D N)}
    {U : Link4D N → G} (hU : CleanOn δ t A U) (hφ : FitMap φ) (hψ : FitMap ψ)
    (L : Lowers φ ψ μ s) (hA : ∀ x, onSites φ x ∈ A) (hA' : ∀ x, onSites ψ x ∈ A)
    {x : Site4D N'} {ν : Fin 4} (hν : ν ≠ μ) (hx : x μ = s) :
    δ (pullBack ψ U (x, ν) *
      (gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) (x, ν))⁻¹) ≤ t := by
  have hx' : shiftSite4D x ν μ = s :=
    (shift_apply_of_ne x hν.symm).trans hx
  have g1 : Goes Move.up (onSites ψ x) (onSites φ x) μ := onSites_at_layer L hx
  have g3 : Goes Move.up (onSites ψ (shiftSite4D x ν)) (onSites φ (shiftSite4D x ν)) μ :=
    onSites_at_layer L hx'
  have g2 := goes_onSites hφ x ν
  have g4 := goes_onSites hψ x ν
  rw [congrFun (L.dir_other ν hν) (x ν)] at g4
  have e1 : gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) (x, ν) *
      (pullBack ψ U (x, ν))⁻¹ = moveLoop U Move.up (φ.dir ν (x ν)) (onSites ψ x) (onSites φ x)
        (onSites ψ (shiftSite4D x ν)) (onSites φ (shiftSite4D x ν)) μ ν := by
    change layerGauge U ψ μ s x * moveVal U (φ.dir ν (x ν)) (onSites φ x)
      (onSites φ (shiftSite4D x ν)) ν * (layerGauge U ψ μ s (shiftSite4D x ν))⁻¹ *
        (moveVal U (ψ.dir ν (x ν)) (onSites ψ x) (onSites ψ (shiftSite4D x ν)) ν)⁻¹ = _
    rw [layerGauge_at U hx, layerGauge_at U hx', congrFun (L.dir_other ν hν) (x ν)]
    rfl
  rw [hδ.back (gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) (x, ν)), e1]
  rcases length_moveLoop hδ U (hA' x) (hA x) (hA' _) (hA _) g1 g2 g3 g4 with
    h | ⟨z, z1, z2, z3, z4, h⟩
  · exact h.le.trans h0
  · exact h.le.trans (hU z μ ν hν.symm z1 z2 z3 z4)

/-- **ONE STEP OF ONE LAYER.** If the map is lowered by one step at one place of one axis, then
    after a gauge transformation the pulled-back field moves on the links of that layer alone, and
    there by the length of one square of the field. -/
theorem length_lowered (hδ : IsLength δ) {t : ℝ} (h0 : 0 ≤ t) {A : Set (Site4D N)}
    {U : Link4D N → G} (hU : CleanOn δ t A U) (hφ : FitMap φ) (hψ : FitMap ψ)
    (L : Lowers φ ψ μ s) (h1 : s + 1 ≠ s) (hA : ∀ x, onSites φ x ∈ A)
    (hA' : ∀ x, onSites ψ x ∈ A) (e : Link4D N') :
    δ (pullBack ψ U e * (gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) e)⁻¹) ≤ t ∧
      (e.1 μ ≠ s → pullBack ψ U e =
        gaugeTransform4D (layerGauge U ψ μ s) (pullBack φ U) e) := by
  obtain ⟨x, ν⟩ := e
  by_cases hν : ν = μ
  · rw [hν, lowered_eq_axis hφ L h1 U x]
    exact ⟨(hδ.self _).le.trans h0, fun _ ↦ rfl⟩
  · by_cases hx : x μ = s
    · exact ⟨length_lowered_layer hδ h0 hU hφ hψ L hA hA' hν hx, fun h ↦ absurd hx h⟩
    · rw [lowered_eq_off L U hν hx]
      exact ⟨(hδ.self _).le.trans h0, fun _ ↦ rfl⟩

end Step

end

end Aperanton.ALinkFieldPulledBackByAMapOfTheCoordinatesIsAsCleanAsTheField4D
