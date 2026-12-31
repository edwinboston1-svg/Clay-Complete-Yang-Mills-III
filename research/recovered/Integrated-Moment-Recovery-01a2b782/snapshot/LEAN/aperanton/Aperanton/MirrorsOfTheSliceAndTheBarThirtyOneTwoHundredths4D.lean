/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D
import Aperanton.EachZoomOfTheHierarchyMayLoseAnythingUnderSevenFiftieths4D

/-!
# Mirrors of the slice, and the bar thirty-one two-hundredths
(`Aperanton.MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D`)

The quarter turn `J` of a doubled side has the half turn for its square, so on a class of levels
that is odd under this side `J * J = -1`, and no level of such a class stands once. The slice has
mirrors as well. The mirror `R` across a side commutes with the transfer matrix, turns the quarter
turn of its side round, `R J = J⁻¹ R`, and leaves the other quarter turns and mirrors alone. So a
level of a class with `p` odd sides stands `2 ^ p` times. This module proves it for every weight
with finitely many ways and draws the consequence: a box is cold when it keeps less than `31/200`,
and each zoom of the hierarchy may lose anything under `31/200`.

## What it proves

1. `mirrorField`, `rootFaces_mirror`, `step_mirror`, `mirrorOf_turnOf`, `mirrorOf_step`: the mirrors
   of a slice, for every weight whose ways can be read backwards (`Backwards`). `bothWays`,
   `bothBack`: every weight with finitely many ways has such ways.
2. `mirrors_of_box`: the levels of a class with `p` odd sides have squares with at most
   `(1/2) ^ p` times the square of the sum.
3. `defect_double_mirrors`: for every reached weight a box that keeps `A < 31/200` keeps at most
   `32/5 * A ^ 2` after one doubling in every direction, and a box that keeps less than `1/10` keeps
   at most `35/1000` after it.
4. `cold_of_box_under_the_mirrors`, `wilson_box_under_the_mirrors`: a box under `31/200` is cold,
   for every compact group, every representation and every setting `β ≥ 0`.
5. `cold_back_through_a_step_mirrors`, `losesLessThanATenth_of_mirrors`,
   `cold_of_each_step_mirrors`: cold passes back through a step that loses anything under `31/200`
   in boxes as large as we like, with any factor.
6. `levelDefect_double_mirrors`, `levelLoses_of_mirrors`, `levelLoses_of_curvature_mirrors`,
   `wilson_cold_levels_mirrors`, `unboundedCold_of_each_zoom_mirrors`: the zooms of the hierarchy
   are such steps, for every compact simple group; a curvature along the move of one zoom may go
   down to any `-w` with `w < 31/100`.
7. `cold_of_each_step_at_one_box_mirrors`, `cold_box_of_a_loss_at_every_level_mirrors`: with every
   box named each step may lose `64/1000`, and the losses are not added.
8. `one_zoom_keeps_thirty_one_two_hundredths`: where no box is cold, one zoom has every box at
   `31/200` or more before it and large boxes near `0` after it.

THE PROOF. The mirror takes the link from `x` to `x + e` to the link between the images, read
backwards when it lies along the side of the mirror. A square of the slice goes to a square, and its
turn to the turn of the image or to one with the same weight; a turn of the frames goes to a turn of
the frames; the measure of the links knows neither their names nor their directions. So the entries
of the transfer matrix stay as they are when both states are taken to their images. To take a state
to its image its ways must be read backwards; a weight whose ways do not allow it is written with
each way twice, once from each end, with the weight one half. The rest is
`EachOddSideOfAClassHalvesItsSquaresAndTheThreeDoublingsOfASlice4D`.

THE CONTROLS. Two equal states keep `log 2 = 0.693` under every doubling, so no bar passes `0.693`.
For light at a high setting no box is cold, and (8) reads one zoom that keeps `31/200`.

THE FIELD IT WORKS TOWARDS. The cold boxes of the cold schedule, the first premise of the end
statement of SU(2): it is enough that each zoom by itself loses less than `31/200`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.BarThirtyOneTwoHundredths4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D
open Aperanton.BarSevenFiftieths4D Aperanton.EachZoom4D Aperanton.ZoomSevenFiftieths4D
open Aperanton.OddSidesOfAClass4D
open Aperanton.ClayYangMillsDefs (IsCompactConnectedSimpleLieGroup)
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.ColdGainOneTargetWeakCoupling4D (ColdCoupling)
open Aperanton.QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D
  (moveCurv swapDefect4D_le_convLog_of_le_moveCurv)
open Aperanton.ColdBoxesAtUnboundedCouplingsFromTheHierarchyWithAFreeNumberOfZooms4D
  (levelSet levelSet_succ levelSet_nonneg levelFun levelFun_succ continuous_levelFun levelFun_conj
    levelDefect levelDefect_zero)
open Aperanton.EndOfTheHierarchyOfACompactConnectedGroup4D (zoomLog)

noncomputable section

/-! ## The mirrors of a slice -/

section Places

variable {M : Fin 3 → ℕ}

lemma shift_same (x : Site3D M) (a : Fin 3) : shiftSite3D x a a = x a + 1 :=
  Function.update_self ..

lemma shift_ne {a b : Fin 3} (h : b ≠ a) (x : Site3D M) : shiftSite3D x a b = x b :=
  Function.update_of_ne h ..

/-- a place of the slice, seen in the mirror across the side `i` -/
def flipSite (i : Fin 3) (x : Site3D M) : Site3D M := Function.update x i (-x i)

/-- the place where the image of the link along `i` out of `x` begins -/
def backSite (i : Fin 3) (x : Site3D M) : Site3D M := Function.update x i (-x i - 1)

lemma flipSite_same (i : Fin 3) (x : Site3D M) : flipSite i x i = -x i := Function.update_self ..

lemma flipSite_ne {i b : Fin 3} (h : b ≠ i) (x : Site3D M) : flipSite i x b = x b :=
  Function.update_of_ne h ..

lemma backSite_same (i : Fin 3) (x : Site3D M) : backSite i x i = -x i - 1 :=
  Function.update_self ..

lemma backSite_ne {i b : Fin 3} (h : b ≠ i) (x : Site3D M) : backSite i x b = x b :=
  Function.update_of_ne h ..

lemma flipSite_flipSite (i : Fin 3) (x : Site3D M) : flipSite i (flipSite i x) = x := by
  funext b
  by_cases h : b = i
  · subst h
    rw [flipSite_same, flipSite_same, neg_neg]
  · rw [flipSite_ne h, flipSite_ne h]

lemma backSite_backSite (i : Fin 3) (x : Site3D M) : backSite i (backSite i x) = x := by
  funext b
  by_cases h : b = i
  · subst h
    rw [backSite_same, backSite_same]; ring
  · rw [backSite_ne h, backSite_ne h]

lemma flipSite_shift_same (i : Fin 3) (x : Site3D M) :
    flipSite i (shiftSite3D x i) = backSite i x := by
  funext b
  by_cases h : b = i
  · subst h
    rw [flipSite_same, shift_same, backSite_same]; ring
  · rw [flipSite_ne h, shift_ne h, backSite_ne h]

lemma shift_backSite (i : Fin 3) (x : Site3D M) :
    shiftSite3D (backSite i x) i = flipSite i x := by
  funext b
  by_cases h : b = i
  · subst h
    rw [shift_same, flipSite_same, backSite_same]; ring
  · rw [shift_ne h, flipSite_ne h, backSite_ne h]

lemma flipSite_shift {i a : Fin 3} (h : a ≠ i) (x : Site3D M) :
    flipSite i (shiftSite3D x a) = shiftSite3D (flipSite i x) a := by
  funext b
  by_cases h1 : b = i
  · subst h1
    rw [flipSite_same, shift_ne h.symm, shift_ne h.symm, flipSite_same]
  · by_cases h2 : b = a
    · subst h2
      rw [flipSite_ne h1, shift_same, shift_same, flipSite_ne h1]
    · rw [flipSite_ne h1, shift_ne h2, shift_ne h2, flipSite_ne h1]

lemma backSite_shift {i a : Fin 3} (h : a ≠ i) (x : Site3D M) :
    backSite i (shiftSite3D x a) = shiftSite3D (backSite i x) a := by
  funext b
  by_cases h1 : b = i
  · subst h1
    rw [backSite_same, shift_ne h.symm, shift_ne h.symm, backSite_same]
  · by_cases h2 : b = a
    · subst h2
      rw [backSite_ne h1, shift_same, shift_same, backSite_ne h1]
    · rw [backSite_ne h1, shift_ne h2, shift_ne h2, backSite_ne h1]

lemma flipSite_sub (i : Fin 3) (x s : Site3D M) :
    flipSite i (x - s) = flipSite i x - flipSite i s := by
  funext b
  by_cases h : b = i
  · subst h
    rw [flipSite_same, Pi.sub_apply, Pi.sub_apply, flipSite_same, flipSite_same]; ring
  · rw [flipSite_ne h, Pi.sub_apply, Pi.sub_apply, flipSite_ne h, flipSite_ne h]

lemma backSite_sub (i : Fin 3) (x s : Site3D M) :
    backSite i (x - s) = backSite i x - flipSite i s := by
  funext b
  by_cases h : b = i
  · subst h
    rw [backSite_same, Pi.sub_apply, Pi.sub_apply, backSite_same, flipSite_same]; ring
  · rw [backSite_ne h, Pi.sub_apply, Pi.sub_apply, backSite_ne h, flipSite_ne h]

lemma flipSite_comm (i j : Fin 3) (x : Site3D M) :
    flipSite j (flipSite i x) = flipSite i (flipSite j x) := by
  by_cases h : i = j
  · rw [h]
  funext b
  by_cases h1 : b = i
  · subst h1
    rw [flipSite_ne h, flipSite_same, flipSite_same, flipSite_ne h]
  · by_cases h2 : b = j
    · subst h2
      rw [flipSite_same, flipSite_ne h1, flipSite_ne h1, flipSite_same]
    · rw [flipSite_ne h2, flipSite_ne h1, flipSite_ne h1, flipSite_ne h2]

lemma flipSite_backSite {i j : Fin 3} (h : i ≠ j) (x : Site3D M) :
    flipSite j (backSite i x) = backSite i (flipSite j x) := by
  funext b
  by_cases h1 : b = i
  · subst h1
    rw [flipSite_ne h, backSite_same, backSite_same, flipSite_ne h]
  · by_cases h2 : b = j
    · subst h2
      rw [flipSite_same, backSite_ne h1, backSite_ne h1, flipSite_same]
    · rw [flipSite_ne h2, backSite_ne h1, backSite_ne h1, flipSite_ne h2]

/-- A place that is its own opposite is left alone by every mirror. -/
lemma flipSite_of_add_self (i : Fin 3) {s : Site3D M} (hs : s + s = 0) : flipSite i s = s := by
  funext b
  by_cases h : b = i
  · subst h
    rw [flipSite_same]
    exact neg_eq_of_add_eq_zero_left (congrFun hs b)
  · rw [flipSite_ne h]

/-- the mirror across the side `i`, on the places -/
def flipEquiv (i : Fin 3) : Site3D M ≃ Site3D M :=
  ⟨flipSite i, flipSite i, flipSite_flipSite i, flipSite_flipSite i⟩

/-- the mirror across the side `i`, on the places where the links along `i` begin -/
def backEquiv (i : Fin 3) : Site3D M ≃ Site3D M :=
  ⟨backSite i, backSite i, backSite_backSite i, backSite_backSite i⟩

/-- the mirror across the side `i`, on the links -/
def mirrorLink (i : Fin 3) (e : Link3D M) : Link3D M :=
  (if e.2 = i then backSite i e.1 else flipSite i e.1, e.2)

lemma mirrorLink_same (i : Fin 3) (x : Site3D M) : mirrorLink i (x, i) = (backSite i x, i) := by
  simp [mirrorLink]

lemma mirrorLink_ne {i a : Fin 3} (h : a ≠ i) (x : Site3D M) :
    mirrorLink i (x, a) = (flipSite i x, a) := by
  simp [mirrorLink, h]

lemma mirrorLink_snd (i : Fin 3) (e : Link3D M) : (mirrorLink i e).2 = e.2 := rfl

lemma mirrorLink_mirrorLink (i : Fin 3) (e : Link3D M) : mirrorLink i (mirrorLink i e) = e := by
  obtain ⟨x, a⟩ := e
  by_cases h : a = i
  · subst h
    rw [mirrorLink_same, mirrorLink_same, backSite_backSite]
  · rw [mirrorLink_ne h, mirrorLink_ne h, flipSite_flipSite]

lemma mirrorLink_comm (i j : Fin 3) (e : Link3D M) :
    mirrorLink j (mirrorLink i e) = mirrorLink i (mirrorLink j e) := by
  by_cases h : i = j
  · rw [h]
  obtain ⟨x, a⟩ := e
  by_cases h1 : a = i
  · subst h1
    rw [mirrorLink_same a x, mirrorLink_ne h, mirrorLink_ne h, mirrorLink_same,
      flipSite_backSite h]
  · by_cases h2 : a = j
    · subst h2
      rw [mirrorLink_ne h1, mirrorLink_same, mirrorLink_same, mirrorLink_ne h1,
        flipSite_backSite (Ne.symm h)]
    · rw [mirrorLink_ne h1, mirrorLink_ne h2, mirrorLink_ne h2, mirrorLink_ne h1, flipSite_comm]

/-- the mirror on the links, as a rearrangement -/
def mirrorEquiv (i : Fin 3) : Link3D M ≃ Link3D M :=
  ⟨mirrorLink i, mirrorLink i, mirrorLink_mirrorLink i, mirrorLink_mirrorLink i⟩

end Places

section Fields

variable {G : Type*} [Group G] {M : Fin 3 → ℕ}

/-- **A FIELD OF THE SLICE, SEEN IN THE MIRROR** across the side `i`: the links along `i` are read
backwards. -/
def mirrorField (i : Fin 3) (V : Link3D M → G) : Link3D M → G := fun e ↦
  if e.2 = i then (V (mirrorLink i e))⁻¹ else V (mirrorLink i e)

lemma mirrorField_same (i : Fin 3) (V : Link3D M → G) (x : Site3D M) :
    mirrorField i V (x, i) = (V (backSite i x, i))⁻¹ := by
  unfold mirrorField
  rw [mirrorLink_same]
  exact ite_eq_left rfl

lemma mirrorField_ne {i a : Fin 3} (h : a ≠ i) (V : Link3D M → G) (x : Site3D M) :
    mirrorField i V (x, a) = V (flipSite i x, a) := by
  unfold mirrorField
  rw [mirrorLink_ne h]
  exact ite_eq_right h

/-- A turn of the frames is seen in the mirror as the turn of the frames at the images. -/
lemma mirrorField_gauge (i : Fin 3) (g : Site3D M → G) (V : Link3D M → G) :
    mirrorField i (gauge3D g V) = gauge3D (g ∘ flipSite i) (mirrorField i V) := by
  funext e
  obtain ⟨x, a⟩ := e
  by_cases h : a = i
  · subst h
    rw [mirrorField_same]
    simp only [gauge3D, Function.comp_apply]
    rw [mirrorField_same, shift_backSite, flipSite_shift_same]
    group
  · rw [mirrorField_ne h]
    simp only [gauge3D, Function.comp_apply]
    rw [mirrorField_ne h, flipSite_shift h]

lemma hol_mirror_off {i a b : Fin 3} (hab : a < b) (ha : a ≠ i) (hb : b ≠ i) (V : Link3D M → G)
    (x : Site3D M) :
    plaquetteHolonomy3D (mirrorField i V) (x, ⟨(a, b), hab⟩)
      = plaquetteHolonomy3D V (flipSite i x, ⟨(a, b), hab⟩) := by
  simp only [plaquetteHolonomy3D]
  rw [mirrorField_ne ha, mirrorField_ne hb, mirrorField_ne ha, mirrorField_ne hb,
    flipSite_shift ha, flipSite_shift hb]

lemma hol_mirror_fst {i b : Fin 3} (hib : i < b) (V : Link3D M → G) (x : Site3D M) :
    plaquetteHolonomy3D (mirrorField i V) (x, ⟨(i, b), hib⟩)
      = (V (backSite i x, i))⁻¹ * (plaquetteHolonomy3D V (backSite i x, ⟨(i, b), hib⟩))⁻¹
        * V (backSite i x, i) := by
  have hb : b ≠ i := (ne_of_lt hib).symm
  simp only [plaquetteHolonomy3D]
  rw [mirrorField_same, mirrorField_same, mirrorField_ne hb, mirrorField_ne hb,
    flipSite_shift_same, backSite_shift hb, shift_backSite]
  group

lemma hol_mirror_snd {i a : Fin 3} (hai : a < i) (V : Link3D M → G) (x : Site3D M) :
    plaquetteHolonomy3D (mirrorField i V) (x, ⟨(a, i), hai⟩)
      = (V (backSite i x, i))⁻¹ * (plaquetteHolonomy3D V (backSite i x, ⟨(a, i), hai⟩))⁻¹
        * V (backSite i x, i) := by
  have ha : a ≠ i := ne_of_lt hai
  simp only [plaquetteHolonomy3D]
  rw [mirrorField_same, mirrorField_same, mirrorField_ne ha, mirrorField_ne ha,
    flipSite_shift_same, backSite_shift ha, shift_backSite]
  group

variable [TopologicalSpace G] [∀ a, NeZero (M a)]

/-- **THE MIRROR KEEPS THE WEIGHT OF THE SQUARES OF THE SLICE.** -/
lemma rootFaces_mirror (W : Ways G) (i : Fin 3) (V : Link3D M → G) :
    rootFaces W (mirrorField i V) = rootFaces W V := by
  unfold rootFaces faces
  congr 1
  rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun ab _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := ab
  have hw : ∀ u v : G, W.wt (u⁻¹ * v⁻¹ * u) = W.wt v := by
    intro u v
    have h := W.conj u⁻¹ v⁻¹
    rw [inv_inv] at h
    rw [h, W.back]
  by_cases h1 : a = i
  · subst h1
    rw [← Equiv.prod_comp (backEquiv a)
      (fun x : Site3D M ↦ W.wt (plaquetteHolonomy3D V (x, ⟨(a, b), hab⟩)))]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [hol_mirror_fst hab V x, hw]
    rfl
  · by_cases h2 : b = i
    · subst h2
      rw [← Equiv.prod_comp (backEquiv b)
        (fun x : Site3D M ↦ W.wt (plaquetteHolonomy3D V (x, ⟨(a, b), hab⟩)))]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [hol_mirror_snd hab V x, hw]
      rfl
    · rw [← Equiv.prod_comp (flipEquiv i)
        (fun x : Site3D M ↦ W.wt (plaquetteHolonomy3D V (x, ⟨(a, b), hab⟩)))]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [hol_mirror_off hab h1 h2 V x]
      rfl

/-- **A WEIGHT WHOSE WAYS CAN BE READ BACKWARDS.** `tog` takes a way out to the way that is read
from its end. -/
structure Backwards (W : Ways G) where
  tog : W.way → W.way
  tog_tog : ∀ γ, tog (tog γ) = γ
  fn_tog : ∀ γ u, W.fn (tog γ) u = W.fn γ u⁻¹

/-- a state of the slice, seen in the mirror -/
def mirrorWay {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ : SliceWay M W) : SliceWay M W :=
  fun e ↦ if e.2 = i then B.tog (Γ (mirrorLink i e)) else Γ (mirrorLink i e)

omit [∀ a, NeZero (M a)] in
lemma mirrorWay_mirrorWay {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ : SliceWay M W) :
    mirrorWay B i (mirrorWay B i Γ) = Γ := by
  funext e
  unfold mirrorWay
  rw [mirrorLink_snd, mirrorLink_mirrorLink]
  by_cases h : e.2 = i
  · rw [ite_eq_left h, ite_eq_left h, B.tog_tog]
  · rw [ite_eq_right h, ite_eq_right h]

omit [∀ a, NeZero (M a)] in
lemma mirrorWay_comm {W : Ways G} (B : Backwards W) (i j : Fin 3) (Γ : SliceWay M W) :
    mirrorWay B j (mirrorWay B i Γ) = mirrorWay B i (mirrorWay B j Γ) := by
  funext e
  unfold mirrorWay
  rw [mirrorLink_snd, mirrorLink_snd, mirrorLink_comm i j]
  by_cases h1 : e.2 = i
  · by_cases h2 : e.2 = j
    · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left h1, ite_eq_right h2]
  · by_cases h2 : e.2 = j
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]

omit [∀ a, NeZero (M a)] in
lemma moveWay_apply {W : Ways G} (s : Site3D M) (Γ : SliceWay M W) (x : Site3D M) (a : Fin 3) :
    moveWay s Γ (x, a) = Γ (x - s, a) := by
  unfold moveWay
  rw [Function.comp_apply]
  congr 1
  rw [Equiv.symm_apply_eq, moveLink_apply]
  simp

omit [∀ a, NeZero (M a)] in
/-- **THE MIRROR TURNS A MOVE ROUND.** -/
lemma moveWay_mirrorWay {W : Ways G} (B : Backwards W) (i : Fin 3) (s : Site3D M)
    (Γ : SliceWay M W) :
    moveWay s (mirrorWay B i Γ) = mirrorWay B i (moveWay (flipSite i s) Γ) := by
  funext e
  obtain ⟨x, a⟩ := e
  rw [moveWay_apply]
  unfold mirrorWay
  by_cases h : a = i
  · subst h
    rw [mirrorLink_same, mirrorLink_same, moveWay_apply, backSite_sub]
  · rw [mirrorLink_ne h, mirrorLink_ne h, moveWay_apply, flipSite_sub]

lemma feat_mirror {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ : SliceWay M W)
    (V : Link3D M → G) :
    feat W Γ (mirrorField i V) = feat W (mirrorWay B i Γ) V := by
  unfold feat
  rw [rootFaces_mirror, ← Equiv.prod_comp (mirrorEquiv i)
    (fun e ↦ W.fn (mirrorWay B i Γ e) (V e))]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change W.fn (Γ e) (mirrorField i V e)
    = W.fn (mirrorWay B i Γ (mirrorLink i e)) (V (mirrorLink i e))
  unfold mirrorField mirrorWay
  rw [mirrorLink_snd, mirrorLink_mirrorLink]
  by_cases h : e.2 = i
  · rw [ite_eq_left h, ite_eq_left h, B.fn_tog]
  · rw [ite_eq_right h, ite_eq_right h]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma integral_mirror (i : Fin 3) (F : (Link3D M → G) → ℝ) :
    ∫ V, F (mirrorField i V) ∂(sliceHaar3D G M) = ∫ V, F V ∂(sliceHaar3D G M) := by
  let t : Link3D M → G → G := fun e u ↦ if e.2 = i then u⁻¹ else u
  have ht : ∀ e u, t e (t e u) = u := by
    intro e u
    by_cases h : e.2 = i
    · simp only [t, h, ite_true, inv_inv]
    · simp only [t, h, ite_false]
  have hm : ∀ e, MeasurePreserving (t e) (probHaar G) (probHaar G) := by
    intro e
    by_cases h : e.2 = i
    · have h1 : t e = Inv.inv := by funext u; exact ite_eq_left h
      rw [h1]
      exact Measure.measurePreserving_inv (probHaar G)
    · have h1 : t e = id := by funext u; exact ite_eq_right h
      rw [h1]
      exact MeasurePreserving.id _
  have hp : MeasurePreserving (fun (V : Link3D M → G) e ↦ t e (V e)) (sliceHaar3D G M)
      (sliceHaar3D G M) :=
    measurePreserving_pi (fun _ : Link3D M ↦ probHaar G) (fun _ : Link3D M ↦ probHaar G) hm
  let me : (Link3D M → G) ≃ᵐ (Link3D M → G) :=
    { toFun := fun V e ↦ t e (V e)
      invFun := fun V e ↦ t e (V e)
      left_inv := fun V ↦ funext fun e ↦ ht e (V e)
      right_inv := fun V ↦ funext fun e ↦ ht e (V e)
      measurable_toFun := hp.measurable
      measurable_invFun := hp.measurable }
  have hme : MeasurePreserving me (sliceHaar3D G M) (sliceHaar3D G M) := hp
  exact (hme.integral_comp' (fun V ↦ F (V ∘ mirrorEquiv i))).trans
    (integral_move G (mirrorEquiv i) F)

lemma freeFeat_mirror {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ : SliceWay M W)
    (V : Link3D M → G) :
    freeFeat W Γ (mirrorField i V) = freeFeat W (mirrorWay B i Γ) V := by
  unfold freeFeat siteHaar3D
  rw [← integral_move G (flipEquiv i) (fun g ↦ feat W Γ (gauge3D g (mirrorField i V)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  change feat W Γ (gauge3D (g ∘ flipSite i) (mirrorField i V)) = feat W (mirrorWay B i Γ) _
  rw [← mirrorField_gauge, feat_mirror B]

/-- The slice looks the same in the mirror: taking the image of both states changes no entry. -/
lemma step_mirror {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ Δ : SliceWay M W) :
    step M W (mirrorWay B i Γ) (mirrorWay B i Δ) = step M W Γ Δ := by
  unfold step
  rw [← integral_mirror i (fun V ↦ freeFeat W Γ V * freeFeat W Δ V)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [freeFeat_mirror B, freeFeat_mirror B]

end Fields

/-! ## The mirrors as matrices, and the levels of a class -/

section Matrices

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Fin 3 → ℕ}

/-- the mirror across the side `i` as a matrix on the states of the slice -/
def mirrorOf {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3) :
    Matrix (SliceWay M W) (SliceWay M W) ℝ :=
  fun Γ Δ ↦ if Δ = mirrorWay B i Γ then 1 else 0

lemma eq_mirrorWay_iff {W : Ways G} (B : Backwards W) (i : Fin 3) (Γ Δ : SliceWay M W) :
    Δ = mirrorWay B i Γ ↔ Γ = mirrorWay B i Δ := by
  constructor
  · rintro rfl; rw [mirrorWay_mirrorWay]
  · rintro rfl; rw [mirrorWay_mirrorWay]

lemma mirrorOf_transpose {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3) :
    (mirrorOf B i : Matrix (SliceWay M W) (SliceWay M W) ℝ).transpose = mirrorOf B i := by
  ext Γ Δ
  change (if Γ = mirrorWay B i Δ then (1 : ℝ) else 0) = if Δ = mirrorWay B i Γ then 1 else 0
  by_cases h : Δ = mirrorWay B i Γ
  · rw [ite_eq_left h, ite_eq_left ((eq_mirrorWay_iff B i Γ Δ).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h1 ↦ h ((eq_mirrorWay_iff B i Γ Δ).mpr h1))]

variable [∀ a, NeZero (M a)]

lemma mirrorOf_mul {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3)
    (A : Matrix (SliceWay M W) (SliceWay M W) ℝ) (Γ Δ : SliceWay M W) :
    (mirrorOf B i * A : Matrix (SliceWay M W) (SliceWay M W) ℝ) Γ Δ = A (mirrorWay B i Γ) Δ := by
  rw [Matrix.mul_apply]
  simp only [mirrorOf, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (mirrorWay B i Γ)]
  simp

lemma mul_mirrorOf {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3)
    (A : Matrix (SliceWay M W) (SliceWay M W) ℝ) (Γ Δ : SliceWay M W) :
    (A * mirrorOf B i : Matrix (SliceWay M W) (SliceWay M W) ℝ) Γ Δ = A Γ (mirrorWay B i Δ) := by
  rw [Matrix.mul_apply]
  have h : ∀ Ξ : SliceWay M W, A Γ Ξ * mirrorOf B i Ξ Δ
      = if Ξ = mirrorWay B i Δ then A Γ Ξ else 0 := by
    intro Ξ
    have hiff := eq_mirrorWay_iff B i Ξ Δ
    simp only [mirrorOf, hiff, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq' Finset.univ (mirrorWay B i Δ)]
  simp only [Finset.mem_univ, ite_true]

lemma mirrorOf_mul_self {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3) :
    (mirrorOf B i * mirrorOf B i : Matrix (SliceWay M W) (SliceWay M W) ℝ) = 1 := by
  ext Γ Δ
  rw [mirrorOf_mul, mirrorOf, mirrorWay_mirrorWay, Matrix.one_apply]
  simp only [eq_comm]

lemma mirrorOf_comm {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i j : Fin 3) :
    (mirrorOf B i * mirrorOf B j : Matrix (SliceWay M W) (SliceWay M W) ℝ)
      = mirrorOf B j * mirrorOf B i := by
  ext Γ Δ
  rw [mirrorOf_mul, mirrorOf_mul, mirrorOf, mirrorOf, mirrorWay_comm B i j]

/-- **THE MIRROR TAKES A TURN OF THE SLICE TO THE TURN OF THE IMAGE.** -/
lemma mirrorOf_turnOf {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3)
    (s : Site3D M) : mirrorOf B i * turnOf W s = turnOf W (flipSite i s) * mirrorOf B i := by
  ext Γ Δ
  rw [mirrorOf_mul, turnOf_mul, turnOf, mirrorOf, moveWay_mirrorWay]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **THE MIRROR COMMUTES WITH THE STEP OF TIME.** -/
lemma mirrorOf_step {W : Ways G} (B : Backwards W) [DecidableEq (SliceWay M W)] (i : Fin 3) :
    mirrorOf B i * step M W = step M W * mirrorOf B i := by
  ext Γ Δ
  rw [mirrorOf_mul, mul_mirrorOf, ← step_mirror B i Γ (mirrorWay B i Δ), mirrorWay_mirrorWay]

end Matrices

/-! ## A weight whose ways are read in both directions -/

section Both

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **EVERY WEIGHT HAS WAYS THAT CAN BE READ BACKWARDS**: each way is taken once as it is and once
from its end, both with the weight one half. The weight of a square is the same. -/
def bothWays [IsTopologicalGroup G] (W : Ways G) : Ways G where
  way := W.way × Bool
  fn γ u := (Real.sqrt 2)⁻¹ * W.fn γ.1 (bif γ.2 then u⁻¹ else u)
  wt := W.wt
  cont := by
    rintro ⟨γ, b⟩
    cases b
    · exact continuous_const.mul (W.cont γ)
    · exact continuous_const.mul ((W.cont γ).comp continuous_inv)
  split g h := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have h3 : W.wt (g⁻¹ * h) = W.wt (g * h⁻¹) := by
      have h4 := W.conj h (h⁻¹ * g)
      rw [mul_inv_cancel_left] at h4
      rw [h4, ← W.back (h⁻¹ * g), mul_inv_rev, inv_inv]
    have h4 := W.split g⁻¹ h⁻¹
    rw [inv_inv, h3] at h4
    have h5 := W.split g h
    calc W.wt (g * h⁻¹) = 1 / 2 * W.wt (g * h⁻¹) + 1 / 2 * W.wt (g * h⁻¹) := by ring
      _ = 1 / 2 * (∑ γ, W.fn γ g⁻¹ * W.fn γ h⁻¹) + 1 / 2 * ∑ γ, W.fn γ g * W.fn γ h := by
          rw [← h4, ← h5]
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Fintype.sum_bool]
          change _ = (Real.sqrt 2)⁻¹ * W.fn γ g⁻¹ * ((Real.sqrt 2)⁻¹ * W.fn γ h⁻¹)
            + (Real.sqrt 2)⁻¹ * W.fn γ g * ((Real.sqrt 2)⁻¹ * W.fn γ h)
          rw [← h2]; ring
  conj := W.conj
  pos := W.pos

/-- the reading from the end, for the ways taken in both directions -/
def bothBack [IsTopologicalGroup G] (W : Ways G) : Backwards (bothWays W) where
  tog := fun γ : W.way × Bool ↦ ((γ.1, !γ.2) : W.way × Bool)
  tog_tog := by
    intro (γ : W.way × Bool)
    obtain ⟨γ, b⟩ := γ
    cases b <;> rfl
  fn_tog := by
    intro (γ : W.way × Bool) u
    obtain ⟨γ, b⟩ := γ
    cases b
    · rfl
    · change (Real.sqrt 2)⁻¹ * W.fn γ u = (Real.sqrt 2)⁻¹ * W.fn γ u⁻¹⁻¹
      rw [inv_inv]

end Both

/-! ## The levels of a class of a slice, and the laws for boxes -/

section Box

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **A LEVEL OF A CLASS WITH `p` ODD SIDES STANDS `2 ^ p` TIMES.** The slice has the half sides
`m`, `lam` are its levels with their signs under the half turns. `O` is a set of sides whose halves
are even and equal, and the class `e` is odd under the half turn of every side in `O`. Then the
squares of the levels of the class, each to the power `L`, have at most `(1/2) ^ p` times the square
of the sum, `p` the number of the sides in `O`. -/
theorem mirrors_of_box (W : Ways G) (B : Backwards W) (m : Fin 3 → ℕ) [∀ a, NeZero (2 * m a)]
    (lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * m a) W → ℝ)
    (hlam : ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
      totOf W.wt L (fun a ↦ 2 * m a) (half m h) = ∑ j, ch j.1 h * lam j ^ L)
    (L : ℕ) [NeZero L] {c : ℕ} (O : Finset (Fin 3)) (hO : ∀ i ∈ O, m i = 2 * c)
    {e : Fin 3 → ZMod 2} (he : ∀ i ∈ O, e i = 1) :
    ∑ t, (lam (e, t) ^ L) ^ 2 ≤ (1 / 2) ^ O.card * (∑ t, lam (e, t) ^ L) ^ 2 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Matrix (SliceWay (fun a ↦ 2 * m a) W)
      (SliceWay (fun a ↦ 2 * m a) W) ℝ, T = step (fun a ↦ 2 * m a) W := ⟨_, rfl⟩
  have hTp : T.PosSemidef := by
    rw [hT]
    exact step_posSemidef _ W
  have hPadd : ∀ h k, halfOf W m (h + k) = halfOf W m h * halfOf W m k := fun h k ↦ by
    unfold halfOf
    rw [turn_half_add, turnOf_add]
  have h20 : ∀ h : Fin 3 → ZMod 2,
      turn (fun a ↦ 2 * m a) (half m h) + turn (fun a ↦ 2 * m a) (half m h) = 0 := fun h ↦ by
    rw [← turn_half_add]
    have h1 : h + h = 0 := by funext a; exact CharTwo.add_self_eq_zero _
    rw [h1, turn_half_zero]
  have hPT : ∀ h, (halfOf W m h).transpose = halfOf W m h := fun h ↦ turnOf_transpose _ (h20 h)
  have hPc : ∀ h, Commute (halfOf W m h) T := fun h ↦ by
    rw [hT]
    exact turnOf_comm _ W _
  -- the levels of a class as traces
  have hsum : ∀ (L' : ℕ) [NeZero L'],
      ∑ t, lam (e, t) ^ L' = (T ^ L' * part (halfOf W m) e).trace := by
    intro L' _
    have h1 : ∀ h, (T ^ L' * halfOf W m h).trace = ∑ j, ch j.1 h * lam j ^ L' := by
      intro h
      rw [← hlam L' h, hT]
      exact (totOf_eq_trace_pow W L' _ (half m h)).symm
    rw [trace_mul_part]
    simp_rw [h1]
    exact (sum_class (fun j ↦ lam j ^ L') e).symm
  -- the quarter turns and what the mirrors make of them
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → Site3D (fun a ↦ 2 * m a),
      ∀ i, u i = turn (fun a ↦ 2 * m a) (fun a ↦ if a = i then (c : ℤ) else 0) :=
    ⟨_, fun _ ↦ rfl⟩
  have hz : ∀ i b, b ≠ i → u i b = 0 := by
    intro i b hb
    rw [hu]
    change ((if b = i then (c : ℤ) else 0 : ℤ) : ZMod (2 * m b)) = 0
    rw [ite_eq_right hb, Int.cast_zero]
  have hu2 : ∀ i ∈ O, u i + u i = turn (fun a ↦ 2 * m a) (half m (Pi.single i 1)) :=
    fun i hi ↦ by rw [hu]; exact quarter_add_quarter m i (hO i hi)
  have hf1 : ∀ i, flipSite i (u i) = -u i := by
    intro i
    funext b
    by_cases hb : b = i
    · subst hb
      rw [flipSite_same, Pi.neg_apply]
    · rw [flipSite_ne hb, Pi.neg_apply, hz i b hb, neg_zero]
  have hf2 : ∀ i j, i ≠ j → flipSite i (u j) = u j := by
    intro i j hij
    funext b
    by_cases hb : b = i
    · subst hb
      rw [flipSite_same, hz j b hij, neg_zero]
    · rw [flipSite_ne hb]
  have hch : ∀ i ∈ O, ch e (Pi.single i 1) = -1 := by
    intro i hi
    unfold ch
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, he i hi, mul_one, sg_one]
    · intro a _ ha
      rw [Pi.single_eq_of_ne ha, mul_zero, sg_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  -- the power of the transfer matrix, on the class
  obtain ⟨S, hS⟩ : ∃ S, S = T ^ L := ⟨_, rfl⟩
  have hSp : S.PosSemidef := by rw [hS]; exact hTp.pow L
  have hPS : ∀ h, halfOf W m h * S = S * halfOf W m h := fun h ↦ by
    rw [hS]; exact ((hPc h).pow_right L).eq
  have hJS : ∀ i, turnOf W (u i) * S = S * turnOf W (u i) := fun i ↦ by
    have h : Commute (turnOf W (u i)) T := by rw [hT]; exact turnOf_comm _ W _
    rw [hS]; exact (h.pow_right L).eq
  have hRS : ∀ i, mirrorOf B i * S = S * mirrorOf B i := fun i ↦ by
    have h : Commute (mirrorOf B i) T := by rw [hT]; exact mirrorOf_step B i
    rw [hS]; exact (h.pow_right L).eq
  have hJP : ∀ i h, halfOf W m h * turnOf W (u i) = turnOf W (u i) * halfOf W m h := fun i h ↦ by
    unfold halfOf
    rw [← turnOf_add, ← turnOf_add, add_comm]
  have hRP : ∀ i h, halfOf W m h * mirrorOf B i = mirrorOf B i * halfOf W m h := fun i h ↦ by
    unfold halfOf
    rw [mirrorOf_turnOf, flipSite_of_add_self i (h20 h)]
  have hY : (S * part (halfOf W m) e).PosSemidef := by
    have h := hSp.mul_mul_conjTranspose_same (part (halfOf W m) e)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, part_transpose hPT, part_comm hPS e,
      Matrix.mul_assoc, part_mul_self hPadd] at h
  have h1 := trace_mul_self_le_mirrors (fun i ↦ turnOf W (u i)) (fun i ↦ turnOf W (-u i))
    (mirrorOf B) O
    (fun i _ ↦ by rw [← turnOf_add, add_neg_cancel, turnOf_zero])
    (fun i _ ↦ by rw [mirrorOf_turnOf, hf1])
    (fun i _ ↦ mirrorOf_transpose B i) (fun i _ ↦ mirrorOf_mul_self B i)
    (fun i _ j _ hij ↦ by rw [mirrorOf_turnOf, hf2 i j hij])
    (fun i _ j _ ↦ mirrorOf_comm B i j) (S * part (halfOf W m) e) hY
    (fun i _ ↦ by
      rw [← Matrix.mul_assoc, hJS i, Matrix.mul_assoc, ← part_comm (hJP i) e, ← Matrix.mul_assoc])
    (fun i hi ↦ by
      have h2 : turnOf W (u i) * turnOf W (u i) = halfOf W m (Pi.single i 1) := by
        unfold halfOf
        rw [← turnOf_add, hu2 i hi]
      rw [h2, ← Matrix.mul_assoc, hPS, Matrix.mul_assoc, mul_part hPadd, hch i hi, neg_smul,
        one_smul, Matrix.mul_neg])
    (fun i _ ↦ by
      rw [← Matrix.mul_assoc, hRS i, Matrix.mul_assoc, ← part_comm (hRP i) e, ← Matrix.mul_assoc])
  have h2 : S * part (halfOf W m) e * (S * part (halfOf W m) e)
      = S * S * part (halfOf W m) e := by
    calc S * part (halfOf W m) e * (S * part (halfOf W m) e)
        = S * (part (halfOf W m) e * S) * part (halfOf W m) e := by simp only [Matrix.mul_assoc]
      _ = S * S * (part (halfOf W m) e * part (halfOf W m) e) := by
          rw [part_comm hPS e]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [part_mul_self hPadd]
  rw [h2, hS] at h1
  have i2 : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have e1 : ∑ t, (lam (e, t) ^ L) ^ 2 = (T ^ L * T ^ L * part (halfOf W m) e).trace := by
    rw [← pow_add, ← two_mul, ← hsum (2 * L)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm L 2]
  rw [e1, hsum L]
  exact h1

/-- **THE TWO LAWS FOR A WEIGHT WHOSE WAYS CAN BE READ BACKWARDS.** `A` is what the box keeps, `A'`
what the box doubled in every direction keeps. -/
theorem totOf_law_mirrors (W : Ways G) (B : Backwards W) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] {A A' : ℝ}
    (hA : A = 2 * Real.log (totOf W.wt N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 0 N a) 0))
    (hA' : A' = 2 * Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)) :
    (A ≤ 31 / 200 → A' ≤ 32 / 5 * A ^ 2) ∧ (A ≤ 1 / 10 → A' ≤ 35 / 1000) := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        totOf W.wt L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ levels_of_box W (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = totOf W.wt N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceWay (fun a ↦ 2 * hs k N a) W → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := totOf_turned_down W.back N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = totOf W.wt (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact totOf_pos W.cont_wt W.pos _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  have pr : ∀ (k : ℕ) (hk1 : k + 1 ≤ 3) (f : Fin (k + 1) → ZMod 2),
      ∑ j with first hk1 j.1 = f, (lam (k + 1) j ^ N) ^ 2
        ≤ oddWeight f * (∑ j with first hk1 j.1 = f, lam (k + 1) j ^ N) ^ 2 := by
    intro k hk1 f
    obtain ⟨O, hO⟩ : ∃ O : Finset (Fin 3),
        O = (Finset.univ.filter fun i : Fin (k + 1) ↦ ¬ f i = 0).map (Fin.castLEEmb hk1) :=
      ⟨_, rfl⟩
    have hw : oddWeight f = (1 / 2) ^ O.card := by
      rw [hO, Finset.card_map, oddWeight_eq_pow]
    rw [hw]
    refine squares_of_classes (fun j ↦ lam (k + 1) j ^ N) (p (k + 1)) (first hk1) f
      (by positivity) fun e he ↦ ?_
    refine mirrors_of_box W B (hs (k + 1) N) (lam (k + 1)) (fun L _ h ↦ hlam (k + 1) L h) N
      (c := N) O (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · rw [hO] at hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hi
      exact ite_eq_left j.isLt
    · rw [hO] at hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      have h2 : e (Fin.castLE hk1 j) = f j := congrFun he j
      rcases zmod2_cases (f j) with h3 | h3
      · exact absurd h3 (Finset.mem_filter.mp hj).2
      · exact h2.trans h3
  have main := law_of_levels_mirrors (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N)
    (fun j ↦ lam 2 j ^ N) (fun j ↦ lam 3 j ^ N) (p 0) (p 1) (p 2) (p 3)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (fun j ↦ first (by norm_num : 2 + 1 ≤ 3) j.1)
    (by rw [s1]; exact totOf_pos W.cont_wt W.pos _ _ _)
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 0 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 1 (by norm_num))
    (by rw [s2, s4]; exact totOf_slice_sq W.back N 2 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 0 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 1 (by norm_num))
    (by rw [s1, s1]; exact totOf_slice_lin W N 2 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (sk 2 (by norm_num) (by norm_num))
    (pr 0 (by norm_num)) (pr 1 (by norm_num)) (pr 2 (by norm_num))
  rw [s1, s2, s2, s4] at main
  subst hA hA'
  exact main

/-- The two laws for a weight with finitely many ways, in terms of what the boxes keep. -/
theorem keptOf_law_mirrors (W : Ways G) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] :
    (keptOf W.wt N ≤ 31 / 200 → keptOf W.wt (2 * N) ≤ 32 / 5 * keptOf W.wt N ^ 2) ∧
      (keptOf W.wt N ≤ 1 / 10 → keptOf W.wt (2 * N) ≤ 35 / 1000) := by
  refine totOf_law_mirrors (bothWays W) (bothBack W) N ?_ ?_
  · change keptOf W.wt N = 2 * Real.log (totOf W.wt N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 0 N a) 0)
    unfold keptOf
    rw [totOf_congr W.wt N (sides_none N), totOf_congr W.wt (2 * N) (sides_none N)]
  · change keptOf W.wt (2 * N) = 2 * Real.log (totOf W.wt (2 * N) (fun a ↦ 2 * hs 3 N a) 0)
      - Real.log (totOf W.wt (2 * (2 * N)) (fun a ↦ 2 * hs 3 N a) 0)
    unfold keptOf
    rw [totOf_congr W.wt (2 * N) (sides_all N), totOf_congr W.wt (2 * (2 * N)) (sides_all N)]

/-- **THE TWO LAWS FOR EVERY REACHED WEIGHT.** -/
theorem reached_law_mirrors {f : G → ℝ} (hf : Reached f) (N : ℕ) [NeZero N] [NeZero (2 * N)]
    [NeZero (2 * (2 * N))] :
    (keptOf f N < 31 / 200 → keptOf f (2 * N) ≤ 32 / 5 * keptOf f N ^ 2) ∧
      (keptOf f N < 1 / 10 → keptOf f (2 * N) ≤ 35 / 1000) := by
  obtain ⟨W, B, hB, hW⟩ := hf.near
  have h1 := tendsto_keptOf hf.cont hf.pos hB hW N
  have h2 := tendsto_keptOf hf.cont hf.pos hB hW (2 * N)
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · refine le_of_tendsto_of_tendsto h2 ((h1.pow 2).const_mul (32 / 5)) ?_
    exact (h1.eventually_lt_const hA).mono fun K hK ↦ (keptOf_law_mirrors (W K) N).1 hK.le
  · exact le_of_tendsto h2 ((h1.eventually_lt_const hA).mono fun K hK ↦
      (keptOf_law_mirrors (W K) N).2 hK.le)

/-- **THE TWO LAWS FOR EVERY ENERGY WHOSE WEIGHT IS REACHED.** A box under `31/200` keeps at most
`32/5` times the square after one doubling in every direction; a box under `1/10` keeps at most
`35/1000`. -/
theorem defect_double_mirrors {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) (N : ℕ) :
    (swapDefect4D G s 1 N < 31 / 200 →
      swapDefect4D G s 1 (2 * N) ≤ 32 / 5 * swapDefect4D G s 1 N ^ 2) ∧
    (swapDefect4D G s 1 N < 1 / 10 → swapDefect4D G s 1 (2 * N) ≤ 35 / 1000) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : swapDefect4D G s 1 0 = 0 := by simp [swapDefect4D]
    rw [mul_zero, h0]
    norm_num
  have i1 : NeZero N := ⟨hN.ne'⟩
  have i2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
  have i3 : NeZero (2 * (2 * N)) := ⟨mul_ne_zero two_ne_zero i2.ne⟩
  rw [← keptOf_exp s N, ← keptOf_exp s (2 * N)]
  exact reached_law_mirrors hs N

/-- **EVERY DOUBLING OF A BOX UNDER `31/200` SQUARES WHAT IS KEPT**, in the unit `5/32`. -/
theorem kept_squares_mirrors {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) {N : ℕ}
    (hA : swapDefect4D G s 1 N < 31 / 200) (k : ℕ) :
    swapDefect4D G s 1 (2 ^ k * N) < 31 / 200 ∧
      32 / 5 * swapDefect4D G s 1 (2 ^ k * N) ≤ (32 / 5 * swapDefect4D G s 1 N) ^ 2 ^ k := by
  have h0 := defect_nonneg hs N
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := defect_nonneg hs (2 ^ k * N)
    have h4 : swapDefect4D G s 1 (2 ^ (k + 1) * N) ≤
        32 / 5 * swapDefect4D G s 1 (2 ^ k * N) ^ 2 := by
      have := (defect_double_mirrors hs (2 ^ k * N)).1 h1
      rw [← mul_assoc, ← pow_succ'] at this
      exact this
    refine ⟨lt_of_le_of_lt h4 (by nlinarith), ?_⟩
    calc 32 / 5 * swapDefect4D G s 1 (2 ^ (k + 1) * N)
        ≤ 32 / 5 * (32 / 5 * swapDefect4D G s 1 (2 ^ k * N) ^ 2) := by gcongr
      _ = (32 / 5 * swapDefect4D G s 1 (2 ^ k * N)) ^ 2 := by ring
      _ ≤ ((32 / 5 * swapDefect4D G s 1 N) ^ 2 ^ k) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_succ]

/-- **A BOX UNDER `31/200` IS COLD**, for every energy whose weight is reached: six doublings
later it keeps at most a tenth. -/
theorem cold_of_box_under_the_mirrors {s : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u)) {N : ℕ}
    (hN : 0 < N) (hA : swapDefect4D G s 1 N < 31 / 200) : Cold s := by
  have h0 := defect_nonneg hs N
  have h := (kept_squares_mirrors hs hA 6).2
  have h1 : (32 / 5 * swapDefect4D G s 1 N) ^ 2 ^ 6 ≤ (124 / 125) ^ 2 ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : ((124 : ℝ) / 125) ^ 2 ^ 6 ≤ 64 / 100 := by norm_num
  exact ⟨2 ^ 6 * N, by positivity, by linarith⟩

/-- **THE BAR OF A BOX IS `31/200`**, for every compact group, every representation, every setting
`β ≥ 0` of Wilson's weight and every side. -/
theorem wilson_box_under_the_mirrors {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (hN : 0 < N) (hA : swapDefect4D G (charPlaq G R) β N < 31 / 200) :
    swapDefect4D G (charPlaq G R) β (2 * N) ≤ 32 / 5 * swapDefect4D G (charPlaq G R) β N ^ 2 ∧
      ∃ M : ℕ, 0 < M ∧ swapDefect4D G (charPlaq G R) β M ≤ 1 / 80 := by
  have hs := reached_wilson R hβ
  have h1 := defect_setting (charPlaq G R) hβ N
  have h2 := defect_setting (charPlaq G R) hβ (2 * N)
  refine ⟨by rw [← h1, ← h2]; exact (defect_double_mirrors hs N).1 (by rw [h1]; exact hA), ?_⟩
  have hc : Cold (fun u ↦ β * charPlaq G R u) :=
    cold_of_box_under_the_mirrors hs hN (by rw [h1]; exact hA)
  obtain ⟨M, hM, hM0⟩ := (((hc.dies hs).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 80 by norm_num))).and (eventually_gt_atTop 0)).exists
  exact ⟨M, hM0, by rw [← defect_setting (charPlaq G R) hβ M]; exact hM⟩

end Box

/-! ## The steps, with the loss that the mirrors allow -/

section Steps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **COLD PASSES BACK THROUGH A STEP THAT LOSES ANYTHING UNDER `31/200`.** The step goes from the
energy `s` to the energy `s'` and halves the box; there is a cold box after it. In boxes as large as
we like the box of twice the side keeps before the step at most `c` times what the box keeps after
it, and `ℓ < 31/200` besides. Then there is a cold box before it. -/
theorem cold_back_through_a_step_mirrors {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') {c ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (loss : ∃ᶠ N : ℕ in atTop, swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ) :
    Cold s := by
  have h1 := (((h.dies hs').const_mul c).add_const ℓ).eventually_lt_const
    (show c * 0 + ℓ < 31 / 200 by linarith)
  obtain ⟨N, hN, hN', hN0⟩ := (loss.and_eventually (h1.and (eventually_gt_atTop 0))).exists
  exact cold_of_box_under_the_mirrors hs (by omega : 0 < 2 * N) (lt_of_le_of_lt hN hN')

/-- **A STEP THAT LOSES ANYTHING UNDER `31/200` LOSES LESS THAN A TENTH IN OTHER BOXES**, when there
is a cold box after it. -/
theorem losesLessThanATenth_of_mirrors {s s' : G → ℝ} (hs : Reached fun u ↦ Real.exp (s u))
    (hs' : Reached fun u ↦ Real.exp (s' u)) (h : Cold s') {c ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (loss : ∃ᶠ N : ℕ in atTop, swapDefect4D G s 1 (2 * N) ≤ c * swapDefect4D G s' 1 N + ℓ) :
    LosesLessThanATenth s s' :=
  (cold_back_iff hs hs' h).mp (cold_back_through_a_step_mirrors hs hs' h hℓ loss)

/-- **EACH STEP STANDS ALONE, WITH A LOSS UNDER `31/200`.** A row of energies `s 0, …, s n` whose
weights are reached, the last with a cold box, each step with a factor and a loss under `31/200` of
its own: every one of them has a cold box. -/
theorem cold_of_each_step_mirrors {s : ℕ → G → ℝ} (hs : ∀ k, Reached fun u ↦ Real.exp (s k u))
    {n : ℕ} (hn : Cold (s n)) (loss : ∀ k < n, ∃ c ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop,
      swapDefect4D G (s k) 1 (2 * N) ≤ c * swapDefect4D G (s (k + 1)) 1 N + ℓ) :
    ∀ k ≤ n, Cold (s k) := by
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k hk ih =>
    obtain ⟨c, ℓ, hℓ, h⟩ := loss k hk
    exact cold_back_through_a_step_mirrors (hs k) (hs (k + 1)) ih hℓ h

/-- **EVERY STEP MAY LOSE `64/1000`, EVERY BOX NAMED.** The last box keeps at most `35/1000`. For
each step, in the one box of side `4 ^ m * N` with `k + m + 1 = n`: at most `35/1000` after the step
means at most `99/1000` before it. Then the box of side `4 ^ n * N` keeps at most `35/1000` at the
first energy; the losses of the steps are not added. -/
theorem cold_of_each_step_at_one_box_mirrors {s : ℕ → G → ℝ}
    (hs : ∀ k, Reached fun u ↦ Real.exp (s k u)) {N n : ℕ}
    (hn : swapDefect4D G (s n) 1 N ≤ 35 / 1000)
    (loss : ∀ k m, k + m + 1 = n → swapDefect4D G (s (k + 1)) 1 (4 ^ m * N) ≤ 35 / 1000 →
      swapDefect4D G (s k) 1 (2 * (4 ^ m * N)) ≤ 99 / 1000) :
    swapDefect4D G (s 0) 1 (4 ^ n * N) ≤ 35 / 1000 := by
  have key : ∀ m k, k + m = n → swapDefect4D G (s k) 1 (4 ^ m * N) ≤ 35 / 1000 := by
    intro m
    induction m with
    | zero => rintro k rfl; simpa using hn
    | succ m ih =>
      intro k hk
      have h4 := loss k m (by omega) (ih (k + 1) (by omega))
      have h6 : 4 ^ (m + 1) * N = 2 * (2 * (4 ^ m * N)) := by rw [pow_succ]; ring
      rw [h6]
      exact (defect_double_mirrors (hs k) (2 * (4 ^ m * N))).2 (lt_of_le_of_lt h4 (by norm_num))
  simpa using key n 0 (by omega)

end Steps

/-! ## The levels of the hierarchy -/

section Levels

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE TWO LAWS AT EVERY LEVEL OF THE HIERARCHY.** -/
theorem levelDefect_double_mirrors {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (k N : ℕ) :
    (levelDefect (charPlaq G R) β k N < 31 / 200 →
      levelDefect (charPlaq G R) β k (2 * N) ≤ 32 / 5 * levelDefect (charPlaq G R) β k N ^ 2) ∧
    (levelDefect (charPlaq G R) β k N < 1 / 10 →
      levelDefect (charPlaq G R) β k (2 * N) ≤ 35 / 1000) := by
  rw [levelDefect_eq _ hβ k N, levelDefect_eq _ hβ k (2 * N)]
  exact defect_double_mirrors (reached_zoomLog (reached_wilson R hβ) k) N

/-- **WHAT ONE ZOOM MAY LOSE, WITH THE MIRRORS.** With a cold box at the level `k + 1`: a zoom that
loses anything under `31/200` in boxes as large as we like loses less than a tenth in other
boxes. -/
theorem levelLoses_of_mirrors {s : G → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h : ∃ N : ℕ, 0 < N ∧ levelDefect s β (k + 1) N ≤ 1 / 80) {c ℓ : ℝ} (hℓ : ℓ < 31 / 200)
    (loss : ∃ᶠ N : ℕ in atTop, levelDefect s β k (2 * N) ≤ c * levelDefect s β (k + 1) N + ℓ) :
    LevelLosesLessThanATenth s β k := by
  rw [levelLoses_iff s hβ]
  simp only [levelDefect_eq s hβ] at loss
  exact losesLessThanATenth_of_mirrors (reached_zoomLog hs k) (reached_zoomLog hs (k + 1))
    ((cold_level_iff hβ hs (k + 1)).mpr h) hℓ loss

/-- **FROM THE CURVATURE ALONG THE MOVE, WITH THE MIRRORS.** With a cold box at the level `k + 1` a
curvature down to `-w`, for one `w < 31/100`, in boxes as large as we like. -/
theorem levelLoses_of_curvature_mirrors {s : G → ℝ} (hc : Continuous s)
    (hsc : ∀ g u : G, s (g * u * g⁻¹) = s u) {β : ℝ} (hβ : 0 ≤ β)
    (hs : Reached fun u ↦ Real.exp (β * s u)) (k : ℕ)
    (h1 : ∃ N : ℕ, 0 < N ∧ levelDefect s β (k + 1) N ≤ 1 / 80) {w : ℝ} (hw : w < 31 / 100)
    (h : ∃ᶠ N : ℕ in atTop, ∃ _ : NeZero N, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -w ≤ moveCurv G (levelFun s β k) (levelSet β k) N t) : LevelLosesLessThanATenth s β k := by
  refine levelLoses_of_mirrors hβ hs k h1 (c := 1) (ℓ := w / 2) (by linarith)
    (h.mono fun N ⟨_, hN⟩ ↦ ?_)
  have h2 := swapDefect4D_le_convLog_of_le_moveCurv G (continuous_levelFun hc β k)
    (levelFun_conj hsc β k) (levelSet_nonneg hβ k) N hN
  unfold levelDefect
  rw [levelFun_succ, levelSet_succ, one_mul]
  exact h2

/-- **EVERY ZOOM MAY LOSE `64/1000`, EVERY BOX NAMED.** The box of side `N` keeps at most `35/1000`
at the level `n`; the zoom at each level `k` loses at most `64/1000` in the one box of side
`4 ^ m * N`, `k + m + 1 = n`. Then the box of side `4 ^ n * N` keeps at most `35/1000` at the
setting `β`. -/
theorem cold_box_of_a_loss_at_every_level_mirrors {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {N n : ℕ} (hn : levelDefect (charPlaq G R) β n N ≤ 35 / 1000)
    (loss : ∀ k m, k + m + 1 = n → levelDefect (charPlaq G R) β k (2 * (4 ^ m * N)) ≤
      levelDefect (charPlaq G R) β (k + 1) (4 ^ m * N) + 64 / 1000) :
    swapDefect4D G (charPlaq G R) β (4 ^ n * N) ≤ 35 / 1000 := by
  rw [← levelDefect_zero]
  simp only [levelDefect_eq _ hβ] at hn loss ⊢
  exact cold_of_each_step_at_one_box_mirrors (reached_zoomLog (reached_wilson R hβ)) hn
    fun k m h1 h2 ↦ (loss k m h1).trans (by linarith)

/-- **ALL LEVELS ARE COLD WHEN EACH ZOOM LOSES LESS THAN `31/200`**, for every compact simple group
and every setting `β ≥ 0`; each zoom has a factor and a loss of its own. -/
theorem wilson_cold_levels_mirrors (L : IsCompactConnectedSimpleLieGroup G) {β : ℝ}
    (hβ : 0 ≤ β) (loss : ∀ k, ∃ c ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop,
      levelDefect L.carrier.wilsonPlaq β k (2 * N) ≤
        c * levelDefect L.carrier.wilsonPlaq β (k + 1) N + ℓ) :
    ∀ k, ∃ N : ℕ, 0 < N ∧ levelDefect L.carrier.wilsonPlaq β k N ≤ 1 / 80 := by
  have hs : Reached fun u ↦ Real.exp (β * L.carrier.wilsonPlaq u) := reached_wilson L.carrier.rep hβ
  obtain ⟨n, hn⟩ := wilson_levels_end_cold L hβ
  intro k
  rw [← cold_level_iff hβ hs k]
  refine cold_of_each_step_mirrors (reached_zoomLog hs) (n := max n k) (hn _ (le_max_left n k))
    (fun j _ ↦ ?_) k (le_max_right n k)
  obtain ⟨c, ℓ, hℓ, h⟩ := loss j
  simp only [levelDefect_eq _ hβ] at h
  exact ⟨c, ℓ, hℓ, h⟩

/-- **COLD BOXES AT SETTINGS BEYOND EVERY BOUND, FROM ZOOMS THAT LOSE LESS THAN `31/200`.** -/
theorem unboundedCold_of_each_zoom_mirrors (L : IsCompactConnectedSimpleLieGroup G)
    (h : ∀ B : ℝ, ∃ β, B ≤ β ∧ 0 ≤ β ∧ ∀ k, ∃ c ℓ : ℝ, ℓ < 31 / 200 ∧ ∃ᶠ N : ℕ in atTop,
      levelDefect L.carrier.wilsonPlaq β k (2 * N) ≤
        c * levelDefect L.carrier.wilsonPlaq β (k + 1) N + ℓ) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := fun B ↦ by
  obtain ⟨β, hB, hβ, hk⟩ := h B
  obtain ⟨N, hN, h1⟩ := wilson_cold_levels_mirrors L hβ hk 0
  exact ⟨β, hB, N, hN, by rwa [levelDefect_zero] at h1⟩

/-- **THE CONTROL: ONE ZOOM KEEPS `31/200`.** No box is cold at the setting `β`, as for light at a
high setting. Then there is one zoom with every box keeping at least `31/200` before it, and large
boxes keeping as little as we like after it. -/
theorem one_zoom_keeps_thirty_one_two_hundredths [ConnectedSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (hR : Function.Injective R.ρ) {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ ColdCoupling (swapDefect4D G (charPlaq G R)) β) :
    ∃ k, (∀ M : ℕ, 0 < M → 31 / 200 ≤ levelDefect (charPlaq G R) β k M) ∧
      Tendsto (fun M : ℕ ↦ levelDefect (charPlaq G R) β (k + 1) M) atTop (𝓝 0) := by
  obtain ⟨k, h1, h2, -⟩ := one_zoom_undoes_the_cold R hR hβ h
  refine ⟨k, fun M hM ↦ ?_, h2⟩
  by_contra hlt
  rw [not_le, levelDefect_eq _ hβ] at hlt
  obtain ⟨N, hN, hA⟩ :=
    cold_of_box_under_the_mirrors (reached_zoomLog (reached_wilson R hβ) k) hM hlt
  have h3 := h1 N hN
  rw [levelDefect_eq _ hβ] at h3
  exact absurd hA (not_lt.mpr h3)

end Levels

end

end Aperanton.BarThirtyOneTwoHundredths4D
