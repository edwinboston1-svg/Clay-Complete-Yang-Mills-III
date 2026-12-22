/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MeanOfTheCharacterOfASquareOfSU2OnTheSliceGivenTheLinksOffIt4D

/-!
# The mean of a function of the holonomy of a square over some of its links, the others given

## What it binds
`listInt`, `condList`, `integral_condList`, `sqField`, `outerW`, `outerW_congr`,
`spatW_eq_square_form` of root 1997; `su2_exists_outer_tilt`, `spinChar_tilted`,
`spinChar_tilted_inv` of root 2000; `spinLevel`, `spinChar` of root 1989; `shiftPoly`,
`pow_mul_taylor_eq` of root 2005; `abs_exp_sub_taylor_le`, `abs_spinChar_le` of root 1999;
`spatW` of `Aperanton.BondMoveDecimation4D`; `wilsonP` of `Aperanton.LayerBlockSplit4D`.

## The statement it supplies
Lemma O of `hand_20261210b/d2_1221/PROOF.md` (section 5) asks the law of a square `p` when a
trail of the other family runs through some of its links. Here the links of `p` that the trail
uses stay given, and the mean is taken over the other links of `p`: for a list `is` of different
places of `p`, the mean over the links at those places of a function of the holonomy of `p`,
all other links given, is a ratio of two integrals over those links against their own outer
factors; and for SU(2) at Wilson's weight the integral of the character of every spin is the
product of one level for each integrated link times the character at one member. So the mean
of a power of the character is a ratio of two finite sums in which the character of the spin
`m / 2` enters with a size at most `m + 1` times the power `is.length` of a bound of the level.
The numbers for three and for two links are in the module of the tag `1222on`. The line works
toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976) and its form
with the bar `1/50` (root 1994): a square against a function that holds some of its links.

## What it proves
* `someLinks`, `mem_someLinks`, `word4`, `tupField`, `tupOf`, `tupField_link`,
  `tupField_of_forall_ne`, `tupField_ext`, `tupField_tupOf`, `update_tupField`, `hol_tupField`:
  a field at the four links of a square.
* `outerW_tupField`, `outerW_update_of_ne`: an outer factor sees its own link only.
* `someOuter`, `someE`, `someRest`, `someOuter_pos`, `continuous_someIntegrand`,
  `spatW_eq_some_form`, `someRest_update`, `listInt_some_weight`, `condList_some_eq`: the mean
  over the links at a list of places as a ratio.
* `someE_add`, `someE_sum`, `someE_one_pos`, `abs_someE_le`: the integral as a functional.
* `abs_integral_sub_mul_free_le`, `integral_mul_free_mem_Icc`: a function whose mean over a list
  of links lies in an interval, against a function free of those links.
* `subst4`, `subst4_nil`, `subst4_update_of_not_mem`, `subst4_cons`, `word4_update0`,
  `word4_update1`, `word4_update2`, `word4_update3`, `word4_tilted`: one tilted link of the
  word of a square.
* `su2_some_chain`, `su2_someE_spinChar`: the chain rule at a list of places.
* `su2_someE_pow_exp`: the integral of `χ^k exp (β χ)` as a finite sum over the spins and a
  remainder.

## From which hypotheses
The weights of the planes are continuous and positive where a mean is taken; the sides of the
slice are even and at least three; the places of the list are different where the chain rule is
stated.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology in the sections 1 to 3; SU(2) at
Wilson's weight in the section 4.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SomeLinksOfASquare4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.TwoLinksOfASquare4D
open Aperanton.SquareOfTheSlice4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.BallotMomentsOfSU2
open Aperanton.SpinCharactersOfASquare4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D
open Aperanton.LevelOfSU2Rises4D (tiltZ tiltZ_pos)
open Aperanton.LinkForceSchwingerDyson4D (su2_abs_charPlaq_le_two)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Section 1. A field at the four links of a square -/

section Values

variable {M : Fin 3 → ℕ} {H : Type*}

/-- The links of a square at a list of places. -/
def someLinks (p : Plaquette3D M) (is : List (Fin 4)) : List (Link3D M) :=
  is.map (plaqLinks3D p)

theorem mem_someLinks {p : Plaquette3D M} {is : List (Fin 4)} {e : Link3D M} :
    e ∈ someLinks p is ↔ ∃ i ∈ is, plaqLinks3D p i = e := by
  unfold someLinks
  exact List.mem_map

/-- The word of the holonomy of a square in the values of its four links. -/
def word4 [Group H] (x : Fin 4 → H) : H := x 0 * x 1 * (x 2)⁻¹ * (x 3)⁻¹

/-- The field with the four links of a square set to the four values `x`. -/
def tupField (p : Plaquette3D M) (V : Link3D M → H) (x : Fin 4 → H) : Link3D M → H :=
  sqField p V (x 0) (x 1) (x 2) (x 3)

/-- The values of a field at the four links of a square. -/
def tupOf (p : Plaquette3D M) (V : Link3D M → H) : Fin 4 → H := fun i ↦ V (plaqLinks3D p i)

theorem tupField_link (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x : Fin 4 → H) (i : Fin 4) : tupField p V x (plaqLinks3D p i) = x i := by
  have h0 : tupField p V x (plaqLinks3D p 0) = x 0 := sqField_link0 hM p V _ _ _ _
  have h1 : tupField p V x (plaqLinks3D p 1) = x 1 := sqField_link1 hM p V _ _ _ _
  have h2 : tupField p V x (plaqLinks3D p 2) = x 2 := sqField_link2 hM p V _ _ _ _
  have h3 : tupField p V x (plaqLinks3D p 3) = x 3 := sqField_link3 p V _ _ _ _
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem tupField_of_forall_ne (p : Plaquette3D M) (V : Link3D M → H) (x : Fin 4 → H)
    {e : Link3D M} (he : ∀ i, e ≠ plaqLinks3D p i) : tupField p V x e = V e :=
  sqField_of_forall_ne p V _ _ _ _ he

/-- A field with the values `x` at the four links of `p` and the values of `V` off them is the
field `tupField p V x`. -/
theorem tupField_ext (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x : Fin 4 → H) {W : Link3D M → H} (h1 : ∀ i, W (plaqLinks3D p i) = x i)
    (h2 : ∀ e, (∀ i, e ≠ plaqLinks3D p i) → W e = V e) : W = tupField p V x := by
  funext e
  by_cases he : ∃ i, e = plaqLinks3D p i
  · obtain ⟨i, rfl⟩ := he
    rw [h1 i, tupField_link hM]
  · have he' : ∀ i, e ≠ plaqLinks3D p i := fun i hi ↦ he ⟨i, hi⟩
    rw [h2 e he', tupField_of_forall_ne p V x he']

theorem tupField_tupOf (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H) :
    tupField p V (tupOf p V) = V :=
  (tupField_ext hM p V (tupOf p V) (fun _ ↦ rfl) (fun _ _ ↦ rfl)).symm

/-- A new value at one link of the square is a new value at its place. -/
theorem update_tupField (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x : Fin 4 → H) (i : Fin 4) (y : H) :
    Function.update (tupField p V x) (plaqLinks3D p i) y =
      tupField p V (Function.update x i y) := by
  refine tupField_ext hM p V (Function.update x i y) (fun j ↦ ?_) (fun e he ↦ ?_)
  · by_cases hj : j = i
    · rw [hj, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (plaqLinks3D_ne hM p hj), Function.update_of_ne hj,
        tupField_link hM]
  · rw [Function.update_of_ne (he i), tupField_of_forall_ne p V x he]

theorem hol_tupField [Group H] (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x : Fin 4 → H) : plaquetteHolonomy3D (tupField p V x) p = word4 x :=
  plaquetteHolonomy3D_sqField hM p V _ _ _ _

end Values

/-! ## Section 2. An outer factor sees its own link only -/

section Outer

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {H : Type*} [Group H]

theorem outerW_tupField (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ)
    (p : Plaquette3D M) (V : Link3D M → H) (x : Fin 4 → H) (i : Fin 4) :
    outerW w p i (tupField p V x) =
      outerW w p i (Function.update V (plaqLinks3D p i) (x i)) :=
  outerW_congr hM3 w p i fun e he ↦ by
    by_cases h : e = plaqLinks3D p i
    · rw [h, tupField_link hM, Function.update_self]
    · rw [Function.update_of_ne h]
      refine tupField_of_forall_ne p V x fun j ↦ ?_
      by_cases hj : j = i
      · rw [hj]
        exact h
      · exact he j hj

/-- The outer factor at the place `i` does not see the link at another place. -/
theorem outerW_update_of_ne (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ) (p : Plaquette3D M)
    {i j : Fin 4} (hji : j ≠ i) (V : Link3D M → H) (y : H) :
    outerW w p i (Function.update V (plaqLinks3D p j) y) = outerW w p i V :=
  outerW_congr hM3 w p i fun _ he ↦ Function.update_of_ne (he j hji) y V

end Outer

/-! ## Section 3. The mean over the links at a list of places -/

section SomeLinks

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The product of the outer factors at a list of places. -/
def someOuter (w : Plane4 → G → ℝ) (p : Plaquette3D M) (is : List (Fin 4))
    (V : Link3D M → G) : ℝ := ∏ i ∈ is.toFinset, outerW w p i V

/-- The integral over the links of a square at a list of places of a function of its holonomy
against their outer factors. -/
def someE (w : Plane4 → G → ℝ) (p : Plaquette3D M) (is : List (Fin 4)) (φ : G → ℝ)
    (V : Link3D M → G) : ℝ :=
  listInt G (someLinks p is)
    (fun V ↦ φ (plaquetteHolonomy3D V p) * someOuter G w p is V) V

/-- The weights of the squares that hold no link of `p`, and the outer factors at the places
off the list. -/
def someRest (w : Plane4 → G → ℝ) (p : Plaquette3D M) (is : List (Fin 4))
    (V : Link3D M → G) : ℝ :=
  restW w (sqSet p) V * ∏ i ∈ is.toFinsetᶜ, outerW w p i V

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem someOuter_pos {w : Plane4 → G → ℝ} (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M)
    (is : List (Fin 4)) (V : Link3D M → G) : 0 < someOuter G w p is V := by
  unfold someOuter
  exact Finset.prod_pos fun i _ ↦ by
    unfold outerW
    exact Finset.prod_pos fun q _ ↦ hpos _ _

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_someIntegrand {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (p : Plaquette3D M) (is : List (Fin 4)) {φ : G → ℝ} (hφ : Continuous φ) :
    Continuous fun V : Link3D M → G ↦
      φ (plaquetteHolonomy3D V p) * someOuter G w p is V := by
  unfold someOuter
  exact (hφ.comp (continuous_plaquetteHolonomy3D G p)).mul
    (continuous_finsetProd _ fun i _ ↦ continuous_outerW G hw p i)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **The product form of the weight of the slice at some links of a square.** -/
theorem spatW_eq_some_form (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (V : Link3D M → G) :
    spatW G w V = someRest G w p is V *
      (w (spatPlane p.2) (plaquetteHolonomy3D V p) * someOuter G w p is V) := by
  rw [spatW_eq_square_form G hM3 w p V,
    ← Finset.prod_mul_prod_compl is.toFinset (fun i ↦ outerW w p i V)]
  unfold someRest someOuter
  ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The factor `someRest` does not see the links at the places of the list. -/
theorem someRest_update (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) {e : Link3D M} (he : e ∈ someLinks p is) (V : Link3D M → G) (y : G) :
    someRest G w p is (Function.update V e y) = someRest G w p is V := by
  obtain ⟨i, hi, rfl⟩ := mem_someLinks.mp he
  unfold someRest
  rw [restW_update_of_mem w (mem_sqSet.mpr ⟨i, rfl⟩) V y]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ by
    rw [Finset.mem_compl, List.mem_toFinset] at hj
    exact hj (h ▸ hi)
  exact outerW_update_of_ne hM3 w p hij V y

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral over the links at a list of places of a function of the holonomy of the square
against the weight of the slice. -/
theorem listInt_some_weight (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ) (p : Plaquette3D M)
    (is : List (Fin 4)) (ψ : G → ℝ) (V : Link3D M → G) :
    listInt G (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p) * spatW G w V) V =
      someRest G w p is V * someE G w p is (fun g ↦ ψ g * w (spatPlane p.2) g) V := by
  have hpt : (fun V : Link3D M → G ↦ ψ (plaquetteHolonomy3D V p) * spatW G w V) =
      fun V ↦ someRest G w p is V *
        (ψ (plaquetteHolonomy3D V p) * w (spatPlane p.2) (plaquetteHolonomy3D V p) *
          someOuter G w p is V) := by
    funext V'
    rw [spatW_eq_some_form G hM3 w p is V']
    ring
  rw [hpt]
  exact listInt_mul_of_free G (someLinks p is)
    (fun e he V x ↦ someRest_update G hM3 w p is he V x)
    (fun V ↦ ψ (plaquetteHolonomy3D V p) * w (spatPlane p.2) (plaquetteHolonomy3D V p) *
      someOuter G w p is V) V

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean of a function of the holonomy of a square over the links at a list of places,
all other links given**, is a ratio of two integrals over those links against their outer
factors. -/
theorem condList_some_eq (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → G → ℝ}
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (is : List (Fin 4)) (ψ : G → ℝ)
    (V : Link3D M → G) :
    condList G w (someLinks p is) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V =
      someE G w p is (fun g ↦ ψ g * w (spatPlane p.2) g) V /
        someE G w p is (fun g ↦ w (spatPlane p.2) g) V := by
  have hR : 0 < someRest G w p is V := by
    unfold someRest restW
    exact mul_pos (Finset.prod_pos fun q _ ↦ hpos _ _) (Finset.prod_pos fun i _ ↦ by
      unfold outerW
      exact Finset.prod_pos fun q _ ↦ hpos _ _)
  have hden : listInt G (someLinks p is) (fun V ↦ spatW G w V) V =
      someRest G w p is V * someE G w p is (fun g ↦ w (spatPlane p.2) g) V := by
    have h := listInt_some_weight G hM3 w p is (fun _ ↦ 1) V
    simp only [one_mul] at h
    exact h
  unfold condList
  rw [listInt_some_weight G hM3 w p is ψ V, hden, mul_div_mul_left _ _ hR.ne']

/-- The integral over the links at a list of places is additive. -/
theorem someE_add {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q)) (p : Plaquette3D M)
    (is : List (Fin 4)) {φ ψ : G → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (V : Link3D M → G) :
    someE G w p is (fun g ↦ φ g + ψ g) V = someE G w p is φ V + someE G w p is ψ V := by
  calc someE G w p is (fun g ↦ φ g + ψ g) V
      = listInt G (someLinks p is) (fun V ↦ φ (plaquetteHolonomy3D V p) *
            someOuter G w p is V +
          ψ (plaquetteHolonomy3D V p) * someOuter G w p is V) V := by
        unfold someE
        congr 1
        funext V'
        exact add_mul _ _ _
    _ = someE G w p is φ V + someE G w p is ψ V :=
        listInt_add G (someLinks p is) (continuous_someIntegrand G hw p is hφ)
          (continuous_someIntegrand G hw p is hψ) V

/-- The integral over the links at a list of places of a finite combination. -/
theorem someE_sum {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q)) (p : Plaquette3D M)
    (is : List (Fin 4)) {ι : Type*} (s : Finset ι) (c : ι → ℝ) {φ : ι → G → ℝ}
    (hφ : ∀ i, Continuous (φ i)) (V : Link3D M → G) :
    someE G w p is (fun g ↦ ∑ i ∈ s, c i * φ i g) V =
      ∑ i ∈ s, c i * someE G w p is (φ i) V := by
  have hsum := listInt_sum G (someLinks p is) s
    (F := fun i V ↦ c i * (φ i (plaquetteHolonomy3D V p) * someOuter G w p is V))
    (fun i ↦ continuous_const.mul (continuous_someIntegrand G hw p is (hφ i))) V
  calc someE G w p is (fun g ↦ ∑ i ∈ s, c i * φ i g) V
      = listInt G (someLinks p is) (fun V ↦ ∑ i ∈ s,
          c i * (φ i (plaquetteHolonomy3D V p) * someOuter G w p is V)) V := by
        unfold someE
        congr 1
        funext V'
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    _ = ∑ i ∈ s, listInt G (someLinks p is)
          (fun V ↦ c i * (φ i (plaquetteHolonomy3D V p) * someOuter G w p is V)) V :=
        hsum
    _ = ∑ i ∈ s, c i * someE G w p is (φ i) V :=
        Finset.sum_congr rfl fun i _ ↦ listInt_const_mul G (someLinks p is) (c i) _ V

/-- The integral over the links at a list of places of the constant one is positive. -/
theorem someE_one_pos {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (is : List (Fin 4)) (V : Link3D M → G) :
    0 < someE G w p is (fun _ ↦ 1) V := by
  unfold someE
  refine listInt_pos G (someLinks p is)
    (continuous_someIntegrand G hw p is (φ := fun _ ↦ 1) continuous_const) (fun V' ↦ ?_) V
  have h := someOuter_pos G hpos p is V'
  simpa using h

/-- A function bounded by `ε` has an integral over the links at a list of places bounded by `ε`
times the integral of the constant one. -/
theorem abs_someE_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (p : Plaquette3D M) (is : List (Fin 4)) {φ : G → ℝ}
    (hφ : Continuous φ) {ε : ℝ} (h : ∀ g, |φ g| ≤ ε) (V : Link3D M → G) :
    |someE G w p is φ V| ≤ ε * someE G w p is (fun _ ↦ 1) V := by
  have hcW : Continuous fun V' : Link3D M → G ↦
      (fun _ : G ↦ (1 : ℝ)) (plaquetteHolonomy3D V' p) * someOuter G w p is V' :=
    continuous_someIntegrand G hw p is (φ := fun _ ↦ 1) continuous_const
  unfold someE
  refine abs_listInt_le G (someLinks p is) (continuous_someIntegrand G hw p is hφ) hcW
    (fun V' ↦ ?_) V
  have hO := (someOuter_pos G hpos p is V').le
  simp only [abs_mul, one_mul]
  rw [abs_of_nonneg hO]
  exact mul_le_mul_of_nonneg_right (h _) hO

/-- **A function whose mean over a list of links, the others given, lies within `ω` of `c`,
against a function free of those links.** -/
theorem abs_integral_sub_mul_free_le {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) {X Φ : (Link3D M → G) → ℝ}
    (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ l, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V)
    {c ω : ℝ} (h : ∀ V, |condList G w l X V - c| ≤ ω) :
    |∫ V, (X V - c) * Φ V * spatW G w V ∂(sliceHaar3D G M)| ≤
      ω * ∫ V, |Φ V| * spatW G w V ∂(sliceHaar3D G M) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have hW0 : ∀ V : Link3D M → G, 0 ≤ spatW G w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hC := continuous_condList G hw hpos l hX
  have htower := integral_condList G hw hpos l hX hΦc hΦ
  have ea : ∀ Y : (Link3D M → G) → ℝ, Continuous Y →
      ∫ V, (Y V - c) * Φ V * spatW G w V ∂(sliceHaar3D G M) =
        ∫ V, Y V * Φ V * spatW G w V ∂(sliceHaar3D G M) -
          c * ∫ V, Φ V * spatW G w V ∂(sliceHaar3D G M) := by
    intro Y hY
    have i1 : Integrable (fun V : Link3D M → G ↦ Y V * Φ V * spatW G w V)
        (sliceHaar3D G M) :=
      ((hY.mul hΦc).mul hW).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun V : Link3D M → G ↦ c * (Φ V * spatW G w V))
        (sliceHaar3D G M) :=
      (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul, ← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (Y V - c) * Φ V * spatW G w V =
      Y V * Φ V * spatW G w V - c * (Φ V * spatW G w V)
    ring
  have e1 : ∫ V, (X V - c) * Φ V * spatW G w V ∂(sliceHaar3D G M) =
      ∫ V, (condList G w l X V - c) * Φ V * spatW G w V ∂(sliceHaar3D G M) := by
    rw [ea _ hX, ea _ hC, htower]
  have hbound : ∀ V : Link3D M → G,
      |(condList G w l X V - c) * Φ V * spatW G w V| ≤ ω * (|Φ V| * spatW G w V) := by
    intro V
    rw [abs_mul, abs_mul, abs_of_nonneg (hW0 V), mul_assoc]
    exact mul_le_mul_of_nonneg_right (h V) (mul_nonneg (abs_nonneg _) (hW0 V))
  have i3 : Integrable (fun V : Link3D M → G ↦
      |(condList G w l X V - c) * Φ V * spatW G w V|) (sliceHaar3D G M) :=
    ((((hC.sub continuous_const).mul hΦc).mul hW).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i4 : Integrable (fun V : Link3D M → G ↦ ω * (|Φ V| * spatW G w V))
      (sliceHaar3D G M) :=
    (continuous_const.mul (hΦc.abs.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [e1]
  calc |∫ V, (condList G w l X V - c) * Φ V * spatW G w V ∂(sliceHaar3D G M)|
      ≤ ∫ V, |(condList G w l X V - c) * Φ V * spatW G w V| ∂(sliceHaar3D G M) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ V, ω * (|Φ V| * spatW G w V) ∂(sliceHaar3D G M) := integral_mono i3 i4 hbound
    _ = ω * ∫ V, |Φ V| * spatW G w V ∂(sliceHaar3D G M) := integral_const_mul _ _

/-- **A function whose mean over a list of links, the others given, lies in `[lo, hi]`, against
a non-negative function free of those links.** -/
theorem integral_mul_free_mem_Icc {w : Plane4 → G → ℝ} (hw : ∀ q, Continuous (w q))
    (hpos : ∀ q g, 0 < w q g) (l : List (Link3D M)) {X Φ : (Link3D M → G) → ℝ}
    (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ l, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V)
    (hΦ0 : ∀ V, 0 ≤ Φ V) {lo hi : ℝ}
    (h : ∀ V, lo ≤ condList G w l X V ∧ condList G w l X V ≤ hi) :
    lo * ∫ V, Φ V * spatW G w V ∂(sliceHaar3D G M) ≤
        ∫ V, X V * Φ V * spatW G w V ∂(sliceHaar3D G M) ∧
      ∫ V, X V * Φ V * spatW G w V ∂(sliceHaar3D G M) ≤
        hi * ∫ V, Φ V * spatW G w V ∂(sliceHaar3D G M) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have hW0 : ∀ V : Link3D M → G, 0 ≤ spatW G w V := fun V ↦ by
    unfold spatW
    exact Finset.prod_nonneg fun q _ ↦ (hpos _ _).le
  have hC := continuous_condList G hw hpos l hX
  have iC : Integrable (fun V : Link3D M → G ↦ condList G w l X V * Φ V * spatW G w V)
      (sliceHaar3D G M) :=
    ((hC.mul hΦc).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ic : ∀ c : ℝ, Integrable (fun V : Link3D M → G ↦ c * (Φ V * spatW G w V))
      (sliceHaar3D G M) := fun c ↦
    (continuous_const.mul (hΦc.mul hW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ V : Link3D M → G, 0 ≤ Φ V * spatW G w V := fun V ↦
    mul_nonneg (hΦ0 V) (hW0 V)
  have hlo : ∀ V : Link3D M → G, lo * (Φ V * spatW G w V) ≤
      condList G w l X V * Φ V * spatW G w V := fun V ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (h V).1 (h0 V)
  have hhi : ∀ V : Link3D M → G, condList G w l X V * Φ V * spatW G w V ≤
      hi * (Φ V * spatW G w V) := fun V ↦ by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (h V).2 (h0 V)
  rw [integral_condList G hw hpos l hX hΦc hΦ, ← integral_const_mul lo,
    ← integral_const_mul hi]
  exact ⟨integral_mono (ic lo) iC hlo, integral_mono iC (ic hi) hhi⟩

end SomeLinks

/-! ## Section 4. The chain rule at a list of places, for SU(2) -/

section Chain

/-- The four values with those at the places of a list replaced. -/
def subst4 {H : Type*} (is : List (Fin 4)) (s x : Fin 4 → H) (i : Fin 4) : H :=
  if i ∈ is then s i else x i

theorem subst4_nil {H : Type*} (s x : Fin 4 → H) : subst4 [] s x = x := by
  funext i
  simp [subst4]

theorem subst4_update_of_not_mem {H : Type*} {is : List (Fin 4)} {i : Fin 4} (hi : i ∉ is)
    (s x : Fin 4 → H) (y : H) :
    subst4 is s (Function.update x i y) = Function.update (subst4 is s x) i y := by
  funext j
  by_cases hj : j = i
  · rw [hj, Function.update_self]
    unfold subst4
    rw [ite_eq_right hi, Function.update_self]
  · rw [Function.update_of_ne hj]
    unfold subst4
    rw [Function.update_of_ne hj]

theorem subst4_cons {H : Type*} (i : Fin 4) (is : List (Fin 4)) (s x : Fin 4 → H) (y : H) :
    subst4 (i :: is) (Function.update s i y) x = Function.update (subst4 is s x) i y := by
  funext j
  by_cases hj : j = i
  · rw [hj, Function.update_self]
    unfold subst4
    rw [ite_eq_left (List.mem_cons.mpr (Or.inl rfl)), Function.update_self]
  · rw [Function.update_of_ne hj]
    unfold subst4
    rw [Function.update_of_ne hj]
    by_cases hm : j ∈ is
    · rw [ite_eq_left hm, ite_eq_left (List.mem_cons_of_mem i hm)]
    · rw [ite_eq_right hm, ite_eq_right fun h ↦ (List.mem_cons.mp h).elim hj hm]

theorem word4_update0 {H : Type*} [Group H] (x : Fin 4 → H) (y : H) :
    word4 (Function.update x 0 y) = 1 * y * (x 1 * (x 2)⁻¹ * (x 3)⁻¹) := by
  have e1 : Function.update x 0 y 1 = x 1 := Function.update_of_ne (by decide) y x
  have e2 : Function.update x 0 y 2 = x 2 := Function.update_of_ne (by decide) y x
  have e3 : Function.update x 0 y 3 = x 3 := Function.update_of_ne (by decide) y x
  unfold word4
  rw [Function.update_self, e1, e2, e3, one_mul]
  simp only [mul_assoc]

theorem word4_update1 {H : Type*} [Group H] (x : Fin 4 → H) (y : H) :
    word4 (Function.update x 1 y) = x 0 * y * ((x 2)⁻¹ * (x 3)⁻¹) := by
  have e0 : Function.update x 1 y 0 = x 0 := Function.update_of_ne (by decide) y x
  have e2 : Function.update x 1 y 2 = x 2 := Function.update_of_ne (by decide) y x
  have e3 : Function.update x 1 y 3 = x 3 := Function.update_of_ne (by decide) y x
  unfold word4
  rw [Function.update_self, e0, e2, e3, mul_assoc (x 0 * y)]

theorem word4_update2 {H : Type*} [Group H] (x : Fin 4 → H) (y : H) :
    word4 (Function.update x 2 y) = x 0 * x 1 * y⁻¹ * (x 3)⁻¹ := by
  have e0 : Function.update x 2 y 0 = x 0 := Function.update_of_ne (by decide) y x
  have e1 : Function.update x 2 y 1 = x 1 := Function.update_of_ne (by decide) y x
  have e3 : Function.update x 2 y 3 = x 3 := Function.update_of_ne (by decide) y x
  unfold word4
  rw [Function.update_self, e0, e1, e3]

theorem word4_update3 {H : Type*} [Group H] (x : Fin 4 → H) (y : H) :
    word4 (Function.update x 3 y) = x 0 * x 1 * (x 2)⁻¹ * y⁻¹ * 1 := by
  have e0 : Function.update x 3 y 0 = x 0 := Function.update_of_ne (by decide) y x
  have e1 : Function.update x 3 y 1 = x 1 := Function.update_of_ne (by decide) y x
  have e2 : Function.update x 3 y 2 = x 2 := Function.update_of_ne (by decide) y x
  unfold word4
  rw [Function.update_self, e0, e1, e2, mul_one]

/-- **A tilted link of a square against the character of a spin**: under the tilt
`exp (κ χ(y S))` the link at the place `i` of the word is replaced by `S⁻¹`. -/
theorem word4_tilted (m : ℕ) (κ : ℝ) (S : SU2Group) (x : Fin 4 → SU2Group) (i : Fin 4) :
    ∫ y, Real.exp (κ * χ (y * S)) * spinChar m (word4 (Function.update x i y))
        ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (word4 (Function.update x i S⁻¹)) := by
  have h0 : ∫ y, Real.exp (κ * χ (y * S)) * spinChar m (word4 (Function.update x 0 y))
        ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (word4 (Function.update x 0 S⁻¹)) := by
    simp only [word4_update0]
    exact spinChar_tilted m κ S 1 (x 1 * (x 2)⁻¹ * (x 3)⁻¹)
  have h1 : ∫ y, Real.exp (κ * χ (y * S)) * spinChar m (word4 (Function.update x 1 y))
        ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (word4 (Function.update x 1 S⁻¹)) := by
    simp only [word4_update1]
    exact spinChar_tilted m κ S (x 0) ((x 2)⁻¹ * (x 3)⁻¹)
  have h2 : ∫ y, Real.exp (κ * χ (y * S)) * spinChar m (word4 (Function.update x 2 y))
        ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (word4 (Function.update x 2 S⁻¹)) := by
    simp only [word4_update2, inv_inv]
    exact spinChar_tilted_inv m κ S (x 0 * x 1) (x 3)⁻¹
  have h3 : ∫ y, Real.exp (κ * χ (y * S)) * spinChar m (word4 (Function.update x 3 y))
        ∂(probHaar SU2Group) =
      spinLevel m κ * tiltZ χ κ * spinChar m (word4 (Function.update x 3 S⁻¹)) := by
    simp only [word4_update3, inv_inv]
    exact spinChar_tilted_inv m κ S (x 0 * x 1 * (x 2)⁻¹) 1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **The chain rule at a list of different places of a square of SU(2).** There are tilts
`0 ≤ κ_i ≤ 3 β` and members `s_i`, the same for every spin and for every value of the four links
of `p`, with the integral over the links at the places of the list of the character of the spin
`m / 2` at the holonomy of `p`, against the outer factors of those links, equal to the product
of their levels and totals times the character at the word of `p` with the links of the list
replaced by the members. -/
theorem su2_some_chain (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette3D M) (V : Link3D M → SU2Group) :
    ∀ is : List (Fin 4), is.Nodup →
      ∃ (κ : Fin 4 → ℝ) (s : Fin 4 → SU2Group), (∀ i, 0 ≤ κ i ∧ κ i ≤ 3 * β) ∧
        ∀ (m : ℕ) (x : Fin 4 → SU2Group),
          listInt SU2Group (someLinks p is)
              (fun V ↦ spinChar m (plaquetteHolonomy3D V p) *
                someOuter SU2Group (wilsonP χ β) p is V) (tupField p V x) =
            (∏ i ∈ is.toFinset, spinLevel m (κ i) * tiltZ χ (κ i)) *
              spinChar m (word4 (subst4 is s x)) := by
  intro is
  induction is with
  | nil =>
      intro _
      refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨le_rfl, mul_nonneg (by norm_num) hβ⟩, fun m x ↦ ?_⟩
      change spinChar m (plaquetteHolonomy3D (tupField p V x) p) *
        someOuter SU2Group (wilsonP χ β) p [] (tupField p V x) = _
      rw [hol_tupField hM, subst4_nil]
      simp [someOuter]
  | cons i is ih =>
      intro hnd
      obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨κ', s', hκ', hch⟩ := ih hnd'
      obtain ⟨r, u, hr0, hr3, hru⟩ := su2_exists_outer_tilt hM β p i V
      have hnot : i ∉ is.toFinset := fun h ↦ hi (List.mem_toFinset.mp h)
      refine ⟨Function.update κ' i (β * r), Function.update s' i u⁻¹, fun j ↦ ?_,
        fun m x ↦ ?_⟩
      · by_cases hj : j = i
        · rw [hj, Function.update_self]
          exact ⟨mul_nonneg hβ hr0, by linarith [mul_le_mul_of_nonneg_left hr3 hβ]⟩
        · rw [Function.update_of_ne hj]
          exact hκ' j
      · have hfree : ∀ e ∈ someLinks p is, ∀ (V' : Link3D M → SU2Group) (y : SU2Group),
            outerW (wilsonP χ β) p i (Function.update V' e y) =
              outerW (wilsonP χ β) p i V' := by
          intro e he V' y
          obtain ⟨j, hj, rfl⟩ := mem_someLinks.mp he
          exact outerW_update_of_ne hM3 _ p (fun h : j = i ↦ hi (h ▸ hj)) V' y
        have hF : (fun V' : Link3D M → SU2Group ↦ spinChar m (plaquetteHolonomy3D V' p) *
              someOuter SU2Group (wilsonP χ β) p (i :: is) V') =
            fun V' ↦ outerW (wilsonP χ β) p i V' *
              (spinChar m (plaquetteHolonomy3D V' p) *
                someOuter SU2Group (wilsonP χ β) p is V') := by
          funext V'
          unfold someOuter
          rw [List.toFinset_cons, Finset.prod_insert hnot]
          ring
        have hstep : ∀ y : SU2Group,
            listInt SU2Group (someLinks p is)
                (fun V' ↦ spinChar m (plaquetteHolonomy3D V' p) *
                  someOuter SU2Group (wilsonP χ β) p (i :: is) V')
                (Function.update (tupField p V x) (plaqLinks3D p i) y) =
              (∏ j ∈ is.toFinset, spinLevel m (κ' j) * tiltZ χ (κ' j)) *
                (Real.exp (β * r * χ (y * u)) *
                  spinChar m (word4 (Function.update (subst4 is s' x) i y))) := by
          intro y
          rw [hF, update_tupField hM,
            listInt_mul_of_free SU2Group (someLinks p is)
              (c := outerW (wilsonP χ β) p i) hfree,
            outerW_tupField hM hM3, Function.update_self, hru y, hch m,
            subst4_update_of_not_mem hi]
          ring
        change ∫ y, listInt SU2Group (someLinks p is)
            (fun V' ↦ spinChar m (plaquetteHolonomy3D V' p) *
              someOuter SU2Group (wilsonP χ β) p (i :: is) V')
            (Function.update (tupField p V x) (plaqLinks3D p i) y) ∂(probHaar SU2Group) = _
        simp only [hstep]
        rw [integral_const_mul, word4_tilted m (β * r) u (subst4 is s' x) i, subst4_cons,
          List.toFinset_cons, Finset.prod_insert hnot, Function.update_self]
        have hprod : ∏ j ∈ is.toFinset, spinLevel m (Function.update κ' i (β * r) j) *
              tiltZ χ (Function.update κ' i (β * r) j) =
            ∏ j ∈ is.toFinset, spinLevel m (κ' j) * tiltZ χ (κ' j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (fun h : j = i ↦ hnot (h ▸ hj))]
        rw [hprod]
        ring

/-- **The chain rule at some links of a square of SU(2) on the slice.** On a slice of even
sides at least three at Wilson's weight, for every square `p`, every field and every list `is`
of different places: there are tilts `0 ≤ κ_i ≤ 3 β` and a member `v`, the same for every spin,
with the integral over the links at those places of the character of the spin `m / 2` at the
holonomy of `p`, against their outer factors, equal to the product of their levels and totals
times the character at `v`. -/
theorem su2_someE_spinChar (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette3D M) (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup) :
    ∃ (κ : Fin 4 → ℝ) (v : SU2Group), (∀ i, 0 ≤ κ i ∧ κ i ≤ 3 * β) ∧
      ∀ m : ℕ, someE SU2Group (wilsonP χ β) p is (spinChar m) V =
        (∏ i ∈ is.toFinset, spinLevel m (κ i) * tiltZ χ (κ i)) * spinChar m v := by
  obtain ⟨κ, s, hκ, hch⟩ := su2_some_chain hM hM3 hβ p V is hnd
  refine ⟨κ, word4 (subst4 is s (tupOf p V)), hκ, fun m ↦ ?_⟩
  have h := hch m (tupOf p V)
  rw [tupField_tupOf hM] at h
  exact h

/-- **The integral over some links of a square of `χ^k exp (β χ)`** against their outer factors
is a positive number `Z` times a finite sum over the spins and a remainder: with `t m` the mean
of the character of the spin `m / 2`, `t 0 = 1`, `|t m|` at most `m + 1` times the power
`is.length` of any bound of the level of that spin on `[0, 3 β]`, and the remainder at most
`2^k` times the Taylor remainder of order `K`. -/
theorem su2_someE_pow_exp (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette3D M) (V : Link3D M → SU2Group) {is : List (Fin 4)} (hnd : is.Nodup)
    {K : ℕ} (hK : 2 * β ≤ ((K : ℝ) + 1) / 2) :
    ∃ (t : ℕ → ℝ) (Z : ℝ), 0 < Z ∧ t 0 = 1 ∧
      (∀ (m : ℕ) (ρ : ℝ), (∀ κ : ℝ, 0 ≤ κ → κ ≤ 3 * β → |spinLevel m κ| ≤ ρ) →
        |t m| ≤ ((m : ℝ) + 1) * ρ ^ is.length) ∧
      ∀ k : ℕ, ∃ e : ℝ, |e| ≤ 2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) ∧
        ∀ N : ℕ, K + k ≤ N →
          someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * Real.exp (β * χ g)) V =
            Z * (∑ m ∈ Finset.range N, shiftPoly K k m β * t m + e) := by
  have hχc : Continuous (χ) := continuous_charPlaq SU2Group su2FundRep
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  obtain ⟨κ, v, hκ, hchain⟩ := su2_someE_spinChar hM hM3 hβ p V hnd
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∏ i ∈ is.toFinset, tiltZ χ (κ i) := ⟨_, rfl⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact Finset.prod_pos fun i _ ↦ tiltZ_pos hχc (κ i)
  have hsq : ∀ m, someE SU2Group (wilsonP χ β) p is (spinChar m) V =
      Z * ((∏ i ∈ is.toFinset, spinLevel m (κ i)) * spinChar m v) := by
    intro m
    rw [hchain m, Finset.prod_mul_distrib, ← hZdef]
    ring
  have hone : someE SU2Group (wilsonP χ β) p is (fun _ ↦ 1) V = Z := by
    have h := hsq 0
    have e0 : spinChar 0 = fun _ : SU2Group ↦ (1 : ℝ) := funext spinChar_zero
    rw [e0] at h
    rw [h]
    simp [spinLevel_zero]
  refine ⟨fun m ↦ (∏ i ∈ is.toFinset, spinLevel m (κ i)) * spinChar m v, Z, hZ, ?_, ?_, ?_⟩
  · simp [spinLevel_zero, spinChar_zero]
  · intro m ρ hρ
    have h1 : |(∏ i ∈ is.toFinset, spinLevel m (κ i)) * spinChar m v| =
        (∏ i ∈ is.toFinset, |spinLevel m (κ i)|) * |spinChar m v| := by
      rw [abs_mul, Finset.abs_prod]
    have h2 : ∏ i ∈ is.toFinset, |spinLevel m (κ i)| ≤ ρ ^ is.length := by
      calc ∏ i ∈ is.toFinset, |spinLevel m (κ i)| ≤ ∏ _i ∈ is.toFinset, ρ :=
            Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
              (fun i _ ↦ hρ (κ i) (hκ i).1 (hκ i).2)
        _ = ρ ^ is.length := by
            rw [Finset.prod_const, List.toFinset_card_of_nodup hnd]
    have h0 : 0 ≤ ∏ i ∈ is.toFinset, |spinLevel m (κ i)| :=
      Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    calc |(∏ i ∈ is.toFinset, spinLevel m (κ i)) * spinChar m v|
        = (∏ i ∈ is.toFinset, |spinLevel m (κ i)|) * |spinChar m v| := h1
      _ ≤ ρ ^ is.length * ((m : ℝ) + 1) :=
          mul_le_mul h2 (abs_spinChar_le m v) (abs_nonneg _) (h0.trans h2)
      _ = ((m : ℝ) + 1) * ρ ^ is.length := mul_comm _ _
  · intro k
    have hRc : Continuous fun g : SU2Group ↦ χ g ^ k * (Real.exp (β * χ g) -
        ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) :=
      (hχc.pow k).mul ((Real.continuous_exp.comp (continuous_const.mul hχc)).sub
        (continuous_finsetSum _ fun n _ ↦ ((continuous_const.mul hχc).pow n).div_const _))
    have hRb : ∀ g : SU2Group, |χ g ^ k * (Real.exp (β * χ g) -
        ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))| ≤
        2 ^ k * (2 * (2 * β) ^ K / (K.factorial : ℝ)) := by
      intro g
      have h2 := su2_abs_charPlaq_le_two g
      have hab : |β * χ g| ≤ 2 * β := by
        rw [abs_mul, abs_of_nonneg hβ]
        calc β * |χ g| ≤ β * 2 := mul_le_mul_of_nonneg_left h2 hβ
          _ = 2 * β := by ring
      have h1 := abs_exp_sub_taylor_le (x := β * χ g) (K := K) (hab.trans hK)
      have h3 : 2 * |β * χ g| ^ K / (K.factorial : ℝ) ≤
          2 * (2 * β) ^ K / (K.factorial : ℝ) :=
        div_factorial_le (by linarith [pow_le_pow_left₀ (abs_nonneg (β * χ g)) hab K]) K
      rw [abs_mul, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h2 k) (h1.trans h3) (abs_nonneg _)
        (by positivity)
    have hR := abs_someE_le SU2Group hw hpos p is hRc hRb V
    rw [hone] at hR
    refine ⟨someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
      ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V / Z, ?_, fun N hN ↦ ?_⟩
    · rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
      exact hR
    · have hsum := someE_sum SU2Group hw p is (Finset.range N) (fun m ↦ shiftPoly K k m β)
        (φ := spinChar) continuous_spinChar V
      have hfun : (fun g : SU2Group ↦ χ g ^ k * Real.exp (β * χ g)) =
          fun g ↦ (∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g) +
            χ g ^ k * (Real.exp (β * χ g) -
              ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ)) := by
        funext g
        rw [← pow_mul_taylor_eq K k N hN β g]
        ring
      have hPcont : Continuous fun g : SU2Group ↦
          ∑ m ∈ Finset.range N, shiftPoly K k m β * spinChar m g :=
        continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_spinChar m)
      have hcancel : Z * (someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k *
          (Real.exp (β * χ g) - ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V /
          Z) = someE SU2Group (wilsonP χ β) p is (fun g ↦ χ g ^ k * (Real.exp (β * χ g) -
            ∑ n ∈ Finset.range K, (β * χ g) ^ n / (n.factorial : ℝ))) V := by
        have hZne : Z ≠ 0 := hZ.ne'
        field_simp
      rw [hfun, someE_add SU2Group hw p is hPcont hRc V, hsum, mul_add, hcancel,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hsq m]
      ring

end Chain

end

end Aperanton.SomeLinksOfASquare4D
