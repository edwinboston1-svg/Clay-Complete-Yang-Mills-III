/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.NoOtherSquareHoldsTwoLinksOfASquareOfTheSlice4D

/-!
# The mean over the four links of a square of the slice, the links off it given

## What it binds
`sliceHaar3D`, `plaquetteHolonomy3D` of `Aperanton.LatticeGaugeModel4D`; `spatW` of
`Aperanton.BondMoveDecimation4D`; `starSet`, `restSet`, `restW` of root 1978;
`not_mem_starSet_of_ne` of root 1992.

## The statement it supplies
The frame of Lemma S (`hand_20261210b/d2_1221/PROOF.md`, section 4): the mean of a function
over the links of a list under the law of the slice, the other links given, with the rule
that an integral against the weight of the slice may take this mean first; and, for the four
links of a square `p` on a slice of even sides at least three, the product form of the weight:
the factor of the squares that hold no link of `p`, the weight of `p`, and one factor for each
link of `p`, the product of the weights of the three other squares around it. The mean of a
function of the holonomy of `p` is then a ratio of two integrals over the four links against
the four outer factors. The line works toward the hypothesis `h` of
`su2_first_rung_from_tenth_of_centred` (root 1976).

## What it proves
* `integral_slice_resample_real`, `listInt`, `continuous_listInt`, `integral_listInt`,
  `listInt_update_of_mem`, `listInt_mul_of_free`, `listInt_const_mul`, `listInt_add`,
  `listInt_sum`, `listInt_mono`, `abs_listInt_le`, `listInt_pos`: the integral over the links
  of a list, one after the other.
* `condList`, `condList_update_of_mem`, `continuous_condList`, `integral_condList`: the mean
  over the links of a list, the other links given, and the rule of the first mean.
* `sqLinks`, `mem_sqLinks`, `sqSet`, `mem_sqSet`, `plaqLinks3D_ne`, `sqField`,
  `sqField_link0` to `sqField_link3`, `sqField_of_forall_ne`, `sqField_eq_update_of`,
  `plaquetteHolonomy3D_sqField`: the four links of a square and the field with them replaced.
* `outerSet`, `mem_outerSet`, `outerW`, `prod_eq_rest_mul_square_mul_outer`, `outerW_congr`,
  `outerW_sqField0` to `outerW_sqField3`, `spatW_eq_square_form`: the product form of the
  weight at a square.
* `sqE`, `listInt_sq_weight`, `condList_sq_eq`, `sqE_eq_iterated`: the mean of a function of
  the holonomy of the square as a ratio of integrals over its four links.

## From which hypotheses
The weights of the planes are continuous and positive where a mean is taken; the sides of the
slice are even and at least three in the statements on a square.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SquareOfTheSlice4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (measurable_update_prod map_update_prod)
open Aperanton.TwoLinksOfASquare4D

noncomputable section

/-! ## Section 1. The integral over a list of links -/

section Lists

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [T2Space G] in
/-- One link of the slice is integrated first (real functions). -/
theorem integral_slice_resample_real (e : Link3D M) {F : (Link3D M → G) → ℝ}
    (hF : Continuous F) :
    ∫ V, F V ∂(sliceHaar3D G M) =
      ∫ V, ∫ x, F (Function.update V e x) ∂(probHaar G) ∂(sliceHaar3D G M) := by
  unfold sliceHaar3D
  have hmeas := measurable_update_prod (ι := Link3D M) (E := G) e
  have hmap := map_update_prod (ι := Link3D M) (probHaar G) e
  have hcont : Continuous fun q : (Link3D M → G) × G ↦ F (Function.update q.1 e q.2) :=
    hF.comp (continuous_update_pair G e)
  have hint : Integrable (fun q : (Link3D M → G) × G ↦ F (Function.update q.1 e q.2))
      ((Measure.pi fun _ : Link3D M ↦ probHaar G).prod (probHaar G)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ V, F V ∂(Measure.pi fun _ : Link3D M ↦ probHaar G)
      = ∫ V, F V ∂(Measure.map (fun q : (Link3D M → G) × G ↦ Function.update q.1 e q.2)
          ((Measure.pi fun _ : Link3D M ↦ probHaar G).prod (probHaar G))) := by rw [hmap]
    _ = ∫ q, F (Function.update q.1 e q.2)
          ∂((Measure.pi fun _ : Link3D M ↦ probHaar G).prod (probHaar G)) :=
        integral_map hmeas.aemeasurable hF.aestronglyMeasurable
    _ = ∫ V, ∫ x, F (Function.update V e x) ∂(probHaar G)
          ∂(Measure.pi fun _ : Link3D M ↦ probHaar G) :=
        integral_prod _ hint

/-- The integral over the links of a list, one after the other; the first link of the list is
the outermost integral. -/
def listInt : List (Link3D M) → ((Link3D M → G) → ℝ) → (Link3D M → G) → ℝ
  | [], F, V => F V
  | e :: l, F, V => ∫ x, listInt l F (Function.update V e x) ∂(probHaar G)

theorem continuous_listInt (l : List (Link3D M)) {F : (Link3D M → G) → ℝ}
    (hF : Continuous F) : Continuous (listInt G l F) := by
  induction l with
  | nil => exact hF
  | cons e l ih =>
      change Continuous fun V : Link3D M → G ↦
        ∫ x, listInt G l F (Function.update V e x) ∂(probHaar G)
      exact continuous_integral_compact (probHaar G)
        (fun (V : Link3D M → G) (x : G) ↦ listInt G l F (Function.update V e x))
        (ih.comp (continuous_update_pair G e))

/-- **The links of a list may be integrated first.** -/
theorem integral_listInt (l : List (Link3D M)) {F : (Link3D M → G) → ℝ} (hF : Continuous F) :
    ∫ V, listInt G l F V ∂(sliceHaar3D G M) = ∫ V, F V ∂(sliceHaar3D G M) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
      rw [← ih]
      exact (integral_slice_resample_real G e (continuous_listInt G l hF)).symm

omit [T2Space G] [SecondCountableTopology G] [∀ a, NeZero (M a)] in
/-- The integral over the links of a list does not see the links of the list. -/
theorem listInt_update_of_mem (l : List (Link3D M)) (F : (Link3D M → G) → ℝ) {e : Link3D M}
    (he : e ∈ l) (V : Link3D M → G) (g : G) :
    listInt G l F (Function.update V e g) = listInt G l F V := by
  induction l generalizing V with
  | nil => cases he
  | cons e' l ih =>
      change ∫ x, listInt G l F (Function.update (Function.update V e g) e' x) ∂(probHaar G) =
        ∫ x, listInt G l F (Function.update V e' x) ∂(probHaar G)
      by_cases h : e = e'
      · subst h
        simp only [Function.update_idem]
      · have hmem : e ∈ l := by
          rcases List.mem_cons.mp he with h' | h'
          · exact absurd h' h
          · exact h'
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change listInt G l F (Function.update (Function.update V e g) e' x) =
          listInt G l F (Function.update V e' x)
        rw [Function.update_comm h g x V]
        exact ih hmem (Function.update V e' x)

omit [T2Space G] [SecondCountableTopology G] [∀ a, NeZero (M a)] in
/-- A factor that does not depend on the links of the list leaves the integral. -/
theorem listInt_mul_of_free (l : List (Link3D M)) {c : (Link3D M → G) → ℝ}
    (hc : ∀ e ∈ l, ∀ (V : Link3D M → G) (x : G), c (Function.update V e x) = c V)
    (F : (Link3D M → G) → ℝ) (V : Link3D M → G) :
    listInt G l (fun V ↦ c V * F V) V = c V * listInt G l F V := by
  induction l generalizing V with
  | nil => rfl
  | cons e l ih =>
      have ih' := ih fun e' he' ↦ hc e' (List.mem_cons.mpr (Or.inr he'))
      have hce := hc e (List.mem_cons.mpr (Or.inl rfl))
      change ∫ x, listInt G l (fun V ↦ c V * F V) (Function.update V e x) ∂(probHaar G) =
        c V * ∫ x, listInt G l F (Function.update V e x) ∂(probHaar G)
      simp only [ih', hce]
      rw [integral_const_mul]

omit [T2Space G] [SecondCountableTopology G] [∀ a, NeZero (M a)] in
theorem listInt_const_mul (l : List (Link3D M)) (c : ℝ) (F : (Link3D M → G) → ℝ)
    (V : Link3D M → G) : listInt G l (fun V ↦ c * F V) V = c * listInt G l F V :=
  listInt_mul_of_free G l (c := fun _ ↦ c) (fun _ _ _ _ ↦ rfl) F V

theorem listInt_add (l : List (Link3D M)) {F F' : (Link3D M → G) → ℝ} (hF : Continuous F)
    (hF' : Continuous F') (V : Link3D M → G) :
    listInt G l (fun V ↦ F V + F' V) V = listInt G l F V + listInt G l F' V := by
  induction l generalizing V with
  | nil => rfl
  | cons e l ih =>
      change ∫ x, listInt G l (fun V ↦ F V + F' V) (Function.update V e x) ∂(probHaar G) =
        ∫ x, listInt G l F (Function.update V e x) ∂(probHaar G) +
          ∫ x, listInt G l F' (Function.update V e x) ∂(probHaar G)
      simp only [ih]
      have hu : Continuous fun x : G ↦ Function.update V e x :=
        (continuous_update_pair G e).comp (continuous_const.prodMk continuous_id)
      exact integral_add
        (((continuous_listInt G l hF).comp hu).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_listInt G l hF').comp hu).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))

theorem listInt_sum (l : List (Link3D M)) {ι : Type*} (s : Finset ι)
    {F : ι → (Link3D M → G) → ℝ} (hF : ∀ i, Continuous (F i)) (V : Link3D M → G) :
    listInt G l (fun V ↦ ∑ i ∈ s, F i V) V = ∑ i ∈ s, listInt G l (F i) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h := listInt_const_mul G l 0 (fun _ ↦ (0 : ℝ)) V
      simpa using h
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [listInt_add G l (hF a) (continuous_finsetSum _ fun i _ ↦ hF i), ih]

theorem listInt_mono (l : List (Link3D M)) {F F' : (Link3D M → G) → ℝ} (hF : Continuous F)
    (hF' : Continuous F') (h : ∀ V, F V ≤ F' V) (V : Link3D M → G) :
    listInt G l F V ≤ listInt G l F' V := by
  induction l generalizing V with
  | nil => exact h V
  | cons e l ih =>
      change ∫ x, listInt G l F (Function.update V e x) ∂(probHaar G) ≤
        ∫ x, listInt G l F' (Function.update V e x) ∂(probHaar G)
      have hu : Continuous fun x : G ↦ Function.update V e x :=
        (continuous_update_pair G e).comp (continuous_const.prodMk continuous_id)
      exact integral_mono
        (((continuous_listInt G l hF).comp hu).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (((continuous_listInt G l hF').comp hu).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun x ↦ ih (Function.update V e x)

/-- A function bounded by `ε` times a weight has an integral bounded by `ε` times the integral
of the weight. -/
theorem abs_listInt_le (l : List (Link3D M)) {F W : (Link3D M → G) → ℝ} (hF : Continuous F)
    (hW : Continuous W) {ε : ℝ} (h : ∀ V, |F V| ≤ ε * W V) (V : Link3D M → G) :
    |listInt G l F V| ≤ ε * listInt G l W V := by
  have hc1 : Continuous fun V : Link3D M → G ↦ ε * W V := continuous_const.mul hW
  have hc2 : Continuous fun V : Link3D M → G ↦ -ε * W V := continuous_const.mul hW
  have h1 : listInt G l F V ≤ listInt G l (fun V ↦ ε * W V) V :=
    listInt_mono G l hF hc1 (fun V ↦ (le_abs_self _).trans (h V)) V
  have h2 : listInt G l (fun V ↦ -ε * W V) V ≤ listInt G l F V :=
    listInt_mono G l hc2 hF (fun V ↦ by
      have h3 := (abs_le.mp (h V)).1
      change -ε * W V ≤ F V
      linarith) V
  rw [listInt_const_mul] at h1 h2
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem listInt_pos (l : List (Link3D M)) {F : (Link3D M → G) → ℝ} (hF : Continuous F)
    (hpos : ∀ V, 0 < F V) (V : Link3D M → G) : 0 < listInt G l F V := by
  induction l generalizing V with
  | nil => exact hpos V
  | cons e l ih =>
      change 0 < ∫ x, listInt G l F (Function.update V e x) ∂(probHaar G)
      have hc : Continuous fun x : G ↦ listInt G l F (Function.update V e x) :=
        (continuous_listInt G l hF).comp
          ((continuous_update_pair G e).comp (continuous_const.prodMk continuous_id))
      refine (integral_pos_iff_support_of_nonneg (fun x ↦ (ih (Function.update V e x)).le)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
      have hsupp : Function.support (fun x : G ↦ listInt G l F (Function.update V e x)) =
          Set.univ :=
        Set.eq_univ_of_forall fun x ↦ (ih (Function.update V e x)).ne'
      rw [hsupp, measure_univ]
      exact one_pos

/-- The mean of `X` over the links of a list under the weight of the slice, the other links
given. -/
def condList (w : Plane4 → G → ℝ) (l : List (Link3D M)) (X : (Link3D M → G) → ℝ)
    (V : Link3D M → G) : ℝ :=
  listInt G l (fun V ↦ X V * spatW G w V) V / listInt G l (fun V ↦ spatW G w V) V

omit [T2Space G] [SecondCountableTopology G] in
theorem condList_update_of_mem (w : Plane4 → G → ℝ) (l : List (Link3D M))
    (X : (Link3D M → G) → ℝ) {e : Link3D M} (he : e ∈ l) (V : Link3D M → G) (g : G) :
    condList G w l X (Function.update V e g) = condList G w l X V := by
  unfold condList
  rw [listInt_update_of_mem G l _ he, listInt_update_of_mem G l _ he]

theorem continuous_condList {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (l : List (Link3D M)) {X : (Link3D M → G) → ℝ}
    (hX : Continuous X) : Continuous fun V : Link3D M → G ↦ condList G w l X V := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have hWpos : ∀ V : Link3D M → G, 0 < spatW G w V := fun V ↦
    Finset.prod_pos fun p _ ↦ hpos _ _
  unfold condList
  exact (continuous_listInt G l (hX.mul hW)).div (continuous_listInt G l hW)
    fun V ↦ (listInt_pos G l hW hWpos V).ne'

/-- **The mean over the links of a list under the law of the slice.** For continuous `X` and
`Φ`, with `Φ` free of the links of the list: the integral of `X Φ` against the weight of the
slice is the integral of `condList X Φ`. -/
theorem integral_condList {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (l : List (Link3D M)) {X Φ : (Link3D M → G) → ℝ}
    (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ l, ∀ (V : Link3D M → G) (x : G), Φ (Function.update V e x) = Φ V) :
    ∫ V, X V * Φ V * spatW G w V ∂(sliceHaar3D G M) =
      ∫ V, condList G w l X V * Φ V * spatW G w V ∂(sliceHaar3D G M) := by
  have hW : Continuous fun V : Link3D M → G ↦ spatW G w V := continuous_spatW G hw
  have hWpos : ∀ V : Link3D M → G, 0 < spatW G w V := fun V ↦
    Finset.prod_pos fun p _ ↦ hpos _ _
  have hC := continuous_condList G hw hpos l hX
  have hc1 : Continuous fun V : Link3D M → G ↦ X V * Φ V * spatW G w V :=
    (hX.mul hΦc).mul hW
  have hc2 : Continuous fun V : Link3D M → G ↦ condList G w l X V * Φ V * spatW G w V :=
    (hC.mul hΦc).mul hW
  rw [← integral_listInt G l hc1, ← integral_listInt G l hc2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have h1 : listInt G l (fun V ↦ X V * Φ V * spatW G w V) V =
      Φ V * listInt G l (fun V ↦ X V * spatW G w V) V := by
    have e : (fun V : Link3D M → G ↦ X V * Φ V * spatW G w V) =
        fun V ↦ Φ V * (X V * spatW G w V) := by
      funext V'
      ring
    rw [e]
    exact listInt_mul_of_free G l hΦ (fun V ↦ X V * spatW G w V) V
  have h2 : listInt G l (fun V ↦ condList G w l X V * Φ V * spatW G w V) V =
      condList G w l X V * Φ V * listInt G l (fun V ↦ spatW G w V) V :=
    listInt_mul_of_free G l (c := fun V ↦ condList G w l X V * Φ V)
      (fun e he V x ↦ by
        rw [condList_update_of_mem G w l X he, hΦ e he])
      (fun V ↦ spatW G w V) V
  have hz : listInt G l (fun V ↦ spatW G w V) V ≠ 0 := (listInt_pos G l hW hWpos V).ne'
  have hcond : condList G w l X V * listInt G l (fun V ↦ spatW G w V) V =
      listInt G l (fun V ↦ X V * spatW G w V) V := by
    unfold condList
    exact div_mul_cancel₀ _ hz
  rw [h1, h2, mul_right_comm, hcond, mul_comm]

end Lists

/-! ## Section 2. The four links of a square -/

section Field

variable {M : Fin 3 → ℕ} {H : Type*}

/-- The four links of a square, as a list. -/
def sqLinks (p : Plaquette3D M) : List (Link3D M) :=
  [plaqLinks3D p 0, plaqLinks3D p 1, plaqLinks3D p 2, plaqLinks3D p 3]

theorem plaqLinks3D_mem_sqLinks (p : Plaquette3D M) (i : Fin 4) :
    plaqLinks3D p i ∈ sqLinks p := by
  unfold sqLinks
  fin_cases i <;> simp

theorem mem_sqLinks {p : Plaquette3D M} {e : Link3D M} :
    e ∈ sqLinks p ↔ ∃ i, plaqLinks3D p i = e := by
  constructor
  · intro h
    unfold sqLinks at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  · rintro ⟨i, rfl⟩
    exact plaqLinks3D_mem_sqLinks p i

open Classical in
/-- The four links of a square, as a set. -/
def sqSet (p : Plaquette3D M) : Finset (Link3D M) := Finset.univ.image (plaqLinks3D p)

theorem mem_sqSet {p : Plaquette3D M} {e : Link3D M} :
    e ∈ sqSet p ↔ ∃ i, plaqLinks3D p i = e := by
  unfold sqSet
  simp

/-- The four links of a square of a slice of even sides are different. -/
theorem plaqLinks3D_ne (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) {i j : Fin 4} (hij : i ≠ j) :
    plaqLinks3D p i ≠ plaqLinks3D p j := fun h ↦
  hij (linkColour_injective_on_plaquette hM p
    (show linkColour hM (plaqLinks3D p i) = linkColour hM (plaqLinks3D p j) by rw [h]))

/-- The field with the four links of a square replaced. -/
def sqField (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) : Link3D M → H :=
  Function.update (Function.update (Function.update (Function.update V (plaqLinks3D p 0) x₀)
    (plaqLinks3D p 1) x₁) (plaqLinks3D p 2) x₂) (plaqLinks3D p 3) x₃

theorem sqField_link0 (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x₀ x₁ x₂ x₃ : H) : sqField p V x₀ x₁ x₂ x₃ (plaqLinks3D p 0) = x₀ := by
  unfold sqField
  rw [Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (0 : Fin 4) ≠ 3)),
    Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (0 : Fin 4) ≠ 2)),
    Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (0 : Fin 4) ≠ 1)),
    Function.update_self]

theorem sqField_link1 (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x₀ x₁ x₂ x₃ : H) : sqField p V x₀ x₁ x₂ x₃ (plaqLinks3D p 1) = x₁ := by
  unfold sqField
  rw [Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (1 : Fin 4) ≠ 3)),
    Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (1 : Fin 4) ≠ 2)),
    Function.update_self]

theorem sqField_link2 (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M) (V : Link3D M → H)
    (x₀ x₁ x₂ x₃ : H) : sqField p V x₀ x₁ x₂ x₃ (plaqLinks3D p 2) = x₂ := by
  unfold sqField
  rw [Function.update_of_ne (plaqLinks3D_ne hM p (by decide : (2 : Fin 4) ≠ 3)),
    Function.update_self]

theorem sqField_link3 (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    sqField p V x₀ x₁ x₂ x₃ (plaqLinks3D p 3) = x₃ := by
  unfold sqField
  rw [Function.update_self]

theorem sqField_of_forall_ne (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H)
    {e : Link3D M} (he : ∀ i, e ≠ plaqLinks3D p i) : sqField p V x₀ x₁ x₂ x₃ e = V e := by
  unfold sqField
  rw [Function.update_of_ne (he 3), Function.update_of_ne (he 2), Function.update_of_ne (he 1),
    Function.update_of_ne (he 0)]

/-- Off the three other links of the square, the field with the four links replaced is the
field with the link at the place `i` replaced. -/
theorem sqField_eq_update_of (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H)
    (i : Fin 4) {xi : H} (hxi : sqField p V x₀ x₁ x₂ x₃ (plaqLinks3D p i) = xi) {e : Link3D M}
    (he : ∀ j, j ≠ i → e ≠ plaqLinks3D p j) :
    sqField p V x₀ x₁ x₂ x₃ e = Function.update V (plaqLinks3D p i) xi e := by
  by_cases h : e = plaqLinks3D p i
  · rw [h, hxi, Function.update_self]
  · rw [Function.update_of_ne h]
    refine sqField_of_forall_ne p V x₀ x₁ x₂ x₃ fun j ↦ ?_
    by_cases hj : j = i
    · rw [hj]
      exact h
    · exact he j hj

theorem plaquetteHolonomy3D_sqField [Group H] (hM : ∀ a, 2 ∣ M a) (p : Plaquette3D M)
    (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    plaquetteHolonomy3D (sqField p V x₀ x₁ x₂ x₃) p = x₀ * x₁ * x₂⁻¹ * x₃⁻¹ := by
  rw [plaquetteHolonomy3D_eq_plaqLinks3D, sqField_link0 hM, sqField_link1 hM, sqField_link2 hM,
    sqField_link3]

end Field

/-! ## Section 3. The product form of the weight at a square -/

section Outer

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {H : Type*} [Group H]

open Classical in
/-- The other squares around the link at the place `i` of `p`. -/
def outerSet (p : Plaquette3D M) (i : Fin 4) : Finset (Plaquette3D M) :=
  (starSet (plaqLinks3D p i)).erase p

omit [Group H] in
theorem mem_outerSet {p q : Plaquette3D M} {i : Fin 4} :
    q ∈ outerSet p i ↔ q ≠ p ∧ q ∈ starSet (plaqLinks3D p i) := by
  unfold outerSet
  exact Finset.mem_erase

/-- The product of the weights of the other squares around the link at the place `i` of `p`. -/
def outerW (w : Plane4 → H → ℝ) (p : Plaquette3D M) (i : Fin 4) (V : Link3D M → H) : ℝ :=
  ∏ q ∈ outerSet p i, w (spatPlane q.2) (plaquetteHolonomy3D V q)

omit [Group H] in
/-- **The split of a product over the squares at a square `p`**: the squares that hold no link
of `p`, the square `p`, and for each link of `p` the other squares around it. -/
theorem prod_eq_rest_mul_square_mul_outer {β : Type*} [CommMonoid β] (hM3 : ∀ a, 3 ≤ M a)
    (F : Plaquette3D M → β) (p : Plaquette3D M) :
    ∏ q, F q = (∏ q ∈ restSet (sqSet p), F q) *
      (F p * ∏ i : Fin 4, ∏ q ∈ outerSet p i, F q) := by
  classical
  have hcompl : (restSet (sqSet p))ᶜ = insert p
      ((Finset.univ : Finset (Fin 4)).biUnion fun i ↦ outerSet p i) := by
    ext q
    rw [Finset.mem_compl, mem_restSet, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := not_forall.mp h
      obtain ⟨i, hi⟩ := mem_sqSet.mp (not_not.mp hk)
      by_cases hq : q = p
      · exact Or.inl hq
      · exact Or.inr ⟨i, Finset.mem_univ i,
          mem_outerSet.mpr ⟨hq, mem_starSet.mpr ⟨k, hi.symm⟩⟩⟩
    · rintro (hq | ⟨i, _, hi⟩)
      · intro hall
        rw [hq] at hall
        exact hall 0 (mem_sqSet.mpr ⟨0, rfl⟩)
      · intro hall
        obtain ⟨k, hk⟩ := mem_starSet.mp (mem_outerSet.mp hi).2
        exact hall k (mem_sqSet.mpr ⟨i, hk.symm⟩)
  have hnot : p ∉ (Finset.univ : Finset (Fin 4)).biUnion fun i ↦ outerSet p i := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact (mem_outerSet.mp hi).1 rfl
  have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      fun i ↦ outerSet p i := by
    intro i _ j _ hij
    change Disjoint (outerSet p i) (outerSet p j)
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨hqp, hqi⟩ := mem_outerSet.mp hq
    exact not_mem_starSet_of_ne hM3 hqp hij hqi (mem_outerSet.mp hq').2
  rw [← Finset.prod_mul_prod_compl (restSet (sqSet p)) F, hcompl, Finset.prod_insert hnot,
    Finset.prod_biUnion hdisj]

/-- The outer factor of the link at the place `i` sees, of the links of `p`, only that link. -/
theorem outerW_congr (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ) (p : Plaquette3D M) (i : Fin 4)
    {V₁ V₂ : Link3D M → H}
    (h : ∀ e, (∀ j, j ≠ i → e ≠ plaqLinks3D p j) → V₁ e = V₂ e) :
    outerW w p i V₁ = outerW w p i V₂ := by
  unfold outerW
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  obtain ⟨hqp, hqi⟩ := mem_outerSet.mp hq
  have hno : ∀ k j, j ≠ i → plaqLinks3D q k ≠ plaqLinks3D p j := fun k j hj hk ↦
    not_mem_starSet_of_ne hM3 hqp (Ne.symm hj) hqi (mem_starSet.mpr ⟨k, hk⟩)
  rw [plaquetteHolonomy3D_eq_plaqLinks3D, plaquetteHolonomy3D_eq_plaqLinks3D,
    h _ (hno 0), h _ (hno 1), h _ (hno 2), h _ (hno 3)]

theorem outerW_sqField0 (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ)
    (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    outerW w p 0 (sqField p V x₀ x₁ x₂ x₃) =
      outerW w p 0 (Function.update V (plaqLinks3D p 0) x₀) :=
  outerW_congr hM3 w p 0 fun _ he ↦
    sqField_eq_update_of p V x₀ x₁ x₂ x₃ 0 (sqField_link0 hM p V x₀ x₁ x₂ x₃) he

theorem outerW_sqField1 (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ)
    (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    outerW w p 1 (sqField p V x₀ x₁ x₂ x₃) =
      outerW w p 1 (Function.update V (plaqLinks3D p 1) x₁) :=
  outerW_congr hM3 w p 1 fun _ he ↦
    sqField_eq_update_of p V x₀ x₁ x₂ x₃ 1 (sqField_link1 hM p V x₀ x₁ x₂ x₃) he

theorem outerW_sqField2 (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ)
    (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    outerW w p 2 (sqField p V x₀ x₁ x₂ x₃) =
      outerW w p 2 (Function.update V (plaqLinks3D p 2) x₂) :=
  outerW_congr hM3 w p 2 fun _ he ↦
    sqField_eq_update_of p V x₀ x₁ x₂ x₃ 2 (sqField_link2 hM p V x₀ x₁ x₂ x₃) he

theorem outerW_sqField3 (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → H → ℝ)
    (p : Plaquette3D M) (V : Link3D M → H) (x₀ x₁ x₂ x₃ : H) :
    outerW w p 3 (sqField p V x₀ x₁ x₂ x₃) =
      outerW w p 3 (Function.update V (plaqLinks3D p 3) x₃) :=
  outerW_congr hM3 w p 3 fun _ he ↦
    sqField_eq_update_of p V x₀ x₁ x₂ x₃ 3 (sqField_link3 p V x₀ x₁ x₂ x₃) he

end Outer

/-! ## Section 4. The mean of a function of the holonomy of a square -/

section SquareMean

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **The product form of the weight of the slice at a square.** -/
theorem spatW_eq_square_form (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ) (p : Plaquette3D M)
    (V : Link3D M → G) :
    spatW G w V = restW w (sqSet p) V *
      (w (spatPlane p.2) (plaquetteHolonomy3D V p) * ∏ i : Fin 4, outerW w p i V) := by
  unfold spatW restW outerW
  exact prod_eq_rest_mul_square_mul_outer hM3
    (fun q ↦ w (spatPlane q.2) (plaquetteHolonomy3D V q)) p

/-- The integral over the four links of a square of a function of its holonomy against the
four outer factors. -/
def sqE (w : Plane4 → G → ℝ) (p : Plaquette3D M) (φ : G → ℝ) (V : Link3D M → G) : ℝ :=
  listInt G (sqLinks p)
    (fun V ↦ φ (plaquetteHolonomy3D V p) * ∏ i : Fin 4, outerW w p i V) V

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral over the four links of a square of a function of its holonomy against the
weight of the slice. -/
theorem listInt_sq_weight (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ) (p : Plaquette3D M)
    (ψ : G → ℝ) (V : Link3D M → G) :
    listInt G (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p) * spatW G w V) V =
      restW w (sqSet p) V * sqE G w p (fun g ↦ ψ g * w (spatPlane p.2) g) V := by
  have hpt : (fun V : Link3D M → G ↦ ψ (plaquetteHolonomy3D V p) * spatW G w V) =
      fun V ↦ restW w (sqSet p) V *
        (ψ (plaquetteHolonomy3D V p) * w (spatPlane p.2) (plaquetteHolonomy3D V p) *
          ∏ i : Fin 4, outerW w p i V) := by
    funext V'
    rw [spatW_eq_square_form G hM3 w p V']
    ring
  rw [hpt]
  exact listInt_mul_of_free G (sqLinks p)
    (fun e he V x ↦ by
      obtain ⟨i, rfl⟩ := mem_sqLinks.mp he
      exact restW_update_of_mem w (mem_sqSet.mpr ⟨i, rfl⟩) V x)
    (fun V ↦ ψ (plaquetteHolonomy3D V p) * w (spatPlane p.2) (plaquetteHolonomy3D V p) *
      ∏ i : Fin 4, outerW w p i V) V

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean of a function of the holonomy of a square, the links off the square given**, is
a ratio of two integrals over the four links against the four outer factors. -/
theorem condList_sq_eq (hM3 : ∀ a, 3 ≤ M a) {w : Plane4 → G → ℝ} (hpos : ∀ q g, 0 < w q g)
    (p : Plaquette3D M) (ψ : G → ℝ) (V : Link3D M → G) :
    condList G w (sqLinks p) (fun V ↦ ψ (plaquetteHolonomy3D V p)) V =
      sqE G w p (fun g ↦ ψ g * w (spatPlane p.2) g) V /
        sqE G w p (fun g ↦ w (spatPlane p.2) g) V := by
  have hR : 0 < restW w (sqSet p) V := by
    unfold restW
    exact Finset.prod_pos fun q _ ↦ hpos _ _
  have hden : listInt G (sqLinks p) (fun V ↦ spatW G w V) V =
      restW w (sqSet p) V * sqE G w p (fun g ↦ w (spatPlane p.2) g) V := by
    have h := listInt_sq_weight G hM3 w p (fun _ ↦ 1) V
    simp only [one_mul] at h
    exact h
  unfold condList
  rw [listInt_sq_weight G hM3 w p ψ V, hden, mul_div_mul_left _ _ hR.ne']

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral `sqE` as four integrals over the group, each link against its own outer
factor. -/
theorem sqE_eq_iterated (hM : ∀ a, 2 ∣ M a) (hM3 : ∀ a, 3 ≤ M a) (w : Plane4 → G → ℝ)
    (p : Plaquette3D M) (φ : G → ℝ) (V : Link3D M → G) :
    sqE G w p φ V = ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃, φ (x₀ * x₁ * x₂⁻¹ * x₃⁻¹) *
        (outerW w p 0 (Function.update V (plaqLinks3D p 0) x₀) *
          outerW w p 1 (Function.update V (plaqLinks3D p 1) x₁) *
          outerW w p 2 (Function.update V (plaqLinks3D p 2) x₂) *
          outerW w p 3 (Function.update V (plaqLinks3D p 3) x₃))
        ∂(probHaar G) ∂(probHaar G) ∂(probHaar G) ∂(probHaar G) := by
  change ∫ x₀, ∫ x₁, ∫ x₂, ∫ x₃,
      φ (plaquetteHolonomy3D (sqField p V x₀ x₁ x₂ x₃) p) *
        ∏ i : Fin 4, outerW w p i (sqField p V x₀ x₁ x₂ x₃)
      ∂(probHaar G) ∂(probHaar G) ∂(probHaar G) ∂(probHaar G) = _
  simp only [plaquetteHolonomy3D_sqField hM, Fin.prod_univ_four, outerW_sqField0 hM hM3,
    outerW_sqField1 hM hM3, outerW_sqField2 hM hM3, outerW_sqField3 hM3]

end SquareMean

end

end Aperanton.SquareOfTheSlice4D
