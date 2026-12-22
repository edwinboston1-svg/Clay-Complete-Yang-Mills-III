/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D
import Aperanton.BondMoveDecimation4D
import Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D

/-!
# The product form of the slice weight on mutually free links, and the mean over one link

## What it binds
`spatW` and `spatPlane` of `Aperanton.BondMoveDecimation4D` (the weight of the slice, the
density of the law of the slice against `sliceHaar3D`); `sliceHaar3D`, `plaquetteHolonomy3D`
of `Aperanton.LatticeGaugeModel4D`; `MutuallyFree`, `plaqLinks3D` of root 1972;
`measurable_update_prod`, `map_update_prod` of
`Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D`.

## The statement it supplies
Lemma F (a) of the first rung (`hand_20261210b/d2_1221/PROOF.md`, section 2): given the links
off a set of mutually free links, the weight of the slice is a product of one factor for each
link of the set, and the factor of a link does not see the other links of the set. In the
integrated form for one link: the integral of `X Φ` against the weight of the slice is the
integral of `condLink X Φ`, for every `Φ` that does not depend on the link. The line works
toward the hypothesis `hlt` of `su2_first_rung_of_three_totals` (root 1970).

## What it proves
* `starSet`, `restSet`, `prod_eq_rest_mul_stars`: the squares that hold a link, the squares
  that hold no link of `T`, and the split of a product over the squares for a mutually free `T`.
* `starW`, `restW`, `spatW_eq_restW_mul_prod_starW`, `starW_update_of_ne`,
  `restW_update_of_mem`, `mutuallyFree_singleton`, `spatW_update_eq`: the product form.
* `integral_slice_resample`: one link of the slice is integrated first.
* `linkTotal`, `condLink`, `linkTotal_pos`, `continuous_linkTotal`, `continuous_condLink`,
  `condLink_update_self`: the mean of a function over one link, the other links given.
* `condLink_indep_mul`, `condLink_add`, `condLink_sum`, `condLink_of_indep`: it is linear over
  the functions that do not depend on the link.
* `integral_condLink`: the integral against the weight of the slice does not change when `X`
  is replaced by its mean over one link.
* `linkTotal_update_of_ne`, `condLink_update_of_ne`: the mean over a link of a mutually free
  set does not depend on the other links of the set, when `X` does not.

## From which hypotheses
The sides of the slice are even; the weights of the planes are continuous and positive; `X`
and `Φ` are continuous.

## The domain of the theorems
Every compact group with a second countable Hausdorff topology, every slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ClosedClustersOfLocalWeightsWithConditionalMeanOne4D
  (measurable_update_prod map_update_prod)

noncomputable section

/-! ## Section 1. The squares around a link -/

section Sets

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

open Classical in
/-- The squares that hold the link `e`. -/
def starSet (e : Link3D M) : Finset (Plaquette3D M) :=
  Finset.univ.filter fun p ↦ ∃ i, plaqLinks3D p i = e

open Classical in
/-- The squares that hold no link of `T`. -/
def restSet (T : Finset (Link3D M)) : Finset (Plaquette3D M) :=
  Finset.univ.filter fun p ↦ ∀ i, plaqLinks3D p i ∉ T

theorem mem_starSet {p : Plaquette3D M} {e : Link3D M} :
    p ∈ starSet e ↔ ∃ i, plaqLinks3D p i = e := by
  unfold starSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

theorem mem_restSet {p : Plaquette3D M} {T : Finset (Link3D M)} :
    p ∈ restSet T ↔ ∀ i, plaqLinks3D p i ∉ T := by
  unfold restSet
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ p, h⟩⟩

/-- The squares around two different links of a mutually free set are disjoint. -/
theorem starSet_pairwiseDisjoint {T : Finset (Link3D M)} (hT : MutuallyFree T) :
    (T : Set (Link3D M)).PairwiseDisjoint (fun e ↦ starSet e) := by
  intro e he e' he' hne
  change Disjoint (starSet e) (starSet e')
  rw [Finset.disjoint_left]
  intro p hp hp'
  obtain ⟨i, hi⟩ := mem_starSet.mp hp
  obtain ⟨j, hj⟩ := mem_starSet.mp hp'
  have hij : i = j := hT p i j (by rw [hi]; exact Finset.mem_coe.mp he)
    (by rw [hj]; exact Finset.mem_coe.mp he')
  exact hne (by rw [← hi, hij, hj])

/-- **The split of a product over the squares.** For a mutually free `T`, every square holds
no link of `T` or lies around exactly one link of `T`. -/
theorem prod_eq_rest_mul_stars {β : Type*} [CommMonoid β] (F : Plaquette3D M → β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) :
    ∏ p, F p = (∏ p ∈ restSet T, F p) * ∏ e ∈ T, ∏ p ∈ starSet e, F p := by
  classical
  have hbu := Finset.prod_biUnion (f := F) (starSet_pairwiseDisjoint hT)
  have hcompl : T.biUnion (fun e ↦ starSet e) = (restSet T)ᶜ := by
    ext p
    simp only [Finset.mem_biUnion, mem_starSet, Finset.mem_compl, mem_restSet, not_forall,
      not_not]
    constructor
    · rintro ⟨e, he, i, hi⟩
      exact ⟨i, by rw [hi]; exact he⟩
    · rintro ⟨i, hi⟩
      exact ⟨plaqLinks3D p i, hi, i, rfl⟩
  rw [← hbu, hcompl]
  exact (Finset.prod_mul_prod_compl (restSet T) F).symm

end Sets

/-! ## Section 2. The product form of the weight -/

section Weights

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {H : Type*} [Group H]

/-- The weight of a link: the product of the weights of the squares that hold it. -/
def starW (w : Plane4 → H → ℝ) (V : Link3D M → H) (e : Link3D M) : ℝ :=
  ∏ p ∈ starSet e, w (spatPlane p.2) (plaquetteHolonomy3D V p)

/-- The product of the weights of the squares that hold no link of `T`. -/
def restW (w : Plane4 → H → ℝ) (T : Finset (Link3D M)) (V : Link3D M → H) : ℝ :=
  ∏ p ∈ restSet T, w (spatPlane p.2) (plaquetteHolonomy3D V p)

/-- The weight of a link of a mutually free set does not see the other links of the set. -/
theorem starW_update_of_ne (w : Plane4 → H → ℝ) {T : Finset (Link3D M)} (hT : MutuallyFree T)
    {e e' : Link3D M} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e) (V : Link3D M → H) (g : H) :
    starW w (Function.update V e' g) e = starW w V e := by
  unfold starW
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨i, hi⟩ := mem_starSet.mp hp
  have hno : ∀ j, plaqLinks3D p j ≠ e' := fun j hj ↦ hne (by
    have hij : j = i := hT p j i (by rw [hj]; exact he') (by rw [hi]; exact he)
    rw [← hj, hij, hi])
  rw [plaquetteHolonomy3D_update_of_forall_ne V p e' g hno]

/-- The product over the squares that hold no link of `T` does not see the links of `T`. -/
theorem restW_update_of_mem (w : Plane4 → H → ℝ) {T : Finset (Link3D M)} {e' : Link3D M}
    (he' : e' ∈ T) (V : Link3D M → H) (g : H) :
    restW w T (Function.update V e' g) = restW w T V := by
  unfold restW
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hno : ∀ j, plaqLinks3D p j ≠ e' := fun j hj ↦
    (mem_restSet.mp hp) j (by rw [hj]; exact he')
  rw [plaquetteHolonomy3D_update_of_forall_ne V p e' g hno]

omit [∀ a, NeZero (M a)] in
/-- On a slice of even sides one link is a mutually free set. -/
theorem mutuallyFree_singleton (hM : ∀ a, 2 ∣ M a) (e : Link3D M) :
    MutuallyFree ({e} : Finset (Link3D M)) := by
  intro p i j hi hj
  have h1 : plaqLinks3D p i = e := Finset.mem_singleton.mp hi
  have h2 : plaqLinks3D p j = e := Finset.mem_singleton.mp hj
  exact linkColour_injective_on_plaquette hM p
    (show linkColour hM (plaqLinks3D p i) = linkColour hM (plaqLinks3D p j) by rw [h1, h2])

end Weights

/-! ## Section 3. The mean over one link, the other links given -/

section Measure

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **The product form of the weight of the slice on a mutually free set.** -/
theorem spatW_eq_restW_mul_prod_starW (w : Plane4 → G → ℝ) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) (V : Link3D M → G) :
    spatW G w V = restW w T V * ∏ e ∈ T, starW w V e := by
  unfold spatW restW starW
  exact prod_eq_rest_mul_stars (fun p ↦ w (spatPlane p.2) (plaquetteHolonomy3D V p)) hT

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The weight of the slice as a function of one link. -/
theorem spatW_update_eq (hM : ∀ a, 2 ∣ M a) (w : Plane4 → G → ℝ) (e : Link3D M)
    (V : Link3D M → G) (x : G) :
    spatW G w (Function.update V e x) = restW w {e} V * starW w (Function.update V e x) e := by
  rw [spatW_eq_restW_mul_prod_starW G w (mutuallyFree_singleton hM e), Finset.prod_singleton,
    restW_update_of_mem w (Finset.mem_singleton_self e)]

/-- The integral of a continuous function with a parameter in a compact space is continuous
in the parameter. -/
theorem continuous_integral_compact_complex {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F : X → Y → ℂ) (hF : Continuous (fun p : X × Y ↦ F p.1 p.2)) :
    Continuous (fun x : X ↦ ∫ y : Y, F x y ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun x ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ hC (x, y) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun y ↦ hF.comp (continuous_id.prodMk continuous_const))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (M a)] in
/-- A link is replaced by a value: a continuous map of the field and the value. -/
theorem continuous_update_pair (e : Link3D M) :
    Continuous fun q : (Link3D M → G) × G ↦ Function.update q.1 e q.2 :=
  continuous_fst.update e continuous_snd

omit [T2Space G] in
/-- **One link of the slice is integrated first.** -/
theorem integral_slice_resample (e : Link3D M) {F : (Link3D M → G) → ℂ} (hF : Continuous F) :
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

/-- The total of the weight of the link `e` over its values, the other links given. -/
def linkTotal (w : Plane4 → G → ℝ) (e : Link3D M) (V : Link3D M → G) : ℝ :=
  ∫ x, starW w (Function.update V e x) e ∂(probHaar G)

/-- The mean of `X` over the link `e`, the other links given. -/
def condLink (w : Plane4 → G → ℝ) (e : Link3D M) (X : (Link3D M → G) → ℂ)
    (V : Link3D M → G) : ℂ :=
  (∫ x, X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ)
      ∂(probHaar G)) / ((linkTotal G w e V : ℝ) : ℂ)

omit [T2Space G] [SecondCountableTopology G] in
theorem linkTotal_update_self (w : Plane4 → G → ℝ) (e : Link3D M) (V : Link3D M → G) (g : G) :
    linkTotal G w e (Function.update V e g) = linkTotal G w e V := by
  unfold linkTotal
  simp only [Function.update_idem]

omit [T2Space G] [SecondCountableTopology G] in
theorem condLink_update_self (w : Plane4 → G → ℝ) (e : Link3D M) (X : (Link3D M → G) → ℂ)
    (V : Link3D M → G) (g : G) :
    condLink G w e X (Function.update V e g) = condLink G w e X V := by
  unfold condLink
  rw [linkTotal_update_self]
  simp only [Function.update_idem]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_starW {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (e : Link3D M) :
    Continuous fun V : Link3D M → G ↦ starW w V e := by
  unfold starW
  refine continuous_finsetProd _ fun p _ ↦ (hw _).comp ?_
  unfold plaquetteHolonomy3D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem continuous_starW_update {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (e : Link3D M) :
    Continuous fun q : (Link3D M → G) × G ↦ starW w (Function.update q.1 e q.2) e :=
  (continuous_starW G hw e).comp (continuous_update_pair G e)

omit [T2Space G] [SecondCountableTopology G] in
theorem linkTotal_pos {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (e : Link3D M) (V : Link3D M → G) :
    0 < linkTotal G w e V := by
  unfold linkTotal
  have hc : Continuous fun x : G ↦ starW w (Function.update V e x) e :=
    (continuous_starW_update G hw e).comp (continuous_const.prodMk continuous_id)
  have hp : ∀ x : G, 0 < starW w (Function.update V e x) e := fun x ↦
    Finset.prod_pos fun p _ ↦ hpos _ _
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  have hsupp : Function.support (fun x : G ↦ starW w (Function.update V e x) e) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hp x).ne'
  rw [hsupp, measure_univ]
  exact one_pos

theorem continuous_linkTotal {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (e : Link3D M) : Continuous fun V : Link3D M → G ↦ linkTotal G w e V :=
  continuous_integral_compact (probHaar G)
    (fun (V : Link3D M → G) (x : G) ↦ starW w (Function.update V e x) e)
    (continuous_starW_update G hw e)

theorem continuous_condLink {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (e : Link3D M) {X : (Link3D M → G) → ℂ} (hX : Continuous X) :
    Continuous fun V : Link3D M → G ↦ condLink G w e X V := by
  unfold condLink
  refine Continuous.div ?_ (Complex.continuous_ofReal.comp (continuous_linkTotal G hw e))
    fun V ↦ Complex.ofReal_ne_zero.mpr (linkTotal_pos G hw hpos e V).ne'
  exact continuous_integral_compact_complex (probHaar G)
    (fun (V : Link3D M → G) (x : G) ↦
      X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ))
    ((hX.comp (continuous_update_pair G e)).mul
      (Complex.continuous_ofReal.comp (continuous_starW_update G hw e)))

omit [T2Space G] [SecondCountableTopology G] in
/-- A factor that does not depend on the link leaves the mean. -/
theorem condLink_indep_mul (w : Plane4 → G → ℝ) (e : Link3D M) {c : (Link3D M → G) → ℂ}
    (hc : ∀ V x, c (Function.update V e x) = c V) (Y : (Link3D M → G) → ℂ)
    (V : Link3D M → G) :
    condLink G w e (fun V ↦ c V * Y V) V = c V * condLink G w e Y V := by
  unfold condLink
  simp only [hc, mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of a sum of two continuous functions. -/
theorem condLink_add {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (e : Link3D M)
    {X Y : (Link3D M → G) → ℂ} (hX : Continuous X) (hY : Continuous Y) (V : Link3D M → G) :
    condLink G w e (fun V ↦ X V + Y V) V = condLink G w e X V + condLink G w e Y V := by
  unfold condLink
  have hs : Continuous fun x : G ↦ ((starW w (Function.update V e x) e : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      ((continuous_starW_update G hw e).comp (continuous_const.prodMk continuous_id))
  have hu : Continuous fun x : G ↦ Function.update V e x :=
    (continuous_update_pair G e).comp (continuous_const.prodMk continuous_id)
  have h1 : Integrable (fun x : G ↦
      X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ))
      (probHaar G) :=
    ((hX.comp hu).mul hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : G ↦
      Y (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ))
      (probHaar G) :=
    ((hY.comp hu).mul hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [add_mul]
  rw [integral_add h1 h2, add_div]

omit [T2Space G] [SecondCountableTopology G] in
/-- The mean of a finite sum of continuous functions. -/
theorem condLink_sum {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (e : Link3D M)
    {ι : Type*} (s : Finset ι) {X : ι → (Link3D M → G) → ℂ} (hX : ∀ i, Continuous (X i))
    (V : Link3D M → G) :
    condLink G w e (fun V ↦ ∑ i ∈ s, X i V) V = ∑ i ∈ s, condLink G w e (X i) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold condLink
      simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [condLink_add G hw e (hX a) (continuous_finsetSum _ fun i _ ↦ hX i), ih]

omit [T2Space G] [SecondCountableTopology G] in
/-- A function that does not depend on the link is its own mean. -/
theorem condLink_of_indep {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) (e : Link3D M) {c : (Link3D M → G) → ℂ}
    (hc : ∀ V x, c (Function.update V e x) = c V) (V : Link3D M → G) :
    condLink G w e c V = c V := by
  have hz : ((linkTotal G w e V : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (linkTotal_pos G hw hpos e V).ne'
  unfold condLink
  simp only [hc]
  rw [integral_const_mul, integral_complex_ofReal]
  change c V * ((linkTotal G w e V : ℝ) : ℂ) / ((linkTotal G w e V : ℝ) : ℂ) = c V
  rw [mul_div_assoc, div_self hz, mul_one]

omit [T2Space G] in
/-- The integral against the weight of the slice with one link integrated first. -/
theorem integral_mul_spatW_eq (hM : ∀ a, 2 ∣ M a) {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) (e : Link3D M) {Y Φ : (Link3D M → G) → ℂ}
    (hY : Continuous Y) (hΦc : Continuous Φ) (hΦ : ∀ V x, Φ (Function.update V e x) = Φ V) :
    ∫ V, Y V * Φ V * ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) =
      ∫ V, (∫ x, Y (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ)
          ∂(probHaar G)) * Φ V * ((restW w {e} V : ℝ) : ℂ) ∂(sliceHaar3D G M) := by
  have hH : Continuous fun V : Link3D M → G ↦ Y V * Φ V * ((spatW G w V : ℝ) : ℂ) :=
    (hY.mul hΦc).mul (Complex.continuous_ofReal.comp (continuous_spatW G hw))
  rw [integral_slice_resample G e hH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  change ∫ x, Y (Function.update V e x) * Φ (Function.update V e x) *
      ((spatW G w (Function.update V e x) : ℝ) : ℂ) ∂(probHaar G) = _
  simp only [hΦ, spatW_update_eq G hM w e V, Complex.ofReal_mul]
  rw [← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- **The mean over one link under the law of the slice.** For continuous `X` and `Φ`, with
`Φ` free of the link `e`: the integral of `X Φ` against the weight of the slice is the integral
of `condLink X Φ`. -/
theorem integral_condLink (hM : ∀ a, 2 ∣ M a) {w : Plane4 → G → ℝ}
    (hw : ∀ p, Continuous (w p)) (hpos : ∀ p g, 0 < w p g) (e : Link3D M)
    {X Φ : (Link3D M → G) → ℂ} (hX : Continuous X) (hΦc : Continuous Φ)
    (hΦ : ∀ V x, Φ (Function.update V e x) = Φ V) :
    ∫ V, X V * Φ V * ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) =
      ∫ V, condLink G w e X V * Φ V * ((spatW G w V : ℝ) : ℂ) ∂(sliceHaar3D G M) := by
  rw [integral_mul_spatW_eq G hM hw e hX hΦc hΦ,
    integral_mul_spatW_eq G hM hw e (continuous_condLink G hw hpos e hX) hΦc hΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  have hz : ((linkTotal G w e V : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (linkTotal_pos G hw hpos e V).ne'
  have hin : ∫ x, condLink G w e X (Function.update V e x) *
      ((starW w (Function.update V e x) e : ℝ) : ℂ) ∂(probHaar G) =
      ∫ x, X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ)
        ∂(probHaar G) := by
    simp only [condLink_update_self]
    rw [integral_const_mul, integral_complex_ofReal]
    change condLink G w e X V * ((linkTotal G w e V : ℝ) : ℂ) = _
    unfold condLink
    rw [div_mul_cancel₀ _ hz]
  change (∫ x, X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ)
      ∂(probHaar G)) * Φ V * ((restW w {e} V : ℝ) : ℂ) =
    (∫ x, condLink G w e X (Function.update V e x) *
      ((starW w (Function.update V e x) e : ℝ) : ℂ) ∂(probHaar G)) * Φ V *
      ((restW w {e} V : ℝ) : ℂ)
  rw [hin]

omit [T2Space G] [SecondCountableTopology G] in
/-- The total of a link of a mutually free set does not see the other links of the set. -/
theorem linkTotal_update_of_ne (w : Plane4 → G → ℝ) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {e e' : Link3D M} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e)
    (V : Link3D M → G) (g : G) :
    linkTotal G w e (Function.update V e' g) = linkTotal G w e V := by
  unfold linkTotal
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change starW w (Function.update (Function.update V e' g) e x) e =
    starW w (Function.update V e x) e
  rw [Function.update_comm hne g x V, starW_update_of_ne w hT he he' hne]

omit [T2Space G] [SecondCountableTopology G] in
/-- **The mean over a link of a mutually free set does not see the other links of the set**,
when `X` does not. -/
theorem condLink_update_of_ne (w : Plane4 → G → ℝ) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {e e' : Link3D M} (he : e ∈ T) (he' : e' ∈ T) (hne : e' ≠ e)
    {X : (Link3D M → G) → ℂ} (hX : ∀ V x, X (Function.update V e' x) = X V)
    (V : Link3D M → G) (g : G) :
    condLink G w e X (Function.update V e' g) = condLink G w e X V := by
  unfold condLink
  rw [linkTotal_update_of_ne G w hT he he' hne]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change X (Function.update (Function.update V e' g) e x) *
      ((starW w (Function.update (Function.update V e' g) e x) e : ℝ) : ℂ) =
    X (Function.update V e x) * ((starW w (Function.update V e x) e : ℝ) : ℂ)
  rw [Function.update_comm hne g x V, starW_update_of_ne w hT he he' hne, hX]

end Measure

end

end Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
