/-
  Aperanton.TwistedSliceGramAndTheTraceOfACentralShift4D
  The truncated partition function twisted by a central element on one time step is the trace of
  a twisted Gram matrix times a power of the transfer matrix, with no hypothesis on the scalar by
  which the carrier represents the twist.
-/
import Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D

set_option linter.style.header false

/-!
# The twisted Gram matrix and the trace of a central shift

`CentreFluxSectorTrace4D` proves `twPolyPartition (timeTwist 0 z) = tr (diagonal sign * G ^ L)` for
a central twist that the carrier sends to a real scalar: a slice mode is then an eigenvector of the
shift of the slice. For a twist with a complex phase the shift rotates the real and imaginary
parts of a matrix coefficient into one another and a slice mode is not an eigenvector. Here the
shifted slice is kept inside the feature.

* `stepShift`, `stepShift_zero`, `stepShift_of_ne`, `halfSpat3D_stepShift`: the shift entered at
  the time step `t` is `sliceShift` at `t = 0` and nothing elsewhere, and it does not change the
  spatial weight of a slice.
* `twGram`, `stepGram`: the Gram matrix twisted by the shift,
  `twGram z Γ Δ = ∫ rawSliceFeat Γ (sliceShift z V) * avgSliceFeat Δ V`.
* `twPolyBoltzmann_sliceSplit_shift`, `integral_timelike_twPolyBoltzmann_shift`: the twisted
  weight in the slice variables and its integral over the time-like links, for every central `z`.
* `twPolyPartition_eq_trace_twGram`: on the time side `m + 1`,
  `twPolyPartition (timeTwist 0 z) = tr (twGram z * gramSlice ^ m)`.
-/

namespace Aperanton.TwistedSliceGramAndTheTraceOfACentralShift4D

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The shift of a slice entered at the time step `t`. -/
def stepShift {L : ℕ} {Ms : Fin 3 → ℕ} (z : Fin 4 → G) (t : ZMod L) (V : Link3D Ms → G) :
    Link3D Ms → G :=
  fun e ↦ stepElt G z t e * V e

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma stepShift_zero {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] (z : Fin 4 → G)
    (V : Link3D Ms → G) : stepShift G z (0 : ZMod L) V = sliceShift G z V := by
  funext e
  unfold stepShift stepElt sliceShift sheetElt
  simp

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma stepShift_of_ne {L : ℕ} {Ms : Fin 3 → ℕ} (z : Fin 4 → G) {t : ZMod L} (ht : t ≠ 0)
    (V : Link3D Ms → G) : stepShift G z t V = V := by
  funext e
  unfold stepShift stepElt
  simp [ht]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat3D_stepShift {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (t : ZMod L) (V : Link3D Ms → G) :
    halfSpat3D G R β K (stepShift G z t V) = halfSpat3D G R β K V := by
  by_cases ht : t = 0
  · subst ht
    rw [stepShift_zero, halfSpat3D_sliceShift G R β K hz]
  · rw [stepShift_of_ne G z ht]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_stepShift {L : ℕ} {Ms : Fin 3 → ℕ} (z : Fin 4 → G) (t : ZMod L) :
    Continuous (stepShift G z t : (Link3D Ms → G) → (Link3D Ms → G)) :=
  continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

/-- The Gram matrix of the slice modes with the raw feature read on the slice shifted at the time
step `t`. -/
def stepGram {L : ℕ} (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (z : Fin 4 → G) (t : ZMod L) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D Ms → G,
    rawSliceFeat G R β Γ (stepShift G z t V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)

/-- **The twisted Gram matrix.** -/
def twGram (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (z : Fin 4 → G) :
    Matrix (SliceMode Ms d K) (SliceMode Ms d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D Ms → G,
    rawSliceFeat G R β Γ (sliceShift G z V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)

omit [T2Space G] [SecondCountableTopology G] in
lemma stepGram_zero {L : ℕ} (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (z : Fin 4 → G) :
    stepGram G (L := L) Ms R β z 0 = twGram G Ms R β (K := K) z := by
  funext Γ Δ
  unfold stepGram twGram
  simp_rw [stepShift_zero]

lemma stepGram_of_ne {L : ℕ} (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (z : Fin 4 → G) {t : ZMod L} (ht : t ≠ 0) :
    stepGram G Ms R β z t = gramSlice G Ms R β (K := K) := by
  funext Γ Δ
  unfold stepGram
  simp_rw [stepShift_of_ne G z ht]
  exact integral_raw_mul_avg_eq_gramSlice G Ms R β Γ Δ

/-- The twisted polynomial Boltzmann weight in the slice variables, the shifted slice kept
inside the feature. -/
lemma twPolyBoltzmann_sliceSplit_shift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {z : Fin 4 → G} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (T : ZMod L → Site3D Ms → G) (S : ZMod L → Link3D Ms → G) :
    twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms (T, S)) =
      ∏ t : ZMod L,
        (∑ Γ : SliceMode Ms d K,
          rawSliceFeat G R β Γ (stepShift G z t (S (t + 1))) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t))) := by
  unfold twPolyBoltzmann
  rw [← (plaqSplitEquiv L Ms).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have htemp : ∀ t : ZMod L,
      (∏ e : Link3D Ms,
        wPoly G R β K (timeTwist 0 z (plaqSplitEquiv L Ms (Sum.inl (t, e))) *
          plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
            (plaqSplitEquiv L Ms (Sum.inl (t, e))))) =
      ∏ e : Link3D Ms, wPoly G R β K
        (stepElt G z t e * S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
    intro t
    refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inl, timeTwist_apply]
    have htw : (if (0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧ consSite4D t x (Fin.succ a) = 0
        then z (Fin.succ a) else 1) = stepElt G z t ((x, a) : Link3D Ms) := by
      unfold stepElt
      by_cases ht : t = 0
      · by_cases hx : x a = 0
        · have h1 : (0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
              consSite4D t x (Fin.succ a) = 0 := ⟨rfl, ht, hx⟩
          have h2 : t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0 := ⟨ht, hx⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : ¬ ((0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
              consSite4D t x (Fin.succ a) = 0) := fun h ↦ hx h.2.2
          have h2 : ¬ (t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0) :=
            fun h ↦ hx h.2
          rw [ite_eq_right h1, ite_eq_right h2]
      · have h1 : ¬ ((0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
            consSite4D t x (Fin.succ a) = 0) := fun h ↦ ht h.2.1
        have h2 : ¬ (t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0) :=
          fun h ↦ ht h.1
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [htw]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
    have hcc := stepElt_mem_center G hz t ((x, a) : Link3D Ms)
    have hgrp : stepElt G z t ((x, a) : Link3D Ms) *
          (T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹) =
        (T t x) * (stepElt G z t ((x, a) : Link3D Ms) * S (t + 1) (x, a) *
          (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
      have h1 := central_comm hcc (T t x)
      calc stepElt G z t ((x, a) : Link3D Ms) *
            (T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹)
          = (stepElt G z t ((x, a) : Link3D Ms) * T t x) * S (t + 1) (x, a) *
              (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by group
        _ = (T t x * stepElt G z t ((x, a) : Link3D Ms)) * S (t + 1) (x, a) *
              (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by rw [h1]
        _ = (T t x) * (stepElt G z t ((x, a) : Link3D Ms) * S (t + 1) (x, a) *
              (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
            dsimp [gauge3D]
            group
    rw [hgrp, wPoly_conj]
  have hspat : ∀ t : ZMod L,
      (∏ p3 : Plaquette3D Ms,
        wPoly G R β K (timeTwist 0 z (plaqSplitEquiv L Ms (Sum.inr (t, p3))) *
          plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
            (plaqSplitEquiv L Ms (Sum.inr (t, p3))))) =
      halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
    intro t
    rw [halfSpat3D_sq G R hβ K (S t)]
    unfold spatWeight3D
    refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inr, timeTwist_apply]
    simp only [Fin.succ_ne_zero, false_and, ite_false, one_mul]
    dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
  simp_rw [htemp, hspat, Finset.prod_mul_distrib]
  have hshift_half : (∏ t : ZMod L, halfSpat3D G R β K (S t)) =
      ∏ t : ZMod L, halfSpat3D G R β K (S (t + 1)) := by
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    rfl
  conv_lhs =>
    arg 2
    arg 1
    rw [hshift_half]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hinv_half : halfSpat3D G R β K (S t) =
      halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)) :=
    (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
  rw [hinv_half]
  simp_rw [wPoly_mul_inv_eq_sum G R hβ]
  rw [Fintype.prod_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  unfold rawSliceFeat
  rw [halfSpat3D_stepShift G R β K hz, Finset.prod_mul_distrib]
  simp only [stepShift]
  ring

/-- The integral over the time-like links of the twisted weight, the shifted slice kept inside
the feature. -/
lemma integral_timelike_twPolyBoltzmann_shift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {z : Fin 4 → G} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (S : ZMod L → Link3D Ms → G) :
    (∫ T : ZMod L → Site3D Ms → G,
      twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms (T, S))
      ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms)) =
    ∑ Γ : ZMod L → SliceMode Ms d K,
      ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) (S t)) *
        avgSliceFeat G R β (Γ t) (S t)) := by
  classical
  simp_rw [twPolyBoltzmann_sliceSplit_shift G R hβ L Ms hz _ S]
  have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D Ms → G ↦
      ∑ Γ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (stepShift G z t (S (t + 1))) *
          rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))) :=
    fun t ↦ continuous_finsetSum _ fun Γ _ ↦ continuous_const.mul
      ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))
  rw [integral_fintype_pi_prod (siteHaar3D G Ms) _ hcont_fac]
  have hslice_int : ∀ t : ZMod L,
      (∫ g : Site3D Ms → G,
        (∑ Γ : SliceMode Ms d K,
          rawSliceFeat G R β Γ (stepShift G z t (S (t + 1))) *
            rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
        ∂(siteHaar3D G Ms)) =
      ∑ Γ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (stepShift G z t (S (t + 1))) * avgSliceFeat G R β Γ (S t) := by
    intro t
    have hint_g : ∀ Γ : SliceMode Ms d K,
        Integrable (fun g : Site3D Ms → G ↦
          rawSliceFeat G R β Γ (stepShift G z t (S (t + 1))) *
            rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
          (siteHaar3D G Ms) := fun Γ ↦
      (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp
          (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    let meInv : (Site3D Ms → G) ≃ᵐ (Site3D Ms → G) :=
      (Homeomorph.inv (Site3D Ms → G)).toMeasurableEquiv
    have hmpInv := measurePreserving_siteHaar3D_inv G (M := Ms)
    have hmap_eq : Measure.map meInv (siteHaar3D G Ms) = siteHaar3D G Ms := hmpInv.map_eq
    unfold avgSliceFeat
    conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
    rfl
  simp_rw [hslice_int]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have hreidx : (∏ t : ZMod L, rawSliceFeat G R β (Γ t) (stepShift G z t (S (t + 1)))) =
      ∏ t : ZMod L, rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) (S t)) := by
    rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [hreidx, ← Finset.prod_mul_distrib]

/-- **The twist inside the trace, for every central twist.** On the time side `m + 1` the
truncated partition function twisted on the time step leaving the slice `0` is the trace of the
twisted Gram matrix times the `m`-th power of the transfer matrix. -/
theorem twPolyPartition_eq_trace_twGram {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) :
    twPolyPartition G R β K (cons4 (m + 1) Ms) (timeTwist 0 z) =
      (twGram G Ms R β (K := K) z * (gramSlice G Ms R β (K := K)) ^ m).trace := by
  let L : ℕ := m + 1
  let μT : Measure (ZMod L → Site3D Ms → G) := Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms
  let μS : Measure (ZMod L → Link3D Ms → G) := Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms
  have : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  have : IsProbabilityMeasure μS := by dsimp [μS]; infer_instance
  let F : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G) → ℝ := fun p ↦
    twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms p)
  have hmp := measurePreserving_sliceSplit G L Ms
  have e0 : twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 z) = ∫ p, F p ∂(μT.prod μS) := by
    unfold twPolyPartition
    rw [← hmp.map_eq, (sliceSplit G L Ms).measurableEmbedding.integral_map]
  have hFcont : Continuous F :=
    (continuous_twPolyBoltzmann G R β K _).comp (continuous_sliceSplit G L Ms)
  have hFint : Integrable F (μT.prod μS) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ p, F p ∂(μT.prod μS) = ∫ S, ∫ T, F (T, S) ∂μT ∂μS :=
    MeasureTheory.integral_prod_symm F hFint
  have e2 : (fun S : ZMod L → Link3D Ms → G ↦ ∫ T, F (T, S) ∂μT) =
      fun S ↦ ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) (S t)) *
          avgSliceFeat G R β (Γ t) (S t)) := by
    funext S
    exact integral_timelike_twPolyBoltzmann_shift G R hβ L Ms hz S
  change twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 z) = _
  rw [e0, e1, e2]
  have hint_S : ∀ Γ : ZMod L → SliceMode Ms d K,
      Integrable (fun S : ZMod L → Link3D Ms → G ↦
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) (S t)) *
          avgSliceFeat G R β (Γ t) (S t))) μS :=
    fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      (((continuous_rawSliceFeat G R β (Γ (t - 1))).comp
        ((continuous_stepShift G z (t - 1)).comp (continuous_apply t))).mul
        ((continuous_avgSliceFeat G R β (Γ t)).comp
          (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S Γ)]
  have hS_eval : ∀ Γ : ZMod L → SliceMode Ms d K,
      (∫ S : ZMod L → Link3D Ms → G,
        (∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) (S t)) *
          avgSliceFeat G R β (Γ t) (S t))) ∂μS) =
      ∏ t : ZMod L, (stepGram G Ms R β (K := K) z t) (Γ t) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G Ms)
      (fun t V ↦ rawSliceFeat G R β (Γ (t - 1)) (stepShift G z (t - 1) V) *
        avgSliceFeat G R β (Γ t) V)
      (fun t ↦ ((continuous_rawSliceFeat G R β (Γ (t - 1))).comp
        (continuous_stepShift G z (t - 1))).mul (continuous_avgSliceFeat G R β (Γ t)))]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right]
    rfl
  simp_rw [hS_eval]
  rw [cycleSum_eq_trace_chainProd
    (fun t : ZMod (m + 1) ↦ stepGram G Ms R β (K := K) z t)]
  rw [chainProd_succ']
  have h0 : stepGram G Ms R β (K := K) z (((0 : ℕ) : ZMod (m + 1))) =
      twGram G Ms R β (K := K) z := by
    rw [Nat.cast_zero]
    exact stepGram_zero G Ms R β z
  have hrest : chainProd (fun k : ℕ ↦
        stepGram G Ms R β (K := K) z (((k + 1 : ℕ)) : ZMod (m + 1))) m =
      (gramSlice G Ms R β (K := K)) ^ m := by
    rw [← chainProd_const]
    apply chainProd_congr
    intro j hj
    have hne : (((j + 1 : ℕ)) : ZMod (m + 1)) ≠ 0 := by
      intro h0'
      have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) (m + 1)).mp h0'
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    exact stepGram_of_ne G Ms R β z hne
  rw [h0, hrest]

end

end Aperanton.TwistedSliceGramAndTheTraceOfACentralShift4D
