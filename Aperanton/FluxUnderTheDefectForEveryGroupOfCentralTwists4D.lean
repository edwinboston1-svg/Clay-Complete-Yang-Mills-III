/-
  Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
  The twisted Gram family of a group of central twists obeys the product relation and the
  transpose law, so every sector is non-negative and doubles under its square, and the flux sum
  of the half box is under the swap defect: for a centre of any order.
-/
import Aperanton.TwistedSliceGramAndTheTraceOfACentralShift4D
import Aperanton.PositivityOfTheSectorMatrixFromTheGramRelationAndTheTranspose4D
import Aperanton.FluxUnderTheDefectFromTwoSectorFactsForAnyTwistGroup4D

set_option linter.style.header false

/-!
# The flux under the defect for every group of central twists

`CentreFluxSectorTrace4D` proves `log (1 + fluxSum) ≤ swapDefect4D` for twists that the carrier
sends to real scalars (signs). Here the same bound is proved for every finite commutative group
of central twists, with no hypothesis on the scalars: a centre of odd order is included.

* `sliceShift_mul`, `sliceShift_congr`, `sliceShift_of_one`: the algebra of the shift.
* `sum_rawSliceFeat_mul`, `sum_rawSliceFeat_mul_sliceShift`, `sum_avg_mul_raw_sliceShift`: the
  kernel `∑ Θ, raw Θ V * raw Θ W` is the product of the two half spatial weights and the
  time-like plaquette weights, and it does not change under a simultaneous central shift.
* `twGram_mul`: **the product relation** `twGram z * twGram z' = twGram (z * z') * gramSlice`.
* `twGram_eq_integral_avg`, `twGram_transpose`: **the transpose law** `(twGram z)ᵀ = twGram z⁻¹`.
* `polySector_eq_sectorTrace`, `polySector_nonneg_of_centralTwists`,
  `polySector_double_le_sq_of_centralTwists`: the truncated sectors.
* `sector_nonneg_of_centralTwists`, `sector_double_le_sq_of_centralTwists`,
  `sector_boxHalf_nonneg_of_centralTwists`, `sector_boxFull_le_sq_of_centralTwists`: the sectors.
* `log_one_add_fluxSum_le_swapDefect4D_of_centralTwists`, `fluxSum_le_of_cold_of_centralTwists`:
  **the flux is under the defect**, for every finite commutative group of central twists.
-/

namespace Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D

open Filter Topology MeasureTheory Matrix
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSectorTrace4D
open Aperanton.TwistedSliceGramAndTheTraceOfACentralShift4D
open Aperanton.ComplexCharacterSectorsOfATwistedGramFamily4D
open Aperanton.PositivityOfTheSectorMatrixFromTheGramRelationAndTheTranspose4D
open Aperanton.FluxUnderTheDefectFromTwoSectorFactsForAnyTwistGroup4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The algebra of the shift -/

section ShiftAlgebra

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sheetElt_mul (z z' : Fin 4 → G) (e : Link3D Ms) :
    sheetElt G (z * z') e = sheetElt G z e * sheetElt G z' e := by
  unfold sheetElt
  split_ifs
  · rfl
  · rw [one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sliceShift_mul (z z' : Fin 4 → G) (V : Link3D Ms → G) :
    sliceShift G z (sliceShift G z' V) = sliceShift G (z * z') V := by
  funext e
  change sheetElt G z e * (sheetElt G z' e * V e) = sheetElt G (z * z') e * V e
  rw [sheetElt_mul, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sliceShift_congr {z z' : Fin 4 → G} (h : ∀ b : Fin 3, z (Fin.succ b) = z' (Fin.succ b))
    (V : Link3D Ms → G) : sliceShift G z V = sliceShift G z' V := by
  funext e
  change sheetElt G z e * V e = sheetElt G z' e * V e
  unfold sheetElt
  rw [h e.2]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sliceShift_of_one {z : Fin 4 → G} (h : ∀ b : Fin 3, z (Fin.succ b) = 1)
    (V : Link3D Ms → G) : sliceShift G z V = V := by
  funext e
  change sheetElt G z e * V e = V e
  unfold sheetElt
  rw [h e.2, ite_self, one_mul]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma continuous_sliceShift (z : Fin 4 → G) :
    Continuous (sliceShift G z : (Link3D Ms → G) → (Link3D Ms → G)) :=
  continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

end ShiftAlgebra

/-! ## Part 2. The kernel of the slice modes and its invariance -/

section Kernel

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The kernel of the raw features: the two half spatial weights times the time-like plaquette
weights. -/
lemma sum_rawSliceFeat_mul {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (V W : Link3D Ms → G) :
    (∑ Θ : SliceMode Ms d K, rawSliceFeat G R β Θ V * rawSliceFeat G R β Θ W) =
      halfSpat3D G R β K V * halfSpat3D G R β K W *
        ∏ e : Link3D Ms, wPoly G R β K (V e * (W e)⁻¹) := by
  simp_rw [wPoly_mul_inv_eq_sum G R hβ]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  unfold rawSliceFeat
  rw [Finset.prod_mul_distrib]
  ring

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The kernel of the raw features does not change under a simultaneous central shift. -/
lemma sum_rawSliceFeat_mul_sliceShift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {z : Fin 4 → G} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (V W : Link3D Ms → G) :
    (∑ Θ : SliceMode Ms d K,
      rawSliceFeat G R β Θ (sliceShift G z V) * rawSliceFeat G R β Θ (sliceShift G z W)) =
      ∑ Θ : SliceMode Ms d K, rawSliceFeat G R β Θ V * rawSliceFeat G R β Θ W := by
  rw [sum_rawSliceFeat_mul G R hβ, sum_rawSliceFeat_mul G R hβ,
    halfSpat3D_sliceShift G R β K hz, halfSpat3D_sliceShift G R β K hz]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hg : sliceShift G z V e * (sliceShift G z W e)⁻¹ =
      sheetElt G z e * (V e * (W e)⁻¹) * (sheetElt G z e)⁻¹ := by
    change sheetElt G z e * V e * (sheetElt G z e * W e)⁻¹ = _
    group
  rw [hg, wPoly_conj]

omit [T2Space G] in
/-- The sum over the modes of an averaged feature times a raw feature, as one integral over the
gauge transformations. -/
lemma sum_avg_mul_raw_eq_integral {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (V W : Link3D Ms → G) :
    (∑ Θ : SliceMode Ms d K, avgSliceFeat G R β Θ V * rawSliceFeat G R β Θ W) =
      ∫ g : Site3D Ms → G, (∑ Θ : SliceMode Ms d K,
        rawSliceFeat G R β Θ (gauge3D g V) * rawSliceFeat G R β Θ W) ∂(siteHaar3D G Ms) := by
  have hint : ∀ Θ : SliceMode Ms d K, Integrable (fun g : Site3D Ms → G ↦
      rawSliceFeat G R β Θ (gauge3D g V) * rawSliceFeat G R β Θ W) (siteHaar3D G Ms) :=
    fun Θ ↦ (((continuous_rawSliceFeat G R β Θ).comp ((continuous_gauge3D_pair G).comp
      (continuous_id.prodMk continuous_const))).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Θ _ ↦ hint Θ)]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  unfold avgSliceFeat
  rw [MeasureTheory.integral_mul_const]

omit [T2Space G] in
/-- The mixed kernel does not change under a simultaneous central shift. -/
lemma sum_avg_mul_raw_sliceShift {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {z : Fin 4 → G} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (V W : Link3D Ms → G) :
    (∑ Θ : SliceMode Ms d K,
      avgSliceFeat G R β Θ (sliceShift G z V) * rawSliceFeat G R β Θ (sliceShift G z W)) =
      ∑ Θ : SliceMode Ms d K, avgSliceFeat G R β Θ V * rawSliceFeat G R β Θ W := by
  rw [sum_avg_mul_raw_eq_integral, sum_avg_mul_raw_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [gauge3D_sliceShift G hz]
  exact sum_rawSliceFeat_mul_sliceShift G R hβ hz (gauge3D g V) W

end Kernel

/-! ## Part 3. The product relation -/

section Relation

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [T2Space G] in
/-- A finite sum of products of two integrals over the slice is one double integral. -/
lemma sum_integral_mul_integral_slice {ι : Type*} [Fintype ι]
    (a b : ι → (Link3D Ms → G) → ℝ) (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) :
    (∑ i, (∫ V, a i V ∂(sliceHaar3D G Ms)) * (∫ W, b i W ∂(sliceHaar3D G Ms))) =
      ∫ V, (∫ W, (∑ i, a i V * b i W) ∂(sliceHaar3D G Ms)) ∂(sliceHaar3D G Ms) := by
  have hinner : ∀ V : Link3D Ms → G, (∫ W, (∑ i, a i V * b i W) ∂(sliceHaar3D G Ms)) =
      ∑ i, a i V * ∫ W, b i W ∂(sliceHaar3D G Ms) := by
    intro V
    have hint : ∀ i, Integrable (fun W : Link3D Ms → G ↦ a i V * b i W) (sliceHaar3D G Ms) :=
      fun i ↦ (continuous_const.mul (hb i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
    exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_const_mul _ _
  simp_rw [hinner]
  have hint2 : ∀ i, Integrable (fun V : Link3D Ms → G ↦
      a i V * ∫ W, b i W ∂(sliceHaar3D G Ms)) (sliceHaar3D G Ms) :=
    fun i ↦ ((ha i).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint2 i)]
  exact Finset.sum_congr rfl fun i _ ↦ (MeasureTheory.integral_mul_const _ _).symm

/-- **The product relation of the twisted Gram family.** -/
theorem twGram_mul {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (z : Fin 4 → G) {z' : Fin 4 → G}
    (hz' : ∀ b : Fin 3, z' (Fin.succ b) ∈ Subgroup.center G) :
    twGram G Ms R β (K := K) z * twGram G Ms R β (K := K) z' =
      twGram G Ms R β (K := K) (z * z') * gramSlice G Ms R β (K := K) := by
  ext Γ Δ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hmp := measurePreserving_sliceShift G (Ms := Ms) z'
  have h1 : ∀ Θ : SliceMode Ms d K, twGram G Ms R β z Γ Θ =
      ∫ V, rawSliceFeat G R β Γ (sliceShift G (z * z') V) *
        avgSliceFeat G R β Θ (sliceShift G z' V) ∂(sliceHaar3D G Ms) := by
    intro Θ
    have hcont : Continuous (fun V : Link3D Ms → G ↦
        rawSliceFeat G R β Γ (sliceShift G z V) * avgSliceFeat G R β Θ V) :=
      ((continuous_rawSliceFeat G R β Γ).comp (continuous_sliceShift G z)).mul
        (continuous_avgSliceFeat G R β Θ)
    have hmap := integral_map (μ := sliceHaar3D G Ms) hmp.measurable.aemeasurable
      (f := fun V : Link3D Ms → G ↦
        rawSliceFeat G R β Γ (sliceShift G z V) * avgSliceFeat G R β Θ V)
      (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    simp_rw [sliceShift_mul] at hmap
    exact hmap
  have h2 : ∀ Θ : SliceMode Ms d K, twGram G Ms R β z' Θ Δ =
      ∫ W, rawSliceFeat G R β Θ (sliceShift G z' W) * avgSliceFeat G R β Δ W
        ∂(sliceHaar3D G Ms) := fun Θ ↦ rfl
  have h3 : ∀ Θ : SliceMode Ms d K, twGram G Ms R β (z * z') Γ Θ =
      ∫ V, rawSliceFeat G R β Γ (sliceShift G (z * z') V) * avgSliceFeat G R β Θ V
        ∂(sliceHaar3D G Ms) := fun Θ ↦ rfl
  have h4 : ∀ Θ : SliceMode Ms d K, gramSlice G Ms R β Θ Δ =
      ∫ W, rawSliceFeat G R β Θ W * avgSliceFeat G R β Δ W ∂(sliceHaar3D G Ms) :=
    fun Θ ↦ (integral_raw_mul_avg_eq_gramSlice G Ms R β Θ Δ).symm
  simp_rw [h1, h2, h3, h4]
  rw [sum_integral_mul_integral_slice G
      (fun Θ V ↦ rawSliceFeat G R β Γ (sliceShift G (z * z') V) *
        avgSliceFeat G R β Θ (sliceShift G z' V))
      (fun Θ W ↦ rawSliceFeat G R β Θ (sliceShift G z' W) * avgSliceFeat G R β Δ W)
      (fun Θ ↦ ((continuous_rawSliceFeat G R β Γ).comp (continuous_sliceShift G (z * z'))).mul
        ((continuous_avgSliceFeat G R β Θ).comp (continuous_sliceShift G z')))
      (fun Θ ↦ ((continuous_rawSliceFeat G R β Θ).comp (continuous_sliceShift G z')).mul
        (continuous_avgSliceFeat G R β Δ)),
    sum_integral_mul_integral_slice G
      (fun Θ V ↦ rawSliceFeat G R β Γ (sliceShift G (z * z') V) * avgSliceFeat G R β Θ V)
      (fun Θ W ↦ rawSliceFeat G R β Θ W * avgSliceFeat G R β Δ W)
      (fun Θ ↦ ((continuous_rawSliceFeat G R β Γ).comp (continuous_sliceShift G (z * z'))).mul
        (continuous_avgSliceFeat G R β Θ))
      (fun Θ ↦ (continuous_rawSliceFeat G R β Θ).mul (continuous_avgSliceFeat G R β Δ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
  dsimp only
  have hk := sum_avg_mul_raw_sliceShift G R (K := K) hβ hz' V W
  calc (∑ Θ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (sliceShift G (z * z') V) *
          avgSliceFeat G R β Θ (sliceShift G z' V) *
          (rawSliceFeat G R β Θ (sliceShift G z' W) * avgSliceFeat G R β Δ W))
      = rawSliceFeat G R β Γ (sliceShift G (z * z') V) * avgSliceFeat G R β Δ W *
          ∑ Θ : SliceMode Ms d K, avgSliceFeat G R β Θ (sliceShift G z' V) *
            rawSliceFeat G R β Θ (sliceShift G z' W) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Θ _ ↦ by ring
    _ = rawSliceFeat G R β Γ (sliceShift G (z * z') V) * avgSliceFeat G R β Δ W *
          ∑ Θ : SliceMode Ms d K, avgSliceFeat G R β Θ V * rawSliceFeat G R β Θ W := by
        rw [hk]
    _ = ∑ Θ : SliceMode Ms d K,
        rawSliceFeat G R β Γ (sliceShift G (z * z') V) * avgSliceFeat G R β Θ V *
          (rawSliceFeat G R β Θ W * avgSliceFeat G R β Δ W) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Θ _ ↦ by ring

end Relation

/-! ## Part 4. The transpose law -/

section Transpose

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [T2Space G] [SecondCountableTopology G] in
/-- The twisted Gram matrix reads the twist on its spatial components only. -/
lemma twGram_congr {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z z' : Fin 4 → G}
    (h : ∀ b : Fin 3, z (Fin.succ b) = z' (Fin.succ b)) :
    twGram G Ms R β (K := K) z = twGram G Ms R β (K := K) z' := by
  ext Γ Δ
  change (∫ V : Link3D Ms → G, rawSliceFeat G R β Γ (sliceShift G z V) *
      avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)) =
    ∫ V : Link3D Ms → G, rawSliceFeat G R β Γ (sliceShift G z' V) *
      avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)
  simp_rw [sliceShift_congr G h]

/-- The twisted Gram matrix with both features averaged over the gauge transformations. -/
lemma twGram_eq_integral_avg {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (Γ Δ : SliceMode Ms d K) :
    twGram G Ms R β z Γ Δ =
      ∫ V : Link3D Ms → G, avgSliceFeat G R β Γ (sliceShift G z V) *
        avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms) := by
  change (∫ V : Link3D Ms → G, rawSliceFeat G R β Γ (sliceShift G z V) *
      avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)) = _
  have hinv : ∀ h : Site3D Ms → G,
      (∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ (sliceShift G z V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)) =
      ∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ (gauge3D h (sliceShift G z V)) * avgSliceFeat G R β Δ V
          ∂(sliceHaar3D G Ms) := by
    intro h
    let me := (gaugeHomeomorph3D G (M := Ms) h).toMeasurableEquiv
    have hmp : MeasurePreserving me (sliceHaar3D G Ms) (sliceHaar3D G Ms) :=
      measurePreserving_gauge3D G (M := Ms) h
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change rawSliceFeat G R β Γ (sliceShift G z (gauge3D h V)) *
      avgSliceFeat G R β Δ (gauge3D h V) = _
    rw [avgSliceFeat_gauge3D G R β Δ h V, ← gauge3D_sliceShift G hz]
  have hconst_int :
      (∫ V : Link3D Ms → G,
        rawSliceFeat G R β Γ (sliceShift G z V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)) =
      ∫ h : Site3D Ms → G,
        (∫ V : Link3D Ms → G,
          rawSliceFeat G R β Γ (gauge3D h (sliceShift G z V)) * avgSliceFeat G R β Δ V
            ∂(sliceHaar3D G Ms)) ∂(siteHaar3D G Ms) := by
    simp_rw [← hinv]
    simp
  rw [hconst_int]
  have hcont_prod : Continuous (fun p : (Site3D Ms → G) × (Link3D Ms → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 (sliceShift G z p.2)) * avgSliceFeat G R β Δ p.2) :=
    ((continuous_rawSliceFeat G R β Γ).comp ((continuous_gauge3D_pair G).comp
      (continuous_fst.prodMk ((continuous_sliceShift G z).comp continuous_snd)))).mul
      ((continuous_avgSliceFeat G R β Δ).comp continuous_snd)
  have hint_prod : Integrable (fun p : (Site3D Ms → G) × (Link3D Ms → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 (sliceShift G z p.2)) * avgSliceFeat G R β Δ p.2)
      ((siteHaar3D G Ms).prod (sliceHaar3D G Ms)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]
  rfl

/-- **The transpose law of the twisted Gram family.** -/
theorem twGram_transpose {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) :
    (twGram G Ms R β (K := K) z)ᵀ = twGram G Ms R β (K := K) z⁻¹ := by
  have hzi : ∀ b : Fin 3, z⁻¹ (Fin.succ b) ∈ Subgroup.center G := fun b ↦ by
    rw [Pi.inv_apply]
    exact Subgroup.inv_mem _ (hz b)
  ext Γ Δ
  rw [Matrix.transpose_apply, twGram_eq_integral_avg G R β hz Δ Γ,
    twGram_eq_integral_avg G R β hzi Γ Δ]
  have hmp := measurePreserving_sliceShift G (Ms := Ms) z
  have hcont : Continuous (fun W : Link3D Ms → G ↦
      avgSliceFeat G R β Γ (sliceShift G z⁻¹ W) * avgSliceFeat G R β Δ W) :=
    ((continuous_avgSliceFeat G R β Γ).comp (continuous_sliceShift G z⁻¹)).mul
      (continuous_avgSliceFeat G R β Δ)
  have hmap := integral_map (μ := sliceHaar3D G Ms) hmp.measurable.aemeasurable
    (f := fun W : Link3D Ms → G ↦
      avgSliceFeat G R β Γ (sliceShift G z⁻¹ W) * avgSliceFeat G R β Δ W)
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [sliceShift_mul, inv_mul_cancel, sliceShift_of_one G (z := (1 : Fin 4 → G)) (fun _ ↦ rfl),
    mul_comm]

end Transpose

/-! ## Part 5. The sectors of a group of central twists -/

section Sectors

variable {A : Type*} [AddCommGroup A] [Fintype A]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype A] in
lemma twist_zero_of_add {τ : A → Fin 4 → G}
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (b : Fin 3) : τ 0 (Fin.succ b) = 1 := by
  have h := hadd 0 0 b
  rw [add_zero] at h
  have h' : τ 0 (Fin.succ b) * τ 0 (Fin.succ b) = τ 0 (Fin.succ b) * 1 := by
    rw [mul_one]
    exact h.symm
  exact mul_left_cancel h'

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype A] in
lemma twist_neg_of_add {τ : A → Fin 4 → G}
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (a : A) (b : Fin 3) : τ (-a) (Fin.succ b) = (τ a (Fin.succ b))⁻¹ := by
  have h := hadd a (-a) b
  rw [add_neg_cancel, twist_zero_of_add G hadd] at h
  exact eq_inv_of_mul_eq_one_right h.symm

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

omit [Fintype A] in
/-- The product relation on the family of a group of central twists. -/
lemma twGram_family_mul {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (a b : A) :
    twGram G Ms R β (K := K) (τ a) * twGram G Ms R β (K := K) (τ b) =
      twGram G Ms R β (K := K) (τ (a + b)) * gramSlice G Ms R β (K := K) := by
  rw [twGram_mul G R hβ (τ a) (hτc b)]
  congr 1
  exact twGram_congr G R β (fun c ↦ by rw [Pi.mul_apply, hadd])

omit [Fintype A] in
/-- The transpose law on the family of a group of central twists. -/
lemma twGram_family_transpose {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (a : A) :
    (twGram G Ms R β (K := K) (τ a))ᵀ = twGram G Ms R β (K := K) (τ (-a)) := by
  rw [twGram_transpose G R β (hτc a)]
  exact twGram_congr G R β (fun c ↦ by rw [Pi.inv_apply, twist_neg_of_add G hadd])

/-- The truncated sector is the sector of the twisted Gram family. -/
lemma polySector_eq_sectorTrace {d K : ℕ} [DecidableEq (SliceMode Ms d K)]
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {m : ℕ} (hL : L = m + 1)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (ψ : AddChar A ℂ) :
    polySector G R β K (cons4 L Ms) τ ψ =
      sectorTrace (gramSlice G Ms R β (K := K)) (fun a ↦ twGram G Ms R β (K := K) (τ a)) m ψ := by
  subst hL
  unfold polySector sectorTrace
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [twPolyPartition_eq_trace_twGram G R hβ m Ms (hτc a), Matrix.trace_mul_comm]

/-- The truncated sector of a group of central twists is not negative, on every time side. -/
lemma polySector_nonneg_of_centralTwists {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) : 0 ≤ polySector G R β K (cons4 L Ms) τ ψ := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [polySector_eq_sectorTrace G R hβ L hm hτc ψ]
  exact sectorTrace_nonneg_of_transpose (fun a b ↦ twGram_family_mul G R hβ hτc hadd a b)
    (fun a ↦ twGram_family_transpose G R β hτc hadd a) (gramSlice_posSemidef G R β) ψ m

/-- The truncated sector at the doubled time is at most its square. -/
lemma polySector_double_le_sq_of_centralTwists {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) :
    polySector G R β K (cons4 L2 Ms) τ ψ ≤ (polySector G R β K (cons4 L Ms) τ ψ) ^ 2 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have hm2 : L2 = (2 * m + 1) + 1 := by omega
  rw [polySector_eq_sectorTrace G R hβ L2 hm2 hτc ψ,
    polySector_eq_sectorTrace G R hβ L hm hτc ψ]
  exact sectorTrace_double_le_sq_of_transpose
    (fun a b ↦ twGram_family_mul G R hβ hτc hadd a b)
    (fun a ↦ twGram_family_transpose G R β hτc hadd a) (gramSlice_posSemidef G R β) ψ m

/-- **A sector of a group of central twists is not negative**, at every coupling `β ≥ 0` and on
every time side. -/
theorem sector_nonneg_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) : 0 ≤ sector G (charPlaq G R) β (cons4 L Ms) τ ψ := by
  have h := tendsto_polySector G R hβ (cons4 L Ms) τ ψ
  have hnn := ge_of_tendsto' h
    (fun K ↦ polySector_nonneg_of_centralTwists G R (K := K) hβ L hτc hadd ψ)
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hnn

/-- **The doubling**: the sector at the doubled time is at most the square of the sector, over
the same slice, at every coupling `β ≥ 0`. -/
theorem sector_double_le_sq_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L2 Ms) τ ψ ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 2 := by
  have hc : (Fintype.card (Plaquette4D (cons4 L2 Ms)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) := by
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    rw [h2]
    push_cast
    ring
  have h1 := tendsto_polySector G R hβ (cons4 L Ms) τ ψ
  have h2' := tendsto_polySector G R hβ (cons4 L2 Ms) τ ψ
  have hle := le_of_tendsto_of_tendsto' h2' (h1.pow 2)
    (fun K ↦ polySector_double_le_sq_of_centralTwists G R (K := K) hβ L h2 hτc hadd ψ)
  have he : Real.exp ((Fintype.card (Plaquette4D (cons4 L2 Ms)) : ℝ) * (β * ((d : ℝ) + 1))) =
      (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1)))) ^ 2 := by
    rw [hc, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, mul_pow] at hle
  exact le_of_mul_le_mul_left hle (pow_pos (Real.exp_pos _) 2)

end Sectors

/-! ## Part 6. On the kernel's boxes: the flux is under the defect -/

section Boxes

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- A sector of the half box is not negative, at every side. -/
theorem sector_boxHalf_nonneg_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) : 0 ≤ sector G (charPlaq G R) β (boxHalf4D L) τ ψ := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  rw [sector_congr_sides G (boxHalf4D_eq_cons4 L) (charPlaq G R) β τ ψ]
  exact sector_nonneg_of_centralTwists G R hβ L (fun _ ↦ 2 * L) hτc hadd ψ

/-- A sector of the full box is at most the square of the sector of the half box. -/
theorem sector_boxFull_le_sq_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    {τ : A → Fin 4 → G} (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3), τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (boxFull4D L) τ ψ ≤
      (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2 := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  rw [sector_congr_sides G (boxFull4D_eq_cons4 L) (charPlaq G R) β τ ψ,
    sector_congr_sides G (boxHalf4D_eq_cons4 L) (charPlaq G R) β τ ψ]
  exact sector_double_le_sq_of_centralTwists G R hβ L rfl (fun _ ↦ 2 * L) hτc hadd ψ

/-- **THE FLUX IS UNDER THE DEFECT, FOR EVERY GROUP OF CENTRAL TWISTS**: the logarithm of one
plus the sum of the flux ratios of the half box is at most the swap defect, at every coupling
`β ≥ 0` and every side, with no hypothesis on the scalars by which the carrier represents the
twists. -/
theorem log_one_add_fluxSum_le_swapDefect4D_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b)) :
    Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) ≤
      swapDefect4D G (charPlaq G R) β L :=
  log_one_add_fluxSum_le_swapDefect4D_of_sector_facts G (continuous_charPlaq G R) hβ L hτ0
    (fun ψ ↦ sector_boxFull_le_sq_of_centralTwists G R hβ L hτc hadd ψ)
    (fun ψ ↦ sector_boxHalf_nonneg_of_centralTwists G R hβ L hτc hadd ψ)

/-- In a cold box the sum of the flux ratios of the half box is at most `exp (1/80) - 1`, for
every group of central twists. -/
theorem fluxSum_le_of_cold_of_centralTwists {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hadd : ∀ a a' (b : Fin 3),
      τ (a + a') (Fin.succ b) = τ a (Fin.succ b) * τ a' (Fin.succ b))
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 80) :
    fluxSum G (charPlaq G R) β (boxHalf4D L) τ ≤ Real.exp (1 / 80) - 1 :=
  fluxSum_le_of_cold_of_sector_facts G (continuous_charPlaq G R) hβ L hτ0
    (fun ψ ↦ sector_boxFull_le_sq_of_centralTwists G R hβ L hτc hadd ψ)
    (fun ψ ↦ sector_boxHalf_nonneg_of_centralTwists G R hβ L hτc hadd ψ) hcold

end Boxes

end

end Aperanton.FluxUnderTheDefectForEveryGroupOfCentralTwists4D
