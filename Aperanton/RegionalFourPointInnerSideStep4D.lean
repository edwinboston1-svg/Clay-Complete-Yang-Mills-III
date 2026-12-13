/-
  Aperanton.RegionalFourPointInnerSideStep4D
  In the tree gauge: the regional integral over a union of two disjoint regions of blocks is
  the integral, over the second region's bonds, of the regional integral over the first; and
  the mixed four-point inequality of a cutoff's integral over a group of blocks gives the
  four-point ratio inequality over the group and its inner side, for every nonnegative pickup
  that reads the inner side.
-/
import Aperanton.OneRungFourPointRatioEnlargement4D

/-!
# The inner-side step of the four-point ratio inequality, in the tree gauge

For a region `Λ` of blocks, `regTreeGaugeIntegral Λ h Vc W_out` is the numerator of root 898's
`regTreeGaugeCondExpect`: the integral over the region's non-tree bonds of
`kernel · Wilson · h` at the configuration `extendTreeOne (patchNonTree W_in W_out)`.

For two disjoint regions `Λ_m` (a group of shells) and `Λ_i` (its inner side), the exterior data
of `Λ_m` is GLUED from the values `W_i` on the inner side and the exterior data `W_o` of the
union (`regGlueOut`). Write `J(W_i, W_o)` for the integral of a cutoff `χ` over `Λ_m` at the
glued data. THE MIXED FOUR-POINT INEQUALITY of the group says

    J(W_i, W_o) · J(W_i', W_o') ≤ C · (J(W_i, W_o') · J(W_i', W_o))

for every two inner values and every two exterior data: it speaks of the group's own integral
only, at mixed inner and outer data, with no pickup and no integration over the inner side.

WHAT THE MODULE PROVES.

* `ISS0` (`patchNonTree_of_mem`, `patchNonTree_of_notMem`, `continuous_patchNonTree_pair`,
  `continuous_extendTreeOne_field`, `regUnionIdxEquiv`, `regGlueOut`, `regGlueOut_of_mem`,
  `regGlueOut_of_notMem`, `continuous_regGlueOut_pair`, `patchNonTree_union_eq`,
  `integral_patchNonTree_union_eq`). The glued exterior data; the patch over the union is the
  patch over `Λ_m` at the glued data; FUBINI for the non-tree bonds of a union of two disjoint
  regions.
* `ISS1` (`regTreeGaugeIntegral`, `regTreeGaugeCondExpect_eq_div`,
  `stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral`, `continuous_regTreeGaugeIntegral`,
  `regTreeGaugeIntegral_union_eq`). The regional integral; it is the one-rung integral of root
  902 over the region's non-tree links at the exterior data of the configuration; it is
  continuous in the exterior data; over a union it is the integral over the inner side's bonds
  of the integral over `Λ_m` at the glued data.
* `ISS2` (`regTreeGaugeIntegral_fourPoint_innerSide`). THE INNER-SIDE STEP: from the mixed
  four-point inequality of `χ` over `Λ_m`, for every continuous `F ≥ 0` whose value at
  `extendTreeOne (patchNonTree ...)` depends on the inner values only, the four-point ratio
  inequality of `(F · χ, χ)` over `Λ_m ∪ Λ_i` at every two exterior data, with the same `C`.
* `ISS3` (`stepSetIntegral_fourPoint_regNonTree_of_treeGauge`). A four-point inequality of the
  regional integrals at every two exterior data is the four-point inequality of root 902 over
  the region's non-tree links at every two fine configurations (so root 902's enlargement and
  its two-sided ratio form apply).

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every doubled 4D torus
`Nf = 2 Nc`, every pair of disjoint regions of blocks, every continuous `s` (a class function
in `ISS1`'s second statement and in `ISS3`), every `a`, `β`, coarse field, continuous `F`, `χ`,
real `C`.
-/

set_option autoImplicit false

namespace Aperanton.RegionalFourPointInnerSideStep4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D

noncomputable section

/-! ## Section 0 (`ISS0`). Patches, glued exterior data, Fubini -/

/-- On a non-tree link based in the region the patch is the interior value. -/
theorem patchNonTree_of_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {w : NonTreeLink4D Nc Nf} (h : fineBlock4D hNf w.1.1 ∈ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_in ⟨w, h⟩ := by
  unfold patchNonTree
  simp only [h, ↓reduceDIte]

/-- On a non-tree link based outside the region the patch is the exterior value. -/
theorem patchNonTree_of_notMem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (W_in : NonTreeIn4D Nc Nf hNf Λ → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G)
    {w : NonTreeLink4D Nc Nf} (h : fineBlock4D hNf w.1.1 ∉ Λ) :
    patchNonTree hNf Λ W_in W_out w = W_out ⟨w, h⟩ := by
  unfold patchNonTree
  simp only [h, ↓reduceDIte]

/-- The patch of non-tree values is continuous in the pair (interior, exterior). -/
theorem continuous_patchNonTree_pair (G : Type*) [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
      patchNonTree hNf Λ p.1 p.2) := by
  refine continuous_pi fun w ↦ ?_
  by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
  · have h1 : (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
          patchNonTree hNf Λ p.1 p.2 w) = fun p ↦ p.1 ⟨w, hw⟩ := by
      funext p
      exact patchNonTree_of_mem hNf Λ p.1 p.2 hw
    rw [h1]
    exact (continuous_apply (⟨w, hw⟩ : NonTreeIn4D Nc Nf hNf Λ)).comp continuous_fst
  · have h1 : (fun p : (NonTreeIn4D Nc Nf hNf Λ → G) × (NonTreeOut4D Nc Nf hNf Λ → G) ↦
          patchNonTree hNf Λ p.1 p.2 w) = fun p ↦ p.2 ⟨w, hw⟩ := by
      funext p
      exact patchNonTree_of_notMem hNf Λ p.1 p.2 hw
    rw [h1]
    exact (continuous_apply (⟨w, hw⟩ : NonTreeOut4D Nc Nf hNf Λ)).comp continuous_snd

/-- The fine field with trivial tree links is continuous in its non-tree values. -/
theorem continuous_extendTreeOne_field (G : Type*) [Group G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

/-- The interior non-tree links of two disjoint regions, as those of their union. -/
def regUnionIdxEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i) :
    NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ≃
      NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) :=
  Equiv.ofBijective
    (Sum.elim (fun x ↦ ⟨x.1, Finset.mem_union_left _ x.2⟩)
      (fun x ↦ ⟨x.1, Finset.mem_union_right _ x.2⟩))
    ⟨by
      rintro (⟨w, hm⟩ | ⟨w, hi⟩) (⟨w', hm'⟩ | ⟨w', hi'⟩) h
      · have hw : w = w' := congrArg Subtype.val h
        subst hw
        rfl
      · have hw : w = w' := congrArg Subtype.val h
        subst hw
        exact absurd hi' (Finset.disjoint_left.mp hdisj hm)
      · have hw : w = w' := congrArg Subtype.val h
        subst hw
        exact absurd hi (Finset.disjoint_left.mp hdisj hm')
      · have hw : w = w' := congrArg Subtype.val h
        subst hw
        rfl,
     by
      rintro ⟨w, h⟩
      rcases Finset.mem_union.mp h with hm | hi
      · exact ⟨Sum.inl ⟨w, hm⟩, rfl⟩
      · exact ⟨Sum.inr ⟨w, hi⟩, rfl⟩⟩

/-- The exterior data of `Λ_m`, glued from the values on `Λ_i` and the exterior data of
    `Λ_m ∪ Λ_i`. -/
def regGlueOut {G : Type*} {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) : NonTreeOut4D Nc Nf hNf Λ_m → G :=
  fun v ↦ if h : fineBlock4D hNf v.1.1.1 ∈ Λ_i then W_i ⟨v.1, h⟩
    else W_o ⟨v.1, fun hmem ↦ (Finset.mem_union.mp hmem).elim v.2 h⟩

/-- On a link based in `Λ_i` the glued data is the inner value. -/
theorem regGlueOut_of_mem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G)
    (v : NonTreeOut4D Nc Nf hNf Λ_m) (h : fineBlock4D hNf v.1.1.1 ∈ Λ_i) :
    regGlueOut hNf Λ_m Λ_i W_i W_o v = W_i ⟨v.1, h⟩ := by
  unfold regGlueOut
  simp only [h, ↓reduceDIte]

/-- On a link based outside `Λ_i` the glued data is the exterior value. -/
theorem regGlueOut_of_notMem {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G)
    (v : NonTreeOut4D Nc Nf hNf Λ_m) (h : fineBlock4D hNf v.1.1.1 ∉ Λ_i) :
    regGlueOut hNf Λ_m Λ_i W_i W_o v =
      W_o ⟨v.1, fun hmem ↦ (Finset.mem_union.mp hmem).elim v.2 h⟩ := by
  unfold regGlueOut
  simp only [h, ↓reduceDIte]

/-- The glued exterior data is continuous in the pair (inner values, exterior data). -/
theorem continuous_regGlueOut_pair (G : Type*) [TopologicalSpace G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc)) :
    Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
        (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) ↦ regGlueOut hNf Λ_m Λ_i p.1 p.2) := by
  refine continuous_pi fun v ↦ ?_
  by_cases hv : fineBlock4D hNf v.1.1.1 ∈ Λ_i
  · have h1 : (fun p : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
          (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) ↦ regGlueOut hNf Λ_m Λ_i p.1 p.2 v) =
        fun p ↦ p.1 ⟨v.1, hv⟩ := by
      funext p
      exact regGlueOut_of_mem hNf Λ_m Λ_i p.1 p.2 v hv
    rw [h1]
    exact (continuous_apply (⟨v.1, hv⟩ : NonTreeIn4D Nc Nf hNf Λ_i)).comp continuous_fst
  · have h1 : (fun p : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
          (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) ↦ regGlueOut hNf Λ_m Λ_i p.1 p.2 v) =
        fun p ↦ p.2 ⟨v.1, fun hmem ↦ (Finset.mem_union.mp hmem).elim v.2 hv⟩ := by
      funext p
      exact regGlueOut_of_notMem hNf Λ_m Λ_i p.1 p.2 v hv
    rw [h1]
    exact (continuous_apply
      (⟨v.1, fun hmem ↦ (Finset.mem_union.mp hmem).elim v.2 hv⟩ :
        NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i))).comp continuous_snd

/-- **`ISS0` (`patchNonTree_union_eq`).** The patch over the union of two regions is the patch
    over the first at the glued exterior data. -/
theorem patchNonTree_union_eq {G : Type*} {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G)
    (W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G)
    (hm : ∀ x : NonTreeIn4D Nc Nf hNf Λ_m,
      W_in ⟨x.1, Finset.mem_union_left _ x.2⟩ = W_m x)
    (hi : ∀ x : NonTreeIn4D Nc Nf hNf Λ_i,
      W_in ⟨x.1, Finset.mem_union_right _ x.2⟩ = W_i x) :
    patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o =
      patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o) := by
  funext w
  by_cases hwm : fineBlock4D hNf w.1.1 ∈ Λ_m
  · rw [patchNonTree_of_mem hNf (Λ_m ∪ Λ_i) W_in W_o (Finset.mem_union_left _ hwm),
      patchNonTree_of_mem hNf Λ_m W_m _ hwm]
    exact hm ⟨w, hwm⟩
  · rw [patchNonTree_of_notMem hNf Λ_m W_m _ hwm]
    by_cases hwi : fineBlock4D hNf w.1.1 ∈ Λ_i
    · rw [patchNonTree_of_mem hNf (Λ_m ∪ Λ_i) W_in W_o (Finset.mem_union_right _ hwi),
        regGlueOut_of_mem hNf Λ_m Λ_i W_i W_o (⟨w, hwm⟩ : NonTreeOut4D Nc Nf hNf Λ_m) hwi]
      exact hi ⟨w, hwi⟩
    · have hnu : fineBlock4D hNf w.1.1 ∉ Λ_m ∪ Λ_i :=
        fun h ↦ (Finset.mem_union.mp h).elim hwm hwi
      rw [patchNonTree_of_notMem hNf (Λ_m ∪ Λ_i) W_in W_o hnu,
        regGlueOut_of_notMem hNf Λ_m Λ_i W_i W_o (⟨w, hwm⟩ : NonTreeOut4D Nc Nf hNf Λ_m) hwi]

/-- **`ISS0` (`integral_patchNonTree_union_eq`).** FUBINI FOR THE NON-TREE BONDS OF A UNION OF
    TWO DISJOINT REGIONS OF BLOCKS. -/
theorem integral_patchNonTree_union_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {g : (NonTreeLink4D Nc Nf → G) → ℝ} (hg : Continuous g)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    (∫ W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
        g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i))) =
      ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, ∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
        g (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m) ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  have hpm : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_m) := by
    unfold nonTreeInHaar4D; infer_instance
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  let idx := regUnionIdxEquiv hNf Λ_m Λ_i hdisj
  let Θ : ((NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G)) ≃ᵐ
      (NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx)
  have hΘ : MeasurePreserving Θ
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i))
      (nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i)) := by
    unfold nonTreeInHaar4D
    exact (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ probHaar G) idx).comp
      (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ probHaar G))
  have hΘm : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (x : NonTreeIn4D Nc Nf hNf Λ_m),
      Θ (W_m, W_i) ⟨x.1, Finset.mem_union_left _ x.2⟩ = W_m x := by
    intro W_m W_i x
    change Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx
      ((Equiv.sumPiEquivProdPi
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm (W_m, W_i))
      (idx (Sum.inl x)) = W_m x
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hΘi : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (x : NonTreeIn4D Nc Nf hNf Λ_i),
      Θ (W_m, W_i) ⟨x.1, Finset.mem_union_right _ x.2⟩ = W_i x := by
    intro W_m W_i x
    change Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) ↦ G) idx
      ((Equiv.sumPiEquivProdPi
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ⊕ NonTreeIn4D Nc Nf hNf Λ_i ↦ G)).symm (W_m, W_i))
      (idx (Sum.inr x)) = W_i x
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hpatch : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G) (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G),
      patchNonTree hNf (Λ_m ∪ Λ_i) (Θ (W_m, W_i)) W_o =
        patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o) :=
    fun W_m W_i ↦ patchNonTree_union_eq hNf Λ_m Λ_i W_m W_i W_o (Θ (W_m, W_i))
      (hΘm W_m W_i) (hΘi W_m W_i)
  have hglue : Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ regGlueOut hNf Λ_m Λ_i p.2 W_o) :=
    (continuous_regGlueOut_pair G hNf Λ_m Λ_i).comp
      (continuous_snd.prodMk continuous_const)
  have hout : Continuous (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)) :=
    (continuous_patchNonTree_pair G hNf Λ_m).comp (continuous_fst.prodMk hglue)
  have hint : Integrable (fun p : (NonTreeIn4D Nc Nf hNf Λ_m → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦
      g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o)))
      ((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (hg.comp hout).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (∫ W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
        g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf (Λ_m ∪ Λ_i)))
      = ∫ p : (NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
          g (patchNonTree hNf (Λ_m ∪ Λ_i) (Θ p) W_o)
          ∂((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
        (hΘ.integral_comp' (fun W_in : NonTreeIn4D Nc Nf hNf (Λ_m ∪ Λ_i) → G ↦
          g (patchNonTree hNf (Λ_m ∪ Λ_i) W_in W_o))).symm
    _ = ∫ p : (NonTreeIn4D Nc Nf hNf Λ_m → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
          g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))
          ∂((nonTreeInHaar4D G Nc Nf hNf Λ_m).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        change g (patchNonTree hNf (Λ_m ∪ Λ_i) (Θ (p.1, p.2)) W_o) =
          g (patchNonTree hNf Λ_m p.1 (regGlueOut hNf Λ_m Λ_i p.2 W_o))
        rw [hpatch p.1 p.2]
    _ = ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, ∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
          g (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m) ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) :=
        MeasureTheory.integral_prod_symm _ hint

/-! ## Section 1 (`ISS1`). The regional integral in the tree gauge -/

/-- The regional integral of `h` over the non-tree bonds of a region in the tree gauge, at the
    exterior data `W_out`: the numerator of `regTreeGaugeCondExpect`. -/
def regTreeGaugeIntegral (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (s : G → ℝ) (a β : ℝ) (h : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
      h (extendTreeOne (patchNonTree hNf Λ W_in W_out))
    ∂(nonTreeInHaar4D G Nc Nf hNf Λ)

/-- **`ISS1` (`regTreeGaugeCondExpect_eq_div`).** The region's conditional mean is the regional
    integral over the partition integral. -/
theorem regTreeGaugeCondExpect_eq_div (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (s : G → ℝ) (a β : ℝ) (h : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) :
    regTreeGaugeCondExpect G hNf Λ s a β h Vc W_out =
      regTreeGaugeIntegral G hNf Λ s a β h Vc W_out /
        regTreeGaugePartition G hNf Λ s a β Vc W_out :=
  rfl

/-- **`ISS1` (`stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral`).** The one-rung integral
    over the non-tree links of a region is the regional integral in the tree gauge at the
    exterior data of the configuration. -/
theorem stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {h : (Link4D Nf → G) → ℝ}
    (hh_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, h (gaugeTransform4D g U) = h U)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) h Vc U =
      regTreeGaugeIntegral G hNf Λ s a β h Vc (regOutProj hNf Λ U) :=
  integral_patchLinks_regNonTree_eq_treeGauge G hNf Λ
    (f := fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U')
    (fun g hg U' ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg U' Vc,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U', hh_inv g hg U'])
    U

/-- **`ISS1` (`continuous_regTreeGaugeIntegral`).** The regional integral of a continuous
    function is continuous in the exterior data. -/
theorem continuous_regTreeGaugeIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) (Vc : Link4D Nc → G) :
    Continuous (fun W_out : NonTreeOut4D Nc Nf hNf Λ → G ↦
      regTreeGaugeIntegral G hNf Λ s a β h Vc W_out) := by
  have : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ) := by
    unfold nonTreeInHaar4D; infer_instance
  have hw : Continuous (fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * h U') :=
    ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul hh
  have hfield : Continuous (fun p : (NonTreeOut4D Nc Nf hNf Λ → G) ×
      (NonTreeIn4D Nc Nf hNf Λ → G) ↦ extendTreeOne (patchNonTree hNf Λ p.2 p.1)) :=
    (continuous_extendTreeOne_field G).comp
      ((continuous_patchNonTree_pair G hNf Λ).comp (continuous_snd.prodMk continuous_fst))
  have hcomp := hw.comp hfield
  have hpar := continuous_parametric_integral_of_continuous
    (μ := nonTreeInHaar4D G Nc Nf hNf Λ)
    (f := fun (W_out : NonTreeOut4D Nc Nf hNf Λ → G) (W_in : NonTreeIn4D Nc Nf hNf Λ → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        h (extendTreeOne (patchNonTree hNf Λ W_in W_out)))
    hcomp isCompact_univ
  simp only [Measure.restrict_univ] at hpar
  exact hpar

/-- **`ISS1` (`regTreeGaugeIntegral_union_eq`).** Over a union of two disjoint regions the
    regional integral is the integral, over the bonds of the second, of the regional integral
    over the first at the glued exterior data. -/
theorem regTreeGaugeIntegral_union_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {h : (Link4D Nf → G) → ℝ} (hh : Continuous h) (Vc : Link4D Nc → G)
    (W_o : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β h Vc W_o =
      ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G,
        regTreeGaugeIntegral G hNf Λ_m s a β h Vc (regGlueOut hNf Λ_m Λ_i W_i W_o)
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
  have hw : Continuous (fun W : NonTreeLink4D Nc Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a (extendTreeOne W) Vc *
        wilsonBoltzmann4D s β (extendTreeOne W) * h (extendTreeOne W)) :=
    (((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a Vc).mul
      (continuous_wilsonBoltzmann4D G hs β)).mul hh).comp (continuous_extendTreeOne_field G)
  exact integral_patchNonTree_union_eq G hNf Λ_m Λ_i hdisj hw W_o

/-! ## Section 2 (`ISS2`). The inner-side step -/

/-- **`ISS2` (`regTreeGaugeIntegral_fourPoint_innerSide`).** THE INNER-SIDE STEP: FROM THE MIXED
    FOUR-POINT INEQUALITY OF A CUTOFF'S INTEGRAL OVER `Λ_m`, THE FOUR-POINT RATIO INEQUALITY OF
    `(F · χ, χ)` OVER `Λ_m ∪ Λ_i`, FOR EVERY CONTINUOUS `F ≥ 0` THAT READS THE INNER VALUES
    ONLY, WITH THE SAME CONSTANT. -/
theorem regTreeGaugeIntegral_fourPoint_innerSide
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ_m Λ_i : Finset (Site4D Nc))
    (hdisj : Disjoint Λ_m Λ_i)
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F χ : (Link4D Nf → G) → ℝ} (hF : Continuous F) (hχ : Continuous χ)
    (hF0 : ∀ U : Link4D Nf → G, 0 ≤ F U)
    (hF_loc : ∀ (W_m W_m' : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W_o))) =
        F (extendTreeOne (patchNonTree hNf Λ_m W_m' (regGlueOut hNf Λ_m Λ_i W_i W_o'))))
    (Vc : Link4D Nc → G) (C : ℝ)
    (hmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o) *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o') ≤
        C * (regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W_o') *
          regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i' W_o)))
    (W_o W_o' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) :
    regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o' ≤
      C * (regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W_o' *
        regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W_o) := by
  have hpi : IsProbabilityMeasure (nonTreeInHaar4D G Nc Nf hNf Λ_i) := by
    unfold nonTreeInHaar4D; infer_instance
  -- the pickup as a function of the inner values
  obtain ⟨Fi, hFi⟩ : ∃ Fi : (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ, Fi = fun W_i ↦
      F (extendTreeOne (patchNonTree hNf Λ_m (fun _ ↦ (1 : G))
        (regGlueOut hNf Λ_m Λ_i W_i W_o))) := ⟨_, rfl⟩
  have hFi_apply : ∀ (W_m : NonTreeIn4D Nc Nf hNf Λ_m → G)
      (W_i : NonTreeIn4D Nc Nf hNf Λ_i → G) (W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) =
        Fi W_i := fun W_m W_i W ↦ by
    rw [hFi]
    exact hF_loc W_m (fun _ ↦ (1 : G)) W_i W W_o
  have hFi0 : ∀ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, 0 ≤ Fi W_i := fun W_i ↦ by
    rw [hFi]
    exact hF0 _
  have hglue_c : ∀ W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
      Continuous (fun W_i : NonTreeIn4D Nc Nf hNf Λ_i → G ↦
        regGlueOut hNf Λ_m Λ_i W_i W) := fun W ↦
    (continuous_regGlueOut_pair G hNf Λ_m Λ_i).comp
      (continuous_id.prodMk continuous_const)
  have hFic : Continuous Fi := by
    rw [hFi]
    have hc1 : Continuous (fun _ : NonTreeIn4D Nc Nf hNf Λ_i → G ↦
        (fun _ : NonTreeIn4D Nc Nf hNf Λ_m ↦ (1 : G))) := continuous_const
    have hpatch1 : Continuous (fun W_i : NonTreeIn4D Nc Nf hNf Λ_i → G ↦
        patchNonTree hNf Λ_m (fun _ ↦ (1 : G)) (regGlueOut hNf Λ_m Λ_i W_i W_o)) :=
      (continuous_patchNonTree_pair G hNf Λ_m).comp (hc1.prodMk (hglue_c W_o))
    exact hF.comp ((continuous_extendTreeOne_field G).comp hpatch1)
  -- the group's integral at the glued data
  obtain ⟨J, hJ⟩ : ∃ J : (NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G) →
      (NonTreeIn4D Nc Nf hNf Λ_i → G) → ℝ, J = fun W W_i ↦
      regTreeGaugeIntegral G hNf Λ_m s a β χ Vc (regGlueOut hNf Λ_m Λ_i W_i W) := ⟨_, rfl⟩
  have hJc : ∀ W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G, Continuous (J W) := fun W ↦ by
    rw [hJ]
    exact (continuous_regTreeGaugeIntegral G hNf Λ_m hs a β hχ Vc).comp (hglue_c W)
  have hJmix : ∀ (W_i W_i' : NonTreeIn4D Nc Nf hNf Λ_i → G)
      (W W' : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G),
      J W W_i * J W' W_i' ≤ C * (J W' W_i * J W W_i') := fun W_i W_i' W W' ↦ by
    rw [hJ]
    exact hmix W_i W_i' W W'
  -- the two integrals over the union
  have hT1 : ∀ W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
      regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β χ Vc W =
        ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, J W W_i
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦ by
    rw [hJ]
    exact regTreeGaugeIntegral_union_eq G hNf Λ_m Λ_i hdisj hs a β hχ Vc W
  have hTF : ∀ W : NonTreeOut4D Nc Nf hNf (Λ_m ∪ Λ_i) → G,
      regTreeGaugeIntegral G hNf (Λ_m ∪ Λ_i) s a β (fun U ↦ F U * χ U) Vc W =
        ∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, Fi W_i * J W W_i
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i) := fun W ↦ by
    rw [regTreeGaugeIntegral_union_eq G hNf Λ_m Λ_i hdisj hs a β
      (h := fun U ↦ F U * χ U) (hF.mul hχ) Vc W]
    refine integral_congr_ae (Eventually.of_forall fun W_i ↦ ?_)
    rw [hJ]
    change (∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) Vc *
          wilsonBoltzmann4D s β
            (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) *
          (F (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) *
            χ (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m)) =
      Fi W_i * ∫ W_m : NonTreeIn4D Nc Nf hNf Λ_m → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
            (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) Vc *
          wilsonBoltzmann4D s β
            (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W))) *
          χ (extendTreeOne (patchNonTree hNf Λ_m W_m (regGlueOut hNf Λ_m Λ_i W_i W)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_m)
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun W_m ↦ ?_)
    change _ * _ * (F (extendTreeOne (patchNonTree hNf Λ_m W_m
      (regGlueOut hNf Λ_m Λ_i W_i W))) * _) = Fi W_i * (_ * _ * _)
    rw [hFi_apply W_m W_i W]
    ring
  -- the pointwise inequality
  have hpt : ∀ z : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
      Fi z.1 * J W_o z.1 * J W_o' z.2 ≤ C * (Fi z.1 * J W_o' z.1 * J W_o z.2) := fun z ↦ by
    have h := mul_le_mul_of_nonneg_left (hJmix z.1 z.2 W_o W_o') (hFi0 z.1)
    calc Fi z.1 * J W_o z.1 * J W_o' z.2 = Fi z.1 * (J W_o z.1 * J W_o' z.2) := by ring
      _ ≤ Fi z.1 * (C * (J W_o' z.1 * J W_o z.2)) := h
      _ = C * (Fi z.1 * J W_o' z.1 * J W_o z.2) := by ring
  have hL : (∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, Fi W_i * J W_o W_i
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) *
      (∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, J W_o' W_i
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
        Fi z.1 * J W_o z.1 * J W_o' z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (MeasureTheory.integral_prod_mul (fun W_i ↦ Fi W_i * J W_o W_i) (J W_o')).symm
  have hR : (∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, Fi W_i * J W_o' W_i
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) *
      (∫ W_i : NonTreeIn4D Nc Nf hNf Λ_i → G, J W_o W_i
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ_i)) =
      ∫ z : (NonTreeIn4D Nc Nf hNf Λ_i → G) × (NonTreeIn4D Nc Nf hNf Λ_i → G),
        Fi z.1 * J W_o' z.1 * J W_o z.2
        ∂((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    (MeasureTheory.integral_prod_mul (fun W_i ↦ Fi W_i * J W_o' W_i) (J W_o)).symm
  have hintL : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ Fi z.1 * J W_o z.1 * J W_o' z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    ((((hFic.comp continuous_fst).mul ((hJc W_o).comp continuous_fst)).mul
      ((hJc W_o').comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintR : Integrable (fun z : (NonTreeIn4D Nc Nf hNf Λ_i → G) ×
      (NonTreeIn4D Nc Nf hNf Λ_i → G) ↦ Fi z.1 * J W_o' z.1 * J W_o z.2)
      ((nonTreeInHaar4D G Nc Nf hNf Λ_i).prod (nonTreeInHaar4D G Nc Nf hNf Λ_i)) :=
    ((((hFic.comp continuous_fst).mul ((hJc W_o').comp continuous_fst)).mul
      ((hJc W_o).comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hTF W_o, hT1 W_o', hTF W_o', hT1 W_o, hL, hR, ← integral_const_mul]
  exact integral_mono hintL (hintR.const_mul C) hpt

/-! ## Section 3 (`ISS3`). From the tree gauge to the fine links -/

/-- **`ISS3` (`stepSetIntegral_fourPoint_regNonTree_of_treeGauge`).** A four-point inequality of
    the regional integrals at every two exterior data is the four-point inequality of the
    one-rung integrals over the region's non-tree links at every two fine configurations. -/
theorem stepSetIntegral_fourPoint_regNonTree_of_treeGauge
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {f g : (Link4D Nf → G) → ℝ}
    (hf_inv : ∀ (γ : Site4D Nf → G), coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, f (gaugeTransform4D γ U) = f U)
    (hg_inv : ∀ (γ : Site4D Nf → G), coarseGaugeOf (Nc := Nc) γ = 1 →
      ∀ U : Link4D Nf → G, g (gaugeTransform4D γ U) = g U)
    (Vc : Link4D Nc → G) (C : ℝ)
    (hfour : ∀ W W' : NonTreeOut4D Nc Nf hNf Λ → G,
      regTreeGaugeIntegral G hNf Λ s a β f Vc W *
          regTreeGaugeIntegral G hNf Λ s a β g Vc W' ≤
        C * (regTreeGaugeIntegral G hNf Λ s a β f Vc W' *
          regTreeGaugeIntegral G hNf Λ s a β g Vc W))
    (U₁ U₀ : Link4D Nf → G) :
    stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) f Vc U₁ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) g Vc U₀ ≤
      C * (stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) f Vc U₀ *
        stepSetIntegral G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) g Vc U₁) := by
  rw [stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ hs hs_conj a β hf_inv Vc U₁,
    stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ hs hs_conj a β hg_inv Vc U₀,
    stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ hs hs_conj a β hf_inv Vc U₀,
    stepSetIntegral_regNonTree_eq_regTreeGaugeIntegral G hNf Λ hs hs_conj a β hg_inv Vc U₁]
  exact hfour _ _

end

end Aperanton.RegionalFourPointInnerSideStep4D
