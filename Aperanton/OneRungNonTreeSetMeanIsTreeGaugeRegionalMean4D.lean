/-
  Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
  The one-rung conditional mean over the NON-TREE links of a region of blocks, every other fine
  link held fixed, is the region's conditional mean in the tree gauge, at the exterior data
  `treeGaugeFixedNonTree U` restricted to the outside of the region.
-/
import Aperanton.PyramidFinestSliceIntegratedWeight4D

/-!
# The one-rung mean over the non-tree links of a region is the regional mean in the tree gauge

Roots 894 and 896 put two one-rung objects under the pyramid's mean: `stepSetCondExpect S F Vc U`
and `stepSetPartition S Vc U`, for a set `S` of fine links. Root 852's region form and the shell
rule are statements about the integral over the non-tree bonds of a region of blocks, in the
tree gauge, at exterior data `W_out`. This module ties the two, for the set
`regNonTreeLinkSet hNf Λ` of the non-tree links based in the blocks of `Λ`.

WHAT THE MODULE PROVES.

* `ONT0` (`regNonTreeLinkSet`, `regNonTreeIdxEquiv`, `regOutProj`). The non-tree links based
  in the blocks of a region; they are root 852's `NonTreeIn4D`; the tree-gauge values of the
  non-tree links outside the region.
* `ONT1` (`regTreeGaugeInEquiv`, `regTreeGaugeInEquiv_apply`,
  `measurePreserving_regTreeGaugeInEquiv`). For a gauge function `g`, the map
  `u ↦ (x ↦ g(source) · u(x) · g(target)⁻¹)` from the values on `regNonTreeLinkSet` to the values
  on `NonTreeIn4D` preserves the product Haar measure.
* `ONT2` (`treeGaugeFixedNonTree_patchLinks_regNonTree`,
  `integral_patchLinks_regNonTree_eq_treeGauge`). THE REDUCTION: for a function `f` of the fine
  configuration that is invariant under the gauge turns inside the blocks, and every `U`,

      ∫ f(patch u U) du  =  ∫ f(extendTreeOne (patchNonTree W_in (regOutProj U))) dW_in,

  the left integral over the values on `regNonTreeLinkSet hNf Λ`, the right one over
  `NonTreeIn4D` with its product Haar measure.
* `ONT3` (`regTreeGaugePartition`, `regTreeGaugeCondExpect`,
  `stepSetPartition_regNonTree_eq_treeGauge`, `stepSetCondExpect_regNonTree_eq_treeGauge`).
  For a class function `s` and a pickup `F` invariant under the gauge turns inside the blocks:

      stepSetPartition (regNonTreeLinkSet hNf Λ) Vc U = regTreeGaugePartition Vc (regOutProj U),
      stepSetCondExpect (regNonTreeLinkSet hNf Λ) F Vc U =
        regTreeGaugeCondExpect F Vc (regOutProj U).

THE DOMAIN OF THE THEOREMS. Every compact group with its Haar measure, every doubled 4D torus
`Nf = 2 Nc`, every region `Λ` of blocks, every gauge function, every configuration `U`
(its tree links are not asked to be trivial); in `ONT3` every continuous class function `s`,
every `a`, `β`, coarse field `Vc`, and every `F` invariant under the gauge turns that are
trivial at the block origins.
-/

set_option autoImplicit false

namespace Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D

noncomputable section

/-! ## Section 0 (`ONT0`). The non-tree links of a region -/

/-- The non-tree fine links based in the blocks of a region `Λ`. -/
def regNonTreeLinkSet {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (e : Link4D Nf) : Prop :=
  e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧ fineBlock4D hNf e.1 ∈ Λ

instance instDecidablePredRegNonTreeLinkSet {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    DecidablePred (regNonTreeLinkSet hNf Λ) :=
  fun e ↦ inferInstanceAs
    (Decidable (e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) ∧ fineBlock4D hNf e.1 ∈ Λ))

/-- The links of `regNonTreeLinkSet hNf Λ` are root 852's interior non-tree links. -/
def regNonTreeIdxEquiv {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) :
    NonTreeIn4D Nc Nf hNf Λ ≃ Subtype (regNonTreeLinkSet hNf Λ) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tree-gauge values of the non-tree links outside a region. -/
def regOutProj {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (U : Link4D Nf → G) : NonTreeOut4D Nc Nf hNf Λ → G :=
  fun v ↦ treeGaugeFixedNonTree hNf U v.1

/-! ## Section 1 (`ONT1`). The change of variables -/

/-- The change of variables from the values on `regNonTreeLinkSet hNf Λ` to the values on the
    interior non-tree links: `u ↦ (x ↦ g(source) · u(x) · g(target)⁻¹)`. -/
def regTreeGaugeInEquiv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (g : Site4D Nf → G) :
    (Subtype (regNonTreeLinkSet hNf Λ) → G) ≃ᵐ (NonTreeIn4D Nc Nf hNf Λ → G) :=
  (MeasurableEquiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ G)
    (regNonTreeIdxEquiv hNf Λ).symm).trans
    (MeasurableEquiv.piCongrRight fun x : NonTreeIn4D Nc Nf hNf Λ ↦
      (MeasurableEquiv.mulLeft (g x.1.1.1)).trans
        (MeasurableEquiv.mulRight (g (shiftSite4D x.1.1.1 x.1.1.2))⁻¹))

/-- **`ONT1` (`regTreeGaugeInEquiv_apply`).** The change of variables at an interior non-tree
    link. -/
theorem regTreeGaugeInEquiv_apply (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (g : Site4D Nf → G)
    (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (x : NonTreeIn4D Nc Nf hNf Λ) :
    regTreeGaugeInEquiv G hNf Λ g u x =
      g x.1.1.1 * u (regNonTreeIdxEquiv hNf Λ x) * (g (shiftSite4D x.1.1.1 x.1.1.2))⁻¹ := by
  have h : Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ G)
      (regNonTreeIdxEquiv hNf Λ).symm u x = u (regNonTreeIdxEquiv hNf Λ x) :=
    Equiv.piCongrLeft_apply_apply (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ G)
      (regNonTreeIdxEquiv hNf Λ).symm u (regNonTreeIdxEquiv hNf Λ x)
  change g x.1.1.1 * (Equiv.piCongrLeft (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ G)
      (regNonTreeIdxEquiv hNf Λ).symm u x) * (g (shiftSite4D x.1.1.1 x.1.1.2))⁻¹ = _
  rw [h]

/-- **`ONT1` (`measurePreserving_regTreeGaugeInEquiv`).** The change of variables preserves the
    product Haar measure. -/
theorem measurePreserving_regTreeGaugeInEquiv (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc)) (g : Site4D Nf → G) :
    MeasurePreserving (regTreeGaugeInEquiv G hNf Λ g)
      (Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G))
      (nonTreeInHaar4D G Nc Nf hNf Λ) := by
  have h1 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar G) (regNonTreeIdxEquiv hNf Λ).symm
  have h2 := MeasureTheory.measurePreserving_pi
    (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar G)
    (fun _ : NonTreeIn4D Nc Nf hNf Λ ↦ probHaar G)
    (fun x : NonTreeIn4D Nc Nf hNf Λ ↦
      measurePreserving_bilateral_mul G (g x.1.1.1) (g (shiftSite4D x.1.1.1 x.1.1.2))⁻¹)
  unfold nonTreeInHaar4D
  exact h2.comp h1

/-! ## Section 2 (`ONT2`). The reduction to the tree gauge -/

/-- **`ONT2` (`treeGaugeFixedNonTree_patchLinks_regNonTree`).** The tree-gauge non-tree values
    of a configuration patched on `regNonTreeLinkSet hNf Λ`: inside the region the patched
    values after the change of variables, outside it the tree-gauge values of the configuration. -/
theorem treeGaugeFixedNonTree_patchLinks_regNonTree (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (u : Subtype (regNonTreeLinkSet hNf Λ) → G) (U : Link4D Nf → G) :
    intraBlockTreeGauge hNf (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
        intraBlockTreeGauge hNf U ∧
    treeGaugeFixedNonTree hNf (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
      patchNonTree hNf Λ (regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U) u)
        (regOutProj hNf Λ U) := by
  have htree : intraBlockTreeGauge hNf (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
      intraBlockTreeGauge hNf U :=
    intraBlockTreeGauge_eq_of_tree_eq hNf fun e he ↦
      patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u U fun hS ↦ hS.1 he
  refine ⟨htree, ?_⟩
  funext w
  have hL : treeGaugeFixedNonTree hNf (patchLinks (regNonTreeLinkSet hNf Λ) u U) w =
      intraBlockTreeGauge hNf U w.1.1 * patchLinks (regNonTreeLinkSet hNf Λ) u U w.1 *
        (intraBlockTreeGauge hNf U (shiftSite4D w.1.1 w.1.2))⁻¹ := by
    unfold treeGaugeFixedNonTree gaugeTransform4D
    rw [htree]
  rw [hL]
  by_cases hw : fineBlock4D hNf w.1.1 ∈ Λ
  · have hS : regNonTreeLinkSet hNf Λ w.1 := ⟨w.2, hw⟩
    rw [patchLinks_of_pos (regNonTreeLinkSet hNf Λ) u U hS]
    unfold patchNonTree
    simp only [hw, ↓reduceDIte]
    rw [regTreeGaugeInEquiv_apply]
    rfl
  · have hS : ¬ regNonTreeLinkSet hNf Λ w.1 := fun h ↦ hw h.2
    rw [patchLinks_of_neg (regNonTreeLinkSet hNf Λ) u U hS]
    unfold patchNonTree
    simp only [hw, ↓reduceDIte]
    rfl

/-- **`ONT2` (`integral_patchLinks_regNonTree_eq_treeGauge`).** THE REDUCTION TO THE TREE GAUGE:
    FOR A FUNCTION OF THE FINE CONFIGURATION THAT IS INVARIANT UNDER THE GAUGE TURNS INSIDE THE
    BLOCKS, THE INTEGRAL OVER THE NON-TREE LINKS OF A REGION, THE OTHER LINKS FIXED, IS THE
    INTEGRAL OVER THE REGION'S NON-TREE BONDS IN THE TREE GAUGE AT THE EXTERIOR DATA
    `regOutProj hNf Λ U`. -/
theorem integral_patchLinks_regNonTree_eq_treeGauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {f : (Link4D Nf → G) → ℝ}
    (hf_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, f (gaugeTransform4D g U) = f U)
    (U : Link4D Nf → G) :
    (∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        f (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G))) =
      ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
        f (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U)))
        ∂(nonTreeInHaar4D G Nc Nf hNf Λ) := by
  have hmp := measurePreserving_regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U)
  have hpt : ∀ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
      f (patchLinks (regNonTreeLinkSet hNf Λ) u U) =
        f (extendTreeOne (patchNonTree hNf Λ
          (regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U) u)
          (regOutProj hNf Λ U))) := by
    intro u
    obtain ⟨htree, hW⟩ := treeGaugeFixedNonTree_patchLinks_regNonTree G hNf Λ u U
    have hrec := (treeGaugeFixedNonTree_props G hNf).2.2.2
      (patchLinks (regNonTreeLinkSet hNf Λ) u U)
    rw [htree, hW] at hrec
    have hinv := hf_inv (intraBlockTreeGauge hNf U)
      (coarseGaugeOf_intraBlockTreeGauge hNf U) (patchLinks (regNonTreeLinkSet hNf Λ) u U)
    rw [← hinv, hrec]
  calc (∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
        f (patchLinks (regNonTreeLinkSet hNf Λ) u U)
        ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)))
      = ∫ u : Subtype (regNonTreeLinkSet hNf Λ) → G,
          f (extendTreeOne (patchNonTree hNf Λ
            (regTreeGaugeInEquiv G hNf Λ (intraBlockTreeGauge hNf U) u)
            (regOutProj hNf Λ U)))
          ∂(Measure.pi (fun _ : Subtype (regNonTreeLinkSet hNf Λ) ↦ probHaar G)) :=
        integral_congr_ae (Eventually.of_forall hpt)
    _ = ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
          f (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U)))
          ∂(nonTreeInHaar4D G Nc Nf hNf Λ) :=
        hmp.integral_comp' (fun W_in : NonTreeIn4D Nc Nf hNf Λ → G ↦
          f (extendTreeOne (patchNonTree hNf Λ W_in (regOutProj hNf Λ U))))

/-! ## Section 3 (`ONT3`). The two one-rung objects in the tree gauge -/

/-- The region's partition integral in the tree gauge at exterior data `W_out`. -/
def regTreeGaugePartition (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (s : G → ℝ) (a β : ℝ) (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  ∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
    stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
        (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
      wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out))
    ∂(nonTreeInHaar4D G Nc Nf hNf Λ)

/-- The region's conditional mean in the tree gauge at exterior data `W_out`. -/
def regTreeGaugeCondExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    (s : G → ℝ) (a β : ℝ) (F : (Link4D Nf → G) → ℝ)
    (Vc : Link4D Nc → G) (W_out : NonTreeOut4D Nc Nf hNf Λ → G) : ℝ :=
  (∫ W_in : NonTreeIn4D Nc Nf hNf Λ → G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a
          (extendTreeOne (patchNonTree hNf Λ W_in W_out)) Vc *
        wilsonBoltzmann4D s β (extendTreeOne (patchNonTree hNf Λ W_in W_out)) *
        F (extendTreeOne (patchNonTree hNf Λ W_in W_out))
      ∂(nonTreeInHaar4D G Nc Nf hNf Λ)) /
    regTreeGaugePartition G hNf Λ s a β Vc W_out

/-- **`ONT3` (`stepSetPartition_regNonTree_eq_treeGauge`).** The one-rung partition integral
    over the non-tree links of a region is the region's partition integral in the tree gauge. -/
theorem stepSetPartition_regNonTree_eq_treeGauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetPartition G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) Vc U =
      regTreeGaugePartition G hNf Λ s a β Vc (regOutProj hNf Λ U) :=
  integral_patchLinks_regNonTree_eq_treeGauge G hNf Λ
    (f := fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U')
    (fun g hg U' ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg U' Vc,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U'])
    U

/-- **`ONT3` (`stepSetCondExpect_regNonTree_eq_treeGauge`).** THE ONE-RUNG CONDITIONAL MEAN OVER
    THE NON-TREE LINKS OF A REGION, EVERY OTHER FINE LINK FIXED, IS THE REGION'S CONDITIONAL MEAN
    IN THE TREE GAUGE AT THE EXTERIOR DATA `regOutProj hNf Λ U`. -/
theorem stepSetCondExpect_regNonTree_eq_treeGauge (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (Λ : Finset (Site4D Nc))
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (a β : ℝ) {F : (Link4D Nf → G) → ℝ}
    (hF_inv : ∀ (g : Site4D Nf → G), coarseGaugeOf (Nc := Nc) g = 1 →
      ∀ U : Link4D Nf → G, F (gaugeTransform4D g U) = F U)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (regNonTreeLinkSet hNf Λ) F Vc U =
      regTreeGaugeCondExpect G hNf Λ s a β F Vc (regOutProj hNf Λ U) := by
  have hnum := integral_patchLinks_regNonTree_eq_treeGauge G hNf Λ
    (f := fun U' : Link4D Nf → G ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U' Vc * wilsonBoltzmann4D s β U' * F U')
    (fun g hg U' ↦ by
      rw [stapledBlockKer_intraBlock_gauge_inv G hNf hs hs_conj a hg U' Vc,
        wilsonBoltzmann4D_gauge_invariant s hs_conj β g U', hF_inv g hg U'])
    U
  have hden := stepSetPartition_regNonTree_eq_treeGauge G hNf Λ hs hs_conj a β Vc U
  unfold stepSetPartition at hden
  unfold stepSetCondExpect regTreeGaugeCondExpect
  rw [hnum, hden]

end

end Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
