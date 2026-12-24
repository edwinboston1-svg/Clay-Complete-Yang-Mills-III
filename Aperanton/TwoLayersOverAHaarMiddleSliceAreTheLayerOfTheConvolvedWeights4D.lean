/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D

/-!
# Two layers over a Haar middle slice are the layer of the convolved weights

Namespace `Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D`.

For a compact group, a slice `M`, two continuous weights of the planes `w`, `w'` and the layer
`L_w(V, W)` between two slices (`layerOf`, the mean over the time-like links of the product of
the weights of the time-like plaquettes), with `f ⋆ g` the convolution of the group
(`hconv`):

* `integral_link_mul_eq_hconv`: ONE LINK OF THE MIDDLE SLICE. For `f'` a class function,
  `∫ f(a g b⁻¹ v⁻¹) f'(a' v' b'⁻¹ g⁻¹) dg = (f' ⋆ f)(a a' v' (b b')⁻¹ v⁻¹)`.
* `integral_tempW_mul_tempW_middle`: at fixed time-like links `τ` below and `τ'` above the
  middle slice, the integral over the middle slice of the product of the time-like plaquettes of
  the two layers is the product of the time-like plaquettes of ONE layer, of the weight
  `w' ⋆ w`, at the time-like links `τ τ'`.
* `integral_layerOf_mul_layerOf_middle`: THE LAYERS COMPOSE OVER A HAAR MIDDLE SLICE. For `w'`
  a class function, `∫ L_w(V, W) L_w'(W, V') dW = L_{w' ⋆ w}(V, V')` at every pair of slices.
* `integral_hconv_eq_mul`, `vacLevel_hconv_eq_mul`: the Haar mean of a convolution is the
  product of the Haar means, and the level of the constant function of the layer of `w' ⋆ w`
  is the product of the two levels.
* `tempW_inv_swap_of_class`, `layerOf_swap_of_class`: for a class function that takes the same
  value at an element and at its inverse, the layer is symmetric in its two slices.
* `layerOf_hconv_self_eq_integral`: THE LAYER OF A CONVOLUTION SQUARE IS A GRAM KERNEL. For
  such a weight, `L_{w ⋆ w}(V, V') = ∫ L_w(V, W) L_w(V', W) dW`.
* `integral_layerOf_sq_eq_diag`, `layerOf_hconv_self_diag_nonneg`: the second moment of
  `W ↦ L_w(V, W)` over a Haar slice is the value `L_{w ⋆ w}(V, V)` on the diagonal, which is
  not negative.
* `layerOf_hconv_self_sq_le`: THE BOUND BY THE DIAGONAL AT EVERY PAIR OF SLICES.
  `L_{w ⋆ w}(V, V')² ≤ L_{w ⋆ w}(V, V) L_{w ⋆ w}(V', V')`.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no constant; the statements are equalities,
and the last one is the Cauchy-Schwarz inequality with the constant one.

THE CONTROLS: the integral of both sides of `integral_layerOf_mul_layerOf_middle` over the
slice `V'` is `vacLevel w' * vacLevel w` (`integral_layerOf_right` twice on the left,
`vacLevel_hconv_eq_mul` on the right); the hypothesis that `w'` is a class function is used at
one place, the passage of the lower time-like link through `w'`; the two weights enter the
convolution in the order `w' ⋆ w`.

THE FIELD IT WORKS TOWARDS: the hypothesis `hrest` of the second rung of SU(2) from one tenth
(root 2405), through the layer at the squares of its levels: for Wilson's weight the levels of
`w ⋆ w` are the squares of the levels of `w`, so two layers over a Haar middle slice carry a
link factor that is the square of the link factor of one layer. The statement that carries a
Haar middle slice to a slice with its own weight is a separate statement.

Entered without its probe and its forged claim (the order of 2026-12-22); both are owed
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ColdGainOneTargetWeakCoupling4D
open Aperanton.FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D
open Aperanton.NeutralColdFluxSeqHypAndSU2GroundedStatement4D
open Aperanton.FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D
open Aperanton.FirstRungsOfTheColdOrbitAreColdCouplingsAndTheFirstRungOfSU2OnTheSideTwo4D
open Aperanton.FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D
open Aperanton.TrialVectorBoundOfTheExcitedTraceOfTheGramSliceAtTheTimeTwo4D
open Aperanton.TopLevelTimesTraceBoundOfTheDeflatedGramSliceAtTheTimeTwo4D
open Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D
open Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D
  (Plane4 tempW tempPlane hconv continuous_hconv continuous_tempW_comp)
open Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D

noncomputable section

/-! ## Section 1. Continuous functions on a compact space -/

private lemma tlInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma tlSubMulSq {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (t : ℝ) :
    ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ =
      (∫ x, f x * f x ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) + t * t * ∫ x, g x * g x ∂μ := by
  have h1 : Integrable (fun x ↦ f x * f x) μ := tlInt μ (hf.mul hf)
  have h2 : Integrable (fun x ↦ 2 * t * (f x * g x)) μ :=
    tlInt μ (continuous_const.mul (hf.mul hg))
  have h3 : Integrable (fun x ↦ t * t * (g x * g x)) μ :=
    tlInt μ (continuous_const.mul (hg.mul hg))
  have h12 : Integrable (fun x ↦ f x * f x - 2 * t * (f x * g x)) μ :=
    tlInt μ ((hf.mul hf).sub (continuous_const.mul (hf.mul hg)))
  calc ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ
      = ∫ x, (f x * f x - 2 * t * (f x * g x)) + t * t * (g x * g x) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    _ = (∫ x, f x * f x - 2 * t * (f x * g x) ∂μ) + ∫ x, t * t * (g x * g x) ∂μ :=
        integral_add h12 h3
    _ = (∫ x, f x * f x ∂μ) - 2 * t * (∫ x, f x * g x ∂μ) +
          t * t * ∫ x, g x * g x ∂μ := by
        rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]

/-- The Cauchy-Schwarz inequality of two continuous functions. -/
private lemma tlCauchySchwarz {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x * f x ∂μ) * ∫ x, g x * g x ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, g x * g x ∂μ) * (t * t) + (-2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x - t * g x) * (f x - t * g x) ∂μ :=
      integral_nonneg fun x ↦ mul_self_nonneg _
    rw [tlSubMulSq μ hf hg t] at h0
    linarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith [hd]

/-! ## Section 2. One link of the middle slice -/

/-- **One link of the middle slice.** For a class function `f'`, the Haar integral over the
link of the product of a function of the plaquette below and of `f'` of the plaquette above is
the convolution `f' ⋆ f` at the plaquette that spans the two layers. -/
theorem integral_link_mul_eq_hconv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (f f' : G → ℝ)
    (hcl : ∀ a z : G, f' (a * z * a⁻¹) = f' z) (a b v a' b' v' : G) :
    ∫ g, f (a * g * b⁻¹ * v⁻¹) * f' (a' * v' * b'⁻¹ * g⁻¹) ∂(probHaar G) =
      hconv G f' f (a * a' * v' * (b * b')⁻¹ * v⁻¹) := by
  have h1 : ∀ g : G, f (a * g * b⁻¹ * v⁻¹) * f' (a' * v' * b'⁻¹ * g⁻¹) =
      f' (a * a' * v' * (b * b')⁻¹ * v⁻¹ * (a * g * b⁻¹ * v⁻¹)⁻¹) *
        f (a * g * b⁻¹ * v⁻¹) := by
    intro g
    have h2 : a * a' * v' * (b * b')⁻¹ * v⁻¹ * (a * g * b⁻¹ * v⁻¹)⁻¹ =
        a * (a' * v' * b'⁻¹ * g⁻¹) * a⁻¹ := by group
    rw [h2, hcl]
    exact mul_comm _ _
  have h3 : ∫ g, f (a * g * b⁻¹ * v⁻¹) * f' (a' * v' * b'⁻¹ * g⁻¹) ∂(probHaar G) =
      ∫ g, (fun y : G ↦ f' (a * a' * v' * (b * b')⁻¹ * v⁻¹ * y⁻¹) * f y)
        (a * g * b⁻¹ * v⁻¹) ∂(probHaar G) := by
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    exact h1 g
  rw [h3]
  unfold hconv
  exact (integral_mul_left_eq_self
      (fun x : G ↦ (fun y : G ↦ f' (a * a' * v' * (b * b')⁻¹ * v⁻¹ * y⁻¹) * f y)
        (x * b⁻¹ * v⁻¹)) a).trans
    ((integral_mul_right_eq_self
      (fun x : G ↦ (fun y : G ↦ f' (a * a' * v' * (b * b')⁻¹ * v⁻¹ * y⁻¹) * f y)
        (x * v⁻¹)) b⁻¹).trans
      (integral_mul_right_eq_self
        (fun y : G ↦ f' (a * a' * v' * (b * b')⁻¹ * v⁻¹ * y⁻¹) * f y) v⁻¹))

/-- The Haar mean of a convolution of two continuous functions is the product of their Haar
means. -/
theorem integral_hconv_eq_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {f g : G → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    ∫ x, hconv G f g x ∂(probHaar G) =
      (∫ x, f x ∂(probHaar G)) * ∫ y, g y ∂(probHaar G) := by
  have hc : Continuous fun q : G × G ↦ f (q.1 * q.2⁻¹) * g q.2 :=
    (hf.comp (continuous_fst.mul continuous_snd.inv)).mul (hg.comp continuous_snd)
  have hsw : ∫ x, ∫ y, f (x * y⁻¹) * g y ∂(probHaar G) ∂(probHaar G) =
      ∫ y, ∫ x, f (x * y⁻¹) * g y ∂(probHaar G) ∂(probHaar G) :=
    integral_integral_swap (f := fun (x y : G) ↦ f (x * y⁻¹) * g y) (tlInt _ hc)
  have hin : ∀ y : G, ∫ x, f (x * y⁻¹) * g y ∂(probHaar G) =
      (∫ x, f x ∂(probHaar G)) * g y := by
    intro y
    rw [integral_mul_const]
    congr 1
    exact integral_mul_right_eq_self (fun x : G ↦ f x) y⁻¹
  unfold hconv
  rw [hsw]
  calc ∫ y, ∫ x, f (x * y⁻¹) * g y ∂(probHaar G) ∂(probHaar G)
      = ∫ y, (∫ x, f x ∂(probHaar G)) * g y ∂(probHaar G) :=
        integral_congr_ae (Eventually.of_forall hin)
    _ = (∫ x, f x ∂(probHaar G)) * ∫ y, g y ∂(probHaar G) := integral_const_mul _ _

/-! ## Section 3. The two layers at fixed time-like links -/

/-- At fixed time-like links below and above the middle slice, the integral over the middle
slice of the time-like plaquettes of the two layers is the product of the time-like plaquettes
of one layer of the convolved weights, at the product of the time-like links. -/
theorem integral_tempW_mul_tempW_middle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (w w' : Plane4 → G → ℝ)
    (hcl : ∀ (p : Plane4) (a z : G), w' p (a * z * a⁻¹) = w' p z)
    (τ τ' : Site3D M → G) (V V' : Link3D M → G) :
    ∫ W, tempW G w τ V W * tempW G w' τ' W V' ∂(sliceHaar3D G M) =
      tempW G (fun p ↦ hconv G (w' p) (w p)) (τ * τ') V V' := by
  have hprod : ∀ W : Link3D M → G, tempW G w τ V W * tempW G w' τ' W V' =
      ∏ e : Link3D M,
        (w (tempPlane e.2) (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) *
          w' (tempPlane e.2) (τ' e.1 * V' e * (τ' (shiftSite3D e.1 e.2))⁻¹ * (W e)⁻¹)) := by
    intro W
    unfold tempW
    exact Finset.prod_mul_distrib.symm
  have h1 : ∫ W, tempW G w τ V W * tempW G w' τ' W V' ∂(sliceHaar3D G M) =
      ∫ W : Link3D M → G, ∏ e : Link3D M,
        (w (tempPlane e.2) (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) *
          w' (tempPlane e.2) (τ' e.1 * V' e * (τ' (shiftSite3D e.1 e.2))⁻¹ * (W e)⁻¹))
        ∂(sliceHaar3D G M) := by
    refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
    exact hprod W
  rw [h1]
  unfold tempW sliceHaar3D
  rw [integral_fintype_prod_eq_prod (fun (e : Link3D M) (u : G) ↦
      w (tempPlane e.2) (τ e.1 * u * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) *
        w' (tempPlane e.2) (τ' e.1 * V' e * (τ' (shiftSite3D e.1 e.2))⁻¹ * u⁻¹))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [Pi.mul_apply]
  exact integral_link_mul_eq_hconv (w (tempPlane e.2)) (w' (tempPlane e.2))
    (hcl (tempPlane e.2)) (τ e.1) (τ (shiftSite3D e.1 e.2)) (V e) (τ' e.1)
    (τ' (shiftSite3D e.1 e.2)) (V' e)

/-! ## Section 4. The layers compose over a Haar middle slice -/

/-- **The layers compose over a Haar middle slice.** For continuous weights of the planes `w`,
`w'`, with `w'` a class function, the integral over the middle slice of the product of the
layer of `w` below and the layer of `w'` above is the layer of the convolved weights
`w' ⋆ w`. -/
theorem integral_layerOf_mul_layerOf_middle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w w' : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (hw' : ∀ p, Continuous (w' p))
    (hcl : ∀ (p : Plane4) (a z : G), w' p (a * z * a⁻¹) = w' p z)
    (V V' : Link3D M → G) :
    ∫ W, layerOf G M w V W * layerOf G M w' W V' ∂(sliceHaar3D G M) =
      layerOf G M (fun p ↦ hconv G (w' p) (w p)) V V' := by
  let _inst : Measure.IsMulLeftInvariant (siteHaar3D G M) := by
    unfold siteHaar3D; infer_instance
  have hc : ∀ p, Continuous (hconv G (w' p) (w p)) := fun p ↦
    continuous_hconv G (hw' p) (hw p)
  have h1 : ∀ W : Link3D M → G, layerOf G M w V W * layerOf G M w' W V' =
      ∫ q : (Site3D M → G) × (Site3D M → G),
        tempW G w q.1 V W * tempW G w' q.2 W V'
          ∂((siteHaar3D G M).prod (siteHaar3D G M)) := by
    intro W
    unfold layerOf
    exact (MeasureTheory.integral_prod_mul (fun τ : Site3D M → G ↦ tempW G w τ V W)
      (fun τ : Site3D M → G ↦ tempW G w' τ W V')).symm
  have hcont : Continuous fun q : (Link3D M → G) × ((Site3D M → G) × (Site3D M → G)) ↦
      tempW G w q.2.1 V q.1 * tempW G w' q.2.2 q.1 V' :=
    (continuous_tempW_comp G hw (continuous_fst.comp continuous_snd) continuous_const
      continuous_fst).mul
    (continuous_tempW_comp G hw' (continuous_snd.comp continuous_snd) continuous_fst
      continuous_const)
  have h2 : ∫ W, ∫ q : (Site3D M → G) × (Site3D M → G),
        tempW G w q.1 V W * tempW G w' q.2 W V'
          ∂((siteHaar3D G M).prod (siteHaar3D G M)) ∂(sliceHaar3D G M) =
      ∫ q : (Site3D M → G) × (Site3D M → G), ∫ W,
        tempW G w q.1 V W * tempW G w' q.2 W V'
          ∂(sliceHaar3D G M) ∂((siteHaar3D G M).prod (siteHaar3D G M)) :=
    integral_integral_swap
      (f := fun (W : Link3D M → G) (q : (Site3D M → G) × (Site3D M → G)) ↦
        tempW G w q.1 V W * tempW G w' q.2 W V') (tlInt _ hcont)
  have hcont2 : Continuous fun q : (Site3D M → G) × (Site3D M → G) ↦
      tempW G (fun p ↦ hconv G (w' p) (w p)) (q.1 * q.2) V V' :=
    continuous_tempW_comp G hc (continuous_fst.mul continuous_snd) continuous_const
      continuous_const
  calc ∫ W, layerOf G M w V W * layerOf G M w' W V' ∂(sliceHaar3D G M)
      = ∫ W, ∫ q : (Site3D M → G) × (Site3D M → G),
          tempW G w q.1 V W * tempW G w' q.2 W V'
            ∂((siteHaar3D G M).prod (siteHaar3D G M)) ∂(sliceHaar3D G M) :=
        integral_congr_ae (Eventually.of_forall h1)
    _ = ∫ q : (Site3D M → G) × (Site3D M → G), ∫ W,
          tempW G w q.1 V W * tempW G w' q.2 W V'
            ∂(sliceHaar3D G M) ∂((siteHaar3D G M).prod (siteHaar3D G M)) := h2
    _ = ∫ q : (Site3D M → G) × (Site3D M → G),
          tempW G (fun p ↦ hconv G (w' p) (w p)) (q.1 * q.2) V V'
            ∂((siteHaar3D G M).prod (siteHaar3D G M)) := by
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        exact integral_tempW_mul_tempW_middle w w' hcl q.1 q.2 V V'
    _ = ∫ τ, ∫ τ', tempW G (fun p ↦ hconv G (w' p) (w p)) (τ * τ') V V'
          ∂(siteHaar3D G M) ∂(siteHaar3D G M) :=
        integral_prod (fun q : (Site3D M → G) × (Site3D M → G) ↦
          tempW G (fun p ↦ hconv G (w' p) (w p)) (q.1 * q.2) V V') (tlInt _ hcont2)
    _ = ∫ _ : Site3D M → G, layerOf G M (fun p ↦ hconv G (w' p) (w p)) V V'
          ∂(siteHaar3D G M) := by
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        change ∫ τ', tempW G (fun p ↦ hconv G (w' p) (w p)) (τ * τ') V V'
            ∂(siteHaar3D G M) =
          ∫ τ', tempW G (fun p ↦ hconv G (w' p) (w p)) τ' V V' ∂(siteHaar3D G M)
        exact integral_mul_left_eq_self
          (fun τ' : Site3D M → G ↦ tempW G (fun p ↦ hconv G (w' p) (w p)) τ' V V') τ
    _ = layerOf G M (fun p ↦ hconv G (w' p) (w p)) V V' := by
        rw [integral_const, probReal_univ, one_smul]

/-- The level of the constant function of the layer of the convolved weights is the product of
the two levels. -/
theorem vacLevel_hconv_eq_mul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w w' : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) (hw' : ∀ p, Continuous (w' p)) :
    vacLevel G M (fun p ↦ hconv G (w' p) (w p)) = vacLevel G M w' * vacLevel G M w := by
  unfold vacLevel
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  exact integral_hconv_eq_mul (hw' (tempPlane e.2)) (hw (tempPlane e.2))

/-! ## Section 5. A weight that does not see the inverse: the Gram kernel -/

/-- The time-like plaquettes of one layer with the two slices exchanged and the time-like
links inverted, for a class function that takes the same value at an element and at its
inverse. -/
theorem tempW_inv_swap_of_class {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ}
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (τ : Site3D M → G) (V W : Link3D M → G) :
    tempW G w τ⁻¹ W V = tempW G w τ V W := by
  unfold tempW
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have h : τ⁻¹ e.1 * V e * (τ⁻¹ (shiftSite3D e.1 e.2))⁻¹ * (W e)⁻¹ =
      (τ e.1)⁻¹ * (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)⁻¹ *
        ((τ e.1)⁻¹)⁻¹ := by
    simp only [Pi.inv_apply]
    group
  rw [h, hcl, hinv]

/-- For a class function that takes the same value at an element and at its inverse, the layer
is symmetric in its two slices. -/
theorem layerOf_swap_of_class {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ}
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (V W : Link3D M → G) :
    layerOf G M w W V = layerOf G M w V W := by
  let _inst : Measure.IsInvInvariant (siteHaar3D G M) := by
    unfold siteHaar3D; infer_instance
  unfold layerOf
  calc ∫ τ, tempW G w τ W V ∂(siteHaar3D G M)
      = ∫ τ, tempW G w τ⁻¹ W V ∂(siteHaar3D G M) :=
        (integral_inv_eq_self (fun τ : Site3D M → G ↦ tempW G w τ W V)
          (siteHaar3D G M)).symm
    _ = ∫ τ, tempW G w τ V W ∂(siteHaar3D G M) :=
        integral_congr_ae (Eventually.of_forall fun τ ↦
          tempW_inv_swap_of_class hcl hinv τ V W)

/-- **The layer of a convolution square is a Gram kernel.** For a continuous class function
that takes the same value at an element and at its inverse, the layer of `w ⋆ w` between two
slices is the integral over a Haar slice of the product of the layers of `w` from each of the
two slices. -/
theorem layerOf_hconv_self_eq_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (V V' : Link3D M → G) :
    layerOf G M (fun p ↦ hconv G (w p) (w p)) V V' =
      ∫ W, layerOf G M w V W * layerOf G M w V' W ∂(sliceHaar3D G M) := by
  rw [← integral_layerOf_mul_layerOf_middle hw hw hcl V V']
  refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
  exact congrArg (fun t : ℝ ↦ layerOf G M w V W * t) (layerOf_swap_of_class hcl hinv V' W)

/-- The second moment of the layer over a Haar second slice is the layer of the convolution
square on the diagonal. -/
theorem integral_layerOf_sq_eq_diag {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (V : Link3D M → G) :
    ∫ W, layerOf G M w V W * layerOf G M w V W ∂(sliceHaar3D G M) =
      layerOf G M (fun p ↦ hconv G (w p) (w p)) V V :=
  (layerOf_hconv_self_eq_integral hw hcl hinv V V).symm

/-- The layer of a convolution square is not negative on the diagonal. -/
theorem layerOf_hconv_self_diag_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (V : Link3D M → G) :
    0 ≤ layerOf G M (fun p ↦ hconv G (w p) (w p)) V V := by
  rw [layerOf_hconv_self_eq_integral hw hcl hinv V V]
  exact integral_nonneg fun W ↦ mul_self_nonneg _

/-- **The bound by the diagonal at every pair of slices.** The square of the layer of a
convolution square between two slices is at most the product of its values on the diagonal at
the two slices. -/
theorem layerOf_hconv_self_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hcl : ∀ (p : Plane4) (a z : G), w p (a * z * a⁻¹) = w p z)
    (hinv : ∀ (p : Plane4) (z : G), w p z⁻¹ = w p z)
    (V V' : Link3D M → G) :
    (layerOf G M (fun p ↦ hconv G (w p) (w p)) V V') ^ 2 ≤
      layerOf G M (fun p ↦ hconv G (w p) (w p)) V V *
        layerOf G M (fun p ↦ hconv G (w p) (w p)) V' V' := by
  have hV : Continuous fun W : Link3D M → G ↦ layerOf G M w V W :=
    (continuous_layerOf G hw).comp
      (continuous_const.prodMk continuous_id' : Continuous fun W : Link3D M → G ↦ (V, W))
  have hV' : Continuous fun W : Link3D M → G ↦ layerOf G M w V' W :=
    (continuous_layerOf G hw).comp
      (continuous_const.prodMk continuous_id' : Continuous fun W : Link3D M → G ↦ (V', W))
  rw [layerOf_hconv_self_eq_integral hw hcl hinv V V',
    layerOf_hconv_self_eq_integral hw hcl hinv V V,
    layerOf_hconv_self_eq_integral hw hcl hinv V' V']
  exact tlCauchySchwarz (sliceHaar3D G M) hV hV'

end

end Aperanton.TwoLayersOverAHaarMiddleSliceAreTheLayerOfTheConvolvedWeights4D
