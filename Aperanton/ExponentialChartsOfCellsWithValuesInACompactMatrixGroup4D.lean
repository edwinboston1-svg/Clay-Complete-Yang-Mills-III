/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.CleanBallInChartsAndTheSecondInputOfTheExchangeFromFourValues4D
import Aperanton.LieExpHaarJacobian4D
/-!
# Exponential charts of cells whose values lie in a compact group of unitary matrices

Namespace `Aperanton.ExponentialChartsOfCells4D`.

## What it binds

A chart of a cell (`CellChart`, root 3085) is a map `χ` of a box of real coordinates into the values
of the cell, such that the measure of the cell on the image of the box is the image of the measure
with the density `exp (-v)`. `H` is a closed subgroup of the unitary matrices with Haar measure,
`expAt` the exponential of a point of its tangent space, `expBox ρ` the image of the box with the
half side `ρ`, and `expBoxAt ρ p` this image times the element `p`.

## What it proves

1. HAAR MEASURE IN THE EXPONENTIAL CHART (`restrict_expBall`, `restrict_expBox`): as an identity of
   measures on the ball of the chart and on the box, with the density of the Jacobian.
2. THE CHART ROUND AN ELEMENT `p` (`expChartAt`): the exponential times `p`, with the same box and
   the same potential for every `p`; the potential is continuous on the box.
3. IMAGES, DENSITIES AND PRODUCTS OF CHARTS (`image`, `density`, `product`): a chart is carried
   along an injective map, a density `exp (-u)` adds `u` to the potential, and a finite product of
   charts is a chart of the product measure.
4. CLEAN SETS BY A REFERENCE (`cleanBy`, `cleanAt_cleanBy`): if a field is clean at a cell when its
   value there lies in a set given by the other cells, this set is the clean set with the other
   cells fixed; `measurableSet_mem_expBoxAt` is the measurability for boxes round a value that is
   read off.

## The use

The second input of the exchange asks for charts of the clean sets of the cells of a ball. With
these charts the links and the frames of a tower of block steps have real coordinates round the
values of the least field over the coarser cells, and the potential of the measure is explicit.

## The proof

The two finite measures on the ball have the same integrals of continuous functions, by the formula
of `LieExpHaarJacobian4D`, so they are equal. The box lies in the ball, where the exponential is
injective, and its preimage is the box. The product uses that a product of measures with densities
has the product of the densities.

## The row

`LieExpHaarJacobian4D` holds the formula for the integrals of continuous functions on a ball. Here
it is an identity of measures, on a box, round any element, for products and with densities, in the
form that the module on clean balls asks.

## The constants at the values the hypotheses force

`SmallSide` asks `m ρ ^ 2 < r ^ 2` for the dimension `m` and the radius `r` of the chart, that is,
that the box lies in the ball. For the use `ρ` is a power of the logarithm of the coupling times the
square root of its inverse.

## The controls

The potential contains the constant of the density, which is not one. The forged claim leaves the
Jacobian out.

## The names it supplies

`measurable_exp_neg`; `copy`; `image`; `density`; `product`; `measurableEmbedding_const`; `expAt`;
`continuous_expAt`; `expBox`; `SmallSide`; `box_eq_pi`; `isCompact_box`; `measurableSet_expBox`;
`norm_lt_of_mem_box`; `expDensity`; `continuous_expDensity`; `jacEucl_pos`; `expDensity_pos`;
`restrict_expBall`; `restrict_expBox`; `expChart`; `continuousOn_expChart_v`; `expBoxAt`;
`mem_expBoxAt`; `expChartAt`; `measurableSet_mem_expBoxAt`; `cleanBy`; `cleanAt_cleanBy`;
`readOff_cleanBy`.

## The domain of the statements

Every closed subgroup of the unitary matrices of any size, every box in the ball of the chart; the
general constructions hold for all measurable spaces.
-/

set_option autoImplicit false

namespace Aperanton.ExponentialChartsOfCells4D

open MeasureTheory Function
open scoped ENNReal NNReal
open Aperanton Aperanton.LieExpHaarJacobian4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (ReadOff)
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.FourFunctionsOfInterpolatedPoints4D
open Aperanton.CleanBallInCharts4D

noncomputable section

/-! ## 1. Images, densities and products of charts -/

section General

theorem measurable_exp_neg {E : Type*} [MeasurableSpace E] {v : E → ℝ} (hv : Measurable v) :
    Measurable fun z ↦ ENNReal.ofReal (Real.exp (-v z)) :=
  (Real.measurable_exp.comp hv.neg).ennreal_ofReal

variable {Z : Type*} [MeasurableSpace Z] {μ μ' : Measure Z} {K K' : Set Z} {κ : Type*} [Fintype κ]

/-- The same chart, for a measure and a set that are equal to the given ones. -/
def copy (C : CellChart μ K κ) (hμ : μ = μ') (hK : K = K') : CellChart μ' K' κ where
  a := C.a
  b := C.b
  χ := C.χ
  v := C.v
  lt := C.lt
  measurable_χ := C.measurable_χ
  measurable_v := C.measurable_v
  maps z hz := by
    rw [← hK]
    exact C.maps z hz
  eq := by
    rw [← hμ, ← hK]
    exact C.eq

/-- THE IMAGE OF A CHART under a map that is injective and measurable in both directions. -/
def image {Z' : Type*} [MeasurableSpace Z'] {f : Z → Z'} (C : CellChart μ K κ)
    (hf : MeasurableEmbedding f) : CellChart (μ.map f) (f '' K) κ where
  a := C.a
  b := C.b
  χ z := f (C.χ z)
  v := C.v
  lt := C.lt
  measurable_χ := hf.measurable.comp C.measurable_χ
  measurable_v := C.measurable_v
  maps z hz := ⟨_, C.maps z hz, rfl⟩
  eq := by
    rw [hf.restrict_map, Set.preimage_image_eq _ hf.injective, C.eq,
      Measure.map_map hf.measurable C.measurable_χ]
    rfl

/-- THE CHART OF A MEASURE WITH THE DENSITY `exp (-u)`: the potential grows by `u` in the chart. -/
def density [SFinite μ] (C : CellChart μ K κ) {u : Z → ℝ} (hu : Measurable u) :
    CellChart (μ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-u z))) K κ where
  a := C.a
  b := C.b
  χ := C.χ
  v z := C.v z + u (C.χ z)
  lt := C.lt
  measurable_χ := C.measurable_χ
  measurable_v := C.measurable_v.add (hu.comp C.measurable_χ)
  maps := C.maps
  eq := by
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have h1 := measurable_exp_neg hu
    have h2 := measurable_exp_neg C.measurable_v
    have h3 : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-(C.v z + u (C.χ z)))) :=
      measurable_exp_neg (C.measurable_v.add (hu.comp C.measurable_χ))
    have h4 : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-u z)) * φ z := h1.mul hφ
    have h5 : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-u (C.χ z))) * φ (C.χ z) :=
      h4.comp C.measurable_χ
    have h6 : Measurable fun z ↦ φ (C.χ z) := hφ.comp C.measurable_χ
    have e1 : ∫⁻ z, φ z ∂(μ.withDensity fun z ↦ ENNReal.ofReal (Real.exp (-u z))).restrict K =
        ∫⁻ z, ENNReal.ofReal (Real.exp (-u z)) * φ z ∂μ.restrict K := by
      rw [restrict_withDensity']
      exact lintegral_withDensity_eq_lintegral_mul _ h1 hφ
    have e2 : ∫⁻ z, ENNReal.ofReal (Real.exp (-u z)) * φ z ∂μ.restrict K =
        ∫⁻ z, ENNReal.ofReal (Real.exp (-C.v z)) *
          (ENNReal.ofReal (Real.exp (-u (C.χ z))) * φ (C.χ z)) ∂Measure.pi (sides C.a C.b) := by
      rw [C.eq]
      exact (lintegral_map h4 C.measurable_χ).trans
        (lintegral_withDensity_eq_lintegral_mul _ h2 h5)
    refine (e1.trans e2).trans (Eq.trans (lintegral_congr fun z ↦ ?_)
      ((lintegral_map hφ C.measurable_χ).trans
        (lintegral_withDensity_eq_lintegral_mul _ h3 h6)).symm)
    change ENNReal.ofReal (Real.exp (-C.v z)) *
        (ENNReal.ofReal (Real.exp (-u (C.χ z))) * φ (C.χ z)) =
      ENNReal.ofReal (Real.exp (-(C.v z + u (C.χ z)))) * φ (C.χ z)
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

/-- THE PRODUCT OF CHARTS: a chart of a finite product of measures on the product of the sets. -/
def product {I : Type*} [Fintype I] {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    {μ : ∀ i, Measure (Z i)} [∀ i, IsProbabilityMeasure (μ i)] {K : ∀ i, Set (Z i)}
    {κ : I → Type*} [∀ i, Fintype (κ i)] (C : ∀ i, CellChart (μ i) (K i) (κ i)) :
    CellChart (Measure.pi μ) (Set.univ.pi K) ((i : I) × κ i) where
  a p := (C p.1).a p.2
  b p := (C p.1).b p.2
  χ z i := (C i).χ fun k ↦ z ⟨i, k⟩
  v z := ∑ i, (C i).v fun k ↦ z ⟨i, k⟩
  lt p := (C p.1).lt p.2
  measurable_χ := by
    refine Measurable.of_eval fun i ↦ (C i).measurable_χ.comp (Measurable.of_eval fun k ↦ ?_)
    exact measurable_pi_apply (⟨i, k⟩ : (i : I) × κ i)
  measurable_v := by
    refine Finset.measurable_fun_sum _ fun i _ ↦
      (C i).measurable_v.comp (Measurable.of_eval fun k ↦ ?_)
    exact measurable_pi_apply (⟨i, k⟩ : (i : I) × κ i)
  maps z hz i _ := (C i).maps _ fun k ↦ hz ⟨i, k⟩
  eq := by
    obtain ⟨ν, hν⟩ : ∃ ν : ∀ i, Measure (κ i → ℝ), ν = fun i ↦
        (Measure.pi (sides (C i).a (C i).b)).withDensity
          fun z ↦ ENNReal.ofReal (Real.exp (-(C i).v z)) := ⟨_, rfl⟩
    have h1 : ∀ i, (μ i).restrict (K i) = (ν i).map (C i).χ := fun i ↦ by
      rw [hν]
      exact (C i).eq
    have h2 : ∀ i, SigmaFinite ((ν i).map (C i).χ) := fun i ↦ by
      rw [← h1]
      infer_instance
    have h3 : ∀ i, SigmaFinite ((Measure.pi (sides (C i).a (C i).b)).withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (-(C i).v z))) := fun i ↦ by
      have h4 : SigmaFinite (ν i) := (h2 i).of_map _ (C i).measurable_χ.aemeasurable
      rwa [hν] at h4
    have hρ : ∀ i, Measurable fun z : κ i → ℝ ↦ ENNReal.ofReal (Real.exp (-(C i).v z)) :=
      fun i ↦ measurable_exp_neg (C i).measurable_v
    have hχ : Measurable fun (z : ∀ i, κ i → ℝ) (i : I) ↦ (C i).χ (z i) := by
      refine Measurable.of_eval fun i ↦ ?_
      have h5 : Measurable fun z : ∀ i, κ i → ℝ ↦ z i := measurable_pi_apply i
      exact (C i).measurable_χ.comp h5
    have hP : Measurable fun z : ∀ i, κ i → ℝ ↦
        ∏ i, ENNReal.ofReal (Real.exp (-(C i).v (z i))) :=
      Finset.measurable_fun_prod _ fun i _ ↦ (hρ i).comp (measurable_pi_apply i)
    have hχ' : Measurable fun (z : (i : I) × κ i → ℝ) (i : I) ↦ (C i).χ fun k ↦ z ⟨i, k⟩ := by
      refine Measurable.of_eval fun i ↦ (C i).measurable_χ.comp (Measurable.of_eval fun k ↦ ?_)
      exact measurable_pi_apply (⟨i, k⟩ : (i : I) × κ i)
    have hv' : Measurable fun z : (i : I) × κ i → ℝ ↦ ∑ i, (C i).v fun k ↦ z ⟨i, k⟩ := by
      refine Finset.measurable_fun_sum _ fun i _ ↦
        (C i).measurable_v.comp (Measurable.of_eval fun k ↦ ?_)
      exact measurable_pi_apply (⟨i, k⟩ : (i : I) × κ i)
    have e2 : (Measure.pi μ).restrict (Set.univ.pi K) =
        (Measure.pi ν).map fun z i ↦ (C i).χ (z i) := by
      rw [Measure.pi_map_pi fun i ↦ (C i).measurable_χ.aemeasurable]
      refine (Measure.restrict_pi_pi _ _).trans ?_
      exact congrArg Measure.pi (funext h1)
    have e3 : Measure.pi ν = (Measure.pi fun i ↦ Measure.pi (sides (C i).a (C i).b)).withDensity
        fun z ↦ ∏ i, ENNReal.ofReal (Real.exp (-(C i).v (z i))) := by
      rw [hν]
      exact pi_withDensity_eq hρ fun _ _ ↦ 0
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    have hφ1 : Measurable fun z : ∀ i, κ i → ℝ ↦ φ fun i ↦ (C i).χ (z i) := hφ.comp hχ
    have hφ2 : Measurable fun z : (i : I) × κ i → ℝ ↦ φ fun i ↦ (C i).χ fun k ↦ z ⟨i, k⟩ :=
      hφ.comp hχ'
    have e4 : ∫⁻ z, (∏ i, ENNReal.ofReal (Real.exp (-(C i).v (z i)))) *
        φ (fun i ↦ (C i).χ (z i)) ∂Measure.pi (fun i ↦ Measure.pi (sides (C i).a (C i).b)) =
        ∫⁻ z : (i : I) × κ i → ℝ, (∏ i, ENNReal.ofReal (Real.exp (-(C i).v fun k ↦ z ⟨i, k⟩))) *
          φ (fun i ↦ (C i).χ fun k ↦ z ⟨i, k⟩)
            ∂Measure.pi (sides (fun p ↦ (C p.1).a p.2) fun p ↦ (C p.1).b p.2) :=
      lintegral_curry (m := sides (fun p : (i : I) × κ i ↦ (C p.1).a p.2)
        fun p ↦ (C p.1).b p.2) (hP.mul hφ1)
    have e5 : ∫⁻ u, φ u ∂(Measure.pi μ).restrict (Set.univ.pi K) =
        ∫⁻ z, (∏ i, ENNReal.ofReal (Real.exp (-(C i).v (z i)))) * φ (fun i ↦ (C i).χ (z i))
          ∂Measure.pi (fun i ↦ Measure.pi (sides (C i).a (C i).b)) := by
      rw [e2, e3]
      exact (lintegral_map hφ hχ).trans (lintegral_withDensity_eq_lintegral_mul _ hP hφ1)
    refine ((e5.trans e4).trans (lintegral_congr fun z ↦ ?_)).trans
      ((lintegral_map hφ hχ').trans
        (lintegral_withDensity_eq_lintegral_mul _ (measurable_exp_neg hv') hφ2)).symm
    change _ = ENNReal.ofReal (Real.exp (-∑ i, (C i).v fun k ↦ z ⟨i, k⟩)) *
      φ (fun i ↦ (C i).χ fun k ↦ z ⟨i, k⟩)
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]

/-- One element of a compact group on all seats of a cell. -/
theorem measurableEmbedding_const {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {O : Type*} [Countable O]
    [Nonempty O] : MeasurableEmbedding fun (u : G) (_ : O) ↦ u :=
  (Continuous.isClosedEmbedding (continuous_pi fun _ ↦ continuous_id) fun _ _ h ↦
    congrFun h (Classical.arbitrary O)).measurableEmbedding

end General

/-! ## 2. The exponential chart of a compact group of unitary matrices -/

section Group

variable {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
  (hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))

/-- The exponential of the point of the tangent space with the coordinates `z`. -/
def expAt (z : Fin (lieDimSubgroup H hc) → ℝ) : H := expEucl H hc (WithLp.toLp 2 z)

theorem continuous_expAt : Continuous (expAt H hc) :=
  (continuous_expEucl H hc).comp (PiLp.continuous_toLp 2 _)

/-- The image of the box with the half side `ρ` under the exponential. -/
def expBox (ρ : ℝ) : Set H := expAt H hc '' box (fun _ ↦ -ρ) fun _ ↦ ρ

/-- A half side for which the box lies in the ball where the exponential is a chart. -/
def SmallSide (ρ : ℝ) : Prop :=
  0 < ρ ∧ (lieDimSubgroup H hc : ℝ) * ρ ^ 2 < haarChartRadius H hc ^ 2

theorem box_eq_pi {ι : Type*} (a b : ι → ℝ) :
    box a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
  ext x
  exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (Set.mem_univ i)⟩

theorem isCompact_box {ι : Type*} (a b : ι → ℝ) : IsCompact (box a b) := by
  rw [box_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem measurableSet_expBox (ρ : ℝ) : MeasurableSet (expBox H hc ρ) :=
  ((isCompact_box _ _).image (continuous_expAt H hc)).isClosed.measurableSet

variable {H hc}

theorem norm_lt_of_mem_box {ρ : ℝ} (h : SmallSide H hc ρ) {z : Fin (lieDimSubgroup H hc) → ℝ}
    (hz : z ∈ box (fun _ ↦ -ρ) fun _ ↦ ρ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))‖ < haarChartRadius H hc := by
  have h1 : ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))‖ ^ 2 ≤
      (lieDimSubgroup H hc : ℝ) * ρ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : ∑ _k : Fin (lieDimSubgroup H hc), ρ ^ 2 = (lieDimSubgroup H hc : ℝ) * ρ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h2]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact sq_le_sq' (hz k).1 (hz k).2
  exact lt_of_pow_lt_pow_left₀ 2 (haarChartRadius_pos H hc).le (h1.trans_lt h.2)

variable [CompactSpace H]

variable (H hc) in
/-- The density of Haar measure in the coordinates of the exponential chart. -/
def expDensity (z : Fin (lieDimSubgroup H hc) → ℝ) : ℝ :=
  haarChartConst H hc * jacEucl H hc (WithLp.toLp 2 z)

variable (H hc) in
theorem continuous_expDensity : Continuous (expDensity H hc) :=
  continuous_const.mul ((continuous_jacEucl H hc).comp (PiLp.continuous_toLp 2 _))

theorem jacEucl_pos {x : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc))}
    (hx : ‖x‖ < haarChartRadius H hc) : 0 < haarChartConst H hc * jacEucl H hc x := by
  refine mul_pos (haarChartConst_pos H hc) (haarExpJacobian_pos ?_)
  rw [frobNorm_chartToLie]
  exact hx.le.trans (haarChartRadius_le_tenth H hc)

theorem expDensity_pos {ρ : ℝ} (h : SmallSide H hc ρ) {z : Fin (lieDimSubgroup H hc) → ℝ}
    (hz : z ∈ box (fun _ ↦ -ρ) fun _ ↦ ρ) : 0 < expDensity H hc z :=
  jacEucl_pos (norm_lt_of_mem_box h hz)

variable (H hc) in
/-- **HAAR MEASURE ON THE BALL OF THE EXPONENTIAL CHART** is the image of Lebesgue measure of the
tangent space with the density of the Jacobian. -/
theorem restrict_expBall :
    (probHaar H).restrict (expBall H hc (haarChartRadius H hc)) =
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))
        (haarChartRadius H hc))).withDensity
          fun x ↦ ENNReal.ofReal (haarChartConst H hc * jacEucl H hc x)).map (expEucl H hc) := by
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)) → ℝ,
      g = fun x ↦ haarChartConst H hc * jacEucl H hc x := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    exact continuous_const.mul (continuous_jacEucl H hc)
  have hint : IntegrableOn g (Metric.ball 0 (haarChartRadius H hc)) volume :=
    (hgc.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
      Metric.ball_subset_closedBall
  have h0 : IsFiniteMeasure ((volume.restrict (Metric.ball
      (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc))) (haarChartRadius H hc))).withDensity
        fun x ↦ ENNReal.ofReal (g x)) := isFiniteMeasure_withDensity_ofReal hint.2
  have hgx : ∀ x, haarChartConst H hc * jacEucl H hc x = g x := fun x ↦ by rw [hg]
  simp only [hgx]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have h2 : ∫ x, f (expEucl H hc x) ∂((volume.restrict (Metric.ball
      (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc))) (haarChartRadius H hc))).withDensity
        fun x ↦ ENNReal.ofReal (g x)) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))
        (haarChartRadius H hc), Real.toNNReal (g x) • f (expEucl H hc x) :=
    integral_withDensity_eq_integral_smul hgc.measurable.real_toNNReal _
  rw [probHaar_expBall_eq_integral_jacobian H hc f.continuous (haarChartRadius_pos H hc) le_rfl,
    setIntegral_lieLebesgue_lieBall, ← integral_const_mul,
    integral_map (continuous_expEucl H hc).measurable.aemeasurable
      f.continuous.aestronglyMeasurable, h2]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  have h3 : 0 < g x := by
    rw [hg]
    exact jacEucl_pos (mem_ball_zero_iff.1 hx)
  change haarChartConst H hc * (f (expEucl H hc x) * jacEucl H hc x) =
    Real.toNNReal (g x) • f (expEucl H hc x)
  rw [NNReal.smul_def, Real.coe_toNNReal _ h3.le, smul_eq_mul, hg]
  ring

theorem restrict_expBox {ρ : ℝ} (h : SmallSide H hc ρ) :
    (probHaar H).restrict (expBox H hc ρ) =
      ((Measure.pi (sides (fun _ ↦ -ρ) fun _ ↦ ρ)).withDensity fun z ↦
        ENNReal.ofReal (Real.exp (-(-Real.log (expDensity H hc z))))).map (expAt H hc) := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Fin (lieDimSubgroup H hc) → ℝ),
      B = box (fun _ ↦ -ρ) fun _ ↦ ρ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin (lieDimSubgroup H hc))),
      S = WithLp.ofLp ⁻¹' B := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)) → ℝ≥0∞,
      g = fun x ↦ ENNReal.ofReal (haarChartConst H hc * jacEucl H hc x) := ⟨_, rfl⟩
  have hgm : Measurable g := by
    rw [hg]
    exact (continuous_const.mul (continuous_jacEucl H hc)).measurable.ennreal_ofReal
  have hE := (continuous_expEucl H hc).measurable
  have hBm : MeasurableSet B := by
    rw [hB]
    exact (isCompact_box _ _).isClosed.measurableSet
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (PiLp.continuous_ofLp 2 _).measurable hBm
  have hm := measurableSet_expBox H hc ρ
  have hsub : expBox H hc ρ ⊆ expBall H hc (haarChartRadius H hc) := by
    rintro u ⟨z, hz, rfl⟩
    rw [← expEucl_image_ball]
    exact ⟨_, mem_ball_zero_iff.2 (norm_lt_of_mem_box h hz), rfl⟩
  have hSb : S ⊆ Metric.ball 0 (haarChartRadius H hc) := fun x hx ↦ by
    rw [hS, hB] at hx
    exact mem_ball_zero_iff.2 (norm_lt_of_mem_box h hx)
  -- in the ball the image is in the box exactly when the point is
  have hiff : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))
      (haarChartRadius H hc), expEucl H hc x ∈ expBox H hc ρ ↔ x ∈ S := by
    intro x hx
    have h10 := haarChartRadius_le_tenth H hc
    constructor
    · rintro ⟨z, hz, hzx⟩
      have h1 : WithLp.toLp 2 z = x := expEucl_inj_tenth H hc
        ((norm_lt_of_mem_box h hz).le.trans h10) ((mem_ball_zero_iff.1 hx).le.trans h10) hzx
      rw [hS, hB, ← h1]
      exact hz
    · intro hxS
      rw [hS, hB] at hxS
      exact ⟨WithLp.ofLp x, hxS, rfl⟩
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have e1 : ∫⁻ u in expBox H hc ρ, φ u ∂probHaar H =
      ∫⁻ u in expBall H hc (haarChartRadius H hc), (expBox H hc ρ).indicator φ u ∂probHaar H := by
    rw [lintegral_indicator hm, Measure.restrict_restrict_of_subset hsub]
  have e2 : ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))
      (haarChartRadius H hc), g x * (expBox H hc ρ).indicator φ (expEucl H hc x) =
      ∫⁻ x in S, g x * φ (expEucl H hc x) := by
    rw [← Measure.restrict_restrict_of_subset hSb, ← lintegral_indicator hSm]
    refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Set.indicator_of_mem ((hiff x hx).2 hxS)]
    · rw [Set.indicator_of_notMem hxS,
        Set.indicator_of_notMem fun h1 ↦ hxS ((hiff x hx).1 h1), mul_zero]
  have e3 : ∫⁻ x in S, g x * φ (expEucl H hc x) =
      ∫⁻ z in B, g (WithLp.toLp 2 z) * φ (expAt H hc z) := by
    have h6 := (PiLp.volume_preserving_toLp (Fin (lieDimSubgroup H hc))).setLIntegral_comp_preimage
      hSm (hgm.mul (hφ.comp hE))
    have h7 : (WithLp.toLp 2 : (Fin (lieDimSubgroup H hc) → ℝ) → _) ⁻¹' S = B := by
      rw [hS]
      rfl
    rw [h7] at h6
    exact h6.symm
  have e4 : Measure.pi (sides (fun _ : Fin (lieDimSubgroup H hc) ↦ -ρ) fun _ ↦ ρ) =
      volume.restrict B := by
    rw [hB, box_eq_pi, volume_pi]
    exact (Measure.restrict_pi_pi _ _).symm
  have hV : Measurable fun z ↦
      ENNReal.ofReal (Real.exp (-(-Real.log (expDensity H hc z)))) :=
    measurable_exp_neg (Real.measurable_log.comp (continuous_expDensity H hc).measurable).neg
  have hA := (continuous_expAt H hc).measurable
  have hφ1 : Measurable fun x ↦ (expBox H hc ρ).indicator φ (expEucl H hc x) :=
    (hφ.indicator hm).comp hE
  have hφ2 : Measurable fun z ↦ φ (expAt H hc z) := hφ.comp hA
  have e5 : ∫⁻ u in expBall H hc (haarChartRadius H hc), (expBox H hc ρ).indicator φ u ∂probHaar H =
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))
        (haarChartRadius H hc), g x * (expBox H hc ρ).indicator φ (expEucl H hc x) := by
    rw [restrict_expBall, ← hg]
    exact (lintegral_map (hφ.indicator hm) hE).trans
      (lintegral_withDensity_eq_lintegral_mul _ hgm hφ1)
  have e6 : ∫⁻ u, φ u ∂((Measure.pi (sides (fun _ ↦ -ρ) fun _ ↦ ρ)).withDensity fun z ↦
      ENNReal.ofReal (Real.exp (-(-Real.log (expDensity H hc z))))).map (expAt H hc) =
      ∫⁻ z in B, ENNReal.ofReal (Real.exp (-(-Real.log (expDensity H hc z)))) *
        φ (expAt H hc z) := by
    rw [e4]
    exact (lintegral_map hφ hA).trans (lintegral_withDensity_eq_lintegral_mul _ hV hφ2)
  refine (e1.trans ((e5.trans e2).trans e3)).trans
    (Eq.trans (setLIntegral_congr_fun hBm fun z hz ↦ ?_) e6.symm)
  have h5 : 0 < expDensity H hc z := expDensity_pos h (by rwa [hB] at hz)
  change g (WithLp.toLp 2 z) * φ (expAt H hc z) =
    ENNReal.ofReal (Real.exp (-(-Real.log (expDensity H hc z)))) * φ (expAt H hc z)
  rw [neg_neg, Real.exp_log h5, hg]
  rfl

/-- **THE EXPONENTIAL CHART OF A BOX ROUND THE UNIT**: Haar measure on the image of the box, with
the potential `-log` of the constant times the Jacobian. -/
def expChart {ρ : ℝ} (h : SmallSide H hc ρ) :
    CellChart (probHaar H) (expBox H hc ρ) (Fin (lieDimSubgroup H hc)) where
  a _ := -ρ
  b _ := ρ
  χ := expAt H hc
  v z := -Real.log (expDensity H hc z)
  lt _ := by linarith [h.1]
  measurable_χ := (continuous_expAt H hc).measurable
  measurable_v := (Real.measurable_log.comp (continuous_expDensity H hc).measurable).neg
  maps z hz := ⟨z, hz, rfl⟩
  eq := restrict_expBox h

theorem continuousOn_expChart_v {ρ : ℝ} (h : SmallSide H hc ρ) :
    ContinuousOn (expChart h).v (box (fun _ ↦ -ρ) fun _ ↦ ρ) :=
  ((continuous_expDensity H hc).continuousOn.log fun _ hz ↦ (expDensity_pos h hz).ne').neg

omit [CompactSpace H] in
variable (H hc) in
/-- The box of the chart round the element `p` of the group. -/
def expBoxAt (ρ : ℝ) (p : H) : Set H := (fun u ↦ u * p) '' expBox H hc ρ

omit [CompactSpace H] in
theorem mem_expBoxAt {ρ : ℝ} {p u : H} : u ∈ expBoxAt H hc ρ p ↔ u * p⁻¹ ∈ expBox H hc ρ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    change w * p * p⁻¹ ∈ expBox H hc ρ
    rwa [mul_inv_cancel_right]
  · intro hu
    exact ⟨u * p⁻¹, hu, inv_mul_cancel_right u p⟩

/-- **THE EXPONENTIAL CHART ROUND AN ELEMENT `p`** of the group: the exponential times `p`, with the
same box and the same potential for every `p`. -/
def expChartAt {ρ : ℝ} (h : SmallSide H hc ρ) (p : H) :
    CellChart (probHaar H) (expBoxAt H hc ρ p) (Fin (lieDimSubgroup H hc)) :=
  copy (image (expChart h) (measurableEmbedding_mulRight p)) (map_mul_right_eq_self _ p) rfl

omit [CompactSpace H] in
/-- Whether a value lies in the box round a value that is read off is a measurable question. -/
theorem measurableSet_mem_expBoxAt {Ω : Type*} [MeasurableSpace Ω] {ρ : ℝ} {u p : Ω → H}
    (hu : Measurable u) (hp : Measurable p) : MeasurableSet {ω | u ω ∈ expBoxAt H hc ρ (p ω)} := by
  have h1 : {ω | u ω ∈ expBoxAt H hc ρ (p ω)} =
      (fun ω ↦ u ω * (p ω)⁻¹) ⁻¹' expBox H hc ρ := by
    ext ω
    exact mem_expBoxAt
  rw [h1]
  exact (hu.mul hp.inv) (measurableSet_expBox H hc ρ)

end Group

/-! ## 3. Clean sets given by a set round a reference value -/

section Reference

variable {δ : Type*} {X : δ → Type*} {S : ∀ j, (∀ i, X i) → Set (X j)} {j : δ}

/-- CLEAN SETS BY A REFERENCE: a field is clean at `j` if its value at `j` lies in a set `S j y`,
for instance in a box round a value that the coarser cells give. -/
def cleanBy (S : ∀ j, (∀ i, X i) → Set (X j)) (j : δ) : Set (∀ i, X i) := {y | y j ∈ S j y}

/-- If the set of `j` does not read the value at `j`, it is the clean set with the others fixed. -/
theorem cleanAt_cleanBy [DecidableEq δ] {x : ∀ i, X i}
    (h : ∀ u, S j (update x j u) = S j x) : cleanAt (cleanBy S) x j = S j x := by
  ext u
  change update x j u j ∈ S j (update x j u) ↔ u ∈ S j x
  rw [update_self, h u]

theorem readOff_cleanBy {R : Finset δ} (hj : j ∈ R)
    (h : ∀ y z : ∀ i, X i, (∀ i ∈ R, i ≠ j → y i = z i) → S j y = S j z) :
    ReadOff R (cleanBy S j) := by
  intro y z hyz hy
  change z j ∈ S j z
  rw [← hyz j hj, ← h y z fun i hi _ ↦ hyz i hi]
  exact hy

end Reference

end

end Aperanton.ExponentialChartsOfCells4D
