/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D

/-!
# The vacuum of the Wilson layer, and the first rung in the units of the law of the slice

Namespace `Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D`.

For a weight of the planes `w` on a slice `M`, with `h` the square root of the weight of the
slice, `L(x, z)` the layer between two slices and `T(x, z) = h(x) h(z) L(x, z)` (`halfOf`,
`layerOf`, `kernelOf` of root 1969):

* `vacLevel w` is the product over the links of the slice of the Haar mean of the weight of the
  time-like plane of the link. THE CONSTANT FUNCTION IS AN EIGENFUNCTION OF THE LAYER
  (`integral_layerOf_right`, `integral_layerOf_left`): for every `x`,
  `∫ L(x, z) dz = vacLevel w`, and the same in the first slot; before the mean over the
  time-like links, `integral_tempW_right` and `integral_tempW_left`.
* `kernelForm_shiftedP_nonneg`, `kernelForm_wilsonP_nonneg`: THE EXACT KERNEL IS OF POSITIVE
  TYPE. For `β ≥ 0` the form `∫∫ f(x) T(x, z) f(z)` of the exact weight is not negative at every
  continuous `f` (at a truncation it is a sum of squares, and the truncations converge by the
  sandwich of root 1969). `PosLayer w` holds the three properties used after it: `w` is
  continuous, positive, and its kernel is of positive type; `posLayer_wilsonP` gives it for
  Wilson's weight.
* `vacLevel_mul_sq_le_layer_form`: THE PART OF THE LAYER BEYOND THE CONSTANT FUNCTION IS OF
  POSITIVE TYPE. For every continuous `φ`, `vacLevel w (∫ φ)² ≤ ∫∫ φ(x) L(x, z) φ(z)`.
* `vacLevel_mul_sq_le_kernelForm_half`: at `φ = h²`, `vacLevel w q² ≤ t`, with `q = ∫ h²` the
  total of the slice and `t = ∫∫ h(x) T(x, z) h(z)`: under the law of the slice the mean of
  `k = L / vacLevel w` over two independent slices is at least one.
* `threeTotals_lt_of_variance`: THE THREE TOTALS FROM THE VARIANCE. For `E ≥ 1`,
  `kernelSq w q² - t² < (E - 1) (vacLevel w q²)²` gives `threeTotals w < E`; the hypothesis says
  that the variance of `k` is below `E - 1`.
* `exactTopTraceBound_lt_of_units`: THE TOP LEVEL TIMES THE TRACE IN THOSE UNITS. For `ρ ≥ 0`
  and `ε > 0`, `ρ (τ - vacLevel w q) < ε (vacLevel w q)²` gives `exactTopTraceBound w ρ < ε`,
  with `τ = ∫ T(x, x)`; the hypothesis says `ρ̃ Θ < ε` for `ρ̃ = ρ / (vacLevel w q)` and
  `Θ = τ / (vacLevel w q) - 1`.
* `swapDefect4D_two_le_of_variance`, `swapDefect4D_two_le_of_units`,
  `su2_first_rung_of_variance`, `su2_first_rung_of_units`: the box of the side two, and the
  first rung of SU(2), from either hypothesis on the slice `4³` at Wilson's weight.

The fields it supplies: `hlt` of `su2_first_rung_of_three_totals` (root 1970) and `hlt` of
`su2_first_rung_of_exact_layer_bound` (root 1969).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D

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
  (Plane4 tempW spatW tempPlane continuous_tempW_comp continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)

noncomputable section

/-! ## Section 1. Real lemmas -/

private lemma three_lt {s q t c E : ℝ} (hq : 0 < q) (hc : 0 < c) (ht : c * q ^ 2 ≤ t)
    (hE : 1 ≤ E) (h : s * q ^ 2 - t ^ 2 < (E - 1) * (c * q ^ 2) ^ 2) :
    s * (q / t) ^ 2 < E := by
  have hcq : 0 < c * q ^ 2 := mul_pos hc (pow_pos hq 2)
  have htpos : 0 < t := lt_of_lt_of_le hcq ht
  have h1 : (c * q ^ 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hcq.le ht 2
  have h2 : (E - 1) * (c * q ^ 2) ^ 2 ≤ (E - 1) * t ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hE)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos htpos 2)]
  linarith

private lemma top_units {ρ τ q t c ε : ℝ} (hρ : 0 ≤ ρ) (hq : 0 < q) (hc : 0 < c)
    (ht : c * q ^ 2 ≤ t) (hε : 0 < ε) (h : ρ * (τ - c * q) < ε * (c * q) ^ 2) :
    ρ * (τ - t / q) * (q / t) ^ 2 < ε := by
  have hcq : 0 < c * q ^ 2 := mul_pos hc (pow_pos hq 2)
  have htpos : 0 < t := lt_of_lt_of_le hcq ht
  have hu : 0 < q / t := div_pos hq htpos
  have hu1 : q / t * (c * q) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one htpos]
    linarith [show q * (c * q) = c * q ^ 2 by ring]
  have hu2 : (q / t) ^ 2 * (c * q) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg hu.le (mul_nonneg hc.le hq.le)) hu1
  have hD : τ - t / q ≤ τ - c * q := by
    have h3 : c * q ≤ t / q :=
      (le_div_iff₀ hq).mpr (by linarith [show c * q * q = c * q ^ 2 by ring])
    linarith
  calc ρ * (τ - t / q) * (q / t) ^ 2 ≤ ρ * (τ - c * q) * (q / t) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hρ) (sq_nonneg _)
    _ < ε * (c * q) ^ 2 * (q / t) ^ 2 := mul_lt_mul_of_pos_right h (pow_pos hu 2)
    _ = ε * ((q / t) ^ 2 * (c * q) ^ 2) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hu2 hε.le
    _ = ε := mul_one ε

private lemma cInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_pos_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) : 0 < ∫ x, f x ∂μ :=
  (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) (cInt μ hf)).mpr (by
    have hsupp : Function.support f = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
    rw [hsupp, measure_univ]
    exact one_pos)

/-! ## Section 2. The level of the constant function, and weights of positive type -/

section Defs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The level of the constant function under one layer: the product over the links of the slice
of the Haar mean of the weight of the time-like plane of the link. -/
def vacLevel (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  ∏ e : Link3D M, ∫ u, w (tempPlane e.2) u ∂(probHaar G)

/-- A weight of the planes that is continuous and positive, with the kernel of the transfer
operator of the slice of positive type on the continuous functions. -/
structure PosLayer (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : Prop where
  cont : ∀ p, Continuous (w p)
  pos : ∀ p g, 0 < w p g
  form_nonneg : ∀ f : (Link3D M → G) → ℝ, Continuous f → 0 ≤ kernelForm G M w f

end Defs

section Positive

variable {G : Type*} [Group G] {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem halfOf_pos {w : Plane4 → G → ℝ} (hpos : ∀ p g, 0 < w p g) (V : Link3D M → G) :
    0 < halfOf G w V := by
  unfold halfOf spatW
  exact Real.sqrt_pos.mpr (Finset.prod_pos fun p _ ↦ hpos _ _)

end Positive

/-! ## Section 3. The constant function under the layer -/

section Vacuum

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "μS" => sliceHaar3D G M

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral of the time-like plaquettes of one layer over the second slice, at fixed
time-like links: each plaquette gives the Haar mean of its weight. -/
theorem integral_tempW_right (w : Plane4 → G → ℝ) (τ : Site3D M → G) (V : Link3D M → G) :
    ∫ W, tempW G w τ V W ∂μS = vacLevel G M w := by
  unfold tempW sliceHaar3D vacLevel
  rw [integral_fintype_prod_eq_prod (fun (e : Link3D M) (u : G) ↦
      w (tempPlane e.2) (τ e.1 * u * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change ∫ x, w (tempPlane e.2) (τ e.1 * x * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)
      ∂(probHaar G) = ∫ u, w (tempPlane e.2) u ∂(probHaar G)
  exact (integral_mul_left_eq_self
      (fun x : G ↦ w (tempPlane e.2) (x * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹))
      (τ e.1)).trans
    ((integral_mul_right_eq_self (fun x : G ↦ w (tempPlane e.2) (x * (V e)⁻¹)) _).trans
      (integral_mul_right_eq_self (fun x : G ↦ w (tempPlane e.2) x) _))

omit [T2Space G] [SecondCountableTopology G] in
/-- The integral of the time-like plaquettes of one layer over the first slice. -/
theorem integral_tempW_left (w : Plane4 → G → ℝ) (τ : Site3D M → G) (W : Link3D M → G) :
    ∫ V, tempW G w τ V W ∂μS = vacLevel G M w := by
  unfold tempW sliceHaar3D vacLevel
  rw [integral_fintype_prod_eq_prod (fun (e : Link3D M) (u : G) ↦
      w (tempPlane e.2) (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * u⁻¹))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change ∫ x, w (tempPlane e.2) (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * x⁻¹)
      ∂(probHaar G) = ∫ u, w (tempPlane e.2) u ∂(probHaar G)
  exact (integral_inv_eq_self
      (fun x : G ↦ w (tempPlane e.2) (τ e.1 * W e * (τ (shiftSite3D e.1 e.2))⁻¹ * x))
      (probHaar G)).trans
    (integral_mul_left_eq_self (fun x : G ↦ w (tempPlane e.2) x) _)

omit [T2Space G] in
/-- **The constant function is an eigenfunction of the layer.** For every first slice the
integral of the layer over the second slice is `vacLevel w`. -/
theorem integral_layerOf_right {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (V : Link3D M → G) :
    ∫ W, layerOf G M w V W ∂μS = vacLevel G M w := by
  have hc : Continuous fun q : (Link3D M → G) × (Site3D M → G) ↦ tempW G w q.2 V q.1 :=
    continuous_tempW_comp G hw continuous_snd continuous_const continuous_fst
  have hsw : ∫ W, ∫ τ, tempW G w τ V W ∂(siteHaar3D G M) ∂μS =
      ∫ τ, ∫ W, tempW G w τ V W ∂μS ∂(siteHaar3D G M) :=
    integral_integral_swap
      (f := fun (W : Link3D M → G) (τ : Site3D M → G) ↦ tempW G w τ V W) (cInt _ hc)
  unfold layerOf
  rw [hsw]
  simp_rw [integral_tempW_right G w _ V]
  rw [integral_const, probReal_univ, one_smul]

omit [T2Space G] in
/-- For every second slice the integral of the layer over the first slice is `vacLevel w`. -/
theorem integral_layerOf_left {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (W : Link3D M → G) :
    ∫ V, layerOf G M w V W ∂μS = vacLevel G M w := by
  have hc : Continuous fun q : (Link3D M → G) × (Site3D M → G) ↦ tempW G w q.2 q.1 W :=
    continuous_tempW_comp G hw continuous_snd continuous_fst continuous_const
  have hsw : ∫ V, ∫ τ, tempW G w τ V W ∂(siteHaar3D G M) ∂μS =
      ∫ τ, ∫ V, tempW G w τ V W ∂μS ∂(siteHaar3D G M) :=
    integral_integral_swap
      (f := fun (V : Link3D M → G) (τ : Site3D M → G) ↦ tempW G w τ V W) (cInt _ hc)
  unfold layerOf
  rw [hsw]
  simp_rw [integral_tempW_left G w _ W]
  rw [integral_const, probReal_univ, one_smul]

omit [T2Space G] [SecondCountableTopology G] in
theorem vacLevel_pos {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) : 0 < vacLevel G M w := by
  unfold vacLevel
  exact Finset.prod_pos fun e _ ↦ integral_pos_cont (probHaar G) (hw _) (hpos _)

omit [T2Space G] in
theorem halfTotal_pos {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p))
    (hpos : ∀ p g, 0 < w p g) : 0 < halfTotal G M w := by
  unfold halfTotal
  exact integral_pos_cont μS ((continuous_halfOf G hw).mul (continuous_halfOf G hw))
    fun V ↦ mul_pos (halfOf_pos hpos V) (halfOf_pos hpos V)

/-- **The part of the layer beyond the constant function is of positive type.** For a weight
with a kernel of positive type and every continuous `φ` of the slice:
`vacLevel w (∫ φ)² ≤ ∫∫ φ(x) L(x, z) φ(z)`. -/
theorem vacLevel_mul_sq_le_layer_form {w : Plane4 → G → ℝ} (hP : PosLayer G M w)
    {φ : (Link3D M → G) → ℝ} (hφ : Continuous φ) :
    vacLevel G M w * (∫ V, φ V ∂μS) ^ 2 ≤
      ∫ V, φ V * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS := by
  have hh : Continuous (halfOf G w : (Link3D M → G) → ℝ) := continuous_halfOf G hP.cont
  have hne : ∀ V : Link3D M → G, halfOf G w V ≠ 0 := fun V ↦ (halfOf_pos hP.pos V).ne'
  have hL : Continuous fun q : (Link3D M → G) × (Link3D M → G) ↦ layerOf G M w q.1 q.2 :=
    continuous_layerOf G hP.cont
  have hLV : ∀ V : Link3D M → G, Continuous fun W : Link3D M → G ↦ layerOf G M w V W :=
    fun V ↦ hL.comp (continuous_const.prodMk continuous_id)
  have hBc : Continuous fun V : Link3D M → G ↦ ∫ W, layerOf G M w V W * φ W ∂μS :=
    continuous_integral_compact μS (fun V W : Link3D M → G ↦ layerOf G M w V W * φ W)
      (hL.mul (hφ.comp continuous_snd))
  have hfc : ∀ a : ℝ, Continuous fun V : Link3D M → G ↦ (φ V - a) * (halfOf G w V)⁻¹ :=
    fun a ↦ (hφ.sub continuous_const).mul (hh.inv₀ hne)
  have hin : ∀ (a : ℝ) (V : Link3D M → G),
      ∫ W, kernelOf G M w V W * ((φ W - a) * (halfOf G w W)⁻¹) ∂μS =
        halfOf G w V * ((∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w) :=
    fun a V ↦ by
      have e1 : ∀ W : Link3D M → G,
          kernelOf G M w V W * ((φ W - a) * (halfOf G w W)⁻¹) =
            halfOf G w V * (layerOf G M w V W * φ W - a * layerOf G M w V W) := fun W ↦ by
        have e := mul_inv_cancel₀ (hne W)
        unfold kernelOf
        linear_combination (halfOf G w V * layerOf G M w V W * (φ W - a)) * e
      have hLVa : Continuous fun W : Link3D M → G ↦ a * layerOf G M w V W :=
        continuous_const.mul (hLV V)
      have j1 : Integrable (fun W : Link3D M → G ↦ layerOf G M w V W * φ W) μS :=
        cInt μS ((hLV V).mul hφ)
      have j2 : Integrable (fun W : Link3D M → G ↦ a * layerOf G M w V W) μS := cInt μS hLVa
      have e2 : ∫ W, (layerOf G M w V W * φ W - a * layerOf G M w V W) ∂μS =
          (∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w := by
        rw [integral_sub j1 j2, integral_const_mul, integral_layerOf_right G hP.cont V]
      calc ∫ W, kernelOf G M w V W * ((φ W - a) * (halfOf G w W)⁻¹) ∂μS
          = ∫ W, halfOf G w V * (layerOf G M w V W * φ W - a * layerOf G M w V W) ∂μS :=
            integral_congr_ae (Eventually.of_forall e1)
        _ = halfOf G w V * ∫ W, (layerOf G M w V W * φ W - a * layerOf G M w V W) ∂μS :=
            integral_const_mul _ _
        _ = halfOf G w V * ((∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w) := by
            rw [e2]
  have hBint : ∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS =
      vacLevel G M w * ∫ V, φ V ∂μS := by
    have hcp : Continuous fun q : (Link3D M → G) × (Link3D M → G) ↦
        layerOf G M w q.1 q.2 * φ q.2 := hL.mul (hφ.comp continuous_snd)
    have hsw : ∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS =
        ∫ W, ∫ V, layerOf G M w V W * φ W ∂μS ∂μS :=
      integral_integral_swap
        (f := fun V W : Link3D M → G ↦ layerOf G M w V W * φ W) (cInt _ hcp)
    have hinner : ∀ W : Link3D M → G,
        ∫ V, layerOf G M w V W * φ W ∂μS = vacLevel G M w * φ W := fun W ↦ by
      rw [integral_mul_const, integral_layerOf_left G hP.cont W]
    calc ∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS
        = ∫ W, ∫ V, layerOf G M w V W * φ W ∂μS ∂μS := hsw
      _ = ∫ W, vacLevel G M w * φ W ∂μS := integral_congr_ae (Eventually.of_forall hinner)
      _ = vacLevel G M w * ∫ V, φ V ∂μS := integral_const_mul _ _
  have hout : ∀ a : ℝ, kernelForm G M w (fun V ↦ (φ V - a) * (halfOf G w V)⁻¹) =
      (∫ V, φ V * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) -
          a * vacLevel G M w * (∫ V, φ V ∂μS) -
        a * (∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) + a * a * vacLevel G M w :=
    fun a ↦ by
      have e2 : ∀ V : Link3D M → G,
          (φ V - a) * (halfOf G w V)⁻¹ *
              ∫ W, kernelOf G M w V W * ((φ W - a) * (halfOf G w W)⁻¹) ∂μS =
            φ V * (∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w * φ V -
              a * (∫ W, layerOf G M w V W * φ W ∂μS) + a * a * vacLevel G M w := fun V ↦ by
        rw [hin a V]
        have e := inv_mul_cancel₀ (hne V)
        linear_combination
          ((φ V - a) * ((∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w)) * e
      have i1 : Integrable (fun V : Link3D M → G ↦
          φ V * ∫ W, layerOf G M w V W * φ W ∂μS) μS := cInt μS (hφ.mul hBc)
      have i2 : Integrable (fun V : Link3D M → G ↦ a * vacLevel G M w * φ V) μS :=
        cInt μS (continuous_const.mul hφ)
      have i3 : Integrable (fun V : Link3D M → G ↦
          a * ∫ W, layerOf G M w V W * φ W ∂μS) μS := cInt μS (continuous_const.mul hBc)
      have i12 : Integrable (fun V : Link3D M → G ↦
          φ V * (∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w * φ V) μS :=
        i1.sub i2
      have i123 : Integrable (fun V : Link3D M → G ↦
          φ V * (∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w * φ V -
            a * ∫ W, layerOf G M w V W * φ W ∂μS) μS := i12.sub i3
      have I2 : ∫ V, a * vacLevel G M w * φ V ∂μS = a * vacLevel G M w * ∫ V, φ V ∂μS :=
        integral_const_mul _ _
      have I3 : ∫ V, a * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS =
          a * ∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS := integral_const_mul _ _
      have I4 : ∫ _V : Link3D M → G, a * a * vacLevel G M w ∂μS =
          a * a * vacLevel G M w := by
        rw [integral_const, probReal_univ, one_smul]
      calc kernelForm G M w (fun V ↦ (φ V - a) * (halfOf G w V)⁻¹)
          = ∫ V, (φ V * (∫ W, layerOf G M w V W * φ W ∂μS) - a * vacLevel G M w * φ V -
              a * (∫ W, layerOf G M w V W * φ W ∂μS) + a * a * vacLevel G M w) ∂μS := by
            unfold kernelForm
            exact integral_congr_ae (Eventually.of_forall e2)
        _ = (∫ V, φ V * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) -
                a * vacLevel G M w * (∫ V, φ V ∂μS) -
              a * (∫ V, ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) +
            a * a * vacLevel G M w := by
            rw [integral_add i123 (integrable_const _), integral_sub i12 i3,
              integral_sub i1 i2, I2, I3, I4]
  have h0 := hP.form_nonneg _ (hfc (∫ V, φ V ∂μS))
  rw [hout (∫ V, φ V ∂μS), hBint] at h0
  have e3 : (∫ V, φ V * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) -
          (∫ V, φ V ∂μS) * vacLevel G M w * (∫ V, φ V ∂μS) -
        (∫ V, φ V ∂μS) * (vacLevel G M w * ∫ V, φ V ∂μS) +
      (∫ V, φ V ∂μS) * (∫ V, φ V ∂μS) * vacLevel G M w =
      (∫ V, φ V * ∫ W, layerOf G M w V W * φ W ∂μS ∂μS) -
        vacLevel G M w * (∫ V, φ V ∂μS) ^ 2 := by ring
  rw [e3] at h0
  linarith

/-- **Under the law of the slice the mean of the layer over two independent slices is at least
its level at the constant function**: `vacLevel w q² ≤ t`, with `q = ∫ h²` and
`t = ∫∫ h(x) T(x, z) h(z)`. -/
theorem vacLevel_mul_sq_le_kernelForm_half {w : Plane4 → G → ℝ} (hP : PosLayer G M w) :
    vacLevel G M w * halfTotal G M w ^ 2 ≤ kernelForm G M w (halfOf G w) := by
  have hh : Continuous (halfOf G w : (Link3D M → G) → ℝ) := continuous_halfOf G hP.cont
  have h := vacLevel_mul_sq_le_layer_form G hP (hh.mul hh)
  have e : kernelForm G M w (halfOf G w) =
      ∫ V, halfOf G w V * halfOf G w V *
        ∫ W, layerOf G M w V W * (halfOf G w W * halfOf G w W) ∂μS ∂μS := by
    unfold kernelForm
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    have e1 : ∀ W : Link3D M → G, kernelOf G M w V W * halfOf G w W =
        halfOf G w V * (layerOf G M w V W * (halfOf G w W * halfOf G w W)) := fun W ↦ by
      unfold kernelOf
      ring
    have e2 : ∫ W, kernelOf G M w V W * halfOf G w W ∂μS =
        halfOf G w V * ∫ W, layerOf G M w V W * (halfOf G w W * halfOf G w W) ∂μS :=
      (integral_congr_ae (Eventually.of_forall e1)).trans (integral_const_mul _ _)
    change halfOf G w V * ∫ W, kernelOf G M w V W * halfOf G w W ∂μS =
      halfOf G w V * halfOf G w V *
        ∫ W, layerOf G M w V W * (halfOf G w W * halfOf G w W) ∂μS
    rw [e2]
    ring
  rw [e]
  exact h

/-- **The three totals from the variance.** For a weight with a kernel of positive type and
`E ≥ 1`: if `kernelSq w q² - t² < (E - 1) (vacLevel w q²)²`, then `threeTotals w < E`. -/
theorem threeTotals_lt_of_variance {w : Plane4 → G → ℝ} (hP : PosLayer G M w) {E : ℝ}
    (hE : 1 ≤ E)
    (hvar : kernelSq G M w * halfTotal G M w ^ 2 - kernelForm G M w (halfOf G w) ^ 2 <
      (E - 1) * (vacLevel G M w * halfTotal G M w ^ 2) ^ 2) :
    threeTotals G M w < E :=
  three_lt (halfTotal_pos G (M := M) hP.cont hP.pos) (vacLevel_pos G (M := M) hP.cont hP.pos)
    (vacLevel_mul_sq_le_kernelForm_half G hP) hE hvar

/-- **The top level times the trace in the units of the law of the slice.** For a weight with
a kernel of positive type, `ρ ≥ 0` and `ε > 0`: if
`ρ (τ - vacLevel w q) < ε (vacLevel w q)²`, then `exactTopTraceBound w ρ < ε`. -/
theorem exactTopTraceBound_lt_of_units {w : Plane4 → G → ℝ} (hP : PosLayer G M w) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (h : ρ * (kernelTrace G M w - vacLevel G M w * halfTotal G M w) <
      ε * (vacLevel G M w * halfTotal G M w) ^ 2) :
    exactTopTraceBound G M w ρ < ε :=
  top_units hρ (halfTotal_pos G (M := M) hP.cont hP.pos)
    (vacLevel_pos G (M := M) hP.cont hP.pos) (vacLevel_mul_sq_le_kernelForm_half G hP) hε h

end Vacuum

/-! ## Section 4. Wilson's weight is of positive type -/

section Wilson

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The exact kernel of the truncations is of positive type.** For `β ≥ 0` and every
continuous `f` of the slice the form of the kernel of the weight `exp (β (d + 1 + χ))` at `f`
is not negative. -/
theorem kernelForm_shiftedP_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    0 ≤ kernelForm G M (shiftedP G R β) f := by
  have c1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hθ : Tendsto (fun K : ℕ ↦ 1 - truncGap d β K) atTop (nhds 1) := by
    have h := c1.sub (tendsto_truncGap d β)
    rw [sub_zero] at h
    exact h
  have hκ : Tendsto (fun K : ℕ ↦
      (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) *
          (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) *
        (1 - truncGap d β K) ^ Fintype.card (Link3D M)) atTop (nhds 1) := by
    have h := ((hθ.pow (Fintype.card (Plaquette3D M))).mul
      (hθ.pow (Fintype.card (Plaquette3D M)))).mul (hθ.pow (Fintype.card (Link3D M)))
    rw [one_pow, one_pow, mul_one, mul_one] at h
    exact h
  have hlim : Tendsto (fun K : ℕ ↦ kernelForm G M (shiftedP G R β) f +
      (1 - (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) *
            (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) *
          (1 - truncGap d β K) ^ Fintype.card (Link3D M)) *
          (Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Plaquette3D M) *
            Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Link3D M)) *
        ∫ V, f V * f V ∂(sliceHaar3D G M)) atTop
      (nhds (kernelForm G M (shiftedP G R β) f)) := by
    have h := (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ kernelForm G M (shiftedP G R β) f) atTop
        (nhds (kernelForm G M (shiftedP G R β) f))).add
      (((c1.sub hκ).mul_const
          (Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Plaquette3D M) *
            Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Link3D M))).mul_const
        (∫ V, f V * f V ∂(sliceHaar3D G M)))
    rw [sub_self, zero_mul, zero_mul, add_zero] at h
    exact h
  refine ge_of_tendsto hlim ?_
  filter_upwards [(tendsto_truncGap d β).eventually (gt_mem_nhds zero_lt_one)] with K hK
  have hSW := sandwich_polyP_shiftedP (G := G) R hβ K hK.le
  have h0 : 0 ≤ kernelForm G M (polyP G R β K) f := by
    rw [← sum_sq_avgSliceFeat_eq G R hβ M K hf]
    exact Finset.sum_nonneg fun Γ _ ↦ sq_nonneg _
  exact le_trans h0 (kernelForm_le_add G hSW hf)

/-- **The kernel of Wilson's weight is of positive type.** For `β ≥ 0` and every continuous
`f` of the slice the form of the kernel of the weight `exp (β χ)` at `f` is not negative. -/
theorem kernelForm_wilsonP_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {f : (Link3D M → G) → ℝ} (hf : Continuous f) :
    0 ≤ kernelForm G M (wilsonP (charPlaq G R) β) f := by
  have hc : 0 < Real.exp (β * ((d : ℝ) + 1)) := Real.exp_pos _
  have h := kernelForm_shiftedP_nonneg G R hβ M hf
  rw [shiftedP_eq_mul_wilsonP G R β, kernelForm_scale G hc.le] at h
  exact (mul_nonneg_iff_of_pos_left (mul_pos (pow_pos hc _) (pow_pos hc _))).mp h

/-- Wilson's weight is continuous, positive, and its kernel is of positive type. -/
theorem posLayer_wilsonP {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : PosLayer G M (wilsonP (charPlaq G R) β) where
  cont := fun _ ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_charPlaq G R))
  pos := fun _ _ ↦ Real.exp_pos _
  form_nonneg := fun _ hf ↦ kernelForm_wilsonP_nonneg G R hβ M hf

/-- **The box of the side two from the variance of the layer on the slice `4³`.** For the
plaquette function of a representation, `β ≥ 0` and `a ≥ 0`: with `w` Wilson's weight
`exp (β χ)`, if `kernelSq w q² - t² < (exp (a / 2) - 1) (vacLevel w q²)²` on the slice `4³`,
the box of the side two reads at most `a`. -/
theorem swapDefect4D_two_le_of_variance {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 ≤ a) {w : Plane4 → G → ℝ}
    (hw : w = wilsonP (charPlaq G R) β)
    (hvar : kernelSq G (fun _ : Fin 3 ↦ 2 * 2) w * halfTotal G (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
        kernelForm G (fun _ : Fin 3 ↦ 2 * 2) w (halfOf G w) ^ 2 <
      (Real.exp (a / 2) - 1) *
        (vacLevel G (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal G (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    swapDefect4D G (charPlaq G R) β 2 ≤ a := by
  subst hw
  exact swapDefect4D_two_le_of_three_totals G R hβ
    (threeTotals_lt_of_variance G (posLayer_wilsonP G R hβ _)
      (Real.one_le_exp (by linarith)) hvar)

/-- **The box of the side two from the top level and the trace of the layer in the units of
the law of the slice `4³`.** For the plaquette function of a representation, `β ≥ 0`, `ρ ≥ 0`
and `ε > 0`: with `w` Wilson's weight `exp (β χ)`, if `LayerBound w ρ` and
`ρ (τ - vacLevel w q) < ε (vacLevel w q)²` on the slice `4³`, the box of the side two reads at
most `2 ε`. -/
theorem swapDefect4D_two_le_of_units {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hε : 0 < ε) {w : Plane4 → G → ℝ}
    (hw : w = wilsonP (charPlaq G R) β)
    (hE : LayerBound G (fun _ : Fin 3 ↦ 2 * 2) w ρ)
    (h : ρ * (kernelTrace G (fun _ : Fin 3 ↦ 2 * 2) w -
          vacLevel G (fun _ : Fin 3 ↦ 2 * 2) w * halfTotal G (fun _ : Fin 3 ↦ 2 * 2) w) <
      ε * (vacLevel G (fun _ : Fin 3 ↦ 2 * 2) w *
        halfTotal G (fun _ : Fin 3 ↦ 2 * 2) w) ^ 2) :
    swapDefect4D G (charPlaq G R) β 2 ≤ 2 * ε := by
  subst hw
  exact swapDefect4D_two_le_of_exact_layer_bound G R hβ hρ0 hE
    (exactTopTraceBound_lt_of_units G (posLayer_wilsonP G R hβ _) hρ0 hε h)

end Wilson

/-! ## Section 5. The first rung of SU(2) in the units of the law of the slice -/

/-- **The first rung of SU(2) from the variance of the layer on the slice `4³`.** For
`0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀` and `w` Wilson's weight `exp (x₁ χ)`: if on
the slice `4³` `kernelSq w q² - t² < (exp (1 / 90) - 1) (vacLevel w q²)²` (under the law of the
slice the variance of the layer over its level at the constant function, over two independent
slices, is below `exp (1 / 90) - 1`), then the coupling `x₁` has a cold box, and there is a base
side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at `x₀` reads at most
`1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_variance {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    (hvar : kernelSq SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2 -
        kernelForm SU2Group (fun _ : Fin 3 ↦ 2 * 2) w (halfOf SU2Group w) ^ 2 <
      (Real.exp (1 / 90) - 1) *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ^ 2) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  subst hw
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  exact su2_first_rung_of_three_totals hx₀ hx₀'
    (threeTotals_lt_of_variance SU2Group (posLayer_wilsonP SU2Group _ hx1 _)
      (Real.one_le_exp (by norm_num)) hvar)

/-- **The first rung of SU(2) from the top level and the trace of the layer in the units of the
law of the slice `4³`.** For `0 < x₀ ≤ 241 / 2000`, `x₁ = carrierTwoLoopStep x₀`, `w` Wilson's
weight `exp (x₁ χ)` and `ρ ≥ 0`: if on the slice `4³` `LayerBound w ρ` and
`ρ (τ - vacLevel w q) < (exp (1 / 90) - 1) (vacLevel w q)²`, then the coupling `x₁` has a cold
box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at
`x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_units {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    {w : Plane4 → SU2Group → ℝ}
    (hw : w = wilsonP (charPlaq SU2Group
        (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
          su2_carrier_faithful).rep)
      (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
        su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hE : LayerBound SU2Group (fun _ : Fin 3 ↦ 2 * 2) w ρ)
    (h : ρ * (kernelTrace SU2Group (fun _ : Fin 3 ↦ 2 * 2) w -
          vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
            halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) <
      (Real.exp (1 / 90) - 1) *
        (vacLevel SU2Group (fun _ : Fin 3 ↦ 2 * 2) w *
          halfTotal SU2Group (fun _ : Fin 3 ↦ 2 * 2) w) ^ 2) :
    ColdCoupling
        (swapDefect4D SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).wilsonPlaq)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) ∧
      ∃ M₁ : ℕ, 0 < M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M ≤ 1 / 700 ∧
        swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq
            (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
              su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀) (2 * M) ≤
          swapDefect4D SU2Group
            (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
              su2_carrier_faithful).wilsonPlaq x₀ M + 1 / 700 := by
  subst hw
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  have hε : 0 < Real.exp (1 / 90) - 1 := by
    have h1 := Real.add_one_le_exp (1 / 90 : ℝ)
    linarith
  exact su2_first_rung_of_exact_layer_bound hx₀ hx₀' hρ0 hE
    (exactTopTraceBound_lt_of_units SU2Group (posLayer_wilsonP SU2Group _ hx1 _) hρ0 hε h)

end

end Aperanton.VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D
