/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExactLayerBoundOfTheWilsonSliceCarriedToEveryLargeTruncation4D

/-!
# Three totals of the Wilson slice at the time two, carried to every large truncation

Namespace `Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D`.

For a weight of the planes `w` on a slice `M`, with `h` the square root of the weight of the
slice and `T(x, z)` the kernel of the transfer operator of the slice (`halfOf`, `kernelOf` of
root 1969), three totals:

* `kernelSq w = ∫∫ T(x, z)²`, the total of two stops of the time knob over the slice; for
  Wilson's weight of a carrier it is `wilsonPartition4D` on `cons4 2 M` (`kernelSq_wilsonP`);
* `halfTotal w = ∫ h²`, the total of the slice alone;
* `kernelForm w h = ∫∫ h(x) T(x, z) h(z)`, the total of two slices joined by one layer.

`threeTotals w = kernelSq w · (halfTotal w / kernelForm w h)²`.

The statements:

* `polyPartition4D_two_eq_kernelSq`: for the truncated weight `P`, `Z_K(2 × M) = kernelSq P`.
* `kernelSq_le`, `kernelSq_scale`, `threeTotals_scale`: `kernelSq` grows with the weight; a
  constant factor `c > 0` of the weight leaves `threeTotals` unchanged.
* `normTrace_two_le_of_exact_totals`: THE TRACE AT THE TIME TWO AT ONE TRUNCATION. For `β ≥ 0`
  and a truncation with gap below one: `normTrace 2` is at most
  `kernelSq S · (halfTotal S / (ϑ_K · kernelForm S h))²`, with `S` the exact weight of the
  truncations and `ϑ_K = formFactor`, which tends to one (`tendsto_formFactor`).
* `eventually_normTrace_two_le_of_shifted`, `eventually_normTrace_two_le_of_wilson`: THE
  BRIDGE IN THREE TOTALS. For every compact group, continuous unitary representation,
  `β ≥ 0` and slice: if `threeTotals w < E` at the exact weight `w` (the shifted one, or
  Wilson's `exp (β χ)`), then `normTrace 2 ≤ E` at every large truncation.
* `swapDefect4D_two_le_of_three_totals`, `su2_first_rung_of_three_totals`: on the slice `4³`,
  `threeTotals w < exp (a / 2)` makes the box of the side two read at most `a`; for SU(2),
  `0 < x₀ ≤ 241 / 2000` and `x₁ = carrierTwoLoopStep x₀`, `threeTotals w < exp (1 / 90)` at
  `x₁` gives the cold box at `x₁` and, for every large `M`,
  `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700` with `A(x₀; M) ≤ 1 / 700`.

The field it supplies: `hev` of `su2_first_rung_of_normTrace` (root 1966).
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix

namespace Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D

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
open Aperanton.TraceRung
open Aperanton.BondMoveDecimation4D (Plane4)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.NormalizedReplicaIdentityForTheWilsonMeasure4D
  (wilsonLayer wilsonLayer_continuous wilson_partition_eq_mass mass wilsonSlab slab)

noncomputable section

/-! ## Section 1. Real lemmas -/

private lemma ratio_compare {s₁ s₂ q₁ q₂ t₁ t₂ ϑ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂)
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hϑ : 0 < ϑ) (ht₂ : 0 < t₂) (ht : ϑ * t₂ ≤ t₁) :
    s₁ * (q₁ / t₁) ^ 2 ≤ s₂ * (q₂ / (ϑ * t₂)) ^ 2 := by
  have hϑt : 0 < ϑ * t₂ := mul_pos hϑ ht₂
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hϑt ht
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  have h2 : q₁ / t₁ ≤ q₂ / (ϑ * t₂) := div_le_div₀ hq₂.le hq hϑt ht
  have h3 : (q₁ / t₁) ^ 2 ≤ (q₂ / (ϑ * t₂)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hq₁.le ht₁.le) h2 2
  exact mul_le_mul hs h3 (sq_nonneg _) (le_trans hs₁ hs)

private lemma three_scale {A P s q t : ℝ} (hA : 0 < A) (hP : 0 < P) :
    A ^ 2 * s * (P * q / (A * (P * t))) ^ 2 = s * (q / t) ^ 2 := by
  have e2 : P * q / (A * (P * t)) = q / t / A := by
    rw [mul_left_comm A P t, mul_div_mul_left _ _ hP.ne', div_mul_eq_div_div_swap]
  rw [e2]
  have e3 : A ^ 2 * s * (q / t / A) ^ 2 = s * (q / t) ^ 2 * (A * A / (A * A)) := by ring
  rw [e3, div_self (mul_ne_zero hA.ne' hA.ne'), mul_one]

private lemma cInt {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Section 2. The total of two stops of the time knob -/

section Defs

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The total of two stops of the time knob over the slice: `∫∫ T(x, z)²`. -/
def kernelSq (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  ∫ V, ∫ W, kernelOf G M w V W ^ 2 ∂(sliceHaar3D G M) ∂(sliceHaar3D G M)

/-- The bound of the trace at the time two in three totals of the slice: the total of two
stops, times the square of the total of the slice over the total of two slices joined by one
layer. -/
def threeTotals (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (w : Plane4 → G → ℝ) : ℝ :=
  kernelSq G M w * (halfTotal G M w / kernelForm G M w (halfOf G w)) ^ 2

end Defs

section Layer

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

local notation "nP" => Fintype.card (Plaquette3D M)
local notation "nL" => Fintype.card (Link3D M)

theorem continuous_kernelSq_inner {w : Plane4 → G → ℝ} (hw : ∀ p, Continuous (w p)) :
    Continuous fun V : Link3D M → G ↦ ∫ W, kernelOf G M w V W ^ 2 ∂(sliceHaar3D G M) :=
  continuous_integral_compact (sliceHaar3D G M)
    (fun V W : Link3D M → G ↦ kernelOf G M w V W ^ 2) ((continuous_kernelOf G hw).pow 2)

/-- The total of two stops grows with the weight. -/
theorem kernelSq_le {w₁ w₂ : Plane4 → G → ℝ} {θ m : ℝ} (h : Sandwich w₁ w₂ θ m) :
    kernelSq G M w₁ ≤ kernelSq G M w₂ := by
  have hσ0 : 0 ≤ θ ^ nP := pow_nonneg h.theta_nonneg _
  have hlam0 : 0 ≤ θ ^ nL := pow_nonneg h.theta_nonneg _
  have hκ0 : 0 ≤ θ ^ nP * θ ^ nP * θ ^ nL := mul_nonneg (mul_nonneg hσ0 hσ0) hlam0
  have j₁ : Integrable (fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₁ V W ^ 2 ∂(sliceHaar3D G M)) (sliceHaar3D G M) :=
    cInt _ (continuous_kernelSq_inner G h.cont₁)
  have j₂ : Integrable (fun V : Link3D M → G ↦
      ∫ W, kernelOf G M w₂ V W ^ 2 ∂(sliceHaar3D G M)) (sliceHaar3D G M) :=
    cInt _ (continuous_kernelSq_inner G h.cont₂)
  unfold kernelSq
  refine integral_mono j₁ j₂ fun V ↦ ?_
  have i₁ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₁ V W ^ 2) (sliceHaar3D G M) :=
    cInt _ ((continuous_kernelOf_left G h.cont₁ V).pow 2)
  have i₂ : Integrable (fun W : Link3D M → G ↦ kernelOf G M w₂ V W ^ 2) (sliceHaar3D G M) :=
    cInt _ ((continuous_kernelOf_left G h.cont₂ V).pow 2)
  change ∫ W, kernelOf G M w₁ V W ^ 2 ∂(sliceHaar3D G M) ≤
    ∫ W, kernelOf G M w₂ V W ^ 2 ∂(sliceHaar3D G M)
  refine integral_mono i₁ i₂ fun W ↦ ?_
  have hk := kernelOf_sandwich G h V W
  have h0 : 0 ≤ kernelOf G M w₁ V W :=
    le_trans (mul_nonneg hκ0 (le_trans zero_le_one (kernelOf_bounds G h V W).1)) hk.1
  exact pow_le_pow_left₀ h0 hk.2 2

omit [T2Space G] [SecondCountableTopology G] in
theorem kernelSq_scale {c : ℝ} (hc : 0 ≤ c) (w : Plane4 → G → ℝ) :
    kernelSq G M (fun p g ↦ c * w p g) = (c ^ nP * c ^ nL) ^ 2 * kernelSq G M w := by
  unfold kernelSq
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  change ∫ W, kernelOf G M (fun p g ↦ c * w p g) V W ^ 2 ∂(sliceHaar3D G M) =
    (c ^ nP * c ^ nL) ^ 2 * ∫ W, kernelOf G M w V W ^ 2 ∂(sliceHaar3D G M)
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
  change kernelOf G M (fun p g ↦ c * w p g) V W ^ 2 =
    (c ^ nP * c ^ nL) ^ 2 * kernelOf G M w V W ^ 2
  rw [kernelOf_scale G hc w V W]
  ring

omit [T2Space G] [SecondCountableTopology G] in
/-- **The three totals do not see a constant factor of the weight.** -/
theorem threeTotals_scale {c : ℝ} (hc : 0 < c) (w : Plane4 → G → ℝ) :
    threeTotals G M (fun p g ↦ c * w p g) = threeTotals G M w := by
  have hs : Real.sqrt (c ^ nP) * Real.sqrt (c ^ nP) = c ^ nP :=
    Real.mul_self_sqrt (pow_nonneg hc.le _)
  have hh : halfOf G (fun p g ↦ c * w p g) =
      fun V : Link3D M → G ↦ Real.sqrt (c ^ nP) * halfOf G w V :=
    funext fun V ↦ halfOf_scale hc.le w V
  have e : kernelForm G M (fun p g ↦ c * w p g) (halfOf G (fun p g ↦ c * w p g)) =
      c ^ nP * c ^ nL * (c ^ nP * kernelForm G M w (halfOf G w)) := by
    rw [hh, kernelForm_scale G hc.le, kernelForm_smul, hs]
  unfold threeTotals
  rw [e, kernelSq_scale G hc.le, halfTotal_scale G hc.le]
  exact three_scale (mul_pos (pow_pos hc _) (pow_pos hc _)) (pow_pos hc _)

end Layer

/-! ## Section 3. The truncations and the bridge -/

section Truncated

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The truncated total of two stops of the time knob is the double integral of the square
of the truncated kernel.** -/
theorem polyPartition4D_two_eq_kernelSq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) :
    polyPartition4D G R β K (cons4 2 M) = kernelSq G M (polyP G R β K) := by
  have cφ : ∀ Γ : SliceMode M d K,
      Continuous (avgSliceFeat G R β Γ : (Link3D M → G) → ℝ) := fun Γ ↦
    continuous_avgSliceFeat G R β Γ
  have cP : ∀ p : Plane4, Continuous (polyP G R β K p) := fun _ ↦ continuous_wPoly G R β K
  have h1 : polyPartition4D G R β K (cons4 2 M) =
      (gramSlice G M R β (K := K) * gramSlice G M R β (K := K)).trace := by
    rw [trace_mul_self_eq_sum_gramEig_sq G M R β K]
    exact polyPartition4D_eq_sum_gramEig G R (K := K) hβ M 2 (by norm_num)
  have h2 : (gramSlice G M R β (K := K) * gramSlice G M R β (K := K)).trace =
      ∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K,
        (∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V ∂(sliceHaar3D G M)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Δ _ ↦ ?_
    change (∫ V, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)) *
        (∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V ∂(sliceHaar3D G M)) =
      (∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V ∂(sliceHaar3D G M)) ^ 2
    have e : ∫ V, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M) =
        ∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V ∂(sliceHaar3D G M) :=
      integral_congr_ae (Eventually.of_forall fun V ↦ mul_comm _ _)
    rw [e, sq]
  have h3 : ∀ Γ : SliceMode M d K,
      ∑ Δ : SliceMode M d K,
          (∫ V, avgSliceFeat G R β Δ V * avgSliceFeat G R β Γ V ∂(sliceHaar3D G M)) ^ 2 =
        kernelForm G M (polyP G R β K) (avgSliceFeat G R β Γ) := fun Γ ↦
    sum_sq_avgSliceFeat_eq G R hβ M K (cφ Γ)
  have hI : ∀ Γ : SliceMode M d K, Integrable (fun V : Link3D M → G ↦
      avgSliceFeat G R β Γ V *
        ∫ W, kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W ∂(sliceHaar3D G M))
      (sliceHaar3D G M) := fun Γ ↦
    cInt _ ((cφ Γ).mul (continuous_kernel_integral G cP (cφ Γ)))
  calc polyPartition4D G R β K (cons4 2 M)
      = ∑ Γ : SliceMode M d K, kernelForm G M (polyP G R β K) (avgSliceFeat G R β Γ) := by
        rw [h1, h2]
        exact Finset.sum_congr rfl fun Γ _ ↦ h3 Γ
    _ = ∫ V, ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
          ∫ W, kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W ∂(sliceHaar3D G M)
          ∂(sliceHaar3D G M) := (integral_finsetSum _ fun Γ _ ↦ hI Γ).symm
    _ = kernelSq G M (polyP G R β K) := by
        unfold kernelSq
        refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
        change ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
            ∫ W, kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W
              ∂(sliceHaar3D G M) =
          ∫ W, kernelOf G M (polyP G R β K) V W ^ 2 ∂(sliceHaar3D G M)
        have hJ : ∀ Γ : SliceMode M d K, Integrable (fun W : Link3D M → G ↦
            avgSliceFeat G R β Γ V *
              (kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W))
            (sliceHaar3D G M) := fun Γ ↦
          cInt _ (continuous_const.mul ((continuous_kernelOf_left G cP V).mul (cφ Γ)))
        calc ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
              ∫ W, kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W
                ∂(sliceHaar3D G M)
            = ∑ Γ : SliceMode M d K, ∫ W, avgSliceFeat G R β Γ V *
                (kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W)
                ∂(sliceHaar3D G M) :=
              Finset.sum_congr rfl fun Γ _ ↦ (integral_const_mul _ _).symm
          _ = ∫ W, ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
                (kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W)
                ∂(sliceHaar3D G M) := (integral_finsetSum _ fun Γ _ ↦ hJ Γ).symm
          _ = ∫ W, kernelOf G M (polyP G R β K) V W ^ 2 ∂(sliceHaar3D G M) := by
              refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
              change ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
                  (kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W) =
                kernelOf G M (polyP G R β K) V W ^ 2
              have e := sum_avgSliceFeat_mul G R (K := K) hβ M V W
              calc ∑ Γ : SliceMode M d K, avgSliceFeat G R β Γ V *
                    (kernelOf G M (polyP G R β K) V W * avgSliceFeat G R β Γ W)
                  = kernelOf G M (polyP G R β K) V W *
                      ∑ Γ : SliceMode M d K,
                        avgSliceFeat G R β Γ V * avgSliceFeat G R β Γ W := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun Γ _ ↦ by ring
                _ = kernelOf G M (polyP G R β K) V W ^ 2 := by rw [e, sq]

/-- The factor of the form at the square root of the weight tends to one. -/
theorem tendsto_formFactor (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (d : ℕ) (β : ℝ) :
    Tendsto (fun K : ℕ ↦ formFactor M d β K) atTop (nhds 1) := by
  have c1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hθ : Tendsto (fun K : ℕ ↦ 1 - truncGap d β K) atTop (nhds 1) := by
    have h := c1.sub (tendsto_truncGap d β)
    rw [sub_zero] at h
    exact h
  have hσ : Tendsto (fun K : ℕ ↦ halfFactor M d β K) atTop (nhds 1) := by
    have h := hθ.pow (Fintype.card (Plaquette3D M))
    rw [one_pow] at h
    exact h
  have hlam : Tendsto (fun K : ℕ ↦ layerFactor M d β K) atTop (nhds 1) := by
    have h := hθ.pow (Fintype.card (Link3D M))
    rw [one_pow] at h
    exact h
  have hκ : Tendsto (fun K : ℕ ↦ kernelFactor M d β K) atTop (nhds 1) := by
    have h := (hσ.mul hσ).mul hlam
    rw [mul_one, mul_one] at h
    exact h
  have h := (hσ.mul hκ).mul hσ
  rw [mul_one, mul_one] at h
  exact h

/-- **The trace at the time two at one truncation from the three exact totals.** For `β ≥ 0`
and a truncation with gap below one: `normTrace 2` is at most
`kernelSq S (halfTotal S / (ϑ_K kernelForm S h))²`, with `S` the exact weight of the
truncations and `ϑ_K = formFactor`. -/
theorem normTrace_two_le_of_exact_totals {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (K : ℕ) (hgap : truncGap d β K < 1) :
    normTrace G M R β K 2 ≤
      kernelSq G M (shiftedP G R β) *
        (halfTotal G M (shiftedP G R β) /
          (formFactor M d β K *
            kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)))) ^ 2 := by
  have hSW := sandwich_polyP_shiftedP R hβ K hgap.le
  have hq := zeroModeVec_form_pos G R hβ M K
  have h := normTrace_two_le_polyPartition4D_mul_sq G R hβ M K (zeroModeVec M d K) hq
  have e1 := zeroModeVec_form_eq_halfTotal G R β M K
  have e2 := zeroModeVec_image_sq_eq_kernelForm G R hβ M K
  rw [e1, e2, polyPartition4D_two_eq_kernelSq G R hβ M K] at h
  rw [e1] at hq
  refine le_trans h ?_
  have hθ : 0 < 1 - truncGap d β K := sub_pos.mpr hgap
  have hσ : 0 < (1 - truncGap d β K) ^ Fintype.card (Plaquette3D M) := pow_pos hθ _
  have hlam : 0 < (1 - truncGap d β K) ^ Fintype.card (Link3D M) := pow_pos hθ _
  have hϑ : 0 < formFactor M d β K :=
    mul_pos (mul_pos hσ (mul_pos (mul_pos hσ hσ) hlam)) hσ
  exact ratio_compare (integral_nonneg fun V ↦ integral_nonneg fun W ↦ sq_nonneg _)
    (kernelSq_le G hSW) hq (halfTotal_le G hSW) hϑ
    (lt_of_lt_of_le zero_lt_one (kernelForm_half_one_le G hSW)) (kernelForm_half_ge G hSW)

/-- **The bridge in three totals, from the exact weight of the truncations.** For `β ≥ 0` and a
slice `M`: if `threeTotals S < E` with `S = exp (β (d + 1 + χ))`, then `normTrace 2 ≤ E` at
every large truncation. -/
theorem eventually_normTrace_two_le_of_shifted {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {E : ℝ}
    (hlt : threeTotals G M (shiftedP G R β) < E) :
    ∀ᶠ K : ℕ in atTop, normTrace G M R β K 2 ≤ E := by
  have hS := sandwich_shiftedP_self (G := G) R hβ
  have ht1 : 1 ≤ kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) :=
    kernelForm_half_one_le G hS
  have ht0 : kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β)) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one ht1).ne'
  have hϑ := tendsto_formFactor M d β
  have hC : Tendsto (fun K : ℕ ↦ halfTotal G M (shiftedP G R β) /
      (formFactor M d β K * kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β))))
      atTop (nhds (halfTotal G M (shiftedP G R β) /
        (1 * kernelForm G M (shiftedP G R β) (halfOf G (shiftedP G R β))))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ halfTotal G M (shiftedP G R β)) atTop
      (nhds (halfTotal G M (shiftedP G R β)))).div (hϑ.mul_const _)
      (by rw [one_mul]; exact ht0)
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ kernelSq G M (shiftedP G R β)) atTop
    (nhds (kernelSq G M (shiftedP G R β)))).mul (hC.pow 2)
  rw [one_mul] at h
  have hev1 := h.eventually (gt_mem_nhds hlt)
  have hev2 := (tendsto_truncGap d β).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev1, hev2] with K hK1 hK2
  exact le_trans (normTrace_two_le_of_exact_totals G R hβ M K hK2) hK1.le

/-- **The bridge in three totals, from Wilson's weight.** For `β ≥ 0` and a slice `M`: if
`threeTotals w < E` at Wilson's weight `w = exp (β χ)`, then `normTrace 2 ≤ E` at every large
truncation. -/
theorem eventually_normTrace_two_le_of_wilson {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {E : ℝ}
    (hlt : threeTotals G M (wilsonP (charPlaq G R) β) < E) :
    ∀ᶠ K : ℕ in atTop, normTrace G M R β K 2 ≤ E := by
  have hc : 0 < Real.exp (β * ((d : ℝ) + 1)) := Real.exp_pos _
  refine eventually_normTrace_two_le_of_shifted G R hβ M ?_
  rw [shiftedP_eq_mul_wilsonP G R β, threeTotals_scale G hc]
  exact hlt

/-- For Wilson's weight of a carrier the total of two stops of the time knob over the slice is
the partition function of the time two over the slice. -/
theorem kernelSq_wilsonP {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    kernelSq G M (wilsonP C.wilsonPlaq β) =
      wilsonPartition4D G C.wilsonPlaq β (cons4 2 M) := by
  have hc := wilsonLayer_continuous C β M
  have h1 := wilson_partition_eq_mass C β M 0
  have h2 : wilsonPartition4D G C.wilsonPlaq β (cons4 2 M) =
      wilsonPartition4D G C.wilsonPlaq β (cons4 (2 * (0 + 1)) M) :=
    wilsonPartition4D_congr_sides G
      (congrArg (fun l ↦ cons4 l M) (show 2 = 2 * (0 + 1) by norm_num))
  have hint : Integrable (fun p : (Link3D M → G) × (Link3D M → G) ↦
      wilsonLayer C β M p.1 p.2 ^ 2) ((sliceHaar3D G M).prod (sliceHaar3D G M)) :=
    (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold kernelSq
  simp only [kernelOf_wilsonP]
  rw [h2, h1]
  exact (integral_prod _ hint).symm

/-- **The box of the side two from three totals of the slice `4³`.** For the plaquette function
of a representation and a coupling `β ≥ 0`: if `threeTotals w < exp (a / 2)` on the slice `4³`
at Wilson's weight `w = exp (β χ)`, the box of the side two reads at most `a`. -/
theorem swapDefect4D_two_le_of_three_totals {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) {a : ℝ}
    (hlt : threeTotals G (fun _ : Fin 3 ↦ 2 * 2) (wilsonP (charPlaq G R) β) <
      Real.exp (a / 2)) :
    swapDefect4D G (charPlaq G R) β 2 ≤ a :=
  swapDefect4D_le_of_eventually_normTrace_le_exp G R hβ 2
    (eventually_normTrace_two_le_of_wilson G R hβ (fun _ : Fin 3 ↦ 2 * 2) hlt)

end Truncated

/-- **The first rung of SU(2) from three totals of the slice `4³`.** For `0 < x₀ ≤ 241 / 2000`
and `x₁ = carrierTwoLoopStep x₀`: if at Wilson's weight `w = exp (x₁ χ)` on the slice `4³` the
total of two stops of the time knob, times the square of the total of the slice over the total
of two slices joined by one layer, is below `exp (1 / 90)`, then the coupling `x₁` has a cold
box, and there is a base side `M₁ > 0` such that for every `M ≥ M₁` the box of the side `M` at
`x₀` reads at most `1 / 700` and `A(x₁; 2M) ≤ A(x₀; M) + 1 / 700`. -/
theorem su2_first_rung_of_three_totals {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 241 / 2000)
    (hlt : threeTotals SU2Group (fun _ : Fin 3 ↦ 2 * 2)
      (wilsonP (charPlaq SU2Group
          (FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
            su2_carrier_faithful).rep)
        (carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
          su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀)) <
      Real.exp (1 / 90)) :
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
  have hx1 : (0 : ℝ) ≤ carrierTwoLoopStep (FaithfulGaugeCarrier.ofSimpleLieGroup
      su2IsCompactConnectedSimpleLieGroup su2_carrier_faithful) x₀ :=
    le_trans (by norm_num) (su2_carrierTwoLoopStep_ge hx₀)
  exact su2_first_rung_of_normTrace hx₀ hx₀'
    (eventually_normTrace_two_le_of_wilson SU2Group _ hx1 (fun _ : Fin 3 ↦ 2 * 2) hlt)

end

end Aperanton.ThreeTotalsOfTheWilsonSliceAtTheTimeTwoCarriedToEveryLargeTruncation4D
