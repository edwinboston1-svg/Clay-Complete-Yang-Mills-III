/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ForgettingTheOtherHalfFirst4D

/-!
# The slope of the swap defect from the one-link laws along a forgetting order
(`Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D`, `FTV1` to `FTV4`)

Roots 1104 and 1106 write the difference of two Gibbs means as a forgetting sum, one exact term
for each site. This module bounds the sum: a term is at most the distance in total variation of
the two one-site laws at that step times the range of the observable, and the range is kept by
every step. The result is a comparison of two weights with no smallness condition, and the slope
form of the paper's Theorem 8.21 with no interdependence matrix.

## What it binds

Root 1104's `forgetW`, `forgetObs`, `forgetSum`, `weight_zsite`, `weight_forgetW`,
`gibbs_sub_gibbs_eq_forgetSum`, `abs_gibbs_condExp_sub_condExp_le`; root 1106's `halfLinks0`,
`halfLinks1`, `defectSlope_eq_forgetSum_halves_add_mismatch`; `tv`, `cond`, `condExp`, `zsite`
with `cond_nonneg`, `cond_integral`, `integrable_cond_mul_obs`; `pinnedBlock`, `splitWeight`,
`iterStapledBoltzmann4D`.

## What it proves

1. **`FTV1` (`condExp_mem_of_mem`).** A one-site conditional mean, under any weight, of an
   observable with values in `[a, b]` has values in `[a, b]`.
2. **`FTV2` (`ForgetTVBound`, `abs_forgetSum_le_of_forgetTVBound`).** `ForgetTVBound τ l W W'`:
   along the list `l`, at each step the one-site laws at that site of the two weights, the
   earlier sites forgotten, are within `τ s` in total variation at every configuration. FROM
   it and an observable with values in `[a, b]`: the forgetting sum is at most
   `(Σ_{s ∈ l} τ s) (b - a)` in absolute value.
3. **`FTV3` (`abs_gibbs_sub_gibbs_le_of_forgetTVBound`).** THE COMPARISON OF TWO WEIGHTS WITH NO
   SMALLNESS CONDITION: for a list that holds every site,
   `|E_{W'}[g] - E_W[g]| ≤ (Σ_{s ∈ l} τ s) (b - a)`.
4. **`FTV4` (`abs_defectSlope_le_of_forgetTVBound`).** THE SLOPE FORM WITH NO INTERDEPENDENCE
   MATRIX. On the side `2 ^ (r + 1) L_c`, FROM the half box's pinned block of the plaquette sum
   with values in `[a, b]`, `ForgetTVBound τ₀` along the links of the first half for the full
   box's coarsest weight and the split weight with the second half forgotten, `ForgetTVBound τ₁`
   with the halves exchanged, and a bound `m` of the mismatch:
   `|slope| ≤ (Σ_{half 0} τ₀) (b - a) + (Σ_{half 1} τ₁) (b - a) + m`.

## Its strength

`FTV1` to `FTV3` take no hypothesis beyond the ones they name; no row sum below one is asked,
and `τ s ≤ 1` always. `FTV4` takes the range of the pinned block, the two families of one-link
distances and the mismatch (d); none of the three is derived here. The count read from root
961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section FTVSites

variable {S : Type*} [Finite S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`FTV1` (`condExp_mem_of_mem`).** A one-site conditional mean of an observable with values
    in `[a, b]` has values in `[a, b]`. -/
theorem condExp_mem_of_mem {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M) (s : S)
    {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K) {a b : ℝ} (hga : ∀ ω, a ≤ g ω)
    (hgb : ∀ ω, g ω ≤ b) (ω : S → G) :
    a ≤ condExp μ W s g ω ∧ condExp μ W s g ω ≤ b := by
  have : Fintype S := Fintype.ofFinite S
  have hint := integrable_cond_mul_obs (μ := μ) hW s hg ω
  have hc0 : ∀ v, 0 ≤ cond μ W s ω v := fun v ↦ cond_nonneg (μ := μ) hW s ω v
  constructor
  · change a ≤ ∫ v, cond μ W s ω v * g (Function.update ω s v) ∂μ
    calc a = ∫ v, cond μ W s ω v * a ∂μ := by
          rw [integral_mul_const, cond_integral hW s ω, one_mul]
      _ ≤ ∫ v, cond μ W s ω v * g (Function.update ω s v) ∂μ :=
          integral_mono ((cond_integrable hW s ω).mul_const a) hint
            (fun v ↦ mul_le_mul_of_nonneg_left (hga _) (hc0 v))
  · change ∫ v, cond μ W s ω v * g (Function.update ω s v) ∂μ ≤ b
    calc ∫ v, cond μ W s ω v * g (Function.update ω s v) ∂μ
        ≤ ∫ v, cond μ W s ω v * b ∂μ :=
          integral_mono hint ((cond_integrable hW s ω).mul_const b)
            (fun v ↦ mul_le_mul_of_nonneg_left (hgb _) (hc0 v))
      _ = b := by rw [integral_mul_const, cond_integral hW s ω, one_mul]

/-- **`FTV2` (`ForgetTVBound`).** Along a list of sites: at each step the one-site laws at that
    site of the two weights, the earlier sites of the list forgotten in both, are within `τ s`
    in total variation at every configuration. -/
def ForgetTVBound (μ : MeasureTheory.Measure G) (τ : S → ℝ) :
    List S → ((S → G) → ℝ) → ((S → G) → ℝ) → Prop
  | [], _, _ => True
  | s :: l, W, W' =>
      (∀ ω, tv μ (cond μ W' s ω) (cond μ W s ω) ≤ τ s) ∧
        ForgetTVBound μ τ l (zsite μ W s) (zsite μ W' s)

end FTVSites

section FTVGeneral

variable {S : Type*} [Fintype S] [DecidableEq S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`FTV2` (`abs_forgetSum_le_of_forgetTVBound`).** FROM `ForgetTVBound τ l W W'` and an
    observable with values in `[a, b]`: the forgetting sum along `l` is at most
    `(Σ_{s ∈ l} τ s) (b - a)` in absolute value. -/
theorem abs_forgetSum_le_of_forgetTVBound {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K)
    {a b : ℝ} (hga : ∀ ω, a ≤ g ω) (hgb : ∀ ω, g ω ≤ b) (τ : S → ℝ) {l : List S}
    (hτ : ForgetTVBound μ τ l W W') :
    |forgetSum μ l W W' g| ≤ (l.map τ).sum * (b - a) := by
  induction l generalizing W W' g with
  | nil =>
    have h0 : forgetSum μ ([] : List S) W W' g = 0 := rfl
    rw [h0]
    simp only [abs_zero, List.map_nil, List.sum_nil, zero_mul, le_refl]
  | cons s l ih =>
    have hτ' : (∀ ω, tv μ (cond μ W' s ω) (cond μ W s ω) ≤ τ s) ∧
        ForgetTVBound μ τ l (zsite μ W s) (zsite μ W' s) := hτ
    obtain ⟨h1, h2⟩ := hτ'
    have hterm : |gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω)| ≤
        τ s * (b - a) :=
      abs_gibbs_condExp_sub_condExp_le (μ := μ) hW hW' s hg h1 (fun ω x x' ↦ by
        rw [abs_le]
        constructor <;> linarith [hga (Function.update ω s x), hgb (Function.update ω s x),
          hga (Function.update ω s x'), hgb (Function.update ω s x')])
    have hrest := ih (weight_zsite (μ := μ) hW s) (weight_zsite (μ := μ) hW' s)
      (condExp_obs (μ := μ) hW' s hg)
      (fun ω ↦ (condExp_mem_of_mem (μ := μ) hW' s hg hga hgb ω).1)
      (fun ω ↦ (condExp_mem_of_mem (μ := μ) hW' s hg hga hgb ω).2) h2
    have e4 : forgetSum μ (s :: l) W W' g =
        gibbs μ W (fun ω ↦ condExp μ W' s g ω - condExp μ W s g ω) +
          forgetSum μ l (zsite μ W s) (zsite μ W' s) (condExp μ W' s g) := rfl
    have e5 : ((s :: l).map τ).sum * (b - a) = τ s * (b - a) + (l.map τ).sum * (b - a) := by
      rw [List.map_cons, List.sum_cons, add_mul]
    rw [e4, e5, abs_le]
    have t1 := abs_le.mp hterm
    have t2 := abs_le.mp hrest
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]

/-- **`FTV3` (`abs_gibbs_sub_gibbs_le_of_forgetTVBound`).** THE COMPARISON OF TWO WEIGHTS WITH NO
    SMALLNESS CONDITION. For a list that holds every site, `ForgetTVBound τ l W W'` and an
    observable with values in `[a, b]`: `|E_{W'}[g] - E_W[g]| ≤ (Σ_{s ∈ l} τ s) (b - a)`. -/
theorem abs_gibbs_sub_gibbs_le_of_forgetTVBound {W W' : (S → G) → ℝ} {m M m' M' : ℝ}
    (hW : Weight W m M) (hW' : Weight W' m' M') {g : (S → G) → ℝ} {K : ℝ} (hg : Obs g K)
    {a b : ℝ} (hga : ∀ ω, a ≤ g ω) (hgb : ∀ ω, g ω ≤ b) (τ : S → ℝ) {l : List S}
    (hl : ∀ s, s ∈ l) (hτ : ForgetTVBound μ τ l W W') :
    |gibbs μ W' g - gibbs μ W g| ≤ (l.map τ).sum * (b - a) := by
  rw [gibbs_sub_gibbs_eq_forgetSum (μ := μ) hW hW' hg hl]
  exact abs_forgetSum_le_of_forgetTVBound hW hW' hg hga hgb τ hτ

end FTVGeneral

end

end Aperanton.Measure

namespace Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.LadderTrajectoryFirstDifferenceVarianceAndPatchFluctuation4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.HalfBoxAgainstFullBoxMeanOfABaseObservableOfTheLadder4D
open Aperanton.SplitWeightConditionalAndDiscrepancyFromFibreMeanMatch4D
open Aperanton.LadderFibreHypothesesInMeanSquareAndHalfBoxAgainstFullBox4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.TheTwoMeanSquareHypothesesAtASoftBottomRung4D
open Aperanton.SlopeFromTheMeanSquareOscillationOfThePinnedBlock4D
open Aperanton.ForgettingLadderComparisonAndTheWidthFlowOfTheSlope4D
open Aperanton.ForgettingTheOtherHalfFirst4D

noncomputable section

/-- **`FTV4` (`abs_defectSlope_le_of_forgetTVBound`).** THE SLOPE FORM WITH NO INTERDEPENDENCE
    MATRIX. On the side `2 ^ (r + 1) L_c`: FROM the half box's pinned block of the plaquette sum
    with values in `[a, b]`; `ForgetTVBound τ₀` along the links of the first half, for the full
    box's coarsest weight and the split weight with the links of the second half forgotten;
    `ForgetTVBound τ₁` with the halves exchanged; and a bound `m` of the mismatch:
    `|slope| ≤ (Σ_{half 0} τ₀) (b - a) + (Σ_{half 1} τ₁) (b - a) + m`. -/
theorem abs_defectSlope_le_of_forgetTVBound (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {a b : ℝ}
    (hPa : ∀ V_h : Link4D (boxHalf4D L_c) → G,
      a ≤ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V_h)
    (hPb : ∀ V_h : Link4D (boxHalf4D L_c) → G,
      pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V_h ≤ b)
    (τ₀ τ₁ : Link4D (boxFull4D L_c) → ℝ)
    (hτ₀ : Aperanton.Measure.ForgetTVBound (probHaar G) τ₀ (halfLinks0 L_c)
      (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
      (Aperanton.Measure.forgetW (probHaar G) (halfLinks1 L_c)
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))))
    (hτ₁ : Aperanton.Measure.ForgetTVBound (probHaar G) τ₁ (halfLinks1 L_c)
      (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
        (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1)))
      (Aperanton.Measure.forgetW (probHaar G) (halfLinks0 L_c)
        (splitWeight (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1)))))
    {m : ℝ}
    (hmis : |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj0 G L_c V)) +
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (fun V ↦ pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)
            (halfProj1 G L_c V)) -
        Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxFull4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s))| ≤ m) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤
      ((halfLinks0 L_c).map τ₀).sum * (b - a) + ((halfLinks1 L_c).map τ₁).sum * (b - a) +
        m := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  have hWs := splitWeight_weight hWh
  obtain ⟨K, hK⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  have h0 := Aperanton.Measure.abs_forgetSum_le_of_forgetTVBound (μ := probHaar G)
    (Aperanton.Measure.weight_forgetW hWf (halfLinks1 L_c))
    (Aperanton.Measure.weight_forgetW hWs (halfLinks1 L_c))
    (obs_comp_halfProj0 G L_c hK) (fun V ↦ hPa (halfProj0 G L_c V))
    (fun V ↦ hPb (halfProj0 G L_c V)) τ₀ hτ₀
  have h1 := Aperanton.Measure.abs_forgetSum_le_of_forgetTVBound (μ := probHaar G)
    (Aperanton.Measure.weight_forgetW hWf (halfLinks0 L_c))
    (Aperanton.Measure.weight_forgetW hWs (halfLinks0 L_c))
    (obs_comp_halfProj1 G L_c hK) (fun V ↦ hPa (halfProj1 G L_c V))
    (fun V ↦ hPb (halfProj1 G L_c V)) τ₁ hτ₁
  rw [defectSlope_eq_forgetSum_halves_add_mismatch G hs aSeq β₀ L_c r]
  have e0 := abs_le.mp h0
  have e1 := abs_le.mp h1
  have em := abs_le.mp hmis
  rw [abs_le]
  constructor <;> linarith [e0.1, e0.2, e1.1, e1.2, em.1, em.2]

end

end Aperanton.SlopeFromTheOneLinkLawsAlongAForgettingOrder4D
