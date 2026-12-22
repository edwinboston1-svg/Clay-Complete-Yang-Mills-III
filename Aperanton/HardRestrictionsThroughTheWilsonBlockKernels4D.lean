/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.RetainedWilsonResponsesWithFixedLinks4D
import Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D

/-!
# A hard microscopic constraint through Wilson blocking

Restriction belongs to the original integration domain. Its indicator
need not be continuous. Moving it into the fine Haar measure restores
a continuous integrand and hence a continuous first blocked weight.
The formula with fixed links restricts the pullback of the event.
-/
namespace Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.RetainedWilsonResponsesWithFixedLinks4D
open Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

omit [T2Space G] in
theorem first_cut {P : Cfg N → Cfg N} (hP : Continuous P) (s : G → ℝ) (a : ℝ)
    {S : Set (Cfg N)} (hS : MeasurableSet S) (W : Cfg N → ℝ) (V : Cfg M) :
    firstWith P s a (S.indicator W) V =
      ∫ U in P ⁻¹' S, stapledBlockKer G s a (P U) V * W (P U) ∂linkHaar4D G N := by
  unfold firstWith
  rw [← integral_indicator (hS.preimage hP.measurable)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
    by_cases h : P U ∈ S <;> simp [Set.indicator, h])

theorem first_cut_cont {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s) (a : ℝ)
    {S : Set (Cfg N)} (hS : MeasurableSet S) {W : Cfg N → ℝ} (hW : Continuous W) :
    Continuous (firstWith (M := M) P s a (S.indicator W)) := by
  rw [funext (first_cut (M := M) hP s a hS W)]
  exact continuous_integral_compact ((linkHaar4D G N).restrict (P ⁻¹' S))
    (fun V U ↦ stapledBlockKer G s a (P U) V * W (P U))
    (((continuous_stapledBlockKer G hs a).comp
      ((hP.comp continuous_snd).prodMk continuous_fst)).mul
        ((hW.comp hP).comp continuous_snd))

omit [T2Space G] in
theorem first_cut_transpose {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S) {W : Cfg N → ℝ} (hW : Continuous W)
    {H : Cfg M → ℝ} (hH : Continuous H) :
    (∫ V, firstWith P s a (S.indicator W) V * H V ∂linkHaar4D G M) =
      ∫ U in P ⁻¹' S, W (P U) *
        (∫ V, stapledBlockKer G s a (P U) V * H V ∂linkHaar4D G M) ∂linkHaar4D G N := by
  let ν := (linkHaar4D G N).restrict (P ⁻¹' S)
  have hc : Continuous (fun x : Cfg M × Cfg N ↦
      stapledBlockKer G s a (P x.2) x.1 * W (P x.2) * H x.1) :=
    (((continuous_stapledBlockKer G hs a).comp
      ((hP.comp continuous_snd).prodMk continuous_fst)).mul
        ((hW.comp hP).comp continuous_snd)).mul (hH.comp continuous_fst)
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (linkHaar4D G M).prod ν) (HasCompactSupport.of_compactSpace _)
  simp_rw [first_cut hP s a hS, ← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun V ↦ by dsimp only; ring)

variable (M L : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]

omit [T2Space G] in
theorem cut_chain {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a b : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S)
    {W : Cfg N → ℝ} (hW : Continuous W) (Z : Cfg L) :
    retain M P s a b (S.indicator W) Z =
      ∫ U in P ⁻¹' S, W (P U) *
        RetainedWilsonResponsesWithFixedLinks4D.chain M L s a b Z (P U) ∂linkHaar4D G N := by
  have h := first_cut_transpose hP hs a hS hW
    (continuous_stapledBlockKer_left G (Nf := M) hs b Z)
  simpa only [retain, stepStapledWeight, RetainedWilsonResponsesWithFixedLinks4D.chain,
     mul_comm (stapledBlockKer G s b _ Z)] using h

theorem cut_mass {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a b : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S)
    {W : Cfg N → ℝ} (hW : Continuous W) :
    (∫ Z, retain M P s a b (S.indicator W) Z ∂linkHaar4D G L) =
      ∫ U in P ⁻¹' S, W (P U) ∂linkHaar4D G N := by
  unfold retain
  rw [integral_stepStapledWeight G hs b (first_cut_cont hP hs a hS hW)]
  have h := first_cut_transpose hP hs a hS hW
    (continuous_const : Continuous fun _ : Cfg M ↦ (1 : ℝ))
  simpa only [mul_one, integral_stapledBlockKer G hs a] using h

theorem cut_mass_indicator {P : Cfg N → Cfg N} (hP : Continuous P) (hs : Continuous s)
    (a b : ℝ) {S : Set (Cfg N)} (hS : MeasurableSet S)
    {W : Cfg N → ℝ} (hW : Continuous W) :
    (∫ Z, retain M P s a b (S.indicator W) Z ∂linkHaar4D G L) =
      ∫ U, S.indicator W (P U) ∂linkHaar4D G N := by
  rw [cut_mass M L hP hs a b hS hW, ← integral_indicator (hS.preimage hP.measurable)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
    by_cases h : P U ∈ S <;> simp [Set.indicator, h])

theorem cut_ladder (hs : Continuous s) (a : ℕ → ℝ) {K : Cfg M → ℝ} (hK : Continuous K)
    (r : ℕ) {S : Set (Cfg(scaleBox4D r M))} (hS : MeasurableSet S)
    {W : Cfg(scaleBox4D r M) → ℝ} (hW : Continuous W) :
    (∫ V, iterStapledWeight G s a M r (S.indicator W) V * K V ∂linkHaar4D G M) =
      ∫ U in S, W U * backTest M s a K r U ∂linkHaar4D G (scaleBox4D r M) := by
  cases r with
  | zero =>
    rw [← integral_indicator hS]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by
      exact (Set.indicator_mul_left (i := U) (show Set (Cfg M) from S) W K).symm)
  | succ r =>
    have hi : Continuous (stepStapledWeight G (Nc := scaleBox4D r M) s (a r) (S.indicator W)) :=
      first_cut_cont (M := scaleBox4D r M) continuous_id hs (a r) hS hW
    rw [iterStapledWeight, transpose_ladder M hs a hK r hi]
    exact first_cut_transpose continuous_id hs (a r) hS hW (back_cont M hs a hK r)

theorem cut_ladder_mass (hs : Continuous s) (a : ℕ → ℝ)
    (r : ℕ) {S : Set (Cfg(scaleBox4D r M))} (hS : MeasurableSet S)
    {W : Cfg(scaleBox4D r M) → ℝ} (hW : Continuous W) :
    (∫ V, iterStapledWeight G s a M r (S.indicator W) V ∂linkHaar4D G M) =
      ∫ U in S, W U ∂linkHaar4D G (scaleBox4D r M) := by
  simpa only [back_one M hs a, mul_one] using
    cut_ladder M hs a (K := fun _ ↦ 1) continuous_const r hS hW

end
end Aperanton.HardRestrictionsThroughTheWilsonBlockKernels4D
