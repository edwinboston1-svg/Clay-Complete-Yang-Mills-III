/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
import Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

/-!
# Stability of signed Wilson insertions at every later depth

A difference of integrable sources can have a discontinuous mark. At one step use the
nonnegative density before integrating the absolute value. The mass identity then applies to
the absolute difference, so iteration never enlarges the bound. In particular an exceptional
event need only be measured once under the original weight.
-/
namespace Aperanton.SignedErrorUnderEveryLaterStapledWilsonIntegration4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.SmoothingAndConservationOfIntegrableWilsonSources4D
open Aperanton.ResponseOfTheFiniteWilsonLawAgainstAnIntegrableDualTest4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)


omit [T2Space G] in
theorem difference_envelope (hs : Continuous s) (a : ℝ) {E F : Cfg N → ℝ}
    (he : Integrable E (linkHaar4D G N)) (hf : Integrable F (linkHaar4D G N)) (V : Cfg M) :
    |stepStapledWeight G s a E V - stepStapledWeight G s a F V| ≤
      stepStapledWeight G s a (fun U ↦ |E U - F U|) V := by
  have hk := continuous_stapledBlockKer_left G (Nf := N) hs a V
  unfold stepStapledWeight
  rw [← integral_sub (integrable_left _ hk he) (integrable_left _ hk hf)]
  refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae
    (Filter.Eventually.of_forall fun U ↦ ?_))
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_pos (stapledBlockKer_pos G hs a U V)]

variable (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)]

theorem difference_l1 (hs : Continuous s) (a : ℝ) {E F : Cfg N → ℝ}
    (he : Integrable E (linkHaar4D G N)) (hf : Integrable F (linkHaar4D G N)) :
    (∫ V, |stepStapledWeight G s a E V - stepStapledWeight G s a F V| ∂linkHaar4D G M) ≤
      ∫ U, |E U - F U| ∂linkHaar4D G N := by
  have hw : Integrable (fun U ↦ |E U - F U|) (linkHaar4D G N) := (he.sub hf).abs
  rw [← step_mass_of_integrable (M := M) hs a hw]
  exact integral_mono
    (integrable_continuous_linkHaar4D G
      ((smooth_step hs a he).sub (smooth_step hs a hf)).abs)
    (integrable_continuous_linkHaar4D G (smooth_step hs a hw))
    (difference_envelope hs a he hf)

theorem ladder_l1 (hs : Continuous s) (a : ℕ → ℝ) (r : ℕ)
    {E F : Cfg(scaleBox4D r M) → ℝ}
    (he : Integrable E (linkHaar4D G (scaleBox4D r M)))
    (hf : Integrable F (linkHaar4D G (scaleBox4D r M))) :
    (∫ V, |iterStapledWeight G s a M r E V - iterStapledWeight G s a M r F V|
        ∂linkHaar4D G M) ≤ ∫ U, |E U - F U| ∂linkHaar4D G (scaleBox4D r M) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    unfold iterStapledWeight
    exact (ih (integrable_continuous_linkHaar4D G (smooth_step hs (a r) he))
      (integrable_continuous_linkHaar4D G (smooth_step hs (a r) hf))).trans
        (difference_l1 (scaleBox4D r M) hs (a r) he hf)

theorem ladder_exception (hs : Continuous s) (a : ℕ → ℝ) (r : ℕ)
    {E F W : Cfg(scaleBox4D r M) → ℝ}
    (he : Integrable E (linkHaar4D G (scaleBox4D r M)))
    (hf : Integrable F (linkHaar4D G (scaleBox4D r M)))
    (hw : Integrable W (linkHaar4D G (scaleBox4D r M)))
    {D : Set (Cfg(scaleBox4D r M))} (hd : MeasurableSet D) {c b : ℝ}
    (h : ∀ U, |E U - F U| ≤ (c + D.indicator (fun _ ↦ b) U) * W U) :
    (∫ V, |iterStapledWeight G s a M r E V - iterStapledWeight G s a M r F V|
        ∂linkHaar4D G M) ≤
      c * (∫ U, W U ∂linkHaar4D G (scaleBox4D r M)) +
      b * (∫ U in D, W U ∂linkHaar4D G (scaleBox4D r M)) := by
  refine (ladder_l1 M hs a r he hf).trans ?_
  rw [← integral_indicator hd, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hw.const_mul c) ((hw.indicator hd).const_mul b)]
  refine integral_mono (he.sub hf).abs
    ((hw.const_mul c).add ((hw.indicator hd).const_mul b)) fun U ↦ ?_
  have hu := h U
  by_cases hu' : U ∈ D
  · simp only [Set.indicator_of_mem hu', add_mul] at hu ⊢
    exact hu
  · simp only [Set.indicator_of_notMem hu', add_zero, mul_zero] at hu ⊢
    exact hu

end
end Aperanton.SignedErrorUnderEveryLaterStapledWilsonIntegration4D
