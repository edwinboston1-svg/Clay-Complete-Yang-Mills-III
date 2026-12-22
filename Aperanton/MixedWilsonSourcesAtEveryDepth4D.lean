/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D
import Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D
import Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D

/-!
# Independent microscopic sources at arbitrary depth

The source increments are functions of the original links. Differentiation
acts on the logarithm of the integrated weight itself. A positive test
can fix one more retained field. The constant test retains the full
unnormalized mass. Directions and background sources may overlap.
-/
namespace Aperanton.MixedWilsonSourcesAtEveryDepth4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D
open Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D
open Aperanton.FiniteSourceBoundsThroughTwoWilsonBlocks4D
open Aperanton.CumulantLadderOfDialsAndTheFourPointCumulant4D

set_option autoImplicit false
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

def sourceShift {X : Type*} (S H : X → ℝ) (t : ℝ) (x : X) := S x + t * H x

def variation {X : Type*} (P : (X → ℝ) → ℝ) (H S : X → ℝ) :=
  deriv (fun t ↦ P (sourceShift S H t)) 0

theorem shift_cont {X : Type*} [TopologicalSpace X] {S H : X → ℝ}
    (hS : Continuous S) (hH : Continuous H) (t : ℝ) : Continuous (sourceShift S H t) :=
  hS.add (continuous_const.mul hH)

theorem shift_zero {X : Type*} (S H : X → ℝ) : sourceShift S H 0 = S := by
  funext U
  simp only [sourceShift, zero_mul, add_zero]

def sourceAction {ι : Type*} [Fintype ι] (s : G → ℝ) (β : ℝ)
    (φ : ι → Cfg N → ℝ) (z : ι → ℝ) (U : Cfg N) :=
  wilsonAction4D s β U + ∑ i, z i * φ i U

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
theorem sourceAction_cont {ι : Type*} [Fintype ι] (hs : Continuous s) (β : ℝ)
    {φ : ι → Cfg N → ℝ} (hφ : ∀ i, Continuous (φ i)) (z : ι → ℝ) :
    Continuous (sourceAction s β φ z) := by
  unfold sourceAction wilsonAction4D
  exact (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    hs.comp (continuous_plaquetteHolonomy4D G p))).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hφ i))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem sourceAction_add {ι : Type*} [Fintype ι] [DecidableEq ι] (s : G → ℝ) (β : ℝ)
    (φ : ι → Cfg N → ℝ) (z : ι → ℝ) (i : ι) (t : ℝ) :
    sourceAction s β φ (fun j ↦ z j + if j = i then t else 0) =
      sourceShift (sourceAction s β φ z) (φ i) t := by
  funext U
  simp [sourceAction, sourceShift, add_mul, Finset.sum_add_distrib, ite_mul, add_assoc]

variable (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℕ → ℝ) (r : ℕ)

def logRead (s : G → ℝ) (K : Cfg N → ℝ) (S : Cfg(scaleBox4D r N) → ℝ) :=
  Real.log (terminalMass N a r s K S)

theorem shift_exchange {X : Type*} (S H : X → ℝ) (t : ℝ) (F : X → ℝ) :
    (fun U ↦ sourceShift S H t U + F U) = sourceShift (fun U ↦ S U + F U) H t :=
  funext fun _ ↦ add_right_comm _ _ _

theorem logRead_shift (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S H : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hH : Continuous H) (t : ℝ) :
    logRead N a r s K (sourceShift S H t) =
      Real.log (expZ G (sourceShift (fineLog N a r s K S) H t)) := by
  unfold logRead
  rw [terminalMass_eq N a r hs hK hp (shift_cont hS hH t)]
  exact congrArg (fun F ↦ Real.log (expZ G F))
    (shift_exchange S H t (fun U ↦ Real.log (backTest N s a K r U)))

theorem first_source (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun u ↦ logRead N a r s K (sourceShift S F u))
      (expMean G (sourceShift (fineLog N a r s K S) F t) F) t := by
  simp_rw [logRead_shift N a r hs hK hp hS hF]
  exact hasDerivAt_log_expZ_tilt G (fineLog_cont N a r hs hK hp hS) hF t

theorem first_eq (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) :
    variation (logRead N a r s K) F S = expMean G (fineLog N a r s K S) F := by
  rw [variation, (first_source N a r hs hK hp hS hF 0).deriv, shift_zero]

theorem second_source (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F H : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) (hH : Continuous H) (t : ℝ) :
    HasDerivAt (fun u ↦ variation (logRead N a r s K) F (sourceShift S H u))
      (expCov G (sourceShift (fineLog N a r s K S) H t) F H) t := by
  have he (u) : variation (logRead N a r s K) F (sourceShift S H u) =
      expMean G (sourceShift (fineLog N a r s K S) H u) F := by
    rw [first_eq N a r hs hK hp (shift_cont hS hH u) hF]
    exact congrArg (fun B ↦ expMean G B F)
      (shift_exchange S H u (fun U ↦ Real.log (backTest N s a K r U)))
  simp_rw [he]
  exact hasDerivAt_expMean_tilt G (fineLog_cont N a r hs hK hp hS) hH hF t

theorem third_source (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F H J : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) (hH : Continuous H) (hJ : Continuous J) (t : ℝ) :
    HasDerivAt (fun u ↦ variation (variation (logRead N a r s K) F) H (sourceShift S J u))
      (expCum3 G (sourceShift (fineLog N a r s K S) J t) F H J) t := by
  have he (u) : variation (variation (logRead N a r s K) F) H (sourceShift S J u) =
      expCov G (sourceShift (fineLog N a r s K S) J u) F H := by
    rw [variation, (second_source N a r hs hK hp (shift_cont hS hJ u) hF hH 0).deriv,
      shift_zero]
    exact congrArg (fun B ↦ expCov G B F H)
      (shift_exchange S J u (fun U ↦ Real.log (backTest N s a K r U)))
  simp_rw [he]
  exact hasDerivAt_expCov_tilt (fineLog_cont N a r hs hK hp hS) hJ hF hH t

theorem fourth_source (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F H J T : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) (hH : Continuous H)
    (hJ : Continuous J) (hT : Continuous T) (t : ℝ) :
    HasDerivAt
      (fun u ↦ variation (variation (variation (logRead N a r s K) F) H) J (sourceShift S T u))
      (expCum4 G (sourceShift (fineLog N a r s K S) T t) F H J T) t := by
  have he (u) : variation (variation (variation (logRead N a r s K) F) H) J (sourceShift S T u) =
      expCum3 G (sourceShift (fineLog N a r s K S) T u) F H J := by
    rw [variation, (third_source N a r hs hK hp (shift_cont hS hT u) hF hH hJ 0).deriv,
      shift_zero]
    exact congrArg (fun B ↦ expCum3 G B F H J)
      (shift_exchange S T u (fun U ↦ Real.log (backTest N s a K r U)))
  simp_rw [he]
  exact hasDerivAt_expCum3_tilt (fineLog_cont N a r hs hK hp hS) hT hF hH hJ t

theorem uniform_source (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) {c ρ : ℝ} (hρ : ∀ U, |F U - c| ≤ ρ) (t : ℝ) :
    let P := logRead N a r s K
    variation (variation P F) F S ∈ Set.Icc 0 (ρ ^ 2) ∧
      P (sourceShift S F t) - P S - variation P F S * t ∈ Set.Icc 0 (ρ ^ 2 * t ^ 2 / 2) := by
  intro P
  have hb := fineLog_cont N a r hs hK hp hS
  constructor
  · unfold P
    rw [variation, (second_source N a r hs hK hp hS hF hF 0).deriv, shift_zero]
    exact ⟨expVar_nonneg G hb hF, expVar_le_sq_of_abs_sub_le G hb hF hρ⟩
  · have h := log_window hb hF hρ (f := fun u ↦ P (sourceShift S F u))
      (logRead_shift N a r hs hK hp hS hF) t
    rw [shift_zero] at h
    exact h

end
end Aperanton.MixedWilsonSourcesAtEveryDepth4D
