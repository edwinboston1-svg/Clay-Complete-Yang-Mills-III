/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SourceThroughTwoWilsonBlocks4D

/-!
# Fine representation of an arbitrary retained test

The adjoint runs from coarse to fine. Pairing it with the fine weight
gives the integral of the actual iterated stapled weight against the
original test. All formulas retain the mass. For a fixed endpoint use
the last kernel as the test, leaving the other integrations unchanged.
-/
namespace Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.FineFibreGaussianShift4D Aperanton.TiltSlopeFromFirstWeightAndHalfVariance4D

open Aperanton.ColdTiltTransferBetweenTwoWeightPairs4D Aperanton.SourceThroughTwoWilsonBlocks4D

set_option autoImplicit false
noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {N M L : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (M μ)] [∀ μ, NeZero (L μ)]
  {s : G → ℝ}

local notation "Cfg" n:max => (Link4D n → G)

variable (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]

def backTest (s : G → ℝ) (a : ℕ → ℝ) (K : Cfg N → ℝ) :
    ∀ r : ℕ, Cfg(scaleBox4D r N) → ℝ
  | 0 => K
  | r + 1 => fun U ↦ ∫ V, stapledBlockKer G s (a r) U V * backTest s a K r V
      ∂linkHaar4D G (scaleBox4D r N)

theorem back_cont (hs : Continuous s) (a : ℕ → ℝ) {K : Cfg N → ℝ} (hK : Continuous K) :
    ∀ r : ℕ, Continuous (backTest N s a K r)
  | 0 => hK
  | r + 1 => continuous_integral_compact (linkHaar4D G (scaleBox4D r N))
      (fun U V ↦ stapledBlockKer G s (a r) U V * backTest N s a K r V)
      ((continuous_stapledBlockKer G hs (a r)).mul
        ((back_cont hs a hK r).comp continuous_snd))

theorem back_pos (hs : Continuous s) (a : ℕ → ℝ) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) :
    ∀ (r : ℕ) (U : Cfg(scaleBox4D r N)), 0 < backTest N s a K r U
  | 0, U => hp U
  | r + 1, U => by
    have hk : Continuous (fun V : Cfg(scaleBox4D r N) ↦ stapledBlockKer G s (a r) U V) :=
      (continuous_stapledBlockKer G hs (a r)).comp (continuous_const.prodMk continuous_id)
    exact integral_pos_linkHaar G (hk.mul (back_cont N hs a hK r))
      fun V ↦ mul_pos (stapledBlockKer_pos G hs (a r) U V) (back_pos hs a hK hp r V)

omit [T2Space G] in
theorem back_one (hs : Continuous s) (a : ℕ → ℝ) :
    ∀ (r : ℕ) (U : Cfg(scaleBox4D r N)), backTest N s a (fun _ ↦ 1) r U = 1
  | 0, _ => rfl
  | r + 1, U => by
    rw [backTest]
    simp_rw [back_one hs a r, mul_one]
    exact integral_stapledBlockKer G hs (a r) U

theorem transpose_ladder (hs : Continuous s) (a : ℕ → ℝ) {K : Cfg N → ℝ}
    (hK : Continuous K) :
    ∀ (r : ℕ) {W : Cfg(scaleBox4D r N) → ℝ}, Continuous W →
      (∫ V, iterStapledWeight G s a N r W V * K V ∂linkHaar4D G N) =
        ∫ U, W U * backTest N s a K r U ∂linkHaar4D G (scaleBox4D r N)
  | 0, _, _ => rfl
  | r + 1, W, hW => by
    rw [iterStapledWeight, transpose_ladder hs a hK r
      (continuous_stepStapledWeight G hs (a r) hW)]
    exact transpose_step hs (a r) hW (back_cont N hs a hK r)

variable (a : ℕ → ℝ) (r : ℕ)

def terminalMass (s : G → ℝ) (K : Cfg N → ℝ) (S : Cfg(scaleBox4D r N) → ℝ) :=
  ∫ V, iterStapledWeight G s a N r (fun U ↦ Real.exp (S U)) V * K V ∂linkHaar4D G N

def terminalMean (s : G → ℝ) (K : Cfg N → ℝ)
    (S F : Cfg(scaleBox4D r N) → ℝ) :=
  (∫ V, iterStapledWeight G s a N r (fun U ↦ Real.exp (S U) * F U) V * K V
    ∂linkHaar4D G N) / terminalMass N a r s K S

def fineLog (s : G → ℝ) (K : Cfg N → ℝ)
    (S : Cfg(scaleBox4D r N) → ℝ) (U : Cfg(scaleBox4D r N)) :=
  S U + Real.log (backTest N s a K r U)

theorem fineLog_cont (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S : Cfg(scaleBox4D r N) → ℝ} (hS : Continuous S) :
    Continuous (fineLog N a r s K S) :=
  hS.add ((back_cont N hs a hK r).log fun U ↦ (back_pos N hs a hK hp r U).ne')

theorem terminalMass_eq (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S : Cfg(scaleBox4D r N) → ℝ} (hS : Continuous S) :
    terminalMass N a r s K S = expZ G (fineLog N a r s K S) := by
  unfold terminalMass expZ fineLog
  rw [transpose_ladder N hs a hK r (W := fun U ↦ Real.exp (S U)) hS.rexp]
  simp_rw [Real.exp_add, Real.exp_log (back_pos N hs a hK hp r _)]

theorem terminalMean_eq (hs : Continuous s) {K : Cfg N → ℝ} (hK : Continuous K)
    (hp : ∀ V, 0 < K V) {S F : Cfg(scaleBox4D r N) → ℝ}
    (hS : Continuous S) (hF : Continuous F) :
    terminalMean N a r s K S F = expMean G (fineLog N a r s K S) F := by
  unfold terminalMean expMean
  rw [terminalMass_eq N a r hs hK hp hS, transpose_ladder N hs a hK r
    (W := fun U ↦ Real.exp (S U) * F U) (hS.rexp.mul hF)]
  apply congrArg (· / _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only [fineLog]
  rw [Real.exp_add, Real.exp_log (back_pos N hs a hK hp r U), mul_right_comm]

theorem terminalMass_one (hs : Continuous s) {S : Cfg(scaleBox4D r N) → ℝ} (hS : Continuous S) :
    terminalMass N a r s (fun _ ↦ 1) S = expZ G S := by
  rw [terminalMass_eq N a r hs continuous_const (fun _ ↦ zero_lt_one) hS]
  apply congrArg (expZ G)
  funext U
  simp only [fineLog, back_one N hs a, Real.log_one, add_zero]

/-- With one additional block this is the density at the individual retained field. -/
theorem endpoint_eq (hs : Continuous s) (b : ℝ) (Z : Cfg L)
    {S : Cfg(scaleBox4D r N) → ℝ} (hS : Continuous S) :
    stepStapledWeight G s b (iterStapledWeight G s a N r (fun U ↦ Real.exp (S U))) Z =
      expZ G (fineLog N a r s (fun V ↦ stapledBlockKer G s b V Z) S) := by
  have h := terminalMass_eq N a r hs (continuous_stapledBlockKer_left G hs b Z)
    (fun V ↦ stapledBlockKer_pos G hs b V Z) hS
  simpa only [terminalMass, stepStapledWeight, mul_comm (stapledBlockKer G s b _ Z)] using h

end
end Aperanton.AdjointTransportOfWilsonInsertionsAtEveryDepth4D
