/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SlopeFromOneAnchorAndTheOneLinkSensitivities4D
import Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

/-!
# The pinned block of the plaquette sum is the derivative in the coupling of the log of the
# base weight (`Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D`,
# `PBC1` to `PBC8`)

The kernels of the ladder take the widths `aSeq` and do not read the coupling. So the trajectory
weight at the coupling `β + τ` is the trajectory weight at `β` times `exp (τ · plaqSum)` of the
finest field: the coupling is the dial of the plaquette sum. With root 981 (the derivative of
the log of the dialled coarse weight) this gives the pinned block as a derivative.

## What it binds

`iterTrajBoltzmann`, `iterTrajPartition`, `iterStapledBoltzmann4D`, `pinnedBlock`, `plaqSum`,
`wilsonBoltzmann4D`; `dialledCoarseWeight`, `hasDerivAt_log_dialledCoarseWeight_zero` of root
981; `iterTrajPartition_eq_iterStapledBoltzmann4D`; `defectSlope_eq_brackets_add_mismatch`;
`gibbs`, `Weight`, `Obs`.

## What it proves

1. **`PBC1` (`iterTrajBoltzmann_add_coupling`).** THE KERNELS DO NOT READ THE COUPLING:
   `B_{β+τ}(V, ω) = B_β(V, ω) · exp (τ · plaqSum (top (V, ω)))`.
2. **`PBC2` (`iterStapledBoltzmann4D_add_coupling`).** The base weight at `β + τ` is the dialled
   coarse weight of the plaquette sum at the dial `τ`.
3. **`PBC3` (`hasDerivAt_log_iterStapledBoltzmann4D`).** THE PINNED BLOCK IS A DERIVATIVE: at
   fixed widths, the log of the base weight at the base field `V` has, in the coupling, the
   derivative `pinnedBlock (plaqSum) V`.
4. **`PBC4` (`hasDerivAt_iterStapledBoltzmann4D`).** The base weight has the derivative
   `W(V) · pinnedBlock (plaqSum) V`.
5. **`PBC5` (`hasDerivAt_log_seamDensity`).** The integrand of the mismatch (d),
   `P_h(π₀V) + P_h(π₁V) - P_f(V)`, is the derivative in the coupling of
   `log W_h(π₀V) + log W_h(π₁V) - log W_f(V)`, the log of the seam density at `V`.
6. **`PBC6` (`gibbs_add_sub`), `PBC7` (`abs_gibbs_sub_apply_le_of_osc`).** Linearity of a Gibbs
   mean in the form used; a Gibbs mean is within the oscillation of every value.
7. **`PBC8` (`abs_defectSlope_le_two_osc_add_sup_mismatch`).** WITHOUT A CHAIN RULE: if the half
   box's pinned block has oscillation at most `o` and the integrand of (d) is at most `μ_d` in
   absolute value, then `|slope| ≤ 2 o + μ_d`.

## Its strength

No hypothesis beyond the ones named; `PBC1` to `PBC5` hold for every continuous plaquette
function, every coupling, every sequence of widths that does not depend on the coupling, every
base box and every depth. A width that moves with the coupling adds the derivative in the width
to `PBC3`; it is not treated here. In `PBC8` the oscillation `o` and the bound `μ_d` are
hypotheses. The count read from root 961 stays seven.
-/

set_option autoImplicit false

namespace Aperanton.Measure

open MeasureTheory Finset
open scoped BigOperators

noncomputable section

section PBCGeneral

variable {S : Type*} [Fintype S] {G : Type*} [MeasurableSpace G]
  {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ] [Nonempty G]

/-- **`PBC6` (`gibbs_add_sub`).** A Gibbs mean of `f + g - h`. -/
theorem gibbs_add_sub {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f g h : (S → G) → ℝ} {K₁ K₂ K₃ : ℝ} (hf : Obs f K₁) (hg : Obs g K₂) (hh : Obs h K₃) :
    gibbs μ W (fun ω ↦ f ω + g ω - h ω) = gibbs μ W f + gibbs μ W g - gibbs μ W h := by
  classical
  have i1 : Integrable (fun ω ↦ W ω * f ω) (conf μ) := integrable_W_mul (μ := μ) hW hf
  have i2 : Integrable (fun ω ↦ W ω * g ω) (conf μ) := integrable_W_mul (μ := μ) hW hg
  have i3 : Integrable (fun ω ↦ W ω * h ω) (conf μ) := integrable_W_mul (μ := μ) hW hh
  have i12 : Integrable (fun ω ↦ W ω * f ω + W ω * g ω) (conf μ) := i1.add i2
  have e : ∫ ω, W ω * (f ω + g ω - h ω) ∂(conf μ) =
      ∫ ω, W ω * f ω ∂(conf μ) + ∫ ω, W ω * g ω ∂(conf μ) - ∫ ω, W ω * h ω ∂(conf μ) := by
    calc ∫ ω, W ω * (f ω + g ω - h ω) ∂(conf μ)
        = ∫ ω, (W ω * f ω + W ω * g ω) - W ω * h ω ∂(conf μ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      _ = (∫ ω, W ω * f ω + W ω * g ω ∂(conf μ)) - ∫ ω, W ω * h ω ∂(conf μ) :=
          integral_sub i12 i3
      _ = ∫ ω, W ω * f ω ∂(conf μ) + ∫ ω, W ω * g ω ∂(conf μ) -
          ∫ ω, W ω * h ω ∂(conf μ) := by rw [integral_add i1 i2]
  unfold gibbs
  rw [e, sub_div, add_div]

/-- **`PBC7` (`abs_gibbs_sub_apply_le_of_osc`).** If `f` has oscillation at most `o`, its Gibbs
    mean under any weight is within `o` of every value of `f`. -/
theorem abs_gibbs_sub_apply_le_of_osc {W : (S → G) → ℝ} {m M : ℝ} (hW : Weight W m M)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Obs f K) {o : ℝ} (ho : ∀ ω ω', |f ω - f ω'| ≤ o)
    (ω₀ : S → G) : |gibbs μ W f - f ω₀| ≤ o := by
  classical
  have h1 := le_gibbs_of_le (μ := μ) hW hf (f ω₀ - o)
    (fun ω ↦ by linarith [(abs_le.mp (ho ω ω₀)).1])
  have h2 := gibbs_le_of_le (μ := μ) hW hf (f ω₀ + o)
    (fun ω ↦ by linarith [(abs_le.mp (ho ω ω₀)).2])
  rw [abs_le]
  constructor <;> linarith

end PBCGeneral

end

end Aperanton.Measure

namespace Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D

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
open Aperanton.DialDerivativeOfLadderFreeEnergyIsTiltedPinnedBlock4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- **`PBC1` (`iterTrajBoltzmann_add_coupling`).** THE KERNELS DO NOT READ THE COUPLING: the
    trajectory weight at the coupling `β + τ` is the trajectory weight at `β` times
    `exp (τ · plaqSum)` of the finest field. -/
theorem iterTrajBoltzmann_add_coupling (s : G → ℝ) (aSeq : ℕ → ℝ) (β τ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G)
    (ω : TrajLink4D Nc r → G) :
    iterTrajBoltzmann G s aSeq (β + τ) Nc r V ω =
      iterTrajBoltzmann G s aSeq β Nc r V ω *
        Real.exp (τ * plaqSum s (trajTopConfig V ω)) := by
  unfold iterTrajBoltzmann
  have h : wilsonBoltzmann4D s (β + τ) (trajTopConfig V ω) =
      wilsonBoltzmann4D s β (trajTopConfig V ω) *
        Real.exp (τ * plaqSum s (trajTopConfig V ω)) := by
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- **`PBC2` (`iterStapledBoltzmann4D_add_coupling`).** The base weight at the coupling `β + τ`
    is the dialled coarse weight of the plaquette sum at the dial `τ`. -/
theorem iterStapledBoltzmann4D_add_coupling {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β τ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    iterStapledBoltzmann4D G s aSeq (β + τ) Nc r V =
      dialledCoarseWeight s aSeq β Nc r (plaqSum s) τ V := by
  rw [← iterTrajPartition_eq_iterStapledBoltzmann4D G hs aSeq (β + τ) Nc r V]
  unfold iterTrajPartition dialledCoarseWeight
  exact integral_congr_ae (Eventually.of_forall fun ω ↦
    iterTrajBoltzmann_add_coupling s aSeq β τ Nc r V ω)

/-- **`PBC3` (`hasDerivAt_log_iterStapledBoltzmann4D`).** THE PINNED BLOCK IS A DERIVATIVE: at
    fixed widths, the log of the base weight at `V` has, in the coupling, the derivative the
    pinned block of the plaquette sum at `V`. -/
theorem hasDerivAt_log_iterStapledBoltzmann4D {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    HasDerivAt (fun b : ℝ ↦ Real.log (iterStapledBoltzmann4D G s aSeq b Nc r V))
      (pinnedBlock s aSeq β Nc r (plaqSum s) V) β := by
  have h0 := hasDerivAt_log_dialledCoarseWeight_zero hs aSeq β Nc r
    (continuous_plaqSum (N := scaleBox4D r Nc) hs) V
  have h1 : HasDerivAt
      (fun τ : ℝ ↦ Real.log (dialledCoarseWeight s aSeq β Nc r (plaqSum s) τ V))
      (pinnedBlock s aSeq β Nc r (plaqSum s) V) (β - β) := by
    rw [sub_self]
    exact h0
  have h2 := h1.comp_sub_const β β
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  change Real.log (iterStapledBoltzmann4D G s aSeq b Nc r V) =
    Real.log (dialledCoarseWeight s aSeq β Nc r (plaqSum s) (b - β) V)
  rw [← iterStapledBoltzmann4D_add_coupling hs aSeq β (b - β) Nc r V, add_sub_cancel]

/-- **`PBC4` (`hasDerivAt_iterStapledBoltzmann4D`).** The base weight at `V` has, in the
    coupling, the derivative the weight times the pinned block of the plaquette sum. -/
theorem hasDerivAt_iterStapledBoltzmann4D {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V : Link4D Nc → G) :
    HasDerivAt (fun b : ℝ ↦ iterStapledBoltzmann4D G s aSeq b Nc r V)
      (iterStapledBoltzmann4D G s aSeq β Nc r V * pinnedBlock s aSeq β Nc r (plaqSum s) V)
      β := by
  have hpos : ∀ b : ℝ, 0 < iterStapledBoltzmann4D G s aSeq b Nc r V :=
    fun b ↦ iterStapledBoltzmann4D_pos' G hs aSeq b Nc r V
  have h := (hasDerivAt_log_iterStapledBoltzmann4D hs aSeq β Nc r V).exp
  rw [Real.exp_log (hpos β)] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun b ↦ (Real.exp_log (hpos b)).symm)

/-- **`PBC5` (`hasDerivAt_log_seamDensity`).** The integrand of the mismatch (d) is the
    derivative in the coupling of the log of the seam density at the base field `V`. -/
theorem hasDerivAt_log_seamDensity {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V : Link4D (boxFull4D L_c) → G) :
    HasDerivAt (fun b : ℝ ↦
        Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r (halfProj0 G L_c V)) +
          Real.log (iterStapledBoltzmann4D G s aSeq b (boxHalf4D L_c) r (halfProj1 G L_c V)) -
        Real.log (iterStapledBoltzmann4D G s aSeq b (boxFull4D L_c) r V))
      (pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) (halfProj0 G L_c V) +
          pinnedBlock s aSeq β (boxHalf4D L_c) r (plaqSum s) (halfProj1 G L_c V) -
        pinnedBlock s aSeq β (boxFull4D L_c) r (plaqSum s) V) β :=
  ((hasDerivAt_log_iterStapledBoltzmann4D hs aSeq β (boxHalf4D L_c) r (halfProj0 G L_c V)).add
    (hasDerivAt_log_iterStapledBoltzmann4D hs aSeq β (boxHalf4D L_c) r
      (halfProj1 G L_c V))).sub
    (hasDerivAt_log_iterStapledBoltzmann4D hs aSeq β (boxFull4D L_c) r V)

/-- **`PBC8` (`abs_defectSlope_le_two_osc_add_sup_mismatch`).** WITHOUT A CHAIN RULE: the slope
    is at most twice the oscillation of the half box's pinned block plus the largest absolute
    value of the integrand of (d). -/
theorem abs_defectSlope_le_two_osc_add_sup_mismatch {s : G → ℝ} (hs : Continuous s)
    (aSeq : ℕ → ℝ) (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) {o μd : ℝ}
    (hosc : ∀ V V' : Link4D (boxHalf4D L_c) → G,
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) V'| ≤ o)
    (hmis : ∀ V : Link4D (boxFull4D L_c) → G,
      |pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V) +
          pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V) -
        pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V| ≤ μd) :
    |defectSlope s β₀ (2 ^ (r + 1) * L_c)| ≤ 2 * o + μd := by
  obtain ⟨mf, Mf, hWf⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxFull4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxFull4D L_c) (r + 1) V)
  obtain ⟨mh, Mh, hWh⟩ := weight_of_continuous_pos
    (continuous_iterStapledBoltzmann4D' G hs aSeq β₀ (boxHalf4D L_c) (r + 1))
    (fun V ↦ iterStapledBoltzmann4D_pos' G hs aSeq β₀ (boxHalf4D L_c) (r + 1) V)
  obtain ⟨Kh, hKh⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxHalf4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxHalf4D L_c)) hs))
  obtain ⟨Kf, hKf⟩ := exists_obs_of_continuous
    (continuous_pinnedBlock G hs aSeq β₀ (boxFull4D L_c) (r + 1)
      (continuous_plaqSum (N := scaleBox4D (r + 1) (boxFull4D L_c)) hs))
  have hobs0 := obs_comp_halfProj0 G L_c hKh
  have hobs1 := obs_comp_halfProj1 G L_c hKh
  have hpt0 : ∀ V : Link4D (boxFull4D L_c) → G,
      |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V)| ≤ o :=
    fun V ↦ Aperanton.Measure.abs_gibbs_sub_apply_le_of_osc (μ := probHaar G) hWh hKh hosc
      (halfProj0 G L_c V)
  have hpt1 : ∀ V : Link4D (boxFull4D L_c) → G,
      |Aperanton.Measure.gibbs (probHaar G)
          (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
          (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) -
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V)| ≤ o :=
    fun V ↦ Aperanton.Measure.abs_gibbs_sub_apply_le_of_osc (μ := probHaar G) hWh hKh hosc
      (halfProj1 G L_c V)
  have hD := Aperanton.Measure.gibbs_add_sub (μ := probHaar G) hWf hobs0 hobs1 hKf
  have hMobs : Aperanton.Measure.Obs (fun V : Link4D (boxFull4D L_c) → G ↦
      pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj0 G L_c V) +
        pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s) (halfProj1 G L_c V) -
      pinnedBlock s aSeq β₀ (boxFull4D L_c) (r + 1) (plaqSum s) V) (Kh + Kh + Kf) :=
    ⟨(hobs0.meas.add hobs1.meas).sub hKf.meas, fun V ↦ by
      have a0 := abs_le.mp (hobs0.bd V)
      have a1 := abs_le.mp (hobs1.bd V)
      have a2 := abs_le.mp (hKf.bd V)
      rw [abs_le]
      constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2]⟩
  have hDabs := Aperanton.Measure.abs_gibbs_le (μ := probHaar G) hWf hMobs μd hmis
  rw [hD] at hDabs
  rw [defectSlope_eq_brackets_add_mismatch G hs aSeq β₀ L_c r]
  generalize Aperanton.Measure.gibbs (probHaar G)
    (iterStapledBoltzmann4D G s aSeq β₀ (boxHalf4D L_c) (r + 1))
    (pinnedBlock s aSeq β₀ (boxHalf4D L_c) (r + 1) (plaqSum s)) = c at hpt0 hpt1 ⊢
  have l0 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hWf hobs0 (c - o)
    (fun V ↦ by linarith [(abs_le.mp (hpt0 V)).2])
  have u0 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hWf hobs0 (c + o)
    (fun V ↦ by linarith [(abs_le.mp (hpt0 V)).1])
  have l1 := Aperanton.Measure.le_gibbs_of_le (μ := probHaar G) hWf hobs1 (c - o)
    (fun V ↦ by linarith [(abs_le.mp (hpt1 V)).2])
  have u1 := Aperanton.Measure.gibbs_le_of_le (μ := probHaar G) hWf hobs1 (c + o)
    (fun V ↦ by linarith [(abs_le.mp (hpt1 V)).1])
  have aD := abs_le.mp hDabs
  rw [abs_le]
  constructor <;> linarith [aD.1, aD.2]

end

end Aperanton.PinnedBlockIsTheCouplingDerivativeOfTheLogBaseWeight4D
