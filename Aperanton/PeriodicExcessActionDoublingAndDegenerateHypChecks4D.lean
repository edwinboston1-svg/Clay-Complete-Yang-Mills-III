/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
import Aperanton.PerfectDecimation
import Aperanton.CentreFluxSU2Sectors4D
import Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
import Aperanton.NestedBallConditionalTowerLaw4D
import Aperanton.NestedBallMartingaleMGFAndShellVariance4D
import Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

/-!
# Periodic-Box Vortex-Excess-Action Doubling Identities and Degenerate-Instance Controls for
  `DyadicTwistRatioStepLaw` and the Algebraic/Dipole Collar Bundles
  (`Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D`, `PEDH1`–`PEDH4`)

Serves `CURRENT STEP: 1.1.C2.f` of
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-PLAN-OF-RECORD-4D-PREREGISTRATION.md` and Section 4 of
`STDLIB/build/aperanton/exothen2/unify/agy/HANDOFF_TO_f0b73852.md` under the rule of `2026-11-28`
(staked prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §17, backed by
desk check `micro/poc15.out`).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
`W = 0`: Leibniz differentiation under product Haar measure, Fundamental Theorem of Calculus on
`[0, β]`, dyadic enlargement squaring (`68 * A^2`), product-Haar `β = 0` conditional expectation
constancy, and `n = 0` moment normalization. Zero proof holes, zero custom postulates, zero
kernel-bypass evaluators, zero direct `Mathlib.*` imports, and zero scratch imports.

## What this file proves

1. **`PEDH1` (Exact Periodic-Box Vortex-Excess-Action & Coupling-Integral Doubling Identities on
   `linkHaar4D G` — Act `1.1.C2.f`):**
   - Defines `twPlaqSum`, `twExpect`, and `periodicVortexExcessAction G s β N z` directly on
     `linkHaar4D G N`;
   - Tests degenerate `β = 0` (`Zt = 1`, `wilsonPartition4D = 1`, `periodicTwistRatio = 1`,
     `periodicFluxOdds = 0`) and trivial twist `z = 1` (`periodicVortexExcessAction = 0`);
   - Proves `hasDerivAt_twPartition`, `hasDerivAt_log_periodicTwistRatio`, and the exact periodic
     coupling-integral identities across all `β : ℝ`:
     `log (r(β; N') / r(β; N)^2) = ∫_0^β (2 * E_G(b; N) - E_G(b; N')) db` and
     `log (r(β; N') / r(β; N)) = ∫_0^β (E_G(b; N) - E_G(b; N')) db`.
2. **`PEDH2` (`DyadicTwistRatioStepLaw` Tested Beyond the Circle Model — Three Regimes):**
   - Degenerate `β = 0` on `SU2Group`: satisfied unconditionally for all `y_bar ∈ (0, 1)`, `δ > 0`;
   - **Positive-coupling `SU2Group` window `0 ≤ β ≤ 241 / 2000` vs `Circle` refutation at
     `β = 1 / 10 > 0`:** proves from `su2_cold_window_le_241` + `carrier_far` + `IC.hdoub` +
     `log_one_add_su2FluxHalf_le_Asu2` + `twistRatio_ge_of_fluxSum_le` that there exists `L₀ ≥ 2`
     such that for every `0 ≤ β ≤ 241 / 2000` (in particular `β = 1 / 10 > 0`) and every
     `a : SU2Twists`, `SU2Group`'s periodic twist ratio along `boxHalf4D (2^k * L₀)` satisfies
     `DyadicTwistRatioStepLaw` at `y_bar = 1 / 326`, while at the **same** `β = 1 / 10`, `Circle`'s
     `u1AspectTwistRatio (1 / 10) (cube4 (2^k * L₀))` **refutes** `DyadicTwistRatioStepLaw` for
     every `L₀` and every `δ > 0`;
   - **Non-vacuous hot start (`r₀ = 1 / 4 ≤ 1 - 1 / 326`):** proves that iterating the defect-free
     doubling map from `r₀ = 1 / 4` satisfies `DyadicTwistRatioStepLaw` non-vacuously with
     `δ = 1 / 5` (`r₀ = 1 / 4 → r₁ = 272 / 353 → r₂ > 1 - 1 / 326`).
3. **`PEDH3` (Degenerate `β = 0` & `q = 1` Controls for `SubGaussianDipoleCollarLayer2AHyp` and
   `RiccatiFreeLowEntropyLayer2AHyp`):**
   - Proves on `linkHaar4D G (cube4 M)` at `β = 0` that every shift-invariant `R`-local field `ψ`
     (in particular `plaqCubeCellField` for `1 ≤ R`) satisfies
     `annulusCondCentred G s 0 M R ψ z W = 0` identically for all `W`;
   - Verifies at `β = 0` (`1 ≤ R`) that `SubGaussianDipoleCollarLayer2AHyp`'s collar clause holds
     with degenerate zero dipole `X_dip = 0` (`c_rem = 0`) and `RiccatiFreeLowEntropyLayer2AHyp`'s
     low-entropy collar clause holds across all normalized densities `q`, and extracts the `q = 1`
     (`KL = 0`) `L¹` collar bound from `RiccatiFreeLowEntropyLayer2AHyp`.
4. **`PEDH4` (Rule of `2026-11-28` Degenerate `n = 0` Finding on
   `AlgebraicCollarContinuumSO4MasterHyp` & `AlgebraicCollarLayer3BAtLatticeLimitHyp`):**
   - Proves that the universal quantifier `∀ n : ℕ` at **`n = 0`** (`|Y|^0 = 1`) together with
     `ymExpect4D (G_locᶜ) ≤ C_lf_1 * exp(-γ_lf * R_m) → 0` **forces `1 ≤ M_mom`** (refuting
     `M_mom = 0` and every `M_mom < 1` in both `AlgebraicCollarContinuumSO4MasterHyp` and
     `AlgebraicCollarLayer3BAtLatticeLimitHyp` over any realized lattice limit);
   - Proves two-sided satisfiability for `M_mom = 1` at `β = 0` across **all** `n : ℕ` (`n = 0`
     and `n ≥ 1`), every `G_loc`, and every `W`.

## What this file does not prove

- It does not prove `(UNB)`, `(A)`, `hoffB`, `SubGaussianDipoleCollarLayer2AHyp`,
  `RiccatiFreeLowEntropyLayer2AHyp`, `AlgebraicCollarContinuumSO4MasterHyp`,
  `AlgebraicCollarLayer3BAtLatticeLimitHyp`, or `DyadicTwistRatioStepLaw` for `SU2Group` above the
  proved window `β ≤ 241 / 2000`.
- `PEDH1` gives the exact periodic-box coupling-integral identities for `(TW)` and doubling,
  leaving a lower bound on `2 * E_{SU(2)}(b; N) - E_{SU(2)}(b; N')` or
  `E_{SU(2)}(b; L) - E_{SU(2)}(b; 2*L)` at couplings of order one open.
- The four-dimensional continuum Yang–Mills mass gap is NOT proved.

## Entered into the library on 2026-12-07, with its grade at entry

From the scratch folder of the session f0b73852 (`STDLIB/build/aperanton/gate2_agy_20261206`);
the text is unchanged but for this section. GRADE: `PEDH1` binds `Zt` and `wilsonPartition4D`:
the derivative in the coupling of the logarithm of the twist ratio is minus the excess action of
the twist, and the doubling of a box is the integral over the coupling of a difference of two
excess actions. An identity; no bound of that integral is proved. `PEDH2`: the typed step law
holds for SU(2) at every coupling of the proved window and fails for the circle at `1/10`;
nothing is proved above the window. `PEDH3` and `PEDH4`: the typed hypotheses of roots 828 to
830 at the coupling zero, and one consequence of a clause of root 828 (`1 ≤ M_mom`).
-/

set_option autoImplicit false

namespace Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.Peristrophe
open Aperanton.ClayMillenniumSpec4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.PeriodicTwistWalshAndThickVortexStiffness4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.SwapDefectEnlargement Aperanton.PerfectCoverDecimation4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.OffDiagOSDatum
open Aperanton.IdentityCoverSpecSO4LatticeLimitCorrelatorWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.AlgebraicCollarContinuumSO4MasterAndQuantifiedGapWeld4D
open Aperanton.LowEntropyWeibullCollarAndRiccatiFreeQuantifiedClayWeld4D
open Aperanton.SubGaussianDipoleCollarAndSmallFieldHlow4D

noncomputable section

/-!
## Section 1 (`PEDH1`): Periodic-Box Vortex-Excess-Action & Coupling-Integral Doubling Identities
-/

/-- Plaquette action sum `∑_p s(ζ_p * U_p)` in the `ζ`-twisted periodic ensemble. -/
def twPlaqSum {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  ∑ p : Plaquette4D N, s (ζ p * plaquetteHolonomy4D U p)

/-- Expectation under the `ζ`-twisted Boltzmann weight `twBoltzmann s β ζ` on `linkHaar4D G N`. -/
def twExpect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (ζ : Plaquette4D N → G) (f : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, twBoltzmann s β ζ U * f U ∂(linkHaar4D G N)) /
    twPartition G s β N ζ

/-- Periodic-box vortex excess action `E_β[∑_p s(U_p)] - E_{β, z}[∑_p s(ζ_p U_p)]`. -/
def periodicVortexExcessAction (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) : ℝ :=
  ymExpect4D G s β N (twPlaqSum s 1) -
    twExpect G s β N (timeTwist 0 z) (twPlaqSum s (timeTwist 0 z))

private lemma continuous_twPlaqSum (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) :
    Continuous (twPlaqSum s ζ) := by
  unfold twPlaqSum
  exact continuous_finsetSum Finset.univ fun p _ ↦
    hs.comp (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

/-- **`PEDH1a` (`periodicTwistRatio_zero_and_trivialTwist`):**
    Degenerate `β = 0` and trivial-twist `z = 1` checks on `Zt`, `wilsonPartition4D`,
    `periodicTwistRatio`, `periodicFluxOdds`, and `periodicVortexExcessAction`. -/
theorem periodicTwistRatio_zero_and_trivialTwist
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) (β : ℝ) :
    Zt G s 0 N z = 1 ∧
    wilsonPartition4D G s 0 N = 1 ∧
    periodicTwistRatio G s 0 N z = 1 ∧
    periodicFluxOdds (periodicTwistRatio G s 0 N z) = 0 ∧
    periodicVortexExcessAction G s β N 1 = 0 := by
  have : IsProbabilityMeasure (linkHaar4D G N) := by
    unfold linkHaar4D; infer_instance
  have hZt0 : Zt G s 0 N z = 1 := by
    unfold Zt twPartition twBoltzmann
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hZ0 : wilsonPartition4D G s 0 N = 1 := by
    rw [← Zt_one G s 0 N]
    unfold Zt twPartition twBoltzmann
    simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hr0 : periodicTwistRatio G s 0 N z = 1 := by
    unfold periodicTwistRatio; rw [hZt0, hZ0, div_one]
  have hu0 : periodicFluxOdds (periodicTwistRatio G s 0 N z) = 0 := by
    rw [hr0]; unfold periodicFluxOdds; norm_num
  have hex1 : periodicVortexExcessAction G s β N 1 = 0 := by
    have htw1 : (timeTwist 0 (1 : Fin 4 → G) : Plaquette4D N → G) = 1 := by
      funext p; exact timeTwist_one 0 p
    unfold periodicVortexExcessAction twExpect ymExpect4D
    rw [htw1, twPartition_one]
    have hnum : (∫ U : Link4D N → G,
          twBoltzmann s β 1 U * twPlaqSum s 1 U ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G,
          wilsonBoltzmann4D s β U * twPlaqSum s 1 U ∂(linkHaar4D G N) :=
      integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [twBoltzmann_one])
    rw [hnum, sub_self]
  exact ⟨hZt0, hZ0, hr0, hu0, hex1⟩

/-- **`PEDH1b` (`hasDerivAt_twPartition`):**
    Leibniz differentiability of `twPartition G s · N ζ` on `linkHaar4D G N` at every `β : ℝ`. -/
theorem hasDerivAt_twPartition
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) :
    HasDerivAt (fun b : ℝ ↦ twPartition G s b N ζ)
      (∫ U : Link4D N → G, twBoltzmann s β ζ U * twPlaqSum s ζ U ∂(linkHaar4D G N)) β := by
  have : IsProbabilityMeasure (linkHaar4D G N) := by
    unfold linkHaar4D; infer_instance
  have hSc : Continuous (twPlaqSum s ζ) := continuous_twPlaqSum G hs ζ
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
  set B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ U : Link4D N → G, |twPlaqSum s ζ U| ≤ B := fun U ↦ by
    have h1 := hB₀ U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left B₀ 0)
  have h_bound : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      ‖twBoltzmann s b ζ U * twPlaqSum s ζ U‖ ≤ Real.exp ((|β| + 1) * B) * B := by
    refine Eventually.of_forall fun U b hb ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at hb
    have hb1 : |b| ≤ |β| + 1 := by linarith [abs_sub_abs_le_abs_sub b β]
    have hSU := hB U
    have hexp : twBoltzmann s b ζ U ≤ Real.exp ((|β| + 1) * B) := by
      unfold twBoltzmann
      apply Real.exp_le_exp.mpr
      change b * twPlaqSum s ζ U ≤ (|β| + 1) * B
      calc b * twPlaqSum s ζ U ≤ |b * twPlaqSum s ζ U| := le_abs_self _
        _ = |b| * |twPlaqSum s ζ U| := abs_mul _ _
        _ ≤ (|β| + 1) * B := mul_le_mul hb1 hSU (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (twBoltzmann_pos s b ζ U)]
    exact mul_le_mul hexp hSU (abs_nonneg _) (Real.exp_pos _).le
  have h_diff : ∀ᵐ U ∂(linkHaar4D G N), ∀ b ∈ Metric.ball β 1,
      HasDerivAt (fun b' : ℝ ↦ twBoltzmann s b' ζ U)
        (twBoltzmann s b ζ U * twPlaqSum s ζ U) b := by
    refine Eventually.of_forall fun U b _ ↦ ?_
    have h1 : HasDerivAt (fun b' : ℝ ↦ b' * twPlaqSum s ζ U) (twPlaqSum s ζ U) b := by
      simpa using (hasDerivAt_id b).mul_const (twPlaqSum s ζ U)
    unfold twBoltzmann twPlaqSum at h1 ⊢
    exact h1.exp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := linkHaar4D G N)
    (F := fun (b : ℝ) (U : Link4D N → G) ↦ twBoltzmann s b ζ U)
    (F' := fun (b : ℝ) (U : Link4D N → G) ↦ twBoltzmann s b ζ U * twPlaqSum s ζ U)
    (x₀ := β) (bound := fun _ ↦ Real.exp ((|β| + 1) * B) * B)
    (Metric.ball_mem_nhds β one_pos)
    (Eventually.of_forall fun b ↦
      (continuous_twBoltzmann G hs b ζ).aestronglyMeasurable)
    (integrable_continuous_linkHaar4D G (continuous_twBoltzmann G hs β ζ))
    ((continuous_twBoltzmann G hs β ζ).mul hSc).aestronglyMeasurable
    h_bound (integrable_const _) h_diff).2

private lemma continuous_periodicVortexExcessAction
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    Continuous (fun b : ℝ ↦ periodicVortexExcessAction G s b N z) := by
  have hdiff_tw : ∀ ζ : Plaquette4D N → G,
      Continuous (fun b : ℝ ↦ twExpect G s b N ζ (twPlaqSum s ζ)) := fun ζ ↦ by
    have hnum_diff : Differentiable ℝ (fun b : ℝ ↦
        ∫ U : Link4D N → G, twBoltzmann s b ζ U * twPlaqSum s ζ U ∂(linkHaar4D G N)) := by
      have : IsProbabilityMeasure (linkHaar4D G N) := by
        unfold linkHaar4D; infer_instance
      have hSc : Continuous (twPlaqSum s ζ) := continuous_twPlaqSum G hs ζ
      obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hSc.continuousOn
      set B : ℝ := max B₀ 0
      have hB_nn : 0 ≤ B := le_max_right B₀ 0
      have hB : ∀ U : Link4D N → G, |twPlaqSum s ζ U| ≤ B := fun U ↦ by
        have h1 := hB₀ U (Set.mem_univ U)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (le_max_left B₀ 0)
      intro β
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := linkHaar4D G N)
        (F := fun (b : ℝ) (U : Link4D N → G) ↦ twBoltzmann s b ζ U * twPlaqSum s ζ U)
        (F' := fun (b : ℝ) (U : Link4D N → G) ↦
          twBoltzmann s b ζ U * (twPlaqSum s ζ U) ^ 2)
        (x₀ := β) (bound := fun _ ↦ Real.exp ((|β| + 1) * B) * B ^ 2)
        (Metric.ball_mem_nhds β one_pos)
        (Eventually.of_forall fun b ↦
          ((continuous_twBoltzmann G hs b ζ).mul hSc).aestronglyMeasurable)
        (integrable_continuous_linkHaar4D G ((continuous_twBoltzmann G hs β ζ).mul hSc))
        ((continuous_twBoltzmann G hs β ζ).mul (hSc.pow 2)).aestronglyMeasurable
        (Eventually.of_forall fun U b hb ↦ by
          rw [Metric.mem_ball, Real.dist_eq] at hb
          have hb1 : |b| ≤ |β| + 1 := by linarith [abs_sub_abs_le_abs_sub b β]
          have hSU := hB U
          have hexp : twBoltzmann s b ζ U ≤ Real.exp ((|β| + 1) * B) := by
            unfold twBoltzmann
            apply Real.exp_le_exp.mpr
            change b * twPlaqSum s ζ U ≤ (|β| + 1) * B
            calc b * twPlaqSum s ζ U ≤ |b * twPlaqSum s ζ U| := le_abs_self _
              _ = |b| * |twPlaqSum s ζ U| := abs_mul _ _
              _ ≤ (|β| + 1) * B := mul_le_mul hb1 hSU (abs_nonneg _) (by positivity)
          have hsq : |(twPlaqSum s ζ U) ^ 2| ≤ B ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hSU 2
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (twBoltzmann_pos s b ζ U)]
          exact mul_le_mul hexp hsq (abs_nonneg _) (Real.exp_pos _).le)
        (integrable_const _)
        (Eventually.of_forall fun U b _ ↦ by
          have h1 : HasDerivAt (fun b' : ℝ ↦ b' * twPlaqSum s ζ U)
              (twPlaqSum s ζ U) b := by
            simpa using (hasDerivAt_id b).mul_const (twPlaqSum s ζ U)
          have h2 : HasDerivAt (fun b' : ℝ ↦ twBoltzmann s b' ζ U)
              (twBoltzmann s b ζ U * twPlaqSum s ζ U) b := by
            unfold twBoltzmann twPlaqSum at h1 ⊢
            exact h1.exp
          have h3 := h2.mul_const (twPlaqSum s ζ U)
          simpa [mul_assoc, sq] using h3)).2.differentiableAt
    have hden_diff : Differentiable ℝ (fun b : ℝ ↦ twPartition G s b N ζ) :=
      fun b ↦ (hasDerivAt_twPartition G hs b N ζ).differentiableAt
    exact hnum_diff.continuous.div hden_diff.continuous
      (fun b ↦ (twPartition_pos G hs b N ζ).ne')
  have h1 : ∀ b : ℝ, ymExpect4D G s b N (twPlaqSum s 1) =
      twExpect G s b N 1 (twPlaqSum s 1) := fun b ↦ by
    unfold ymExpect4D twExpect
    rw [twPartition_one]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [twBoltzmann_one])
  unfold periodicVortexExcessAction
  simp_rw [h1]
  exact (hdiff_tw 1).sub (hdiff_tw (timeTwist 0 z))

/-- **`PEDH1c` (`hasDerivAt_log_periodicTwistRatio`):**
    On every periodic 4-torus `N`, `d/dβ log r_G(β; N, z) = - periodicVortexExcessAction`. -/
theorem hasDerivAt_log_periodicTwistRatio
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G) :
    HasDerivAt (fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N z))
      (- periodicVortexExcessAction G s β N z) β := by
  have hd_zt : HasDerivAt (fun b : ℝ ↦ Real.log (Zt G s b N z))
      (twExpect G s β N (timeTwist 0 z) (twPlaqSum s (timeTwist 0 z))) β :=
    (hasDerivAt_twPartition G hs β N (timeTwist 0 z)).log
      (CentreFluxSwapSplit4D.Zt_pos G hs β N z).ne'
  have hd_z1 : HasDerivAt (fun b : ℝ ↦ Real.log (wilsonPartition4D G s b N))
      (ymExpect4D G s β N (twPlaqSum s 1)) β := by
    have h0 := (hasDerivAt_twPartition G hs β N 1).log (twPartition_pos G hs β N 1).ne'
    have hfn : (fun b : ℝ ↦ Real.log (twPartition G s b N 1)) =
        (fun b : ℝ ↦ Real.log (wilsonPartition4D G s b N)) := by
      funext b; rw [twPartition_one]
    have hval : (∫ U : Link4D N → G, twBoltzmann s β 1 U * twPlaqSum s 1 U ∂(linkHaar4D G N)) /
          twPartition G s β N 1 =
        ymExpect4D G s β N (twPlaqSum s 1) := by
      unfold ymExpect4D
      rw [twPartition_one]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [twBoltzmann_one])
    rwa [hfn, hval] at h0
  have hfn_eq : (fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N z)) =
      (fun b : ℝ ↦ Real.log (Zt G s b N z) - Real.log (wilsonPartition4D G s b N)) := by
    funext b
    unfold periodicTwistRatio
    exact Real.log_div (CentreFluxSwapSplit4D.Zt_pos G hs b N z).ne'
      (wilsonPartition4D_pos G hs b N).ne'
  rw [hfn_eq]
  have hsub := hd_zt.sub hd_z1
  have hval : twExpect G s β N (timeTwist 0 z) (twPlaqSum s (timeTwist 0 z)) -
      ymExpect4D G s β N (twPlaqSum s 1) = - periodicVortexExcessAction G s β N z := by
    unfold periodicVortexExcessAction; ring
  rwa [hval] at hsub

/-- **`PEDH1d` (`log_periodicTwistRatio_twStack_and_double_eq_intervalIntegral`):**
    Exact periodic-box coupling-integral identities for `(TW)` co-plane stacking
    (`log (r(β; N') / r(β; N)^2)`) and direct periodic box doubling (`log (r(β; N') / r(β; N))`)
    on `linkHaar4D G` across all `β : ℝ`. -/
theorem log_periodicTwistRatio_twStack_and_double_eq_intervalIntegral
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (z : Fin 4 → G) :
    Real.log (periodicTwistRatio G s β N z) =
      - (∫ b in (0 : ℝ)..β, periodicVortexExcessAction G s b N z) ∧
    Real.log (periodicTwistRatio G s β N' z / (periodicTwistRatio G s β N z) ^ (2 : ℕ)) =
      (∫ b in (0 : ℝ)..β,
        (2 * periodicVortexExcessAction G s b N z -
          periodicVortexExcessAction G s b N' z)) ∧
    Real.log (periodicTwistRatio G s β N' z / periodicTwistRatio G s β N z) =
      (∫ b in (0 : ℝ)..β,
        (periodicVortexExcessAction G s b N z -
          periodicVortexExcessAction G s b N' z)) := by
  have hr_pos : ∀ (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] (b : ℝ),
      0 < periodicTwistRatio G s b M z := fun M _ b ↦
    div_pos (CentreFluxSwapSplit4D.Zt_pos G hs b M z) (wilsonPartition4D_pos G hs b M)
  have hr0_N : Real.log (periodicTwistRatio G s 0 N z) = 0 := by
    rw [(periodicTwistRatio_zero_and_trivialTwist G s N z 0).2.2.1, Real.log_one]
  have hr0_N' : Real.log (periodicTwistRatio G s 0 N' z) = 0 := by
    rw [(periodicTwistRatio_zero_and_trivialTwist G s N' z 0).2.2.1, Real.log_one]
  have hcN := continuous_periodicVortexExcessAction G hs N z
  have hcN' := continuous_periodicVortexExcessAction G hs N' z
  have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N z))
    (f' := fun b : ℝ ↦ - periodicVortexExcessAction G s b N z)
    (fun b _ ↦ hasDerivAt_log_periodicTwistRatio G hs b N z)
    ((continuous_neg.comp hcN).intervalIntegrable 0 β)
  rw [intervalIntegral.integral_neg, hr0_N, sub_zero] at hint1
  have h1 : Real.log (periodicTwistRatio G s β N z) =
      - (∫ b in (0 : ℝ)..β, periodicVortexExcessAction G s b N z) := by linarith
  have hint_tw := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N' z) -
      2 * Real.log (periodicTwistRatio G s b N z))
    (f' := fun b : ℝ ↦ 2 * periodicVortexExcessAction G s b N z -
      periodicVortexExcessAction G s b N' z)
    (fun b _ ↦ by
      have hd' := hasDerivAt_log_periodicTwistRatio G hs b N' z
      have hd := (hasDerivAt_log_periodicTwistRatio G hs b N z).const_mul 2
      convert hd'.sub hd using 1; ring)
    (((hcN.const_mul 2).sub hcN').intervalIntegrable 0 β)
  rw [hr0_N, hr0_N', mul_zero, sub_zero, sub_zero] at hint_tw
  have hlog_tw : Real.log (periodicTwistRatio G s β N' z /
        (periodicTwistRatio G s β N z) ^ (2 : ℕ)) =
      Real.log (periodicTwistRatio G s β N' z) -
        2 * Real.log (periodicTwistRatio G s β N z) := by
    rw [Real.log_div (hr_pos N' β).ne' (pow_ne_zero 2 (hr_pos N β).ne'), Real.log_pow]
    push_cast; ring
  have hint_dbl := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun b : ℝ ↦ Real.log (periodicTwistRatio G s b N' z) -
      Real.log (periodicTwistRatio G s b N z))
    (f' := fun b : ℝ ↦ periodicVortexExcessAction G s b N z -
      periodicVortexExcessAction G s b N' z)
    (fun b _ ↦ by
      have hd' := hasDerivAt_log_periodicTwistRatio G hs b N' z
      have hd := hasDerivAt_log_periodicTwistRatio G hs b N z
      convert hd'.sub hd using 1; ring)
    ((hcN.sub hcN').intervalIntegrable 0 β)
  rw [hr0_N, hr0_N', sub_zero, sub_zero] at hint_dbl
  have hlog_dbl : Real.log (periodicTwistRatio G s β N' z / periodicTwistRatio G s β N z) =
      Real.log (periodicTwistRatio G s β N' z) -
        Real.log (periodicTwistRatio G s β N z) :=
    Real.log_div (hr_pos N' β).ne' (hr_pos N β).ne'
  exact ⟨h1, by rw [hlog_tw, ← hint_tw], by rw [hlog_dbl, ← hint_dbl]⟩


/-!
## Section 2 (`PEDH2`): `DyadicTwistRatioStepLaw` Tested Beyond the Circle Model (3 Regimes)
-/

/-- **`PEDH2a` (`su2_zeroCoupling_satisfies_dyadicTwistRatioStepLaw`):**
    At degenerate `β = 0`, `SU2Group` satisfies `DyadicTwistRatioStepLaw` on every box sequence
    `Nseq`, every twist `z`, every `y_bar ∈ (0, 1)`, and every `δ > 0`. -/
theorem su2_zeroCoupling_satisfies_dyadicTwistRatioStepLaw
    (Nseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Nseq k μ)]
    (z : Fin 4 → SU2Group) {y_bar δ : ℝ}
    (hy0 : 0 < y_bar) (hy1 : y_bar < 1) (hδ : 0 < δ) :
    DyadicTwistRatioStepLaw
      (fun k : ℕ ↦ periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) 0 (Nseq k) z)
      y_bar δ := by
  have hr : ∀ k : ℕ,
      periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) 0 (Nseq k) z = 1 :=
    fun k ↦ (periodicTwistRatio_zero_and_trivialTwist SU2Group
      (charPlaq SU2Group su2FundRep) (Nseq k) z 0).2.2.1
  refine ⟨hδ, hy0, hy1, by dsimp only; rw [hr 0]; exact one_pos, fun k hk ↦ ?_⟩
  dsimp only at hk
  rw [hr k] at hk
  linarith

/-- **`PEDH2b` (`su2_positiveWindow_satisfies_dyadicTwistRatioStepLaw_while_u1_refutes`):**
    At strictly positive couplings in the proved `SU(2)` cold window (`0 ≤ β ≤ 241 / 2000`,
    specifically `β = 1 / 10 > 0`) and `y_bar = 1 / 326`:
    1. There exists `L₀ ≥ 2` (`NeZero L₀`) such that for ALL `0 ≤ β ≤ 241 / 2000` and ALL
       `a : SU2Twists`, `SU2Group`'s periodic twist ratio along `boxHalf4D (2^k * L₀)` satisfies
       `DyadicTwistRatioStepLaw` (with `1 - 1 / 326 < r_box k` for every `k : ℕ`);
    2. At the **exact same positive coupling `β = 1 / 10 > 0`**, `Circle`'s
       `u1AspectTwistRatio (1 / 10) (cube4 (2^k * L₀))` **refutes** `DyadicTwistRatioStepLaw`
       for **every** `L₀ ≥ 1` and **every** `δ > 0`. -/
theorem su2_positiveWindow_satisfies_dyadicTwistRatioStepLaw_while_u1_refutes :
    (∃ (L₀ : ℕ) (_ : NeZero L₀), 2 ≤ L₀ ∧ ∀ {β δ : ℝ}, 0 ≤ β → β ≤ 241 / 2000 → 0 < δ →
      ∀ a : SU2Twists,
        DyadicTwistRatioStepLaw
          (fun k : ℕ ↦
            let _ : NeZero (2 ^ k * L₀) :=
              ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
            periodicTwistRatio SU2Group (charPlaq SU2Group su2FundRep) β
              (boxHalf4D (2 ^ k * L₀)) (su2Twist a))
          (1 / 326) δ) ∧
    (∀ (L₀ : ℕ) [NeZero L₀] (δ : ℝ),
      ¬ DyadicTwistRatioStepLaw
        (fun k : ℕ ↦
          let _ : NeZero (2 ^ k * L₀) :=
            ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
          u1AspectTwistRatio (1 / 10) (cube4 (2 ^ k * L₀)))
        (1 / 326) δ) := by
  refine ⟨?_, fun L₀ _ δ ↦ ?_⟩
  · obtain ⟨N₁, hN₁⟩ := su2_cold_window_le_241
    set N_base : ℕ := max N₁ 1
    have hNb_pos : 0 < N_base := lt_of_lt_of_le one_pos (le_max_right N₁ 1)
    have hNb_ge : N₁ ≤ N_base := le_max_left N₁ 1
    set L₀ : ℕ := 64 * N_base
    have hL₀_ge2 : 2 ≤ L₀ := by dsimp only [L₀]; omega
    let instL₀ : NeZero L₀ := ⟨by omega⟩
    refine ⟨L₀, instL₀, hL₀_ge2, fun {β δ} hβ0 hβ241 hδ a ↦ ?_⟩
    set s₀ := charPlaq SU2Group su2FundRep
    have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
    have hcold_base : swapDefect4D SU2Group s₀ β N_base ≤ 1 / 80 :=
      hN₁ N_base hNb_ge β hβ0 hβ241
    have hr_gt : ∀ k : ℕ,
        let _ : NeZero (2 ^ k * L₀) :=
          ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
        1 - (1 / 326 : ℝ) <
          periodicTwistRatio SU2Group s₀ β (boxHalf4D (2 ^ k * L₀)) (su2Twist a) := by
      intro k
      let _ : NeZero (2 ^ k * L₀) :=
        ⟨mul_ne_zero (pow_ne_zero k two_ne_zero) (NeZero.ne L₀)⟩
      set M_k : ℕ := 2 ^ k * (32 * N_base)
      have hMk_pos : 0 < M_k := mul_pos (pow_pos two_pos k) (mul_pos (by decide) hNb_pos)
      have hMk_ge : 32 * N_base ≤ M_k := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        calc 32 * N_base = 1 * (32 * N_base) := (one_mul _).symm
          _ ≤ 2 ^ k * (32 * N_base) := Nat.mul_le_mul_right _ h1
      have hfar := (carrier_far su2GaugeCarrier β hNb_pos hcold_base hMk_ge).2
      have hMk_cold80 : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β M_k ≤ 1 / 80 := by
        linarith
      have hdoub := su2GaugeCarrier.interfaceICrit_swapDefect4D.hdoub β M_k hMk_cold80
      have h2Mk_eq : 2 * M_k = 2 ^ k * L₀ := by dsimp only [M_k, L₀]; ring
      rw [h2Mk_eq] at hdoub
      have hA_small : swapDefect4D SU2Group
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β (2 ^ k * L₀) ≤
          68 / 490000 := by
        have h0 : 0 ≤ swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β M_k :=
          su2GaugeCarrier.interfaceICrit_swapDefect4D.hA_nonneg β M_k
        have hsq : (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β M_k) ^ 2 ≤
            (1 / 700 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hfar 2
        have heq_w : su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq =
            su2GaugeCarrier.wilsonPlaq := wilsonPlaq_eq_charPlaq
        rw [heq_w]
        linarith
      have hlog_flux := (log_one_add_su2FluxHalf_le_Asu2 hβ0 (2 ^ k * L₀)).trans hA_small
      have hN0_eq : (boxHalf4D (2 ^ k * L₀)) 0 = 2 * M_k := h2Mk_eq.symm
      have hflux_nn : 0 ≤ su2FluxHalf β (2 ^ k * L₀) :=
        fluxSum_nonneg SU2Group hN0_eq hMk_pos hs₀ (charPlaq_conj SU2Group su2FundRep)
          (charPlaq_inv SU2Group su2FundRep) β su2Twist su2Twist_add su2Twist_mem_center
      have hexp_le : 1 + su2FluxHalf β (2 ^ k * L₀) ≤ Real.exp (68 / 490000) := by
        rw [← Real.log_le_iff_le_exp (by linarith)]
        exact hlog_flux
      have hexp_num : Real.exp (68 / 490000 : ℝ) ≤ 1 + 1 / 3500 := by
        have h2 := Real.add_one_le_exp (-(68 / 490000 : ℝ))
        rw [Real.exp_neg] at h2
        have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (68 / 490000 : ℝ)).le
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hm
        linarith
      have hflux_le : fluxSum SU2Group s₀ β (boxHalf4D (2 ^ k * L₀)) su2Twist ≤ 1 / 3500 := by
        change su2FluxHalf β (2 ^ k * L₀) ≤ 1 / 3500
        linarith
      have hZt_le : ∀ b : SU2Twists,
          Zt SU2Group s₀ β (boxHalf4D (2 ^ k * L₀)) (su2Twist b) ≤
            wilsonPartition4D SU2Group s₀ β (boxHalf4D (2 ^ k * L₀)) := fun b ↦
        Zt_le SU2Group hN0_eq hMk_pos hs₀ (charPlaq_conj SU2Group su2FundRep)
          (charPlaq_inv SU2Group su2FundRep) β (su2Twist b) (su2Twist_mem_center b)
      have htr := twistRatio_ge_of_fluxSum_le SU2Group hs₀ β (boxHalf4D (2 ^ k * L₀))
        su2Twist su2Twist_zero (η := 1 / 3500) (by norm_num) hZt_le hflux_le a
      rw [card_su2Twists] at htr
      have hZ_pos := wilsonPartition4D_pos SU2Group hs₀ β (boxHalf4D (2 ^ k * L₀))
      have hdiv : 1 - ((8 : ℕ) : ℝ) * (1 / 3500) / (1 + 1 / 3500) ≤
          periodicTwistRatio SU2Group s₀ β (boxHalf4D (2 ^ k * L₀)) (su2Twist a) := by
        unfold periodicTwistRatio
        rwa [le_div_iff₀ hZ_pos]
      have hnum_lt : 1 - (1 / 326 : ℝ) <
          1 - ((8 : ℕ) : ℝ) * (1 / 3500) / (1 + 1 / 3500) := by norm_num
      exact lt_of_lt_of_le hnum_lt hdiv
    refine ⟨hδ, by norm_num, by norm_num, ?_, fun k hk ↦ ?_⟩
    · exact lt_trans (by norm_num : (0 : ℝ) < 1 - 1 / 326) (hr_gt 0)
    · exact absurd hk (not_le_of_gt (hr_gt k))
  · refine u1_refutes_dyadicTwistRatioStepLaw (by norm_num : (0 : ℝ) < 1 / 10) L₀ ?_
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hexp_lt : Real.exp (-Real.pi ^ 2 * (1 / 10 : ℝ)) < Real.exp (-9 / 10) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp_ub : Real.exp (-9 / 10 : ℝ) ≤ 10 / 19 := by
      have h1 := Real.add_one_le_exp (9 / 10 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-9 / 10 : ℝ)).le
      rw [← Real.exp_add] at hm
      have hz : (-9 / 10 : ℝ) + 9 / 10 = 0 := by ring
      rw [hz, Real.exp_zero] at hm
      linarith
    linarith

/-- Defect-free periodic cube doubling map `r ↦ D(D(r)^4)^4` from Root 822. -/
def pedhDefectFreeMap (r : ℝ) : ℝ :=
  periodicFluxOdds (periodicFluxOdds r ^ (4 : ℕ))

/-- **`PEDH2c` (`pedhDefectFreeMap_hot_quarter_nonvacuous_dyadicStep`):**
    Starting at the genuinely hot ratio `r₀ = 1 / 4 ≤ 1 - 1 / 326`, the iterate sequence
    `k ↦ (pedhDefectFreeMap^[k]) (1 / 4)` satisfies `DyadicTwistRatioStepLaw` **non-vacuously**
    at `y_bar = 1 / 326` and `δ = 1 / 5` (`r₀ = 1 / 4 → r₁ = 272 / 353 → r₂ > 1 - 1 / 326`,
    and `r_k > 1 - 1 / 326` for all `k ≥ 2`). -/
theorem pedhDefectFreeMap_hot_quarter_nonvacuous_dyadicStep :
    (pedhDefectFreeMap^[0]) (1 / 4 : ℝ) ≤ 1 - 1 / 326 ∧
    DyadicTwistRatioStepLaw (fun k : ℕ ↦ (pedhDefectFreeMap^[k]) (1 / 4 : ℝ))
      (1 / 326) (1 / 5) := by
  have h_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      pedhDefectFreeMap a ≤ pedhDefectFreeMap b := by
    intro a b ha hab hb
    have hD_anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
        periodicFluxOdds y ≤ periodicFluxOdds x := by
      intro x y hx hxy
      unfold periodicFluxOdds
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hDa_nn : 0 ≤ periodicFluxOdds b := by
      unfold periodicFluxOdds
      exact div_nonneg (by linarith) (by linarith)
    have hD1 : periodicFluxOdds b ≤ periodicFluxOdds a := hD_anti ha hab
    have hpow : periodicFluxOdds b ^ (4 : ℕ) ≤ periodicFluxOdds a ^ (4 : ℕ) :=
      pow_le_pow_left₀ hDa_nn hD1 4
    exact hD_anti (pow_nonneg hDa_nn 4) hpow
  have h_le1 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → pedhDefectFreeMap x ≤ 1 := by
    intro x hx hx1
    set u4 : ℝ := periodicFluxOdds x ^ (4 : ℕ)
    have hu_nn : 0 ≤ u4 :=
      pow_nonneg (by unfold periodicFluxOdds; exact div_nonneg (by linarith) (by linarith)) 4
    change (1 - u4) / (1 + u4) ≤ 1
    rw [div_le_one (by linarith)]
    linarith
  have hr1 : (pedhDefectFreeMap^[1]) (1 / 4 : ℝ) = 272 / 353 := by
    simp only [Function.iterate_one, pedhDefectFreeMap, periodicFluxOdds]
    norm_num
  have hr2_gt : 1 - (1 / 326 : ℝ) < (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) := by
    have hstep2 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) =
        pedhDefectFreeMap ((pedhDefectFreeMap^[1]) (1 / 4 : ℝ)) := by
      simp [Function.iterate_succ_apply']
    rw [hstep2, hr1]
    unfold pedhDefectFreeMap periodicFluxOdds
    norm_num
  have hr_ge2 : ∀ m : ℕ,
      (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) ≤ (pedhDefectFreeMap^[m + 2]) (1 / 4 : ℝ) ∧
      (pedhDefectFreeMap^[m + 2]) (1 / 4 : ℝ) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      have hstep2 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) =
          pedhDefectFreeMap (272 / 353 : ℝ) := by
        have h1 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) =
            pedhDefectFreeMap ((pedhDefectFreeMap^[1]) (1 / 4 : ℝ)) := by
          simp [Function.iterate_succ_apply']
        rw [h1, hr1]
      rw [hstep2]
      exact h_le1 (by norm_num) (by norm_num)
    | succ m ihm =>
      have hsucc : (pedhDefectFreeMap^[m + 3]) (1 / 4 : ℝ) =
          pedhDefectFreeMap ((pedhDefectFreeMap^[m + 2]) (1 / 4 : ℝ)) :=
        Function.iterate_succ_apply' pedhDefectFreeMap (m + 2) (1 / 4 : ℝ)
      rw [hsucc]
      have h2_ge : (99 / 100 : ℝ) ≤ (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) := by linarith
      have hm_nn : 0 ≤ (pedhDefectFreeMap^[m + 2]) (1 / 4 : ℝ) := by linarith [ihm.1]
      have hstep_99 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) ≤
          pedhDefectFreeMap (99 / 100 : ℝ) := by
        have h99 : (1 : ℝ) - 1 / 10 ^ 7 ≤ pedhDefectFreeMap (99 / 100 : ℝ) := by
          unfold pedhDefectFreeMap periodicFluxOdds; norm_num
        have h2_val : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) ≤ 1 - 1 / 10 ^ 7 := by
          have hstep2 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) =
              pedhDefectFreeMap (272 / 353 : ℝ) := by
            have h1 : (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) =
                pedhDefectFreeMap ((pedhDefectFreeMap^[1]) (1 / 4 : ℝ)) := by
              simp [Function.iterate_succ_apply']
            rw [h1, hr1]
          rw [hstep2]
          unfold pedhDefectFreeMap periodicFluxOdds; norm_num
        linarith
      refine ⟨hstep_99.trans (h_mono (by norm_num) (h2_ge.trans ihm.1) ihm.2),
        h_le1 hm_nn ihm.2⟩
  refine ⟨by simp only [Function.iterate_zero, id_eq]; norm_num,
    by norm_num, by norm_num, by norm_num,
    by simp only [Function.iterate_zero, id_eq]; norm_num, fun k hk ↦ ?_⟩
  rcases k with _ | _ | m
  · dsimp only at hk ⊢
    simp only [Function.iterate_zero, id_eq] at hk ⊢
    rw [hr1]
    exact ⟨by norm_num, fun hgt ↦ by linarith⟩
  · dsimp only at hk ⊢
    change (pedhDefectFreeMap^[1]) (1 / 4 : ℝ) ≤ 1 - 1 / 326 at hk
    change (pedhDefectFreeMap^[1]) (1 / 4 : ℝ) + 1 / 5 ≤
        (pedhDefectFreeMap^[2]) (1 / 4 : ℝ) ∧
      (1 - 1 / 326 < (pedhDefectFreeMap^[1]) (1 / 4 : ℝ) →
        1 - 1 / 326 ≤ (pedhDefectFreeMap^[2]) (1 / 4 : ℝ))
    rw [hr1] at hk ⊢
    refine ⟨?_, fun hgt ↦ by linarith⟩
    linarith [hr2_gt]
  · exfalso
    dsimp only at hk
    linarith [(hr_ge2 m).1, hr2_gt]


/-!
## Section 3 (`PEDH3`): Degenerate `β = 0` & `q = 1` Controls for Layer-2A Collar Bundles
-/

/-- **`PEDH3a` (`ballCondExpect_zero_beta_const_and_annulusCondCentred_zero`):**
    At the degenerate independent-Haar coupling `β = 0`, for any continuous `R`-local shift-
    invariant observable `ψ` on `cube4 M`, `ballCondExpect G s 0 M (R + j) z (ψ z)` is constant in
    the boundary configuration `W` (equal to `ymExpect4D G s 0 (cube4 M) (ψ z)`), and
    `annulusCondCentred G s 0 M R ψ z W = 0` identically for every `W`. -/
theorem ballCondExpect_zero_beta_const_and_annulusCondCentred_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {M R : ℕ} [NeZero M]
    (ψ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (hψ_cont : ∀ x, Continuous (ψ x))
    (hψ_shift : ∀ (x u : Site4D (cube4 M)) (U : Link4D (cube4 M) → G),
      ψ (x + u) (shiftConfig u U) = ψ x U)
    (z : Site4D (cube4 M))
    (hψ_loc : ∀ U₁ U₂ : Link4D (cube4 M) → G,
      (∀ e : Link4D (cube4 M), ballLinkPred M R z e → U₁ e = U₂ e) → ψ z U₁ = ψ z U₂) :
    (∀ (j : ℕ) (W : Link4D (cube4 M) → G),
      ballCondExpect G s 0 M (R + j) z (ψ z) W = ymExpect4D G s 0 (cube4 M) (ψ z)) ∧
    (∀ W : Link4D (cube4 M) → G,
      annulusCondCentred G s 0 M R ψ z W = 0) := by
  have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hw0 : ∀ {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] (U : Link4D N' → G),
      wilsonBoltzmann4D s 0 U = 1 := fun U ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    simp
  have hZ0 : wilsonPartition4D G s 0 (cube4 M) = 1 :=
    (periodicTwistRatio_zero_and_trivialTwist G s (cube4 M) 1 0).2.1
  have hconst_ym : ∀ c : ℝ, ymExpect4D G s 0 (cube4 M) (fun _ ↦ c) = c := fun c ↦ by
    unfold ymExpect4D
    rw [hZ0, div_one]
    simp_rw [hw0, one_mul]
    simp
  have hball : ∀ (j : ℕ) (W : Link4D (cube4 M) → G),
      ballCondExpect G s 0 M (R + j) z (ψ z) W = ymExpect4D G s 0 (cube4 M) (ψ z) := by
    intro j W
    have hW_const : ∀ W' : Link4D (cube4 M) → G,
        ballCondExpect G s 0 M (R + j) z (ψ z) W' =
          ballCondExpect G s 0 M (R + j) z (ψ z) W := by
      intro W'
      have hpart : ∀ W₀ : Link4D (cube4 M) → G,
          ballCondPartition G s 0 M (R + j) z W₀ =
            ballCondPartition G s 0 M (R + j) z W := fun W₀ ↦ by
        unfold ballCondPartition
        simp_rw [hw0]
      unfold ballCondExpect
      rw [hpart W', hpart W]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun u_in ↦ ?_)
      dsimp only
      rw [hw0, hw0, one_mul, one_mul]
      refine hψ_loc _ _ fun e he ↦ ?_
      have he' : ballLinkPred M (R + j) z e := he.trans (Nat.le_add_right R j)
      unfold patchBallLinks
      simp [he']
    have htower := ymExpect4D_ballCondExpect_eq G hs 0 (r := R + j) z (hψ_cont z)
    have hfn : ballCondExpect G s 0 M (R + j) z (ψ z) =
        fun _ ↦ ballCondExpect G s 0 M (R + j) z (ψ z) W := funext hW_const
    rw [hfn, hconst_ym] at htower
    exact htower
  have hfmean : fieldMean s 0 (cube4 M) ψ = ymExpect4D G s 0 (cube4 M) (ψ z) := by
    unfold fieldMean
    have hmp := Peristrophe.measurePreserving_shiftConfig (G := G) (N := cube4 M) (0 - z)
    unfold ymExpect4D
    congr 1
    have hmap := integral_map hmp.measurable.aemeasurable
      (f := fun U : Link4D (cube4 M) → G ↦ wilsonBoltzmann4D s 0 U * ψ 0 U)
      (by
        rw [hmp.map_eq]
        exact ((continuous_wilsonBoltzmann4D G hs 0).mul (hψ_cont 0)).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only
    have hψ0 : ψ 0 (shiftConfig (0 - z) U) = ψ z U := by
      simpa only [add_sub_cancel] using hψ_shift z (0 - z) U
    rw [hw0, hw0, one_mul, one_mul, hψ0]
  refine ⟨hball, fun W ↦ ?_⟩
  unfold annulusCondCentred
  simp_rw [hball _ W, hfmean, sub_self, Finset.sum_const_zero, mul_zero]

/-- **`PEDH3b` (`plaqCubeCellField_zero_beta_satisfies_dipole_and_lowEntropy_collar`):**
    At `β = 0` on `cube4 M` (`1 ≤ R`), `plaqCubeCellField` satisfies BOTH:
    1. `SubGaussianDipoleCollarLayer2AHyp`'s collar clause with degenerate zero dipole
       `X_dip = fun _ _ ↦ 0` and `c_rem = 0` for every `c_dip > 0`;
    2. `RiccatiFreeLowEntropyLayer2AHyp`'s low-entropy collar clause across ALL normalized test
       densities `q` (including `q = 1` where `KL = 0`). -/
theorem plaqCubeCellField_zero_beta_satisfies_dipole_and_lowEntropy_collar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (M : ℕ) [NeZero M] {R : ℕ} (hR1 : 1 ≤ R)
    {ε₀ c_dip C_low : ℝ} (hc_dip : 0 < c_dip) (hC_low : 0 < C_low) :
    (∀ W : Link4D (cube4 M) → G_sc,
      annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 W = 0) ∧
    (∃ X_dip : Fin 1 → (Link4D (cube4 M) → G_sc) → ℝ,
      (∀ a : Fin 1, Continuous (X_dip a)) ∧
      (∀ U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M R,
        |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 U| ≤
          0 * ((R : ℝ)⁻¹) ^ 4 + ∑ a : Fin 1, (X_dip a U) ^ 2) ∧
      (∀ (a : Fin 1) (t : ℝ),
        ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M)
          ((spanningCutSetGoodEvent4D F_sc ε₀ M R).indicator
            fun U ↦ Real.exp (t * X_dip a U)) ≤
          Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2))) ∧
    (∀ (q : (Link4D (cube4 M) → G_sc) → ℝ),
      Measurable q → (∀ U, 0 < q U) →
      0 ≤ ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M) (fun U ↦ q U * Real.log (q U)) →
      ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M)
        (fun U ↦ q U * (spanningCutSetGoodEvent4D F_sc ε₀ M R).indicator
          (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) ≤
        F_sc.c_R * C_low * ((R : ℝ)⁻¹) ^ 4 *
          (1 + ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M)
            (fun U ↦ q U * Real.log (q U)))) := by
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hann0 : ∀ W : Link4D (cube4 M) → G_sc,
      annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
        (plaqCubeCellField F_sc.wilsonPlaq) 0 W = 0 :=
    (ballCondExpect_zero_beta_const_and_annulusCondCentred_zero G_sc hs_cont
      (plaqCubeCellField F_sc.wilsonPlaq)
      (fun x ↦ continuous_plaqCubeCellField hs_cont x)
      (fun x u U ↦ plaqCubeCellField_shift F_sc.wilsonPlaq x u U)
      0 (fun _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred F_sc.wilsonPlaq hR1 0 hU)).2
  have : IsProbabilityMeasure (linkHaar4D G_sc (cube4 M)) := by
    unfold linkHaar4D; infer_instance
  have hZ0 : wilsonPartition4D G_sc F_sc.wilsonPlaq 0 (cube4 M) = 1 :=
    (periodicTwistRatio_zero_and_trivialTwist G_sc F_sc.wilsonPlaq (cube4 M) 1 0).2.1
  have hG_meas : MeasurableSet (spanningCutSetGoodEvent4D F_sc ε₀ M R) :=
    (spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell F_sc ε₀).2.1
  refine ⟨hann0, ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun U _ ↦ by simp [hann0 U],
    fun _ t ↦ ?_⟩, fun q _ _ hkl_nn ↦ ?_⟩
  · unfold ymExpect4D
    rw [hZ0, div_one]
    have hle1 : (∫ U : Link4D (cube4 M) → G_sc,
          wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
            (spanningCutSetGoodEvent4D F_sc ε₀ M R).indicator
              (fun _ ↦ Real.exp (t * 0)) U ∂(linkHaar4D G_sc (cube4 M))) ≤ 1 := by
      have hint_ind : Integrable
          (fun U : Link4D (cube4 M) → G_sc ↦
            wilsonBoltzmann4D F_sc.wilsonPlaq 0 U *
              (spanningCutSetGoodEvent4D F_sc ε₀ M R).indicator (fun _ ↦ (1 : ℝ)) U)
          (linkHaar4D G_sc (cube4 M)) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((continuous_wilsonBoltzmann4D G_sc hs_cont 0).measurable.mul
            (measurable_const.indicator hG_meas)).aestronglyMeasurable
          (Eventually.of_forall fun U ↦ ?_)
        by_cases hU : U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M R
        · simp [wilsonBoltzmann4D, wilsonAction4D, hU]
        · simp [wilsonBoltzmann4D, wilsonAction4D, hU]
      have hm := integral_mono hint_ind (integrable_const (1 : ℝ)) (fun U ↦ by
        by_cases hU : U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M R
        · simp [wilsonBoltzmann4D, wilsonAction4D, hU]
        · simp [wilsonBoltzmann4D, wilsonAction4D, hU])
      simp only [mul_zero, Real.exp_zero]
      simpa using hm
    have hrhs_ge1 : (1 : ℝ) ≤ Real.exp (((c_dip * ((R : ℝ)⁻¹) ^ 4) / 2) * t ^ 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    exact hle1.trans hrhs_ge1
  · have hzero : (fun U : Link4D (cube4 M) → G_sc ↦
        q U * (spanningCutSetGoodEvent4D F_sc ε₀ M R).indicator
          (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq 0 M R
            (plaqCubeCellField F_sc.wilsonPlaq) 0 W|) U) = fun _ ↦ 0 := by
      funext U
      by_cases hU : U ∈ spanningCutSetGoodEvent4D F_sc ε₀ M R
      · simp [hU, hann0 U]
      · simp [hU]
    unfold ymExpect4D
    rw [hzero]
    simp only [mul_zero, integral_zero, zero_div]
    have hcR : 0 < F_sc.c_R := F_sc.hc_R_pos
    have h1kl : 0 ≤ 1 + ymExpect4D G_sc F_sc.wilsonPlaq 0 (cube4 M)
        (fun U ↦ q U * Real.log (q U)) := by linarith
    exact mul_nonneg (by positivity) h1kl

/-- **`PEDH3c` (`riccatiFreeLowEntropy_q_one_extracts_l1_collar`):**
    Evaluating `RiccatiFreeLowEntropyLayer2AHyp` on the degenerate constant test density
    `q = fun _ ↦ 1` (`KL = 0 < c_low * R^4`) extracts the unconditional `L¹` collar decay
    `E[1_{G_good} |annulusCondCentred|] ≤ F_sc.c_R * C_low * R⁻⁴`. -/
theorem riccatiFreeLowEntropy_q_one_extracts_l1_collar
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} {β_sc : ℕ → ℝ}
    (h2A : RiccatiFreeLowEntropyLayer2AHyp L_sc F_sc ℓ_conf M₁ K β_sc) :
    ∃ C_low δ_uv ε₀ : ℝ, 0 < C_low ∧ 0 < δ_uv ∧ 0 < ε₀ ∧
      ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
        1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          ((spanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m) R).indicator
            (fun W ↦ |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m)
              (twoLoopTorusSide M₁ K m) R (plaqCubeCellField F_sc.wilsonPlaq) 0 W|)) ≤
          F_sc.c_R * C_low * ((R : ℝ)⁻¹) ^ 4 := by
  obtain ⟨C_low, c_low, δ_uv, ε₀, _, _, _, _, _,
    hC_low, hc_low, huv_pos, _, hε₀, _, _, _, hlow, _⟩ := h2A
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  refine ⟨C_low, δ_uv, ε₀, hC_low, huv_pos, hε₀, ?_⟩
  filter_upwards [hlow] with m hm R hR1 hRa
  let M_m := twoLoopTorusSide M₁ K m
  have h1_mean : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m) (fun _ ↦ (1 : ℝ)) = 1 := by
    unfold ymExpect4D wilsonPartition4D
    simp only [mul_one]
    exact div_self (wilsonPartition4D_pos G_sc hs_cont (β_sc m) (cube4 M_m)).ne'
  have h1_kl : ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
      (fun _ ↦ (1 : ℝ) * Real.log 1) = 0 := by
    unfold ymExpect4D
    simp
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hbd := hm R hR1 hRa (fun _ ↦ 1) measurable_const (fun _ ↦ one_pos)
    ⟨1, fun _ ↦ le_rfl⟩ h1_mean (by rw [h1_kl]; positivity)
  rw [h1_kl, add_zero, mul_one] at hbd
  simpa [one_mul] using hbd


/-!
## Section 4 (`PEDH4`): Rule of `2026-11-28` Degenerate `n = 0` Check on `AlgebraicCollar*Hyp`
-/

local instance pedhTorusSide_neZero (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (m : ℕ) :
    NeZero (twoLoopTorusSide M₁ K m) :=
  ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩

/-- **`PEDH4a` (`algebraicCollar_n_zero_forces_M_mom_and_refutes_lt_one`):**
    Rule of `2026-11-28` degenerate `n = 0` check:
    1. On any box `cube4 M`, if `G_loc` is measurable and satisfies the `n = 0` instance of
       `AlgebraicCollarContinuumSO4MasterHyp`'s Weibull moment bound with constant `M_mom` while
       `ymExpect4D (G_locᶜ) ≤ ε_lf`, then **`1 - ε_lf ≤ M_mom`** (refuting `M_mom < 1 - ε_lf`,
       and in particular refuting `M_mom = 0` whenever `ε_lf < 1`!);
    2. Along `twoLoopSpacing ℓ_conf M₁` (`0 < ℓ_conf`), every candidate constant `M_mom < 1`
       (in particular `M_mom = 0`) is **refuted** by the simultaneous `∀ n : ℕ` Weibull collar
       clause and exponential large-field complement decay `C_lf_1 * exp(-γ_lf * R_m)`. -/
theorem algebraicCollar_n_zero_forces_M_mom_and_refutes_lt_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) :
    (∀ (β : ℝ) (M R : ℕ) [NeZero M] (G_loc : Set (Link4D (cube4 M) → G))
      (Y : (Link4D (cube4 M) → G) → ℝ) {M_mom c_p ε_lf : ℝ} {L_w : ℕ},
      MeasurableSet G_loc →
      (∀ (n : ℕ) (W : Link4D (cube4 M) → G),
        ballCondExpect G s β M (2 * R + 1) 0
          (G_loc.indicator (fun U ↦ |Y U| ^ n)) W ≤
          M_mom * c_p ^ n * (Nat.factorial n : ℝ) ^ L_w) →
      ymExpect4D G s β (cube4 M) (G_locᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ ε_lf →
      1 - ε_lf ≤ M_mom) ∧
    (∀ {M_mom γ_lf C_lf_1 δ ℓ_conf : ℝ},
      M_mom < 1 → 0 < γ_lf → 0 < δ → 0 < ℓ_conf →
      ∀ (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc c_p : ℕ → ℝ) (L_w : ℕ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
        (Y : ∀ m : ℕ, (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ m R, MeasurableSet (G_loc m R)) →
        ¬ (∀ᶠ m : ℕ in atTop,
          (∀ (n : ℕ) (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            ballCondExpect G s (β_sc m) (twoLoopTorusSide M₁ K m)
              (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
                (fun U ↦ |Y m U| ^ n)) W ≤
              M_mom * (c_p m) ^ n * (Nat.factorial n : ℝ) ^ L_w) ∧
          ymExpect4D G s (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
              (fun _ ↦ (1 : ℝ))) ≤
            C_lf_1 * Real.exp
              (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))))) := by
  have hbox : ∀ (β : ℝ) (M R : ℕ) [NeZero M] (G_loc : Set (Link4D (cube4 M) → G))
      (Y : (Link4D (cube4 M) → G) → ℝ) {M_mom c_p ε_lf : ℝ} {L_w : ℕ},
      MeasurableSet G_loc →
      (∀ (n : ℕ) (W : Link4D (cube4 M) → G),
        ballCondExpect G s β M (2 * R + 1) 0
          (G_loc.indicator (fun U ↦ |Y U| ^ n)) W ≤
          M_mom * c_p ^ n * (Nat.factorial n : ℝ) ^ L_w) →
      ymExpect4D G s β (cube4 M) (G_locᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤ ε_lf →
      1 - ε_lf ≤ M_mom := by
    intro β M R _ G_loc Y M_mom c_p ε_lf L_w hG_meas hmom hlf
    have : IsProbabilityMeasure (linkHaar4D G (cube4 M)) := by
      unfold linkHaar4D; infer_instance
    have : IsProbabilityMeasure (ballLinkHaar G M (2 * R + 1) 0) := by
      unfold ballLinkHaar; infer_instance
    have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
    have hcond0 : ∀ W : Link4D (cube4 M) → G,
        ballCondExpect G s β M (2 * R + 1) 0
          (G_loc.indicator (fun _ ↦ (1 : ℝ))) W ≤ M_mom := fun W ↦ by
      have h0 := hmom 0 W
      simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using h0
    have hM_nn : 0 ≤ M_mom := by
      have hbc_nn : 0 ≤ ballCondExpect G s β M (2 * R + 1) 0
          (G_loc.indicator (fun _ ↦ (1 : ℝ))) 1 := by
        unfold ballCondExpect
        refine div_nonneg (integral_nonneg fun u_in ↦ mul_nonneg
          (wilsonBoltzmann4D_pos s β _).le
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (ballCondPartition_pos G hs β M (2 * R + 1) 0 1).le
      exact hbc_nn.trans (hcond0 1)
    have hΦ_meas : Measurable (G_loc.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hG_meas
    have hΦ_nn : ∀ U, 0 ≤ G_loc.indicator (fun _ ↦ (1 : ℝ)) U :=
      fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hΦ_bdd : ∀ U, G_loc.indicator (fun _ ↦ (1 : ℝ)) U ≤ 1 := fun U ↦ by
      by_cases hU : U ∈ G_loc <;> simp [hU]
    have hdajw :=
      Aperanton.DisjointAnnulusJointWeibullMGF4D.ymExpect4D_mul_ballCondExpect_le_measurable_bdd
        G hs β (M := M) (r := 2 * R + 1) 0 (G_ext := fun _ ↦ (1 : ℝ))
        (Φ := G_loc.indicator (fun _ ↦ (1 : ℝ)))
        measurable_const hΦ_meas (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
        hΦ_nn hΦ_bdd hM_nn (fun _ _ _ ↦ rfl) hcond0
    have hym_good : ymExpect4D G s β (cube4 M) (G_loc.indicator (fun _ ↦ (1 : ℝ))) ≤ M_mom := by
      have h1 := hdajw.2
      simp only [one_mul] at h1
      have hconst1 : ymExpect4D G s β (cube4 M) (fun _ ↦ (1 : ℝ)) = 1 := by
        unfold ymExpect4D wilsonPartition4D
        simp only [mul_one]
        exact div_self hZ_pos.ne'
      rwa [hconst1, mul_one] at h1
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_wilsonBoltzmann4D G (N := cube4 M) hs β).continuousOn
    have hint_ind : ∀ E : Set (Link4D (cube4 M) → G), MeasurableSet E →
        Integrable (fun U ↦ wilsonBoltzmann4D s β U * E.indicator (fun _ ↦ (1 : ℝ)) U)
          (linkHaar4D G (cube4 M)) := fun E hE ↦
      Integrable.mono' (integrable_const (max Mw 0))
        ((continuous_wilsonBoltzmann4D G hs β).measurable.mul
          (measurable_const.indicator hE)).aestronglyMeasurable
        (Eventually.of_forall fun U ↦ by
          have hw := hMw U (Set.mem_univ U)
          rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann4D_pos s β U)] at hw
          by_cases hU : U ∈ E
          · rw [Set.indicator_of_mem hU, mul_one, Real.norm_eq_abs,
              abs_of_pos (wilsonBoltzmann4D_pos s β U)]
            exact hw.trans (le_max_left Mw 0)
          · rw [Set.indicator_of_notMem hU, mul_zero, norm_zero]
            exact le_max_right Mw 0)
    have hsum1 : ymExpect4D G s β (cube4 M) (G_loc.indicator (fun _ ↦ (1 : ℝ))) +
        ymExpect4D G s β (cube4 M) (G_locᶜ.indicator (fun _ ↦ (1 : ℝ))) = 1 := by
      unfold ymExpect4D
      rw [← add_div, ← integral_add (hint_ind G_loc hG_meas) (hint_ind G_locᶜ hG_meas.compl)]
      have hpt : (fun U : Link4D (cube4 M) → G ↦
            wilsonBoltzmann4D s β U * G_loc.indicator (fun _ ↦ (1 : ℝ)) U +
              wilsonBoltzmann4D s β U * G_locᶜ.indicator (fun _ ↦ (1 : ℝ)) U) =
          wilsonBoltzmann4D s β := by
        funext U
        by_cases hU : U ∈ G_loc <;> simp [hU]
      rw [hpt]
      exact div_self hZ_pos.ne'
    linarith
  refine ⟨hbox, fun {M_mom γ_lf C_lf_1 δ₀ ℓ_conf} hlt hγ_lf hδ₀_pos hℓ M₁ _ K β_sc _ _
    G_loc Y hG_meas hev ↦ ?_⟩
  have hsp := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  set c_rate : ℝ := γ_lf * δ₀ / 96
  have hc_rate : 0 < c_rate := div_pos (mul_pos hγ_lf hδ₀_pos) (by norm_num)
  have hev_sep : ∀ᶠ m : ℕ in atTop,
      16 * ((0 : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m ≤ δ₀ := by
    have hlim0 : Tendsto (fun m : ℕ ↦ 16 * ((0 : ℝ) + 3) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hsp.2.2.2.const_mul (16 * ((0 : ℝ) + 3))
    exact hlim0.eventually (Iic_mem_nhds hδ₀_pos)
  have h1m_pos : 0 < 1 - M_mom := by linarith
  set K₀ : ℝ := 2 * max 1 |C_lf_1| / (1 - M_mom)
  have hK₀_pos : 0 < K₀ :=
    div_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_left 1 _))) h1m_pos
  have hev_p : ∀ᶠ m : ℕ in atTop,
      K₀ ≤ Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m) := by
    have hev_a : ∀ᶠ m : ℕ in atTop, twoLoopSpacing ℓ_conf M₁ m ≤ c_rate / K₀ :=
      hsp.2.2.2.eventually (Iic_mem_nhds (div_pos hc_rate hK₀_pos))
    filter_upwards [hev_a] with m hma
    have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    have hm_a := mul_le_mul_of_nonneg_right hma hK₀_pos.le
    rw [div_mul_cancel₀ _ hK₀_pos.ne', mul_comm] at hm_a
    have hK_le : K₀ ≤ c_rate / twoLoopSpacing ℓ_conf M₁ m :=
      (le_div_iff₀ ha_pos).mpr hm_a
    have hexp := Real.add_one_le_exp (c_rate / twoLoopSpacing ℓ_conf M₁ m)
    linarith
  have hev_decay : ∀ᶠ m : ℕ in atTop,
      C_lf_1 *
        Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) <
        1 - M_mom := by
    filter_upwards [hev_p, hev_sep] with m hmp hms
    have ha_pos : 0 < twoLoopSpacing ℓ_conf M₁ m := hsp.1 m
    have hb_R := uvAnnulusRadius_bounds (r_loc := 0) ha_pos hδ₀_pos (by simpa using hms)
    have hR_ge : δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m) ≤
        (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) := hb_R.2.2.2.1
    have hrate_le : c_rate / twoLoopSpacing ℓ_conf M₁ m ≤
        γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hR_ge hγ_lf.le
      have h3 : c_rate / twoLoopSpacing ℓ_conf M₁ m ≤
          γ_lf * (δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m)) := by
        dsimp only [c_rate]
        rw [div_le_iff₀ ha_pos]
        have hrhs : γ_lf * (δ₀ / (24 * twoLoopSpacing ℓ_conf M₁ m)) *
            twoLoopSpacing ℓ_conf M₁ m = γ_lf * δ₀ / 24 := by
          field_simp [ha_pos.ne']
        rw [hrhs]
        linarith [mul_pos hγ_lf hδ₀_pos]
      exact h3.trans hm1
    have hexp_le : Real.exp (-(γ_lf *
          (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        (Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m))⁻¹ := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hmp h1m_pos.le
    dsimp only [K₀] at hm2
    rw [mul_div_cancel₀ _ h1m_pos.ne'] at hm2
    have hm3 : 2 * max 1 |C_lf_1| *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        ((1 - M_mom) * Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m)) *
          (Real.exp (c_rate / twoLoopSpacing ℓ_conf M₁ m))⁻¹ :=
      mul_le_mul hm2 hexp_le (Real.exp_pos _).le (by positivity)
    rw [mul_inv_cancel_right₀ (Real.exp_pos _).ne'] at hm3
    have hC_le : C_lf_1 ≤ max 1 |C_lf_1| :=
      (le_abs_self _).trans (le_max_right 1 _)
    have h4 : C_lf_1 *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) ≤
        max 1 |C_lf_1| *
          Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
    have hpos_m : 0 < max 1 |C_lf_1| *
        Real.exp (-(γ_lf * (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m) : ℝ))) :=
      mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 _)) (Real.exp_pos _)
    linarith
  obtain ⟨m, ⟨hm_mom, hm_lf⟩, hm_lt⟩ := (hev.and hev_decay).exists
  have h1le := hbox (β_sc m) (twoLoopTorusSide M₁ K m)
    (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m))
    (G_loc m (uvAnnulusRadius δ₀ (twoLoopSpacing ℓ_conf M₁ m)))
    (Y m) (hG_meas m _) hm_mom hm_lf
  linarith

/-- **`PEDH4b` (`algebraicCollar_zero_beta_satisfied_at_M_mom_one`):**
    Two-sided satisfiability of the algebraic Weibull collar bound at `M_mom = 1` across **all**
    `n : ℕ` (both `n = 0` and `n ≥ 1`): at `β = 0` on `cube4 M` (`1 ≤ R`), `plaqCubeCellField`
    satisfies `ballCondExpect G s 0 M (2*R+1) 0 (G_loc.indicator (|annulusCondCentred|^n)) W ≤
    1 * c_p^n * (n!)^L_w` for every measurable `G_loc`, every `0 ≤ c_p`, every `L_w : ℕ`, every
    `n : ℕ`, and every boundary configuration `W`. -/
theorem algebraicCollar_zero_beta_satisfied_at_M_mom_one
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (M : ℕ) [NeZero M] {R : ℕ} (hR1 : 1 ≤ R)
    (G_loc : Set (Link4D (cube4 M) → G)) (hG_meas : MeasurableSet G_loc)
    {c_p : ℝ} (hc_p : 0 ≤ c_p) (L_w n : ℕ) (W : Link4D (cube4 M) → G) :
    ballCondExpect G s 0 M (2 * R + 1) 0
      (G_loc.indicator (fun U ↦
        |annulusCondCentred G s 0 M R (plaqCubeCellField s) 0 U| ^ n)) W ≤
      (1 : ℝ) * c_p ^ n * (Nat.factorial n : ℝ) ^ L_w := by
  have : IsProbabilityMeasure (ballLinkHaar G M (2 * R + 1) 0) := by
    unfold ballLinkHaar; infer_instance
  have hann0 : ∀ U : Link4D (cube4 M) → G,
      annulusCondCentred G s 0 M R (plaqCubeCellField s) 0 U = 0 :=
    (ballCondExpect_zero_beta_const_and_annulusCondCentred_zero G hs
      (plaqCubeCellField s) (fun x ↦ continuous_plaqCubeCellField hs x)
      (fun x u U ↦ plaqCubeCellField_shift s x u U) 0
      (fun _ _ hU ↦ plaqCubeCellField_congr_ballLinkPred s hR1 0 hU)).2
  have hpart1 : ballCondPartition G s 0 M (2 * R + 1) 0 W = 1 := by
    unfold ballCondPartition wilsonBoltzmann4D wilsonAction4D
    simp
  rcases n with _ | k
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    unfold ballCondExpect
    rw [hpart1, div_one]
    have hpatch_meas : Measurable
        (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
          patchBallLinks M (2 * R + 1) 0 u_in W) := by
      refine Measurable.of_eval fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M (2 * R + 1) 0 e
      · simp only [he, ↓reduceDIte]
        exact measurable_pi_apply (⟨e, he⟩ : Subtype (ballLinkPred M (2 * R + 1) 0))
      · simp only [he, ↓reduceDIte]
        exact measurable_const
    have hint : Integrable
        (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
          wilsonBoltzmann4D s 0 (patchBallLinks M (2 * R + 1) 0 u_in W) *
            G_loc.indicator (fun _ ↦ (1 : ℝ)) (patchBallLinks M (2 * R + 1) 0 u_in W))
        (ballLinkHaar G M (2 * R + 1) 0) :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (((continuous_wilsonBoltzmann4D G hs 0).measurable.comp hpatch_meas).mul
          ((measurable_const.indicator hG_meas).comp hpatch_meas)).aestronglyMeasurable
        (Eventually.of_forall fun u_in ↦ by
          by_cases hU : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G_loc <;>
            simp [wilsonBoltzmann4D, wilsonAction4D, hU])
    have hm := integral_mono hint (integrable_const (1 : ℝ)) (fun u_in ↦ by
      by_cases hU : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G_loc <;>
        simp [wilsonBoltzmann4D, wilsonAction4D, hU])
    simpa using hm
  · unfold ballCondExpect
    rw [hpart1, div_one]
    have hzero : (fun u_in : Subtype (ballLinkPred M (2 * R + 1) 0) → G ↦
        wilsonBoltzmann4D s 0 (patchBallLinks M (2 * R + 1) 0 u_in W) *
          G_loc.indicator (fun U ↦
            |annulusCondCentred G s 0 M R (plaqCubeCellField s) 0 U| ^ (k + 1))
            (patchBallLinks M (2 * R + 1) 0 u_in W)) = fun _ ↦ 0 := by
      funext u_in
      by_cases hU : patchBallLinks M (2 * R + 1) 0 u_in W ∈ G_loc
      · simp [hU, hann0]
      · simp [hU]
    rw [hzero, integral_zero]
    positivity

end

end Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
