/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
import Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D

/-!
# All-20-Family Fixed-Octave Small-Field Truncation, Quadratic Laplace Coulomb Pinch, and
# Simultaneous `hLat_af_sc` / `hv_floor` Discharge
# (`Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D`)

Advances Wall 2A.3 (`hcoarse_af` -> `hLat_af`, `hLat_af_sc`, `hv_floor`) across four results
(`FOSC1`–`FOSC4`):

* **`FOSC1` (`globalPlaqSmallFieldEvent`, `smallFieldCondExpect`, `smallFieldCondSiteCorr`,
  `smallFieldCondCov2`, `globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox`,
  `smallField_truncation_siteCorr24_and_cov2_bound`,
  `superpoly_tendsto_zero_smallField_truncation_sqrtInv`,
  `superpoly_tendsto_zero_smallField_truncation_constEps`):**
  Defines the global small-field configuration event `globalPlaqSmallFieldEvent F ε M` on `cube4 M`
  and the conditioned expectations (`smallFieldCondExpect`, `smallFieldCondSiteCorr`,
  `smallFieldCondCov2`) restricting **both** numerator and partition-function integrals to
  `globalPlaqSmallFieldEvent F ε M`. Proves open/measurable/gauge-invariant structure and
  unconditional all-20-family exponential tail bounds on every even 4-torus `cube4 M` (`M = 2 * n`,
  `1 <= β`): both the explicit representation-grid rate
  `6 * M^4 * carrierRateConst d * β^(16 * d^2) * exp(-β * ε)` (hence `<= ... * exp(-β * ε / 24)`
  for `0 <= ε`) and the sharp intrinsic Lie-algebra rate `8 * finrank ℝ F.lieAlg` via `SCHF1c`.
  Deduces explicit `4 * B_Φ * p_bad`, `16 * p_bad` (2-pt `siteCorr`), `64 * p_bad` (4-pt
  `siteCorr`), and `12 * p_bad` (`smallFieldCondCov2`) truncation bounds, proving super-polynomial
  `β^p * |Cov - Cov_sf| -> 0` convergence for every `p : ℕ` under both `ε(β) = 1 / √β` and
  constant `ε₀ > 0` along any polynomial box schedule `M(β) <= C_M * β^k_M`.
* **`FOSC2` (`fixedOctaveSide`, `instNeZeroFixedOctaveSide`,
  `fixedOctave_rescaled_smallField_truncation_uniform`,
  `fixedOctave_smallField_laplace_to_bare_coulomb`,
  `movingOctave_iterCoarse_coulomb_of_smallField_laplace`):**
  Combines `FOSC1`'s unconditional large-field truncation on the fixed-octave box
  `cube4 (fixedOctaveSide M₁ q_uv)` (`fixedOctaveSide M₁ q_uv = 8 * 2^q_uv * M₁`) with `MOAF1a`–
  `MOAF1c` along `s₁(r) = movingOctaveSel ℓ_conf M₁ q_uv r`: quadratic Maxwell/Laplace matching
  on `globalPlaqSmallFieldEvent F_sc (1 / √β) (fixedOctaveSide M₁ q_uv)` upgrades unconditionally
  to the full bare Wilson `siteCorr` on `cube4 (fixedOctaveSide M₁ q_uv)` and, together with the
  `(m - s₁)`-step RG/IR-localization transfer `hrg_ir`, discharges `MOAF1d`'s `hcoarse_coulomb`.
* **`FOSC3` (`deepUVReflPairTest4D`, `deepUVBumpLatVar4D`,
  `hLat_af_sc_and_hv_floor_of_movingOctave_coulomb`,
  `fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace`):**
  Composes `FOSC1` + `FOSC2` + `MOAF1d` (`movingOctaveSel_twoPointRadialAF_coupling_weld`) +
  `USAA3c-2` +
  `UVCurvedDuhamelCollarAndContinuumAF4D.iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2`
  (`UCDC3`) to establish unshifted `hLat_af`, Hasenfratz-rescaled `hLat_af_sc`, and non-degenerate
  `hv_floor` (`0 < c_uv`, `0 < v₀`) simultaneously.
* **`FOSC4` (`su2_globalPlaqSmallFieldEvent_tail_and_truncation`,
  `su2_smallField_empty_nonpos_and_zero_beta_foils`):**
  Unconditional `ymExpect4D (SUNGroup 2)` specialization (`16 * 2^2 = 64`) and compiled
  `SUNGroup 2` sharpness countermodels refuting `p_bad <= 1` (`p_good = 0 < 1 / 2` at `ε = 0`),
  `0 <= ε₀` (`p_bad = 1` at `ε₀ = 0`), `0 <= β` (`0 < p_bad` vs `0` at `β = 0, ε = 1`), and
  `0 <= β_cross` (`β_sc 0 < 0` at `β_cross = 0, δβ = -c₁`).

## Classical attribution (`W = 0`)

Peierls / chessboard plaquette large-field reflection bounds (Fröhlich–Israel–Lieb–Simon 1978,
Balaban 1984–1989) and weak-coupling quadratic Maxwell/Coulomb asymptotics (Gross–Wilczek 1973,
Politzer 1973) are classical (`W = 0`; the machine-checked 4D Haar–Wilson formalization in Lean 4
is what is earned).

## What this file does not prove

* `fixedOctave_smallField_laplace_to_bare_coulomb`,
  `movingOctave_iterCoarse_coulomb_of_smallField_laplace`, and
  `fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace` take the small-field quadratic
  Laplace match `hsmallField_laplace` (and `(m - s₁)`-step RG/IR transfer `hrg_ir`) as explicit
  hypotheses; `hcoarse_coulomb`, `hLat_af`, `hLat_af_sc`, and `hv_floor` are not proved
  unconditionally from the bare 4D Wilson measure here.
* `(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved.
  The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledPythagoreanRotLimit4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientUrsell4AndMovingOctaveAFWeld4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.UVContractibleAxialGaugeAndPyramidCollar4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D

noncomputable section

/-!
## Section 1 (`FOSC1`): All-20-Family Global Small-Field Event, Exponential Tail, and
Super-Polynomial 2-Point / 4-Point `siteCorr` Truncation
-/

/-- Global small-field configuration event on `cube4 M`: every plaquette holonomy on the 4-torus
    has representation character deficit strictly below `ε`. -/
def globalPlaqSmallFieldEvent
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε : ℝ) (M : ℕ) :
    Set (Link4D (cube4 M) → G) :=
  {U | ∀ p : Plaquette4D (cube4 M),
    F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) < ε}

/-- Conditional Wilson expectation on `globalPlaqSmallFieldEvent F ε M`, restricting **both** the
    numerator integral and the partition-function normalization to `globalPlaqSmallFieldEvent`. -/
def smallFieldCondExpect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) (M : ℕ) [NeZero M]
    (Φ : (Link4D (cube4 M) → G) → ℝ) : ℝ :=
  ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (globalPlaqSmallFieldEvent F ε M) Φ) /
    ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun _ ↦ (1 : ℝ)))

/-- Conditional `k`-point site correlator on `globalPlaqSmallFieldEvent F ε M` (restricting both
    numerator and partition-function expectations). -/
def smallFieldCondSiteCorr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) (M : ℕ) [NeZero M]
    (a : ℝ) (φ : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (k : ℕ) (x : SpacetimeN k) : ℝ :=
  smallFieldCondExpect G F ε β M
    (fun U ↦ ∏ i : Fin k, φ (idxSite (cube4 M) (cellIdx a k x i)) U)

/-- Fully small-field-conditioned 2-point covariance of `plaqCubeCellField` on `cube4 M`:
    `E[ψ(z₀) ψ(z₁) | G_sf] - E[ψ(z₀) | G_sf] * E[ψ(z₁) | G_sf]`. -/
def smallFieldCondCov2
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) (M : ℕ) [NeZero M]
    (z₀ z₁ : Site4D (cube4 M)) : ℝ :=
  smallFieldCondExpect G F ε β M
      (fun U ↦ plaqCubeCellField F.wilsonPlaq z₀ U *
        plaqCubeCellField F.wilsonPlaq z₁ U) -
    smallFieldCondExpect G F ε β M (plaqCubeCellField F.wilsonPlaq z₀) *
      smallFieldCondExpect G F ε β M (plaqCubeCellField F.wilsonPlaq z₁)

private lemma card_plaquette4D_cube4 (M : ℕ) [NeZero M] :
    (Fintype.card (Plaquette4D (cube4 M)) : ℝ) = 6 * (M : ℝ) ^ 4 := by
  have hnat : Fintype.card (Plaquette4D (cube4 M)) = 6 * M ^ 4 := by
    rw [card_plaquette4D, Fin.prod_univ_four]
    dsimp only [cube4]
    ring
  exact_mod_cast hnat

private lemma plaq_bad_indicator_le_of_exp_moment
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M : ℕ} [NeZero M] {β : ℝ} (hβ0 : 0 ≤ β) (ε : ℝ)
    (p : Plaquette4D (cube4 M)) {K_mom : ℝ}
    (hmom : ymExpect4D G F.wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤ K_mom) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator
        {U : Link4D (cube4 M) → G |
          ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
        (fun _ ↦ (1 : ℝ))) ≤
      K_mom * Real.exp (-(β * ε)) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hone : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  set B_p : Set (Link4D (cube4 M) → G) :=
    {U | ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hBp_meas : MeasurableSet B_p :=
    (isClosed_le continuous_const
      (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  set E_p : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
  have hEp_cont : Continuous E_p :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub
        (hs_cont.comp (continuous_plaquetteHolonomy4D G p))))
  have hint_lhs : Integrable
      (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * B_p.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    have hi : Integrable
        (B_p.indicator fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hBp_meas
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ B_p <;> simp [hU]
  have hint_rhs : Integrable
      (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * (Real.exp (-(β * ε)) * E_p U))
      (linkHaar4D G (cube4 M)) :=
    (hB_cont.mul (continuous_const.mul hEp_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D F.wilsonPlaq β U * B_p.indicator (fun _ ↦ (1 : ℝ)) U ≤
        wilsonBoltzmann4D F.wilsonPlaq β U * (Real.exp (-(β * ε)) * E_p U) := fun U ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hU : U ∈ B_p
    · rw [Set.indicator_of_mem hU]
      have hdef : ε ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) := by
        have h1 : ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) := hU
        rwa [hone] at h1
      have hmul : β * ε ≤ β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) :=
        mul_le_mul_of_nonneg_left hdef hβ0
      dsimp only [E_p]
      rw [← Real.exp_add]
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(β * ε) + β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) :=
            Real.exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hm := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
  have hfactor : (∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * (Real.exp (-(β * ε)) * E_p U)
        ∂linkHaar4D G (cube4 M)) / wilsonPartition4D G F.wilsonPlaq β (cube4 M) =
      Real.exp (-(β * ε)) * ymExpect4D G F.wilsonPlaq β (cube4 M) E_p := by
    have h1 : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * (Real.exp (-(β * ε)) * E_p U)) =
        fun U ↦ Real.exp (-(β * ε)) * (wilsonBoltzmann4D F.wilsonPlaq β U * E_p U) := by
      funext U; ring
    rw [h1, MeasureTheory.integral_const_mul, mul_div_assoc]
    rfl
  unfold ymExpect4D
  calc (∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * B_p.indicator (fun _ ↦ (1 : ℝ)) U
          ∂linkHaar4D G (cube4 M)) / wilsonPartition4D G F.wilsonPlaq β (cube4 M)
      ≤ (∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * (Real.exp (-(β * ε)) * E_p U)
          ∂linkHaar4D G (cube4 M)) / wilsonPartition4D G F.wilsonPlaq β (cube4 M) :=
        div_le_div_of_nonneg_right hm hZ_pos.le
    _ = Real.exp (-(β * ε)) * ymExpect4D G F.wilsonPlaq β (cube4 M) E_p := hfactor
    _ ≤ Real.exp (-(β * ε)) * K_mom :=
        mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
    _ = K_mom * Real.exp (-(β * ε)) := mul_comm _ _

private lemma union_plaq_bad_indicator_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {M : ℕ} [NeZero M] (β ε : ℝ) {B_single : ℝ}
    (hsingle : ∀ p : Plaquette4D (cube4 M),
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator
          {U : Link4D (cube4 M) → G |
            ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
          (fun _ ↦ (1 : ℝ))) ≤ B_single) :
    ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
      6 * (M : ℝ) ^ 4 * B_single := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  let B_p : Plaquette4D (cube4 M) → Set (Link4D (cube4 M) → G) :=
    fun p ↦ {U | ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hBp_closed : ∀ p, IsClosed (B_p p) := fun p ↦
    isClosed_le continuous_const
      (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))
  have hcompl_eq : (globalPlaqSmallFieldEvent F ε M)ᶜ =
      ⋃ p : Plaquette4D (cube4 M), B_p p := by
    ext U
    simp only [globalPlaqSmallFieldEvent, B_p, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_forall, not_lt]
  have hcompl_meas : MeasurableSet (globalPlaqSmallFieldEvent F ε M)ᶜ := by
    rw [hcompl_eq]
    exact (isClosed_iUnion_of_finite hBp_closed).measurableSet
  have hint_lhs : Integrable
      (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
        (globalPlaqSmallFieldEvent F ε M)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G (cube4 M)) := by
    have hi : Integrable
        ((globalPlaqSmallFieldEvent F ε M)ᶜ.indicator
          fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hcompl_meas
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ (globalPlaqSmallFieldEvent F ε M)ᶜ <;> simp [hU]
  have hint_p : ∀ p ∈ (Finset.univ : Finset (Plaquette4D (cube4 M))),
      Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
          (B_p p).indicator (fun _ ↦ (1 : ℝ)) U)
        (linkHaar4D G (cube4 M)) := fun p _ ↦ by
    have hi : Integrable
        ((B_p p).indicator fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (hBp_closed p).measurableSet
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ B_p p <;> simp [hU]
  have hpt : ∀ U : Link4D (cube4 M) → G,
      wilsonBoltzmann4D F.wilsonPlaq β U *
          (globalPlaqSmallFieldEvent F ε M)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U ≤
        ∑ p : Plaquette4D (cube4 M),
          wilsonBoltzmann4D F.wilsonPlaq β U *
            (B_p p).indicator (fun _ ↦ (1 : ℝ)) U := fun U ↦ by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    by_cases hU : U ∈ (globalPlaqSmallFieldEvent F ε M)ᶜ
    · rw [Set.indicator_of_mem hU]
      have hU' := hU
      rw [hcompl_eq, Set.mem_iUnion] at hU'
      obtain ⟨p₀, hp₀⟩ := hU'
      calc (1 : ℝ) = (B_p p₀).indicator (fun _ ↦ (1 : ℝ)) U :=
            (Set.indicator_of_mem hp₀ (fun _ ↦ (1 : ℝ))).symm
        _ ≤ ∑ p : Plaquette4D (cube4 M), (B_p p).indicator (fun _ ↦ (1 : ℝ)) U :=
            Finset.single_le_sum
              (fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U)
              (Finset.mem_univ p₀)
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun p _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have hm := MeasureTheory.integral_mono hint_lhs
    (MeasureTheory.integrable_finsetSum Finset.univ hint_p) hpt
  rw [MeasureTheory.integral_finsetSum Finset.univ hint_p] at hm
  have hdiv := div_le_div_of_nonneg_right hm hZ_pos.le
  rw [Finset.sum_div] at hdiv
  calc ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))
      ≤ ∑ p : Plaquette4D (cube4 M),
          ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (B_p p) (fun _ ↦ (1 : ℝ))) := hdiv
    _ ≤ ∑ _p : Plaquette4D (cube4 M), B_single :=
        Finset.sum_le_sum fun p _ ↦ hsingle p
    _ = 6 * (M : ℝ) ^ 4 * B_single := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_plaquette4D_cube4]

/-- **`FOSC1a` (`globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox`):**
    Unconditional topological, gauge-invariance, and all-20-family large-field tail theorem for
    `globalPlaqSmallFieldEvent F ε M` (`0` open hypotheses):
    1. `IsOpen (globalPlaqSmallFieldEvent F ε M)`, `IsClosed (globalPlaqSmallFieldEvent F ε M)ᶜ`,
       and Borel `MeasurableSet` for both,
    2. Vacuum membership (`0 < ε -> 1 ∈ globalPlaqSmallFieldEvent F ε M`) and exact `G`-gauge
       invariance under `gaugeTransform4D g`,
    3. Explicit representation-grid tail on every even 4-torus `M = 2 * n` (`1 <= β`):
       `<= 6 * M^4 * carrierRateConst d * β^(16 * d^2) * exp(-(β * ε))` for all `ε : ℝ`, and
       `<= 6 * M^4 * carrierRateConst d * β^(16 * d^2) * exp(-(β * ε / 24))` whenever `0 <= ε`,
    4. Sharp intrinsic Lie-algebra exponent `8 * Module.finrank ℝ F.lieAlg` via `SCHF1c`. -/
theorem globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    (∀ (ε : ℝ) (M : ℕ) [NeZero M],
      IsOpen (globalPlaqSmallFieldEvent F ε M) ∧
      IsClosed (globalPlaqSmallFieldEvent F ε M)ᶜ ∧
      MeasurableSet (globalPlaqSmallFieldEvent F ε M) ∧
      MeasurableSet (globalPlaqSmallFieldEvent F ε M)ᶜ ∧
      (0 < ε → (fun _ : Link4D (cube4 M) ↦ (1 : G)) ∈ globalPlaqSmallFieldEvent F ε M) ∧
      (∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        gaugeTransform4D g U ∈ globalPlaqSmallFieldEvent F ε M ↔
          U ∈ globalPlaqSmallFieldEvent F ε M)) ∧
    (∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ ε : ℝ,
      ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        6 * (M : ℝ) ^ 4 * carrierRateConst d * β ^ (16 * d ^ 2) * Real.exp (-(β * ε)) ∧
      (0 ≤ ε →
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
          6 * (M : ℝ) ^ 4 * carrierRateConst d * β ^ (16 * d ^ 2) *
            Real.exp (-(β * ε / 24)))) ∧
    (∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ ε : ℝ,
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
          6 * (M : ℝ) ^ 4 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
            Real.exp (-(β * ε))) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hd1 : 1 ≤ d := le_trans (by norm_num) F.two_le_dim
  refine ⟨fun ε M _ ↦ ?_, fun {M n} _ hM {β} hβ ε ↦ ?_, ?_⟩
  · have hopen : IsOpen (globalPlaqSmallFieldEvent F ε M) := by
      have heq : globalPlaqSmallFieldEvent F ε M =
          ⋂ p : Plaquette4D (cube4 M),
            {U | F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) < ε} := by
        ext U; simp [globalPlaqSmallFieldEvent]
      rw [heq]
      exact isOpen_iInter_of_finite fun p ↦ isOpen_lt
        (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D G p)))
        continuous_const
    have hclosed : IsClosed (globalPlaqSmallFieldEvent F ε M)ᶜ := hopen.isClosed_compl
    have hvac : 0 < ε →
        (fun _ : Link4D (cube4 M) ↦ (1 : G)) ∈ globalPlaqSmallFieldEvent F ε M := by
      intro hε p
      have hp1 : plaquetteHolonomy4D (fun _ : Link4D (cube4 M) ↦ (1 : G)) p = 1 := by
        simp [plaquetteHolonomy4D]
      rw [hp1, sub_self]
      exact hε
    have hgauge : ∀ (g : Site4D (cube4 M) → G) (U : Link4D (cube4 M) → G),
        gaugeTransform4D g U ∈ globalPlaqSmallFieldEvent F ε M ↔
          U ∈ globalPlaqSmallFieldEvent F ε M := by
      intro g U
      unfold globalPlaqSmallFieldEvent
      simp only [Set.mem_ofPred_eq]
      refine forall_congr' fun p ↦ ?_
      rw [plaquetteHolonomy4D_gaugeTransform]
      change F.wilsonPlaq 1 - charPlaq G F.rep _ < ε ↔
        F.wilsonPlaq 1 - charPlaq G F.rep _ < ε
      rw [charPlaq_conj]
    exact ⟨hopen, hclosed, hopen.measurableSet, hclosed.measurableSet, hvac, hgauge⟩
  · have hβ0 : 0 ≤ β := by linarith
    have hpow_eq : d * d * 16 = 16 * d ^ 2 := by ring
    have hsingle : ∀ p : Plaquette4D (cube4 M),
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator
            {U | ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
            (fun _ ↦ (1 : ℝ))) ≤
          carrierRateConst d * β ^ (16 * d ^ 2) * Real.exp (-(β * ε)) := fun p ↦ by
      have hmom := CarrierSmallBallRate4D.carrier_exp_plaquette_deficit_le_evenBox
        F.rep hd1 (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hM) hβ hβ0 le_rfl p
      rw [hpow_eq] at hmom
      exact plaq_bad_indicator_le_of_exp_moment F hβ0 ε p hmom
    have hfull : ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        6 * (M : ℝ) ^ 4 * carrierRateConst d * β ^ (16 * d ^ 2) * Real.exp (-(β * ε)) := by
      calc ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))
          ≤ 6 * (M : ℝ) ^ 4 *
              (carrierRateConst d * β ^ (16 * d ^ 2) * Real.exp (-(β * ε))) :=
            union_plaq_bad_indicator_le F β ε hsingle
        _ = 6 * (M : ℝ) ^ 4 * carrierRateConst d * β ^ (16 * d ^ 2) * Real.exp (-(β * ε)) := by
            ring
    refine ⟨hfull, fun hε0 ↦ hfull.trans ?_⟩
    have hrc_nn : 0 ≤ 6 * (M : ℝ) ^ 4 * carrierRateConst d * β ^ (16 * d ^ 2) := by
      unfold carrierRateConst
      positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hrc_nn
    have hprod_nn : 0 ≤ β * ε := mul_nonneg hβ0 hε0
    linarith
  · obtain ⟨C_rate, hCr_pos, hmulti⟩ :=
      (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox F).1
    refine ⟨C_rate, hCr_pos, fun {M n} _ hM {β} hβ ε ↦ ?_⟩
    have hβ0 : 0 ≤ β := by linarith
    have hsingle : ∀ p : Plaquette4D (cube4 M),
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator
            {U | ε ≤ F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p)}
            (fun _ ↦ (1 : ℝ))) ≤
          C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε)) := fun p ↦ by
      have hm1 := hmulti (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hM) hβ hβ0 le_rfl
        (plaqTransverseClass p) ({p} : Finset (Plaquette4D (cube4 M)))
        (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at hm1
      exact plaq_bad_indicator_le_of_exp_moment F hβ0 ε p hm1
    calc ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))
        ≤ 6 * (M : ℝ) ^ 4 *
            (C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * ε))) :=
          union_plaq_bad_indicator_le F β ε hsingle
      _ = 6 * (M : ℝ) ^ 4 * C_rate * β ^ (8 * Module.finrank ℝ F.lieAlg) *
            Real.exp (-(β * ε)) := by ring

private lemma ymExpect4D_split_indicator_and_abs_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (ε β : ℝ) {M : ℕ} [NeZero M]
    {Φ : (Link4D (cube4 M) → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (_hB_nn : 0 ≤ B_Φ) (hΦ_bdd : ∀ U, |Φ U| ≤ B_Φ) :
    ymExpect4D G F.wilsonPlaq β (cube4 M) Φ =
      ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M) Φ) +
        ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ Φ) ∧
    |ymExpect4D G F.wilsonPlaq β (cube4 M) Φ| ≤ B_Φ ∧
    |ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ Φ)| ≤
      B_Φ * ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
  have htop := (globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).1 ε M
  set E := globalPlaqSmallFieldEvent F ε M
  have hE_meas : MeasurableSet E := htop.2.2.1
  have hEc_meas : MeasurableSet Eᶜ := htop.2.2.2.1
  have hBF_int : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Φ U)
      (linkHaar4D G (cube4 M)) :=
    (hB_cont.mul hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_E : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator Φ U)
      (linkHaar4D G (cube4 M)) := by
    have hi := hBF_int.indicator hE_meas
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ E <;> simp [hU]
  have hint_Ec : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Φ U)
      (linkHaar4D G (cube4 M)) := by
    have hi := hBF_int.indicator hEc_meas
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ Eᶜ <;> simp [hU]
  have hsplit : ymExpect4D G F.wilsonPlaq β (cube4 M) Φ =
      ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Φ) +
        ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Φ) := by
    have hpt : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * Φ U) =
        fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator Φ U +
          wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Φ U := by
      funext U
      by_cases hU : U ∈ E
      · have hnot : U ∉ Eᶜ := fun hc ↦ hc hU
        simp [Set.indicator_of_mem hU, Set.indicator_of_notMem hnot]
      · simp [Set.indicator_of_notMem hU, Set.indicator_of_mem (Set.mem_compl hU)]
    unfold ymExpect4D
    rw [hpt, MeasureTheory.integral_add hint_E hint_Ec, add_div]
  have habs_full : |ymExpect4D G F.wilsonPlaq β (cube4 M) Φ| ≤ B_Φ := by
    have hint_B : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * B_Φ)
        (linkHaar4D G (cube4 M)) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * Φ U ∂linkHaar4D G (cube4 M)|
        ≤ ∫ U, |wilsonBoltzmann4D F.wilsonPlaq β U * Φ U| ∂linkHaar4D G (cube4 M) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * B_Φ ∂linkHaar4D G (cube4 M) := by
          refine MeasureTheory.integral_mono hBF_int.abs hint_B fun U ↦ ?_
          dsimp only
          have hB_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq β U := Real.exp_pos _
          rw [abs_mul, abs_of_pos hB_pos]
          exact mul_le_mul_of_nonneg_left (hΦ_bdd U) hB_pos.le
      _ = B_Φ * wilsonPartition4D G F.wilsonPlaq β (cube4 M) := by
          rw [MeasureTheory.integral_mul_const, mul_comm]; rfl
  have habs_Ec : |ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Φ)| ≤
      B_Φ * ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator (fun _ ↦ (1 : ℝ))) := by
    have hint_1Ec : Integrable
        (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
          (B_Φ * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U))
        (linkHaar4D G (cube4 M)) := by
      have hB1 : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * B_Φ)
          (linkHaar4D G (cube4 M)) :=
        (hB_cont.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine (hB1.indicator hEc_meas).congr (Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ Eᶜ <;> simp [hU]
    unfold ymExpect4D
    rw [abs_div, abs_of_pos hZ_pos]
    have hm : |∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Φ U
          ∂linkHaar4D G (cube4 M)| ≤
        ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
          (B_Φ * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂linkHaar4D G (cube4 M) := by
      refine abs_integral_le_integral_abs.trans (MeasureTheory.integral_mono hint_Ec.abs
        hint_1Ec fun U ↦ ?_)
      dsimp only
      have hB_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq β U := Real.exp_pos _
      rw [abs_mul, abs_of_pos hB_pos]
      refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
      by_cases hU : U ∈ Eᶜ
      · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU, mul_one]
        exact hΦ_bdd U
      · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, abs_zero, mul_zero]
    have hfac : (∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
          (B_Φ * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) ∂linkHaar4D G (cube4 M)) =
        B_Φ * ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
          Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M) := by
      have h1 : (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U *
            (B_Φ * Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U)) =
          fun U ↦ B_Φ * (wilsonBoltzmann4D F.wilsonPlaq β U *
            Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U) := by
        funext U; ring
      rw [h1, MeasureTheory.integral_const_mul]
    rw [hfac] at hm
    calc |∫ U, wilsonBoltzmann4D F.wilsonPlaq β U * Eᶜ.indicator Φ U
            ∂linkHaar4D G (cube4 M)| / wilsonPartition4D G F.wilsonPlaq β (cube4 M)
        ≤ (B_Φ * ∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
            Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M)) /
            wilsonPartition4D G F.wilsonPlaq β (cube4 M) :=
          div_le_div_of_nonneg_right hm hZ_pos.le
      _ = B_Φ * ((∫ U, wilsonBoltzmann4D F.wilsonPlaq β U *
            Eᶜ.indicator (fun _ ↦ (1 : ℝ)) U ∂linkHaar4D G (cube4 M)) /
            wilsonPartition4D G F.wilsonPlaq β (cube4 M)) := mul_div_assoc _ _ _
  exact ⟨hsplit, habs_full, habs_Ec⟩

/-- **`FOSC1b` (`smallField_truncation_siteCorr24_and_cov2_bound`):**
    Conditional small-field truncation bounds on `cube4 M` (`0` open hypotheses beyond
    `p_bad <= 1 / 2`): whenever the complement probability
    `p_bad := ymExpect4D ... (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ 1) <= 1 / 2`:
    1. `1 / 2 <= p_good`,
    2. `|ymExpect4D ... Φ - smallFieldCondExpect ... Φ| <= 4 * B_Φ * p_bad` for any continuous
       `|Φ| <= B_Φ`,
    3. 2-point centered `siteCorr` conditional truncation `<= 16 * p_bad`,
    4. 4-point centered `siteCorr` conditional truncation `<= 64 * p_bad`,
    5. Fully small-field-centered 2-point covariance truncation `|Cov - smallFieldCondCov2| <=
       12 * p_bad`. -/
theorem smallField_truncation_siteCorr24_and_cov2_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (ε β a : ℝ) {M : ℕ} [NeZero M]
    (hp_bad : ymExpect4D G F.wilsonPlaq β (cube4 M)
      (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤ 1 / 2) :
    1 / 2 ≤ ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun _ ↦ (1 : ℝ))) ∧
    (∀ {Φ : (Link4D (cube4 M) → G) → ℝ} {B_Φ : ℝ},
      Continuous Φ → 0 ≤ B_Φ → (∀ U, |Φ U| ≤ B_Φ) →
      |ymExpect4D G F.wilsonPlaq β (cube4 M) Φ - smallFieldCondExpect G F ε β M Φ| ≤
        4 * B_Φ * ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))) ∧
    (∀ x : SpacetimeN 2,
      |siteCorr F.wilsonPlaq β (cube4 M) a
          (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 2 x -
        smallFieldCondSiteCorr G F ε β M a
          (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 2 x| ≤
        16 * ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))) ∧
    (∀ y : SpacetimeN 4,
      |siteCorr F.wilsonPlaq β (cube4 M) a
          (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 4 y -
        smallFieldCondSiteCorr G F ε β M a
          (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 4 y| ≤
        64 * ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))) ∧
    (∀ z₀ z₁ : Site4D (cube4 M),
      |ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₀ U *
            centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₁ U) -
        smallFieldCondCov2 G F ε β M z₀ z₁| ≤
        12 * ymExpect4D G F.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F ε M)ᶜ (fun _ ↦ (1 : ℝ)))) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  have hone : F.wilsonPlaq 1 = (d : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F.rep
  have hs1_pos : 0 < F.wilsonPlaq 1 := by
    rw [hone]; exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F.two_le_dim)
  have habs_s : ∀ u : G, |F.wilsonPlaq u| ≤ F.wilsonPlaq 1 := fun u ↦ by
    rw [hone]; exact abs_charPlaq_le_dim G F.rep u
  set E := globalPlaqSmallFieldEvent F ε M
  set p_bad := ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator (fun _ ↦ (1 : ℝ)))
  set p_good := ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator (fun _ ↦ (1 : ℝ)))
  have h1_split := (ymExpect4D_split_indicator_and_abs_le F ε β (M := M)
    (Φ := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one (fun _ ↦ by norm_num)).1
  have hE1 : ymExpect4D G F.wilsonPlaq β (cube4 M) (fun _ ↦ (1 : ℝ)) = 1 :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont β (cube4 M) 1
  have hp_sum : p_good + p_bad = 1 := by dsimp only [p_good, p_bad]; linarith [h1_split, hE1]
  have hp_good_ge : 1 / 2 ≤ p_good := by linarith
  have hp_good_pos : 0 < p_good := by linarith
  have hp_bad_nn : 0 ≤ p_bad :=
    ymExpect4D_nonneg G hs_cont β (cube4 M)
      (F := Eᶜ.indicator (fun _ ↦ (1 : ℝ)))
      fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
  have hgen : ∀ {Φ : (Link4D (cube4 M) → G) → ℝ} {B_Φ : ℝ},
      Continuous Φ → 0 ≤ B_Φ → (∀ U, |Φ U| ≤ B_Φ) →
      |ymExpect4D G F.wilsonPlaq β (cube4 M) Φ - smallFieldCondExpect G F ε β M Φ| ≤
        4 * B_Φ * p_bad := by
    intro Φ B_Φ hΦ hB_nn hΦ_bdd
    obtain ⟨hsp, hfull_le, hEc_le⟩ := ymExpect4D_split_indicator_and_abs_le F ε β hΦ hB_nn hΦ_bdd
    set μ_full := ymExpect4D G F.wilsonPlaq β (cube4 M) Φ
    set I_good := ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator Φ)
    set I_bad := ymExpect4D G F.wilsonPlaq β (cube4 M) (Eᶜ.indicator Φ)
    unfold smallFieldCondExpect
    change |μ_full - I_good / p_good| ≤ 4 * B_Φ * p_bad
    have hid : μ_full - I_good / p_good = (I_bad - μ_full * p_bad) / p_good := by
      have hp_eq : p_good = 1 - p_bad := by linarith
      have hI_eq : I_good = μ_full - I_bad := by linarith [hsp]
      field_simp [hp_good_pos.ne']
      rw [hp_eq, hI_eq]
      ring
    rw [hid, abs_div, abs_of_pos hp_good_pos, div_le_iff₀ hp_good_pos]
    have hnum : |I_bad - μ_full * p_bad| ≤ 2 * B_Φ * p_bad := by
      have htri := abs_sub I_bad (μ_full * p_bad)
      rw [abs_mul, abs_of_nonneg hp_bad_nn] at htri
      have hm : |μ_full| * p_bad ≤ B_Φ * p_bad :=
        mul_le_mul_of_nonneg_right hfull_le hp_bad_nn
      linarith [hEc_le]
    calc |I_bad - μ_full * p_bad| ≤ 2 * B_Φ * p_bad := hnum
      _ = 4 * B_Φ * p_bad * (1 / 2) := by ring
      _ ≤ 4 * B_Φ * p_bad * p_good :=
          mul_le_mul_of_nonneg_left hp_good_ge (by positivity)
  have hplaq_le1 : ∀ z : Site4D (cube4 M), ∀ U,
      |plaqCubeCellField F.wilsonPlaq z U| ≤ 1 :=
    fun z U ↦ abs_plaqCubeCellField_le F.wilsonPlaq habs_s hs1_pos z U
  have hmean_le1 : |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| ≤ 1 := by
    unfold fieldMean
    exact (ymExpect4D_split_indicator_and_abs_le F ε β
      (continuous_plaqCubeCellField hs_cont 0) zero_le_one (hplaq_le1 0)).2.1
  have hcen_le2 : ∀ z : Site4D (cube4 M), ∀ U,
      |centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z U| ≤ 2 := by
    intro z U
    unfold centred
    calc |plaqCubeCellField F.wilsonPlaq z U -
            fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)|
        ≤ |plaqCubeCellField F.wilsonPlaq z U| +
            |fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hplaq_le1 z U) hmean_le1
      _ = 2 := by norm_num
  have hcen_cont : ∀ z : Site4D (cube4 M),
      Continuous (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z) :=
    fun z ↦ (continuous_plaqCubeCellField hs_cont z).sub continuous_const
  refine ⟨hp_good_ge, hgen, fun x ↦ ?_, fun y ↦ ?_, fun z₀ z₁ ↦ ?_⟩
  · unfold siteCorr siteCorrSites smallFieldCondSiteCorr
    have hb2 : ∀ U : Link4D (cube4 M) → G,
        |∏ i : Fin 2, centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
          (idxSite (cube4 M) (cellIdx a 2 x i)) U| ≤ 4 := fun U ↦ by
      rw [Finset.abs_prod]
      calc ∏ i : Fin 2, |centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
              (idxSite (cube4 M) (cellIdx a 2 x i)) U|
          ≤ ∏ _i : Fin 2, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hcen_le2 _ U)
        _ = 4 := by norm_num
    have hg2 := hgen (continuous_finsetProd Finset.univ fun i _ ↦ hcen_cont _)
      (by norm_num : (0 : ℝ) ≤ 4) hb2
    linarith
  · unfold siteCorr siteCorrSites smallFieldCondSiteCorr
    have hb4 : ∀ U : Link4D (cube4 M) → G,
        |∏ i : Fin 4, centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
          (idxSite (cube4 M) (cellIdx a 4 y i)) U| ≤ 16 := fun U ↦ by
      rw [Finset.abs_prod]
      calc ∏ i : Fin 4, |centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
              (idxSite (cube4 M) (cellIdx a 4 y i)) U|
          ≤ ∏ _i : Fin 4, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hcen_le2 _ U)
        _ = 16 := by norm_num
    have hg4 := hgen (continuous_finsetProd Finset.univ fun i _ ↦ hcen_cont _)
      (by norm_num : (0 : ℝ) ≤ 16) hb4
    linarith
  · set A := plaqCubeCellField F.wilsonPlaq z₀
    set B := plaqCubeCellField F.wilsonPlaq z₁
    have hA_cont : Continuous A := continuous_plaqCubeCellField hs_cont z₀
    have hB_cont : Continuous B := continuous_plaqCubeCellField hs_cont z₁
    have hmean_eq : ∀ z : Site4D (cube4 M),
        ymExpect4D G F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq z) =
          fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) := fun z ↦ by
      unfold fieldMean
      have h := ymExpect4D_shiftConfig (G := G) F.wilsonPlaq β z
        (plaqCubeCellField F.wilsonPlaq (0 + z))
      rw [zero_add] at h; rw [← h]
      congr 1; funext U
      simpa [zero_add] using plaqCubeCellField_shift F.wilsonPlaq 0 z U
    set μ := fieldMean F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
    have hcov_id : ymExpect4D G F.wilsonPlaq β (cube4 M)
          (fun U ↦ centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₀ U *
            centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₁ U) =
        ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ A U * B U) -
          ymExpect4D G F.wilsonPlaq β (cube4 M) A *
            ymExpect4D G F.wilsonPlaq β (cube4 M) B := by
      have hAB_cont : Continuous (fun U ↦ A U * B U) := hA_cont.mul hB_cont
      have hc1 : Continuous (fun _ : Link4D (cube4 M) → G ↦ (1 : ℝ)) := continuous_const
      have hrew : (fun U ↦ centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₀ U *
            centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq) z₁ U) =
          fun U ↦ 1 * (A U * B U) + (-μ) * A U + (-μ) * B U + (μ ^ 2) * (1 : ℝ) := by
        funext U; unfold centred; dsimp only [A, B, μ]; ring
      rw [hrew, Aperanton.OneStep4D.expect_lin4 hs_cont β hAB_cont hA_cont hB_cont hc1,
        hmean_eq z₀, hmean_eq z₁, hE1]
      dsimp only [μ]
      ring
    have hd_AB := hgen (Φ := fun U ↦ A U * B U) (hA_cont.mul hB_cont) zero_le_one fun U ↦ by
      rw [abs_mul]
      calc |A U| * |B U| ≤ 1 * 1 :=
            mul_le_mul (hplaq_le1 z₀ U) (hplaq_le1 z₁ U) (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hd_A := hgen hA_cont zero_le_one (hplaq_le1 z₀)
    have hd_B := hgen hB_cont zero_le_one (hplaq_le1 z₁)
    have hsf_B_le1 : |smallFieldCondExpect G F ε β M B| ≤ 1 := by
      have hIB : |ymExpect4D G F.wilsonPlaq β (cube4 M) (E.indicator B)| ≤ p_good := by
        have hwB_cont := continuous_wilsonBoltzmann4D G (N := cube4 M) hs_cont β
        have hE_meas : MeasurableSet E :=
          ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).1 ε M).2.2.1
        have hB1 : Integrable
            (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator (fun _ ↦ (1 : ℝ)) U)
            (linkHaar4D G (cube4 M)) := by
          have hi : Integrable
              (E.indicator fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U)
              (linkHaar4D G (cube4 M)) :=
            (hwB_cont.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hE_meas
          refine hi.congr (Eventually.of_forall fun U ↦ ?_)
          by_cases hU : U ∈ E <;> simp [hU]
        have hBE : Integrable (fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * E.indicator B U)
            (linkHaar4D G (cube4 M)) := by
          have hi : Integrable
              (E.indicator fun U ↦ wilsonBoltzmann4D F.wilsonPlaq β U * B U)
              (linkHaar4D G (cube4 M)) :=
            ((hwB_cont.mul hB_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).indicator hE_meas
          refine hi.congr (Eventually.of_forall fun U ↦ ?_)
          by_cases hU : U ∈ E <;> simp [hU]
        have hZ_pos := wilsonPartition4D_pos G hs_cont β (cube4 M)
        unfold ymExpect4D
        rw [abs_div, abs_of_pos hZ_pos]
        refine div_le_div_of_nonneg_right ?_ hZ_pos.le
        refine abs_integral_le_integral_abs.trans
          (MeasureTheory.integral_mono hBE.abs hB1 fun U ↦ ?_)
        dsimp only
        have hB_pos : 0 < wilsonBoltzmann4D F.wilsonPlaq β U := Real.exp_pos _
        rw [abs_mul, abs_of_pos hB_pos]
        refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
        by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem hU]; exact hplaq_le1 z₁ U
        · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem hU, abs_zero]
      unfold smallFieldCondExpect
      rw [abs_div, abs_of_pos hp_good_pos, div_le_one hp_good_pos]
      exact hIB
    have hEA_le1 : |ymExpect4D G F.wilsonPlaq β (cube4 M) A| ≤ 1 := by
      rw [hmean_eq z₀]; exact hmean_le1
    rw [hcov_id]
    unfold smallFieldCondCov2
    have hsplit_diff :
        (ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ A U * B U) -
          ymExpect4D G F.wilsonPlaq β (cube4 M) A *
            ymExpect4D G F.wilsonPlaq β (cube4 M) B) -
        (smallFieldCondExpect G F ε β M (fun U ↦ A U * B U) -
          smallFieldCondExpect G F ε β M A * smallFieldCondExpect G F ε β M B) =
        (ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ A U * B U) -
          smallFieldCondExpect G F ε β M (fun U ↦ A U * B U)) -
        ((ymExpect4D G F.wilsonPlaq β (cube4 M) A - smallFieldCondExpect G F ε β M A) *
            smallFieldCondExpect G F ε β M B +
          ymExpect4D G F.wilsonPlaq β (cube4 M) A *
            (ymExpect4D G F.wilsonPlaq β (cube4 M) B - smallFieldCondExpect G F ε β M B)) := by
      ring
    rw [hsplit_diff]
    have ht1 := abs_sub
      (ymExpect4D G F.wilsonPlaq β (cube4 M) (fun U ↦ A U * B U) -
        smallFieldCondExpect G F ε β M (fun U ↦ A U * B U))
      ((ymExpect4D G F.wilsonPlaq β (cube4 M) A - smallFieldCondExpect G F ε β M A) *
          smallFieldCondExpect G F ε β M B +
        ymExpect4D G F.wilsonPlaq β (cube4 M) A *
          (ymExpect4D G F.wilsonPlaq β (cube4 M) B - smallFieldCondExpect G F ε β M B))
    have ht2 := abs_add_le
      ((ymExpect4D G F.wilsonPlaq β (cube4 M) A - smallFieldCondExpect G F ε β M A) *
        smallFieldCondExpect G F ε β M B)
      (ymExpect4D G F.wilsonPlaq β (cube4 M) A *
        (ymExpect4D G F.wilsonPlaq β (cube4 M) B - smallFieldCondExpect G F ε β M B))
    rw [abs_mul, abs_mul] at ht2
    have hm1 : |ymExpect4D G F.wilsonPlaq β (cube4 M) A - smallFieldCondExpect G F ε β M A| *
          |smallFieldCondExpect G F ε β M B| ≤ (4 * 1 * p_bad) * 1 :=
      mul_le_mul hd_A hsf_B_le1 (abs_nonneg _) (by positivity)
    have hm2 : |ymExpect4D G F.wilsonPlaq β (cube4 M) A| *
          |ymExpect4D G F.wilsonPlaq β (cube4 M) B - smallFieldCondExpect G F ε β M B| ≤
        1 * (4 * 1 * p_bad) :=
      mul_le_mul hEA_le1 hd_B (abs_nonneg _) zero_le_one
    linarith [hd_AB]

private lemma exp_pow_eq_exp_nat_mul (x : ℝ) (m : ℕ) :
    (Real.exp x) ^ m = Real.exp ((m : ℝ) * x) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add]

private lemma exp_neg_le_pow_div_pow {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Real.exp (-t) ≤ ((k : ℝ) + 1) ^ (k + 1) / t ^ (k + 1) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiv_pos : 0 < t / ((k : ℝ) + 1) := div_pos ht hk1_pos
  have hstep : t / ((k : ℝ) + 1) ≤ Real.exp (t / ((k : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (t / ((k : ℝ) + 1))]
  have hpow : (t / ((k : ℝ) + 1)) ^ (k + 1) ≤ (Real.exp (t / ((k : ℝ) + 1))) ^ (k + 1) :=
    pow_le_pow_left₀ hdiv_pos.le hstep (k + 1)
  rw [exp_pow_eq_exp_nat_mul] at hpow
  have hmul_eq : ((k + 1 : ℕ) : ℝ) * (t / ((k : ℝ) + 1)) = t := by
    push_cast
    exact mul_div_cancel₀ t hk1_pos.ne'
  rw [hmul_eq, div_pow] at hpow
  have htk_pos : 0 < t ^ (k + 1) := pow_pos ht (k + 1)
  have hk_pow_pos : 0 < ((k : ℝ) + 1) ^ (k + 1) := pow_pos hk1_pos (k + 1)
  have hexp_mul : t ^ (k + 1) * Real.exp (-t) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk_pow_pos).mp hpow) (Real.exp_pos (-t)).le
    have h1 : Real.exp t * ((k : ℝ) + 1) ^ (k + 1) * Real.exp (-t) =
        ((k : ℝ) + 1) ^ (k + 1) * (Real.exp t * Real.exp (-t)) := by ring
    rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hm
    exact hm
  rw [le_div_iff₀ htk_pos]
  linarith

private lemma pow_mul_exp_neg_sqrt_le {u : ℝ} (hu : 1 ≤ u) (N : ℕ) :
    u ^ N * Real.exp (-Real.sqrt u) ≤
      (((2 * N : ℕ) : ℝ) + 1) ^ (2 * N + 1) / Real.sqrt u := by
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hexp := exp_neg_le_pow_div_pow hsq_pos (2 * N)
  have hden : (Real.sqrt u) ^ (2 * N + 1) = u ^ N * Real.sqrt u := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hu_pos.le]
  rw [hden] at hexp
  calc u ^ N * Real.exp (-Real.sqrt u)
      ≤ u ^ N * ((((2 * N : ℕ) : ℝ) + 1) ^ (2 * N + 1) / (u ^ N * Real.sqrt u)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (((2 * N : ℕ) : ℝ) + 1) ^ (2 * N + 1) / Real.sqrt u := by
        have huN_ne : u ^ N ≠ 0 := (pow_pos hu_pos N).ne'
        field_simp [huN_ne, hsq_pos.ne']

private lemma pow_mul_exp_neg_linear_le {c u : ℝ} (hc : 0 < c) (hu : 1 ≤ u) (N : ℕ) :
    u ^ N * Real.exp (-(c * u)) ≤
      ((((N : ℝ) + 1) ^ (N + 1)) / c ^ (N + 1)) / u := by
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
  have hcu_pos : 0 < c * u := mul_pos hc hu_pos
  have hexp := exp_neg_le_pow_div_pow hcu_pos N
  rw [mul_pow, pow_succ u N] at hexp
  calc u ^ N * Real.exp (-(c * u))
      ≤ u ^ N * (((N : ℝ) + 1) ^ (N + 1) / (c ^ (N + 1) * (u ^ N * u))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((((N : ℝ) + 1) ^ (N + 1)) / c ^ (N + 1)) / u := by
        have huN_ne : u ^ N ≠ 0 := (pow_pos hu_pos N).ne'
        have hc_ne : c ^ (N + 1) ≠ 0 := (pow_pos hc (N + 1)).ne'
        field_simp [huN_ne, hc_ne, hu_pos.ne']

private lemma tendsto_const_div_sqrt_of_atTop {β_seq : ℕ → ℝ}
    (hβ_top : Tendsto β_seq atTop atTop) (C : ℝ) :
    Tendsto (fun s : ℕ ↦ C / Real.sqrt (β_seq s)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := (|C| / ε + 1) ^ 2 + 1
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hβ_top.eventually_ge_atTop B)
  refine ⟨S, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hBs : B ≤ β_seq s := hS s hs
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hβ_pos : 0 < β_seq s := lt_of_lt_of_le hB_pos hBs
  have hsq_gt : |C| / ε + 1 < Real.sqrt (β_seq s) := by
    have hlt : (|C| / ε + 1) ^ 2 < β_seq s := by dsimp only [B] at hBs; linarith
    have h1 := Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hsq_pos : 0 < Real.sqrt (β_seq s) := Real.sqrt_pos.mpr hβ_pos
  rw [abs_div, abs_of_pos hsq_pos, div_lt_iff₀ hsq_pos]
  have h1 : |C| < (|C| / ε + 1) * ε := by
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    linarith
  have h2 : (|C| / ε + 1) * ε ≤ Real.sqrt (β_seq s) * ε :=
    mul_le_mul_of_nonneg_right hsq_gt.le hε.le
  linarith

private lemma tendsto_const_div_of_atTop {β_seq : ℕ → ℝ}
    (hβ_top : Tendsto β_seq atTop atTop) (C : ℝ) :
    Tendsto (fun s : ℕ ↦ C / β_seq s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := |C| / ε + 1
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hβ_top.eventually_ge_atTop B)
  refine ⟨S, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hBs : B ≤ β_seq s := hS s hs
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hβ_pos : 0 < β_seq s := lt_of_lt_of_le hB_pos hBs
  rw [abs_div, abs_of_pos hβ_pos, div_lt_iff₀ hβ_pos]
  have h1 : |C| < B * ε := by
    dsimp only [B]
    rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    linarith
  linarith [mul_le_mul_of_nonneg_right hBs hε.le]

/-- **`FOSC1c-1` (`superpoly_tendsto_zero_smallField_truncation_sqrtInv`):**
    Unconditional super-polynomial large-field truncation convergence under the shrinking threshold
    `ε(β) = 1 / √β` (`0` open physics hypotheses): along any `β_seq -> +∞` and any even-torus
    schedule `M_seq s = 2 * n_seq s` growing at most polynomially `M_seq s <= C_M * (β_seq s)^k_M`,
    for **every** polynomial power `p_pow : ℕ` (including `p_pow = 2` for `β^2`-rescaled
    covariances),
    `(β_seq s)^p_pow` times the bad-event probability, 2-point `siteCorr` error, 4-point `siteCorr`
    error, and `smallFieldCondCov2` error all converge to `0`. -/
theorem superpoly_tendsto_zero_smallField_truncation_sqrtInv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β_seq a_seq : ℕ → ℝ)
    (M_seq n_seq : ℕ → ℕ) [∀ s, NeZero (M_seq s)]
    (hM_even : ∀ s : ℕ, M_seq s = 2 * n_seq s)
    {C_M : ℝ} (hCM_pos : 0 < C_M) (k_M : ℕ)
    (hM_poly : ∀ᶠ s : ℕ in atTop, (M_seq s : ℝ) ≤ C_M * (β_seq s) ^ k_M)
    (hβ_top : Tendsto β_seq atTop atTop)
    (p_pow : ℕ) (x₂ : ℕ → SpacetimeN 2) (y₄ : ℕ → SpacetimeN 4)
    (z₀ z₁ : ∀ s : ℕ, Site4D (cube4 (M_seq s))) :
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator
            (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
            (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |siteCorr F.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 2 (x₂ s) -
          smallFieldCondSiteCorr G F (1 / Real.sqrt (β_seq s)) (β_seq s) (M_seq s) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 2 (x₂ s)|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |siteCorr F.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 4 (y₄ s) -
          smallFieldCondSiteCorr G F (1 / Real.sqrt (β_seq s)) (β_seq s) (M_seq s) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 4 (y₄ s)|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
            (fun U ↦ centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                (plaqCubeCellField F.wilsonPlaq) (z₀ s) U *
              centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                (plaqCubeCellField F.wilsonPlaq) (z₁ s) U) -
          smallFieldCondCov2 G F (1 / Real.sqrt (β_seq s)) (β_seq s) (M_seq s)
            (z₀ s) (z₁ s)|)
      atTop (𝓝 0) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  let N_tot : ℕ := p_pow + 4 * k_M + 16 * d ^ 2
  let K_pref : ℝ := 6 * C_M ^ 4 * carrierRateConst d *
    (((2 * N_tot : ℕ) : ℝ) + 1) ^ (2 * N_tot + 1)
  have hmaj : Tendsto (fun s : ℕ ↦ K_pref / Real.sqrt (β_seq s)) atTop (𝓝 0) :=
    tendsto_const_div_sqrt_of_atTop hβ_top K_pref
  have hp_tend : Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator
            (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
            (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      have hp_nn := ymExpect4D_nonneg G hs_cont (β_seq s) (cube4 (M_seq s))
        (F := Set.indicator
          (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
          (fun _ ↦ (1 : ℝ)))
        fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
      have hβ0 : 0 ≤ β_seq s := le_trans zero_le_one hβ1
      exact mul_nonneg (pow_nonneg hβ0 p_pow) hp_nn
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hM_poly] with s hβ1 hMs
      have hβ_pos : 0 < β_seq s := lt_of_lt_of_le one_pos hβ1
      have hsq_pos : 0 < Real.sqrt (β_seq s) := Real.sqrt_pos.mpr hβ_pos
      have htail := ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).2.1
        (hM_even s) hβ1 (1 / Real.sqrt (β_seq s))).1
      have hmul_sq : β_seq s * (1 / Real.sqrt (β_seq s)) = Real.sqrt (β_seq s) := by
        calc β_seq s * (1 / Real.sqrt (β_seq s))
            = (Real.sqrt (β_seq s) * Real.sqrt (β_seq s)) / Real.sqrt (β_seq s) := by
              rw [Real.mul_self_sqrt hβ_pos.le, mul_one_div]
          _ = Real.sqrt (β_seq s) := mul_div_cancel_right₀ _ hsq_pos.ne'
      rw [hmul_sq] at htail
      have hM4 : ((M_seq s : ℝ)) ^ 4 ≤ C_M ^ 4 * (β_seq s) ^ (4 * k_M) := by
        calc ((M_seq s : ℝ)) ^ 4 ≤ (C_M * (β_seq s) ^ k_M) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hMs 4
          _ = C_M ^ 4 * (β_seq s) ^ (4 * k_M) := by
              rw [mul_pow, ← pow_mul, mul_comm k_M 4]
      have hrc_nn : 0 ≤ carrierRateConst d := by unfold carrierRateConst; positivity
      have h1 : (β_seq s) ^ p_pow *
            (6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d *
              (β_seq s) ^ (16 * d ^ 2) * Real.exp (-Real.sqrt (β_seq s))) ≤
          (6 * C_M ^ 4 * carrierRateConst d) *
            ((β_seq s) ^ N_tot * Real.exp (-Real.sqrt (β_seq s))) := by
        have h2 : 6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d ≤
            6 * (C_M ^ 4 * (β_seq s) ^ (4 * k_M)) * carrierRateConst d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM4 (by norm_num)) hrc_nn
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (pow_nonneg hβ_pos.le (16 * d ^ 2))
            (Real.exp_pos (-Real.sqrt (β_seq s))).le)
        have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hβ_pos.le p_pow)
        have hid : (β_seq s) ^ p_pow *
              (6 * (C_M ^ 4 * (β_seq s) ^ (4 * k_M)) * carrierRateConst d *
                ((β_seq s) ^ (16 * d ^ 2) * Real.exp (-Real.sqrt (β_seq s)))) =
            (6 * C_M ^ 4 * carrierRateConst d) *
              ((β_seq s) ^ N_tot * Real.exp (-Real.sqrt (β_seq s))) := by
          dsimp only [N_tot]
          rw [pow_add, pow_add]
          ring
        linarith
      calc (β_seq s) ^ p_pow *
            ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (Set.indicator
                (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
                (fun _ ↦ (1 : ℝ)))
          ≤ (β_seq s) ^ p_pow *
              (6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d *
                (β_seq s) ^ (16 * d ^ 2) * Real.exp (-Real.sqrt (β_seq s))) :=
            mul_le_mul_of_nonneg_left htail (pow_nonneg hβ_pos.le p_pow)
        _ ≤ (6 * C_M ^ 4 * carrierRateConst d) *
              ((β_seq s) ^ N_tot * Real.exp (-Real.sqrt (β_seq s))) := h1
        _ ≤ (6 * C_M ^ 4 * carrierRateConst d) *
              ((((2 * N_tot : ℕ) : ℝ) + 1) ^ (2 * N_tot + 1) / Real.sqrt (β_seq s)) :=
            mul_le_mul_of_nonneg_left (pow_mul_exp_neg_sqrt_le hβ1 N_tot) (by positivity)
        _ = K_pref / Real.sqrt (β_seq s) := by dsimp only [K_pref]; ring
  have hp_half : ∀ᶠ s : ℕ in atTop,
      ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
        (Set.indicator
          (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
          (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 := by
    have hev_lt := (tendsto_order.mp hp_tend).2 (1 / 2) (by norm_num)
    filter_upwards [hβ_top.eventually_ge_atTop 1, hev_lt] with s hβ1 hlt
    have hp_nn := ymExpect4D_nonneg G hs_cont (β_seq s) (cube4 (M_seq s))
      (F := Set.indicator
        (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
        (fun _ ↦ (1 : ℝ)))
      fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hpow1 : (1 : ℝ) ≤ (β_seq s) ^ p_pow := one_le_pow₀ hβ1
    nlinarith [le_mul_of_one_le_left hp_nn hpow1]
  refine ⟨hp_tend, ?_, ?_, ?_⟩
  · have h16 : Tendsto (fun s : ℕ ↦ 16 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator
            (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
            (fun _ ↦ (1 : ℝ))))) atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 16
    refine squeeze_zero' ?_ ?_ h16
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F
        (1 / Real.sqrt (β_seq s)) (β_seq s) (a_seq s) hph).2.2.1 (x₂ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith
  · have h64 : Tendsto (fun s : ℕ ↦ 64 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator
            (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
            (fun _ ↦ (1 : ℝ))))) atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 64
    refine squeeze_zero' ?_ ?_ h64
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F
        (1 / Real.sqrt (β_seq s)) (β_seq s) (a_seq s) hph).2.2.2.1 (y₄ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith
  · have h12 : Tendsto (fun s : ℕ ↦ 12 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator
            (globalPlaqSmallFieldEvent F (1 / Real.sqrt (β_seq s)) (M_seq s))ᶜ
            (fun _ ↦ (1 : ℝ))))) atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 12
    refine squeeze_zero' ?_ ?_ h12
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F
        (1 / Real.sqrt (β_seq s)) (β_seq s) (a_seq s) hph).2.2.2.2 (z₀ s) (z₁ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith

/-- **`FOSC1c-2` (`superpoly_tendsto_zero_smallField_truncation_constEps`):**
    Unconditional super-polynomial large-field truncation convergence under any constant threshold
    `0 < ε₀` (`0` open physics hypotheses): along any `β_seq -> +∞` and any polynomial even-torus
    schedule `M_seq s = 2 * n_seq s <= C_M * (β_seq s)^k_M`, `(β_seq s)^p_pow` times the bad-event
    probability, 2-point `siteCorr`, 4-point `siteCorr`, and `smallFieldCondCov2` truncation errors
    all converge to `0`. -/
theorem superpoly_tendsto_zero_smallField_truncation_constEps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (β_seq a_seq : ℕ → ℝ)
    (M_seq n_seq : ℕ → ℕ) [∀ s, NeZero (M_seq s)]
    (hM_even : ∀ s : ℕ, M_seq s = 2 * n_seq s)
    {C_M : ℝ} (hCM_pos : 0 < C_M) (k_M : ℕ)
    (hM_poly : ∀ᶠ s : ℕ in atTop, (M_seq s : ℝ) ≤ C_M * (β_seq s) ^ k_M)
    (hβ_top : Tendsto β_seq atTop atTop)
    (p_pow : ℕ) (x₂ : ℕ → SpacetimeN 2) (y₄ : ℕ → SpacetimeN 4)
    (z₀ z₁ : ∀ s : ℕ, Site4D (cube4 (M_seq s))) :
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |siteCorr F.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 2 (x₂ s) -
          smallFieldCondSiteCorr G F ε₀ (β_seq s) (M_seq s) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 2 (x₂ s)|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |siteCorr F.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 4 (y₄ s) -
          smallFieldCondSiteCorr G F ε₀ (β_seq s) (M_seq s) (a_seq s)
            (centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (plaqCubeCellField F.wilsonPlaq)) 4 (y₄ s)|)
      atTop (𝓝 0) ∧
    Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        |ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
            (fun U ↦ centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                (plaqCubeCellField F.wilsonPlaq) (z₀ s) U *
              centred F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                (plaqCubeCellField F.wilsonPlaq) (z₁ s) U) -
          smallFieldCondCov2 G F ε₀ (β_seq s) (M_seq s) (z₀ s) (z₁ s)|)
      atTop (𝓝 0) := by
  have hs_cont : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  let N_tot : ℕ := p_pow + 4 * k_M + 16 * d ^ 2
  let K_pref : ℝ := 6 * C_M ^ 4 * carrierRateConst d *
    ((((N_tot : ℝ) + 1) ^ (N_tot + 1)) / ε₀ ^ (N_tot + 1))
  have hmaj : Tendsto (fun s : ℕ ↦ K_pref / β_seq s) atTop (𝓝 0) :=
    tendsto_const_div_of_atTop hβ_top K_pref
  have hp_tend : Tendsto
      (fun s : ℕ ↦ (β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      have hp_nn := ymExpect4D_nonneg G hs_cont (β_seq s) (cube4 (M_seq s))
        (F := Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))
        fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) hp_nn
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hM_poly] with s hβ1 hMs
      have hβ_pos : 0 < β_seq s := lt_of_lt_of_le one_pos hβ1
      have htail := ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F).2.1
        (hM_even s) hβ1 ε₀).1
      rw [mul_comm (β_seq s) ε₀] at htail
      have hM4 : ((M_seq s : ℝ)) ^ 4 ≤ C_M ^ 4 * (β_seq s) ^ (4 * k_M) := by
        calc ((M_seq s : ℝ)) ^ 4 ≤ (C_M * (β_seq s) ^ k_M) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hMs 4
          _ = C_M ^ 4 * (β_seq s) ^ (4 * k_M) := by
              rw [mul_pow, ← pow_mul, mul_comm k_M 4]
      have hrc_nn : 0 ≤ carrierRateConst d := by unfold carrierRateConst; positivity
      have h1 : (β_seq s) ^ p_pow *
            (6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d *
              (β_seq s) ^ (16 * d ^ 2) * Real.exp (-(ε₀ * β_seq s))) ≤
          (6 * C_M ^ 4 * carrierRateConst d) *
            ((β_seq s) ^ N_tot * Real.exp (-(ε₀ * β_seq s))) := by
        have h2 : 6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d ≤
            6 * (C_M ^ 4 * (β_seq s) ^ (4 * k_M)) * carrierRateConst d :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM4 (by norm_num)) hrc_nn
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (pow_nonneg hβ_pos.le (16 * d ^ 2))
            (Real.exp_pos (-(ε₀ * β_seq s))).le)
        have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg hβ_pos.le p_pow)
        have hid : (β_seq s) ^ p_pow *
              (6 * (C_M ^ 4 * (β_seq s) ^ (4 * k_M)) * carrierRateConst d *
                ((β_seq s) ^ (16 * d ^ 2) * Real.exp (-(ε₀ * β_seq s)))) =
            (6 * C_M ^ 4 * carrierRateConst d) *
              ((β_seq s) ^ N_tot * Real.exp (-(ε₀ * β_seq s))) := by
          dsimp only [N_tot]
          rw [pow_add, pow_add]
          ring
        linarith
      calc (β_seq s) ^ p_pow *
            ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
              (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))
          ≤ (β_seq s) ^ p_pow *
              (6 * (M_seq s : ℝ) ^ 4 * carrierRateConst d *
                (β_seq s) ^ (16 * d ^ 2) * Real.exp (-(ε₀ * β_seq s))) :=
            mul_le_mul_of_nonneg_left htail (pow_nonneg hβ_pos.le p_pow)
        _ ≤ (6 * C_M ^ 4 * carrierRateConst d) *
              ((β_seq s) ^ N_tot * Real.exp (-(ε₀ * β_seq s))) := h1
        _ ≤ (6 * C_M ^ 4 * carrierRateConst d) *
              (((((N_tot : ℝ) + 1) ^ (N_tot + 1)) / ε₀ ^ (N_tot + 1)) / β_seq s) :=
            mul_le_mul_of_nonneg_left (pow_mul_exp_neg_linear_le hε₀ hβ1 N_tot) (by positivity)
        _ = K_pref / β_seq s := by dsimp only [K_pref]; ring
  have hp_half : ∀ᶠ s : ℕ in atTop,
      ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
        (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ))) ≤
        1 / 2 := by
    have hev_lt := (tendsto_order.mp hp_tend).2 (1 / 2) (by norm_num)
    filter_upwards [hβ_top.eventually_ge_atTop 1, hev_lt] with s hβ1 hlt
    have hp_nn := ymExpect4D_nonneg G hs_cont (β_seq s) (cube4 (M_seq s))
      (F := Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))
      fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hpow1 : (1 : ℝ) ≤ (β_seq s) ^ p_pow := one_le_pow₀ hβ1
    nlinarith [le_mul_of_one_le_left hp_nn hpow1]
  refine ⟨hp_tend, ?_, ?_, ?_⟩
  · have h16 : Tendsto (fun s : ℕ ↦ 16 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))))
        atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 16
    refine squeeze_zero' ?_ ?_ h16
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F ε₀ (β_seq s) (a_seq s)
        hph).2.2.1 (x₂ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith
  · have h64 : Tendsto (fun s : ℕ ↦ 64 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))))
        atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 64
    refine squeeze_zero' ?_ ?_ h64
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F ε₀ (β_seq s) (a_seq s)
        hph).2.2.2.1 (y₄ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith
  · have h12 : Tendsto (fun s : ℕ ↦ 12 * ((β_seq s) ^ p_pow *
        ymExpect4D G F.wilsonPlaq (β_seq s) (cube4 (M_seq s))
          (Set.indicator (globalPlaqSmallFieldEvent F ε₀ (M_seq s))ᶜ (fun _ ↦ (1 : ℝ)))))
        atTop (𝓝 0) := by
      simpa using hp_tend.const_mul 12
    refine squeeze_zero' ?_ ?_ h12
    · filter_upwards [hβ_top.eventually_ge_atTop 1] with s hβ1
      exact mul_nonneg (pow_nonneg (le_trans zero_le_one hβ1) p_pow) (abs_nonneg _)
    · filter_upwards [hβ_top.eventually_ge_atTop 1, hp_half] with s hβ1 hph
      have hb := (smallField_truncation_siteCorr24_and_cov2_bound F ε₀ (β_seq s) (a_seq s)
        hph).2.2.2.2 (z₀ s) (z₁ s)
      have hm := mul_le_mul_of_nonneg_left hb (pow_nonneg (le_trans zero_le_one hβ1) p_pow)
      linarith

/-!
## Section 2 (`FOSC2`): Fixed-Octave Small-Field Quadratic Maxwell/Laplace Pinch and
`hcoarse_coulomb` Discharge
-/

/-- Fixed-octave torus side `8 * 2^q_uv * M₁` (`(r, m)`-independent, even, `[NeZero]`). -/
def fixedOctaveSide (M₁ q_uv : ℕ) : ℕ :=
  8 * 2 ^ q_uv * M₁

/-- `NeZero` instance for `fixedOctaveSide M₁ q_uv` whenever `[NeZero M₁]`. -/
instance instNeZeroFixedOctaveSide (M₁ : ℕ) [NeZero M₁] (q_uv : ℕ) :
    NeZero (fixedOctaveSide M₁ q_uv) := by
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  unfold fixedOctaveSide
  exact ⟨(by positivity : 0 < 8 * 2 ^ q_uv * M₁).ne'⟩

private lemma siteCorr2_faithfulRescaled_sub_smallField_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (Z ε β a : ℝ) (M : ℕ) [NeZero M]
    (x : SpacetimeN 2) :
    siteCorr F.wilsonPlaq β (cube4 M) a
        (faithfulRescaledCubeField F Z β (cube4 M)) 2 x -
      smallFieldCondSiteCorr G F ε β M a
        (faithfulRescaledCubeField F Z β (cube4 M)) 2 x =
      Z ^ 2 *
        (siteCorr F.wilsonPlaq β (cube4 M) a
            (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 2 x -
          smallFieldCondSiteCorr G F ε β M a
            (centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)) 2 x) := by
  set φ₀ := centred F.wilsonPlaq β (cube4 M) (plaqCubeCellField F.wilsonPlaq)
  set P₀ : (Link4D (cube4 M) → G) → ℝ :=
    fun U ↦ ∏ i : Fin 2, φ₀ (idxSite (cube4 M) (cellIdx a 2 x i)) U
  have hprod : (fun U : Link4D (cube4 M) → G ↦
        ∏ i : Fin 2,
          faithfulRescaledCubeField F Z β (cube4 M)
            (idxSite (cube4 M) (cellIdx a 2 x i)) U) =
      fun U ↦ Z ^ 2 * P₀ U := by
    funext U
    simp only [P₀, Fin.prod_univ_two, faithfulRescaledCubeField, aff, centred, φ₀]
    ring
  unfold siteCorr siteCorrSites smallFieldCondSiteCorr smallFieldCondExpect
  change ymExpect4D G F.wilsonPlaq β (cube4 M)
      (fun U ↦ ∏ i : Fin 2,
        faithfulRescaledCubeField F Z β (cube4 M)
          (idxSite (cube4 M) (cellIdx a 2 x i)) U) -
    ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M)
          (fun U ↦ ∏ i : Fin 2,
            faithfulRescaledCubeField F Z β (cube4 M)
              (idxSite (cube4 M) (cellIdx a 2 x i)) U)) /
      ymExpect4D G F.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun _ ↦ (1 : ℝ))) =
    Z ^ 2 *
      (ymExpect4D G F.wilsonPlaq β (cube4 M) P₀ -
        ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M) P₀) /
          ymExpect4D G F.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun _ ↦ (1 : ℝ))))
  rw [hprod,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G F.wilsonPlaq β (cube4 M) (Z ^ 2) P₀]
  have hind : Set.indicator (globalPlaqSmallFieldEvent F ε M) (fun U ↦ Z ^ 2 * P₀ U) =
      fun U ↦ Z ^ 2 * Set.indicator (globalPlaqSmallFieldEvent F ε M) P₀ U := by
    funext U
    by_cases hU : U ∈ globalPlaqSmallFieldEvent F ε M <;> simp [hU]
  rw [hind,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G F.wilsonPlaq β (cube4 M) (Z ^ 2)]
  ring

/-- **`FOSC2` Unconditional Truncation
    (`fixedOctave_rescaled_smallField_truncation_uniform`):**
    On the `(r, m)`-independent fixed-octave box `cube4 (fixedOctaveSide M₁ q_uv)` along the
    computable moving-octave schedule `s₁(r) = movingOctaveSel ℓ_conf M₁ q_uv r` (`0` open physics
    hypotheses), `r^8 * (log(1 / r))^2` times the rescaled difference between bare `siteCorr` and
    `smallFieldCondSiteCorr` (under `ε = 1 / √(β_sc (s₁(r)))`) tends to `0` **uniformly** in
    `x : SpacetimeN 2` as `r -> 0+`. -/
theorem fixedOctave_rescaled_smallField_truncation_uniform
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (q_uv : ℕ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ) :
    ∀ ε : ℝ, 0 < ε → ∃ r_trunc : ℝ, 0 < r_trunc ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_trunc →
        ymExpect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
            (cube4 (fixedOctaveSide M₁ q_uv))
            (Set.indicator
              (globalPlaqSmallFieldEvent F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (fixedOctaveSide M₁ q_uv))ᶜ
              (fun _ ↦ (1 : ℝ))) ≤ 1 / 2 ∧
        ∀ x : SpacetimeN 2,
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (fixedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x| ≤ ε := by
  intro ε hε
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  set c₁ := faithfulOneLoopSlope F_sc
  set β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
  have h2l := movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos q_uv
    hβc hB_nn hδ_lo hδ_abs
  have hc₁_pos : 0 < c₁ := h2l.1
  obtain ⟨r_rat, hr_rat_pos, hr_rat_spec⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp h2l.2.2.2.2.1 (1 / 2) (by norm_num)
  let N_exp : ℕ := 2 + 16 * d_sc ^ 2
  let M_fix : ℕ := fixedOctaveSide M₁ q_uv
  have hM_even : M_fix = 2 * (4 * 2 ^ q_uv * M₁) := by
    dsimp only [M_fix, fixedOctaveSide]; ring
  let C_tail : ℝ := 6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc *
    (((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1)
  let C_res : ℝ := 16 * F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8 * (2 / c₁) ^ 2
  have hC_tail_pos : 0 < C_tail := by
    dsimp only [C_tail]
    have hM_pos : (0 : ℝ) < (M_fix : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M_fix))
    have hd_pos : (0 : ℝ) < (d_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) F_sc.two_le_dim)
    unfold carrierRateConst
    positivity
  have hC_res_pos : 0 < C_res := by dsimp only [C_res]; positivity
  let B_req : ℝ := max 1 (max ((2 * C_tail + 1) ^ 2) ((C_res * C_tail / ε + 1) ^ 2))
  have hB_req_ge1 : 1 ≤ B_req := le_max_left _ _
  let L_req : ℝ := 2 * B_req / c₁ + 1
  have hL_req_pos : 0 < L_req := by dsimp only [L_req]; positivity
  let r_trunc : ℝ :=
    min (min (movingOctaveRadiusCap ℓ_conf M₁) (r_rat / 2)) (Real.exp (-L_req) / 2)
  have hr_trunc_pos : 0 < r_trunc :=
    lt_min (lt_min (lt_min (by norm_num) (div_pos hℓ (by positivity))) (half_pos hr_rat_pos))
      (half_pos (Real.exp_pos _))
  refine ⟨r_trunc, hr_trunc_pos, fun r hr_pos hr_le ↦ ?_⟩
  have hr_cap : r ≤ movingOctaveRadiusCap ℓ_conf M₁ :=
    le_trans hr_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr_lt_rat : dist r 0 < r_rat := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    have h1 : r ≤ r_rat / 2 := le_trans hr_le (le_trans (min_le_left _ _) (min_le_right _ _))
    linarith
  have hr_lt_exp : r < Real.exp (-L_req) := by
    have h1 : r ≤ Real.exp (-L_req) / 2 := le_trans hr_le (min_le_right _ _)
    linarith [Real.exp_pos (-L_req)]
  have hinv_gt : Real.exp L_req < 1 / r := by
    rw [Real.exp_neg] at hr_lt_exp
    have h1 := one_div_lt_one_div_of_lt hr_pos hr_lt_exp
    conv at h1 => lhs; rw [one_div, inv_inv]
    exact h1
  have hLr_gt : L_req < Real.log (1 / r) := by
    have h := Real.log_lt_log (Real.exp_pos L_req) hinv_gt
    rwa [Real.log_exp] at h
  have hLr_pos : 0 < Real.log (1 / r) := lt_trans hL_req_pos hLr_gt
  set s₁ := movingOctaveSel ℓ_conf M₁ q_uv r
  set a₁ := twoLoopSpacing ℓ_conf M₁ s₁
  set β₁ := β_sc s₁
  have hrat_half : |β₁ / (c₁ * Real.log (1 / r)) - 1| < 1 / 2 := by
    have h := hr_rat_spec hr_pos hr_lt_rat
    rwa [Real.dist_eq] at h
  have hrat_lo : 1 / 2 ≤ β₁ / (c₁ * Real.log (1 / r)) := by
    linarith [(abs_lt.mp hrat_half).1]
  have hcL_pos : 0 < c₁ * Real.log (1 / r) := mul_pos hc₁_pos hLr_pos
  have hβ₁_lo_L : (c₁ / 2) * Real.log (1 / r) ≤ β₁ := by
    have hm := mul_le_mul_of_nonneg_right hrat_lo hcL_pos.le
    rw [div_mul_cancel₀ _ hcL_pos.ne'] at hm
    linarith
  have hβ₁_ge_B : B_req ≤ β₁ := by
    have hm : (c₁ / 2) * L_req < (c₁ / 2) * Real.log (1 / r) :=
      mul_lt_mul_of_pos_left hLr_gt (half_pos hc₁_pos)
    have heq : (c₁ / 2) * L_req = B_req + c₁ / 2 := by
      dsimp only [L_req]; field_simp [hc₁_pos.ne']
    linarith
  have hβ₁_ge1 : 1 ≤ β₁ := le_trans hB_req_ge1 hβ₁_ge_B
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos hβ₁_ge1
  have hsq_pos : 0 < Real.sqrt β₁ := Real.sqrt_pos.mpr hβ₁_pos
  have hLr_le_β : Real.log (1 / r) ≤ (2 / c₁) * β₁ := by
    have hm := mul_le_mul_of_nonneg_left hβ₁_lo_L (by positivity : 0 ≤ 2 / c₁)
    have hid : (2 / c₁) * ((c₁ / 2) * Real.log (1 / r)) = Real.log (1 / r) := by
      field_simp [hc₁_pos.ne']
    rwa [hid] at hm
  have hLr2_le : (Real.log (1 / r)) ^ 2 ≤ (2 / c₁) ^ 2 * β₁ ^ 2 := by
    calc (Real.log (1 / r)) ^ 2 ≤ ((2 / c₁) * β₁) ^ 2 :=
          pow_le_pow_left₀ hLr_pos.le hLr_le_β 2
      _ = (2 / c₁) ^ 2 * β₁ ^ 2 := mul_pow _ _ 2
  have htail := ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F_sc).2.1
    hM_even hβ₁_ge1 (1 / Real.sqrt β₁)).1
  have hmul_sq : β₁ * (1 / Real.sqrt β₁) = Real.sqrt β₁ := by
    calc β₁ * (1 / Real.sqrt β₁)
        = (Real.sqrt β₁ * Real.sqrt β₁) / Real.sqrt β₁ := by
          rw [Real.mul_self_sqrt hβ₁_pos.le, mul_one_div]
      _ = Real.sqrt β₁ := mul_div_cancel_right₀ _ hsq_pos.ne'
  rw [hmul_sq] at htail
  set p_bad := ymExpect4D G_sc F_sc.wilsonPlaq β₁ (cube4 M_fix)
    (Set.indicator (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_fix)ᶜ (fun _ ↦ (1 : ℝ)))
  have hβ2_pbad : β₁ ^ 2 * p_bad ≤ C_tail / Real.sqrt β₁ := by
    have hm := mul_le_mul_of_nonneg_left htail (sq_nonneg β₁)
    have hid : β₁ ^ 2 *
          (6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc *
            β₁ ^ (16 * d_sc ^ 2) * Real.exp (-Real.sqrt β₁)) =
        (6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc) *
          (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := by
      dsimp only [N_exp]
      rw [pow_add]
      ring
    rw [hid] at hm
    have hexp_le := pow_mul_exp_neg_sqrt_le hβ₁_ge1 N_exp
    have hrc_nn : 0 ≤ 6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc := by
      unfold carrierRateConst; positivity
    calc β₁ ^ 2 * p_bad
        ≤ (6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc) *
            (β₁ ^ N_exp * Real.exp (-Real.sqrt β₁)) := hm
      _ ≤ (6 * (M_fix : ℝ) ^ 4 * carrierRateConst d_sc) *
            ((((2 * N_exp : ℕ) : ℝ) + 1) ^ (2 * N_exp + 1) / Real.sqrt β₁) :=
          mul_le_mul_of_nonneg_left hexp_le hrc_nn
      _ = C_tail / Real.sqrt β₁ := by dsimp only [C_tail]; ring
  have hp_bad_half : p_bad ≤ 1 / 2 := by
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    have hp_nn : 0 ≤ p_bad :=
      ymExpect4D_nonneg G_sc hs_cont β₁ (cube4 M_fix)
        (F := Set.indicator
          (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_fix)ᶜ (fun _ ↦ (1 : ℝ)))
        fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have h1_le_β2 : 1 ≤ β₁ ^ 2 := one_le_pow₀ hβ₁_ge1
    have hp_le_β2 : p_bad ≤ β₁ ^ 2 * p_bad := le_mul_of_one_le_left hp_nn h1_le_β2
    have hB_sq1 : (2 * C_tail + 1) ^ 2 ≤ β₁ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₁_ge_B
    have hsq_ge1 : 2 * C_tail + 1 ≤ Real.sqrt β₁ := by
      have h1 := Real.sqrt_le_sqrt hB_sq1
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hdiv_le : C_tail / Real.sqrt β₁ ≤ 1 / 2 := by
      rw [div_le_iff₀ hsq_pos]
      linarith
    linarith
  refine ⟨hp_bad_half, fun x ↦ ?_⟩
  have hw := movingOctaveSel_spacing_and_log_window hℓ hM₁_pos q_uv hr_pos hr_cap
  have ha₁_pos : 0 < a₁ := by
    unfold a₁ twoLoopSpacing dyadicConfBase
    positivity
  have hra_le : r / a₁ ≤ 2 * (2 : ℝ) ^ q_uv := by
    have hlt : r / (2 : ℝ) ^ q_uv < 2 * a₁ := hw.2.2.2.1
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [div_le_iff₀ ha₁_pos]
    linarith
  have hra8_le : (r / a₁) ^ 8 ≤ (2 * (2 : ℝ) ^ q_uv) ^ 8 :=
    pow_le_pow_left₀ (div_nonneg hr_pos.le ha₁_pos.le) hra_le 8
  set Z₁ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) s₁
  have hZ_eq : r ^ 8 * Z₁ ^ 2 = F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8 := by
    dsimp only [Z₁, canonicalCubeScale, a₁]
    rw [div_pow]
    field_simp [hcR_pos.ne', ha₁_pos.ne']
  rw [siteCorr2_faithfulRescaled_sub_smallField_eq F_sc Z₁ (1 / Real.sqrt β₁) β₁ a₁ M_fix x,
    abs_mul, abs_of_nonneg (sq_nonneg Z₁)]
  have hb2 := (smallField_truncation_siteCorr24_and_cov2_bound F_sc
    (1 / Real.sqrt β₁) β₁ a₁ hp_bad_half).2.2.1 x
  have hprod_le :
      r ^ 8 * (Real.log (1 / r)) ^ 2 *
        (Z₁ ^ 2 *
          |siteCorr F_sc.wilsonPlaq β₁ (cube4 M_fix) a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x -
            smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_fix a₁
              (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
              2 x|) ≤
      C_res * (β₁ ^ 2 * p_bad) := by
    have hm1 := mul_le_mul_of_nonneg_left hb2
      (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2)
    have hrew : r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * (16 * p_bad) =
        16 * (r ^ 8 * Z₁ ^ 2) * (Real.log (1 / r)) ^ 2 * p_bad := by ring
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    have hp_nn : 0 ≤ p_bad :=
      ymExpect4D_nonneg G_sc hs_cont β₁ (cube4 M_fix)
        (F := Set.indicator
          (globalPlaqSmallFieldEvent F_sc (1 / Real.sqrt β₁) M_fix)ᶜ (fun _ ↦ (1 : ℝ)))
        fun U ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) U
    have hm2 : 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 ≤
        16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) * ((2 / c₁) ^ 2 * β₁ ^ 2) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hra8_le (by positivity)) (by norm_num))
        hLr2_le (sq_nonneg _) (by positivity)
    have hm3 := mul_le_mul_of_nonneg_right hm2 hp_nn
    calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (Z₁ ^ 2 *
            |siteCorr F_sc.wilsonPlaq β₁ (cube4 M_fix) a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_fix a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x|)
        = r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 *
            |siteCorr F_sc.wilsonPlaq β₁ (cube4 M_fix) a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x -
              smallFieldCondSiteCorr G_sc F_sc (1 / Real.sqrt β₁) β₁ M_fix a₁
                (centred F_sc.wilsonPlaq β₁ (cube4 M_fix) (plaqCubeCellField F_sc.wilsonPlaq))
                2 x| := by ring
      _ ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 * Z₁ ^ 2 * (16 * p_bad) := hm1
      _ = 16 * (F_sc.c_R⁻¹ ^ 2 * (r / a₁) ^ 8) * (Real.log (1 / r)) ^ 2 * p_bad := by
          rw [← hZ_eq]; ring
      _ ≤ 16 * (F_sc.c_R⁻¹ ^ 2 * (2 * (2 : ℝ) ^ q_uv) ^ 8) *
            ((2 / c₁) ^ 2 * β₁ ^ 2) * p_bad := hm3
      _ = C_res * (β₁ ^ 2 * p_bad) := by dsimp only [C_res]; ring
  have hB_sq2 : (C_res * C_tail / ε + 1) ^ 2 ≤ β₁ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₁_ge_B
  have hsq_ge2 : C_res * C_tail / ε + 1 ≤ Real.sqrt β₁ := by
    have h1 := Real.sqrt_le_sqrt hB_sq2
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hfin : C_res * (C_tail / Real.sqrt β₁) ≤ ε := by
    have h1 : C_res * C_tail / Real.sqrt β₁ ≤ ε := by
      rw [div_le_iff₀ hsq_pos]
      have hmul : C_res * C_tail < (C_res * C_tail / ε + 1) * ε := by
        rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
        linarith
      linarith [mul_le_mul_of_nonneg_right hsq_ge2 hε.le]
    calc C_res * (C_tail / Real.sqrt β₁)
        = C_res * C_tail / Real.sqrt β₁ := (mul_div_assoc C_res C_tail (Real.sqrt β₁)).symm
      _ ≤ ε := h1
  exact le_trans hprod_le (le_trans (mul_le_mul_of_nonneg_left hβ2_pbad hC_res_pos.le) hfin)

/-- **`FOSC2a` (`fixedOctave_smallField_laplace_to_bare_coulomb`):**
    Upgrades quadratic Maxwell/Laplace Coulomb asymptotics of `smallFieldCondSiteCorr` on
    `globalPlaqSmallFieldEvent F_sc (1 / √β) (fixedOctaveSide M₁ q_uv)` unconditionally to the
    **full bare Wilson `siteCorr`** on `cube4 (fixedOctaveSide M₁ q_uv)` along
    `s₁(r) = movingOctaveSel ℓ_conf M₁ q_uv r`. -/
theorem fixedOctave_smallField_laplace_to_bare_coulomb
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hsmallField_laplace : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_bare : ℝ), 0 < r_bare ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_bare → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (cube4 (fixedOctaveSide M₁ q_uv))
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε := by
  intro ε hε
  obtain ⟨q_uv, r_sf, hr_sf_pos, hsf⟩ := hsmallField_laplace (ε / 2) (half_pos hε)
  obtain ⟨r_tr, hr_tr_pos, htr⟩ := fixedOctave_rescaled_smallField_truncation_uniform
    F_sc hℓ (M₁ := M₁) q_uv hβc hB_nn hδ_lo hδ_abs (ε / 2) (half_pos hε)
  refine ⟨q_uv, min r_sf r_tr, lt_min hr_sf_pos hr_tr_pos,
    fun r hr_pos hr_le {δ} hδ h4δ x hx0 hx1 ↦ ?_⟩
  have h1 := (htr r hr_pos (le_trans hr_le (min_le_right _ _))).2 x
  have h2 := hsf r hr_pos (le_trans hr_le (min_le_left _ _)) hδ h4δ x hx0 hx1
  set S_bare := siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (cube4 (fixedOctaveSide M₁ q_uv))
    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
        (movingOctaveSel ℓ_conf M₁ q_uv r))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
      (cube4 (fixedOctaveSide M₁ q_uv))) 2 x
  set S_sf := smallFieldCondSiteCorr G_sc F_sc
    (1 / Real.sqrt
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r)))
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (fixedOctaveSide M₁ q_uv)
    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
        (movingOctaveSel ℓ_conf M₁ q_uv r))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
      (cube4 (fixedOctaveSide M₁ q_uv))) 2 x
  set K_coul := (faithfulOneLoopSlope F_sc /
      faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
    cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_bare - S_sf| ≤ ε / 2 at h1
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_sf - K_coul| ≤ ε / 2 at h2
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_bare - K_coul| ≤ ε
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le S_bare S_sf K_coul)
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at htri
  linarith

/-- **`FOSC2b` (`movingOctave_iterCoarse_coulomb_of_smallField_laplace`):**
    Combines `FOSC2a` (`fixedOctave_smallField_laplace_to_bare_coulomb`) with the `(m - s₁)`-step
    RG / IR-localization transfer `hrg_ir` between `iterCoarseSiteCorr` on
    `cube4 (uvCoarseSide M₁ K s₁ m)` and fixed-octave `siteCorr` on
    `cube4 (fixedOctaveSide M₁ q_uv)`, discharging the log-free coarse running-coupling Coulomb
    hypothesis `hcoarse_coulomb` of `MOAF1d`. -/
theorem movingOctave_iterCoarse_coulomb_of_smallField_laplace
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hsmallField_laplace : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε)
    (hrg_ir : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_rg : ℝ, 0 < r_rg ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv))
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 (fixedOctaveSide M₁ q_uv)))
                  2 x| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r₀ : ℝ), 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                (faithfulOneLoopSlope F_sc /
                  faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                  cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                  (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε := by
  intro ε hε
  obtain ⟨q_uv, r_bare, hr_bare_pos, hbare⟩ :=
    fixedOctave_smallField_laplace_to_bare_coulomb F_sc L hℓ hβc hB_nn hδ_lo hδ_abs
      hsmallField_laplace (ε / 2) (half_pos hε)
  obtain ⟨r_rg, hr_rg_pos, hrg⟩ := hrg_ir q_uv (ε / 2) (half_pos hε)
  refine ⟨q_uv, min r_bare r_rg, lt_min hr_bare_pos hr_rg_pos,
    fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
  filter_upwards [hrg r hr_pos (le_trans hr_le (min_le_right _ _)) hδ h4δ] with m hm hsm x hx0 hx1
  have h1 := hm hsm x hx0 hx1
  have h2 := hbare r hr_pos (le_trans hr_le (min_le_left _ _)) hδ h4δ x hx0 hx1
  set I_m := iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
    (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
    (m - movingOctaveSel ℓ_conf M₁ q_uv r)
    (twoLoopSpacing ℓ_conf M₁ m)
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
      (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
        (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m)))) 2 x
  set S_bare := siteCorr F_sc.wilsonPlaq
    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (cube4 (fixedOctaveSide M₁ q_uv))
    (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
    (faithfulRescaledCubeField F_sc
      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
        (movingOctaveSel ℓ_conf M₁ q_uv r))
      (faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r))
      (cube4 (fixedOctaveSide M₁ q_uv))) 2 x
  set K_coul := (faithfulOneLoopSlope F_sc /
      faithfulTwoLoopBetaSchedule F_sc β_cross δβ (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
    cAFCube d_sc F_sc.c_R (simpleLieDim L) / (euclidNorm4 (x 0 - x 1)) ^ 8
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |I_m - S_bare| ≤ ε / 2 at h1
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |S_bare - K_coul| ≤ ε / 2 at h2
  change r ^ 8 * (Real.log (1 / r)) ^ 2 * |I_m - K_coul| ≤ ε
  have htri := mul_le_mul_of_nonneg_left (abs_sub_le I_m S_bare K_coul)
    (by positivity : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2)
  rw [mul_add] at htri
  linarith

/-!
## Section 3 (`FOSC3`): Simultaneous Discharge of `hLat_af`, `hLat_af_sc`, and `hv_floor`
(`MOAF1d` + `UCDC3`)
-/

/-- Reflection-pair off-diagonal Schwartz test of `deepUVAfAlignedBump4D ℓ_conf hℓ s₀`. -/
abbrev deepUVReflPairTest4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) :
    OffDiagSchwartzSubmodule 2 :=
  reflPairOffDiag
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).R
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hR
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).t₀
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).ht₀
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).f
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hf_bdd
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hf_pos

/-- Lattice variance of `plaqCubeCellField F.wilsonPlaq` tested against
    `deepUVAfAlignedBump4D ℓ_conf hℓ s₀`. -/
abbrev deepUVBumpLatVar4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (β : ℝ) (M : ℕ) [NeZero M] (a : ℝ)
    (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) (s₀ : ℕ) : ℝ :=
  latVar F.wilsonPlaq β (cube4 M) a (plaqCubeCellField F.wilsonPlaq)
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).R
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hR
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).t₀
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).ht₀
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).f
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hf_bdd
    (deepUVAfAlignedBump4D ℓ_conf hℓ s₀).hf_pos

/-- **`FOSC3a` (`hLat_af_sc_and_hv_floor_of_movingOctave_coulomb`):**
    Composes `MOAF1d` (`movingOctaveSel_twoPointRadialAF_coupling_weld`), `USAA3c-2`
    (`latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse`), and `UCDC3`
    (`iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2` at `s₁ = 0`) to simultaneously
    establish positive two-loop bare couplings, unshifted `hLat_af`, Hasenfratz-rescaled
    `hLat_af_sc`, and non-degenerate `hv_floor` (`0 < c_uv`, `0 < v₀`) from `hcoarse_coulomb`. -/
theorem hLat_af_sc_and_hv_floor_of_movingOctave_coulomb
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hdim : simpleLieDim L_sc = simpleLieDim L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hcoarse_coulomb : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r₀ : ℝ), 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                (faithfulOneLoopSlope F_sc /
                  faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                  cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                  (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε) :
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) ∧
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D ℓ_conf hℓ s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          deepUVBumpLatVar4D F_sc
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (twoLoopTorusSide M₁ K m)
            (twoLoopSpacing ℓ_conf M₁ m)
            ℓ_conf hℓ s₀)) := by
  have hM₁_pos : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  set β_sc := faithfulTwoLoopBetaSchedule F_sc β_cross δβ
  have hβ_pos : ∀ m : ℕ, 0 < β_sc m :=
    (movingOctaveSel_twoLoopBeta_squeeze_and_tendsto F_sc hℓ hM₁_pos 0
      hβc hB_nn hδ_lo hδ_abs).2.2.1
  obtain ⟨hLat_af, hLat_af_sc⟩ := movingOctaveSel_twoPointRadialAF_coupling_weld
    F_sc L hℓ K aSeq hβc hB_nn hδ_lo hδ_abs
    (fun ε hε ↦ by
      obtain ⟨q_uv, r₀, hr₀_pos, hc⟩ := hcoarse_coulomb ε hε
      refine ⟨q_uv, r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
      filter_upwards [hc r hr_pos hr_le hδ h4δ] with m hm hsm x hx0 hx1
      exact hm hsm x hx0 hx1)
  have hcoarse_0 : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ (_hsm : 0 ≤ m) (x : SpacetimeN 2),
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m) (β_sc m)
              (cube4 (uvCoarseSide M₁ K 0 m)) (m - 0)
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) (β_sc m)
                (scaleBox4D (m - 0) (cube4 (uvCoarseSide M₁ K 0 m)))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀_pos, hlat⟩ := hLat_af ε hε
    refine ⟨r₀, hr₀_pos, fun r hr_pos hr_le {δ} hδ h4δ ↦ ?_⟩
    filter_upwards [hlat r hr_pos hr_le hδ h4δ] with m hm _h0 x hx0 hx1
    have hbox_eq : scaleBox4D (m - 0) (cube4 (uvCoarseSide M₁ K 0 m)) =
        cube4 (twoLoopTorusSide M₁ K m) :=
      (twoLoop_scaleBox4D_and_canonicalCubeScale_transmission L_sc hℓ K (Nat.zero_le m)).1
    have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
    set Nc_m := cube4 (uvCoarseSide M₁ K 0 m)
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
    have hφ_cont : ∀ z : Site4D (scaleBox4D (m - 0) Nc_m),
        Continuous (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - 0) Nc_m) z) :=
      fun z ↦ continuous_const.mul ((continuous_plaqCubeCellField hs_cont z).sub continuous_const)
    have hpush := (latticeSchwinger_and_o4HaarIsoSchwinger_eq_iterCoarse G_sc hs_cont (aSeq m)
      (β_sc m) Nc_m (m - 0) (twoLoopSpacing ℓ_conf M₁ m)
      (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - 0) Nc_m))
      hφ_cont 2 0).1 x
    have hsite_eq : siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))) 2 x =
        siteCorr F_sc.wilsonPlaq (β_sc m) (scaleBox4D (m - 0) Nc_m)
          (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) (scaleBox4D (m - 0) Nc_m)) 2 x := by
      let P : ∀ (N' : Fin 4 → ℕ) [∀ μ, NeZero (N' μ)], ℝ :=
        fun N' _ ↦ siteCorr F_sc.wilsonPlaq (β_sc m) N' (twoLoopSpacing ℓ_conf M₁ m)
          (faithfulRescaledCubeField F_sc Z_m (β_sc m) N') 2 x
      change P (cube4 (twoLoopTorusSide M₁ K m)) = P (scaleBox4D (m - 0) Nc_m)
      have hN : cube4 (twoLoopTorusSide M₁ K m) = scaleBox4D (m - 0) Nc_m := hbox_eq.symm
      congr!
    have hm_x := hm x hx0 hx1
    rw [← hdim, hsite_eq, hpush] at hm_x
    exact hm_x
  have hucdc := iterCoarseSiteCorr_radialAF_implies_hv_floor_and_jw2
    L_sc F_sc hℓ K β_sc aSeq 0 hcoarse_0
  have hc_AF_pos : 0 < cAFCube d_sc F_sc.c_R (simpleLieDim L) := by
    rw [← hdim]; exact hucdc.1
  exact ⟨hβ_pos, hc_AF_pos, hLat_af, hLat_af_sc, hucdc.2.2⟩

/-- **`FOSC3b` (`fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace`):**
    Full `FOSC1` + `FOSC2` + `MOAF1d` + `UCDC3` synthesis: fixed-octave small-field quadratic
    Laplace Coulomb matching `hsmallField_laplace` on `globalPlaqSmallFieldEvent` (`ε = 1 / √β`)
    and `(m - s₁)`-step RG/IR-localization transfer `hrg_ir` simultaneously establish positive
    two-loop bare couplings, unshifted `hLat_af`, Hasenfratz-rescaled `hLat_af_sc`, and
    non-degenerate `hv_floor` (`0 < c_uv`, `0 < v₀`). -/
theorem fosc_master_hLat_af_sc_and_hv_floor_of_smallField_laplace
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (hdim : simpleLieDim L_sc = simpleLieDim L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (aSeq : ℕ → ℕ → ℝ)
    {β_cross : ℝ} (hβc : 2 * faithfulOneLoopSlope F_sc ≤ β_cross)
    {δβ : ℕ → ℝ} {B_δ : ℝ} (hB_nn : 0 ≤ B_δ)
    (hδ_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ m)
    (hδ_abs : ∀ m : ℕ, |δβ m| ≤ B_δ)
    (hsmallField_laplace : ∀ ε : ℝ, 0 < ε → ∃ (q_uv : ℕ) (r_sf : ℝ), 0 < r_sf ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_sf → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |smallFieldCondSiteCorr G_sc F_sc
                (1 / Real.sqrt
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r)))
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r))
                (fixedOctaveSide M₁ q_uv)
                (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv)))
                2 x -
              (faithfulOneLoopSlope F_sc /
                faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                  (movingOctaveSel ℓ_conf M₁ q_uv r)) ^ 2 *
                cAFCube d_sc F_sc.c_R (simpleLieDim L) /
                (euclidNorm4 (x 0 - x 1)) ^ 8| ≤ ε)
    (hrg_ir : ∀ (q_uv : ℕ) (ε : ℝ), 0 < ε → ∃ r_rg : ℝ, 0 < r_rg ∧
      ∀ (r : ℝ), 0 < r → r ≤ r_rg → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ m : ℕ in atTop,
          ∀ (_hsm : movingOctaveSel ℓ_conf M₁ q_uv r ≤ m) (x : SpacetimeN 2),
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |iterCoarseSiteCorr G_sc F_sc.wilsonPlaq (aSeq m)
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                  (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))
                  (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                    (scaleBox4D (m - movingOctaveSel ℓ_conf M₁ q_uv r)
                      (cube4 (uvCoarseSide M₁ K (movingOctaveSel ℓ_conf M₁ q_uv r) m))))
                  2 x -
                siteCorr F_sc.wilsonPlaq
                  (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                    (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (cube4 (fixedOctaveSide M₁ q_uv))
                  (twoLoopSpacing ℓ_conf M₁ (movingOctaveSel ℓ_conf M₁ q_uv r))
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (faithfulTwoLoopBetaSchedule F_sc β_cross δβ
                      (movingOctaveSel ℓ_conf M₁ q_uv r))
                    (cube4 (fixedOctaveSide M₁ q_uv)))
                  2 x| ≤ ε) :
    (∀ m : ℕ, 0 < faithfulTwoLoopBetaSchedule F_sc β_cross δβ m) ∧
    0 < cAFCube d_sc F_sc.c_R (simpleLieDim L) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube d_sc F_sc.c_R (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
    (∃ (s₀ : ℕ) (c_uv v₀ : ℝ),
      0 < c_uv ∧ 0 < v₀ ∧
      (∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        (deepUVReflPairTest4D ℓ_conf hℓ s₀).1 x ≠ 0 →
        c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          siteCorr F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m)
            (centred F_sc.wilsonPlaq
              (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
      (∀ᶠ m : ℕ in atTop,
        v₀ ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m) ^ 2 *
          deepUVBumpLatVar4D F_sc
            (faithfulTwoLoopBetaSchedule F_sc β_cross δβ m)
            (twoLoopTorusSide M₁ K m)
            (twoLoopSpacing ℓ_conf M₁ m)
            ℓ_conf hℓ s₀)) :=
  hLat_af_sc_and_hv_floor_of_movingOctave_coulomb L_sc F_sc L hdim hℓ K aSeq
    hβc hB_nn hδ_lo hδ_abs
    (movingOctave_iterCoarse_coulomb_of_smallField_laplace F_sc L hℓ K aSeq
      hβc hB_nn hδ_lo hδ_abs hsmallField_laplace hrg_ir)

/-!
## Section 4 (`FOSC4`): Unconditional `SUNGroup 2` Verification and Sharpness Countermodels
-/

/-- **`FOSC4a` (`su2_globalPlaqSmallFieldEvent_tail_and_truncation`):**
    Unconditional `ymExpect4D (SUNGroup 2)` (`d = 2`, `16 * d^2 = 64`) exponential large-field
    tail bound on every even 4-torus `cube4 M` (`M = 2 * n`, `1 <= β`) and arbitrary-power
    `1 / √β` super-polynomial 2-point / 4-point `siteCorr` and `smallFieldCondCov2` truncation
    (`0` open physics hypotheses). -/
theorem su2_globalPlaqSmallFieldEvent_tail_and_truncation
    (F₂ : FaithfulGaugeCarrier (SUNGroup 2) 2) :
    (∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β : ℝ}, 1 ≤ β → ∀ ε : ℝ,
      ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
          (Set.indicator (globalPlaqSmallFieldEvent F₂ ε M)ᶜ (fun _ ↦ (1 : ℝ))) ≤
        6 * (M : ℝ) ^ 4 * carrierRateConst 2 * β ^ 64 * Real.exp (-(β * ε))) ∧
    (∀ (β_seq a_seq : ℕ → ℝ) (M_seq n_seq : ℕ → ℕ) [∀ s, NeZero (M_seq s)],
      (∀ s : ℕ, M_seq s = 2 * n_seq s) →
      ∀ {C_M : ℝ}, 0 < C_M → ∀ (k_M : ℕ),
      (∀ᶠ s : ℕ in atTop, (M_seq s : ℝ) ≤ C_M * (β_seq s) ^ k_M) →
      Tendsto β_seq atTop atTop →
      ∀ (p_pow : ℕ) (x₂ : ℕ → SpacetimeN 2) (y₄ : ℕ → SpacetimeN 4)
        (z₀ z₁ : ∀ s : ℕ, Site4D (cube4 (M_seq s))),
        Tendsto
          (fun s : ℕ ↦ (β_seq s) ^ p_pow *
            |siteCorr F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
                (centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                  (plaqCubeCellField F₂.wilsonPlaq)) 2 (x₂ s) -
              smallFieldCondSiteCorr (SUNGroup 2) F₂ (1 / Real.sqrt (β_seq s))
                (β_seq s) (M_seq s) (a_seq s)
                (centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                  (plaqCubeCellField F₂.wilsonPlaq)) 2 (x₂ s)|)
          atTop (𝓝 0) ∧
        Tendsto
          (fun s : ℕ ↦ (β_seq s) ^ p_pow *
            |siteCorr F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s)) (a_seq s)
                (centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                  (plaqCubeCellField F₂.wilsonPlaq)) 4 (y₄ s) -
              smallFieldCondSiteCorr (SUNGroup 2) F₂ (1 / Real.sqrt (β_seq s))
                (β_seq s) (M_seq s) (a_seq s)
                (centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                  (plaqCubeCellField F₂.wilsonPlaq)) 4 (y₄ s)|)
          atTop (𝓝 0) ∧
        Tendsto
          (fun s : ℕ ↦ (β_seq s) ^ p_pow *
            |ymExpect4D (SUNGroup 2) F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                (fun U ↦ centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                    (plaqCubeCellField F₂.wilsonPlaq) (z₀ s) U *
                  centred F₂.wilsonPlaq (β_seq s) (cube4 (M_seq s))
                    (plaqCubeCellField F₂.wilsonPlaq) (z₁ s) U) -
              smallFieldCondCov2 (SUNGroup 2) F₂ (1 / Real.sqrt (β_seq s))
                (β_seq s) (M_seq s) (z₀ s) (z₁ s)|)
          atTop (𝓝 0)) := by
  refine ⟨fun {M n} _ hM {β} hβ ε ↦ ?_,
    fun β_seq a_seq M_seq n_seq _ hM_ev {C_M} hCM k_M hM_poly hβ_top p_pow x₂ y₄ z₀ z₁ ↦ ?_⟩
  · simpa only [show 16 * 2 ^ 2 = 64 by norm_num] using
      ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F₂).2.1 hM hβ ε).1
  · exact (superpoly_tendsto_zero_smallField_truncation_sqrtInv F₂ β_seq a_seq M_seq n_seq
      hM_ev hCM k_M hM_poly hβ_top p_pow x₂ y₄ z₀ z₁).2

/-- **`FOSC4b` (`su2_smallField_empty_nonpos_and_zero_beta_foils`):**
    Unconditional `ymExpect4D (SUNGroup 2)` sharpness countermodels (`0` open hypotheses) refuting
    the relaxed hypotheses in all four forged controls:
    1. For `ε <= 0`, `globalPlaqSmallFieldEvent F₂ ε M = ∅`, `p_good = 0 < 1 / 2`, and `p_bad = 1`
       for all `β : ℝ` (refuting `p_bad <= 1` in `Forged1` and `0 <= ε₀` in `Forged2`),
    2. On `cube4 4` with `sunFaithfulGaugeCarrier 2` at `β = 0, ε = 1`,
       `0 < ymExpect4D (SUNGroup 2) ... (Set.indicator (globalPlaqSmallFieldEvent ... 1 4)ᶜ 1)`
       while `6 * 4^4 * carrierRateConst 2 * 0^64 * exp 0 = 0` (refuting `0 <= β` in `Forged3`),
    3. At `β_cross = 0` and `δβ = fun _ ↦ -faithfulOneLoopSlope F₂`,
       `faithfulTwoLoopBetaSchedule F₂ 0 δβ 0 = -faithfulOneLoopSlope F₂ < 0`
       (refuting `0 <= β_cross` in `Forged4`). -/
theorem su2_smallField_empty_nonpos_and_zero_beta_foils :
    (∀ (F₂ : FaithfulGaugeCarrier (SUNGroup 2) 2) {M : ℕ} [NeZero M] {ε : ℝ},
      ε ≤ 0 → ∀ β : ℝ,
        globalPlaqSmallFieldEvent F₂ ε M = ∅ ∧
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F₂ ε M) (fun _ ↦ (1 : ℝ))) = 0 ∧
        ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
            (Set.indicator (globalPlaqSmallFieldEvent F₂ ε M)ᶜ (fun _ ↦ (1 : ℝ))) = 1) ∧
    (0 < ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq 0 (cube4 4)
        (Set.indicator
          (globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 (by decide)) 1 4)ᶜ
          (fun _ ↦ (1 : ℝ))) ∧
      6 * (4 : ℝ) ^ 4 * carrierRateConst 2 * (0 : ℝ) ^ 64 * Real.exp (-((0 : ℝ) * 1)) = 0) ∧
    (∀ (F₂ : FaithfulGaugeCarrier (SUNGroup 2) 2),
      faithfulTwoLoopBetaSchedule F₂ 0 (fun _ ↦ -faithfulOneLoopSlope F₂) 0 =
        -faithfulOneLoopSlope F₂ ∧
      faithfulTwoLoopBetaSchedule F₂ 0 (fun _ ↦ -faithfulOneLoopSlope F₂) 0 < 0) := by
  refine ⟨fun F₂ {M} _ {ε} hε β ↦ ?_, ⟨?_, by norm_num⟩, fun F₂ ↦ ?_⟩
  · have hs_cont : Continuous F₂.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₂.rep
    have hone : F₂.wilsonPlaq 1 = (2 : ℝ) := CarrierSmallBallRate4D.charPlaq_one_dim F₂.rep
    let p₀ : Plaquette4D (cube4 M) := ((0 : Site4D (cube4 M)), ⟨(0, 1), by decide⟩)
    have hempty : globalPlaqSmallFieldEvent F₂ ε M = ∅ := by
      ext U
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hU
      have hp := hU p₀
      have habs := abs_charPlaq_le_dim (SUNGroup 2) F₂.rep (plaquetteHolonomy4D U p₀)
      have hle : F₂.wilsonPlaq (plaquetteHolonomy4D U p₀) ≤ F₂.wilsonPlaq 1 := by
        rw [hone]; exact (abs_le.mp habs).2
      linarith
    have hgood : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F₂ ε M) (fun _ ↦ (1 : ℝ))) = 0 := by
      rw [hempty, Set.indicator_empty]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2) hs_cont β (cube4 M) 0
    have hbad : ymExpect4D (SUNGroup 2) F₂.wilsonPlaq β (cube4 M)
        (Set.indicator (globalPlaqSmallFieldEvent F₂ ε M)ᶜ (fun _ ↦ (1 : ℝ))) = 1 := by
      rw [hempty, Set.compl_empty, Set.indicator_univ]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const (SUNGroup 2) hs_cont β (cube4 M) 1
    exact ⟨hempty, hgood, hbad⟩
  · set F₀ := sunFaithfulGaugeCarrier 2 (by decide)
    have hs_cont : Continuous F₀.wilsonPlaq := continuous_charPlaq (SUNGroup 2) F₀.rep
    have hone : F₀.wilsonPlaq 1 = 2 := by
      exact_mod_cast CarrierSmallBallRate4D.charPlaq_one_dim F₀.rep
    let z_neg : SUNGroup 2 := sunScalarElem (-1 : ℂ) (by norm_num) (by norm_num)
    have hz_val : F₀.wilsonPlaq z_neg = -2 := by
      change (Matrix.trace ((z_neg.1.1 : Matrix (Fin 2) (Fin 2) ℂ))).re = -2
      rw [sunScalarElem_val]
      simp [Matrix.trace]
    let p₀ : Plaquette4D (cube4 4) := ((0 : Site4D (cube4 4)), ⟨(0, 1), by decide⟩)
    let U_neg : Link4D (cube4 4) → SUNGroup 2 :=
      fun e ↦ if e.2 = 0 ∧ e.1 1 = 0 then z_neg else 1
    have hhol : plaquetteHolonomy4D U_neg p₀ = z_neg := by
      unfold plaquetteHolonomy4D
      dsimp only [p₀, U_neg, shiftSite4D]
      have h00 : ((0 : Fin 4) = 0 ∧ (0 : Site4D (cube4 4)) 1 = 0) := ⟨rfl, rfl⟩
      have h10 : ¬ ((1 : Fin 4) = 0 ∧
          Function.update (0 : Site4D (cube4 4)) 0 ((0 : Site4D (cube4 4)) 0 + 1) 1 = 0) :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 0) h.1
      have h01 : ¬ ((0 : Fin 4) = 0 ∧
          Function.update (0 : Site4D (cube4 4)) 1 ((0 : Site4D (cube4 4)) 1 + 1) 1 = 0) := by
        intro h
        have hup := h.2
        rw [Function.update_self] at hup
        change (0 : ZMod 4) + 1 = 0 at hup
        rw [zero_add] at hup
        exact absurd (congrArg ZMod.val hup) (by decide)
      have h11 : ¬ ((1 : Fin 4) = 0 ∧ (0 : Site4D (cube4 4)) 1 = 0) :=
        fun h ↦ (by decide : (1 : Fin 4) ≠ 0) h.1
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h00)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (h10 hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (h01 hp)),
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (h11 hp))]
      simp
    let O : Set (Link4D (cube4 4) → SUNGroup 2) :=
      {U | 2 < F₀.wilsonPlaq 1 - F₀.wilsonPlaq (plaquetteHolonomy4D U p₀)}
    have hO_open : IsOpen O :=
      isOpen_lt continuous_const
        (continuous_const.sub (hs_cont.comp (continuous_plaquetteHolonomy4D (SUNGroup 2) p₀)))
    have hU_mem : U_neg ∈ O := by
      change 2 < F₀.wilsonPlaq 1 - F₀.wilsonPlaq (plaquetteHolonomy4D U_neg p₀)
      rw [hone, hhol, hz_val]
      norm_num
    have hO_sub : O ⊆ (globalPlaqSmallFieldEvent F₀ 1 4)ᶜ := by
      intro U hUO hUG
      have hlt : F₀.wilsonPlaq 1 - F₀.wilsonPlaq (plaquetteHolonomy4D U p₀) < 1 := hUG p₀
      have hgt : 2 < F₀.wilsonPlaq 1 - F₀.wilsonPlaq (plaquetteHolonomy4D U p₀) := hUO
      linarith
    have : (linkHaar4D (SUNGroup 2) (cube4 4)).IsOpenPosMeasure := by
      unfold linkHaar4D; infer_instance
    have hm_pos : 0 < ((linkHaar4D (SUNGroup 2) (cube4 4)) O).toReal :=
      ENNReal.toReal_pos
        (hO_open.measure_ne_zero (linkHaar4D (SUNGroup 2) (cube4 4)) ⟨U_neg, hU_mem⟩)
        (measure_ne_top (linkHaar4D (SUNGroup 2) (cube4 4)) O)
    let fB : (Link4D (cube4 4) → SUNGroup 2) → ℝ := wilsonBoltzmann4D F₀.wilsonPlaq 0
    have hfB_cont : Continuous fB :=
      continuous_wilsonBoltzmann4D (SUNGroup 2) (N := cube4 4) hs_cont 0
    have hfB_int : Integrable fB (linkHaar4D (SUNGroup 2) (cube4 4)) :=
      hfB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfB_cont.continuousOn
    have hf₀_pos : 0 < fB u₀ := Real.exp_pos _
    have hge_O := setIntegral_mono_on (integrable_const (fB u₀)) hfB_int.integrableOn
      hO_open.measurableSet fun U _ ↦ hu₀ (Set.mem_univ U)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hge_O
    have hint_O : 0 < ∫ U, O.indicator fB U ∂linkHaar4D (SUNGroup 2) (cube4 4) := by
      rw [MeasureTheory.integral_indicator hO_open.measurableSet]
      exact lt_of_lt_of_le (mul_pos hm_pos hf₀_pos) hge_O
    have hEc_meas : MeasurableSet (globalPlaqSmallFieldEvent F₀ 1 4)ᶜ :=
      ((globalPlaqSmallFieldEvent_open_gaugeInv_and_tail_evenBox F₀).1 1 4).2.2.2.1
    have hmono := MeasureTheory.integral_mono
      (hfB_int.indicator hO_open.measurableSet)
      (hfB_int.indicator hEc_meas)
      fun U ↦ by
        by_cases hU : U ∈ O
        · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hO_sub hU)]
        · rw [Set.indicator_of_notMem hU]
          exact Set.indicator_nonneg (fun u _ ↦ (Real.exp_pos _).le) U
    have heq_int : (∫ U, (globalPlaqSmallFieldEvent F₀ 1 4)ᶜ.indicator fB U
          ∂linkHaar4D (SUNGroup 2) (cube4 4)) =
        ∫ U, wilsonBoltzmann4D F₀.wilsonPlaq 0 U *
          (globalPlaqSmallFieldEvent F₀ 1 4)ᶜ.indicator (fun _ ↦ (1 : ℝ)) U
          ∂linkHaar4D (SUNGroup 2) (cube4 4) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      by_cases hU : U ∈ (globalPlaqSmallFieldEvent F₀ 1 4)ᶜ <;> simp [fB, hU]
    rw [heq_int] at hmono
    unfold ymExpect4D
    exact div_pos (lt_of_lt_of_le hint_O hmono)
      (wilsonPartition4D_pos (SUNGroup 2) hs_cont 0 (cube4 4))
  · have hcR : 0 < F₂.c_R := F₂.hc_R_pos
    have hc₁ : 0 < faithfulOneLoopSlope F₂ := by
      unfold faithfulOneLoopSlope; positivity
    have heval : faithfulTwoLoopBetaSchedule F₂ 0 (fun _ ↦ -faithfulOneLoopSlope F₂) 0 =
        -faithfulOneLoopSlope F₂ := by
      unfold faithfulTwoLoopBetaSchedule
      simp
    exact ⟨heval, by linarith⟩

end

end Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
