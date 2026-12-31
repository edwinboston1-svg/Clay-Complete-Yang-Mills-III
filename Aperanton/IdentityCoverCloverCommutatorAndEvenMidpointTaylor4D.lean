/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Single-Origin Clover Schwinger–Dyson Commutator, `k = 0, 2, 4` Symmetric Midpoint Taylor Jet,
# Physical-Distance `torusL1Dist` Cell-Lipschitz Bound, and Small-Field Octave Crown Weld
# (`Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D`)

Advances Wall 3B.1 (`IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D`, `ILWA1`–`ILWA4`)
across four zero-`sorry`, zero-custom-`axiom` theorem families (`ICCE1`–`ICCE4`):

* **`ICCE1` (`linkMulRight`, `linkMulRightDeltaAction`,
  `ymExpect4D_linkMulRight_and_origin_cloverDefect_sd`,
  `curvBilinear_frobInner_and_plaqStress_deficit_bound`,
  `ward_symDiv_of_origin_stencil_moment_bound`):**
  1. Establishes exact right-link Haar measure preservation (`probHaar_mul_right`) and right-link
     Schwinger–Dyson identity for `linkMulRight`, proves exact single-origin vanishing
     `ymExpect4D ... (latWardCloverDefect ... 0) = 0` (`Ψ = 1`) for shift-invariant `φ_0pp`, and
     expands `ymExpect4D ... (latWardCloverDefect ... 0 * Ψ)` against arbitrary continuous `Ψ` into
     `latRenormSymDivStress` plus a local link-shift difference sum;
  2. Proves the exact discrete symmetric-difference Leibniz rule, proves across every continuous
     unitary representation `(R : ContUnitaryRep G d)` (`1 ≤ d`, covering both
     `CompactNonAbelianGaugeCarrier` and all 20 `FaithfulGaugeCarrier` families) the exact unitary
     Frobenius inner-product polarization
     `curvBilinear (charPlaq G R) A B = frobInner (R.ρ A - R.ρ A⁻¹) (R.ρ B - 1)`, and deduces the
     sharp all-configuration plaquette-deficit bounds
     `|curvBilinear (charPlaq G R) A B| ≤ 2 * ((d - charPlaq G R A) + (d - charPlaq G R B))` and
     `|plaqStressTensorField (charPlaq G R) μ ν x U| ≤ 96 * (1 - plaqCubeCellField (charPlaq G R)
     x U)`;
  3. Combines pointwise finite-stencil Clover bounds `|latWardCloverDefect ... 0 U| ≤ M_clov m U`
     with `ILWA1c` to reduce `#26` along `twoLoopBetaSchedule` to `ymExpect4D ((M_clov m)^2) *
     B_spec2 m → 0`.
* **`ICCE2` (`jetSupportLe5`, `evenJetSupport024`,
  `evenJetSupport024_laws_and_sixthOrder_ope_bound`,
  `torusL1Dist`, `gball_cellLip_of_torusL1Dist_physGrad`):**
  1. Constructs the explicit 4D Taylor multi-index sets `jetSupportLe5` (`deg4D α ≤ 5`) and
     `evenJetSupport024` (`deg4D α = 0 ∨ deg4D α = 2 ∨ deg4D α = 4`), proves
     `jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024`, cancels all odd Taylor
     degrees (`k = 1, 3, 5`) identically under `(P(z) + P(-z)) / 2`, and combines with `ILWA3a` so
     Wilson sum matching on `symMidpointPairExpect` is required **solely on `evenJetSupport024`
     (`k = 0, 2, 4`)** (with `ε_par = 0` automatic whenever `φ_a = φ_b`);
  2. Defines the 4D lattice `ℓ¹` graph distance `torusL1Dist`, proves
     `(torusL1Dist M σ_p σ_q : ℝ) * a_sp ≤ 4 * ρ + 4 * a_sp` whenever `euclidNormSq4 (p - q) ≤ ρ^2`
     (`0 < a_sp`, `0 ≤ ρ`), cancels `c_id` identically in `D_u - D_0`, and absorbs the `4 * a_sp /
     |z|^9` floor-rounding jitter automatically into `ε_lip → 0` as `a_sp → 0`.
* **`ICCE3` (`smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound`,
  `uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull`,
  `Layer3BIdentityCoverCloverAndEvenJetKernelHyp`,
  `Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp`,
  `anomalyAndOPEKernel_of_cloverAndEvenJet`,
  `cloverAndEvenJetAtLatticeLimit_imp_anomalyAndOPEKernel`,
  `spanningCutSet_clayComplete4D_of_simplyConnected_cloverAndEvenJet`):**
  1. Combines `SFLC1a`, `SCWO1b` (`R = 1`), and `ICCE1b` to prove an **unconditional,
     `M`-independent `O((log β)^2 / β^2)` second-moment bound** for `(1 - plaqCubeCellField)^2` and
     `(plaqStressTensorField μ ν)^2` across all 20 `FaithfulGaugeCarrier` families and all even tori
     `M = 2 * n` (`2 ≤ β`);
  2. Proves `∀ᶠ m in atTop, 1 ≤ uvAnnulusRadius δ a_m ∧ m ≤ uvAnnulusRadius δ a_m` and combines
     `idcRawField_laws` + `SCWO1a` to **retire `L_weib` and `c_col`** from the kernel bundle (`#13`
     reduced directly to Combes–Thomas collar covariance decay);
  3. Packages `Layer3BIdentityCoverCloverAndEvenJetKernelHyp` / `...AtLatticeLimitHyp` (`0`
     `let`/`letI`/`have`/`haveI` in `Prop` signatures) and welds via `ILWA3e` directly
     to `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`.
* **`ICCE4` (`su2_and_su3_clover_evenJet_and_secondMoment_concrete`):**
  Unconditional `Rule 15.6` verification on `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`).

## Classical attribution (`W = 0`)

Haar right-invariance integration-by-parts (Migdal 1983), unitary trace polarization, discrete
Leibniz rules, and parity-filtered Taylor remainders carry `W = 0`; the Lean 4 formalization and
kernel welds are what is earned.

## What this file does not prove

* Single-origin Clover rounding second-moment × spectator `L²` decay along `twoLoopBetaSchedule`,
  Combes–Thomas collar shell covariance decay on `G_loc m R`, `k = 0, 2, 4` midpoint `O(|z|^6)`
  Taylor + physical-distance `torusL1Dist` Lipschitz bounds on `G_ball`, `hcold_sc`, and
  `hlayer2A_span` remain explicit hypotheses in `ICCE3c`–`ICCE3f`.
* `(UNB)` is not proved. `hoffB` is not proved. `hcold_sc` is not proved.
  `CLAY_STATEMENT_4D` remains `OPEN`, and the four-dimensional continuum Yang–Mills mass gap is not
  proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D

open Aperanton.LatticeStressFieldDiagonalSignChanged4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagGapMesh
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSRealTime Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVCurvedCollarAndLatticeAF4D
open Aperanton.UVCurvedDuhamelCollarAndContinuumAF4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SpanningCutSetMomentCouplingRadii4D
open Aperanton.OffDiagZeroContactSchwingerDyson4D
open Aperanton.MultiChannelBallCondTaylorOPESynthesis4D
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D
open Aperanton.Psychrotes
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.CoarseBallPropagatorSumAndBetaBallWeld4D
open Aperanton.MovingOctaveAsymptoticFreedomAndTreeCumulant4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverBallCondOPETaylorAndWardAnomaly4D
open Aperanton.IdentityCoverPolyTowerWitnessAndCollarVacuumSD4D
open Aperanton.IdentityCoverCollarVacuumAndBallTaylorDischarge4D
open Aperanton.IdentityCoverShellCovWardLimitAndOPEDefectDischarge4D
open Aperanton.IdentityCoverLatticeWardAnomalyAndShortDistDischarge4D

noncomputable section

/-! ## Section 1 (`ICCE1`): Right-Link Haar SD, Unitary Clover Polarization, & Stencil Bound -/

/-- Right-link multiplication on bond `e₀` (`U e₀ ↦ U e₀ * g`, leaving all `e ≠ e₀` fixed). -/
def linkMulRight {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (g : G) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ if e = e₀ then U e * g else U e

/-- Staple action shift `Δ_R S_{β, e₀, g}(U)` under right-link multiplication `linkMulRight`,
    supported solely on the 6 plaquettes of `linkStaplePlaquettes N e₀`. -/
def linkMulRightDeltaAction {G : Type*} [Group G] (s : G → ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ) (e₀ : Link4D N) (g : G) (U : Link4D N → G) : ℝ :=
  β * ∑ p ∈ linkStaplePlaquettes N e₀,
    (s (plaquetteHolonomy4D (linkMulRight e₀ g U) p) - s (plaquetteHolonomy4D U p))

private lemma continuous_linkMulRight_icce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (e₀ : Link4D N) (g : G) :
    Continuous (linkMulRight e₀ g) := by
  refine continuous_pi fun e ↦ ?_
  unfold linkMulRight
  split_ifs
  · exact (continuous_apply e).mul continuous_const
  · exact continuous_apply e

private lemma plaquetteHolonomy4D_linkMulRight_of_not_mem_staple_icce
    {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) (g : G) (U : Link4D N → G)
    {p : Plaquette4D N} (hp : p ∉ linkStaplePlaquettes N e₀) :
    plaquetteHolonomy4D (linkMulRight e₀ g U) p = plaquetteHolonomy4D U p := by
  unfold linkStaplePlaquettes at hp
  rw [Finset.mem_filter] at hp
  have hnot : ¬ ((p.1, p.2.1.1) = e₀ ∨ (shiftSite4D p.1 p.2.1.1, p.2.1.2) = e₀ ∨
      (shiftSite4D p.1 p.2.1.2, p.2.1.1) = e₀ ∨ (p.1, p.2.1.2) = e₀) :=
    fun h ↦ hp ⟨Finset.mem_univ _, h⟩
  have h1 : (p.1, p.2.1.1) ≠ e₀ := fun h ↦ hnot (Or.inl h)
  have h2 : (shiftSite4D p.1 p.2.1.1, p.2.1.2) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inl h))
  have h3 : (shiftSite4D p.1 p.2.1.2, p.2.1.1) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inr (Or.inl h)))
  have h4 : (p.1, p.2.1.2) ≠ e₀ := fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))
  unfold plaquetteHolonomy4D linkMulRight
  simp only [h1, h2, h3, h4, ↓reduceIte]

private lemma wilsonBoltzmann4D_linkMulRight_eq_icce
    {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e₀ : Link4D N) (g : G) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (linkMulRight e₀ g U) =
      wilsonBoltzmann4D s β U * Real.exp (linkMulRightDeltaAction s β e₀ g U) := by
  unfold wilsonBoltzmann4D
  rw [← Real.exp_add]
  congr 1
  have hdiff : wilsonAction4D s β (linkMulRight e₀ g U) - wilsonAction4D s β U =
      linkMulRightDeltaAction s β e₀ g U := by
    unfold wilsonAction4D linkMulRightDeltaAction
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
    rw [plaquetteHolonomy4D_linkMulRight_of_not_mem_staple_icce e₀ g U hp, sub_self]
  linarith

private lemma measurePreserving_linkMulRight_icce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e₀ : Link4D N) (g : G) :
    MeasurePreserving (linkMulRight e₀ g) (linkHaar4D G N) (linkHaar4D G N) := by
  classical
  have hf : ∀ e : Link4D N, MeasurePreserving (fun u : G ↦ if e = e₀ then u * g else u)
      (probHaar G) (probHaar G) := by
    intro e
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte]
      exact ⟨measurable_mul_const g, probHaar_mul_right G g⟩
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
  have h := MeasureTheory.measurePreserving_pi (fun _ : Link4D N ↦ probHaar G)
    (fun _ : Link4D N ↦ probHaar G) hf
  have heq : (fun (a : Link4D N → G) (i : Link4D N) ↦ if i = e₀ then a i * g else a i) =
      linkMulRight e₀ g := by
    funext a i
    unfold linkMulRight
    rfl
  unfold linkHaar4D
  simpa only [heq] using h

private lemma continuous_stress2pp_obs_icce
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux) (N_lat : ℕ → ℕ)
    (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_c : ∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x))
    (P : CurvatureRenormTower4D) (μ ν : Fin 4) (k : ℕ)
    (y : Site4D (cube4 (N_lat k))) :
    Continuous (latticeChannelObs4D C R_aux N_lat φ_0pp P
      (embedTag4D (.stress2pp μ ν)) k y) := by
  unfold latticeChannelObs4D embedTag4D
  refine (continuous_const.mul
    (continuous_plaqStressTensorFieldCov C.continuous_wilsonPlaq μ ν y)).add ?_
  split_ifs
  · exact continuous_const.mul ((continuous_const.mul (hφ_c k y)).sub continuous_const)
  · exact continuous_const

/-- **`ICCE1a` (`ymExpect4D_linkMulRight_and_origin_cloverDefect_sd` — zero open hypotheses):**
    1. **Right-Link Haar Schwinger–Dyson Identity:** For every continuous `s`, `β : ℝ`, `e₀`, `g`,
       and continuous `F`,
       `ymExpect4D G s β N (fun U ↦ F (linkMulRight e₀ g U) * exp(Δ_R S) - F U) = 0`;
    2. **Exact Single-Origin Vanishing (`Ψ = 1`):** Whenever `φ_0pp k` is shift-invariant and
       continuous, `ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (latWardCloverDefect ... 0) = 0`;
    3. **Single-Origin Schwinger–Dyson Pairing (`∀ Ψ`):** Expands
       `ymExpect4D ... (latWardCloverDefect ... 0 * Ψ)` into `latRenormSymDivStress ... 0 * Ψ` plus
       the local link-variation difference sum `∑ α, ymExpect4D ... (K_pre α 0 (linkMul ...) *
       exp(Δ S) * (Ψ (linkMul ...) - Ψ))`. -/
theorem ymExpect4D_linkMulRight_and_origin_cloverDefect_sd
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    (∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}, Continuous s →
      ∀ (β : ℝ) (e₀ : Link4D N) (g : G) {F : (Link4D N → G) → ℝ}, Continuous F →
      ymExpect4D G s β N
        (fun U ↦ F (linkMulRight e₀ g U) *
          Real.exp (linkMulRightDeltaAction s β e₀ g U) - F U) = 0) ∧
    (∀ {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_aux)
      (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
      (φ_0pp : ∀ k : ℕ, Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ),
      (∀ (k : ℕ) (x : Site4D (cube4 (N_lat k))), Continuous (φ_0pp k x)) →
      (∀ (k : ℕ) (x v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
        φ_0pp k (x + v) (shiftConfig v U) = φ_0pp k x U) →
      ∀ (P : CurvatureRenormTower4D) (a β : ℝ) (k : ℕ) (ν : Fin 4)
        {ι : Type} [Fintype ι]
        (e_at : ι → Site4D (cube4 (N_lat k)) → Link4D (cube4 (N_lat k)))
        (g_step : ι → G)
        (K_pre : ι → Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ),
        (∀ (α : ι) (x : Site4D (cube4 (N_lat k))), Continuous (K_pre α x)) →
        ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre 0) = 0 ∧
        ∀ {Ψ : (Link4D (cube4 (N_lat k)) → G) → ℝ}, Continuous Ψ →
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (fun U ↦ latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre 0 U *
              Ψ U) =
            ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
              (fun U ↦ latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν 0 U * Ψ U) +
            ∑ α : ι, ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
              (fun U ↦ K_pre α 0 (linkMul (e_at α 0) (g_step α) U) *
                Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) *
                (Ψ (linkMul (e_at α 0) (g_step α) U) - Ψ U))) := by
  refine ⟨fun {N} _ {s} hs β e₀ g {F} hF ↦ ?_,
    fun {d d_aux} C R_aux N_lat _ φ_0pp hφ_c hφ_sh P a β k ν {ι} _ e_at g_step K_pre hK_c ↦ ?_⟩
  · have hmp := measurePreserving_linkMulRight_icce (G := G) (N := N) e₀ g
    have hΔ_c : Continuous (fun U : Link4D N → G ↦ linkMulRightDeltaAction s β e₀ g U) := by
      unfold linkMulRightDeltaAction
      refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
      exact (hs.comp ((continuous_plaquetteHolonomy4D G p).comp
        (continuous_linkMulRight_icce e₀ g))).sub
        (hs.comp (continuous_plaquetteHolonomy4D G p))
    have hFexp_c : Continuous (fun U : Link4D N → G ↦
        F (linkMulRight e₀ g U) * Real.exp (linkMulRightDeltaAction s β e₀ g U)) :=
      (hF.comp (continuous_linkMulRight_icce e₀ g)).mul (Real.continuous_exp.comp hΔ_c)
    have heq_exp : ymExpect4D G s β N (fun U ↦
        F (linkMulRight e₀ g U) * Real.exp (linkMulRightDeltaAction s β e₀ g U)) =
        ymExpect4D G s β N F := by
      unfold ymExpect4D
      congr 1
      have hcont : Continuous (fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U) :=
        (continuous_wilsonBoltzmann4D G hs β).mul hF
      have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable
        (f := fun U : Link4D N → G ↦ wilsonBoltzmann4D s β U * F U)
        (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      conv_rhs => rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [wilsonBoltzmann4D_linkMulRight_eq_icce s β e₀ g U]
      ring
    rw [Aperanton.Peristrophe.ymExpect4D_sub hs β hFexp_c hF, heq_exp, sub_self]
  · have hs : Continuous C.wilsonPlaq := C.continuous_wilsonPlaq
    have hdiv_c : Continuous (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν 0) := by
      unfold latRenormSymDivStress
      refine continuous_const.mul (continuous_finsetSum _ fun μ _ ↦ ?_)
      exact (continuous_stress2pp_obs_icce C R_aux N_lat φ_0pp hφ_c P μ ν k
        (0 + Pi.single μ 1)).sub
        (continuous_stress2pp_obs_icce C R_aux N_lat φ_0pp hφ_c P μ ν k
          (0 - Pi.single μ 1))
    have hsd_term_c : ∀ α : ι, Continuous (fun U : Link4D (cube4 (N_lat k)) → G ↦
        K_pre α 0 (linkMul (e_at α 0) (g_step α) U) *
          (Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) - 1) +
        (K_pre α 0 (linkMul (e_at α 0) (g_step α) U) - K_pre α 0 U)) := fun α ↦ by
      have hKm := (hK_c α 0).comp (continuous_linkMul_config (e_at α 0) (g_step α))
      have hd_c := continuous_linkMulDeltaAction_config hs β (e_at α 0) (g_step α)
      exact (hKm.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
        (hKm.sub (hK_c α 0))
    have hsd_c : Continuous (localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0) :=
      continuous_finsetSum _ fun α _ ↦ hsd_term_c α
    refine ⟨?_, fun {Ψ} hΨ ↦ ?_⟩
    · have hsh_zero : ∀ (f : Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ),
          (∀ x, Continuous (f x)) →
          (∀ x v U, f (x + v) (shiftConfig v U) = f x U) →
          ∀ (x₁ x₂ : Site4D (cube4 (N_lat k))),
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦ f x₁ U - f x₂ U) = 0 := by
        intro f hf_c hf_sh x₁ x₂
        have heq_f : ∀ z : Site4D (cube4 (N_lat k)),
            ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (f z) =
              ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (f 0) := fun z ↦ by
          have hfn : f z = fun U ↦ f 0 (shiftConfig (-z) U) := by
            funext U
            have h := hf_sh z (-z) U
            rw [add_neg_cancel] at h
            exact h.symm
          rw [hfn, Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) C.wilsonPlaq β (-z) (f 0)]
        rw [Aperanton.Peristrophe.ymExpect4D_sub hs β (hf_c x₁) (hf_c x₂),
          heq_f x₁, heq_f x₂, sub_self]
      have hdiv0 : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν 0) = 0 := by
        unfold latRenormSymDivStress
        change ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (fun U ↦ (2 * a)⁻¹ * ∑ μ : Fin 4,
            (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
                (0 + Pi.single μ 1) U -
              latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
                (0 - Pi.single μ 1) U)) = 0
        have hsum_lin := Aperanton.Peristrophe.ymExpect4D_sum (G := G) hs β
          (N := cube4 (N_lat k)) Finset.univ
          (fun (μ : Fin 4) (U : Link4D (cube4 (N_lat k)) → G) ↦
            latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
              ((0 : Site4D (cube4 (N_lat k))) + Pi.single μ 1) U -
            latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
              ((0 : Site4D (cube4 (N_lat k))) - Pi.single μ 1) U)
          (fun (μ : Fin 4) _ ↦ (continuous_stress2pp_obs_icce C R_aux N_lat φ_0pp hφ_c P μ ν k
            ((0 : Site4D (cube4 (N_lat k))) + Pi.single μ 1)).sub
            (continuous_stress2pp_obs_icce C R_aux N_lat φ_0pp hφ_c P μ ν k
              ((0 : Site4D (cube4 (N_lat k))) - Pi.single μ 1)))
        rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq β
          (cube4 (N_lat k)) (2 * a)⁻¹, hsum_lin]
        have hsum0 : (∑ μ : Fin 4, ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
            (fun U ↦
              latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
                (0 + Pi.single μ 1) U -
              latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k
                (0 - Pi.single μ 1) U)) = 0 := by
          refine Finset.sum_eq_zero fun μ _ ↦
            hsh_zero (latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.stress2pp μ ν)) k)
              (continuous_stress2pp_obs_icce C R_aux N_lat φ_0pp hφ_c P μ ν k) ?_ _ _
          intro x v U
          simp only [latticeChannelObs4D, embedTag4D, Function.Embedding.inl_apply]
          split_ifs
          · rw [plaqStressTensorFieldCov_shift, hφ_sh k x v U]
          · rw [plaqStressTensorFieldCov_shift]
        rw [hsum0, mul_zero]
      have hsd0 : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0) = 0 := by
        unfold localFiniteStepSDOp
        rw [Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ _ (fun α _ ↦ hsd_term_c α)]
        exact Finset.sum_eq_zero fun α _ ↦
          (ymExpect4D_linkMul_schwingerDyson G (N := cube4 (N_lat k)) hs β
            (e_at α 0) (g_step α) (hK_c α 0)).2.1
      unfold latWardCloverDefect
      rw [Aperanton.Peristrophe.ymExpect4D_sub hs β hdiv_c hsd_c, hdiv0, hsd0, sub_zero]
    · have hclov_eq : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          latWardCloverDefect C R_aux N_lat φ_0pp P a β k ν e_at g_step K_pre 0 U * Ψ U) =
          fun U ↦ (latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν 0 U * Ψ U) -
            (localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0 U * Ψ U) := by
        funext U; unfold latWardCloverDefect; ring
      rw [hclov_eq, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 (N_lat k))
        (F := fun U ↦ latRenormSymDivStress C R_aux N_lat φ_0pp P a k ν 0 U * Ψ U)
        (F' := fun U ↦ localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0 U * Ψ U)
        (hdiv_c.mul hΨ) (hsd_c.mul hΨ)]
      have hsd_mul_eq : (fun U : Link4D (cube4 (N_lat k)) → G ↦
          localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0 U * Ψ U) =
          fun U ↦ ∑ α : ι,
            (((K_pre α 0 * Ψ) (linkMul (e_at α 0) (g_step α) U) *
                (Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) - 1) +
              ((K_pre α 0 * Ψ) (linkMul (e_at α 0) (g_step α) U) - (K_pre α 0 * Ψ) U)) -
            (K_pre α 0 (linkMul (e_at α 0) (g_step α) U) *
              Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) *
              (Ψ (linkMul (e_at α 0) (g_step α) U) - Ψ U))) := by
        funext U
        unfold localFiniteStepSDOp
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp only [Pi.mul_apply]
        ring
      let T₁ : ι → (Link4D (cube4 (N_lat k)) → G) → ℝ := fun α U ↦
        (K_pre α 0 * Ψ) (linkMul (e_at α 0) (g_step α) U) *
          (Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) - 1) +
        ((K_pre α 0 * Ψ) (linkMul (e_at α 0) (g_step α) U) - (K_pre α 0 * Ψ) U)
      let T₂ : ι → (Link4D (cube4 (N_lat k)) → G) → ℝ := fun α U ↦
        K_pre α 0 (linkMul (e_at α 0) (g_step α) U) *
          Real.exp (linkMulDeltaAction C.wilsonPlaq β (e_at α 0) (g_step α) U) *
          (Ψ (linkMul (e_at α 0) (g_step α) U) - Ψ U)
      have hT₁_c : ∀ α : ι, Continuous (T₁ α) := fun α ↦ by
        have hKP : Continuous (K_pre α 0 * Ψ) := (hK_c α 0).mul hΨ
        have hKPm := hKP.comp (continuous_linkMul_config (e_at α 0) (g_step α))
        have hd_c := continuous_linkMulDeltaAction_config hs β (e_at α 0) (g_step α)
        exact (hKPm.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
          (hKPm.sub hKP)
      have hT₂_c : ∀ α : ι, Continuous (T₂ α) := fun α ↦ by
        have hKm := (hK_c α 0).comp (continuous_linkMul_config (e_at α 0) (g_step α))
        have hΨm := hΨ.comp (continuous_linkMul_config (e_at α 0) (g_step α))
        have hd_c := continuous_linkMulDeltaAction_config hs β (e_at α 0) (g_step α)
        exact (hKm.mul (Real.continuous_exp.comp hd_c)).mul (hΨm.sub hΨ)
      have hT₁_zero : ∀ α : ι,
          ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (T₁ α) = 0 := fun α ↦
        (ymExpect4D_linkMul_schwingerDyson G (N := cube4 (N_lat k)) hs β
          (e_at α 0) (g_step α) ((hK_c α 0).mul hΨ)).2.1
      have hsd_eval : ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k))
          (fun U ↦ localFiniteStepSDOp C.wilsonPlaq β e_at g_step K_pre 0 U * Ψ U) =
          - ∑ α : ι, ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (T₂ α) := by
        rw [hsd_mul_eq, Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
          (fun α U ↦ T₁ α U - T₂ α U) (fun α _ ↦ (hT₁_c α).sub (hT₂_c α))]
        have hterm : ∀ α : ι,
            ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (fun U ↦ T₁ α U - T₂ α U) =
              - ymExpect4D G C.wilsonPlaq β (cube4 (N_lat k)) (T₂ α) := fun α ↦ by
          rw [Aperanton.Peristrophe.ymExpect4D_sub hs β (hT₁_c α) (hT₂_c α), hT₁_zero α, zero_sub]
        simp_rw [hterm, Finset.sum_neg_distrib]
      rw [hsd_eval]
      dsimp only [T₂]
      ring

/-- **`ICCE1b` (`curvBilinear_frobInner_and_plaqStress_deficit_bound` — zero open hypotheses):**
    1. **Discrete Symmetric-Difference Leibniz Rule (`W = 0`):**
       `A(x + e_μ) B(x + e_μ) - A(x - e_μ) B(x - e_μ) =
         (A(x + e_μ) - A(x - e_μ)) * ((B(x + e_μ) + B(x - e_μ)) / 2) +
         ((A(x + e_μ) + A(x - e_μ)) / 2) * (B(x + e_μ) - B(x - e_μ))`;
    2. **Exact Unitary Frobenius Inner-Product Polarization:** For every `R : ContUnitaryRep G d`
       and all `A, B : G`,
       `curvBilinear (charPlaq G R) A B = frobInner (R.ρ A - R.ρ A⁻¹) (R.ρ B - 1)`;
    3. **Sharp Bilinear Plaquette-Deficit Bound:**
       `|curvBilinear (charPlaq G R) A B| ≤
         2 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B))`;
    4. **Global Stress-Tensor Plaquette-Deficit Bound (`1 ≤ d`):** For all `μ, ν : Fin 4`, sites
       `x`, and configurations `U`,
       `|plaqStressTensorField (charPlaq G R) μ ν x U| ≤
         96 * (1 - plaqCubeCellField (charPlaq G R) x U)`. -/
theorem curvBilinear_frobInner_and_plaqStress_deficit_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) :
    (∀ {N : Fin 4 → ℕ} (A_f B_f : Site4D N → ℝ) (x : Site4D N) (μ : Fin 4),
      A_f (x + Pi.single μ 1) * B_f (x + Pi.single μ 1) -
          A_f (x - Pi.single μ 1) * B_f (x - Pi.single μ 1) =
        (A_f (x + Pi.single μ 1) - A_f (x - Pi.single μ 1)) *
            ((B_f (x + Pi.single μ 1) + B_f (x - Pi.single μ 1)) / 2) +
          ((A_f (x + Pi.single μ 1) + A_f (x - Pi.single μ 1)) / 2) *
            (B_f (x + Pi.single μ 1) - B_f (x - Pi.single μ 1))) ∧
    (∀ A B : G,
      curvBilinear (charPlaq G R) A B = frobInner (R.ρ A - R.ρ A⁻¹) (R.ρ B - 1)) ∧
    (∀ A B : G,
      |curvBilinear (charPlaq G R) A B| ≤
        2 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B))) ∧
    (1 ≤ d → ∀ {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G),
      |plaqStressTensorField (charPlaq G R) μ ν x U| ≤
        96 * (1 - plaqCubeCellField (charPlaq G R) x U)) := by
  have hs_one : charPlaq G R 1 = (d : ℝ) := charPlaq_one_dim R
  have hs_conj : ∀ h u : G, charPlaq G R (h * u * h⁻¹) = charPlaq G R u := charPlaq_conj G R
  have hs_inv : ∀ u : G, charPlaq G R u⁻¹ = charPlaq G R u := charPlaq_inv G R
  have hdef_sq : ∀ g : G,
      (d : ℝ) - charPlaq G R g = (1 / 2 : ℝ) * frobNorm (R.ρ g - 1) ^ 2 := fun g ↦ by
    have hud := unitaryDefect_eq_half_frobNorm_sub_sq (repToUnitaryHom R g)
    rw [frobNorm_sub_rev] at hud
    exact hud
  have hdef_nn : ∀ g : G, 0 ≤ (d : ℝ) - charPlaq G R g := fun g ↦ by
    rw [hdef_sq g]; positivity
  have hpol : ∀ A B : G,
      curvBilinear (charPlaq G R) A B = frobInner (R.ρ A - R.ρ A⁻¹) (R.ρ B - 1) := by
    intro A B
    unfold frobInner curvBilinear charPlaq
    have hct_A : (R.ρ A)ᴴ = R.ρ A⁻¹ := (R.ρ_inv A).symm
    have hct_Ai : (R.ρ A⁻¹)ᴴ = R.ρ A := by rw [← hct_A, Matrix.conjTranspose_conjTranspose]
    have hmat : (R.ρ A - R.ρ A⁻¹)ᴴ * (R.ρ B - 1) =
        R.ρ (A⁻¹ * B) - R.ρ (A * B) - R.ρ A⁻¹ + R.ρ A := by
      rw [Matrix.conjTranspose_sub, hct_A, hct_Ai, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.mul_one, Matrix.mul_one, ← R.ρ_mul, ← R.ρ_mul]
      abel
    rw [hmat, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Complex.add_re, Complex.sub_re, Complex.sub_re]
    have hinv_A : (Matrix.trace (R.ρ A⁻¹)).re = (Matrix.trace (R.ρ A)).re := hs_inv A
    have hch1 : (R.char (A⁻¹ * B)).re = (Matrix.trace (R.ρ (A⁻¹ * B))).re := rfl
    have hch2 : (R.char (A * B)).re = (Matrix.trace (R.ρ (A * B))).re := rfl
    linarith
  have hbilin_le : ∀ A B : G,
      |curvBilinear (charPlaq G R) A B| ≤
        2 * (((d : ℝ) - charPlaq G R A) + ((d : ℝ) - charPlaq G R B)) := by
    intro A B
    rw [hpol A B]
    have hcs := abs_frobInner_le_frobNorm_mul (R.ρ A - R.ρ A⁻¹) (R.ρ B - 1)
    have hdiff_A : R.ρ A - R.ρ A⁻¹ = (R.ρ A - 1) - (R.ρ A⁻¹ - 1) := by abel
    have hn_Ai : frobNorm (R.ρ A⁻¹ - 1) = frobNorm (R.ρ A - 1) := by
      have hu := frobNorm_unitary_mul_left (repToUnitaryHom R A) (R.ρ A⁻¹ - 1)
      have hmul : (repToUnitaryHom R A).1 * (R.ρ A⁻¹ - 1) = 1 - R.ρ A := by
        change R.ρ A * (R.ρ A⁻¹ - 1) = 1 - R.ρ A
        rw [Matrix.mul_sub, Matrix.mul_one, ← R.ρ_mul, mul_inv_cancel, R.ρ_one]
      rw [← hu, hmul, frobNorm_sub_rev]
    have hn_A2 : frobNorm (R.ρ A - R.ρ A⁻¹) ≤ 2 * frobNorm (R.ρ A - 1) := by
      rw [hdiff_A]
      linarith [frobNorm_sub_le (R.ρ A - 1) (R.ρ A⁻¹ - 1), hn_Ai]
    have hprod : frobNorm (R.ρ A - R.ρ A⁻¹) * frobNorm (R.ρ B - 1) ≤
        frobNorm (R.ρ A - 1) ^ 2 + frobNorm (R.ρ B - 1) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hn_A2 (frobNorm_nonneg (R.ρ B - 1))
      have hsq_nn : 0 ≤ (frobNorm (R.ρ A - 1) - frobNorm (R.ρ B - 1)) ^ 2 := sq_nonneg _
      nlinarith
    rw [hdef_sq A, hdef_sq B]
    linarith
  refine ⟨fun A_f B_f x μ ↦ by ring, hpol, hbilin_le, fun hd {N} μ ν x U ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  set D_cell : ℝ := 1 - plaqCubeCellField (charPlaq G R) x U
  let δ_pl : Fin 4 → Fin 4 → ℝ := fun α β ↦
    if α = β then 0 else 1 - cubePlanePlaqAvg (charPlaq G R) x U α β
  have hcard16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hsum_eps : ∀ α β : Fin 4,
      ∑ ε : Fin 4 → Bool, ((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε α β)) =
        16 * (d : ℝ) * δ_pl α β := fun α β ↦ by
    dsimp only [δ_pl]
    by_cases hab : α = β
    · subst hab
      simp only [↓reduceIte, orientedCornerPlaq_self, hs_one, sub_self, Finset.sum_const_zero,
        mul_zero]
    · simp only [hab, ↓reduceIte]
      unfold cubePlanePlaqAvg
      simp only [hab, ↓reduceIte, hs_one]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard16, nsmul_eq_mul]
      field_simp [hd_pos.ne']
      ring
  have hδ_nn : ∀ α β : Fin 4, 0 ≤ δ_pl α β := fun α β ↦ by
    have hnn : 0 ≤ ∑ ε : Fin 4 → Bool,
        ((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε α β)) :=
      Finset.sum_nonneg fun ε _ ↦ hdef_nn _
    rw [hsum_eps α β] at hnn
    exact nonneg_of_mul_nonneg_right hnn (by positivity)
  have hcp_rew : ∀ α β : Fin 4,
      cubePlanePlaqAvg (charPlaq G R) x U α β =
        (if α = β then (0 : ℝ) else 1) - δ_pl α β := fun α β ↦ by
    dsimp only [δ_pl]
    by_cases hab : α = β
    · subst hab; unfold cubePlanePlaqAvg; simp
    · simp only [hab, ↓reduceIte]; ring
  have hsum12_one : (∑ α : Fin 4, ∑ β : Fin 4, (if α = β then (0 : ℝ) else 1)) = 12 := by
    simp [Fin.sum_univ_four]; norm_num
  have hsum_δ12 : (∑ α : Fin 4, ∑ β : Fin 4, δ_pl α β) = 12 * D_cell := by
    have h12 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField (charPlaq G R) hs_conj hs_inv x U
    simp_rw [hcp_rew, Finset.sum_sub_distrib] at h12
    rw [hsum12_one] at h12
    dsimp only [D_cell]
    linarith
  have hD_nn : 0 ≤ D_cell := by
    have hnn : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4, δ_pl α β :=
      Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ hδ_nn α β
    rw [hsum_δ12] at hnn
    linarith
  have hrow_le12 : ∀ γ : Fin 4, ∑ α : Fin 4, δ_pl γ α ≤ 12 * D_cell := fun γ ↦ by
    rw [← hsum_δ12]
    exact Finset.single_le_sum
      (f := fun β : Fin 4 ↦ ∑ α : Fin 4, δ_pl β α)
      (fun β _ ↦ Finset.sum_nonneg fun α _ ↦ hδ_nn β α)
      (Finset.mem_univ γ)
  by_cases hμν : μ = ν
  · subst hμν
    have hflat0 : (∑ α : Fin 4, (if μ = α then (0 : ℝ) else 1)) -
        (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, (if α = β then (0 : ℝ) else 1) = 0 := by
      fin_cases μ <;> simp [Fin.sum_univ_four] <;> norm_num
    have hst_eq : plaqStressTensorField (charPlaq G R) μ μ x U =
        3 * D_cell - ∑ α : Fin 4, δ_pl μ α := by
      unfold plaqStressTensorField
      simp only [↓reduceIte, hcp_rew]
      simp_rw [Finset.sum_sub_distrib]
      rw [hsum_δ12]
      linarith [hflat0]
    have hB_nn : 0 ≤ ∑ α : Fin 4, δ_pl μ α := Finset.sum_nonneg fun α _ ↦ hδ_nn μ α
    have hB_hi := hrow_le12 μ
    rw [hst_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · unfold plaqStressTensorField
    simp only [hμν, ↓reduceIte, hs_one]
    have hpos64 : (0 : ℝ) < 64 * (d : ℝ) := by positivity
    rw [abs_div, abs_of_pos hpos64, div_le_iff₀ hpos64]
    calc |∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            curvBilinear (charPlaq G R) (orientedCornerPlaq U x ε μ α)
              (orientedCornerPlaq U x ε ν α)|
        ≤ ∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            |curvBilinear (charPlaq G R) (orientedCornerPlaq U x ε μ α)
              (orientedCornerPlaq U x ε ν α)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun ε _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
            2 * (((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε μ α)) +
              ((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε ν α))) :=
          Finset.sum_le_sum fun ε _ ↦ Finset.sum_le_sum fun α _ ↦
            hbilin_le (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)
      _ = 32 * (d : ℝ) * ((∑ α : Fin 4, δ_pl μ α) + ∑ α : Fin 4, δ_pl ν α) := by
          rw [Finset.sum_comm]
          have hinner : ∀ α : Fin 4,
              (∑ ε : Fin 4 → Bool,
                2 * (((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε μ α)) +
                  ((d : ℝ) - charPlaq G R (orientedCornerPlaq U x ε ν α)))) =
                32 * (d : ℝ) * (δ_pl μ α + δ_pl ν α) := fun α ↦ by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_eps μ α, hsum_eps ν α]
            ring
          simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 96 * D_cell * (64 * (d : ℝ)) := by
          have h1 := hrow_le12 μ
          have h2 := hrow_le12 ν
          nlinarith

/-- **`ICCE1c` (`ward_symDiv_of_origin_stencil_moment_bound`):**
    Combines pointwise finite-stencil Clover bounds `|latWardCloverDefect ... 0 U| ≤ M_clov m U`
    with `ILWA1c` (`ward_symDiv_of_cloverDefect_origin_L2`) to discharge `#26` along
    `twoLoopBetaSchedule` from `ymExpect4D ((M_clov m)^2) * B_spec2 m → 0`. -/
theorem ward_symDiv_of_origin_stencil_moment_bound
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (P_ctr : CurvatureRenormTower4D)
    (hstencil : ∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
        (M_clov : ∀ m : ℕ, (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) x U) ∧
        (∀ m : ℕ, Continuous (M_clov m)) ∧
        (∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          |latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) 0 U| ≤ M_clov m U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (M_clov m U) ^ 2) * B_spec2 m)
              atTop (𝓝 0)) :
    ∀ (ν_dir : Fin 4) (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
      (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
              (twoLoopSpacing ℓ_conf M₁ m) m ν_dir)) G_s.1)
        atTop (𝓝 0) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have hφ_c : ∀ (j : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K j))),
      Continuous (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K j z) :=
    fun j z ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ z).1
  refine ward_symDiv_of_cloverDefect_origin_L2 L F_faith hℓ M₁ β_cross δβ K hK_top P_ctr
    fun ν_dir ↦ ?_
  obtain ⟨r_sd, k_terms, e_at, g_step, K_pre, M_clov,
    he_near, hsh_clov, hM_cont, hM_dom, hspec_all⟩ := hstencil ν_dir
  refine ⟨r_sd, k_terms, e_at, g_step, K_pre, he_near, hsh_clov, fun r_ord ξ₀ i₀ G_s ↦ ?_⟩
  obtain ⟨B_spec2, hB_nn, hspec_bd, hstencil_zero⟩ := hspec_all r_ord ξ₀ i₀ G_s
  refine ⟨B_spec2, hB_nn, hspec_bd, squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_) hstencil_zero⟩
  · exact mul_nonneg
      (WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs _ _ (fun _ ↦ sq_nonneg _))
      (hB_nn m)
  · refine mul_le_mul_of_nonneg_right ?_ (hB_nn m)
    have hc0 : Continuous (latWardCloverDefect L.carrier F_faith.rep
        (twoLoopTorusSide M₁ K) (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K) P_ctr
        (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
        m ν_dir (e_at m) (g_step m) (K_pre m) 0) := by
      unfold latWardCloverDefect latRenormSymDivStress localFiniteStepSDOp
      refine (continuous_const.mul (continuous_finsetSum _ fun μ _ ↦
        (continuous_stress2pp_obs_icce L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          _ hφ_c P_ctr μ ν_dir m _).sub
        (continuous_stress2pp_obs_icce L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          _ hφ_c P_ctr μ ν_dir m _))).sub
        (continuous_finsetSum _ fun α _ ↦ ?_)
      have hKm := (he_near m α 0).2.comp
        (continuous_linkMul_config (e_at m α 0) (g_step m α))
      have hd_c := continuous_linkMulDeltaAction_config hs
        (twoLoopBetaSchedule G L β_cross δβ m) (e_at m α 0) (g_step m α)
      exact (hKm.mul ((Real.continuous_exp.comp hd_c).sub continuous_const)).add
        (hKm.sub (he_near m α 0).2)
    refine WilsonTimeSymmetries4D.ymExpect4D_mono G hs _ _ (hc0.pow 2) ((hM_cont m).pow 2)
      fun U ↦ ?_
    have hd := hM_dom m U
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rwa [sq_abs] at hsq

/-! ## Section 2 (`ICCE2`): `k = 0, 2, 4` Even Midpoint Jet & `torusL1Dist` Cell-Lipschitz Bound -/

/-- Canonical finite support of all 4D multi-indices `α : Fin 4 → ℕ` of total degree `deg4D α ≤ 5`.
-/
def jetSupportLe5 : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range 6).filter fun α ↦ deg4D α ≤ 5

/-- Canonical even-degree (`k = 0, 2, 4`) sub-support of `jetSupportLe5`. -/
def evenJetSupport024 : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range 6).filter
    fun α ↦ deg4D α = 0 ∨ deg4D α = 2 ∨ deg4D α = 4

/-- **`ICCE2a` (`evenJetSupport024_laws_and_sixthOrder_ope_bound` — zero open hypotheses):**
    1. Exact membership `α ∈ jetSupportLe5 ↔ deg4D α ≤ 5`,
       `α ∈ evenJetSupport024 ↔ deg4D α = 0 ∨ deg4D α = 2 ∨ deg4D α = 4`, and exact parity-filter
       equality `jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024`;
    2. Exact odd-degree (`k = 1, 3, 5`) symmetric cancellation:
       `(1 / 2) * (∑_{α ∈ jetSupportLe5} c α z^α + ∑_{α ∈ jetSupportLe5} c α (-z)^α) =
         ∑_{α ∈ evenJetSupport024} c α z^α`;
    3. Combines with `ILWA3a` so any degree-`≤ 5` midpoint Taylor approximation at `±z` requires
       Wilson matching **solely on `evenJetSupport024` (`k = 0, 2, 4`)** (and for diagonal pairs
       `φ_a = φ_b = φ`, `ε_par = 0` holds unconditionally across all off-grid `x₀`). -/
theorem evenJetSupport024_laws_and_sixthOrder_ope_bound :
    (∀ α : Fin 4 → ℕ, α ∈ jetSupportLe5 ↔ deg4D α ≤ 5) ∧
    (∀ α : Fin 4 → ℕ,
      α ∈ evenJetSupport024 ↔ deg4D α = 0 ∨ deg4D α = 2 ∨ deg4D α = 4) ∧
    jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024 ∧
    (∀ (c_jet : (Fin 4 → ℕ) → ℂ) (z : Spacetime4),
      (1 / 2 : ℂ) *
          ((∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)) +
            (∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ))) =
        ∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)) ∧
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (s : G → ℝ) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M]
      (E_ope : OPERemainderExponent4D) (x₀ z u_L u_R : Spacetime4) {a_sp ρ : ℝ},
      0 < euclidNorm4 z → euclidNorm4 z ≤ 1 →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∀ (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
        (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
        (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
        (c_jet : (Fin 4 → ℕ) → ℂ) (W : Link4D (cube4 M) → G)
        (C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip : ℝ),
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W (-z) -
            symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W z‖ ≤ |ε_par| →
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W z -
            ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)‖ ≤
          max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay| →
        ‖symMidpointPairExpect G s β M r_pair x₀ a_sp φ_a φ_b W (-z) -
            ∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ)‖ ≤
          max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay| →
        ‖(∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ)) -
            (c_id + ∑ k : Fin K_ord, c_ope k *
              ((ballCondExpect G s β M r_pair
                (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
                (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))) W : ℝ) : ℂ))‖ ≤
          max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch| →
        ‖mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
            mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
          max 0 C_lip * (ρ / (euclidNorm4 z) ^ 9) + |ε_lip| →
        ‖mcboBallCondOPEDefect G s β M r_pair
            (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
            φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
            φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
            c_id K_ord c_ope φ_ope
            (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W‖ ≤
          (max 0 C_tay + max 0 C_wmatch + max 0 C_lip) *
            (euclidNorm4 z) ^ (E_ope.M K_ord) +
          (|ε_tay| + |ε_par| + |ε_wmatch| + |ε_lip|) := by
  have hcoord_lt6 : ∀ (α : Fin 4 → ℕ), deg4D α ≤ 5 →
      α ∈ Fintype.piFinset fun _ : Fin 4 ↦ Finset.range 6 := by
    intro α hdeg
    rw [Fintype.mem_piFinset]
    intro μ
    rw [Finset.mem_range]
    have hle : α μ ≤ deg4D α :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)
    omega
  have hmem_le5 : ∀ α : Fin 4 → ℕ, α ∈ jetSupportLe5 ↔ deg4D α ≤ 5 := fun α ↦ by
    unfold jetSupportLe5
    rw [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcoord_lt6 α h, h⟩⟩
  have hmem_024 : ∀ α : Fin 4 → ℕ,
      α ∈ evenJetSupport024 ↔ deg4D α = 0 ∨ deg4D α = 2 ∨ deg4D α = 4 := fun α ↦ by
    unfold evenJetSupport024
    rw [Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨hcoord_lt6 α (by omega), h⟩⟩
  have hfilt_eq : jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024 := by
    ext α
    rw [Finset.mem_filter, hmem_le5, hmem_024]
    omega
  have hsym_jet : ∀ (c_jet : (Fin 4 → ℕ) → ℂ) (z : Spacetime4),
      (1 / 2 : ℂ) *
          ((∑ α ∈ jetSupportLe5, c_jet α * (monom4D α z : ℂ)) +
            (∑ α ∈ jetSupportLe5, c_jet α * (monom4D α (-z) : ℂ))) =
        ∑ α ∈ evenJetSupport024, c_jet α * (monom4D α z : ℂ) := by
    intro c_jet z
    rw [← hfilt_eq, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [monom4D_neg α z]
    by_cases hev : deg4D α % 2 = 0
    · obtain ⟨k, hk⟩ := Nat.even_iff.mpr hev
      have hp : (-1 : ℝ) ^ (deg4D α) = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      simp only [hev, ↓reduceIte, hp, one_mul]
      ring
    · have hodd : Odd (deg4D α) := Nat.not_even_iff_odd.mp (by rwa [Nat.even_iff])
      obtain ⟨k, hk⟩ := hodd
      have hp : (-1 : ℝ) ^ (deg4D α) = -1 := by rw [hk, pow_add, pow_mul]; norm_num
      simp only [hev, ↓reduceIte, hp]
      push_cast
      ring
  refine ⟨hmem_le5, hmem_024, hfilt_eq, hsym_jet,
    fun G _ _ _ _ _ _ s β {M r_pair K_ord} _ E_ope x₀ z u_L u_R {a_sp ρ}
      hz_pos hz_le1 hρ_cap φ_a φ_b c_id c_ope φ_ope c_jet W
      C_tay C_wmatch C_lip ε_tay ε_par ε_wmatch ε_lip
      hpar htay_pos htay_neg hwmatch024 hlip ↦ ?_⟩
  refine (symMidpoint_diag_exact_even_and_oddTaylor_ope_bound G s β
    (M := M) (r_pair := r_pair) (K_ord := K_ord)).2 E_ope x₀ z u_L u_R hz_pos hz_le1 hρ_cap
    φ_a φ_b c_id c_ope φ_ope jetSupportLe5 c_jet W C_tay C_wmatch C_lip
    ε_tay ε_par ε_wmatch ε_lip hpar htay_pos htay_neg ?_ hlip
  rwa [hfilt_eq]

/-- Periodic 4-torus `ℓ¹` lattice graph distance `∑_μ torusCoordDist M (x μ) (y μ)`. -/
def torusL1Dist (M : ℕ) (x y : Site4D (cube4 M)) : ℕ :=
  ∑ μ : Fin 4, torusCoordDist M (x μ) (y μ)

private lemma zmod_val_natCast_le_icce {M : ℕ} [NeZero M] (k : ℕ) :
    ((k : ZMod M).val) ≤ k := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ZMod.val_natCast]
    exact Nat.mod_le k (m + 1)

private lemma torusCoordDist_intCast_le_natAbs_icce
    {M : ℕ} [NeZero M] (c₁ c₂ : ℤ) :
    torusCoordDist M (c₁ : ZMod M) (c₂ : ZMod M) ≤ (c₁ - c₂).natAbs := by
  set k : ℕ := (c₁ - c₂).natAbs
  rcases Int.natAbs_eq (c₁ - c₂) with hpos | hneg
  · have hz : (c₁ : ZMod M) - (c₂ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hpos, Int.cast_natCast]
    unfold torusCoordDist
    rw [hz]
    exact (min_le_left _ _).trans (zmod_val_natCast_le_icce k)
  · have hsub : c₂ - c₁ = (k : ℤ) := by omega
    have hz : (c₂ : ZMod M) - (c₁ : ZMod M) = (k : ZMod M) := by
      rw [← Int.cast_sub, hsub, Int.cast_natCast]
    unfold torusCoordDist
    rw [hz]
    exact (min_le_right _ _).trans (zmod_val_natCast_le_icce k)

/-- **`ICCE2b` (`gball_cellLip_of_torusL1Dist_physGrad` — zero open hypotheses):**
    1. **Physical-Distance Floor Discretization Bound:** For every `0 < a_sp`, `0 ≤ ρ`, and
       `p, q : Spacetime4` with `euclidNormSq4 (p - q) ≤ ρ ^ 2`,
       `(torusL1Dist M σ_p σ_q : ℝ) * a_sp ≤ 4 * ρ + 4 * a_sp`;
    2. **Exact `c_id` Cancellation & `ρ / |z|^9` + `a_sp / |z|^9` Cell-Lipschitz Bound:**
       Whenever conditional expectations on `W` vary linearly in physical lattice distance
       `(torusL1Dist M σ₁ σ₂ : ℝ) * a_sp / |z|^9` up to `|δ_L|`, `|δ_R|`, `|δ_op k|`, every
       `(u_L, u_R)` in `ρ`-balls around `x₀ ± (1 / 2) • z` satisfies
       `‖D_u - D_0‖ ≤ 4 * G_tot * (ρ / |z|^9) + (4 * G_tot * (a_sp / |z|^9) + δ_tot)` (whose
       `4 * G_tot * (a_sp / |z|^9)` floor-rounding jump tends to `0` automatically as `a_sp → 0`).
-/
theorem gball_cellLip_of_torusL1Dist_physGrad
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M r_pair K_ord : ℕ} [NeZero M] :
    (∀ {a_sp ρ : ℝ}, 0 < a_sp → 0 ≤ ρ → ∀ {p q : Spacetime4},
      euclidNormSq4 (p - q) ≤ ρ ^ 2 →
      (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊p μ / a_sp⌋))
        (idxSite (cube4 M) (fun μ ↦ ⌊q μ / a_sp⌋)) : ℝ) * a_sp ≤
        4 * ρ + 4 * a_sp) ∧
    ∀ {a_sp ρ : ℝ}, 0 < a_sp → 0 ≤ ρ →
    ∀ {x₀ z u_L u_R : Spacetime4}, 0 < euclidNorm4 z →
      euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
      euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
      ∀ (φ_a φ_b : Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ),
        (∀ x, Continuous (φ_a x)) → (∀ x, Continuous (φ_b x)) →
      ∀ (c_id : ℂ) (c_ope : Fin K_ord → ℂ)
        (φ_ope : Fin K_ord → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
        (W : Link4D (cube4 M) → G)
        (G_L G_R : ℝ) (G_op : Fin K_ord → ℝ)
        (δ_L δ_R : ℝ) (δ_op : Fin K_ord → ℝ),
        |ballCondExpect G s β M r_pair (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          (fun U ↦
            (φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋)) U -
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) U) *
            φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋)) U) W| ≤
          max 0 G_L *
            ((torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) *
              a_sp / (euclidNorm4 z) ^ 9) + |δ_L| →
        |ballCondExpect G s β M r_pair (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
          (fun U ↦
            φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)) U *
            (φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋)) U -
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)) U)) W| ≤
          max 0 G_R *
            ((torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)) : ℝ) *
              a_sp / (euclidNorm4 z) ^ 9) + |δ_R| →
        (∀ k : Fin K_ord,
          ‖c_ope k‖ *
            |ballCondExpect G s β M r_pair (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋))) W -
             ballCondExpect G s β M r_pair (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              (φ_ope k (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))) W| ≤
          max 0 (G_op k) *
            ((torusL1Dist M
              (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋))
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) : ℝ) *
              a_sp / (euclidNorm4 z) ^ 9) + |δ_op k|) →
        ‖mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)) W -
            mcboBallCondOPEDefect G s β M r_pair
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋))
              φ_a (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋))
              φ_b (idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋))
              c_id K_ord c_ope φ_ope
              (idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)) W‖ ≤
          4 * (max 0 G_L + max 0 G_R + ∑ k : Fin K_ord, max 0 (G_op k)) *
            (ρ / (euclidNorm4 z) ^ 9) +
          (4 * (max 0 G_L + max 0 G_R + ∑ k : Fin K_ord, max 0 (G_op k)) *
            (a_sp / (euclidNorm4 z) ^ 9) +
            |δ_L| + |δ_R| + ∑ k : Fin K_ord, |δ_op k|) := by
  have hl1_bd : ∀ {a_sp ρ : ℝ}, 0 < a_sp → 0 ≤ ρ → ∀ {p q : Spacetime4},
      euclidNormSq4 (p - q) ≤ ρ ^ 2 →
      (torusL1Dist M (idxSite (cube4 M) (fun μ ↦ ⌊p μ / a_sp⌋))
        (idxSite (cube4 M) (fun μ ↦ ⌊q μ / a_sp⌋)) : ℝ) * a_sp ≤
        4 * ρ + 4 * a_sp := by
    intro a_sp ρ ha hρ p q hpq
    unfold torusL1Dist
    rw [Nat.cast_sum, Finset.sum_mul]
    have hcoord : ∀ μ : Fin 4,
        (torusCoordDist M (idxSite (cube4 M) (fun ν ↦ ⌊p ν / a_sp⌋) μ)
          (idxSite (cube4 M) (fun ν ↦ ⌊q ν / a_sp⌋) μ) : ℝ) * a_sp ≤ ρ + a_sp := by
      intro μ
      have hsq_μ : (p μ - q μ) ^ 2 ≤ ρ ^ 2 := by
        rw [euclidNormSq4_eq] at hpq
        dsimp only [Pi.sub_apply] at hpq
        fin_cases μ
        · change (p 0 - q 0) ^ 2 ≤ ρ ^ 2
          nlinarith [sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2), sq_nonneg (p 3 - q 3)]
        · change (p 1 - q 1) ^ 2 ≤ ρ ^ 2
          nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 2 - q 2), sq_nonneg (p 3 - q 3)]
        · change (p 2 - q 2) ^ 2 ≤ ρ ^ 2
          nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (p 3 - q 3)]
        · change (p 3 - q 3) ^ 2 ≤ ρ ^ 2
          nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1), sq_nonneg (p 2 - q 2)]
      have habs_μ : |p μ - q μ| ≤ ρ := by
        have h := Real.sqrt_le_sqrt hsq_μ
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hρ] at h
      have hcd_le : torusCoordDist M (idxSite (cube4 M) (fun ν ↦ ⌊p ν / a_sp⌋) μ)
          (idxSite (cube4 M) (fun ν ↦ ⌊q ν / a_sp⌋) μ) ≤
          (⌊p μ / a_sp⌋ - ⌊q μ / a_sp⌋).natAbs :=
        torusCoordDist_intCast_le_natAbs_icce _ _
      set ks : ℕ := (⌊p μ / a_sp⌋ - ⌊q μ / a_sp⌋).natAbs
      have hks_r : (ks : ℝ) = |(⌊p μ / a_sp⌋ : ℝ) - (⌊q μ / a_sp⌋ : ℝ)| := by
        have hz : (ks : ℤ) = |⌊p μ / a_sp⌋ - ⌊q μ / a_sp⌋| :=
          Int.natCast_natAbs (⌊p μ / a_sp⌋ - ⌊q μ / a_sp⌋)
        rw [← Int.cast_natCast ks, hz]
        push_cast
        rfl
      have hp1 := Int.floor_le (p μ / a_sp)
      have hp2 := Int.lt_floor_add_one (p μ / a_sp)
      have hq1 := Int.floor_le (q μ / a_sp)
      have hq2 := Int.lt_floor_add_one (q μ / a_sp)
      have habs_div : |p μ / a_sp - q μ / a_sp| = |p μ - q μ| / a_sp := by
        rw [← sub_div, abs_div, abs_of_pos ha]
      have hks_ub : (ks : ℝ) ≤ ρ / a_sp + 1 := by
        rw [hks_r]
        have hlt : |(⌊p μ / a_sp⌋ : ℝ) - (⌊q μ / a_sp⌋ : ℝ)| < |p μ / a_sp - q μ / a_sp| + 1 :=
          abs_lt.mpr ⟨by linarith [neg_abs_le (p μ / a_sp - q μ / a_sp)],
            by linarith [le_abs_self (p μ / a_sp - q μ / a_sp)]⟩
        have hdiv_le : |p μ - q μ| / a_sp ≤ ρ / a_sp := div_le_div_of_nonneg_right habs_μ ha.le
        linarith
      have hcast_cd : (torusCoordDist M (idxSite (cube4 M) (fun ν ↦ ⌊p ν / a_sp⌋) μ)
          (idxSite (cube4 M) (fun ν ↦ ⌊q ν / a_sp⌋) μ) : ℝ) ≤ (ks : ℝ) := by
        exact_mod_cast hcd_le
      calc (torusCoordDist M (idxSite (cube4 M) (fun ν ↦ ⌊p ν / a_sp⌋) μ)
              (idxSite (cube4 M) (fun ν ↦ ⌊q ν / a_sp⌋) μ) : ℝ) * a_sp
          ≤ (ks : ℝ) * a_sp := mul_le_mul_of_nonneg_right hcast_cd ha.le
        _ ≤ (ρ / a_sp + 1) * a_sp := mul_le_mul_of_nonneg_right hks_ub ha.le
        _ = ρ + a_sp := by rw [add_mul, div_mul_cancel₀ _ ha.ne', one_mul]
    calc ∑ μ : Fin 4, (torusCoordDist M (idxSite (cube4 M) (fun ν ↦ ⌊p ν / a_sp⌋) μ)
            (idxSite (cube4 M) (fun ν ↦ ⌊q ν / a_sp⌋) μ) : ℝ) * a_sp
        ≤ ∑ _μ : Fin 4, (ρ + a_sp) := Finset.sum_le_sum fun μ _ ↦ hcoord μ
      _ = 4 * ρ + 4 * a_sp := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨hl1_bd, fun {a_sp ρ} ha hρ {x₀ z u_L u_R} hz_pos huL huR φ_a φ_b hφa_c hφb_c
    c_id c_ope φ_ope W G_L G_R G_op δ_L δ_R δ_op hbd_L hbd_R hbd_op ↦ ?_⟩
  set σ₀ := idxSite (cube4 M) (fun μ ↦ ⌊x₀ μ / a_sp⌋)
  set σ_uL := idxSite (cube4 M) (fun μ ↦ ⌊u_L μ / a_sp⌋)
  set σ_uR := idxSite (cube4 M) (fun μ ↦ ⌊u_R μ / a_sp⌋)
  set σ_mL := idxSite (cube4 M) (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / a_sp⌋)
  set σ_mR := idxSite (cube4 M) (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / a_sp⌋)
  set σ_base := idxSite (cube4 M) (fun μ ↦ ⌊(u_L - (1 / 2 : ℝ) • z) μ / a_sp⌋)
  have hbase_sq : euclidNormSq4 ((u_L - (1 / 2 : ℝ) • z) - x₀) ≤ ρ ^ 2 := by
    have heq : (u_L - (1 / 2 : ℝ) • z) - x₀ = u_L - (x₀ + (1 / 2 : ℝ) • z) := by abel
    rwa [heq]
  have hz9_pos : 0 < (euclidNorm4 z) ^ 9 := pow_pos hz_pos 9
  have hd_L : (torusL1Dist M σ_uL σ_mL : ℝ) * a_sp / (euclidNorm4 z) ^ 9 ≤
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) := by
    have h := div_le_div_of_nonneg_right (hl1_bd ha hρ huL) hz9_pos.le
    linarith [show (4 * ρ + 4 * a_sp) / (euclidNorm4 z) ^ 9 =
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) by ring]
  have hd_R : (torusL1Dist M σ_uR σ_mR : ℝ) * a_sp / (euclidNorm4 z) ^ 9 ≤
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) := by
    have h := div_le_div_of_nonneg_right (hl1_bd ha hρ huR) hz9_pos.le
    linarith [show (4 * ρ + 4 * a_sp) / (euclidNorm4 z) ^ 9 =
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) by ring]
  have hd_base : (torusL1Dist M σ_base σ₀ : ℝ) * a_sp / (euclidNorm4 z) ^ 9 ≤
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) := by
    have h := div_le_div_of_nonneg_right (hl1_bd ha hρ hbase_sq) hz9_pos.le
    linarith [show (4 * ρ + 4 * a_sp) / (euclidNorm4 z) ^ 9 =
      4 * (ρ / (euclidNorm4 z) ^ 9) + 4 * (a_sp / (euclidNorm4 z) ^ 9) by ring]
  have hpair_split : ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_uL U * φ_b σ_uR U) W -
      ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * φ_b σ_mR U) W =
      ballCondExpect G s β M r_pair σ₀ (fun U ↦ (φ_a σ_uL U - φ_a σ_mL U) * φ_b σ_uR U) W +
      ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * (φ_b σ_uR U - φ_b σ_mR U)) W := by
    unfold ballCondExpect
    have : IsProbabilityMeasure (ballLinkHaar G M r_pair σ₀) := by
      unfold ballLinkHaar; infer_instance
    have hpb_c : Continuous (fun u_in : Subtype (ballLinkPred M r_pair σ₀) → G ↦
        patchBallLinks M r_pair σ₀ u_in W) := by
      refine continuous_pi fun e ↦ ?_
      unfold patchBallLinks
      by_cases he : ballLinkPred M r_pair σ₀ e
      · simp only [he, ↓reduceDIte]
        exact continuous_apply (⟨e, he⟩ : Subtype (ballLinkPred M r_pair σ₀))
      · simp only [he, ↓reduceDIte]
        exact continuous_const
    have hp_c : ∀ x y, Continuous (fun u_in : Subtype (ballLinkPred M r_pair σ₀) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r_pair σ₀ u_in W) *
          (φ_a x (patchBallLinks M r_pair σ₀ u_in W) *
            φ_b y (patchBallLinks M r_pair σ₀ u_in W))) :=
      fun x y ↦ ((continuous_wilsonBoltzmann4D G hs β).comp hpb_c).mul
        (((hφa_c x).comp hpb_c).mul ((hφb_c y).comp hpb_c))
    have hd1_c : Continuous (fun u_in : Subtype (ballLinkPred M r_pair σ₀) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r_pair σ₀ u_in W) *
          ((φ_a σ_uL (patchBallLinks M r_pair σ₀ u_in W) -
            φ_a σ_mL (patchBallLinks M r_pair σ₀ u_in W)) *
            φ_b σ_uR (patchBallLinks M r_pair σ₀ u_in W))) :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hpb_c).mul
        ((((hφa_c σ_uL).sub (hφa_c σ_mL)).comp hpb_c).mul ((hφb_c σ_uR).comp hpb_c))
    have hd2_c : Continuous (fun u_in : Subtype (ballLinkPred M r_pair σ₀) → G ↦
        wilsonBoltzmann4D s β (patchBallLinks M r_pair σ₀ u_in W) *
          (φ_a σ_mL (patchBallLinks M r_pair σ₀ u_in W) *
            (φ_b σ_uR (patchBallLinks M r_pair σ₀ u_in W) -
              φ_b σ_mR (patchBallLinks M r_pair σ₀ u_in W)))) :=
      ((continuous_wilsonBoltzmann4D G hs β).comp hpb_c).mul
        (((hφa_c σ_mL).comp hpb_c).mul (((hφb_c σ_uR).sub (hφb_c σ_mR)).comp hpb_c))
    rw [← sub_div, ← add_div,
      ← integral_sub ((hp_c σ_uL σ_uR).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hp_c σ_mL σ_mR).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
      ← integral_add (hd1_c.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hd2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun u_in ↦ by dsimp only; ring)
  have hdef_diff : mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_uL φ_b σ_uR c_id K_ord c_ope
        φ_ope σ_base W -
      mcboBallCondOPEDefect G s β M r_pair σ₀ φ_a σ_mL φ_b σ_mR c_id K_ord c_ope φ_ope σ₀ W =
      (((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_uL U * φ_b σ_uR U) W -
        ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * φ_b σ_mR U) W : ℝ) : ℂ)) -
      ∑ k : Fin K_ord, c_ope k *
        (((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W -
          ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℝ) : ℂ)) := by
    unfold mcboBallCondOPEDefect
    push_cast
    have hs_sum : ∑ k : Fin K_ord, c_ope k *
          ((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W : ℂ) -
            (ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℂ)) =
        (∑ k : Fin K_ord, c_ope k * (ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W : ℂ)) -
          ∑ k : Fin K_ord, c_ope k * (ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs_sum]
    ring
  rw [hdef_diff]
  have hn_pair : ‖(((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_uL U * φ_b σ_uR U) W -
      ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * φ_b σ_mR U) W : ℝ) : ℂ))‖ ≤
      4 * (max 0 G_L + max 0 G_R) * (ρ / (euclidNorm4 z) ^ 9) +
      4 * (max 0 G_L + max 0 G_R) * (a_sp / (euclidNorm4 z) ^ 9) + |δ_L| + |δ_R| := by
    rw [Complex.norm_real, Real.norm_eq_abs, hpair_split]
    have htr := abs_add_le
      (ballCondExpect G s β M r_pair σ₀ (fun U ↦ (φ_a σ_uL U - φ_a σ_mL U) * φ_b σ_uR U) W)
      (ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * (φ_b σ_uR U - φ_b σ_mR U)) W)
    have hmL := mul_le_mul_of_nonneg_left hd_L (le_max_left 0 G_L)
    have hmR := mul_le_mul_of_nonneg_left hd_R (le_max_left 0 G_R)
    linarith
  have hn_sum : ‖∑ k : Fin K_ord, c_ope k *
      (((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W -
        ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℝ) : ℂ))‖ ≤
      4 * (∑ k : Fin K_ord, max 0 (G_op k)) * (ρ / (euclidNorm4 z) ^ 9) +
      4 * (∑ k : Fin K_ord, max 0 (G_op k)) * (a_sp / (euclidNorm4 z) ^ 9) +
      ∑ k : Fin K_ord, |δ_op k| := by
    calc ‖∑ k : Fin K_ord, c_ope k *
            (((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W -
              ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℝ) : ℂ))‖
        ≤ ∑ k : Fin K_ord, ‖c_ope k *
            (((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W -
              ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin K_ord,
            (4 * max 0 (G_op k) * (ρ / (euclidNorm4 z) ^ 9) +
              4 * max 0 (G_op k) * (a_sp / (euclidNorm4 z) ^ 9) + |δ_op k|) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hk := hbd_op k
          have hmk := mul_le_mul_of_nonneg_left hd_base (le_max_left 0 (G_op k))
          linarith
      _ = 4 * (∑ k : Fin K_ord, max 0 (G_op k)) * (ρ / (euclidNorm4 z) ^ 9) +
          4 * (∑ k : Fin K_ord, max 0 (G_op k)) * (a_sp / (euclidNorm4 z) ^ 9) +
          ∑ k : Fin K_ord, |δ_op k| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, ← Finset.mul_sum]
  have hsub := norm_sub_le
    (((ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_uL U * φ_b σ_uR U) W -
      ballCondExpect G s β M r_pair σ₀ (fun U ↦ φ_a σ_mL U * φ_b σ_mR U) W : ℝ) : ℂ))
    (∑ k : Fin K_ord, c_ope k *
      (((ballCondExpect G s β M r_pair σ₀ (φ_ope k σ_base) W -
        ballCondExpect G s β M r_pair σ₀ (φ_ope k σ₀) W : ℝ) : ℂ)))
  linarith

/-! ## Section 3 (`ICCE3`): Small-Field `O((log β)^2 / β^2)` Moments, `#13` CT, & Crown Weld -/

/-- **`ICCE3a` (`smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound` — zero open
    hypotheses):**
    Combines `SFLC1a`, `SCWO1b` (`ballSmallFieldEvent4D_evenBox_tail_le` at `R = 1`), and `ICCE1b`
    (`|plaqStressTensorField| ≤ 96 * (1 - plaqCubeCellField)`) to prove across all 20
    `FaithfulGaugeCarrier` families an **unconditional, `M`-independent `O((log β)^2 / β^2)`
    second-moment bound** on every even torus `M = 2 * n` and every `2 ≤ β`. -/
theorem smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc) :
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n → ∀ {β : ℝ}, 2 ≤ β →
        ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
          (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) ≤
          C_mom * (Real.log β) ^ 2 / β ^ 2 ∧
        ∀ μ ν : Fin 4,
          ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
            (fun U ↦ (plaqStressTensorField F_sc.wilsonPlaq μ ν 0 U) ^ 2) ≤
            (96 : ℝ) ^ 2 * C_mom * (Real.log β) ^ 2 / β ^ 2 := by
  obtain ⟨hmeas_all, C_rate, hCr_pos, htail_all⟩ := ballSmallFieldEvent4D_evenBox_tail_le F_sc
  set N_g : ℕ := Module.finrank ℝ F_sc.lieAlg
  set K_deg : ℝ := ((8 * N_g + 2 : ℕ) : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_ge1 : 1 ≤ d_sc := le_trans (by norm_num) F_sc.two_le_dim
  have hd_pos : (0 : ℝ) < (d_sc : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd_ge1)
  let C_mom : ℝ := (K_deg / (d_sc : ℝ)) ^ 2 +
    4 * (6 * (7 : ℝ) ^ 4) * C_rate / (Real.log 2) ^ 2
  have hCm_pos : 0 < C_mom := by dsimp only [C_mom]; positivity
  refine ⟨C_mom, hCm_pos, fun {M n} _ hMn {β} hβ2 ↦ ?_⟩
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlog_ge : Real.log 2 ≤ Real.log β := Real.log_le_log two_pos hβ2
  set δ_p : ℝ := K_deg * Real.log β / β
  have hδ_pos : 0 < δ_p := div_pos (mul_pos (by dsimp only [K_deg]; positivity)
    (lt_of_lt_of_le hlog2_pos hlog_ge)) hβ_pos
  let B_sf := ballSmallFieldEvent4D F_sc M 1 0 δ_p
  have hB_meas : MeasurableSet B_sf := (hmeas_all M 1 0 δ_p).1
  have hface_in : ∀ f : CubeFace4D,
      (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1, f.1.2) ∈ strictlyInsidePlaqs M 3 0 := by
    intro f
    have h0_le : torusInfDist M 0 (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) ≤ 1 := by
      unfold torusInfDist
      refine Finset.sup_le fun μ _ ↦ ?_
      unfold cubeShiftSite
      change torusCoordDist M 0 (0 + if f.1.1 μ = true then 1 else 0) ≤ 1
      rw [zero_add]
      cases f.1.1 μ
      · simp [torusCoordDist]
      · simp only [↓reduceIte]
        have h := torusCoordDist_intCast_le_natAbs_icce (M := M) 0 1
        simpa using h
    have hs1 : torusInfDist M 0
        (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.1) ≤ 3 := by
      have htr := torusInfDist_triangle (0 : Site4D (cube4 M))
        (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1)
        (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.1)
      have hs := torusInfDist_shiftSite4D_le_one
        (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.1
      omega
    have hs2 : torusInfDist M 0
        (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.2) ≤ 3 := by
      have htr := torusInfDist_triangle (0 : Site4D (cube4 M))
        (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1)
        (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.2)
      have hs := torusInfDist_shiftSite4D_le_one
        (cubeShiftSite (0 : Site4D (cube4 M)) f.1.1) f.1.2.1.2
      omega
    rw [strictlyInsidePlaqs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold plaqStrictlyInsideBall
    rw [decide_eq_true_eq]
    dsimp only
    exact ⟨h0_le.trans (by omega), hs1, hs2⟩
  have hs_one : F_sc.wilsonPlaq 1 = (d_sc : ℝ) := charPlaq_one_dim F_sc.rep
  have hpt_sq : ∀ U : Link4D (cube4 M) → G_sc,
      (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2 ≤
        (δ_p / (d_sc : ℝ)) ^ 2 + 4 * B_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U := by
    intro U
    by_cases hU : U ∈ B_sf
    · rw [Set.indicator_of_notMem (not_not.mpr hU), mul_zero, add_zero]
      have hsum_eq : 1 - plaqCubeCellField F_sc.wilsonPlaq 0 U =
          (∑ f : CubeFace4D,
            ((d_sc : ℝ) - F_sc.wilsonPlaq
              (plaquetteHolonomy4D U (cubeShiftSite 0 f.1.1, f.1.2)))) / (24 * (d_sc : ℝ)) := by
        unfold plaqCubeCellField
        rw [hs_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_cubeFace4D,
          nsmul_eq_mul]
        push_cast
        field_simp [hd_pos.ne']
      have hnn : 0 ≤ 1 - plaqCubeCellField F_sc.wilsonPlaq 0 U := by
        rw [hsum_eq]
        refine div_nonneg (Finset.sum_nonneg fun f _ ↦ ?_) (by positivity)
        have h1 := (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit F_sc (M := M)).1
          (plaquetteHolonomy4D U (cubeShiftSite 0 f.1.1, f.1.2))
        rw [hs_one] at h1
        rw [h1]
        positivity
      have hle : 1 - plaqCubeCellField F_sc.wilsonPlaq 0 U ≤ δ_p / (d_sc : ℝ) := by
        rw [hsum_eq, div_le_iff₀ (by positivity)]
        calc ∑ f : CubeFace4D,
              ((d_sc : ℝ) - F_sc.wilsonPlaq
                (plaquetteHolonomy4D U (cubeShiftSite 0 f.1.1, f.1.2)))
            ≤ ∑ _f : CubeFace4D, δ_p :=
              Finset.sum_le_sum fun f _ ↦ (hU _ (hface_in f)).le
          _ = δ_p / (d_sc : ℝ) * (24 * (d_sc : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]
              push_cast
              field_simp [hd_pos.ne']
      exact pow_le_pow_left₀ hnn hle 2
    · rw [Set.indicator_of_mem hU, mul_one]
      have habs1 : |plaqCubeCellField F_sc.wilsonPlaq 0 U| ≤ 1 :=
        abs_plaqCubeCellField_le F_sc.wilsonPlaq
          (fun u ↦ by rw [hs_one]; exact abs_charPlaq_le_dim G_sc F_sc.rep u)
          (by rw [hs_one]; exact hd_pos) 0 U
      have habs2 : |1 - plaqCubeCellField F_sc.wilsonPlaq 0 U| ≤ 2 :=
        abs_le.mpr ⟨by linarith [(abs_le.mp habs1).2], by linarith [(abs_le.mp habs1).1]⟩
      have hsq4 : (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) habs2 2
        rw [sq_abs] at h
        linarith
      linarith [sq_nonneg (δ_p / (d_sc : ℝ))]
  have hs_cont : Continuous F_sc.wilsonPlaq := F_sc.continuous_wilsonPlaq
  have hw_cont := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_cont β
  have hZ_pos := wilsonPartition4D_pos G_sc hs_cont β (cube4 M)
  have hf_cont : Continuous (fun U : Link4D (cube4 M) → G_sc ↦
      (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) :=
    (continuous_const.sub (continuous_plaqCubeCellField hs_cont 0)).pow 2
  have hint_lhs : Integrable (fun U : Link4D (cube4 M) → G_sc ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq β U *
        (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) (linkHaar4D G_sc (cube4 M)) :=
    (hw_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ind : Integrable (fun U : Link4D (cube4 M) → G_sc ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq β U * B_sfᶜ.indicator (fun _ ↦ (1 : ℝ)) U)
      (linkHaar4D G_sc (cube4 M)) := by
    have hi : Integrable (B_sfᶜ.indicator fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq β U)
        (linkHaar4D G_sc (cube4 M)) :=
      (hw_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hB_meas.compl
    refine hi.congr (Eventually.of_forall fun U ↦ ?_)
    by_cases hU : U ∈ B_sfᶜ <;> simp [hU]
  have hint_const : Integrable (fun U : Link4D (cube4 M) → G_sc ↦
      wilsonBoltzmann4D F_sc.wilsonPlaq β U * (δ_p / (d_sc : ℝ)) ^ 2)
      (linkHaar4D G_sc (cube4 M)) :=
    (hw_cont.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hym_split : ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
        (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) ≤
      (δ_p / (d_sc : ℝ)) ^ 2 +
        4 * ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M) (B_sfᶜ.indicator fun _ ↦ (1 : ℝ)) := by
    unfold ymExpect4D
    have hmono := MeasureTheory.integral_mono hint_lhs
      (hint_const.add (hint_ind.const_mul 4)) fun U ↦ by
      dsimp only [Pi.add_apply]
      have hw_nn : 0 ≤ wilsonBoltzmann4D F_sc.wilsonPlaq β U := (Real.exp_pos _).le
      have hm := mul_le_mul_of_nonneg_left (hpt_sq U) hw_nn
      linarith
    have hdiv := div_le_div_of_nonneg_right hmono hZ_pos.le
    dsimp only [Pi.add_apply] at hdiv
    rw [integral_add hint_const (hint_ind.const_mul 4), integral_mul_const,
      integral_const_mul, add_div] at hdiv
    have hc_eq : (∫ x, wilsonBoltzmann4D F_sc.wilsonPlaq β x ∂linkHaar4D G_sc (cube4 M)) *
        (δ_p / (d_sc : ℝ)) ^ 2 / wilsonPartition4D G_sc F_sc.wilsonPlaq β (cube4 M) =
        (δ_p / (d_sc : ℝ)) ^ 2 := by
      unfold wilsonPartition4D
      exact mul_div_cancel_left₀ _ hZ_pos.ne'
    rw [hc_eq, mul_div_assoc] at hdiv
    exact hdiv
  have htail := htail_all hMn 1 0 hβ1 δ_p
  have hexp_eq : β ^ (8 * N_g) * Real.exp (-(β * δ_p)) = 1 / β ^ 2 := by
    have hβδ : β * δ_p = ((8 * N_g + 2 : ℕ) : ℝ) * Real.log β := by
      dsimp only [δ_p, K_deg]
      field_simp [hβ_pos.ne']
    rw [hβδ, Real.exp_neg, mul_comm (((8 * N_g + 2 : ℕ) : ℝ)) (Real.log β),
      Real.exp_mul, Real.exp_log hβ_pos, Real.rpow_natCast, pow_add]
    field_simp [hβ_pos.ne']
  have h1_le_log : 1 / β ^ 2 ≤ (Real.log β) ^ 2 / ((Real.log 2) ^ 2 * β ^ 2) := by
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log β) ^ 2 :=
      pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htail_log : ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
      (B_sfᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
      ((6 * (7 : ℝ) ^ 4) * C_rate / (Real.log 2) ^ 2) * (Real.log β) ^ 2 / β ^ 2 := by
    have h7 : ((4 * 1 + 3 : ℕ) : ℝ) = 7 := by norm_num
    rw [h7] at htail
    have hrew : (6 * (7 : ℝ) ^ 4) * C_rate * β ^ (8 * N_g) * Real.exp (-(β * δ_p)) =
        (6 * (7 : ℝ) ^ 4) * C_rate * (1 / β ^ 2) := by
      calc (6 * (7 : ℝ) ^ 4) * C_rate * β ^ (8 * N_g) * Real.exp (-(β * δ_p))
          = (6 * (7 : ℝ) ^ 4) * C_rate * (β ^ (8 * N_g) * Real.exp (-(β * δ_p))) := by ring
        _ = (6 * (7 : ℝ) ^ 4) * C_rate * (1 / β ^ 2) := by rw [hexp_eq]
    dsimp only [N_g] at hrew
    rw [hrew] at htail
    have hm := mul_le_mul_of_nonneg_left h1_le_log (by positivity : 0 ≤ (6 * (7 : ℝ) ^ 4) * C_rate)
    refine htail.trans (hm.trans_eq ?_)
    ring
  have hδ_sq : (δ_p / (d_sc : ℝ)) ^ 2 =
      (K_deg / (d_sc : ℝ)) ^ 2 * (Real.log β) ^ 2 / β ^ 2 := by
    dsimp only [δ_p]; ring
  have hdef_mom : ymExpect4D G_sc F_sc.wilsonPlaq β (cube4 M)
      (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2) ≤
      C_mom * (Real.log β) ^ 2 / β ^ 2 := by
    dsimp only [C_mom]
    have hlin : ((K_deg / (d_sc : ℝ)) ^ 2 +
        4 * (6 * (7 : ℝ) ^ 4) * C_rate / (Real.log 2) ^ 2) * (Real.log β) ^ 2 / β ^ 2 =
        (K_deg / (d_sc : ℝ)) ^ 2 * (Real.log β) ^ 2 / β ^ 2 +
          4 * (((6 * (7 : ℝ) ^ 4) * C_rate / (Real.log 2) ^ 2) * (Real.log β) ^ 2 / β ^ 2) := by
      ring
    linarith [hym_split, htail_log, hδ_sq, hlin]
  refine ⟨hdef_mom, fun μ ν ↦ ?_⟩
  have hst_pt : ∀ U : Link4D (cube4 M) → G_sc,
      (plaqStressTensorField F_sc.wilsonPlaq μ ν 0 U) ^ 2 ≤
        (96 : ℝ) ^ 2 * (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2 := by
    intro U
    have hb := (curvBilinear_frobInner_and_plaqStress_deficit_bound F_sc.rep).2.2.2 hd_ge1
      μ ν 0 U
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hmono_st := WilsonTimeSymmetries4D.ymExpect4D_mono G_sc hs_cont β (cube4 M)
    (F := fun U ↦ (plaqStressTensorField F_sc.wilsonPlaq μ ν 0 U) ^ 2)
    (F' := fun U ↦ (96 : ℝ) ^ 2 * (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2)
    ((continuous_plaqStressTensorField hs_cont μ ν 0).pow 2)
    (continuous_const.mul hf_cont) hst_pt
  rw [WilsonTimeSymmetries4D.ymExpect4D_const_mul G_sc F_sc.wilsonPlaq β (cube4 M) ((96 : ℝ) ^ 2)
    (fun U ↦ (1 - plaqCubeCellField F_sc.wilsonPlaq 0 U) ^ 2)] at hmono_st
  exact hmono_st.trans (by
    have hm := mul_le_mul_of_nonneg_left hdef_mom (by positivity : 0 ≤ (96 : ℝ) ^ 2)
    linarith [show (96 : ℝ) ^ 2 * (C_mom * (Real.log β) ^ 2 / β ^ 2) =
      (96 : ℝ) ^ 2 * C_mom * (Real.log β) ^ 2 / β ^ 2 by ring])

private lemma two_mul_add_one_le_two_pow_icce (m : ℕ) (hm : 3 ≤ m) :
    2 * m + 1 ≤ 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 3 := ⟨m - 3, by omega⟩
  clear hm
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ, mul_comm]
      omega

/-- **`ICCE3b` (`uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull` — zero open
    hypotheses):**
    1. `SiteNear4D (cube4 M) r 0 e.1 → ballLinkPred M R 0 e` whenever `r ≤ R`;
    2. For every `0 < ℓ_conf`, `M₁ : ℕ` (`[NeZero M₁]`), and `0 < δ`, eventually in `m : ℕ`,
       `1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)` and
       `m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)`;
    3. Combines `idcRawField_laws` + `SCWO1a` (`collarWeibullMGF_of_combesThomas_shellDecay`) to
       bound `ballCondExpect ... (exp (intrinsicCollarWeibullVar ... (L_weib = 1))) ≤ Real.exp 2`
       directly from single-plaquette Combes–Thomas collar covariance decay (**retiring `L_weib`
       and `c_col`**). -/
theorem uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull :
    (∀ {M r R : ℕ} [NeZero M], r ≤ R → ∀ e : Link4D (cube4 M),
      SiteNear4D (cube4 M) r 0 e.1 → ballLinkPred M R 0 e) ∧
    (∀ {ℓ_conf δ : ℝ} (M₁ : ℕ) [NeZero M₁], 0 < ℓ_conf → 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) ∧
        m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
      (L : IsCompactConnectedSimpleLieGroup G)
      (F_faith : FaithfulGaugeCarrier G d_F)
      {ℓ_conf δ : ℝ}, 0 < ℓ_conf → 0 < δ →
      ∀ (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
        (base_ctr : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
        (α : FullChannelIdx4D) (C_CT : ℝ) {m_CT : ℝ}, 0 < m_CT →
      ∀ (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
      (∀ᶠ m : ℕ in atTop,
        ∀ U ∈ G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
        ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
          |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
            (twoLoopTorusSide M₁ K m)
            (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m 0)
            1 U p t| ≤
            C_CT * Real.exp
              (-(m_CT *
                ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1 + 2 : ℕ) : ℝ)))) →
      ∀ᶠ m : ℕ in atTop,
        ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
          ballCondExpect G F_sc.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m)
            (2 * uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + 1) 0
            ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))).indicator
              fun U ↦ Real.exp
                (intrinsicCollarWeibullVar G F_sc.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m)
                  (768 * max 1 (combesThomasToPolyConst C_CT m_CT (p_uv α)))
                  (p_uv α) 1 U)) W ≤
            Real.exp 2 := by
  have hnear_ball : ∀ {M r R : ℕ} [NeZero M], r ≤ R → ∀ e : Link4D (cube4 M),
      SiteNear4D (cube4 M) r 0 e.1 → ballLinkPred M R 0 e := by
    intro M r R _ hrR e ⟨k, hk_abs, hk_eq⟩
    unfold ballLinkPred torusInfDist
    refine Finset.sup_le fun μ _ ↦ ?_
    have he0 := hk_eq μ
    rw [Pi.zero_apply, zero_add] at he0
    rw [Pi.zero_apply]
    have h0z : (0 : ZMod M) = ((0 : ℤ) : ZMod M) := Int.cast_zero.symm
    change torusCoordDist M (0 : ZMod M) (e.1 μ : ZMod M) ≤ R
    have he0' : (e.1 μ : ZMod M) = (k μ : ZMod M) := he0
    rw [h0z, he0']
    have hcd := torusCoordDist_intCast_le_natAbs_icce (M := M) 0 (k μ)
    have hna : (0 - k μ).natAbs ≤ r := by
      rw [zero_sub, Int.natAbs_neg]
      have hz : ((k μ).natAbs : ℤ) ≤ (r : ℤ) := by
        rw [Int.natCast_natAbs]
        exact hk_abs μ
      exact Int.ofNat_le.mp hz
    exact hcd.trans (hna.trans hrR)
  have hev_rad : ∀ {ℓ_conf δ : ℝ} (M₁ : ℕ) [NeZero M₁], 0 < ℓ_conf → 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        1 ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) ∧
        m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
    intro ℓ_conf δ M₁ _ hℓ hδ
    have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
    set c₀ : ℝ := δ * (M₁ : ℝ) / (16 * ℓ_conf)
    have hc₀_pos : 0 < c₀ := div_pos (mul_pos hδ hM₁_pos) (by positivity)
    obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (1 / c₀) (one_lt_two : (1 : ℝ) < 2)
    have hc2 : 1 ≤ c₀ * (2 : ℝ) ^ k₀ := by
      have hm := mul_lt_mul_of_pos_left hk₀ hc₀_pos
      rw [mul_one_div_cancel hc₀_pos.ne'] at hm
      exact hm.le
    rw [eventually_atTop]
    refine ⟨2 * k₀ + 3, fun m hm ↦ ?_⟩
    set r_ex : ℕ := m - k₀
    have hr3 : 3 ≤ r_ex := by omega
    have hm_split : m = k₀ + r_ex := by omega
    have hm_pos : 1 ≤ m := by omega
    have hm_le_pow : m ≤ 2 ^ r_ex := by
      have h2r := two_mul_add_one_le_two_pow_icce r_ex hr3
      omega
    have hm_real : (m : ℝ) ≤ δ / (16 * twoLoopSpacing ℓ_conf M₁ m) := by
      unfold twoLoopSpacing dyadicConfBase
      have hrew : δ / (16 * (ℓ_conf / ((2 ^ m * M₁ : ℕ) : ℝ))) = c₀ * (2 : ℝ) ^ m := by
        dsimp only [c₀]
        push_cast
        field_simp [hℓ.ne', hM₁_pos.ne']
      conv_rhs => rw [hrew, hm_split, pow_add]
      have hcast : (m : ℝ) ≤ (2 : ℝ) ^ r_ex := by exact_mod_cast hm_le_pow
      calc (m : ℝ) ≤ 1 * (2 : ℝ) ^ r_ex := by rw [one_mul]; exact hcast
        _ ≤ (c₀ * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ r_ex :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = c₀ * ((2 : ℝ) ^ k₀ * (2 : ℝ) ^ r_ex) := by ring
    have hfl : m ≤ uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) := by
      unfold uvAnnulusRadius
      exact Nat.le_floor hm_real
    exact ⟨hm_pos.trans hfl, hfl⟩
  refine ⟨hnear_ball, hev_rad, fun {G} _ _ _ _ _ _ _ _ {d_sc d_F} F_sc L F_faith {ℓ_conf δ}
    hℓ hδ M₁ _ β_cross δβ β_sc K base_ctr p_uv α C_CT {m_CT} hm_CT G_loc hev_ct ↦ ?_⟩
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  filter_upwards [hev_rad M₁ hℓ hδ, hev_ct] with m ⟨hR1, hmR⟩ hct W
  have hlaws := idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m
  have hloc_R : ∀ U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        ballLinkPred (twoLoopTorusSide M₁ K m)
          (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)) 0 e → U₁ e = U₂ e) →
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m 0 U₁ =
        idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m 0 U₂ :=
    fun U₁ U₂ hU ↦ hlaws.2.2 0 U₁ U₂ fun e he ↦ hU e (hnear_ball hmR e he)
  have hbd1 := (collarWeibullMGF_of_combesThomas_shellDecay G F_sc.continuous_wilsonPlaq
    (β_sc m) hR1 (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_ctr p_uv α m)
    (hlaws.1 0) hloc_R C_CT hm_CT (p_uv α) 1
    (G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))) hct).2 W
  exact hbd1.trans (Real.exp_le_exp.mpr (by norm_num))

/-- **`ICCE3c-1` (`Layer3BIdentityCoverCloverAndEvenJetKernelHyp` — `31` top-level existential
    witnesses, `0` `let`/`letI`/`have`/`haveI` in `Prop` signature):**
    Upgrades `Layer3BIdentityCoverAnomalyAndOPEKernelHyp` (`ILWA3b-1`) across all three Wall 3B.1
    pillars (`#13`, `#26`, `#46`):
    1. **Retires `L_weib` and `c_col`** from top-level witnesses (`33 → 31`), replacing `#13`'s
       Weibull MGF integral by single-plaquette Combes–Thomas collar covariance decay (`ICCE3b`);
    2. Replaces `#26` Schwartz Ward convergence by single-origin finite-stencil Clover rounding
       second-moment × spectator `L²` decay (`ICCE1c`);
    3. Replaces `#46` by degree-`≤ 5` (`jetSupportLe5`) midpoint Taylor bounds at `±z` with Wilson
       matching **exclusively on `evenJetSupport024` (`k = 0, 2, 4`)** plus physical-distance
       `torusL1Dist * a_m / |z|^9` discrete Lipschitz variation (`ICCE2a` + `ICCE2b`). -/
def Layer3BIdentityCoverCloverAndEvenJetKernelHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (d_poly : FullChannelIdx4D → ℕ) (z_tr : ℝ)
    (γ_lf r_UV : ℝ)
    (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ),
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    0 < γ_lf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D,
      ∃ (C_lf_1 C_CT m_CT : ℝ)
        (G_loc : ∀ m : ℕ, ℕ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G)),
        0 < m_CT ∧
        (∀ m R, MeasurableSet (G_loc m R)) ∧
        (∀ (m R : ℕ) (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          (∀ e, ballLinkPred (twoLoopTorusSide M₁ K m) (2 * R + 1) 0 e → U₁ e = U₂ e) →
          (U₁ ∈ G_loc m R ↔ U₂ ∈ G_loc m R)) ∧
        ∀ {δ : ℝ}, 0 < δ → δ ≤ min 1 r_UV →
          ∀ᶠ m : ℕ in atTop,
            (∀ U ∈ G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)),
              ∀ (j : Fin (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m))),
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ∀ p ∈ collarBoundaryPlaqs (twoLoopTorusSide M₁ K m)
                (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0,
                |duhamelSinglePlaqCollarCov G F_sc.wilsonPlaq (β_sc m)
                  (twoLoopTorusSide M₁ K m)
                  (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) + j.1) 0
                  (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
                    (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                      base_renorm) p_uv α m 0)
                  1 U p t| ≤
                  C_CT * Real.exp
                    (-(m_CT *
                      ((uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) +
                        j.1 + 2 : ℕ) : ℝ)))) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              ((G_loc m (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
              C_lf_1 * Real.exp
                (-(γ_lf * (uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m) : ℝ)))) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                p_uv (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (αs i) m) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              (basisChan u) m x U) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1) ∧
    (∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) ∧
    (∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (twoLoopSpacing ℓ_conf M₁ m) n
            (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
              (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
              p_uv (basisChan (us i)) m)
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) n
                (fun i ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (basisChan ⟨(us i).1, js i⟩) m) F.1)
        atTop (𝓝 0)) ∧
    (∀ ν_dir : Fin 4,
      ∃ (r_sd k_terms : ℕ)
        (e_at : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          Link4D (cube4 (twoLoopTorusSide M₁ K m)))
        (g_step : ∀ _m : ℕ, Fin k_terms → G)
        (K_pre : ∀ m : ℕ, Fin k_terms → Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
        (M_clov : ∀ m : ℕ, (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ (m : ℕ) (α : Fin k_terms) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
          SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) r_sd x (e_at m α x).1 ∧
          Continuous (K_pre m α x)) ∧
        (∀ (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) (x + v) (shiftConfig v U) =
          latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) x U) ∧
        (∀ m : ℕ, Continuous (M_clov m)) ∧
        (∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          |latWardCloverDefect L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
            (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
            (twoLoopSpacing ℓ_conf M₁ m) (twoLoopBetaSchedule G L β_cross δβ m)
            m ν_dir (e_at m) (g_step m) (K_pre m) 0 U| ≤ M_clov m U) ∧
        ∀ (r_ord : ℕ) (ξ₀ : Fin (r_ord + 2) → FullChannelIdx4D)
          (i₀ : Fin (r_ord + 2)) (G_s : OffDiagSchwartzSubmodule (r_ord + 2)),
          ∃ B_spec2 : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ B_spec2 m) ∧
            (∀ᶠ m : ℕ in atTop,
              ∀ y : SpacetimeN (r_ord + 2), G_s.1 y ≠ 0 →
                ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))
                  (fun U ↦ (∏ j ∈ Finset.univ.erase i₀,
                    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                      (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ K)
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly
                        base_renorm)
                      (ξ₀ j) m
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) (r_ord + 2) y j)) U) ^ 2) ≤
                  B_spec2 m) ∧
            Tendsto (fun m : ℕ ↦
              ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (fun U ↦ (M_clov m U) ^ 2) * B_spec2 m)
              atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D .pseudoscalar0mp) m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m) 2
              ![idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m,
                idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                  (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
                  p_uv (embedTag4D (.stress2pp 0 1)) m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪mcSysVacuum sys hTimeRefl,
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          mcSysChannelState sys hTimeRefl (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • mcSysChannelState sys hTimeRefl (embedTag4D .scalar0pp) f +
              c₁ • mcSysChannelState sys hTimeRefl (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • mcSysChannelState sys hTimeRefl
                  (embedTag4D (.stress2pp μ ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedPoly4D w) f⟫_ℂ = 0 ∧
          mcSysChannelState sys hTimeRefl (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f -
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ •
              mcSysVacuum sys hTimeRefl‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪mcSysVacuum sys hTimeRefl,
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖mcSysChannelState sys hTimeRefl (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D,
            ⟪mcSysVacuum sys hTimeRefl,
              mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦
            mcSysChannelState sys hTimeRefl (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        Tendsto (fun R_idx : ℕ ↦
          ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            mcSysState sys hTimeRefl (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
              (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ)
          atTop
          (𝓝 ⟪mcSysState sys hTimeRefl r αs (schwartzProdOfCpt r R₀ f hR₀ hf),
            Complex.I • mcSysState sys hTimeRefl s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s R₀ g hR₀ hg))⟫_ℂ))) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (x₀ : Spacetime4),
      ∃ (C_tay C_wmatch G_L G_R : ℝ) (G_op : Fin K_ord → ℝ),
        ∀ (z : Spacetime4) (ρ : ℝ),
          0 < euclidNorm4 z → euclidNorm4 z ≤ min 1 r_UV →
          0 < ρ → 4 * ρ ≤ euclidNorm4 z →
          ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
          ∃ (G_ball : ∀ m : ℕ, Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G))
            (C_lf_ball : ℝ)
            (c_jet : ∀ m : ℕ,
              (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → (Fin 4 → ℕ) → ℂ)
            (ε_tay ε_par ε_wmatch δ_L δ_R : ℕ → ℝ)
            (δ_op : Fin K_ord → ℕ → ℝ),
            Tendsto ε_tay atTop (𝓝 0) ∧
            Tendsto ε_par atTop (𝓝 0) ∧
            Tendsto ε_wmatch atTop (𝓝 0) ∧
            Tendsto δ_L atTop (𝓝 0) ∧
            Tendsto δ_R atTop (𝓝 0) ∧
            (∀ k_idx : Fin K_ord, Tendsto (δ_op k_idx) atTop (𝓝 0)) ∧
            (∀ m : ℕ, MeasurableSet (G_ball m)) ∧
            ∀ᶠ m_idx : ℕ in atTop,
              ymExpect4D G F_sc.wilsonPlaq (β_sc m_idx)
                  (cube4 (twoLoopTorusSide M₁ K m_idx))
                  ((G_ball m_idx)ᶜ.indicator (fun _ ↦ (1 : ℝ))) ≤
                max 0 C_lf_ball * Real.exp
                  (-(γ_lf *
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx) : ℝ))) ∧
              (∀ W ∈ G_ball m_idx,
                ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx))
                    x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                    W (-z) -
                  symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx))
                    x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                    W z‖ ≤ |ε_par m_idx| ∧
                ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx))
                    x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                    W z -
                  ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α z : ℂ)‖ ≤
                  max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                ‖symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
                    (twoLoopTorusSide M₁ K m_idx)
                    (mcboPairBallRadius (euclidNorm4 z)
                      (twoLoopSpacing ℓ_conf M₁ m_idx))
                    x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D a) m_idx)
                    (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                        d_poly base_renorm) p_uv (embedTag4D b) m_idx)
                    W (-z) -
                  ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α (-z) : ℂ)‖ ≤
                  max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx| ∧
                ‖(∑ α ∈ evenJetSupport024, c_jet m_idx W α * (monom4D α z : ℂ)) -
                  (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z +
                    ∑ k_idx : Fin K_ord,
                      clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z *
                      ((ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                        (twoLoopTorusSide M₁ K m_idx)
                        (mcboPairBallRadius (euclidNorm4 z)
                          (twoLoopSpacing ℓ_conf M₁ m_idx))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)))
                        W : ℝ) : ℂ))‖ ≤
                  max 0 C_wmatch * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_wmatch m_idx|) ∧
              ∀ (u_L u_R : Spacetime4),
                euclidNormSq4 (u_L - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                euclidNormSq4 (u_R - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
                ∀ W ∈ G_ball m_idx,
                  |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z)
                        (twoLoopSpacing ℓ_conf M₁ m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (fun U ↦
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D a) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U -
                         idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D a) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦
                              ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                                twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U) *
                        idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D b) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U) W| ≤
                    max 0 G_L *
                      ((torusL1Dist (twoLoopTorusSide M₁ K m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊u_L μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋)) : ℝ) *
                        twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) +
                      |δ_L m_idx| ∧
                  |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                      (twoLoopTorusSide M₁ K m_idx)
                      (mcboPairBallRadius (euclidNorm4 z)
                        (twoLoopSpacing ℓ_conf M₁ m_idx))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                        (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                      (fun U ↦
                        idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D a) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦
                              ⌊(x₀ + (1 / 2 : ℝ) • z) μ /
                                twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U *
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D b) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U -
                         idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (embedTag4D b) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦
                              ⌊(x₀ - (1 / 2 : ℝ) • z) μ /
                                twoLoopSpacing ℓ_conf M₁ m_idx⌋)) U)) W| ≤
                    max 0 G_R *
                      ((torusL1Dist (twoLoopTorusSide M₁ K m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊u_R μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(x₀ - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋)) : ℝ) *
                        twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) +
                      |δ_R m_idx| ∧
                  ∀ k_idx : Fin K_ord,
                    ‖clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z‖ *
                      |ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                        (twoLoopTorusSide M₁ K m_idx)
                        (mcboPairBallRadius (euclidNorm4 z)
                          (twoLoopSpacing ℓ_conf M₁ m_idx))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦
                              ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                                twoLoopSpacing ℓ_conf M₁ m_idx⌋))) W -
                       ballCondExpect G F_sc.wilsonPlaq (β_sc m_idx)
                        (twoLoopTorusSide M₁ K m_idx)
                        (mcboPairBallRadius (euclidNorm4 z)
                          (twoLoopSpacing ℓ_conf M₁ m_idx))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
                          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K
                            d_poly base_renorm) p_uv (opeBasis a b K_ord k_idx) m_idx
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                            (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))) W| ≤
                    max 0 (G_op k_idx) *
                      ((torusL1Dist (twoLoopTorusSide M₁ K m_idx)
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦
                            ⌊(u_L - (1 / 2 : ℝ) • z) μ /
                              twoLoopSpacing ℓ_conf M₁ m_idx⌋))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
                          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋)) : ℝ) *
                        twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9) +
                      |δ_op k_idx m_idx|)

/-- **`ICCE3c-2` (`Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp`):**
    Lattice-limit counterpart of `Layer3BIdentityCoverCloverAndEvenJetKernelHyp` (`0`
    `let`/`letI`/`have`/`haveI` in `Prop` signature). -/
def Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (ℓ_conf : ℝ) : Prop :=
  ∀ {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {M₁ : ℕ} [NeZero M₁] (β_cross : ℝ) (δβ_G β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ν₀ : ℕ → ℕ),
    2 * oneLoopBetaSlope4D G L ≤ β_cross →
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ_G m) →
    Tendsto δβ_G atTop (𝓝 0) →
    Tendsto K atTop atTop →
    (∀ m : ℕ, m ≤ K m) →
    (∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0 =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (twoLoopCubeField4D L ℓ_conf M₁ β_cross δβ_G K (ν₀ k)) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverCloverAndEvenJetKernelHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`ICCE3d` (`anomalyAndOPEKernel_of_cloverAndEvenJet`):**
    Welds `Layer3BIdentityCoverCloverAndEvenJetKernelHyp` into
    `Layer3BIdentityCoverAnomalyAndOPEKernelHyp` via `ICCE1c` + `SCWO2a`, `ICCE2a` + `ICCE2b`,
    and `ICCE3b`. -/
theorem anomalyAndOPEKernel_of_cloverAndEvenJet
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hce : Layer3BIdentityCoverCloverAndEvenJetKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc
      K ν₀ hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverAnomalyAndOPEKernelHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  obtain ⟨base_renorm, d_poly, z_tr, γ_lf, r_UV, p_uv, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, hct_all,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_stencil, h0mp, hst, hSpec_witnesses, hball_jet⟩ := hce
  classical
  let C_CT_fn : FullChannelIdx4D → ℝ := fun α ↦ (hct_all α).choose_spec.choose
  let m_CT_fn : FullChannelIdx4D → ℝ := fun α ↦ (hct_all α).choose_spec.choose_spec.choose
  let c_col_fn : FullChannelIdx4D → ℝ := fun α ↦
    768 * max 1 (combesThomasToPolyConst (C_CT_fn α) (m_CT_fn α) (p_uv α))
  have hward_raw := ward_symDiv_of_origin_stencil_moment_bound L F_faith hℓ M₁ β_cross δβ K
    hK_top (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
    hward_stencil
  refine ⟨base_renorm, d_poly, z_tr, γ_lf, r_UV,
    fun _ ↦ 1, p_uv, c_col_fn, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hz_tr_ne, hZ_tr_lim, hγ_lf, hr_uv, ?_,
    hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc,
    (ward_symDiv_tendsto_iff_modulo_localFiniteStepSDOp L F_faith hℓ M₁ β_cross δβ K hK_top
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)).mpr
      hward_raw,
    h0mp, hst, hSpec_witnesses, ?_⟩
  · intro α
    let C_lf_1 := (hct_all α).choose
    let G_loc := (hct_all α).choose_spec.choose_spec.choose_spec.choose
    have hspec := (hct_all α).choose_spec.choose_spec.choose_spec.choose_spec
    rcases hspec with ⟨hm_CT, hG_meas, hG_loc, hδ_all⟩
    refine ⟨C_lf_1, G_loc, hG_meas, hG_loc, fun {δ} hδ_pos hδ_le ↦ ?_⟩
    have hev := hδ_all hδ_pos hδ_le
    have hmgf_ev := uvAnnulusRadius_eventually_ge_rung_and_combesThomas_weibull.2.2
      F_sc L F_faith hℓ hδ_pos M₁ β_cross δβ β_sc K
      (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
      p_uv α (C_CT_fn α) hm_CT G_loc (hev.mono fun _ h ↦ h.1)
    filter_upwards [hmgf_ev, hev] with m hmgf ⟨_, htail⟩
    exact ⟨hmgf, htail⟩
  · intro a b K_ord x₀
    obtain ⟨C_tay, C_wmatch, G_L, G_R, G_op, hjet_z⟩ := hball_jet a b K_ord x₀
    set G_tot : ℝ := max 0 G_L + max 0 G_R + ∑ k_idx : Fin K_ord, max 0 (G_op k_idx)
    refine ⟨max 0 C_tay + max 0 C_wmatch, 4 * G_tot,
      fun z ρ hz_pos hz_min hρ_pos hρ_4 hρ_cap ↦ ?_⟩
    obtain ⟨G_ball, C_lf_ball, c_jet, ε_tay, ε_par, ε_wmatch, δ_L, δ_R, δ_op,
      hεt_lim, hεp_lim, hεw_lim, hδL_lim, hδR_lim, hδop_lim, hGb_meas, hev_jb⟩ :=
      hjet_z z ρ hz_pos hz_min hρ_pos hρ_4 hρ_cap
    let ε_mid : ℕ → ℝ := fun m ↦ |ε_tay m| + |ε_par m| + |ε_wmatch m|
    let ε_lip : ℕ → ℝ := fun m ↦
      4 * G_tot * (twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9) +
        |δ_L m| + |δ_R m| + ∑ k_idx : Fin K_ord, |δ_op k_idx m|
    have hεm_lim : Tendsto ε_mid atTop (𝓝 0) := by
      simpa [ε_mid] using ((tendsto_zero_iff_norm_tendsto_zero.mp hεt_lim).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hεp_lim)).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hεw_lim)
    have ha_lim : Tendsto (twoLoopSpacing ℓ_conf M₁) atTop (𝓝 0) :=
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).2.2.2
    have hεl_lim : Tendsto ε_lip atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦
          4 * G_tot * (twoLoopSpacing ℓ_conf M₁ m / (euclidNorm4 z) ^ 9)) atTop (𝓝 0) := by
        simpa using (ha_lim.div_const ((euclidNorm4 z) ^ 9)).const_mul (4 * G_tot)
      have hsum_op : Tendsto (fun m : ℕ ↦ ∑ k_idx : Fin K_ord, |δ_op k_idx m|) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun k_idx _ ↦
          tendsto_zero_iff_norm_tendsto_zero.mp (hδop_lim k_idx)
      simpa [ε_lip] using ((h1.add (tendsto_zero_iff_norm_tendsto_zero.mp hδL_lim)).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hδR_lim)).add hsum_op
    refine ⟨G_ball, C_lf_ball, ε_mid, ε_lip, hεm_lim, hεl_lim, hGb_meas, ?_⟩
    have ha_pos_all : ∀ m : ℕ, 0 < twoLoopSpacing ℓ_conf M₁ m :=
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    have hG_tot_nn : 0 ≤ G_tot := by
      dsimp only [G_tot]
      exact add_nonneg (add_nonneg (le_max_left 0 G_L) (le_max_left 0 G_R))
        (Finset.sum_nonneg fun k_idx _ ↦ le_max_left 0 (G_op k_idx))
    filter_upwards [hev_jb] with m_idx ⟨htail, hmid_all, hlip_all⟩
    have hobs_c : ∀ α_c : FullChannelIdx4D, ∀ x_s : Site4D (cube4 (twoLoopTorusSide M₁ K m_idx)),
        Continuous (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv α_c m_idx x_s) := by
      intro α_c x_s
      unfold idcCentredScaledObs4D centredShiftScale
      exact continuous_const.mul
        (((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv α_c m_idx).1 x_s).sub continuous_const)
    refine ⟨htail, fun W hW ↦ ?_, fun u_L u_R huL huR W hW ↦ ?_⟩
    · obtain ⟨hpar, htay_p, htay_n, hwm⟩ := hmid_all W hW
      have hfilt_eq := evenJetSupport024_laws_and_sixthOrder_ope_bound.2.2.1
      let K_mid := symMidpointPairExpect G F_sc.wilsonPlaq (β_sc m_idx)
        (twoLoopTorusSide M₁ K m_idx)
        (mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        x₀ (twoLoopSpacing ℓ_conf M₁ m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D b) m_idx) W
      let F_sym : Spacetime4 → ℂ := fun w ↦ (1 / 2 : ℂ) * (K_mid w + K_mid (-w))
      have hF_even : F_sym (-z) = F_sym z := by dsimp only [F_sym]; rw [neg_neg]; ring
      have hn_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      have hdiff_p : ‖F_sym z - K_mid z‖ ≤ (1 / 2 : ℝ) * |ε_par m_idx| := by
        have hrew : F_sym z - K_mid z = (1 / 2 : ℂ) * (K_mid (-z) - K_mid z) := by
          dsimp only [F_sym]; ring
        rw [hrew, norm_mul, hn_half]
        exact mul_le_mul_of_nonneg_left hpar (by norm_num)
      have hdiff_n : ‖F_sym (-z) - K_mid (-z)‖ ≤ (1 / 2 : ℝ) * |ε_par m_idx| := by
        have hrew : F_sym (-z) - K_mid (-z) = -(1 / 2 : ℂ) * (K_mid (-z) - K_mid z) := by
          dsimp only [F_sym]; rw [neg_neg]; ring
        rw [hrew, norm_mul, norm_neg, hn_half]
        exact mul_le_mul_of_nonneg_left hpar (by norm_num)
      set B_t : ℝ := max 0 C_tay * (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_tay m_idx|
      have hFs_p : ‖F_sym z - ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α z : ℂ)‖ ≤
          B_t + (1 / 2 : ℝ) * |ε_par m_idx| := by
        have htr := norm_add_le (F_sym z - K_mid z)
          (K_mid z - ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α z : ℂ))
        rw [sub_add_sub_cancel] at htr
        linarith
      have hFs_n : ‖F_sym (-z) -
          ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α (-z) : ℂ)‖ ≤
          B_t + (1 / 2 : ℝ) * |ε_par m_idx| := by
        have htr := norm_add_le (F_sym (-z) - K_mid (-z))
          (K_mid (-z) - ∑ α ∈ jetSupportLe5, c_jet m_idx W α * (monom4D α (-z) : ℂ))
        rw [sub_add_sub_cancel] at htr
        linarith
      have hev_drop := even_kernel_odd_taylor_drop_preserves_bound F_sym jetSupportLe5
        (c_jet m_idx W) hF_even hFs_p hFs_n
      rw [hfilt_eq] at hev_drop
      have hK_ev : ‖K_mid z - ∑ α ∈ evenJetSupport024, c_jet m_idx W α * (monom4D α z : ℂ)‖ ≤
          B_t + |ε_par m_idx| := by
        have htr := norm_add_le (K_mid z - F_sym z)
          (F_sym z - ∑ α ∈ evenJetSupport024, c_jet m_idx W α * (monom4D α z : ℂ))
        rw [sub_add_sub_cancel, norm_sub_rev (K_mid z) (F_sym z)] at htr
        linarith
      have hbd := mcboBallCondOPEDefect_of_evenTaylor_and_wilsonMatch G F_sc.wilsonPlaq
        (β_sc m_idx)
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(x₀ + (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊(x₀ - (1 / 2 : ℝ) • z) μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idxSite (cube4 (twoLoopTorusSide M₁ K m_idx))
          (fun μ ↦ ⌊x₀ μ / twoLoopSpacing ℓ_conf M₁ m_idx⌋))
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D b) m_idx)
        (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
        (fun k_idx ↦ clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (opeBasis a b K_ord k_idx) m_idx)
        evenJetSupport024 (c_jet m_idx W) z W hK_ev hwm
      have hmax_c : max 0 (max 0 C_tay + max 0 C_wmatch) = max 0 C_tay + max 0 C_wmatch :=
        max_eq_right (add_nonneg (le_max_left 0 C_tay) (le_max_left 0 C_wmatch))
      have habs_m : |ε_mid m_idx| = ε_mid m_idx :=
        abs_of_nonneg (by dsimp only [ε_mid]; positivity)
      rw [hmax_c, habs_m]
      dsimp only [B_t, ε_mid] at hbd ⊢
      linarith
    · obtain ⟨hbL, hbR, hbOp⟩ := hlip_all u_L u_R huL huR W hW
      have hlip_bd := (gball_cellLip_of_torusL1Dist_physGrad G F_sc.continuous_wilsonPlaq
        (β_sc m_idx) (M := twoLoopTorusSide M₁ K m_idx)
        (r_pair := mcboPairBallRadius (euclidNorm4 z) (twoLoopSpacing ℓ_conf M₁ m_idx))
        (K_ord := K_ord)).2 (ha_pos_all m_idx) hρ_pos.le hz_pos huL huR
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D a) m_idx)
        (idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (embedTag4D b) m_idx)
        (hobs_c (embedTag4D a)) (hobs_c (embedTag4D b))
        (opeIdentityTerm4D hC₀ S hlaws ho4 hreal offScalarIdentityC a b z)
        (fun k_idx ↦ clampedWilsonC opeBasis logPower ampBound wilsonC a b K_ord k_idx z)
        (fun k_idx ↦ idcCentredScaledObs4D F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K
          (polyClampedCenteredTower4D L F_faith ℓ_conf M₁ β_cross δβ K d_poly base_renorm)
          p_uv (opeBasis a b K_ord k_idx) m_idx)
        W G_L G_R G_op (δ_L m_idx) (δ_R m_idx) (fun k_idx ↦ δ_op k_idx m_idx)
        hbL hbR hbOp
      have hmax_g : max 0 (4 * G_tot) = 4 * G_tot := max_eq_right (by positivity)
      have habs_l : |ε_lip m_idx| = ε_lip m_idx := by
        dsimp only [ε_lip]
        have hz9 : 0 ≤ twoLoopSpacing ℓ_conf M₁ m_idx / (euclidNorm4 z) ^ 9 :=
          div_nonneg (ha_pos_all m_idx).le (pow_pos hz_pos 9).le
        have hs_nn : 0 ≤ ∑ k_idx : Fin K_ord, |δ_op k_idx m_idx| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        exact abs_of_nonneg (by positivity)
      rw [hmax_g, habs_l]
      dsimp only [G_tot, ε_lip] at hlip_bd ⊢
      exact hlip_bd

/-- **`ICCE3e` (`cloverAndEvenJetAtLatticeLimit_imp_anomalyAndOPEKernel`):**
    Lattice-limit implication from `Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp` to
    `Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp` under `0 < ℓ_conf`. -/
theorem cloverAndEvenJetAtLatticeLimit_imp_anomalyAndOPEKernel
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hce : Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverAnomalyAndOPEKernelAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact anomalyAndOPEKernel_of_cloverAndEvenJet F_sc L F_faith hℓ M₁ β_cross δβ_G β_sc K hK_top
    ν₀ hC₀ S hlaws ho4 hreal
    (hce (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 hK_top hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`ICCE3f` (`spanningCutSet_clayComplete4D_of_simplyConnected_cloverAndEvenJet`):**
    Crown route upgrade from `Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp` directly
    to `GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_cloverAndEvenJet
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hlayer3B_ce : Layer3BIdentityCoverCloverAndEvenJetKernelAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_anomalyAndOPEKernel L F_sc hplaq hcR hℓ hβ_sc₀
    hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (cloverAndEvenJetAtLatticeLimit_imp_anomalyAndOPEKernel L F_sc hℓ hlayer3B_ce)

/-! ## Section 4 (`ICCE4`): `Rule 15.6` Concrete `SUNGroup 2` & `SU3Group` Verification -/

/-- **`ICCE4` (`su2_and_su3_clover_evenJet_and_secondMoment_concrete` — zero open hypotheses):**
    Concrete `Rule 15.6` verification on `SUNGroup 2` (`SU(2)`) and `SU3Group` (`SU(3)`):
    1. Right-Haar Schwinger–Dyson identity `ymExpect4D (SUNGroup 2) ... = 0` and exact single-origin
       vanishing `ymExpect4D SU3Group ... (latWardCloverDefect ... 0) = 0`;
    2. Global `SU3Group` stress-tensor plaquette-deficit bound
       `|plaqStressTensorField su3GaugeCarrier.wilsonPlaq μ ν x U₃| ≤
         96 * (1 - plaqCubeCellField su3GaugeCarrier.wilsonPlaq x U₃)`;
    3. Exact `k = 0, 2, 4` parity-filter identity `jetSupportLe5.filter (deg4D · % 2 = 0) =
       evenJetSupport024`;
    4. Unconditional `SUNGroup 2` even-box `O((log β)^2 / β^2)` second-moment bound for
       `(plaqStressTensorField ... μ ν 0)^2`. -/
theorem su2_and_su3_clover_evenJet_and_secondMoment_concrete
    {M : ℕ} [NeZero M] (P : CurvatureRenormTower4D) (a β : ℝ) (μ ν : Fin 4)
    (e₀ : Link4D (cube4 M)) (g₂ : SUNGroup 2)
    (x : Site4D (cube4 M)) (U₃ : Link4D (cube4 M) → SU3Group)
    (e_at : Fin 1 → Site4D (cube4 M) → Link4D (cube4 M))
    (g_step : Fin 1 → SU3Group) :
    ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (linkMulRightDeltaAction
        (sunGaugeCarrier 2 (by decide)).wilsonPlaq β e₀ g₂ U) - 1) = 0 ∧
    ymExpect4D SU3Group su3GaugeCarrier.wilsonPlaq β (cube4 M)
      (latWardCloverDefect su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
        (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq) P a β 0 ν
        e_at g_step (fun _ _ _ ↦ (1 : ℝ)) 0) = 0 ∧
    |plaqStressTensorField su3GaugeCarrier.wilsonPlaq μ ν x U₃| ≤
      96 * (1 - plaqCubeCellField su3GaugeCarrier.wilsonPlaq x U₃) ∧
    jetSupportLe5.filter (fun α ↦ deg4D α % 2 = 0) = evenJetSupport024 ∧
    ∃ C_mom : ℝ, 0 < C_mom ∧
      ∀ {M_ev n : ℕ} [NeZero M_ev], M_ev = 2 * n → ∀ {β_ev : ℝ}, 2 ≤ β_ev →
        ∀ μ' ν' : Fin 4,
          ymExpect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq
            β_ev (cube4 M_ev)
            (fun U ↦ (plaqStressTensorField
              (sunFaithfulGaugeCarrier 2 (by decide)).wilsonPlaq μ' ν' 0 U) ^ 2) ≤
            (96 : ℝ) ^ 2 * C_mom * (Real.log β_ev) ^ 2 / β_ev ^ 2 := by
  have h1_raw := (ymExpect4D_linkMulRight_and_origin_cloverDefect_sd (G := SUNGroup 2)).1
    (sunGaugeCarrier 2 (by decide)).continuous_wilsonPlaq β e₀ g₂
    (F := fun _ ↦ (1 : ℝ)) continuous_const
  have h1 : ymExpect4D (SUNGroup 2) (sunGaugeCarrier 2 (by decide)).wilsonPlaq β (cube4 M)
      (fun U ↦ Real.exp (linkMulRightDeltaAction
        (sunGaugeCarrier 2 (by decide)).wilsonPlaq β e₀ g₂ U) - 1) = 0 := by
    simpa only [one_mul] using h1_raw
  have h2 := ((ymExpect4D_linkMulRight_and_origin_cloverDefect_sd (G := SU3Group)).2
    su3GaugeCarrier su3GaugeCarrier.rep (fun _ ↦ M)
    (fun _ ↦ plaqCubeCellField su3GaugeCarrier.wilsonPlaq)
    (fun _ y ↦ continuous_plaqCubeCellField su3GaugeCarrier.continuous_wilsonPlaq y)
    (fun _ y v U ↦ plaqCubeCellField_shift su3GaugeCarrier.wilsonPlaq y v U)
    P a β 0 ν e_at g_step (fun _ _ _ ↦ (1 : ℝ)) (fun _ _ ↦ continuous_const)).1
  have h3 := (curvBilinear_frobInner_and_plaqStress_deficit_bound su3GaugeCarrier.rep).2.2.2
    (by decide) μ ν x U₃
  have h4 := evenJetSupport024_laws_and_sixthOrder_ope_bound.2.2.1
  obtain ⟨C_mom, hCm_pos, hmom⟩ :=
    smallField_evenBox_plaqDeficit_and_stress_secondMoment_bound
      (sunFaithfulGaugeCarrier 2 (by decide))
  exact ⟨h1, h2, h3, h4, C_mom, hCm_pos,
    fun {M_ev n} _ hMn {β_ev} hβ2 μ' ν' ↦ (hmom hMn hβ2).2 μ' ν'⟩

end

end Aperanton.IdentityCoverCloverCommutatorAndEvenMidpointTaylor4D
