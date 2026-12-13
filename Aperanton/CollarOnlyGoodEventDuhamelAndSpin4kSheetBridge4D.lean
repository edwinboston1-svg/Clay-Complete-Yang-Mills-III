/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
import Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

/-!
# Sheet-Tamed `Spin(4k) → SemiSpin(4k)` Bad-Tail Elimination, Unconditional
# `O((log β)^4 / β^2)` Bridge-II Action-Difference Variance, Separated-Shell `Φ₀` Reduction, &
# `M_L2`-Free Dyadic Combes–Thomas Collar Discharge
# (`Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D`)

Upgrades `Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D` (`SPQV1`–`SPQV4`)
across
four theorem and bridge families (`COGS1`–`COGS4`), with **zero one-site `L²` or spectator-moment
clauses (`0` `M_L2_1`, `0` `M_L2`, `0` `M_spec`)** per `§9CL`–`§9CM`:

* **`COGS1` (`semiSpin4kCarrierHom`, `SheetTamedSpin4kCollarOnlyHyp`,
  `spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq`,
  `spin4k_sheetTamed_badEvent_unconditional_and_layer3A_transfer`):**
  1. Proves with **zero open hypotheses** along `semiSpin4kCover k : Spin4kGroup k →*
     SemiSpin4kGroup k` (`2 ≤ k`) the exact factorization `L_ss.carrier.rep.ρ (semiSpin4kCover k
     u)
     = L_sp.carrier.rep.ρ u`, `L_ss.carrier.wilsonPlaq (semiSpin4kCover k u) =
     L_sp.carrier.wilsonPlaq u`, `killingRatio L_ss = killingRatio L_sp`, `oneLoopBetaSlope4D
     (SemiSpin4kGroup k) L_ss = oneLoopBetaSlope4D (Spin4kGroup k) L_sp`, `twoLoopBetaSchedule
     (SemiSpin4kGroup k) L_ss = twoLoopBetaSchedule (Spin4kGroup k) L_sp`, `killingCouplingRatio
     F_dir L_ss = killingCouplingRatio F_dir L_sp = 1 / 2`, `killingAmplitudeRatio F_dir L_ss =
     killingAmplitudeRatio F_dir L_sp = 1 / 2`, `hasenfratzOneLoopShift F_dir L_ss
     (semiSpin4kCarrierHom k hk) ... = identityHasenfratzShift F_dir L_sp`, and the **exact lattice
     pushforward identity (`=`)** equating `siteCorr` on `Spin4kGroup k` in chiral `S_+` to
     `siteCorr` on `SemiSpin4kGroup k` in faithful `L_ss.carrier`.
  2. Routes `Spin(4k)` Dirac `S_+ ⊕ S_-` → chiral `S_+` transfer through `SemiSpin(4k)` where
     `L_ss.carrier` is faithful and `ker(semiSpin4kCover k) = {1, z_-}` (`card = 2`), discharging
     the `t ∈ [0, 1]` bad-event tail **unconditionally** via `SPQV2b` and **eliminating the
     explicit `ε_tail` field of `PureSpin4kCollarOnlyHyp`**.

* **`COGS2` (`cogsNearRadius`, `bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity`,
  `bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero`,
  `boundedObs_nearZone_duhamelCov_tendsto_zero`, `twoPoint_siteCorr_centering_shift_eq_sq`,
  `cogsDyadicRadius`, `SeparatedShellCollarBridgeIIHyp`, `GrowingNearRadiusCollarBridgeIIHyp`,
  `growingNearRadiusCollar_of_separatedShell`, `hlayer3A_transfer_of_growingNearRadiusCollar`,
  `hlayer3A_transfer_of_separatedShellCollar`, `CombesThomasGoodEventCollarHyp`,
  `growingNearRadiusCollar_of_combesThomas`, `hlayer3A_transfer_of_combesThomasGoodEventCollar`):**
  1. Proves with **zero open hypotheses** the exact global identity decomposing vacuum-subtracted
     `bridgeIIPlaqActionDiff` at `β_sc = r_K * β_G + Δβ` into `β_G * L.repDim * killingRatio L
     *
     singlePlaqQuarticDefect F_sc L π_G 1 u + Δβ * (d_sc - F_sc.wilsonPlaq u) +
     Real.log (sheetWeight F_sc π_G α u)`, identity-sheet small-field coercivity (`c_coerc * Δ
     ≤
     L.repDim - L.carrier.wilsonPlaq (π_G u)` on `Δ ≤ δ_Z / 4`), and Lie-algebra
     `faithfulExpConfig` quartic bounds on `globalPlaqSmallFieldEvent` (`SFLC1`).
  2. Proves with **zero open hypotheses** that `Var_{E_t}(bridgeIIPlaqActionDiff_p) =
     O((log β_G)^4 / β_G^2)` tends to `0` uniformly across `t ∈ [0, 1]`, plaquettes `p`, and
     even
     tori `cube4 (2 * n)` along `(twoLoopBetaSchedule, superAlphaSchedule)` with
     `((cogsNearRadius m : ℝ)^6)^2 * ε_diffVar m → 0` for `cogsNearRadius m = ⌊m^{1/16}⌋ +
     4`,
     yielding **unconditional** near-zone (`plaqMinSiteDist < cogsNearRadius m`) Duhamel covariance
     decay for every `m`-uniformly bounded observable family (`|Ψ m U| ≤ B_Ψ`), plus the exact
     `n = 2` centering-shift identity `siteCorr s₀ β₀ ... φ₁ 2 y - siteCorr s₀ β₀ ...
     Φ₀ 2 y =
     δ_μ^2` (`0` one-site `L²` moments).
  3. Introduces `SeparatedShellCollarBridgeIIHyp` (`§9CL.5` `Φ₀`-centered separated-shell bundle
     with **zero** `n = 1` clauses, **zero** `M_L2`, and **zero** `M_spec`) and
     `GrowingNearRadiusCollarBridgeIIHyp` / `CombesThomasGoodEventCollarHyp` at dyadic mesoscopic
     radius `cogsDyadicRadius m = 2 ^ (m / 2) + 4`, where `exp(-(γ_ct / 4) * 2 ^ (m / 2))`
     annihilates deterministic sup bounds `2 * (2 * |Z_m|)^n = O(2^{4 n m})` to discharge
     `ε_col → 0` and `ε_qcol → 0` **with zero `M_L2_1`, zero `M_L2`, and zero `M_spec`
     hypotheses**.

* **`COGS3` (`SeparatedShellSpin4kCollarHyp`, `hlayer3A_transfer_of_separatedShellSpin4k`,
  `centralCover_clusterFree_clayComplete4D_of_separatedShellCollar`,
  `centralCover_clusterFree_clayComplete4D_of_combesThomasGoodEventCollar`,
  `all20_separatedShell_and_combesThomas_layer3A_master_weld`):**
  Unified `9 + 1 + 10 = 20` Layer-3A master weld into `J2` and `CC4a` across all `20` compact
  connected simple Lie families with **zero** `plaqQuarticDefectVar`, **zero** `t ∈ [0, 1]`
  bad-event tail, and **zero** `M_L2_1` / `M_L2` / `M_spec` premises.

* **`COGS4` (`spin8_semiSpin8_sheetTamed_and_separatedShell_weld`,
  `su2_so3_su3_e6Ad_separatedShell_and_actionDiffVar_checks`):**
  Concrete instantiations on `Spin(8) → SemiSpin(8)`, `SU(2) → SO(3)`, `SU(3)`, and `E₆^{ad}`.

## Classical attribution (`W = 0`)

Makeenko–Polikarpov / Hasenfratz–Hasenfratz 1-loop representation matching (1981),
Osterwalder–
Seiler chessboard bounds (1978), and Combes–Thomas / Dobrushin spatial covariance bounds (1973,
1968) carry `W = 0`; the self-contained Lean 4 formalization across all 20 compact simple Lie
families is what is earned.

## What this file does not prove

* Separated-shell product collar / near-insertion / centering-shift decay
  (`SheetTamedSpin4kCollarOnlyHyp`, `SeparatedShellCollarBridgeIIHyp`,
  `GrowingNearRadiusCollarBridgeIIHyp`, `CombesThomasGoodEventCollarHyp`, and
  `SeparatedShellSpin4kCollarHyp`), cold-schedule exit `hcold_sc`, Layer-2A spanning-cut-set bounds
  `hlayer2A_span`, and Layer-3B continuum hypotheses `hlayer3B_cf` remain explicit conditional
  hypotheses in `COGS1b`, `COGS2c`–`COGS4`; one-site `L²` and squared spectator moments
  (`M_L2_1`, `M_L2`, `E[Spec_j^2] ≤ M_spec^2`, refuted at `SU(2) → SO(3)` per `§9CL`–`§9CM`)
  are
  completely absent across both `SPQV` and `COGS`.
* `(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `hseq` and `hmgf` are not
  proved; `CLAY_STATEMENT_4D` remains `OPEN`; and the four-dimensional continuum Yang–Mills mass
  gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVOctaveScales4D Aperanton.PlaquetteChessboard4D
open Aperanton.EvenBoxPlaquetteChessboard4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.VerticalCurvatureConstruct Aperanton.KillingBasisForceIdentity4D
open Aperanton.FixedOctaveSmallFieldTruncationAndCoulombAF4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.ClassicalSpAndSpinGroups4D Aperanton.AdjointCompactSimpleGroup4D
open Aperanton.ExceptionalCompactLieGroups4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.PathHomotopyUniversalCover4D Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallConditionalTowerLaw4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.QuotientContinuumUniversality4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CentralCoverClusterAndBridgeDischarge4D
open Aperanton.NonTrivialCenterBridgeCollarAndDuhamelMatch4D
open Aperanton.All20FamiliesLayer3ATransferMasterWeld4D
open Aperanton.Spin4kAndQuotientBridgeIIDuhamelCollar4D
open Aperanton.SinglePlaqQuarticVarAndInterpolatedBadTailDischarge4D
open Aperanton.SmallFieldLaplaceCoulombAndIROctaveStability4D

noncomputable section

/-!
## Section 1 (`COGS1`): Exact `Spin(4k) → SemiSpin(4k)` Chiral Pushforward & Bad-Tail-Free
Sheet-Tamed `Spin(4k)` Bridge
-/

/-- Canonical continuous surjective finite-kernel homomorphism from `Spin4kGroup k` onto the
    unitary carrier range of `semiSpin4kIsCompactConnectedSimpleLieGroup k hk`. -/
def semiSpin4kCarrierHom (k : ℕ) (hk : 2 ≤ k) :
    Spin4kGroup k →* carrierRange (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) :=
  (carrierOnto (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)).comp (semiSpin4kCover k)

/-- Finiteness of the central kernel `{1, z_-}` of `semiSpin4kCover k : Spin4kGroup k →*
    SemiSpin4kGroup k` (`2 ≤ k`). -/
theorem semiSpin4kCover_ker_finite {k : ℕ} (hk : 2 ≤ k) :
    ((semiSpin4kCover k).ker : Set (Spin4kGroup k)).Finite := by
  have hc := (semiSpin4kCover_ker_spec k hk).2
  have : Finite (semiSpin4kCover k).ker := Nat.finite_of_card_ne_zero (by omega)
  exact Set.toFinite _

private lemma semiSpin4kCarrierHom_ker_eq {k : ℕ} (hk : 2 ≤ k) :
    (semiSpin4kCarrierHom k hk).ker = (semiSpin4kCover k).ker := by
  have hfaith : Function.Injective
      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ :=
    (semiSpin4kFaithfulGaugeCarrier k hk).faithful
  have honto_inj : Function.Injective
      (carrierOnto (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)) := fun a b hab ↦ by
    have hρ : (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ a =
        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ b :=
      congrArg (fun x : carrierRange (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) ↦
        (x.1.1 : Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ)) hab
    exact hfaith hρ
  ext u
  simp only [semiSpin4kCarrierHom, MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact ⟨fun hu ↦ honto_inj (hu.trans (map_one _).symm), fun hu ↦ by rw [hu, map_one]⟩

/-- Continuity, surjectivity, finite kernel, and `carrierOnto`-compatibility of
    `semiSpin4kCarrierHom k hk`. -/
theorem semiSpin4kCarrierHom_props (k : ℕ) (hk : 2 ≤ k) :
    Continuous (semiSpin4kCarrierHom k hk) ∧
    Function.Surjective (semiSpin4kCarrierHom k hk) ∧
    ((semiSpin4kCarrierHom k hk).ker : Set (Spin4kGroup k)).Finite ∧
    ∀ u : Spin4kGroup k,
      semiSpin4kCarrierHom k hk u =
        carrierOnto (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) (semiSpin4kCover k u) :=
  ⟨(carrierOntoCont _).comp (continuous_semiSpin4kCover k),
    (carrierOntoSurj _).comp (surjective_semiSpin4kCover k),
    by rw [semiSpin4kCarrierHom_ker_eq hk]; exact semiSpin4kCover_ker_finite hk,
    fun _ ↦ rfl⟩

/-- **Sheet-Tamed `Spin(4k)` Collar-Only Hypothesis (`SheetTamedSpin4kCollarOnlyHyp`):**
    Routes `Spin(4k)` (`2 ≤ k`) Dirac `S_+ ⊕ S_-` → chiral `S_+` transfer along the central
    double
    cover `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k` (`ker = {1, z_-}`), completely
    retiring **BOTH** coincident-point `plaqQuarticDefectVar → 0` **AND** the `t ∈ [0, 1]`
    bad-event
    tail field of `PureSpin4kCollarOnlyHyp`. -/
def SheetTamedSpin4kCollarOnlyHyp (k : ℕ) (hk : 2 ≤ k) (ℓ_conf : ℝ) : Prop :=
  CollarOnlyBridgeIIHyp (spin4kDiracFaithfulCarrier k hk)
    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)
    (semiSpin4kCover k) (semiSpin4kCarrierHom k hk)
    (continuous_semiSpin4kCover k)
    (semiSpin4kCarrierHom_props k hk).1
    (semiSpin4kCarrierHom_props k hk).2.1
    (semiSpin4kCover_ker_finite hk)
    (semiSpin4kCarrierHom_props k hk).2.2.1
    ℓ_conf

private lemma mat_eq_of_forall_exp_eq_cogs {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hall : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) :
    X = Y := by
  let t : ℝ := 1 / (10 * (frobNorm X + frobNorm Y + 1))
  have hden : 0 < 10 * (frobNorm X + frobNorm Y + 1) := by
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have ht_pos : 0 < t := one_div_pos.mpr hden
  have htX : frobNorm (t • X) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have htY : frobNorm (t • Y) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg X, frobNorm_nonneg Y]
  have hlip := (exp_biLipschitz_tenth htX htY).1
  rw [hall t, sub_self, frobNorm_zero, ← smul_sub, frobNorm_smul] at hlip
  have h0 : |t| * frobNorm (X - Y) = 0 :=
    le_antisymm (by linarith) (mul_nonneg (abs_nonneg t) (frobNorm_nonneg _))
  exact sub_eq_zero.mp
    (frobNorm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (abs_ne_zero.mpr ht_pos.ne')))

private lemma sum_sq_pullback_choose_basis_eq_cogs {d d_sc : ℕ}
    {S₁ S₂ : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)} (hS : S₁ = S₂)
    (f₁ : S₁ → Matrix (Fin d_sc) (Fin d_sc) ℂ)
    (f₂ : S₂ → Matrix (Fin d_sc) (Fin d_sc) ℂ)
    (hf : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (h1 : M ∈ S₁) (h2 : M ∈ S₂),
      f₁ ⟨M, h1⟩ = f₂ ⟨M, h2⟩) :
    (∑ i : Fin (Module.finrank ℝ S₁),
        (f₁ (Classical.choose (exists_frobOrthonormal_basis S₁) i)) ^ 2) =
      ∑ i : Fin (Module.finrank ℝ S₂),
        (f₂ (Classical.choose (exists_frobOrthonormal_basis S₂) i)) ^ 2 := by
  subst hS
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v := Classical.choose (exists_frobOrthonormal_basis S₁) i
  rw [hf v.1 v.2 v.2]

private lemma spin4k_semiSpin4k_rep_and_wilsonPlaq_eq (k : ℕ) (hk : 2 ≤ k) (u : Spin4kGroup k) :
    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ (semiSpin4kCover k u) =
      (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ u ∧
    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq (semiSpin4kCover k u) =
      (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq u := by
  have hρ : (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ (semiSpin4kCover k u)
      =
      (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ u := by
    unfold semiSpin4kIsCompactConnectedSimpleLieGroup transportSimpleLieGroupOfMulEquiv
      centralQuotientIsCompactConnectedSimpleLieGroup semiSpin4kCover
      spin4kIsCompactConnectedSimpleLieGroup
    rfl
  refine ⟨hρ, ?_⟩
  change charPlaq (SemiSpin4kGroup k)
      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep (semiSpin4kCover k u) =
    charPlaq (Spin4kGroup k) (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep u
  unfold charPlaq ContUnitaryRep.char
  rw [hρ]
  rfl

private lemma ymExpect4D_and_siteCorr_pullback_hom_cogs
    {G₁ G₂ : Type}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂]
    {d : ℕ} (C₁ : CompactNonAbelianGaugeCarrier G₁ d)
    (C₂ : CompactNonAbelianGaugeCarrier G₂ d)
    (π : G₁ →* G₂) (hπ_cont : Continuous π)
    (hπ_haar : Measure.map π (probHaar G₁) = probHaar G₂)
    (hs : ∀ u : G₁, C₁.wilsonPlaq u = C₂.wilsonPlaq (π u)) :
    (∀ (β : ℝ) (M : ℕ) [NeZero M] {Ψ : (Link4D (cube4 M) → G₂) → ℝ},
        Continuous Ψ →
      ymExpect4D G₁ C₁.wilsonPlaq β (cube4 M) (fun U ↦ Ψ (fun e ↦ π (U e))) =
        ymExpect4D G₂ C₂.wilsonPlaq β (cube4 M) Ψ) ∧
    (∀ (β Z : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      siteCorr C₁.wilsonPlaq β (cube4 M) a (rescaledCubeField C₁ Z β (cube4 M)) n y =
        siteCorr C₂.wilsonPlaq β (cube4 M) a (rescaledCubeField C₂ Z β (cube4 M)) n y) := by
  have hexp : ∀ (β : ℝ) (M : ℕ) [NeZero M] {Ψ : (Link4D (cube4 M) → G₂) → ℝ},
      Continuous Ψ →
      ymExpect4D G₁ C₁.wilsonPlaq β (cube4 M) (fun U ↦ Ψ (fun e ↦ π (U e))) =
        ymExpect4D G₂ C₂.wilsonPlaq β (cube4 M) Ψ := by
    intro β M _ Ψ hΨ
    let mapG : (Link4D (cube4 M) → G₁) → (Link4D (cube4 M) → G₂) := fun U e ↦ π (U e)
    have hmp : MeasurePreserving mapG (linkHaar4D G₁ (cube4 M)) (linkHaar4D G₂ (cube4 M)) := by
      unfold linkHaar4D
      exact MeasureTheory.measurePreserving_pi
        (fun _ : Link4D (cube4 M) ↦ probHaar G₁)
        (fun _ : Link4D (cube4 M) ↦ probHaar G₂)
        (fun _ ↦ ⟨hπ_cont.measurable, hπ_haar⟩)
    have hB₂ := continuous_wilsonBoltzmann4D G₂ (N := cube4 M) C₂.continuous_wilsonPlaq β
    have hboltz : ∀ U : Link4D (cube4 M) → G₁,
        wilsonBoltzmann4D C₁.wilsonPlaq β U = wilsonBoltzmann4D C₂.wilsonPlaq β (mapG U) :=
      fun U ↦ by
        unfold wilsonBoltzmann4D wilsonAction4D
        congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hs]; congr 1
        unfold plaquetteHolonomy4D; dsimp only [mapG]; simp only [map_mul, map_inv]
    have hnum := integral_map hmp.measurable.aemeasurable
      (f := fun V ↦ wilsonBoltzmann4D C₂.wilsonPlaq β V * Ψ V)
      (by rw [hmp.map_eq]; exact (hB₂.mul hΨ).aestronglyMeasurable)
    rw [hmp.map_eq] at hnum
    have hden := integral_map hmp.measurable.aemeasurable
      (f := wilsonBoltzmann4D C₂.wilsonPlaq β)
      (by rw [hmp.map_eq]; exact hB₂.aestronglyMeasurable)
    rw [hmp.map_eq] at hden
    unfold ymExpect4D wilsonPartition4D
    rw [hnum, hden]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun U ↦ by dsimp only; rw [hboltz U])
    · exact integral_congr_ae (Eventually.of_forall fun U ↦ hboltz U)
  refine ⟨hexp, fun β Z M _ a n y ↦ ?_⟩
  have hcell : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G₁),
      plaqCubeCellField C₁.wilsonPlaq z U =
        plaqCubeCellField C₂.wilsonPlaq z (fun e ↦ π (U e)) := fun z U ↦ by
    unfold plaqCubeCellField
    congr 1
    · refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [hs]; congr 1
      unfold plaquetteHolonomy4D; simp only [map_mul, map_inv]
    · rw [hs 1, map_one]
  have hmean : fieldMean C₁.wilsonPlaq β (cube4 M) (plaqCubeCellField C₁.wilsonPlaq) =
      fieldMean C₂.wilsonPlaq β (cube4 M) (plaqCubeCellField C₂.wilsonPlaq) := by
    unfold fieldMean
    have hfn : plaqCubeCellField C₁.wilsonPlaq (0 : Site4D (cube4 M)) =
        fun U ↦ plaqCubeCellField C₂.wilsonPlaq 0 (fun e ↦ π (U e)) :=
      funext (hcell 0)
    rw [hfn, hexp β M (continuous_plaqCubeCellField C₂.continuous_wilsonPlaq 0)]
  have hφ : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G₁),
      rescaledCubeField C₁ Z β (cube4 M) z U =
        rescaledCubeField C₂ Z β (cube4 M) z (fun e ↦ π (U e)) := fun z U ↦ by
    unfold rescaledCubeField aff
    rw [hcell z U, hmean]
  unfold siteCorr siteCorrSites
  let x_y : Fin n → Site4D (cube4 M) := fun i ↦ idxSite (cube4 M) (cellIdx a n y i)
  have hprod : (fun U : Link4D (cube4 M) → G₁ ↦
        ∏ i : Fin n, rescaledCubeField C₁ Z β (cube4 M) (x_y i) U) =
      fun U ↦ ∏ i : Fin n, rescaledCubeField C₂ Z β (cube4 M) (x_y i) (fun e ↦ π (U e)) :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ hφ (x_y i) U
  have hcont₂ : Continuous (fun V : Link4D (cube4 M) → G₂ ↦
      ∏ i : Fin n, rescaledCubeField C₂ Z β (cube4 M) (x_y i) V) :=
    continuous_finsetProd _ fun i _ ↦
      continuous_const.mul ((continuous_plaqCubeCellField C₂.continuous_wilsonPlaq _).sub
        continuous_const)
  change ymExpect4D G₁ C₁.wilsonPlaq β (cube4 M)
      (fun U ↦ ∏ i : Fin n, rescaledCubeField C₁ Z β (cube4 M) (x_y i) U) =
    ymExpect4D G₂ C₂.wilsonPlaq β (cube4 M)
      (fun V ↦ ∏ i : Fin n, rescaledCubeField C₂ Z β (cube4 M) (x_y i) V)
  rw [hprod]
  exact hexp β M hcont₂

private lemma trace_re_mul_sum_sq_cogs {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (f : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    (∑ i : Fin m, (Matrix.trace (A * (f i) ^ 2)).re) =
      (Matrix.trace (A * ∑ i : Fin m, (f i) ^ 2)).re := by
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

private lemma spin4k_semiSpin4k_killingRatio_eq_cogs (k : ℕ) (hk : 2 ≤ k) :
    (∀ Z : (spin4kDiracFaithfulCarrier k hk).lieAlg,
      (coverLieEquiv (spin4kDiracFaithfulCarrier k hk)
        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)
        (semiSpin4kCarrierHom k hk)
        (semiSpin4kCarrierHom_props k hk).1
        (semiSpin4kCarrierHom_props k hk).2.1
        (semiSpin4kCarrierHom_props k hk).2.2.1 Z).1 =
      (coverLieEquiv (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk)
        (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup k hk))
        (carrierOntoCont (spin4kIsCompactConnectedSimpleLieGroup k hk))
        (carrierOntoSurj (spin4kIsCompactConnectedSimpleLieGroup k hk))
        (carrierOntoKerFin (spin4kIsCompactConnectedSimpleLieGroup k hk)) Z).1) ∧
    (∃ Z₀ : (spin4kDiracFaithfulCarrier k hk).lieAlg,
      0 < frobInner Z₀.1 Z₀.1 ∧
      frobInner
        ((coverLieEquiv (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk)
          (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoCont (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoSurj (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoKerFin (spin4kIsCompactConnectedSimpleLieGroup k hk)) Z₀).1)
        ((coverLieEquiv (spin4kDiracFaithfulCarrier k hk)
          (spin4kIsCompactConnectedSimpleLieGroup k hk)
          (carrierOnto (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoCont (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoSurj (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (carrierOntoKerFin (spin4kIsCompactConnectedSimpleLieGroup k hk)) Z₀).1) ≠ 0) ∧
    killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk) := by
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let π_ss := semiSpin4kCarrierHom k hk
  have hp_ss := semiSpin4kCarrierHom_props k hk
  have hrep_w := spin4k_semiSpin4k_rep_and_wilsonPlaq_eq k hk
  have honto_mat : ∀ u : Spin4kGroup k,
      ((π_ss u).1.1 : Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ) =
        ((carrierOnto L_sp u).1.1 : Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ) :=
    fun u ↦ (hrep_w u).1
  let Φ_ss := coverLieEquiv F_dir L_ss π_ss hp_ss.1 hp_ss.2.1 hp_ss.2.2.1
  let Φ_sp := coverLieEquiv F_dir L_sp (carrierOnto L_sp) (carrierOntoCont L_sp)
    (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp)
  have hΦ_ss_p := coverLieEquiv_exp_and_commutator F_dir L_ss π_ss hp_ss.1 hp_ss.2.1 hp_ss.2.2.1
  have hΦ_sp_p := coverLieEquiv_exp_and_commutator F_dir L_sp (carrierOnto L_sp)
    (carrierOntoCont L_sp) (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp)
  have hΦ_mat : ∀ Z : F_dir.lieAlg, (Φ_ss Z).1 = (Φ_sp Z).1 := fun Z ↦ by
    refine mat_eq_of_forall_exp_eq_cogs fun t ↦ ?_
    obtain ⟨g, hg⟩ := F_dir.hLie_exp Z.1 Z.2 t
    have he1 := hΦ_ss_p.1 Z g t hg
    have he2 := hΦ_sp_p.1 Z g t hg
    exact he1.symm.trans ((honto_mat g).trans he2)
  have hdim_pos : 0 < Module.finrank ℝ F_dir.lieAlg := by
    have h3 := F_dir.hLie_dim; omega
  have hex_nz : ∃ Z : F_dir.lieAlg, Z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton F_dir.lieAlg := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have h0 : Module.finrank ℝ F_dir.lieAlg = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨Z₀, hZ₀_ne⟩ := hex_nz
  have hZ₀_mat_ne : Z₀.1 ≠ 0 := fun h ↦ hZ₀_ne (Subtype.ext h)
  have hZ₀_pos : 0 < frobInner Z₀.1 Z₀.1 := by
    rw [frobInner_self_eq_frobNorm_sq]
    exact sq_pos_of_ne_zero fun hn0 ↦ hZ₀_mat_ne (frobNorm_eq_zero.mp hn0)
  have hcR_pos : 0 < F_dir.c_R := F_dir.hc_R_pos
  have hk_ss := hΦ_ss_p.2.2 Z₀ Z₀
  have hk_sp := hΦ_sp_p.2.2 Z₀ Z₀
  change F_dir.c_R * frobInner Z₀.1 Z₀.1 =
    killingRatio L_ss * frobInner (Φ_ss Z₀).1 (Φ_ss Z₀).1 at hk_ss
  change F_dir.c_R * frobInner Z₀.1 Z₀.1 =
    killingRatio L_sp * frobInner (Φ_sp Z₀).1 (Φ_sp Z₀).1 at hk_sp
  have hk_ss' : F_dir.c_R * frobInner Z₀.1 Z₀.1 =
      killingRatio L_ss * frobInner (Φ_sp Z₀).1 (Φ_sp Z₀).1 :=
    hk_ss.trans (congrArg (fun M ↦ killingRatio L_ss * frobInner M M) (hΦ_mat Z₀))
  have hΦZ₀_ne : frobInner (Φ_sp Z₀).1 (Φ_sp Z₀).1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk_sp
    exact (mul_pos hcR_pos hZ₀_pos).ne' hk_sp
  exact ⟨hΦ_mat, ⟨Z₀, hZ₀_pos, hΦZ₀_ne⟩,
      mul_right_cancel₀ hΦZ₀_ne (hk_ss'.symm.trans hk_sp)⟩

private lemma spin4k_semiSpin4k_shift_and_killing_eq_cogs (k : ℕ) (hk : 2 ≤ k) :
    killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier k hk)
      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)
      (semiSpin4kCarrierHom k hk)
      (semiSpin4kCarrierHom_props k hk).1
      (semiSpin4kCarrierHom_props k hk).2.1
      (semiSpin4kCarrierHom_props k hk).2.2.1 =
      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) := by
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let π_ss := semiSpin4kCarrierHom k hk
  have hp_ss := semiSpin4kCarrierHom_props k hk
  have hrep_w := spin4k_semiSpin4k_rep_and_wilsonPlaq_eq k hk
  obtain ⟨hΦ_mat, ⟨Z₀, _, hΦZ₀_ne⟩,
      hkr_eq⟩ := spin4k_semiSpin4k_killingRatio_eq_cogs k hk
  let Φ_ss := coverLieEquiv F_dir L_ss π_ss hp_ss.1 hp_ss.2.1 hp_ss.2.2.1
  let Φ_sp := coverLieEquiv F_dir L_sp (carrierOnto L_sp) (carrierOntoCont L_sp)
    (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp)
  have hrK_eq : killingCouplingRatio F_dir L_ss = killingCouplingRatio F_dir L_sp :=
    congrArg (fun r ↦ F_dir.c_R / r) hkr_eq
  have hcr_eq : carrierRange L_ss = carrierRange L_sp := by
    ext M
    simp only [carrierRange, MonoidHom.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨u, rfl⟩ := surjective_semiSpin4kCover k q
      exact ⟨u, Subtype.ext (hrep_w u).1.symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨semiSpin4kCover k u, Subtype.ext (hrep_w u).1⟩
  let S_ss : Submodule ℝ (Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ) :=
    lieTangent (carrierRange L_ss) (isClosed_carrierRange L_ss)
  let S_sp : Submodule ℝ (Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ) :=
    lieTangent (carrierRange L_sp) (isClosed_carrierRange L_sp)
  have hS_eq : S_ss = S_sp := by
    ext X
    constructor
    · rintro ⟨hsk, hexp⟩
      refine ⟨hsk, fun t ↦ ?_⟩
      have ht := hexp t
      rwa [hcr_eq] at ht
    · rintro ⟨hsk, hexp⟩
      refine ⟨hsk, fun t ↦ ?_⟩
      have ht := hexp t
      rwa [← hcr_eq] at ht
  have hcar_tad_eq : carrierTadpoleScalar L_ss = carrierTadpoleScalar L_sp := by
    unfold carrierTadpoleScalar Aperanton.KillingBasisForceIdentity4D.lieDim
    have hdim_eq : Module.finrank ℝ S_ss = Module.finrank ℝ S_sp := by rw [hS_eq]
    exact congrArg (fun n : ℕ ↦ (n : ℝ) / ((2 ^ (2 * k - 1) : ℕ) : ℝ)) hdim_eq
  have hsymm_eq : ∀ (M : Matrix (Fin (2 ^ (2 * k - 1))) (Fin (2 ^ (2 * k - 1))) ℂ)
      (h1 : M ∈ S_ss) (h2 : M ∈ S_sp),
      (Φ_ss.symm ⟨M, h1⟩).1 = (Φ_sp.symm ⟨M, h2⟩).1 := fun M h1 h2 ↦ by
    have hinj : ∀ A B : F_dir.lieAlg, (Φ_sp A).1 = (Φ_sp B).1 → A = B :=
      fun A B h ↦ Φ_sp.injective (Subtype.ext h)
    have happ : (Φ_sp (Φ_ss.symm ⟨M, h1⟩)).1 = (Φ_sp (Φ_sp.symm ⟨M, h2⟩)).1 := by
      have h1_mat := hΦ_mat (Φ_ss.symm ⟨M, h1⟩)
      have h_ss : (Φ_ss (Φ_ss.symm ⟨M, h1⟩)).1 = M :=
        congrArg Subtype.val (Φ_ss.apply_symm_apply ⟨M, h1⟩)
      have h_sp : (Φ_sp (Φ_sp.symm ⟨M, h2⟩)).1 = M :=
        congrArg Subtype.val (Φ_sp.apply_symm_apply ⟨M, h2⟩)
      exact h1_mat.symm.trans (h_ss.trans h_sp.symm)
    exact congrArg Subtype.val (hinj _ _ happ)
  have hcov_tad_eq : coverTadpoleScalar F_dir L_ss π_ss hp_ss.1 hp_ss.2.1 hp_ss.2.2.1 =
      coverTadpoleScalar F_dir L_sp (carrierOnto L_sp) (carrierOntoCont L_sp)
        (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp) := by
    have h1 := (tadpoleScalars_and_hasenfratzShift_laws F_dir L_ss π_ss
      hp_ss.1 hp_ss.2.1 hp_ss.2.2.1).2.2
    have h2 := (tadpoleScalars_and_hasenfratzShift_laws F_dir L_sp (carrierOnto L_sp)
      (carrierOntoCont L_sp) (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp)).2.2
    let Y_sp : S_sp := Φ_sp Z₀
    have hY_ss_mem : Y_sp.1 ∈ S_ss := hS_eq.symm ▸ Y_sp.2
    let Y_ss : S_ss := ⟨Y_sp.1, hY_ss_mem⟩
    have hY_sq_ne : frobNorm Y_sp.1 ^ 2 ≠ 0 := by
      rwa [← frobInner_self_eq_frobNorm_sq]
    have heq1 : killingCouplingRatio F_dir L_ss *
          (∑ i : Fin (lieDim L_ss),
            (Matrix.trace ((Φ_ss.symm Y_ss).1 ^ 2 *
              ((Φ_ss.symm (canonicalLieBasis L_ss i)).1) ^ 2)).re) =
        coverTadpoleScalar F_dir L_ss π_ss hp_ss.1 hp_ss.2.1 hp_ss.2.2.1 * frobNorm Y_sp.1 ^ 2 :=
      h1 Y_ss
    have heq2 : killingCouplingRatio F_dir L_sp *
          (∑ i : Fin (lieDim L_sp),
            (Matrix.trace ((Φ_sp.symm Y_sp).1 ^ 2 *
              ((Φ_sp.symm (canonicalLieBasis L_sp i)).1) ^ 2)).re) =
        coverTadpoleScalar F_dir L_sp (carrierOnto L_sp) (carrierOntoCont L_sp)
          (carrierOntoSurj L_sp) (carrierOntoKerFin L_sp) * frobNorm Y_sp.1 ^ 2 :=
      h2 Y_sp
    have hC_eq : (∑ i : Fin (lieDim L_ss), ((Φ_ss.symm (canonicalLieBasis L_ss i)).1) ^ 2) =
        ∑ i : Fin (lieDim L_sp), ((Φ_sp.symm (canonicalLieBasis L_sp i)).1) ^ 2 :=
      sum_sq_pullback_choose_basis_eq_cogs hS_eq
        (fun v ↦ (Φ_ss.symm v).1) (fun v ↦ (Φ_sp.symm v).1) hsymm_eq
    have h1_sum := trace_re_mul_sum_sq_cogs ((Φ_ss.symm Y_ss).1 ^ 2)
      (fun i : Fin (lieDim L_ss) ↦ (Φ_ss.symm (canonicalLieBasis L_ss i)).1)
    have h2_sum := trace_re_mul_sum_sq_cogs ((Φ_sp.symm Y_sp).1 ^ 2)
      (fun i : Fin (lieDim L_sp) ↦ (Φ_sp.symm (canonicalLieBasis L_sp i)).1)
    have hY_symm : (Φ_ss.symm Y_ss).1 = (Φ_sp.symm Y_sp).1 := hsymm_eq Y_sp.1 hY_ss_mem Y_sp.2
    have hmat_prod : (Φ_ss.symm Y_ss).1 ^ 2 *
          (∑ i : Fin (lieDim L_ss), ((Φ_ss.symm (canonicalLieBasis L_ss i)).1) ^ 2) =
        (Φ_sp.symm Y_sp).1 ^ 2 *
          (∑ i : Fin (lieDim L_sp), ((Φ_sp.symm (canonicalLieBasis L_sp i)).1) ^ 2) :=
      congrArg₂ (· * ·) (congrArg (· ^ 2) hY_symm) hC_eq
    have hsum_eq : (∑ i : Fin (lieDim L_ss),
          (Matrix.trace ((Φ_ss.symm Y_ss).1 ^ 2 *
            ((Φ_ss.symm (canonicalLieBasis L_ss i)).1) ^ 2)).re) =
        ∑ i : Fin (lieDim L_sp),
          (Matrix.trace ((Φ_sp.symm Y_sp).1 ^ 2 *
            ((Φ_sp.symm (canonicalLieBasis L_sp i)).1) ^ 2)).re :=
      h1_sum.trans ((congrArg (fun M ↦ (Matrix.trace M).re) hmat_prod).trans h2_sum.symm)
    have hlhs_eq := congrArg₂ (· * ·) hrK_eq hsum_eq
    exact mul_right_cancel₀ hY_sq_ne (heq1.symm.trans (hlhs_eq.trans heq2))
  refine ⟨hkr_eq, ?_⟩
  unfold identityHasenfratzShift hasenfratzOneLoopShift
  exact congrArg₂ (· * ·) (congrArg (· / 4) hrK_eq) (congrArg₂ (· -
      ·) hcov_tad_eq hcar_tad_eq)

/-- **`COGS1a` (`spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq` — zero open hypotheses):**
    Across all `Spin(4k)` (`2 ≤ k`), the chiral `S_+` representation factors through the central
    double cover `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k` (`ker = {1, z_-}`,
    `card = 2`) onto faithful `semiSpin4kIsCompactConnectedSimpleLieGroup k hk`, preserving
    **every** continuum / 1-loop / 2-loop invariant (`killingRatio`, `oneLoopBetaSlope4D`,
    `twoLoopBetaSchedule`, `killingCouplingRatio = 1 / 2`, `killingAmplitudeRatio = 1 / 2`,
    `hasenfratzOneLoopShift = identityHasenfratzShift`) and **identically equating (`=`)** all
    `siteCorr` correlators on `Spin4kGroup k` (chiral `S_+`) and `SemiSpin4kGroup k`! -/
theorem spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq (k : ℕ) (hk : 2 ≤ k) :
    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).repDim =
      (spin4kIsCompactConnectedSimpleLieGroup k hk).repDim ∧
    Function.Injective (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ ∧
    (semiSpin4kCover k).ker ≤ Subgroup.center (Spin4kGroup k) ∧
    Nat.card (semiSpin4kCover k).ker = 2 ∧
    Measure.map (semiSpin4kCover k) (probHaar (Spin4kGroup k)) =
      probHaar (SemiSpin4kGroup k) ∧
    (∀ u : Spin4kGroup k,
      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ (semiSpin4kCover k u) =
        (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.rep.ρ u ∧
      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq (semiSpin4kCover k u) =
        (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq u) ∧
    killingRatio (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    oneLoopBetaSlope4D (SemiSpin4kGroup k) (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      oneLoopBetaSlope4D (Spin4kGroup k) (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    (∀ (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ),
      twoLoopBetaSchedule (SemiSpin4kGroup k)
          (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m =
        twoLoopBetaSchedule (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk) =
      killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier k hk)
        (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)
        (semiSpin4kCarrierHom k hk)
        (semiSpin4kCarrierHom_props k hk).1
        (semiSpin4kCarrierHom_props k hk).2.1
        (semiSpin4kCarrierHom_props k hk).2.2.1 =
      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ∧
    (∀ (β Z : ℝ) (M : ℕ) [NeZero M] (a : ℝ) (n : ℕ) (y : SpacetimeN n),
      siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
          β (cube4 M) a
          (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier Z β (cube4 M))
          n y =
        siteCorr (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
          β (cube4 M) a
          (rescaledCubeField (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier Z β
            (cube4 M)) n y) := by
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let F_dir := spin4kDiracFaithfulCarrier k hk
  have hker := semiSpin4kCover_ker_spec k hk
  have hhaar : Measure.map (semiSpin4kCover k) (probHaar (Spin4kGroup k)) =
      probHaar (SemiSpin4kGroup k) :=
    probHaar_map_of_continuous_surjective (semiSpin4kCover k)
      (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k)
  have hrep_w := spin4k_semiSpin4k_rep_and_wilsonPlaq_eq k hk
  obtain ⟨hkr_eq, hsh_eq⟩ := spin4k_semiSpin4k_shift_and_killing_eq_cogs k hk
  have hsl_eq : oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss =
      oneLoopBetaSlope4D (Spin4kGroup k) L_sp := by
    unfold oneLoopBetaSlope4D afOneLoopStep13; rw [hkr_eq]
  have hsch_eq : ∀ (β_cross : ℝ) (δβ : ℕ → ℝ) (m : ℕ),
      twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m =
        twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m := fun β_cross δβ m ↦ by
    unfold twoLoopBetaSchedule; rw [hsl_eq]
  have hrK_eq : killingCouplingRatio F_dir L_ss = killingCouplingRatio F_dir L_sp := by
    unfold killingCouplingRatio; rw [hkr_eq]
  have hamp_eq : killingAmplitudeRatio F_dir L_ss = killingAmplitudeRatio F_dir L_sp := by
    unfold killingAmplitudeRatio
    change ((2 ^ (2 * k) : ℕ) : ℝ) * F_dir.c_R ^ 2 /
        (((2 ^ (2 * k - 1) : ℕ) : ℝ) * (killingRatio L_ss) ^ 2) =
      ((2 ^ (2 * k) : ℕ) : ℝ) * F_dir.c_R ^ 2 /
        (((2 ^ (2 * k - 1) : ℕ) : ℝ) * (killingRatio L_sp) ^ 2)
    rw [hkr_eq]
  have hcorr := (ymExpect4D_and_siteCorr_pullback_hom_cogs
    L_sp.carrier L_ss.carrier (semiSpin4kCover k) (continuous_semiSpin4kCover k) hhaar
    (fun u ↦ (hrep_w u).2.symm)).2
  exact ⟨rfl, (semiSpin4kFaithfulGaugeCarrier k hk).faithful, hker.1, hker.2, hhaar, hrep_w,
    hkr_eq, hsl_eq, hsch_eq, hrK_eq, hamp_eq, hsh_eq, hcorr⟩

/-- **`COGS1b` (`spin4k_sheetTamed_badEvent_unconditional_and_layer3A_transfer`):**
    1. **Unconditional (`0` open hypotheses) `t ∈ [0, 1]` bad-event tail on `Spin(4k)`:** along
       `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k`, the `{1, z_-}`-sheet-tamed
       interpolation has exponential `spqvCutRadius` Peierls bad-event decay across **all**
       `t ∈ [0, 1]` along `twoLoopBetaSchedule`;
    2. **Bad-tail-free `Spin(4k)` Layer-3A transfer:** `SheetTamedSpin4kCollarOnlyHyp k hk ℓ_conf`
       (**zero `plaqQuarticDefectVar` and zero `ε_tail` premises**) implies both global `r_UV =
       ∞`
       (`∀ δ > 0`) correlator transfer and `J2`'s `hlayer3A_transfer` on `(Spin4kGroup k,
       spin4kIsCompactConnectedSimpleLieGroup k hk)` at `identityHasenfratzShift`! -/
theorem spin4k_sheetTamed_badEvent_unconditional_and_layer3A_transfer
    (k : ℕ) (hk : 2 ≤ k) :
    (∀ {ε₀ ℓ_conf : ℝ}, 0 < ε₀ → 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ) (q_pow : ℕ),
          ∃ ε_tail : ℕ → ℝ, (∀ m : ℕ, 0 ≤ ε_tail m) ∧
              Tendsto ε_tail atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (d : ℕ)
              (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
              4 * |canonicalCubeScale
                    (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m| ^ q_pow *
                bridgeIIPlaqSupBound (2 ^ (2 * k))
                  (spin4kIsCompactConnectedSimpleLieGroup k hk).repDim
                  (@Fintype.card (semiSpin4kCover k).ker (semiSpin4kCover_ker_finite hk).fintype)
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                      (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                      (semiSpin4kCover k) (semiSpin4kCover_ker_finite hk).fintype)
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk)) *
                duhamelActionExpect
                  (linkHaar4D (Spin4kGroup k) (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk)))
                  (wilsonAction4D
                    (@sheetTamedCoverPlaq (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _
                      (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                      (semiSpin4kCover k) (semiSpin4kCover_ker_finite hk).fintype
                      (semiSpin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                      (twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap (Spin4kGroup k) (SemiSpin4kGroup k) _ _ _ _ _
                          (2 ^ (2 * k)) (spin4kDiracFaithfulCarrier k hk)
                          (semiSpin4kCover k) (semiSpin4kCover_ker_finite hk).fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m))
                  ((shiftedSpanningCutSetGoodEvent4D (spin4kDiracFaithfulCarrier k hk) ε₀
                      (twoLoopTorusSide M₁ K m) (spqvCutRadius m d) z)ᶜ.indicator
                    fun _ ↦ (1 : ℝ)) t ≤
                ε_tail m / ((d + 1 : ℕ) : ℝ) ^ 6) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      SheetTamedSpin4kCollarOnlyHyp k hk ℓ_conf →
      (∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
            (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) *
              twoLoopBetaSchedule (Spin4kGroup k)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
              identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk))
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                  (canonicalCubeScale
                    (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk))
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                  (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                      (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
      (∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
          (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
            (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) *
              twoLoopBetaSchedule (Spin4kGroup k)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
              identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                (spin4kIsCompactConnectedSimpleLieGroup k hk))
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                  4) →
              |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                    (canonicalCubeScale
                      (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                    (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m)) := by
  have hinv := spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq k hk
  obtain ⟨hdim, hfaith_ss, hcent, _, hhaar, _, hkr, hsl, hsch, hrK, hamp, hsh, hcorr⟩ := hinv
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let hp_ss := semiSpin4kCarrierHom_props k hk
  refine ⟨?_, fun {ℓ_conf} hℓ hcol ↦ ?_⟩
  · intro ε₀ ℓ_conf hε₀ hℓ M₁ _ β_cross hβc δβ hδ_lo hδ_zero K q_pow
    let _ : Fintype (semiSpin4kCover k).ker := (semiSpin4kCover_ker_finite hk).fintype
    obtain ⟨_, _, _, _, _, hpart2⟩ :=
      duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox F_dir L_ss (semiSpin4kCover k)
        (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k) hcent hfaith_ss hε₀
    have hβc_ss : 2 * oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ β_cross := by rwa [hsl]
    have hδ_ss : ∀ m : ℕ, -oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ δβ m :=
      fun m ↦ by rw [hsl]; exact hδ_lo m
    obtain ⟨ε_tl, hnn, hz, hev⟩ := hpart2 hℓ (M₁ := M₁) hβc_ss hδ_ss hδ_zero K
      (identityHasenfratzShift F_dir L_sp) q_pow
    refine ⟨ε_tl, hnn, hz, ?_⟩
    filter_upwards [hev] with m hm t ht d z
    dsimp only [L_ss, L_sp, F_dir] at hm ⊢
    simpa only [hdim, hkr, hsch, hrK] using hm t ht d z
  · have hmain : ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤
            δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
            (killingCouplingRatio F_dir L_sp *
              twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
              identityHasenfratzShift F_dir L_sp)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                  4) →
              |siteCorr L_sp.carrier.wilsonPlaq
                  (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L_sp.carrier
                    (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr F_dir.wilsonPlaq
                  (killingCouplingRatio F_dir L_sp *
                    twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                    identityHasenfratzShift F_dir L_sp)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_dir
                    (killingAmplitudeRatio F_dir L_sp *
                      canonicalCubeScale F_dir.c_R (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_dir L_sp *
                      twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                      identityHasenfratzShift F_dir L_sp)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
      intro M₁ _ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold
      have hβc_ss : 2 * oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ β_cross := by rwa [hsl]
      have hδ_ss : ∀ m : ℕ, -oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ δβ m :=
        fun m ↦ by rw [hsl]; exact hδ_lo m
      have hcold_ss : ∀ m : ℕ,
          swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
            (killingCouplingRatio F_dir L_ss *
              twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m +
              hasenfratzOneLoopShift F_dir L_ss (semiSpin4kCarrierHom k hk)
                hp_ss.1 hp_ss.2.1 hp_ss.2.2.1)
            (dyadicConfBase M₁ m) ≤ 1 / 80 := fun m ↦ by
        rw [hrK, hsch, hsh]; exact hcold m
      obtain ⟨r_UV, hr_pos, htr_ss⟩ := hlayer3A_transfer_of_collarOnlyBridgeII F_dir L_ss
        (semiSpin4kCover k) (semiSpin4kCarrierHom k hk)
        (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k) hcent hhaar
        hp_ss.1 hp_ss.2.1 (semiSpin4kCover_ker_finite hk) hp_ss.2.2.1 hp_ss.2.2.2
        hfaith_ss hℓ hcol hβc_ss hδ_ss hδ_zero K hK_top hcold_ss
      refine ⟨r_UV, hr_pos, fun {n} hn {δ} hδ hδr ↦ ?_⟩
      obtain ⟨ε_seq, hε0, hev⟩ := htr_ss hn hδ hδr
      refine ⟨ε_seq, hε0, ?_⟩
      filter_upwards [hev] with m hm y hy_sh hy_bl
      have : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      have hc_eq := hcorr (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
        (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
        (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m) n y
      dsimp only [L_ss, L_sp, F_dir, hp_ss] at hm hc_eq ⊢
      rw [hc_eq]
      simpa only [hkr, hsch, hrK, hamp, hsh] using hm y hy_sh hy_bl
    refine ⟨fun {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ⦃n⦄ hn
        {δ} hδ ↦ ?_,
      hmain⟩
    have : NeZero M₁ := iM₁
    obtain ⟨r_UV, hr_pos, h3A⟩ := hmain (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold
    by_cases hle : δ ≤ r_UV
    · exact h3A hn hδ hle
    · have hlt : r_UV < δ := lt_of_not_ge hle
      obtain ⟨ε_seq, hε0, hev⟩ := h3A hn hr_pos le_rfl
      refine ⟨ε_seq, hε0, ?_⟩
      filter_upwards [hev] with m hm y hy_sh hy_bl
      have hy_r : y ∈ offDiagShell4D n r_UV := fun i j hij ↦
        (pow_le_pow_left₀ hr_pos.le hlt.le 2).trans (hy_sh i j hij)
      exact hm y hy_r hy_bl

/-!
## Section 2 (`COGS2`): Exact Killing-Cancellation Decomposition & Unconditional
`O((log β)^4 / β^2)` Variance of `bridgeIIPlaqActionDiff`, Near-Zone Elimination, &
Growing-Radius Combes–Thomas Collar Reduction
-/

/-- Slowly diverging near-zone lattice radius `⌊m^{1/16}⌋ + 4` balancing unconditional near-zone
    Cauchy–Schwarz (`(cogsNearRadius m)^6 * O((log m)^2 / m) = O((log m)^2 / √m) → 0`) against
    diverging far-zone collar radius `R = d_p / 2 ≥ cogsNearRadius m / 2 → +∞`. -/
def cogsNearRadius (m : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) + 4

private lemma cogsNearRadius_bounds_and_tendsto :
    (∀ m : ℕ, 4 ≤ cogsNearRadius m) ∧
    (∀ m : ℕ, (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) ^ 12 ≤ m) ∧
    (∀ m : ℕ, m + 1 ≤ 676 * (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) + 1) ^ 16) ∧
    Tendsto cogsNearRadius atTop atTop := by
  have hge4 : ∀ m : ℕ, 4 ≤ cogsNearRadius m := fun m ↦ by unfold cogsNearRadius; omega
  have hpow16 : ∀ m : ℕ, (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) ^ 16 ≤ m := fun m ↦
      by
    set s₁ := Nat.sqrt m
    set s₂ := Nat.sqrt s₁
    set s₃ := Nat.sqrt s₂
    set s := Nat.sqrt s₃
    have h4 : s ^ 2 ≤ s₃ := by rw [sq]; exact Nat.sqrt_le s₃
    have h3 : s₃ ^ 2 ≤ s₂ := by rw [sq]; exact Nat.sqrt_le s₂
    have h2 : s₂ ^ 2 ≤ s₁ := by rw [sq]; exact Nat.sqrt_le s₁
    have h1 : s₁ ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
    calc s ^ 16 = (((s ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (((s₃) ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left h4 2) 2) 2
      _ ≤ ((s₂) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
      _ ≤ (s₁) ^ 2 := Nat.pow_le_pow_left h2 2
      _ ≤ m := h1
  have hpow12 : ∀ m : ℕ, (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) ^ 12 ≤ m := fun m ↦
      by
    set s := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))
    by_cases hs0 : s = 0
    · rw [hs0]; norm_num
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hs0)
        (by decide : 12 ≤ 16)).trans (hpow16 m)
  have hup16 : ∀ m : ℕ,
      m + 1 ≤ 676 * (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) + 1) ^ 16 := fun m ↦ by
    set s₁ := Nat.sqrt m
    set s₂ := Nat.sqrt s₁
    set s₃ := Nat.sqrt s₂
    set s := Nat.sqrt s₃
    have u4 : s₃ < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt s₃
    have u3 : s₂ < (s₃ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt s₂
    have u2 : s₁ < (s₂ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt s₁
    have u1 : m < (s₁ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
    have p0 : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow 2 (s + 1) (Nat.succ_pos s)
    have b3 : s₃ + 1 ≤ 2 * (s + 1) ^ 2 := by omega
    have b2 : s₂ + 1 ≤ 5 * (s + 1) ^ 4 := by
      have q := Nat.pow_le_pow_left b3 2
      have eqq : (2 * (s + 1) ^ 2) ^ 2 = 4 * (s + 1) ^ 4 := by ring
      have p4 : 1 ≤ (s + 1) ^ 4 := Nat.one_le_pow 4 (s + 1) (Nat.succ_pos s)
      omega
    have b1 : s₁ + 1 ≤ 26 * (s + 1) ^ 8 := by
      have q := Nat.pow_le_pow_left b2 2
      have eqq : (5 * (s + 1) ^ 4) ^ 2 = 25 * (s + 1) ^ 8 := by ring
      have p8 : 1 ≤ (s + 1) ^ 8 := Nat.one_le_pow 8 (s + 1) (Nat.succ_pos s)
      omega
    have bm : m + 1 ≤ 676 * (s + 1) ^ 16 := by
      have q := Nat.pow_le_pow_left b1 2
      have eqq : (26 * (s + 1) ^ 8) ^ 2 = 676 * (s + 1) ^ 16 := by ring
      omega
    exact bm
  refine ⟨hge4, hpow12, hup16, Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B ^ 16, fun m hm ↦
      ?_⟩⟩
  unfold cogsNearRadius
  have h1 : B ^ 8 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by
    calc B ^ 8 * B ^ 8 = B ^ 16 := by ring
      _ ≤ m := hm)
  have h2 : B ^ 4 ≤ Nat.sqrt (Nat.sqrt m) := Nat.le_sqrt.mpr (by
    calc B ^ 4 * B ^ 4 = B ^ 8 := by ring
      _ ≤ Nat.sqrt m := h1)
  have h3 : B ^ 2 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt m)) := Nat.le_sqrt.mpr (by
    calc B ^ 2 * B ^ 2 = B ^ 4 := by ring
      _ ≤ Nat.sqrt (Nat.sqrt m) := h2)
  have h4 : B ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact h3)
  omega

private lemma duhamelActionExpect_eq_ymExpect4D_bridge_cogs
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (s₀ s₁ : G_sc → ℝ) (β₀ β₁ t : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (f : (Link4D N → G_sc) → ℝ) :
    duhamelActionExpect (linkHaar4D G_sc N)
        (wilsonAction4D s₀ β₀) (wilsonAction4D s₁ β₁) f t =
      ymExpect4D G_sc (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 N f := by
  have hact : ∀ U : Link4D N → G_sc,
      (1 - t) * wilsonAction4D s₀ β₀ U + t * wilsonAction4D s₁ β₁ U =
        wilsonAction4D (duhamelBridgePlaq s₀ s₁ β₀ β₁ t) 1 U := fun U ↦ by
    unfold wilsonAction4D duhamelBridgePlaq
    rw [one_mul, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
  unfold duhamelActionExpect duhamelActionPartition ymExpect4D wilsonPartition4D wilsonBoltzmann4D
  simp_rw [hact]

private lemma ymExpect4D_indicator_mul_le_sqrt_sq_cogs
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E)
    {f g : (Link4D N → G) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |ymExpect4D G s β N (E.indicator fun U ↦ f U * g U)| ≤
      Real.sqrt (ymExpect4D G s β N (fun U ↦ (f U) ^ 2)) *
        Real.sqrt (ymExpect4D G s β N (fun U ↦ (g U) ^ 2)) := by
  set A : ℝ := ymExpect4D G s β N (fun U ↦ (f U) ^ 2)
  set B : ℝ := ymExpect4D G s β N (fun U ↦ (g U) ^ 2)
  have hA_nn : 0 ≤ A := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N
    fun U ↦ sq_nonneg (f U)
  have hB_nn : 0 ≤ B := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N
    fun U ↦ sq_nonneg (g U)
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hBw := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hw_pos : ∀ U : Link4D N → G, 0 < wilsonBoltzmann4D s β U := fun _ ↦ by
    unfold wilsonBoltzmann4D; exact Real.exp_pos _
  have hseq : ∀ k : ℕ,
      |ymExpect4D G s β N (E.indicator fun U ↦ f U * g U)| ≤
        Real.sqrt (A + ((k + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt (B + ((k +
            1 : ℕ) : ℝ)⁻¹) := fun k ↦ by
    set ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    set a : ℝ := Real.sqrt (A + ε)
    set b : ℝ := Real.sqrt (B + ε)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
    have ha_sq : a ^ 2 = A + ε := Real.sq_sqrt (by linarith)
    have hb_sq : b ^ 2 = B + ε := Real.sq_sqrt (by linarith)
    let maj : (Link4D N → G) → ℝ := fun U ↦ b ^ 2 * (f U) ^ 2 + a ^ 2 * (g U) ^ 2
    have hmaj_c : Continuous maj :=
      (continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hg.pow 2))
    have hpt : ∀ U : Link4D N → G,
        2 * a * b * |E.indicator (fun V ↦ f V * g V) U| ≤ maj U := fun U ↦ by
      have hprod_le : |E.indicator (fun V ↦ f V * g V) U| ≤ |f U| * |g U| := by
        by_cases hU : U ∈ E
        · rw [Set.indicator_of_mem hU, abs_mul]
        · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
      have h1 : 2 * a * b * |E.indicator (fun V ↦ f V * g V) U| ≤
          2 * a * b * (|f U| * |g U|) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      have hsq : 0 ≤ (b * |f U| - a * |g U|) ^ 2 := sq_nonneg _
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
      dsimp only [maj]
      linarith
    have hi_ind : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
          E.indicator (fun V ↦ f V * g V) U) (linkHaar4D G N) := by
      have hfg_int : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (|f U| * |g U|))
          (linkHaar4D G N) :=
        (hBw.mul (hf.abs.mul hg.abs)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      refine hfg_int.mono'
        (hBw.aestronglyMeasurable.mul
          ((hf.mul hg).measurable.indicator hE).aestronglyMeasurable)
        (Eventually.of_forall fun U ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
      refine mul_le_mul_of_nonneg_left ?_ (hw_pos U).le
      by_cases hU : U ∈ E
      · rw [Set.indicator_of_mem hU, abs_mul]
      · rw [Set.indicator_of_notMem hU, abs_zero]; positivity
    have hi_maj : Integrable (fun U ↦ wilsonBoltzmann4D s β U * maj U) (linkHaar4D G N) :=
      (hBw.mul hmaj_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : 2 * a * b * |ymExpect4D G s β N (E.indicator fun U ↦ f U * g U)| ≤
        ymExpect4D G s β N maj := by
      unfold ymExpect4D
      rw [abs_div, abs_of_pos hZ_pos, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      have hn1 : 2 * a * b * |∫ U, wilsonBoltzmann4D s β U *
            E.indicator (fun V ↦ f V * g V) U ∂(linkHaar4D G N)| ≤
          ∫ U, 2 * a * b * (wilsonBoltzmann4D s β U *
            |E.indicator (fun V ↦ f V * g V) U|) ∂(linkHaar4D G N) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc |∫ U, wilsonBoltzmann4D s β U * E.indicator (fun V ↦ f V *
                g V) U ∂(linkHaar4D G N)|
            ≤ ∫ U, ‖wilsonBoltzmann4D s β U *
                E.indicator (fun V ↦ f V * g V) U‖ ∂(linkHaar4D G N) := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ = ∫ U, wilsonBoltzmann4D s β U *
                |E.indicator (fun V ↦ f V * g V) U| ∂(linkHaar4D G N) :=
              integral_congr_ae (Eventually.of_forall fun U ↦ by
                dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)])
      exact hn1.trans (integral_mono (hi_ind.norm.const_mul (2 * a * b) |>.congr
        (Eventually.of_forall fun U ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]))
        hi_maj fun U ↦ by
          calc 2 * a * b * (wilsonBoltzmann4D s β U * |E.indicator (fun V ↦ f V * g V) U|)
              = wilsonBoltzmann4D s β U * (2 * a * b * |E.indicator (fun V ↦ f V * g V) U|) := by
                ring
            _ ≤ wilsonBoltzmann4D s β U * maj U :=
                mul_le_mul_of_nonneg_left (hpt U) (hw_pos U).le)
    have hexp_maj : ymExpect4D G s β N maj = b ^ 2 * A + a ^ 2 * B := by
      dsimp only [maj, A, B]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N
          (F := fun U ↦ b ^ 2 * (f U) ^ 2) (F' := fun U ↦ a ^ 2 * (g U) ^ 2)
          (continuous_const.mul (hf.pow 2)) (continuous_const.mul (hg.pow 2)),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    have hrhs_le : b ^ 2 * A + a ^ 2 * B ≤ (2 * a * b) * (a * b) := by
      have h1 : b ^ 2 * A ≤ b ^ 2 * (A +
          ε) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg b)
      have h2 : a ^ 2 * B ≤ a ^ 2 * (B +
          ε) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
      rw [← ha_sq] at h1
      rw [← hb_sq] at h2
      linarith
    exact le_of_mul_le_mul_left (hint_le.trans (hexp_maj.le.trans hrhs_le)) (by positivity)
  have hinv0 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by push_cast; rw [one_div]
  have htendA : Tendsto (fun k : ℕ ↦ Real.sqrt (A + ((k + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (Real.sqrt A)) := by
    have h1 : Tendsto (fun k : ℕ ↦ A + ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (A + 0)) :=
      tendsto_const_nhds.add hinv0
    rw [add_zero] at h1
    exact (Real.continuous_sqrt.tendsto A).comp h1
  have htendB : Tendsto (fun k : ℕ ↦ Real.sqrt (B + ((k + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (Real.sqrt B)) := by
    have h1 : Tendsto (fun k : ℕ ↦ B + ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (B + 0)) :=
      tendsto_const_nhds.add hinv0
    rw [add_zero] at h1
    exact (Real.continuous_sqrt.tendsto B).comp h1
  exact ge_of_tendsto (htendA.mul htendB) (Eventually.of_forall hseq)

private lemma twoSheet_plaq_diff_cogs
    {G_sc H : Type} [Group G_sc] [TopologicalSpace G_sc]
    [IsTopologicalGroup G_sc] [CompactSpace G_sc] [Group H]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π : G_sc →* H) [Fintype π.ker]
    {w : G_sc} (hw : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ centralKernelPlaqGap F_sc π / 4)
    {z : π.ker} (hz_ne1 : z ≠ 1) :
    F_sc.wilsonPlaq (z.1 * w) - F_sc.wilsonPlaq w ≤ -(centralKernelPlaqGap F_sc π / 2) := by
  classical
  set δ_Z := centralKernelPlaqGap F_sc π
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  let u := z.1 * w
  by_contra hnot_le
  have hgt : 0 < (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w) + δ_Z / 2 := by
    linarith [not_le.mp hnot_le]
  set Δ : ℝ := F_sc.wilsonPlaq u - F_sc.wilsonPlaq w
  set C_k : ℝ := ((Fintype.card π.ker - 1 : ℕ) : ℝ)
  have hCk_nn : 0 ≤ C_k := Nat.cast_nonneg _
  have h2C_pos : 0 < 2 * C_k + 1 := by positivity
  set L_c : ℝ := Real.log (2 * C_k + 1)
  set α₀ : ℝ := max 0 (max (L_c / (δ_Z / 2)) ((L_c + 1) / (Δ + δ_Z / 2)))
  have hα₀_nn : 0 ≤ α₀ := le_max_left _ _
  have hα₀_1 : L_c / (δ_Z / 2) ≤ α₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hα₀_2 : (L_c + 1) / (Δ + δ_Z / 2) ≤
      α₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h1_ne_zinv : (1 : π.ker) ≠ z⁻¹ := fun h1 ↦ hz_ne1 (inv_eq_one.mp h1.symm)
  let E₀ : ℝ := Real.exp (α₀ * F_sc.wilsonPlaq w)
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hpair_le : E₀ * (1 + Real.exp (α₀ * Δ)) ≤
      ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) := by
    let s2 : Finset π.ker := {1, z⁻¹}
    have hs2_le : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) ≤
        ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hs2_eq : ∑ z' ∈ s2, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) =
        E₀ + Real.exp (α₀ * F_sc.wilsonPlaq u) := by
      dsimp only [s2, E₀, u]
      rw [Finset.sum_pair h1_ne_zinv, Subgroup.coe_one, inv_one, one_mul,
        Subgroup.coe_inv, inv_inv]
    have hmul_eq : E₀ * (1 + Real.exp (α₀ * Δ)) =
        E₀ + Real.exp (α₀ * F_sc.wilsonPlaq u) := by
      dsimp only [E₀, Δ]; rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
    linarith
  have hden0_pos : 0 < ∑ z' : π.ker, Real.exp (α₀ * F_sc.wilsonPlaq (z'.1⁻¹ * w)) :=
    lt_of_lt_of_le (mul_pos hE₀_pos (by positivity)) hpair_le
  have hsw0_pos : 0 < sheetWeight F_sc π α₀ w := div_pos hE₀_pos hden0_pos
  have hsw0_le : sheetWeight F_sc π α₀ w ≤ (1 + Real.exp (α₀ * Δ))⁻¹ := by
    have h1 : sheetWeight F_sc π α₀ w ≤ E₀ / (E₀ * (1 + Real.exp (α₀ * Δ))) :=
      div_le_div_of_nonneg_left hE₀_pos.le (mul_pos hE₀_pos (by positivity)) hpair_le
    exact h1.trans_eq (by field_simp [hE₀_pos.ne'])
  have hlog_lo := (hlog_bd.2.1 hα₀_nn w hw).1
  have hlog_hi : Real.log (sheetWeight F_sc π α₀ w) ≤ -Real.log (1 + Real.exp (α₀ * Δ)) :=
    (Real.log_le_log hsw0_pos hsw0_le).trans_eq (Real.log_inv _)
  have hlog_le_t : Real.log (1 + Real.exp (α₀ * Δ)) ≤
      C_k * Real.exp (-(α₀ * (δ_Z / 2))) := by linarith
  set t₀ : ℝ := C_k * Real.exp (-(α₀ * (δ_Z / 2)))
  have hexp_t₀ : 1 + Real.exp (α₀ * Δ) ≤ Real.exp t₀ := by
    have h := Real.exp_le_exp.mpr hlog_le_t
    rwa [Real.exp_log (by positivity)] at h
  have hLc_le : L_c ≤ α₀ * (δ_Z / 2) := (div_le_iff₀ (half_pos hδZ_pos)).mp hα₀_1
  have h2C_le : 2 * C_k + 1 ≤ Real.exp (α₀ * (δ_Z / 2)) :=
    (Real.exp_log h2C_pos).symm.le.trans (Real.exp_le_exp.mpr hLc_le)
  have ht₀_half : t₀ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right h2C_le (Real.exp_pos (-(α₀ * (δ_Z / 2)))).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hnonneg_e : 0 ≤ Real.exp (-(α₀ * (δ_Z / 2))) := (Real.exp_pos _).le
    dsimp only [t₀]; linarith
  have hexp_2t : Real.exp t₀ ≤ 1 + 2 * t₀ := by
    have h1mt : 1 - t₀ ≤ Real.exp (-t₀) := by linarith [Real.add_one_le_exp (-t₀)]
    have hm1 := mul_le_mul_of_nonneg_right h1mt (Real.exp_pos t₀).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm1
    have ht₀_nn : 0 ≤ t₀ := mul_nonneg hCk_nn (Real.exp_pos _).le
    nlinarith
  have hΔ_2t : Real.exp (α₀ * Δ) ≤ 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) := by
    dsimp only [t₀] at hexp_t₀ hexp_2t; linarith
  have hsum_2C : Real.exp (α₀ * (Δ + δ_Z / 2)) ≤ 2 * C_k := by
    have hm2 := mul_le_mul_of_nonneg_right hΔ_2t (Real.exp_pos (α₀ * (δ_Z / 2))).le
    have lhs_eq : Real.exp (α₀ * Δ) * Real.exp (α₀ * (δ_Z / 2)) =
        Real.exp (α₀ * (Δ + δ_Z / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have rhs_eq : 2 * C_k * Real.exp (-(α₀ * (δ_Z / 2))) *
          Real.exp (α₀ * (δ_Z / 2)) = 2 * C_k := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hLc1_le : L_c + 1 ≤ α₀ * (Δ + δ_Z / 2) := (div_le_iff₀ hgt).mp hα₀_2
  have hgt_2C : 2 * C_k + 1 < Real.exp (α₀ * (Δ + δ_Z / 2)) := by
    calc 2 * C_k + 1 = Real.exp L_c := (Real.exp_log h2C_pos).symm
      _ < Real.exp (L_c + 1) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ Real.exp (α₀ * (Δ + δ_Z / 2)) := Real.exp_le_exp.mpr hLc1_le
  linarith

/-- **`COGS2a` (`bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity` — `0` open
    hypotheses):**
    1. **Exact Global Killing-Cancellation Decomposition:** For `β_G ≠ 0`, at `β_sc =
       killingCouplingRatio F_sc L * β_G + Δβ`, subtracting the deterministic vacuum constant
       `β_G * L.repDim - β_sc * d_sc` from `bridgeIIPlaqActionDiff` cancels the `O(β_G *
       ‖X‖²)`
       quadratic part **identically on all of `G_sc`**, leaving `β_G * L.repDim * killingRatio L *
       singlePlaqQuarticDefect F_sc L π_G 1 u + Δβ * (d_sc - F_sc.wilsonPlaq u) + Real.log
       (sheetWeight F_sc π_G α u)`;
    2. **Global Log-Sheet-Weight Ceiling:** `|Real.log (sheetWeight F_sc π_G α u)| ≤
       Real.log (Fintype.card π_G.ker) + 2 * d_sc * α` for all `0 ≤ α` and `u : G_sc`;
    3. **Identity-Sheet Small-Field Coercivity:** When `Function.Injective L.carrier.rep.ρ`, there
       exists `0 < c_coerc ≤ killingCouplingRatio F_sc L` such that on `(d_sc : ℝ) -
       F_sc.wilsonPlaq
       u ≤ centralKernelPlaqGap F_sc π_G / 4`, `c_coerc * (d_sc - F_sc.wilsonPlaq u) ≤ L.repDim
       -
       L.carrier.wilsonPlaq (π_G u)` (and `≤ L.repDim - sheetTamedCoverPlaq ...` for `0 < β_G,
       0 ≤ α`);
    4. **Lie-Algebra Small-Field Quartic Bound (`SFLC1` weld):** On `U ∈ globalPlaqSmallFieldEvent
       F_sc ε₀ M` (`0 < ε₀`, in particular `U = faithfulExpConfig F_sc B`), every plaquette
       holonomy
       satisfies `‖F_sc.rep.ρ (U_p) - 1‖_F < √(2 * ε₀)` (`SFLC1a`) and
       `|cubeQuarticDefectField F_sc
       L π_G a z U| ≤ |a|⁻¹ ^ 4 * C_q * ε₀ ^ 2`. -/
theorem bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u)) :
    (∀ {β_G : ℝ}, β_G ≠ 0 → ∀ (α Δβ : ℝ) (u : G_sc),
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
          (killingCouplingRatio F_sc L * β_G + Δβ) u -
        (β_G * (L.repDim : ℝ) - (killingCouplingRatio F_sc L * β_G + Δβ) * (d_sc : ℝ)) =
      β_G * (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u +
        Δβ * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
        Real.log (sheetWeight F_sc π_G α u)) ∧
    (∀ {α : ℝ}, 0 ≤ α → ∀ (u : G_sc),
      |Real.log (sheetWeight F_sc π_G α u)| ≤
        Real.log (Fintype.card π_G.ker : ℝ) + 2 * (d_sc : ℝ) * α) ∧
    (Function.Injective L.carrier.rep.ρ →
      ∃ c_coerc : ℝ, 0 < c_coerc ∧ c_coerc ≤ killingCouplingRatio F_sc L ∧
        ∀ (u : G_sc),
          (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ centralKernelPlaqGap F_sc π_G / 4 →
          c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
              (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) ∧
            (∀ {β_G α : ℝ}, 0 < β_G → 0 ≤ α →
              c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
                (L.repDim : ℝ) -
                  sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α u)) ∧
    (∃ C_q : ℝ, 0 < C_q ∧
      ∀ {M : ℕ} [NeZero M] {ε₀ : ℝ}, 0 < ε₀ →
        ∀ {U : Link4D (cube4 M) → G_sc}, U ∈ globalPlaqSmallFieldEvent F_sc ε₀ M →
          (∀ p : Plaquette4D (cube4 M),
            frobNorm (F_sc.rep.ρ (plaquetteHolonomy4D U p) - 1) < Real.sqrt (2 * ε₀)) ∧
          ∀ (a : ℝ) (z : Site4D (cube4 M)),
            |cubeQuarticDefectField F_sc L π_G a z U| ≤ |a|⁻¹ ^ 4 * C_q * ε₀ ^ 2) := by
  have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hlaws := faithful_wilsonPlaq_laws F_sc
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Exact algebraic Killing-cancellation decomposition
    intro β_G hβ0 α Δβ u
    unfold bridgeIIPlaqActionDiff sheetTamedCoverPlaq singlePlaqQuarticDefect
      killingAmplitudeRatio killingCouplingRatio
    field_simp [hβ0, hd_sc_pos.ne', hd_G_pos.ne', hcR_pos.ne', hkL_pos.ne']
    ring
  · -- Part 2: Global log-sheet-weight bound
    intro α hα u
    unfold sheetWeight
    have hnum_pos : 0 < Real.exp (α * F_sc.wilsonPlaq u) := Real.exp_pos _
    have hle_sum : Real.exp (α * F_sc.wilsonPlaq u) ≤
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
      have h1 : Real.exp (α * F_sc.wilsonPlaq u) =
          Real.exp (α * F_sc.wilsonPlaq ((1 : π_G.ker).1⁻¹ * u)) := by simp
      rw [h1]
      exact Finset.single_le_sum
        (f := fun z : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 1)
    have hden_pos : 0 < ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) :=
      lt_of_lt_of_le hnum_pos hle_sum
    have hsw_pos : 0 < Real.exp (α * F_sc.wilsonPlaq u) /
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) :=
      div_pos hnum_pos hden_pos
    have hsw_le1 : Real.exp (α * F_sc.wilsonPlaq u) /
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) ≤ 1 :=
      (div_le_one hden_pos).mpr hle_sum
    have hlog_nonpos : Real.log (Real.exp (α * F_sc.wilsonPlaq u) /
        ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) ≤ 0 :=
      Real.log_nonpos hsw_pos.le hsw_le1
    have hcard_pos : (1 : ℝ) ≤ (Fintype.card π_G.ker : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := π_G.ker)
    have hsum_hi : (∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) ≤
        ((Fintype.card π_G.ker : ℝ) * Real.exp (2 * (d_sc : ℝ) * α)) *
          Real.exp (α * F_sc.wilsonPlaq u) := by
      have hterm : ∀ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) ≤
          Real.exp (2 * (d_sc : ℝ) * α) * Real.exp (α * F_sc.wilsonPlaq u) := fun z ↦ by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : F_sc.wilsonPlaq (z.1⁻¹ * u) ≤ (d_sc : ℝ) :=
          le_of_abs_le (hlaws.2.2.2.2.2.1 _)
        have h2 : -(d_sc : ℝ) ≤ F_sc.wilsonPlaq u := neg_le_of_abs_le (hlaws.2.2.2.2.2.1 u)
        nlinarith
      calc (∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
          ≤ ∑ _z : π_G.ker, Real.exp (2 * (d_sc : ℝ) * α) * Real.exp (α *
              F_sc.wilsonPlaq u) :=
            Finset.sum_le_sum fun z _ ↦ hterm z
        _ = ((Fintype.card π_G.ker : ℝ) * Real.exp (2 * (d_sc : ℝ) * α)) *
              Real.exp (α * F_sc.wilsonPlaq u) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hsw_lo : ((Fintype.card π_G.ker : ℝ) * Real.exp (2 * (d_sc : ℝ) * α))⁻¹ ≤
        Real.exp (α * F_sc.wilsonPlaq u) /
          ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
      have hc_pos : 0 < (Fintype.card π_G.ker : ℝ) * Real.exp (2 * (d_sc : ℝ) * α) :=
        mul_pos (by linarith) (Real.exp_pos _)
      rw [inv_le_comm₀ hc_pos hsw_pos, inv_div]
      exact (div_le_iff₀ hnum_pos).mpr hsum_hi
    have hc_pos : 0 < (Fintype.card π_G.ker : ℝ) * Real.exp (2 * (d_sc : ℝ) * α) :=
      mul_pos (by linarith) (Real.exp_pos _)
    have hlog_lo : -(Real.log (Fintype.card π_G.ker : ℝ) + 2 * (d_sc : ℝ) * α) ≤
        Real.log (Real.exp (α * F_sc.wilsonPlaq u) /
          ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u))) := by
      have hl := Real.log_le_log (inv_pos.mpr hc_pos) hsw_lo
      rw [Real.log_inv, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hl
      exact hl
    rw [abs_of_nonpos hlog_nonpos]
    linarith only [hlog_lo]
  · -- Part 3: Identity-sheet small-field coercivity
    intro hfaith_G
    obtain ⟨_, _, C_q, hCq_pos, hpt_q⟩ :=
      singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound F_sc L π_G hπG_cont
        π hπ_cont hπ_surj hπ_ker_fin hcompat
    let r_K : ℝ := killingCouplingRatio F_sc L
    have hrK_pos : 0 < r_K := div_pos hcR_pos hkL_pos
    set δ_Z : ℝ := centralKernelPlaqGap F_sc π_G
    have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
    let K_q : ℝ := (L.repDim : ℝ) * killingRatio L * C_q
    have hKq_pos : 0 < K_q := mul_pos (mul_pos hd_G_pos hkL_pos) hCq_pos
    set δ_loc : ℝ := min (r_K / (2 * K_q)) (δ_Z / 4)
    have hδloc_pos : 0 < δ_loc := lt_min (div_pos hrK_pos (by positivity)) (by positivity)
    -- Algebraic relation `(L.repDim - s_G(π_G u)) = r_K * Δ - L.repDim * killingRatio L * q_1(u)`
    have halg_def : ∀ u : G_sc,
        (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) =
          r_K * ((d_sc : ℝ) - F_sc.wilsonPlaq u) -
            (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u := fun u ↦
                by
      unfold singlePlaqQuarticDefect killingAmplitudeRatio
      dsimp only [r_K]; unfold killingCouplingRatio
      rw [inv_one, one_pow]
      field_simp [hd_sc_pos.ne', hd_G_pos.ne', hcR_pos.ne', hkL_pos.ne']
      ring
    -- Near `1` (`Δ ≤ δ_loc`): `L.repDim - s_G(π_G u) ≥ (r_K / 2) * Δ`
    have hnear_coerc : ∀ u : G_sc, (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_loc →
        (r_K / 2) * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
          (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) := fun u hΔ_le ↦ by
      set Δ : ℝ := (d_sc : ℝ) - F_sc.wilsonPlaq u
      have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
      have hq1 := hpt_q 1 u
      rw [abs_one, inv_one, one_pow, one_mul] at hq1
      have hmul_q : (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u ≤
          K_q * Δ ^ 2 := by
        have hle_abs := le_abs_self (singlePlaqQuarticDefect F_sc L π_G 1 u)
        exact (mul_le_mul_of_nonneg_left (hle_abs.trans hq1)
          (mul_nonneg hd_G_pos.le hkL_pos.le)).trans_eq (by dsimp only [K_q]; ring)
      have hKΔ_le : K_q * Δ ≤ r_K / 2 := by
        have h1 : Δ ≤ r_K / (2 * K_q) := hΔ_le.trans (min_le_left _ _)
        calc K_q * Δ ≤ K_q * (r_K / (2 * K_q)) := mul_le_mul_of_nonneg_left h1 hKq_pos.le
          _ = r_K / 2 := by field_simp [hKq_pos.ne']
      have hsq_le : K_q * Δ ^ 2 ≤ (r_K / 2) * Δ := by
        calc K_q * Δ ^ 2 = (K_q * Δ) * Δ := by ring
          _ ≤ (r_K / 2) * Δ := mul_le_mul_of_nonneg_right hKΔ_le hΔ_nn
      rw [halg_def u]
      linarith only [hmul_q, hsq_le]
    -- Compact annulus `δ_loc ≤ Δ ≤ δ_Z / 4`
    let A_ann : Set G_sc :=
      {u : G_sc | δ_loc ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u ∧
        (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4}
    have hA_closed : IsClosed A_ann :=
      (isClosed_le continuous_const (continuous_const.sub hlaws.2.1)).inter
        (isClosed_le (continuous_const.sub hlaws.2.1) continuous_const)
    have hA_comp : IsCompact A_ann := hA_closed.isCompact
    let g_G : G_sc → ℝ := fun u ↦ (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)
    have hg_cont : Continuous g_G :=
      continuous_const.sub (L.carrier.continuous_wilsonPlaq.comp hπG_cont)
    have hex_ann : ∃ c_ann : ℝ, 0 < c_ann ∧ ∀ u ∈ A_ann,
        c_ann * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤ g_G u := by
      by_cases hne : A_ann.Nonempty
      · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hA_comp.exists_isMinOn hne hg_cont.continuousOn
        have hgu₀_pos : 0 < g_G u₀ := by
          have hle_dim : L.carrier.wilsonPlaq (π_G u₀) ≤ (L.repDim : ℝ) :=
            le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u₀))
          refine lt_of_le_of_ne (sub_nonneg.mpr hle_dim) fun hzero ↦ ?_
          have hw_eq : L.carrier.wilsonPlaq (π_G u₀) = (L.repDim : ℝ) := by
            dsimp only [g_G] at hzero; linarith
          let F_G := FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith_G
          have hFG_laws := faithful_wilsonPlaq_laws F_G
          have hπ1 : π_G u₀ = 1 := (hFG_laws.2.2.2.2.2.2.2 (π_G u₀)).mp hw_eq
          let z₀ : π_G.ker := ⟨u₀, hπ1⟩
          by_cases hz1 : z₀ = 1
          · have hu1 : u₀ = 1 := congrArg Subtype.val hz1
            have hΔ0 : (d_sc : ℝ) - F_sc.wilsonPlaq u₀ = 0 := by
              rw [hu1, hlaws.2.2.2.2.1, sub_self]
            linarith [hu₀_mem.1, hδloc_pos]
          · have hw1 : (d_sc : ℝ) - F_sc.wilsonPlaq 1 ≤ δ_Z / 4 := by
              rw [hlaws.2.2.2.2.1, sub_self]; positivity
            have hgap := twoSheet_plaq_diff_cogs F_sc π_G hw1 hz1
            dsimp only [z₀] at hgap
            rw [mul_one, hlaws.2.2.2.2.1] at hgap
            have hhi : (d_sc : ℝ) - F_sc.wilsonPlaq u₀ ≤ δ_Z / 4 := hu₀_mem.2
            linarith
        refine ⟨g_G u₀ / (δ_Z / 4), div_pos hgu₀_pos (by positivity), fun u hu ↦ ?_⟩
        have hmin_u : g_G u₀ ≤ g_G u := isMinOn_iff.mp hu₀_min u hu
        have hdiv_le : ((d_sc : ℝ) - F_sc.wilsonPlaq u) / (δ_Z / 4) ≤ 1 :=
          (div_le_one (by positivity)).mpr hu.2
        calc (g_G u₀ / (δ_Z / 4)) * ((d_sc : ℝ) - F_sc.wilsonPlaq u)
            = g_G u₀ * (((d_sc : ℝ) - F_sc.wilsonPlaq u) / (δ_Z / 4)) := by ring
          _ ≤ g_G u₀ * 1 := mul_le_mul_of_nonneg_left hdiv_le hgu₀_pos.le
          _ ≤ g_G u := by linarith
      · exact ⟨1, one_pos, fun u hu ↦ absurd ⟨u, hu⟩ hne⟩
    obtain ⟨c_ann, hcann_pos, hann_bd⟩ := hex_ann
    set c_coerc : ℝ := min (r_K / 2) c_ann
    have hcc_pos : 0 < c_coerc := lt_min (half_pos hrK_pos) hcann_pos
    have hcc_le : c_coerc ≤ r_K := (min_le_left _ _).trans (half_le_self hrK_pos.le)
    refine ⟨c_coerc, hcc_pos, hcc_le, fun u hu_sf ↦ ?_⟩
    have hΔ_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u :=
      sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
    have hmain_u : c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
        (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) := by
      by_cases hloc : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_loc
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ_nn).trans (hnear_coerc u hloc)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ_nn).trans
          (hann_bd u ⟨le_of_not_ge hloc, hu_sf⟩)
    refine ⟨hmain_u, fun {β_G α} hβG _hα ↦ ?_⟩
    unfold sheetTamedCoverPlaq
    have hsw_le : Real.log (sheetWeight F_sc π_G α u) ≤ 0 := by
      unfold sheetWeight
      have h1 : Real.exp (α * F_sc.wilsonPlaq u) ≤
          ∑ z : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)) := by
        have heq : Real.exp (α * F_sc.wilsonPlaq u) =
            Real.exp (α * F_sc.wilsonPlaq ((1 : π_G.ker).1⁻¹ * u)) := by simp
        rw [heq]
        exact Finset.single_le_sum
          (f := fun z : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z.1⁻¹ * u)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 1)
      exact Real.log_nonpos (div_pos (Real.exp_pos _)
        (lt_of_lt_of_le (Real.exp_pos _) h1)).le ((div_le_one (lt_of_lt_of_le
          (Real.exp_pos _) h1)).mpr h1)
    have hmul_nonpos : β_G⁻¹ * Real.log (sheetWeight F_sc π_G α u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβG.le) hsw_le
    linarith only [hmain_u, hmul_nonpos]
  · -- Part 4: `SFLC1a` small-field Frobenius norm & `cubeQuarticDefectField` bound
    obtain ⟨_, _, C_q, hCq_pos, hpt_q⟩ :=
      singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound F_sc L π_G hπG_cont
        π hπ_cont hπ_surj hπ_ker_fin hcompat
    refine ⟨C_q, hCq_pos, fun {M} _ {ε₀} hε₀ {U} hU_sf ↦ ?_⟩
    have hsflc := globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit F_sc (M := M)
    have hfrob := (hsflc.2.2.1 hε₀ U).mp hU_sf
    refine ⟨hfrob, fun a z ↦ ?_⟩
    have havg : cubeQuarticDefectField F_sc L π_G a z U =
        (1 / 24 : ℝ) * ∑ f : CubeFace4D,
          singlePlaqQuarticDefect F_sc L π_G a
            (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)) := by
      unfold cubeQuarticDefectField singlePlaqQuarticDefect
      rw [← Finset.mul_sum]; ring
    rw [havg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
    have hface : ∀ f : CubeFace4D,
        |singlePlaqQuarticDefect F_sc L π_G a
          (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))| ≤
          |a|⁻¹ ^ 4 * C_q * ε₀ ^ 2 := fun f ↦ by
      set p_f : Plaquette4D (cube4 M) := (cubeShiftSite z f.1.1, f.1.2)
      have h1 := hpt_q a (plaquetteHolonomy4D U p_f)
      have hdef_eq : (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p_f) =
          (1 / 2 : ℝ) * frobNorm (F_sc.rep.ρ (plaquetteHolonomy4D U p_f) - 1) ^ 2 := by
        rw [← hlaws.2.2.2.2.1]
        exact hsflc.1 (plaquetteHolonomy4D U p_f)
      have hlt := hfrob p_f
      have hsq_lt : frobNorm (F_sc.rep.ρ (plaquetteHolonomy4D U p_f) - 1) ^ 2 ≤ 2 * ε₀ := by
        have hle := pow_le_pow_left₀ (frobNorm_nonneg _) hlt.le 2
        rwa [Real.sq_sqrt (by positivity)] at hle
      have hdef_le : (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p_f) ≤ ε₀ := by
        rw [hdef_eq]; linarith
      have hdef_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq (plaquetteHolonomy4D U p_f) := by
        rw [hdef_eq]; positivity
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hdef_nn hdef_le 2) (by positivity))
    have hsum_le : |∑ f : CubeFace4D, singlePlaqQuarticDefect F_sc L π_G a
          (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))| ≤
        24 * (|a|⁻¹ ^ 4 * C_q * ε₀ ^ 2) := by
      calc |∑ f : CubeFace4D, singlePlaqQuarticDefect F_sc L π_G a
              (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))|
          ≤ ∑ f : CubeFace4D, |singlePlaqQuarticDefect F_sc L π_G a
              (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _f : CubeFace4D, (|a|⁻¹ ^ 4 * C_q * ε₀ ^ 2) :=
            Finset.sum_le_sum fun f _ ↦ hface f
        _ = 24 * (|a|⁻¹ ^ 4 * C_q * ε₀ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    calc (1 / 24 : ℝ) * |∑ f : CubeFace4D, singlePlaqQuarticDefect F_sc L π_G a
            (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))|
        ≤ (1 / 24 : ℝ) * (24 * (|a|⁻¹ ^ 4 * C_q * ε₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = |a|⁻¹ ^ 4 * C_q * ε₀ ^ 2 := by ring

private lemma singlePlaq_sheetTamed_exp_moment_evenBox_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker]
    (hfaith_G : Function.Injective L.carrier.rep.ρ) :
    ∃ (C_interp δ_0 : ℝ), 0 < C_interp ∧ 0 < δ_0 ∧
      (∀ (u : G_sc),
        centralKernelPlaqGap F_sc π_G / 4 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u →
        ∀ {β_sc β_G α : ℝ}, 0 < β_sc → 0 < β_G → 0 ≤ α →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 / 2 : ℝ) * min (β_sc * (centralKernelPlaqGap F_sc π_G / 4))
              (min (β_G * δ_0) (α * (centralKernelPlaqGap F_sc π_G / 2))) ≤
            duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t -
              duhamelBridgePlaq F_sc.wilsonPlaq
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_sc β_G t u) ∧
      (∀ {M n : ℕ} [NeZero M], M = 2 * n →
        ∀ {β_sc β_G α : ℝ}, 1 ≤ β_sc → 1 ≤ β_G → 0 ≤ α →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : Plaquette4D (cube4 M)),
          ymExpect4D G_sc
              (duhamelBridgePlaq F_sc.wilsonPlaq
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_sc β_G t)
              1 (cube4 M)
              (fun U ↦ Real.exp
                (duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t -
                  duhamelBridgePlaq F_sc.wilsonPlaq
                    (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_sc β_G t
                    (plaquetteHolonomy4D U p))) ≤
            C_interp * (β_sc + β_G) ^ (8 * Module.finrank ℝ F_sc.lieAlg)) := by
  classical
  let π : G_sc →* carrierRange L := (carrierOnto L).comp π_G
  have hπ_cont : Continuous π := (carrierOntoCont L).comp hπG_cont
  have hπ_surj : Function.Surjective π := (carrierOntoSurj L).comp hπG_surj
  have honto_inj : Function.Injective (carrierOnto L) := fun a b hab ↦ by
    have hρ : L.carrier.rep.ρ a = L.carrier.rep.ρ b :=
      congrArg (fun x : carrierRange L ↦ (x.1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)) hab
    exact hfaith_G hρ
  have hker_eq : π.ker = π_G.ker := by
    ext u
    simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact ⟨fun hu ↦ honto_inj (hu.trans (map_one (carrierOnto L)).symm),
      fun hu ↦ by rw [hu, map_one]⟩
  have hπ_ker_fin : (π.ker : Set G_sc).Finite := by rw [hker_eq]; exact Set.toFinite _
  obtain ⟨C_lip, hClip_pos, hlip⟩ :=
    quotient_plaq_deficit_le_mul_cover_deficit F_sc L π hπ_cont hπ_surj hπ_ker_fin
  obtain ⟨C_ball, hCball_pos, hball⟩ := faithful_ball_mass_ge F_sc
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π_G
  set δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  set κ_rad : ℝ := min 1 (Real.sqrt (δ_Z / 64))
  have hκ_pos : 0 < κ_rad := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hκ_le1 : κ_rad ≤ 1 := min_le_left _ _
  have hκ_sq : 16 * κ_rad ^ 2 ≤ δ_Z / 4 := by
    have hle : κ_rad ≤ Real.sqrt (δ_Z / 64) := min_le_right _ _
    have hsq : κ_rad ^ 2 ≤ (Real.sqrt (δ_Z / 64)) ^ 2 := pow_le_pow_left₀ hκ_pos.le hle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let C_interp : ℝ :=
    (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 *
      Real.exp (24 * (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ)))
  have hCint_pos : 0 < C_interp :=
    mul_pos (pow_pos (inv_pos.mpr (mul_pos hCball_pos (pow_pos hκ_pos _))) 16) (Real.exp_pos _)
  let V_sm : Set G_sc := {w : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_Z / 4}
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hVsm_open : IsOpen V_sm :=
    isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const
  have h1_Vsm : (1 : G_sc) ∈ V_sm := by
    change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < δ_Z / 4
    rw [hlaws.2.2.2.2.1, sub_self]; positivity
  have hopen_π : IsOpenMap π := isOpenMap_of_continuous_surjective_hom π hπ_cont hπ_surj
  obtain ⟨δ_0, hδ0_pos, hδ0_in⟩ :=
    exists_plaquette_deficit_threshold_for_open_nhds L
      (hopen_π V_sm hVsm_open) ⟨1, h1_Vsm, map_one π⟩
  refine ⟨C_interp, δ_0, hCint_pos, hδ0_pos, ?_, ?_⟩
  · -- Part 1: Rough-plaquette drop on `δ_Z / 4 ≤ d_sc - F_sc.wilsonPlaq u`
    intro u hu_rough β_sc β_G α hβsc_pos hβG_pos hα t ht
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    have hsw_bds : ∀ v : G_sc, 0 < sheetWeight F_sc π_G α v ∧ sheetWeight F_sc π_G α v ≤
        1 :=
      fun v ↦ by
        unfold sheetWeight
        have h1 : 0 < Real.exp (α * F_sc.wilsonPlaq v) := Real.exp_pos _
        have hle : Real.exp (α * F_sc.wilsonPlaq v) ≤
            ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * v)) := by
          have heq : Real.exp (α * F_sc.wilsonPlaq v) =
              Real.exp (α * F_sc.wilsonPlaq ((1 : π_G.ker).1⁻¹ * v)) := by simp
          rw [heq]
          exact Finset.single_le_sum
            (f := fun z' : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * v)))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 1)
        exact ⟨div_pos h1 (lt_of_lt_of_le h1 hle),
          (div_le_one (lt_of_lt_of_le h1 hle)).mpr hle⟩
    have hs_tamed_le_G : ∀ v : G_sc, s_tamed v ≤ L.carrier.wilsonPlaq (π_G v) := fun v ↦ by
      unfold s_tamed sheetTamedCoverPlaq
      have hlog_np : Real.log (sheetWeight F_sc π_G α v) ≤ 0 :=
        Real.log_nonpos (hsw_bds v).1.le (hsw_bds v).2
      have hm_np : β_G⁻¹ * Real.log (sheetWeight F_sc π_G α v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβG_pos.le) hlog_np
      linarith
    have hs_tamed_le_dG : ∀ v : G_sc, s_tamed v ≤ (L.repDim : ℝ) := fun v ↦
      (hs_tamed_le_G v).trans (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G v)))
    set D_t := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
    set s_t := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t
    set Λ : ℝ := (1 / 2 : ℝ) * min (β_sc * (δ_Z / 4)) (min (β_G * δ_0) (α * (δ_Z / 2)))
    have hsplit : D_t - s_t u =
        (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
          t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
      dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
    have hterm1_nn : 0 ≤ (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hβsc_pos.le) (by linarith)
    have hterm2_nn : 0 ≤ t * β_G * ((L.repDim : ℝ) - s_tamed u) :=
      mul_nonneg (mul_nonneg ht.1 hβG_pos.le) (sub_nonneg.mpr (hs_tamed_le_dG u))
    by_cases ht_half : t ≤ 1 / 2
    · have h1 : (1 / 2 : ℝ) * (β_sc * (δ_Z / 4)) ≤
          (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) := by
        have h1mt : (1 / 2 : ℝ) * β_sc ≤ (1 - t) * β_sc :=
          mul_le_mul_of_nonneg_right (by linarith only [ht_half]) hβsc_pos.le
        calc (1 / 2 : ℝ) * (β_sc * (δ_Z / 4)) = ((1 / 2 : ℝ) * β_sc) * (δ_Z / 4) := by ring
          _ ≤ ((1 - t) * β_sc) * ((d_sc : ℝ) - F_sc.wilsonPlaq u) :=
              mul_le_mul h1mt hu_rough (by positivity)
                (mul_nonneg (sub_nonneg.mpr ht.2) hβsc_pos.le)
      have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (β_sc * (δ_Z / 4)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      linarith only [hsplit, h1, hterm2_nn, hΛ_le]
    · have ht_gt : 1 / 2 < t := not_le.mp ht_half
      by_cases hq_ge : δ_0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)
      · have hd_ge : δ_0 ≤ (L.repDim : ℝ) - s_tamed u := by
          have hs_le := hs_tamed_le_G u
          linarith only [hq_ge, hs_le]
        have h2 : (1 / 2 : ℝ) * (β_G * δ_0) ≤ t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
          have ht_bG : (1 / 2 : ℝ) * β_G ≤ t * β_G :=
            mul_le_mul_of_nonneg_right ht_gt.le hβG_pos.le
          calc (1 / 2 : ℝ) * (β_G * δ_0) = ((1 / 2 : ℝ) * β_G) * δ_0 := by ring
            _ ≤ (t * β_G) * ((L.repDim : ℝ) - s_tamed u) :=
                mul_le_mul ht_bG hd_ge hδ0_pos.le (mul_nonneg ht.1 hβG_pos.le)
        have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (β_G * δ_0) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
        linarith only [hsplit, hterm1_nn, h2, hΛ_le]
      · have hq_lt : (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) < δ_0 := not_le.mp hq_ge
        obtain ⟨w, hw_sm, hw_π⟩ := hδ0_in (π_G u) hq_lt
        have hz_ker : u * w⁻¹ ∈ π_G.ker := by
          rw [← hker_eq, MonoidHom.mem_ker, map_mul, map_inv]
          change π u * (π w)⁻¹ = 1
          have hπu : π u = carrierOnto L (π_G u) := rfl
          rw [hπu, ← hw_π, mul_inv_cancel]
        let z_k : π_G.ker := ⟨u * w⁻¹, hz_ker⟩
        have hu_eq : u = z_k.1 * w := by dsimp only [z_k]; group
        have hz_ne1 : z_k ≠ 1 := by
          intro hz1
          have huw : u = w := by rw [hu_eq, hz1, Subgroup.coe_one, one_mul]
          have hlt : (d_sc : ℝ) - F_sc.wilsonPlaq w < δ_Z / 4 := hw_sm
          rw [← huw] at hlt; linarith only [hu_rough, hlt]
        have hw_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq w ≤ δ_Z / 4 := hw_sm.le
        have hdiff : F_sc.wilsonPlaq u - F_sc.wilsonPlaq w ≤ -(δ_Z / 2) := by
          rw [hu_eq]
          exact twoSheet_plaq_diff_cogs F_sc π_G hw_δZ hz_ne1
        have hsw_le : sheetWeight F_sc π_G α u ≤ Real.exp (-(α * (δ_Z / 2))) := by
          unfold sheetWeight
          have hden_ge : Real.exp (α * F_sc.wilsonPlaq w) ≤
              ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)) := by
            have hterm : Real.exp (α * F_sc.wilsonPlaq w) =
                Real.exp (α * F_sc.wilsonPlaq (z_k.1⁻¹ * u)) := by
              rw [hu_eq, inv_mul_cancel_left]
            rw [hterm]
            exact Finset.single_le_sum
              (f := fun z' : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u)))
              (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ z_k)
          have hmul_α : α * (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w) ≤ -(α * (δ_Z / 2)) := by
            simpa only [mul_neg] using mul_le_mul_of_nonneg_left hdiff hα
          calc Real.exp (α * F_sc.wilsonPlaq u) /
                ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))
              ≤ Real.exp (α * F_sc.wilsonPlaq u) / Real.exp (α * F_sc.wilsonPlaq w) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
            _ = Real.exp (α * (F_sc.wilsonPlaq u - F_sc.wilsonPlaq w)) := by
                rw [← Real.exp_sub]; congr 1; ring
            _ ≤ Real.exp (-(α * (δ_Z / 2))) := Real.exp_le_exp.mpr hmul_α
        have hlog_le : Real.log (sheetWeight F_sc π_G α u) ≤ -(α * (δ_Z / 2)) :=
          (Real.log_le_log (hsw_bds u).1 hsw_le).trans_eq (Real.log_exp _)
        have hdrop_α : α * (δ_Z / 2) ≤ β_G * ((L.repDim : ℝ) - s_tamed u) := by
          have h1 : β_G * ((L.repDim : ℝ) - s_tamed u) =
              β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) -
                Real.log (sheetWeight F_sc π_G α u) := by
            dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
            field_simp [hβG_pos.ne']; ring
          have hG_nn : 0 ≤ β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) :=
            mul_nonneg hβG_pos.le
              (sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u))))
          linarith only [h1, hG_nn, hlog_le]
        have h2 : (1 / 2 : ℝ) * (α * (δ_Z / 2)) ≤ t * β_G * ((L.repDim : ℝ) -
            s_tamed u) := by
          calc (1 / 2 : ℝ) * (α * (δ_Z / 2))
              ≤ (1 / 2 : ℝ) * (β_G * ((L.repDim : ℝ) - s_tamed u)) :=
                mul_le_mul_of_nonneg_left hdrop_α (by norm_num)
            _ ≤ t * (β_G * ((L.repDim : ℝ) - s_tamed u)) :=
                mul_le_mul_of_nonneg_right ht_gt.le
                  (mul_nonneg hβG_pos.le (sub_nonneg.mpr (hs_tamed_le_dG u)))
            _ = t * β_G * ((L.repDim : ℝ) - s_tamed u) := by ring
        have hΛ_le : Λ ≤ (1 / 2 : ℝ) * (α * (δ_Z / 2)) :=
          mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
        linarith only [hsplit, hterm1_nn, h2, hΛ_le]
  · -- Part 2: Single-plaquette `J = {p}` exponential deficit moment on `cube4 (2 * n)`
    intro M n _ hM β_sc β_G α hβ_sc hβ_G hα t ht p
    have hβsc_pos : 0 < β_sc := lt_of_lt_of_le zero_lt_one hβ_sc
    have hβG_pos : 0 < β_G := lt_of_lt_of_le zero_lt_one hβ_G
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent
      (L.carrier.continuous_wilsonPlaq.comp hπG_cont)
      (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
      (fun g ↦ charPlaq_inv G L.carrier.rep g)
    have hsw_bds : ∀ v : G_sc, 0 < sheetWeight F_sc π_G α v ∧ sheetWeight F_sc π_G α v ≤
        1 :=
      fun v ↦ by
        unfold sheetWeight
        have h1 : 0 < Real.exp (α * F_sc.wilsonPlaq v) := Real.exp_pos _
        have hle : Real.exp (α * F_sc.wilsonPlaq v) ≤
            ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * v)) := by
          have heq : Real.exp (α * F_sc.wilsonPlaq v) =
              Real.exp (α * F_sc.wilsonPlaq ((1 : π_G.ker).1⁻¹ * v)) := by simp
          rw [heq]
          exact Finset.single_le_sum
            (f := fun z' : π_G.ker ↦ Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * v)))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ 1)
        exact ⟨div_pos h1 (lt_of_lt_of_le h1 hle),
          (div_le_one (lt_of_lt_of_le h1 hle)).mpr hle⟩
    have hs_tamed_le_G : ∀ v : G_sc, s_tamed v ≤ L.carrier.wilsonPlaq (π_G v) := fun v ↦ by
      unfold s_tamed sheetTamedCoverPlaq
      have hlog_np : Real.log (sheetWeight F_sc π_G α v) ≤ 0 :=
        Real.log_nonpos (hsw_bds v).1.le (hsw_bds v).2
      have hm_np : β_G⁻¹ * Real.log (sheetWeight F_sc π_G α v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hβG_pos.le) hlog_np
      linarith
    have hs_tamed_le_dG : ∀ v : G_sc, s_tamed v ≤ (L.repDim : ℝ) := fun v ↦
      (hs_tamed_le_G v).trans (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G v)))
    set S_tot : ℝ := β_sc + β_G
    have hS_ge2 : 2 ≤ S_tot := by dsimp only [S_tot]; linarith
    have hS_pos : 0 < S_tot := by linarith
    set r_ball : ℝ := κ_rad / Real.sqrt S_tot
    have hrball_pos : 0 < r_ball := div_pos hκ_pos (Real.sqrt_pos.mpr hS_pos)
    have hrball_le1 : r_ball ≤ 1 := by
      have hsqrt_ge1 : 1 ≤ Real.sqrt S_tot := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact (div_le_self hκ_pos.le hsqrt_ge1).trans hκ_le1
    have hrball_sq : r_ball ^ 2 = κ_rad ^ 2 / S_tot := by
      dsimp only [r_ball]; rw [div_pow, Real.sq_sqrt hS_pos.le]
    let W_ball : Set G_sc := {g : G_sc | (d_sc : ℝ) - F_sc.wilsonPlaq g < r_ball ^ 2}
    have hW_open : IsOpen W_ball := isOpen_lt (continuous_const.sub hlaws.2.1) continuous_const
    have h1_W : (1 : G_sc) ∈ W_ball := by
      change (d_sc : ℝ) - F_sc.wilsonPlaq 1 < r_ball ^ 2
      rw [hlaws.2.2.2.2.1, sub_self]; exact sq_pos_of_pos hrball_pos
    have hW_mass : C_ball * r_ball ^ k_dim ≤ ((probHaar G_sc) W_ball).toReal :=
      hball r_ball hrball_pos hrball_le1
    set D_t := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
    set s_t := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t
    set m_fl : ℝ := D_t - (16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ))
    have hfl_plaq : ∀ a ∈ W_ball, ∀ b ∈ W_ball, ∀ c ∈ W_ball, ∀ e ∈ W_ball,
        m_fl ≤ s_t (a * b * c⁻¹ * e⁻¹) := by
      intro a ha b hb c hc e he
      set u := a * b * c⁻¹ * e⁻¹
      have hsc_16 : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ 16 * r_ball ^ 2 := by
        have ha' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep a < r_ball ^ 2 := by
          rw [← hlaws.1]; exact ha
        have hb' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep b < r_ball ^ 2 := by
          rw [← hlaws.1]; exact hb
        have hc' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep c < r_ball ^ 2 := by
          rw [← hlaws.1]; exact hc
        have he' : (d_sc : ℝ) - charPlaq G_sc F_sc.rep e < r_ball ^ 2 := by
          rw [← hlaws.1]; exact he
        have hfl := Aperanton.CarrierSmallBallRate4D.carrier_plaquette_floor F_sc.rep
          ha' hb' hc' he'
        rw [← hlaws.1] at hfl
        linarith only [hfl]
      have hr2_le_κ : r_ball ^ 2 ≤ κ_rad ^ 2 := by
        rw [hrball_sq]; exact div_le_self (sq_nonneg κ_rad) (by linarith only [hS_ge2])
      have hsc_δZ : (d_sc : ℝ) - F_sc.wilsonPlaq u ≤ δ_Z / 4 := by
        linarith only [hsc_16, hr2_le_κ, hκ_sq]
      have hG_eq_mat : L.carrier.wilsonPlaq (π_G u) = matrixPlaq L (π u) := by
        dsimp only [π, MonoidHom.comp_apply]
        rw [← carrierRangeGaugeCarrier_wilsonPlaq_eq_matrixPlaq, wilsonPlaq_carrierOnto]
      have hG_def : (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) ≤ C_lip * (16 *
          r_ball ^ 2) := by
        rw [hG_eq_mat]; exact (hlip u).trans (mul_le_mul_of_nonneg_left hsc_16 hClip_pos.le)
      have hlog_ge := (hlog_bd.2.1 hα u hsc_δZ).1
      have hexp_le1 : Real.exp (-(α * (δ_Z / 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hα (half_pos hδZ_pos).le))
      have hsub_le : ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) ≤
          (Fintype.card π_G.ker : ℝ) := by
        exact_mod_cast Nat.sub_le (Fintype.card π_G.ker) 1
      have hcard_le : ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) * Real.exp (-(α * (δ_Z / 2))) ≤
          (Fintype.card π_G.ker : ℝ) :=
        (mul_le_of_le_one_right (Nat.cast_nonneg _) hexp_le1).trans hsub_le
      have hsw_drop : t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) ≤
          (Fintype.card π_G.ker : ℝ) := by
        have h1 : β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) =
            -Real.log (sheetWeight F_sc π_G α u) := by
          dsimp only [s_tamed]; unfold sheetTamedCoverPlaq
          field_simp [hβG_pos.ne']; ring
        have h2 : -Real.log (sheetWeight F_sc π_G α u) ≤ (Fintype.card π_G.ker : ℝ) := by
          linarith only [hlog_ge, hcard_le]
        calc t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u)
            = t * (β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u)) := by ring
          _ = t * (-Real.log (sheetWeight F_sc π_G α u)) := by rw [h1]
          _ ≤ 1 * (Fintype.card π_G.ker : ℝ) :=
              mul_le_mul ht.2 h2
                (neg_nonneg.mpr (Real.log_nonpos (hsw_bds u).1.le (hsw_bds u).2)) zero_le_one
          _ = (Fintype.card π_G.ker : ℝ) := one_mul _
      have hκ_le1_sq : κ_rad ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hκ_pos.le hκ_le1 2
      have hr2_sum : S_tot * r_ball ^ 2 ≤ 1 := by
        rw [hrball_sq]; field_simp [hS_pos.ne']; exact hκ_le1_sq
      have hlin1 : (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) ≤
          16 * (β_sc * r_ball ^ 2) := by
        have h1mt_le : (1 - t) * β_sc ≤ β_sc :=
          mul_le_of_le_one_left hβsc_pos.le (by linarith only [ht.1])
        have hsc_nn : 0 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq u :=
          sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
        calc (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u)
            ≤ β_sc * (16 * r_ball ^ 2) := mul_le_mul h1mt_le hsc_16 hsc_nn hβsc_pos.le
          _ = 16 * (β_sc * r_ball ^ 2) := by ring
      have hlin2 : t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) ≤
          16 * C_lip * (β_G * r_ball ^ 2) := by
        have ht_le : t * β_G ≤ β_G := mul_le_of_le_one_left hβG_pos.le ht.2
        have hG_nn : 0 ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u) :=
          sub_nonneg.mpr (le_of_abs_le (abs_charPlaq_le_dim G L.carrier.rep (π_G u)))
        calc t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u))
            ≤ β_G * (C_lip * (16 * r_ball ^ 2)) := mul_le_mul ht_le hG_def hG_nn hβG_pos.le
          _ = 16 * C_lip * (β_G * r_ball ^ 2) := by ring
      have hD_sub : D_t - s_t u ≤ 16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ) := by
        have hsplit : D_t - s_t u =
            (1 - t) * β_sc * ((d_sc : ℝ) - F_sc.wilsonPlaq u) +
              t * β_G * ((L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G u)) +
              t * β_G * (L.carrier.wilsonPlaq (π_G u) - s_tamed u) := by
          dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
        have hr2_nn : 0 ≤ r_ball ^ 2 := sq_nonneg r_ball
        have h1 : β_sc * r_ball ^ 2 ≤ 1 := by
          have hbg_nn : 0 ≤ β_G * r_ball ^ 2 := mul_nonneg hβG_pos.le hr2_nn
          have hadd : β_sc * r_ball ^ 2 + β_G * r_ball ^ 2 = S_tot * r_ball ^ 2 := by
            dsimp only [S_tot]; ring
          linarith only [hr2_sum, hbg_nn, hadd]
        have h2 : β_G * r_ball ^ 2 ≤ 1 := by
          have hbsc_nn : 0 ≤ β_sc * r_ball ^ 2 := mul_nonneg hβsc_pos.le hr2_nn
          have hadd : β_sc * r_ball ^ 2 + β_G * r_ball ^ 2 = S_tot * r_ball ^ 2 := by
            dsimp only [S_tot]; ring
          linarith only [hr2_sum, hbsc_nn, hadd]
        have h2c : 16 * C_lip * (β_G * r_ball ^ 2) ≤ 16 * C_lip :=
          mul_le_of_le_one_right (mul_nonneg (by norm_num) hClip_pos.le) h2
        linarith only [hsplit, hlin1, hlin2, hsw_drop, h1, h2c]
      dsimp only [m_fl]
      linarith only [hD_sub]
    have hspqv2a := (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
      (hst_laws.1 β_G α) (fun g u ↦ hst_laws.2.1 β_G α u g) (hst_laws.2.2.1 β_G α)).2.2.2
      hβsc_pos.le hβG_pos.le ht hs_tamed_le_dG (N := cube4 M) (fun _ ↦ n) (fun _ ↦ hM)
      hW_open h1_W hfl_plaq (plaqTransverseClass p) {p}
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
    rw [Finset.card_singleton, pow_one] at hspqv2a
    have hprod_eq : (fun U : Link4D (cube4 M) → G_sc ↦
          ∏ q ∈ ({p} : Finset (Plaquette4D (cube4 M))),
            Real.exp (D_t - s_t (plaquetteHolonomy4D U q))) =
        fun U ↦ Real.exp (D_t - s_t (plaquetteHolonomy4D U p)) :=
      funext fun U ↦ Finset.prod_singleton _ _
    rw [hprod_eq] at hspqv2a
    have hDm : D_t - m_fl = 16 * (1 + C_lip) + (Fintype.card π_G.ker : ℝ) := by
      dsimp only [m_fl]; ring
    rw [hDm] at hspqv2a
    have hinv_le : (((probHaar G_sc) W_ball).toReal)⁻¹ ^ 16 ≤
        (C_ball * κ_rad ^ k_dim)⁻¹ ^ 16 * S_tot ^ (8 * k_dim) := by
      have hpos_l : 0 < C_ball * r_ball ^ k_dim := mul_pos hCball_pos (pow_pos hrball_pos k_dim)
      have hi1 : (((probHaar G_sc) W_ball).toReal)⁻¹ ≤ (C_ball * r_ball ^ k_dim)⁻¹ :=
        inv_anti₀ hpos_l hW_mass
      have hp16 := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hi1 16
      refine hp16.trans_eq ?_
      dsimp only [r_ball]
      rw [div_pow, mul_div_assoc', inv_div, div_pow, mul_pow, inv_pow]
      have hsq16 : ((Real.sqrt S_tot) ^ k_dim) ^ 16 = S_tot ^ (8 * k_dim) := by
        rw [← pow_mul]
        have hm16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
        rw [hm16, pow_mul, Real.sq_sqrt hS_pos.le]
      rw [hsq16]; field_simp [(pow_pos hCball_pos 16).ne', (pow_pos hκ_pos k_dim).ne']
    exact hspqv2a.trans ((mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le).trans_eq
      (by dsimp only [C_interp]; ring))

private lemma log_le_two_sqrt_cogs {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hu : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hu
  calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [hsq]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma poly_mul_exp_neg_linear_tendsto_zero_cogs
    {c : ℝ} (hc : 0 < c) (P : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ P * Real.exp (-(c * ((m : ℝ) +
        1)))) atTop (𝓝 0) := by
  have hu_top : Tendsto (fun m : ℕ ↦ c * ((m : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hexp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero P).comp hu_top
  have hm := hexp0.const_mul ((c⁻¹) ^ P)
  rw [mul_zero] at hm
  refine hm.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  have hpow : c⁻¹ ^ P * (c * ((m : ℝ) + 1)) ^ P = ((m : ℝ) + 1) ^ P := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [← mul_assoc, hpow]

private lemma bridgeIIPlaqActionDiff_sq_pointwise_maj_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) [Fintype π_G.ker]
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ v : G_sc, π v = carrierOnto L (π_G v))
    {c_coerc C_q δ_0_raw c_min δ_0 δ_cut κ_eff β_G α Δβ t : ℝ}
    {p_deg : ℕ}
    (hcoerc : ∀ v : G_sc,
      (d_sc : ℝ) - F_sc.wilsonPlaq v ≤ centralKernelPlaqGap F_sc π_G / 4 →
        c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq v) ≤
            (L.repDim : ℝ) - L.carrier.wilsonPlaq (π_G v) ∧
          ∀ {β_G α : ℝ}, 0 < β_G → 0 ≤ α →
            c_coerc * ((d_sc : ℝ) - F_sc.wilsonPlaq v) ≤
              (L.repDim : ℝ) - sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α v)
    (hpt_q : ∀ (a : ℝ) (v : G_sc),
      |singlePlaqQuarticDefect F_sc L π_G a v| ≤
        |a|⁻¹ ^ 4 * C_q * ((d_sc : ℝ) - F_sc.wilsonPlaq v) ^ 2)
    (hdrop_lg : ∀ v : G_sc,
      centralKernelPlaqGap F_sc π_G / 4 ≤ (d_sc : ℝ) - F_sc.wilsonPlaq v →
      ∀ {β_sc β_G α : ℝ}, 0 < β_sc → 0 < β_G → 0 ≤ α →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) * min (β_sc * (centralKernelPlaqGap F_sc π_G / 4))
            (min (β_G * δ_0_raw) (α * (centralKernelPlaqGap F_sc π_G / 2))) ≤
          duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t -
            duhamelBridgePlaq F_sc.wilsonPlaq
              (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_sc β_G t v)
    (hCq_pos : 0 < C_q) (hβG_pos : 0 < β_G)
    (hβsc_pos : 0 < killingCouplingRatio F_sc L * β_G + Δβ)
    (hα : 0 ≤ α) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hκ_pos : 0 < κ_eff)
    (hκ_eq : κ_eff = min (killingCouplingRatio F_sc L * β_G + Δβ) (c_coerc * β_G))
    (hκ_lo : c_min * β_G ≤ κ_eff)
    (hδ0_eq : δ_0 = min δ_0_raw (c_min * (centralKernelPlaqGap F_sc π_G / 4)))
    (hδcut_eq : δ_cut = (p_deg : ℝ) * Real.log κ_eff / κ_eff)
    (u : G_sc) :
    (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
        (killingCouplingRatio F_sc L * β_G + Δβ) u -
      (β_G * (L.repDim : ℝ) - (killingCouplingRatio F_sc L * β_G + Δβ) *
          (d_sc : ℝ))) ^ 2 ≤
    3 * (((L.repDim : ℝ) * killingRatio L * C_q) ^ 2 * β_G ^ 2 * δ_cut ^ 4 +
        Δβ ^ 2 * δ_cut ^ 2 +
        (Fintype.card π_G.ker : ℝ) ^ 2 * Real.exp (-(α * centralKernelPlaqGap F_sc π_G))) +
      (3 * (((L.repDim : ℝ) * killingRatio L * C_q) ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 +
            Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
          Real.exp (-((p_deg : ℝ) * Real.log κ_eff)) +
        3 * (((L.repDim : ℝ) * killingRatio L * C_q) ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 +
            Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
            (Real.log (Fintype.card π_G.ker : ℝ) + 2 * (d_sc : ℝ) * α) ^ 2) *
          Real.exp (-((1 / 2 : ℝ) * min (β_G * δ_0)
            (α * (centralKernelPlaqGap F_sc π_G / 2))))) *
        Real.exp
          (duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ)
              (killingCouplingRatio F_sc L * β_G + Δβ) β_G t -
            duhamelBridgePlaq F_sc.wilsonPlaq
              (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α)
              (killingCouplingRatio F_sc L * β_G + Δβ) β_G t u) := by
  obtain ⟨hvac_decomp, hsw_glob, _, _⟩ :=
    bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
      F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π_G
  set δ_Z : ℝ := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hlaws := faithful_wilsonPlaq_laws F_sc
  let K_q : ℝ := (L.repDim : ℝ) * killingRatio L * C_q
  have hKq_pos : 0 < K_q := mul_pos (mul_pos hd_G_pos hkL_pos) hCq_pos
  let card_k : ℝ := (Fintype.card π_G.ker : ℝ)
  set β_sc : ℝ := killingCouplingRatio F_sc L * β_G + Δβ
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
  let s_t : G_sc → ℝ := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t
  set D_t : ℝ := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
  set Λ_lg : ℝ := (1 / 2 : ℝ) * min (β_G * δ_0) (α * (δ_Z / 2))
  let A_const : ℝ :=
    3 * (K_q ^ 2 * β_G ^ 2 * δ_cut ^ 4 + Δβ ^ 2 * δ_cut ^ 2 +
      card_k ^ 2 * Real.exp (-(α * δ_Z)))
  let B_mid : ℝ :=
    3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
      Real.exp (-((p_deg : ℝ) * Real.log κ_eff))
  let B_far : ℝ :=
    3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
      (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2) * Real.exp (-Λ_lg)
  set Δ : ℝ := (d_sc : ℝ) - F_sc.wilsonPlaq u
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr (le_of_abs_le (hlaws.2.2.2.2.2.1 u))
  have hΔ_hi : Δ ≤ 2 * (d_sc : ℝ) := by
    have hlo : -(d_sc : ℝ) ≤ F_sc.wilsonPlaq u := neg_le_of_abs_le (hlaws.2.2.2.2.2.1 u)
    dsimp only [Δ]; linarith
  have hdec := hvac_decomp hβG_pos.ne' α Δβ u
  dsimp only [β_sc] at hdec ⊢
  rw [hdec]
  set t1 := β_G * (L.repDim : ℝ) * killingRatio L * singlePlaqQuarticDefect F_sc L π_G 1 u
  set t2 := Δβ * Δ
  set t3 := Real.log (sheetWeight F_sc π_G α u)
  have h3sq : (t1 + t2 + t3) ^ 2 ≤ 3 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) := by
    have s1 : 0 ≤ (t1 - t2) ^ 2 := sq_nonneg _
    have s2 : 0 ≤ (t1 - t3) ^ 2 := sq_nonneg _
    have s3 : 0 ≤ (t2 - t3) ^ 2 := sq_nonneg _
    linarith
  have ht1_sq : t1 ^ 2 ≤ K_q ^ 2 * β_G ^ 2 * Δ ^ 4 := by
    have hq1 := hpt_q 1 u
    rw [abs_one, inv_one, one_pow, one_mul] at hq1
    have habs : |t1| ≤ K_q * β_G * Δ ^ 2 := by
      dsimp only [t1, K_q]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβG_pos, abs_of_pos hd_G_pos, abs_of_pos hkL_pos]
      exact (mul_le_mul_of_nonneg_left hq1 (by positivity)).trans_eq (by ring)
    have hsq := pow_le_pow_left₀ (abs_nonneg t1) habs 2
    rw [sq_abs] at hsq
    exact hsq.trans_eq (by ring)
  have ht2_sq : t2 ^ 2 = Δβ ^ 2 * Δ ^ 2 := by dsimp only [t2]; ring
  have hexp_pos : 0 < Real.exp (D_t - s_t u) := Real.exp_pos _
  have hBmid_nn : 0 ≤ B_mid := by dsimp only [B_mid]; positivity
  have hBfar_nn : 0 ≤ B_far := by dsimp only [B_far]; positivity
  change (t1 + t2 + t3) ^ 2 ≤ A_const + (B_mid + B_far) * Real.exp (D_t - s_t u)
  by_cases hsf : Δ ≤ δ_Z / 4
  · have ht3_sq : t3 ^ 2 ≤ card_k ^ 2 * Real.exp (-(α * δ_Z)) := by
      have hb := hlog_bd.2.1 hα u hsf
      have hc_le : ((Fintype.card π_G.ker - 1 : ℕ) : ℝ) ≤ card_k := by
        dsimp only [card_k]; exact_mod_cast Nat.sub_le (Fintype.card π_G.ker) 1
      have habs : |t3| ≤ card_k * Real.exp (-(α * (δ_Z / 2))) := by
        rw [abs_of_nonpos hb.2]
        have hm := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos (-(α * (δ_Z / 2)))).le
        linarith [hb.1]
      have hsq := pow_le_pow_left₀ (abs_nonneg t3) habs 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hsq
      exact hsq.trans_eq (by congr 2; push_cast; ring)
    by_cases hcut : Δ ≤ δ_cut
    · have hd4 : Δ ^ 4 ≤ δ_cut ^ 4 := pow_le_pow_left₀ hΔ_nn hcut 4
      have hd2 : Δ ^ 2 ≤ δ_cut ^ 2 := pow_le_pow_left₀ hΔ_nn hcut 2
      have hA : 3 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤ A_const := by
        dsimp only [A_const]
        have m1 := mul_le_mul_of_nonneg_left hd4 (by positivity : 0 ≤ K_q ^ 2 * β_G ^ 2)
        have m2 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg Δβ)
        linarith [ht1_sq, ht2_sq, ht3_sq]
      have htail_nn : 0 ≤ (B_mid + B_far) * Real.exp (D_t - s_t u) := by positivity
      linarith
    · have hgt : δ_cut < Δ := not_le.mp hcut
      have hco_u := (hcoerc u hsf).2 hβG_pos hα
      have hDt_ge : (p_deg : ℝ) * Real.log κ_eff ≤ D_t - s_t u := by
        have hsplit : D_t - s_t u =
            (1 - t) * β_sc * Δ + t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
          dsimp only [D_t, s_t]; unfold duhamelBridgeCeiling duhamelBridgePlaq; ring
        have hκ1 : κ_eff ≤ β_sc := hκ_eq.trans_le (min_le_left _ _)
        have hκ2 : κ_eff ≤ c_coerc * β_G := hκ_eq.trans_le (min_le_right _ _)
        have hp1 : (1 - t) * κ_eff * Δ ≤ (1 - t) * β_sc * Δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hκ1 (sub_nonneg.mpr ht.2)) hΔ_nn
        have hp2 : t * κ_eff * Δ ≤ t * β_G * ((L.repDim : ℝ) - s_tamed u) := by
          have h1 : κ_eff * Δ ≤ (c_coerc * β_G) * Δ := mul_le_mul_of_nonneg_right hκ2 hΔ_nn
          have h2 : (c_coerc * β_G) * Δ ≤ β_G * ((L.repDim : ℝ) - s_tamed u) := by
            calc (c_coerc * β_G) * Δ = β_G * (c_coerc * Δ) := by ring
              _ ≤ β_G * ((L.repDim : ℝ) - s_tamed u) :=
                  mul_le_mul_of_nonneg_left hco_u hβG_pos.le
          calc t * κ_eff * Δ = t * (κ_eff * Δ) := by ring
            _ ≤ t * (β_G * ((L.repDim : ℝ) - s_tamed u)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) ht.1
            _ = t * β_G * ((L.repDim : ℝ) - s_tamed u) := by ring
        have hsum_κ : κ_eff * Δ ≤ D_t - s_t u := by
          have hid : (1 - t) * κ_eff * Δ + t * κ_eff * Δ = κ_eff * Δ := by ring
          linarith
        have hcut_eq : κ_eff * δ_cut = (p_deg : ℝ) * Real.log κ_eff := by
          rw [hδcut_eq]; field_simp [hκ_pos.ne']
        exact hcut_eq.symm.le.trans
          ((mul_le_mul_of_nonneg_left hgt.le hκ_pos.le).trans hsum_κ)
      have hexp1 : 1 ≤ Real.exp (-((p_deg : ℝ) * Real.log κ_eff)) * Real.exp (D_t -
          s_t u) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have hd4_hi : Δ ^ 4 ≤ (2 * (d_sc : ℝ)) ^ 4 := pow_le_pow_left₀ hΔ_nn hΔ_hi 4
      have hd2_hi : Δ ^ 2 ≤ (2 * (d_sc : ℝ)) ^ 2 := pow_le_pow_left₀ hΔ_nn hΔ_hi 2
      have h12_hi : 3 * (t1 ^ 2 + t2 ^ 2) ≤
          3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 *
              (d_sc : ℝ)) ^ 2) := by
        have m1 := mul_le_mul_of_nonneg_left hd4_hi (by positivity : 0 ≤ K_q ^ 2 * β_G ^ 2)
        have m2 := mul_le_mul_of_nonneg_left hd2_hi (sq_nonneg Δβ)
        linarith [ht1_sq, ht2_sq]
      have hmid_ge : 3 * (t1 ^ 2 + t2 ^ 2) ≤ B_mid * Real.exp (D_t - s_t u) := by
        have hm := mul_le_mul h12_hi hexp1 (by linarith [sq_nonneg t1, sq_nonneg t2])
          (by positivity)
        rw [mul_one] at hm
        exact hm.trans_eq (by dsimp only [B_mid]; ring)
      have ht3_A : 3 * t3 ^ 2 ≤ A_const := by
        dsimp only [A_const]
        have p1 : 0 ≤ K_q ^ 2 * β_G ^ 2 * δ_cut ^ 4 := by positivity
        have p2 : 0 ≤ Δβ ^ 2 * δ_cut ^ 2 := by positivity
        linarith [ht3_sq]
      have hfar_nn : 0 ≤ B_far * Real.exp (D_t - s_t u) := mul_nonneg hBfar_nn hexp_pos.le
      linarith
  · have hgt_Z : δ_Z / 4 ≤ Δ := le_of_not_ge hsf
    have hdrop_u := hdrop_lg u hgt_Z hβsc_pos hβG_pos hα t ht
    have hδ0_1 : δ_0 ≤ δ_0_raw := hδ0_eq.trans_le (min_le_left _ _)
    have hδ0_2 : δ_0 ≤ c_min * (δ_Z / 4) := hδ0_eq.trans_le (min_le_right _ _)
    have hκ1 : κ_eff ≤ β_sc := hκ_eq.trans_le (min_le_left _ _)
    have hΛ_le : Λ_lg ≤
        (1 / 2 : ℝ) * min (β_sc * (δ_Z / 4)) (min (β_G * δ_0_raw) (α * (δ_Z / 2))) := by
      dsimp only [Λ_lg]
      refine mul_le_mul_of_nonneg_left (le_min ?_ (le_min ?_ (min_le_right _ _))) (by norm_num)
      · refine (min_le_left _ _).trans ?_
        have h2 : c_min * β_G ≤ β_sc := hκ_lo.trans hκ1
        calc β_G * δ_0 ≤ β_G * (c_min * (δ_Z /
            4)) := mul_le_mul_of_nonneg_left hδ0_2 hβG_pos.le
          _ = (c_min * β_G) * (δ_Z / 4) := by ring
          _ ≤ β_sc * (δ_Z / 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hδ0_1 hβG_pos.le)
    have hexp1 : 1 ≤ Real.exp (-Λ_lg) * Real.exp (D_t - s_t u) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hdrop_u, hΛ_le])
    have hd4_hi : Δ ^ 4 ≤ (2 * (d_sc : ℝ)) ^ 4 := pow_le_pow_left₀ hΔ_nn hΔ_hi 4
    have hd2_hi : Δ ^ 2 ≤ (2 * (d_sc : ℝ)) ^ 2 := pow_le_pow_left₀ hΔ_nn hΔ_hi 2
    have ht3_hi : t3 ^ 2 ≤ (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2 := by
      have hb := hsw_glob hα u
      have hsq := pow_le_pow_left₀ (abs_nonneg t3) hb 2
      rwa [sq_abs] at hsq
    have htot_hi : 3 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤
        3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
          (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2) := by
      have m1 := mul_le_mul_of_nonneg_left hd4_hi (by positivity : 0 ≤ K_q ^ 2 * β_G ^ 2)
      have m2 := mul_le_mul_of_nonneg_left hd2_hi (sq_nonneg Δβ)
      linarith [ht1_sq, ht2_sq, ht3_hi]
    have hfar_ge : 3 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2) ≤ B_far * Real.exp (D_t - s_t u) := by
      have hm := mul_le_mul htot_hi hexp1
        (by linarith [sq_nonneg t1, sq_nonneg t2, sq_nonneg t3]) (by positivity)
      rw [mul_one] at hm
      exact hm.trans_eq (by dsimp only [B_far]; ring)
    have hA_nn : 0 ≤ A_const := by dsimp only [A_const]; positivity
    have hmid_nn : 0 ≤ B_mid * Real.exp (D_t - s_t u) := mul_nonneg hBmid_nn hexp_pos.le
    linarith

private lemma twoLoop_bridgeIIVar_rhs_tendsto_zero_cogs
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C_var B_min δ_0 δ_Z : ℝ}
    (hCvar_pos : 0 < C_var) (hBmin_ge2 : 2 ≤ B_min)
    (hδ0_pos : 0 < δ_0) (hδZ_pos : 0 < δ_Z)
    (k_dim : ℕ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0)) :
    ∃ ε_diffVar : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
      Tendsto ε_diffVar atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ ((cogsNearRadius m : ℝ) ^ 6) ^ 2 * ε_diffVar m) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 *
          Real.sqrt (ε_diffVar m)) atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        B_min ≤ twoLoopBetaSchedule G L β_cross δβ m ∧
        0 ≤ superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m ∧
        C_var * ((Real.log (twoLoopBetaSchedule G L β_cross δβ m)) ^ 4 /
            (twoLoopBetaSchedule G L β_cross δβ m) ^ 2 +
          Real.exp (-(superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m * δ_Z)) +
          ((twoLoopBetaSchedule G L β_cross δβ m) ^ 2 +
              (superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m) ^ 2 + 1) *
            (twoLoopBetaSchedule G L β_cross δβ m) ^ (8 * k_dim) *
            Real.exp (-((1 / 2 : ℝ) *
              min (twoLoopBetaSchedule G L β_cross δβ m * δ_0)
                (superAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) m * (δ_Z / 2))))) ≤
          ε_diffVar m := by
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let α_seq := superAlphaSchedule δ_Z a_lat
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hβG_top : Tendsto β_G atTop atTop := hβ_props.2.2
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  have hβG_lin_lo : ∀ m : ℕ, (c₁ * Real.log 2) * ((m : ℝ) + 1) ≤ β_G m := fun m ↦ by
    dsimp only [β_G]; unfold twoLoopBetaSchedule
    have hlog_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
      (Real.log_pos (lt_of_lt_of_le one_lt_two (hβ_props.1 m))).le
    have h2log_nn : 0 ≤ c₁ * (51 / 121 : ℝ) *
        Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) := by positivity
    have hbase : c₁ * Real.log 2 ≤ β_cross + δβ m := by
      have hd := hδ_lo m
      have hcl : c₁ * Real.log 2 ≤ c₁ *
          1 := mul_le_mul_of_nonneg_left hlog2_lt1.le hc₁_pos.le
      linarith only [hβc, hd, hcl, hc₁_pos]
    change _ ≤ β_cross + (m : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m
    have hr : (c₁ * Real.log 2) * ((m : ℝ) + 1) =
        (m : ℝ) * (c₁ * Real.log 2) + c₁ * Real.log 2 := by ring
    linarith only [h2log_nn, hbase, hr]
  let bG : ℕ → ℝ := fun m ↦ max (β_G m) B_min
  have hbG_ge2 : ∀ m : ℕ, 2 ≤ bG m := fun m ↦ hBmin_ge2.trans (le_max_right _ _)
  have hbG_pos : ∀ m : ℕ, 0 < bG m := fun m ↦ lt_of_lt_of_le zero_lt_two (hbG_ge2 m)
  have hbG_top : Tendsto bG atTop atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ le_max_left _ _) hβG_top
  have hα_nn : ∀ m : ℕ, 0 ≤ α_seq m :=
    (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat
      (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1).1
  let ε_diffVar : ℕ → ℝ := fun m ↦
    C_var * ((Real.log (bG m)) ^ 4 / (bG m) ^ 2 +
      Real.exp (-(α_seq m * δ_Z)) +
      ((bG m) ^ 2 + (α_seq m) ^ 2 + 1) * (bG m) ^ (8 * k_dim) *
        Real.exp (-((1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z / 2)))))
  have hε_nn : ∀ m : ℕ, 0 ≤ ε_diffVar m := fun m ↦ by
    dsimp only [ε_diffVar]
    have := hbG_pos m
    have hlg_nn : 0 ≤ Real.log (bG m) :=
      (Real.log_pos (lt_of_lt_of_le one_lt_two (hbG_ge2 m))).le
    positivity
  have hm_mul_zero : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * ε_diffVar m) atTop (𝓝 0) := by
    have hbG_lin : ∀ m : ℕ, (m : ℝ) + 1 ≤ (c₁ * Real.log 2)⁻¹ * bG m := fun m ↦ by
      have hc_pos : 0 < c₁ * Real.log 2 := mul_pos hc₁_pos hlog2_pos
      have hb : (c₁ * Real.log 2) * ((m : ℝ) + 1) ≤ bG m :=
        (hβG_lin_lo m).trans (le_max_left (β_G m) B_min)
      calc (m : ℝ) + 1 = (c₁ * Real.log 2)⁻¹ * ((c₁ * Real.log 2) * ((m : ℝ) + 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ (c₁ * Real.log 2)⁻¹ * bG m :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc_pos.le)
    have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
    let C_lg_a : ℝ := |Real.log (ℓ_conf / (M₁ : ℝ))| + Real.log 2 + 1
    have hlog_a_bd : ∀ m : ℕ, |Real.log (a_lat m)| ≤ C_lg_a * ((m : ℝ) + 1) := fun m ↦ by
      have ha_val : a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
        dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
        push_cast; field_simp [hM1_pos.ne']
      rw [ha_val, Real.log_mul (div_pos hℓ hM1_pos).ne' (inv_ne_zero (pow_pos two_pos m).ne'),
        Real.log_inv, Real.log_pow]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have htri := abs_add_le (Real.log (ℓ_conf / (M₁ : ℝ))) (-(m * Real.log 2))
      rw [abs_neg, abs_mul, abs_of_nonneg hm_nn, abs_of_pos hlog2_pos] at htri
      have hm_lg : |Real.log (ℓ_conf / (M₁ : ℝ))| ≤
          |Real.log (ℓ_conf / (M₁ : ℝ))| * ((m : ℝ) + 1) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hm_nn])
      have hr : C_lg_a * ((m : ℝ) + 1) =
          |Real.log (ℓ_conf / (M₁ : ℝ))| * ((m : ℝ) + 1) +
            (m : ℝ) * Real.log 2 + Real.log 2 + (m : ℝ) + 1 := by
        dsimp only [C_lg_a]; ring
      linarith only [htri, hm_lg, hr, hm_nn, hlog2_pos]
    let C_α : ℝ := (2 / δ_Z) * (C_lg_a ^ 2 + 2) + 1
    have hα_hi : ∀ m : ℕ, α_seq m ≤ C_α * ((m : ℝ) + 1) ^ 2 := fun m ↦ by
      dsimp only [α_seq]; unfold superAlphaSchedule
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
      have hsq : (Real.log (a_lat m)) ^ 2 ≤ C_lg_a ^ 2 * ((m : ℝ) + 1) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hlog_a_bd m) 2
        rw [sq_abs, mul_pow] at h1; exact h1
      have hm2 : (m : ℝ) ^ 2 + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
        have hr : 2 * ((m : ℝ) + 1) ^ 2 =
            ((m : ℝ) ^ 2 + (m : ℝ)) + ((m : ℝ) ^ 2 + 3 * (m : ℝ) + 2) := by ring
        linarith only [hr, hsq0, hm0]
      have hsum_le : (Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 + (m : ℝ) ≤
          (C_lg_a ^ 2 + 2) * ((m : ℝ) + 1) ^ 2 := by
        have hr : (C_lg_a ^ 2 + 2) * ((m : ℝ) + 1) ^ 2 =
            C_lg_a ^ 2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) ^ 2 := by ring
        linarith only [hsq, hm2, hr]
      have hm_mul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 / δ_Z)
      have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        have hr : ((m : ℝ) + 1) ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by ring
        linarith only [hr, hsq0, hm0]
      have hr_α : C_α * ((m : ℝ) + 1) ^ 2 =
          (2 / δ_Z) * ((C_lg_a ^ 2 + 2) * ((m : ℝ) + 1) ^ 2) + ((m : ℝ) + 1) ^ 2 := by
        dsimp only [C_α]; ring
      linarith only [hm_mul, hm_le, hr_α]
    have hα_lo : ∀ m : ℕ, 2 * (m : ℝ) ≤ α_seq m * δ_Z := fun m ↦ by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : (2 / δ_Z) * (m : ℝ) ≤ α_seq m := by
        dsimp only [α_seq]; unfold superAlphaSchedule
        have hsq_nn : 0 ≤ (Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 := by positivity
        have hp := mul_le_mul_of_nonneg_left
          (by linarith only [hsq_nn] :
            (m : ℝ) ≤ (Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 + (m : ℝ))
          (by positivity : 0 ≤ 2 / δ_Z)
        linarith only [hp, hm_nn]
      have hm2 := mul_le_mul_of_nonneg_right h1 hδZ_pos.le
      have hlhs : (2 / δ_Z) * (m : ℝ) * δ_Z = 2 * (m : ℝ) := by field_simp [hδZ_pos.ne']
      linarith only [hm2, hlhs]
    have hp1_zero : Tendsto (fun m : ℕ ↦
        ((m : ℝ) + 1) * ((Real.log (bG m)) ^ 4 / (bG m) ^ 2)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 4 / x) atTop (𝓝 0) := by
        have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp Real.tendsto_log_atTop
        refine hc.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        dsimp only [Function.comp_apply]
        rw [Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]
      have hmaj := (hlog_div.comp hbG_top).const_mul (c₁ * Real.log 2)⁻¹
      rw [mul_zero] at hmaj
      refine squeeze_zero
        (fun m ↦ by
          have := hbG_pos m
          have : 0 ≤ Real.log (bG m) :=
            (Real.log_pos (lt_of_lt_of_le one_lt_two (hbG_ge2 m))).le
          positivity)
        (fun m ↦ ?_) hmaj
      dsimp only [Function.comp_apply]
      have hm_le := mul_le_mul_of_nonneg_right (hbG_lin m)
        (by
          have := hbG_pos m
          have : 0 ≤ Real.log (bG m) :=
            (Real.log_pos (lt_of_lt_of_le one_lt_two (hbG_ge2 m))).le
          positivity : 0 ≤ (Real.log (bG m)) ^ 4 / (bG m) ^ 2)
      refine hm_le.trans_eq ?_
      have hb_ne := (hbG_pos m).ne'
      field_simp [hb_ne]
    have hp2_zero : Tendsto (fun m : ℕ ↦
        ((m : ℝ) + 1) * Real.exp (-(α_seq m * δ_Z))) atTop (𝓝 0) := by
      have hmaj := (poly_mul_exp_neg_linear_tendsto_zero_cogs two_pos 1).const_mul (Real.exp 2)
      rw [mul_zero] at hmaj
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hmaj
      have he : Real.exp (-(α_seq m * δ_Z)) ≤ Real.exp 2 * Real.exp (-(2 * ((m : ℝ) +
          1))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hα_lo m])
      calc ((m : ℝ) + 1) * Real.exp (-(α_seq m * δ_Z))
          ≤ ((m : ℝ) + 1) * (Real.exp 2 * Real.exp (-(2 * ((m : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left he (by positivity)
        _ = Real.exp 2 * (((m : ℝ) + 1) ^ 1 * Real.exp (-(2 * ((m : ℝ) + 1)))) := by ring
    let C_bG : ℝ := max B_min (|β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2)
    have hCbG_pos : 0 < C_bG := lt_of_lt_of_le (by linarith only [hBmin_ge2]) (le_max_left _ _)
    set c_exp : ℝ := (1 / 2 : ℝ) * min (c₁ * Real.log 2 * δ_0) (1 / 2)
    have hcexp_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
    let C_P3 : ℝ := (C_bG ^ 2 + C_α ^ 2 + 1) * C_bG ^ (8 * k_dim)
    have hδ_lt1 : ∀ᶠ m : ℕ in atTop, δβ m ≤ 1 :=
      (hδ_zero.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun m hm ↦ by
        rw [Real.dist_eq, sub_zero] at hm; exact le_of_abs_le hm.le
    have hp3_zero : Tendsto (fun m : ℕ ↦
        ((m : ℝ) + 1) * (((bG m) ^ 2 + (α_seq m) ^ 2 + 1) * (bG m) ^ (8 * k_dim) *
          Real.exp (-((1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z /
              2)))))) atTop (𝓝 0) := by
      have hmaj := (poly_mul_exp_neg_linear_tendsto_zero_cogs hcexp_pos (8 * k_dim + 5)).const_mul
        C_P3
      rw [mul_zero] at hmaj
      refine squeeze_zero'
        (Eventually.of_forall fun m ↦ by have := hbG_pos m; positivity)
        ?_ hmaj
      filter_upwards [eventually_ge_atTop 1, hδ_lt1] with m hm1 hδ1
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_plus_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [hm_nn]
      have hbG_hi_m : bG m ≤ C_bG * ((m : ℝ) + 1) := by
        dsimp only [bG]
        refine max_le ?_ ((le_max_left _ _).trans
          (le_mul_of_one_le_right hCbG_pos.le hm_plus_ge1))
        have harg_pos : 0 < β_cross / c₁ + (m : ℝ) * Real.log 2 :=
          lt_of_lt_of_le zero_lt_two (hβ_props.1 m)
        have hlg_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
            |β_cross| / c₁ + (m : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos harg_pos
          have h2 : β_cross / c₁ ≤ |β_cross| / c₁ :=
            div_le_div_of_nonneg_right (le_abs_self β_cross) hc₁_pos.le
          have h3 : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_lt1.le hm_nn
          linarith only [h1, h2, h3]
        have h51 : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
            c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) := by
          have hlg_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
            (Real.log_pos (lt_of_lt_of_le one_lt_two (hβ_props.1 m))).le
          have h51_le : c₁ * (51 / 121 : ℝ) ≤ c₁ :=
            mul_le_of_le_one_right hc₁_pos.le (by norm_num)
          have hlg_m1 : |β_cross| / c₁ + (m : ℝ) ≤ (|β_cross| / c₁ + 1) * ((m : ℝ) +
              1) := by
            have hq : 0 ≤ (|β_cross| / c₁) * (m : ℝ) :=
              mul_nonneg (div_nonneg (abs_nonneg β_cross) hc₁_pos.le) hm_nn
            have hr : (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) =
                |β_cross| / c₁ + (m : ℝ) + (|β_cross| / c₁) * (m : ℝ) + 1 := by ring
            linarith only [hq, hr]
          exact (mul_le_mul_of_nonneg_right h51_le hlg_nn).trans
            (mul_le_mul_of_nonneg_left (hlg_le.trans hlg_m1) hc₁_pos.le)
        have hlin_part : β_cross + (m : ℝ) * (c₁ * Real.log 2) + δβ m ≤
            (|β_cross| + c₁ + 2) * ((m : ℝ) + 1) := by
          have hb_abs : β_cross ≤ |β_cross| := le_abs_self β_cross
          have hb_m : |β_cross| ≤ |β_cross| * ((m : ℝ) + 1) :=
            le_mul_of_one_le_right (abs_nonneg β_cross) hm_plus_ge1
          have hm_c1 : (m : ℝ) * (c₁ * Real.log 2) ≤ c₁ * (m : ℝ) := by
            calc (m : ℝ) * (c₁ * Real.log 2) = c₁ * ((m : ℝ) * Real.log 2) := by ring
              _ ≤ c₁ * ((m : ℝ) * 1) := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlog2_lt1.le hm_nn) hc₁_pos.le
              _ = c₁ * (m : ℝ) := by ring
          have hr : (|β_cross| + c₁ + 2) * ((m : ℝ) + 1) =
              |β_cross| * ((m : ℝ) + 1) + c₁ * (m : ℝ) + c₁ + 2 * (m : ℝ) + 2 := by ring
          linarith only [hb_abs, hb_m, hm_c1, hδ1, hc₁_pos, hm_nn, hr]
        have htot_β : β_G m ≤
            (|β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2) * ((m : ℝ) + 1) := by
          have hr : (|β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2) * ((m : ℝ) + 1) =
              (|β_cross| + c₁ + 2) * ((m : ℝ) + 1) +
                c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) := by ring
          dsimp only [β_G]; unfold twoLoopBetaSchedule
          change β_cross + (m : ℝ) * (c₁ * Real.log 2) +
            c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) +
                δβ m ≤ _
          linarith only [h51, hlin_part, hr]
        exact htot_β.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hmin_lo : c_exp * ((m : ℝ) + 1) ≤
          (1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z / 2)) := by
        dsimp only [c_exp]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [min_mul_of_nonneg _ _ (by positivity)]
        refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
        · calc c₁ * Real.log 2 * δ_0 * ((m : ℝ) + 1)
              = ((c₁ * Real.log 2) * ((m : ℝ) + 1)) * δ_0 := by ring
            _ ≤ β_G m * δ_0 := mul_le_mul_of_nonneg_right (hβG_lin_lo m) hδ0_pos.le
            _ ≤ bG m * δ_0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0_pos.le
        · have ha := hα_lo m
          have hhalf : α_seq m * (δ_Z / 2) = (α_seq m * δ_Z) / 2 := by ring
          linarith only [ha, hm1_r, hhalf]
      have hexp_le : Real.exp (-((1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z / 2)))) ≤
          Real.exp (-(c_exp * ((m : ℝ) + 1))) :=
        Real.exp_le_exp.mpr (by linarith only [hmin_lo])
      have hbG2 : (bG m) ^ 2 ≤ C_bG ^ 2 * ((m : ℝ) + 1) ^ 4 := by
        have h1 : (bG m) ^ 2 ≤ C_bG ^ 2 * ((m : ℝ) + 1) ^ 2 :=
          (pow_le_pow_left₀ (hbG_pos m).le hbG_hi_m 2).trans_eq (mul_pow _ _ 2)
        have h2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 4 :=
          pow_le_pow_right₀ hm_plus_ge1 (by omega)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C_bG))
      have hα2 : (α_seq m) ^ 2 ≤ C_α ^ 2 * ((m : ℝ) + 1) ^ 4 :=
        (pow_le_pow_left₀ (hα_nn m) (hα_hi m) 2).trans_eq (by rw [mul_pow, ← pow_mul])
      have h1_4 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := one_le_pow₀ hm_plus_ge1
      have hsum4 : (bG m) ^ 2 + (α_seq m) ^ 2 + 1 ≤
          (C_bG ^ 2 + C_α ^ 2 + 1) * ((m : ℝ) + 1) ^ 4 := by
        have hr : (C_bG ^ 2 + C_α ^ 2 + 1) * ((m : ℝ) + 1) ^ 4 =
            C_bG ^ 2 * ((m : ℝ) + 1) ^ 4 + C_α ^ 2 * ((m : ℝ) + 1) ^ 4 +
              ((m : ℝ) + 1) ^ 4 := by ring
        linarith only [hbG2, hα2, h1_4, hr]
      have hbG8 : (bG m) ^ (8 * k_dim) ≤ C_bG ^ (8 * k_dim) * ((m : ℝ) + 1) ^ (8 * k_dim) :=
        (pow_le_pow_left₀ (hbG_pos m).le hbG_hi_m (8 * k_dim)).trans_eq (mul_pow _ _ _)
      have hprod_poly : ((m : ℝ) + 1) *
            (((bG m) ^ 2 + (α_seq m) ^ 2 + 1) * (bG m) ^ (8 * k_dim)) ≤
          C_P3 * ((m : ℝ) + 1) ^ (8 * k_dim + 5) := by
        have hm := mul_le_mul hsum4 hbG8 (by have := hbG_pos m; positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m : ℝ) + 1)
        refine hm2.trans_eq ?_
        dsimp only [C_P3]
        have hp_eq : ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ (8 * k_dim)) =
            ((m : ℝ) + 1) ^ (8 * k_dim + 5) := by
          rw [← pow_add, ← pow_succ']
          congr 1; omega
        calc ((m : ℝ) + 1) *
              (((C_bG ^ 2 + C_α ^ 2 + 1) * ((m : ℝ) + 1) ^ 4) *
                (C_bG ^ (8 * k_dim) * ((m : ℝ) + 1) ^ (8 * k_dim)))
            = ((C_bG ^ 2 + C_α ^ 2 + 1) * C_bG ^ (8 * k_dim)) *
                (((m : ℝ) + 1) * (((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ (8 * k_dim))) := by ring
          _ = ((C_bG ^ 2 + C_α ^ 2 + 1) * C_bG ^ (8 * k_dim)) *
                ((m : ℝ) + 1) ^ (8 * k_dim + 5) := by rw [hp_eq]
      calc ((m : ℝ) + 1) * (((bG m) ^ 2 + (α_seq m) ^ 2 + 1) * (bG m) ^ (8 * k_dim) *
              Real.exp (-((1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z / 2)))))
          = (((m : ℝ) + 1) * (((bG m) ^ 2 + (α_seq m) ^ 2 + 1) * (bG m) ^ (8 * k_dim))) *
              Real.exp (-((1 / 2 : ℝ) * min (bG m * δ_0) (α_seq m * (δ_Z / 2)))) := by ring
        _ ≤ (C_P3 * ((m : ℝ) + 1) ^ (8 * k_dim + 5)) *
              Real.exp (-(c_exp * ((m : ℝ) + 1))) :=
            mul_le_mul hprod_poly hexp_le (Real.exp_pos _).le (by positivity)
        _ = C_P3 * (((m : ℝ) + 1) ^ (8 * k_dim + 5) *
              Real.exp (-(c_exp * ((m : ℝ) + 1)))) := by ring
    have hsum123 := ((hp1_zero.add hp2_zero).add hp3_zero).const_mul C_var
    simp only [add_zero, mul_zero] at hsum123
    exact hsum123.congr fun m ↦ by dsimp only [ε_diffVar]; ring
  have hε_zero : Tendsto ε_diffVar atTop (𝓝 0) := by
    refine squeeze_zero hε_nn (fun m ↦ ?_) hm_mul_zero
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) m]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 (hε_nn m)
  have hnear12_zero : Tendsto (fun m : ℕ ↦ ((cogsNearRadius m : ℝ) ^ 6) ^ 2 * ε_diffVar m)
      atTop (𝓝 0) := by
    have hmaj := hm_mul_zero.const_mul (4096 * 16777216)
    rw [mul_zero] at hmaj
    refine squeeze_zero (fun m ↦ mul_nonneg (sq_nonneg _) (hε_nn m)) (fun m ↦ ?_) hmaj
    have hs12 : ((Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m)))) : ℝ) ^ 12 ≤ (m : ℝ) := by
      exact_mod_cast cogsNearRadius_bounds_and_tendsto.2.1 m
    set s_r : ℝ := (Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt m))) : ℝ)
    have hs_nn : 0 ≤ s_r := Nat.cast_nonneg _
    have hrad12 : ((cogsNearRadius m : ℝ) ^ 6) ^ 2 ≤ (4096 * 16777216 : ℝ) * ((m : ℝ) +
        1) := by
      rw [← pow_mul]
      change (cogsNearRadius m : ℝ) ^ 12 ≤ (4096 * 16777216 : ℝ) * ((m : ℝ) + 1)
      have hc_eq : (cogsNearRadius m : ℝ) = s_r + 4 := by unfold cogsNearRadius; push_cast; rfl
      rw [hc_eq]
      have hmax_le : s_r + 4 ≤ 2 * max s_r 4 := by
        rcases le_total s_r 4 with hle | hge
        · rw [max_eq_right hle]; linarith only [hle]
        · rw [max_eq_left hge]; linarith only [hge]
      have hp12 : (s_r + 4) ^ 12 ≤ (2 * max s_r 4) ^ 12 :=
        pow_le_pow_left₀ (by positivity) hmax_le 12
      have hmax12 : (max s_r 4) ^ 12 ≤ s_r ^ 12 + (4 : ℝ) ^ 12 := by
        rcases le_total s_r 4 with hle | hge
        · rw [max_eq_right hle]; linarith only [pow_nonneg hs_nn 12]
        · rw [max_eq_left hge]; linarith only [show (0 : ℝ) ≤ (4 : ℝ) ^ 12 by norm_num]
      have h2_12 : (2 * max s_r 4) ^ 12 = 4096 * (max s_r 4) ^ 12 := by rw [mul_pow]; norm_num
      have hm4096 := mul_le_mul_of_nonneg_left hmax12 (by norm_num : (0 : ℝ) ≤ 4096)
      have h4_12 : (4 : ℝ) ^ 12 = 16777216 := by norm_num
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hr : 4096 * (s_r ^ 12 + (4 : ℝ) ^ 12) = 4096 * s_r ^ 12 + 4096 * (4 : ℝ) ^ 12 := by
        ring
      linarith only [hp12, h2_12, hm4096, h4_12, hs12, hm_nn, hr]
    exact (mul_le_mul_of_nonneg_right hrad12 (hε_nn m)).trans_eq (by ring)
  have hnear6_sqrt_zero : Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 *
      Real.sqrt (ε_diffVar m))
      atTop (𝓝 0) := by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hnear12_zero
    rw [Real.sqrt_zero] at hrt
    refine hrt.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg _) 6)]
  refine ⟨ε_diffVar, hε_nn, hε_zero, hnear12_zero, hnear6_sqrt_zero, ?_⟩
  filter_upwards [hβG_top.eventually_ge_atTop B_min] with m hm_min
  have hbG_eq : bG m = β_G m := max_eq_left hm_min
  refine ⟨hm_min, hα_nn m, ?_⟩
  dsimp only [ε_diffVar]
  rw [hbG_eq]

/-- **`COGS2b` (`bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero` — `0` open
    hypotheses):**
    When `Function.Injective L.carrier.rep.ρ` and `π_G` is a continuous surjective central cover:
    1. **Quantitative Even-Torus Variance Bound:** There exist `C_var > 0`, `B_min ≥ 2`, `δ_0 >
       0`
       bounding `Var_{E_t}(bridgeIIPlaqActionDiff_p) ≤ C_var * ((log β_G)^4 / β_G^2 + exp(-α
       δ_Z) +
       (β_G^2 + α^2 + 1) * β_G^{8 dim 𝔤} * exp(-(1/2) min(β_G δ_0, α δ_Z / 2)))` uniformly
       across
       all even tori `cube4 (2 * n)`, `β_G ≥ B_min`, `α ≥ 0`, `t ∈ [0, 1]`, and plaquettes
       `p`;
    2. **Unconditional Two-Loop Schedule Variance Decay:** Along `(twoLoopBetaSchedule,
       superAlphaSchedule)`, there exists a deterministic sequence `ε_diffVar : ℕ → ℝ` with
       `ε_diffVar → 0`, `((cogsNearRadius m : ℝ)^6)^2 * ε_diffVar m → 0`, and
       `Var_{E_t}(bridgeIIPlaqActionDiff_p) ≤ ε_diffVar m` uniformly for all `t ∈ [0, 1]` and
       all
       plaquettes `p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))`! -/
theorem bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    (Δβ : ℝ) :
    (∃ (C_var B_min δ_0 : ℝ), 0 < C_var ∧ 2 ≤ B_min ∧ 0 < δ_0 ∧
      ∀ {M n : ℕ} [NeZero M], M = 2 * n →
        ∀ {β_G α : ℝ}, B_min ≤ β_G → 0 ≤ α →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : Plaquette4D (cube4 M)),
          duhamelActionExpect (linkHaar4D G_sc (cube4 M))
            (wilsonAction4D F_sc.wilsonPlaq (killingCouplingRatio F_sc L * β_G + Δβ))
            (wilsonAction4D
              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                L.carrier.wilsonPlaq β_G α) β_G)
            (fun U ↦
              (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq β_G α
                  (killingCouplingRatio F_sc L * β_G + Δβ) (plaquetteHolonomy4D U p) -
                duhamelActionExpect (linkHaar4D G_sc (cube4 M))
                  (wilsonAction4D F_sc.wilsonPlaq (killingCouplingRatio F_sc L * β_G + Δβ))
                  (wilsonAction4D
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq β_G α) β_G)
                  (fun V ↦
                      @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq β_G α
                    (killingCouplingRatio F_sc L * β_G + Δβ) (plaquetteHolonomy4D V p)) t) ^ 2)
            t ≤
          C_var * ((Real.log β_G) ^ 4 / β_G ^ 2 +
            Real.exp (-(α * (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
              hπG_ker_fin.fintype))) +
            (β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
              Real.exp (-((1 / 2 : ℝ) * min (β_G * δ_0)
                (α * (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                  hπG_ker_fin.fintype / 2)))))) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ),
          ∃ ε_diffVar : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
            Tendsto ε_diffVar atTop (𝓝 0) ∧
            Tendsto (fun m : ℕ ↦ ((cogsNearRadius m : ℝ) ^ 6) ^ 2 *
                ε_diffVar m) atTop (𝓝 0) ∧
            Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 * Real.sqrt (ε_diffVar m))
              atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
                duhamelActionExpect
                  (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                  (wilsonAction4D F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ))
                  (wilsonAction4D
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m))
                  (fun U ↦
                    (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            Δβ)
                        (plaquetteHolonomy4D U p) -
                      duhamelActionExpect
                        (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                        (wilsonAction4D F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            Δβ))
                        (wilsonAction4D
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m))
                        (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype L.carrier.wilsonPlaq
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            Δβ)
                          (plaquetteHolonomy4D V p)) t) ^ 2) t ≤ ε_diffVar m) := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  -- Unpack `COGS2a`, `SPQV1a`, and `singlePlaq_sheetTamed_exp_moment_evenBox_cogs`
  have hcogs2a := bridgeIIPlaqActionDiff_vacuum_decomp_and_smallField_coercivity
    F_sc L π_G hπG_cont π hπ_cont hπ_surj hπ_ker_fin hcompat
  obtain ⟨_, _, hcoerc_imp, _⟩ := hcogs2a
  obtain ⟨c_coerc, hcc_pos, hcc_le, hcoerc⟩ := hcoerc_imp hfaith_G
  obtain ⟨_, _, C_q, hCq_pos, hpt_q⟩ :=
    singlePlaqQuarticDefect_scale_and_global_sq_deficit_bound F_sc L π_G hπG_cont
      π hπ_cont hπ_surj hπ_ker_fin hcompat
  obtain ⟨C_interp, δ_0_raw, hCint_pos, hδ0raw_pos, hdrop_lg, hmom_lg⟩ :=
    singlePlaq_sheetTamed_exp_moment_evenBox_cogs F_sc L π_G hπG_cont hπG_surj hπG_cent hfaith_G
  have hlog_bd := log_sheetWeight_smallField_neg_exp_bound F_sc π_G
  set δ_Z : ℝ := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := hlog_bd.1
  let r_K : ℝ := killingCouplingRatio F_sc L
  have hrK_pos : 0 < r_K := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hlaws := faithful_wilsonPlaq_laws F_sc
  set k_dim : ℕ := Module.finrank ℝ F_sc.lieAlg
  set p_deg : ℕ := 8 * k_dim + 4
  set c_min : ℝ := min (r_K / 2) c_coerc
  have hcmin_pos : 0 < c_min := lt_min (half_pos hrK_pos) hcc_pos
  have hcmin_le_rK : c_min ≤ r_K := (min_le_left _ _).trans (half_le_self hrK_pos.le)
  set δ_0 : ℝ := min δ_0_raw (c_min * (δ_Z / 4))
  have hδ0_pos : 0 < δ_0 := lt_min hδ0raw_pos (by positivity)
  set B_min : ℝ :=
    max 2 (max ((2 * |Δβ| + 2) / r_K)
      (max r_K (max (2 / c_min) (((8 * (p_deg : ℝ)) / δ_Z) ^ 2 / c_min))))
  have hBmin_ge2 : 2 ≤ B_min := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_q : ℝ := (L.repDim : ℝ) * killingRatio L * C_q
  have hKq_pos : 0 < K_q := mul_pos (mul_pos hd_G_pos hkL_pos) hCq_pos
  let card_k : ℝ := (Fintype.card π_G.ker : ℝ)
  -- Explicit `C_var > 0`
  let C_poly1 : ℝ :=
    3 * (K_q ^ 2 * (16 * (p_deg : ℝ) ^ 4 / c_min ^ 4) +
      Δβ ^ 2 * (4 * (p_deg : ℝ) ^ 2 / (c_min ^ 2 * (Real.log 2) ^ 2)))
  let C_poly2 : ℝ :=
    3 * (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
      C_interp * ((2 * r_K + 1) ^ (8 * k_dim) / (c_min ^ p_deg * (Real.log 2) ^ 4))
  let C_lg_pref : ℝ :=
    3 * max (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + 8 * (d_sc : ℝ) ^ 2 + 1)
      (Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 + 2 * (Real.log card_k) ^ 2 + 1) *
      C_interp * (2 * r_K + 1) ^ (8 * k_dim)
  let C_var : ℝ := C_poly1 + C_poly2 + 3 * card_k ^ 2 + C_lg_pref + 1
  have hCvar_pos : 0 < C_var := by dsimp only [C_var, C_poly1, C_poly2, C_lg_pref]; positivity
  -- Prove Part 1 first so Part 2 reuses it directly
  have hpart1 : ∀ {M n : ℕ} [NeZero M], M = 2 * n →
      ∀ {β_G α : ℝ}, B_min ≤ β_G → 0 ≤ α →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : Plaquette4D (cube4 M)),
        duhamelActionExpect (linkHaar4D G_sc (cube4 M))
          (wilsonAction4D F_sc.wilsonPlaq (r_K * β_G + Δβ))
          (wilsonAction4D
            (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G)
          (fun U ↦
            (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
                (r_K * β_G + Δβ) (plaquetteHolonomy4D U p) -
              duhamelActionExpect (linkHaar4D G_sc (cube4 M))
                (wilsonAction4D F_sc.wilsonPlaq (r_K * β_G + Δβ))
                (wilsonAction4D
                  (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α) β_G)
                (fun V ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α
                  (r_K * β_G + Δβ) (plaquetteHolonomy4D V p)) t) ^ 2) t ≤
        C_var * ((Real.log β_G) ^ 4 / β_G ^ 2 +
          Real.exp (-(α * δ_Z)) +
          (β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) *
            Real.exp (-((1 / 2 : ℝ) * min (β_G * δ_0) (α * (δ_Z / 2))))) := by
    intro M n _ hM β_G α hβG_min hα t ht p
    have hβG_ge2 : 2 ≤ β_G := hBmin_ge2.trans hβG_min
    have hβG_pos : 0 < β_G := by linarith only [hβG_ge2]
    have hβG_ge1 : 1 ≤ β_G := by linarith only [hβG_ge2]
    have hb_step1 : (2 * |Δβ| + 2) / r_K ≤ β_G :=
      ((le_max_right _ _).trans hβG_min).trans' (le_max_left _ _)
    have hb_step2 : r_K ≤ β_G :=
      (((le_max_right _ _).trans hβG_min).trans' (le_max_right _ _)).trans' (le_max_left _ _)
    have hb_step3 : 2 / c_min ≤ β_G :=
      ((((le_max_right _ _).trans hβG_min).trans' (le_max_right _ _)).trans'
        (le_max_right _ _)).trans' (le_max_left _ _)
    set β_sc : ℝ := r_K * β_G + Δβ
    have hrK_βG : 2 * |Δβ| + 2 ≤ r_K * β_G := by
      rw [mul_comm r_K β_G]; exact (div_le_iff₀ hrK_pos).mp hb_step1
    have hΔβ_lo : -|Δβ| ≤ Δβ := neg_abs_le Δβ
    have hΔβ_hi : Δβ ≤ |Δβ| := le_abs_self Δβ
    have hβsc_lo : (r_K / 2) * β_G + 1 ≤ β_sc := by
      dsimp only [β_sc]; linarith only [hrK_βG, hΔβ_lo]
    have hβsc_ge1 : 1 ≤ β_sc := by
      have hnn : 0 ≤ (r_K / 2) * β_G := by positivity
      linarith only [hβsc_lo, hnn]
    have hβsc_pos : 0 < β_sc := by linarith only [hβsc_ge1]
    have hβsc_hi : β_sc ≤ 2 * r_K * β_G := by
      have habs_nn : 0 ≤ |Δβ| := abs_nonneg Δβ
      dsimp only [β_sc]; linarith only [hrK_βG, hΔβ_hi, habs_nn]
    set κ_eff : ℝ := min β_sc (c_coerc * β_G)
    have hκ_lo : c_min * β_G ≤ κ_eff := by
      dsimp only [κ_eff, c_min]
      refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) hβG_pos.le)
      have h1 : c_min * β_G ≤ (r_K / 2) * β_G :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hβG_pos.le
      linarith only [h1, hβsc_lo]
    have hκ_ge2 : 2 ≤ κ_eff := by
      have h1 : 2 ≤ c_min * β_G := by
        rw [mul_comm]; exact (div_le_iff₀ hcmin_pos).mp hb_step3
      exact h1.trans hκ_lo
    have hκ_pos : 0 < κ_eff := by linarith only [hκ_ge2]
    have hκ_hi : κ_eff ≤ r_K * β_G :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_right hcc_le hβG_pos.le)
    have hlog_βG_ge : Real.log 2 ≤ Real.log β_G := Real.log_le_log (by norm_num) hβG_ge2
    have hlog_βG_pos : 0 < Real.log β_G := lt_of_lt_of_le hlog2_pos hlog_βG_ge
    have hlog_κ_le : Real.log κ_eff ≤ 2 * Real.log β_G := by
      have hrK_sq : r_K * β_G ≤ β_G ^ 2 := by
        calc r_K * β_G ≤ β_G * β_G := mul_le_mul_of_nonneg_right hb_step2 hβG_pos.le
          _ = β_G ^ 2 := (sq β_G).symm
      have hl := Real.log_le_log hκ_pos (hκ_hi.trans hrK_sq)
      rwa [Real.log_pow, Nat.cast_ofNat] at hl
    set δ_cut : ℝ := (p_deg : ℝ) * Real.log κ_eff / κ_eff
    have hlog_κ_pos : 0 < Real.log κ_eff := Real.log_pos (by linarith only [hκ_ge2])
    have hδcut_pos : 0 < δ_cut := div_pos (by positivity) hκ_pos
    -- Rewrite `duhamelActionExpect` as `ymExpect4D G_sc s_t 1 (cube4 M)`
    let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_G α
    let s_t : G_sc → ℝ := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_sc β_G t
    set D_t : ℝ := duhamelBridgeCeiling (d_sc : ℝ) (L.repDim : ℝ) β_sc β_G t
    have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent
      (L.carrier.continuous_wilsonPlaq.comp hπG_cont)
      (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
      (fun g ↦ charPlaq_inv G L.carrier.rep g)
    have hs_t_cont : Continuous s_t :=
      (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
        (hst_laws.1 β_G α) (fun g u ↦ hst_laws.2.1 β_G α u g)
        (hst_laws.2.2.1 β_G α)).1 β_sc β_G t |>.1
    let C_vac : ℝ := β_G * (L.repDim : ℝ) - β_sc * (d_sc : ℝ)
    let Y_p : (Link4D (cube4 M) → G_sc) → ℝ :=
      fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_G α β_sc
        (plaquetteHolonomy4D U p)
    have hYp_cont : Continuous Y_p := by
      dsimp only [Y_p]; unfold bridgeIIPlaqActionDiff
      exact ((continuous_const.mul (hst_laws.1 β_G α)).sub
        (continuous_const.mul hlaws.2.1)).comp (continuous_plaquetteHolonomy4D G_sc p)
    rw [duhamelActionExpect_eq_ymExpect4D_bridge_cogs,
      duhamelActionExpect_eq_ymExpect4D_bridge_cogs]
    have hvar_shift : ymExpect4D G_sc s_t 1 (cube4 M)
          (fun U ↦ (Y_p U - ymExpect4D G_sc s_t 1 (cube4 M) Y_p) ^ 2) ≤
        ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Y_p U - C_vac) ^ 2) := by
      have hm_sub : ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ Y_p U - C_vac) =
          ymExpect4D G_sc s_t 1 (cube4 M) Y_p - C_vac := by
        rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_t_cont 1 (cube4 M)
          (F := Y_p) (F' := fun _ ↦ C_vac) hYp_cont continuous_const,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_t_cont 1 (cube4 M)]
      have hfn_eq : (fun U ↦ (Y_p U - ymExpect4D G_sc s_t 1 (cube4 M) Y_p) ^ 2) =
          fun U ↦ ((Y_p U - C_vac) -
            ymExpect4D G_sc s_t 1 (cube4 M) (fun V ↦ Y_p V - C_vac)) ^ 2 := by
        funext U; rw [hm_sub]; ring
      rw [hfn_eq]
      exact (ymExpect4D_var_le_sq_expect hs_t_cont 1 (hYp_cont.sub continuous_const)).2
    set Λ_lg : ℝ := (1 / 2 : ℝ) * min (β_G * δ_0) (α * (δ_Z / 2))
    let A_const : ℝ :=
      3 * (K_q ^ 2 * β_G ^ 2 * δ_cut ^ 4 + Δβ ^ 2 * δ_cut ^ 2 +
        card_k ^ 2 * Real.exp (-(α * δ_Z)))
    let B_mid : ℝ :=
      3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
        Real.exp (-((p_deg : ℝ) * Real.log κ_eff))
    let B_far : ℝ :=
      3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
        (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2) * Real.exp (-Λ_lg)
    let maj : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
      A_const + (B_mid + B_far) * Real.exp (D_t - s_t (plaquetteHolonomy4D U p))
    have hmaj_cont : Continuous maj :=
      continuous_const.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.sub
          (hs_t_cont.comp (continuous_plaquetteHolonomy4D G_sc p)))))
    have hpt_maj : ∀ U : Link4D (cube4 M) → G_sc, (Y_p U - C_vac) ^ 2 ≤ maj U := fun U ↦
      bridgeIIPlaqActionDiff_sq_pointwise_maj_cogs F_sc L π_G hπG_cont
        π hπ_cont hπ_surj hπ_ker_fin hcompat
        (δ_0 := δ_0) (δ_cut := δ_cut) (p_deg := p_deg)
        hcoerc hpt_q hdrop_lg hCq_pos hβG_pos hβsc_pos hα ht
        hκ_pos rfl hκ_lo rfl rfl (plaquetteHolonomy4D U p)
    have hZ_pos := wilsonPartition4D_pos G_sc hs_t_cont 1 (cube4 M)
    have hBw := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_t_cont 1
    have hi_lhs : Integrable (fun U ↦ wilsonBoltzmann4D s_t 1 U * (Y_p U - C_vac) ^ 2)
        (linkHaar4D G_sc (cube4 M)) :=
      (hBw.mul ((hYp_cont.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_rhs : Integrable (fun U ↦ wilsonBoltzmann4D s_t 1 U * maj U)
        (linkHaar4D G_sc (cube4 M)) :=
      (hBw.mul hmaj_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hexp_le : ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Y_p U - C_vac) ^ 2) ≤
        ymExpect4D G_sc s_t 1 (cube4 M) maj := by
      have hw_nn : ∀ U : Link4D (cube4 M) → G_sc, 0 ≤ wilsonBoltzmann4D s_t 1 U := fun U ↦
          by
        unfold wilsonBoltzmann4D; exact (Real.exp_pos _).le
      unfold ymExpect4D
      exact div_le_div_of_nonneg_right
        (integral_mono hi_lhs hi_rhs fun U ↦
          mul_le_mul_of_nonneg_left (hpt_maj U) (hw_nn U)) hZ_pos.le
    have hexp_maj : ymExpect4D G_sc s_t 1 (cube4 M) maj =
        A_const + (B_mid + B_far) *
          ymExpect4D G_sc s_t 1 (cube4 M)
            (fun U ↦ Real.exp (D_t - s_t (plaquetteHolonomy4D U p))) := by
      dsimp only [maj]
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G_sc hs_t_cont 1 (cube4 M)
          (F := fun _ ↦ A_const)
          (F' := fun U ↦ (B_mid + B_far) * Real.exp (D_t - s_t (plaquetteHolonomy4D U p)))
          continuous_const
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.sub (hs_t_cont.comp (continuous_plaquetteHolonomy4D G_sc p))))),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_t_cont 1 (cube4 M),
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]
    have hmom_p := hmom_lg hM hβsc_ge1 hβG_ge1 hα t ht p
    have hS_hi : (β_sc + β_G) ^ (8 * k_dim) ≤ (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 *
        k_dim) := by
      have hr : (2 * r_K + 1) * β_G = 2 * r_K * β_G + β_G := by ring
      have h1 : β_sc + β_G ≤ (2 * r_K + 1) * β_G := by linarith only [hβsc_hi, hr]
      exact (pow_le_pow_left₀ (by positivity) h1 _).trans_eq (mul_pow _ _ _)
    have hmom_βG : ymExpect4D G_sc s_t 1 (cube4 M)
          (fun U ↦ Real.exp (D_t - s_t (plaquetteHolonomy4D U p))) ≤
        C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim) :=
      hmom_p.trans ((mul_le_mul_of_nonneg_left hS_hi hCint_pos.le).trans_eq (by ring))
    have hnum_cut : (p_deg : ℝ) * Real.log κ_eff ≤ 2 * (p_deg : ℝ) * Real.log β_G :=
      (mul_le_mul_of_nonneg_left hlog_κ_le (Nat.cast_nonneg p_deg)).trans_eq (by ring)
    have hdiv_cut : δ_cut ≤ (2 * (p_deg : ℝ) * Real.log β_G) / (c_min * β_G) := by
      dsimp only [δ_cut]
      exact (div_le_div_of_nonneg_right hnum_cut hκ_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hκ_lo)
    have hδ4_bd : β_G ^ 2 * δ_cut ^ 4 ≤
        (16 * (p_deg : ℝ) ^ 4 / c_min ^ 4) * ((Real.log β_G) ^ 4 / β_G ^ 2) := by
      have hp4 := pow_le_pow_left₀ hδcut_pos.le hdiv_cut 4
      exact (mul_le_mul_of_nonneg_left hp4 (sq_nonneg β_G)).trans_eq (by
        field_simp [hcmin_pos.ne', hβG_pos.ne']; ring)
    have h1_le_lg2 : 1 ≤ (Real.log β_G) ^ 2 / (Real.log 2) ^ 2 :=
      (one_le_div (pow_pos hlog2_pos 2)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog_βG_ge 2)
    have h1_le_lg4 : 1 ≤ (Real.log β_G) ^ 4 / (Real.log 2) ^ 4 :=
      (one_le_div (pow_pos hlog2_pos 4)).mpr (pow_le_pow_left₀ hlog2_pos.le hlog_βG_ge 4)
    have hδ2_bd : δ_cut ^ 2 ≤
        (4 * (p_deg : ℝ) ^ 2 / (c_min ^ 2 * (Real.log 2) ^ 2)) *
          ((Real.log β_G) ^ 4 / β_G ^ 2) := by
      have hp2 : δ_cut ^ 2 ≤ (4 * (p_deg : ℝ) ^ 2 / c_min ^ 2) *
          ((Real.log β_G) ^ 2 / β_G ^ 2) :=
        (pow_le_pow_left₀ hδcut_pos.le hdiv_cut 2).trans_eq (by
          field_simp [hcmin_pos.ne', hβG_pos.ne']; ring)
      have hm := mul_le_mul_of_nonneg_left h1_le_lg2
        (by positivity : 0 ≤ (4 * (p_deg : ℝ) ^ 2 / c_min ^ 2) *
          ((Real.log β_G) ^ 2 / β_G ^ 2))
      rw [mul_one] at hm
      exact hp2.trans (hm.trans_eq (by
        field_simp [hcmin_pos.ne', hlog2_pos.ne', hβG_pos.ne']))
    have hA_bd : A_const ≤ C_poly1 * ((Real.log β_G) ^ 4 / β_G ^ 2) +
        3 * card_k ^ 2 * Real.exp (-(α * δ_Z)) := by
      dsimp only [A_const, C_poly1]
      have m1 : K_q ^ 2 * β_G ^ 2 * δ_cut ^ 4 ≤
          K_q ^ 2 * ((16 * (p_deg : ℝ) ^ 4 / c_min ^ 4) * ((Real.log β_G) ^ 4 / β_G ^ 2)) := by
        calc K_q ^ 2 * β_G ^ 2 * δ_cut ^ 4 = K_q ^ 2 * (β_G ^ 2 * δ_cut ^ 4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hδ4_bd (sq_nonneg K_q)
      have m2 := mul_le_mul_of_nonneg_left hδ2_bd (sq_nonneg Δβ)
      linarith only [m1, m2]
    have hBmid_bd : B_mid * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) ≤
        C_poly2 * ((Real.log β_G) ^ 4 / β_G ^ 2) := by
      have hexp_κ : Real.exp (-((p_deg : ℝ) * Real.log κ_eff)) = (κ_eff ^ p_deg)⁻¹ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hκ_pos]
      have hκ_inv : (κ_eff ^ p_deg)⁻¹ ≤ (c_min ^ p_deg * β_G ^ (8 * k_dim) *
          β_G ^ 4)⁻¹ := by
        have hle_p := pow_le_pow_left₀ (by positivity) hκ_lo p_deg
        have heq_p : (c_min * β_G) ^ p_deg = c_min ^ p_deg * β_G ^ (8 * k_dim) * β_G ^ 4 := by
          dsimp only [p_deg]; rw [mul_pow, pow_add]; ring
        rw [heq_p] at hle_p
        exact inv_anti₀ (by positivity) hle_p
      have hβ2_le : K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 *
          (d_sc : ℝ)) ^ 2 ≤
          (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) * β_G ^ 2 := by
        have hb2_ge1 : 1 ≤ β_G ^ 2 := by
          simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hβG_ge1 2
        have hm_Δ : Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 ≤
            (Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) * β_G ^ 2 :=
          le_mul_of_one_le_right (by positivity) hb2_ge1
        have hr : (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
            β_G ^ 2 =
            K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 +
              (Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) * β_G ^ 2 := by ring
        linarith only [hm_Δ, hr]
      dsimp only [B_mid, C_poly2]
      rw [hexp_κ]
      have hm1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hβ2_le (by norm_num : (0 : ℝ) ≤ 3)) hκ_inv
        (inv_nonneg.mpr (by positivity)) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm1
        (by positivity : 0 ≤ C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim))
      have hcancel :
          3 * ((K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) * β_G ^ 2) *
            (c_min ^ p_deg * β_G ^ (8 * k_dim) * β_G ^ 4)⁻¹ *
            (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) =
          3 * (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) *
            C_interp * ((2 * r_K + 1) ^ (8 * k_dim) / c_min ^ p_deg) * (β_G ^ 2)⁻¹ := by
        field_simp [hcmin_pos.ne', hβG_pos.ne']
      rw [hcancel] at hm2
      have hm3 := mul_le_mul_of_nonneg_left h1_le_lg4
        (by positivity : 0 ≤ 3 * (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 +
          Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2) * C_interp *
          ((2 * r_K + 1) ^ (8 * k_dim) / c_min ^ p_deg) * (β_G ^ 2)⁻¹)
      rw [mul_one] at hm3
      exact hm2.trans (hm3.trans_eq (by simp only [div_eq_mul_inv, mul_inv]; ring))
    have hBfar_bd : B_far * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) ≤
        C_lg_pref * ((β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) * Real.exp (-Λ_lg)) := by
      have hsq_lg : (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2 ≤
          2 * (Real.log card_k) ^ 2 + 8 * (d_sc : ℝ) ^ 2 * α ^ 2 := by
        have s0 : 0 ≤ (Real.log card_k - 2 * (d_sc : ℝ) * α) ^ 2 := sq_nonneg _
        have hr : (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2 +
            (Real.log card_k - 2 * (d_sc : ℝ) * α) ^ 2 =
            2 * (Real.log card_k) ^ 2 + 8 * (d_sc : ℝ) ^ 2 * α ^ 2 := by ring
        linarith only [s0, hr]
      set M_cf : ℝ := max (K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + 8 * (d_sc : ℝ) ^ 2 + 1)
        (Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 + 2 * (Real.log card_k) ^ 2 + 1)
      have hm_le1 : K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 ≤ M_cf := by
        have hnn : 0 ≤ 8 * (d_sc : ℝ) ^ 2 + 1 := by positivity
        exact (by linarith only [hnn] : K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 ≤
          K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + 8 * (d_sc : ℝ) ^ 2 + 1).trans (le_max_left _ _)
      have hm_le2 : 8 * (d_sc : ℝ) ^ 2 ≤ M_cf := by
        have hnn : 0 ≤ K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 := by positivity
        exact (by linarith only [hnn] :
          8 * (d_sc : ℝ) ^ 2 ≤
            K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + 8 * (d_sc : ℝ) ^ 2 + 1).trans (le_max_left _ _)
      have hm_le3 : Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 + 2 * (Real.log card_k) ^ 2 ≤ M_cf :=
        (by linarith : Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 + 2 * (Real.log card_k) ^ 2 ≤
          Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 + 2 * (Real.log card_k) ^ 2 +
              1).trans (le_max_right _ _)
      have hpoly_le : K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 *
          (d_sc : ℝ)) ^ 2 +
            (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2 ≤
          M_cf * (β_G ^ 2 + α ^ 2 + 1) := by
        have p1 := mul_le_mul_of_nonneg_right hm_le1 (sq_nonneg β_G)
        have p2 := mul_le_mul_of_nonneg_right hm_le2 (sq_nonneg α)
        have hr1 : K_q ^ 2 * (2 * (d_sc : ℝ)) ^ 4 * β_G ^ 2 =
            K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 := by ring
        have hr2 : M_cf * (β_G ^ 2 + α ^ 2 + 1) =
            M_cf * β_G ^ 2 + M_cf * α ^ 2 + M_cf := by ring
        linarith only [p1, p2, hm_le3, hsq_lg, hr1, hr2]
      dsimp only [B_far, C_lg_pref]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpoly_le (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : 0 ≤ Real.exp (-Λ_lg) *
          (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)))
      calc 3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
              (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2) * Real.exp (-Λ_lg) *
            (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim))
          = 3 * (K_q ^ 2 * β_G ^ 2 * (2 * (d_sc : ℝ)) ^ 4 + Δβ ^ 2 * (2 * (d_sc : ℝ)) ^ 2 +
              (Real.log card_k + 2 * (d_sc : ℝ) * α) ^ 2) *
            (Real.exp (-Λ_lg) * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 *
                k_dim))) := by
              ring
        _ ≤ 3 * (M_cf * (β_G ^ 2 + α ^ 2 + 1)) *
            (Real.exp (-Λ_lg) * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 *
                k_dim))) := hm
        _ = 3 * M_cf * C_interp * (2 * r_K + 1) ^ (8 * k_dim) *
            ((β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) * Real.exp (-Λ_lg)) := by ring
    have hB_tot : (B_mid + B_far) * ymExpect4D G_sc s_t 1 (cube4 M)
          (fun U ↦ Real.exp (D_t - s_t (plaquetteHolonomy4D U p))) ≤
        C_poly2 * ((Real.log β_G) ^ 4 / β_G ^ 2) +
          C_lg_pref * ((β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) * Real.exp (-Λ_lg)) := by
      have hnn : 0 ≤ B_mid + B_far := by dsimp only [B_mid, B_far]; positivity
      calc (B_mid + B_far) * ymExpect4D G_sc s_t 1 (cube4 M)
              (fun U ↦ Real.exp (D_t - s_t (plaquetteHolonomy4D U p)))
          ≤ (B_mid + B_far) * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) :=
            mul_le_mul_of_nonneg_left hmom_βG hnn
        _ = B_mid * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) +
            B_far * (C_interp * (2 * r_K + 1) ^ (8 * k_dim) * β_G ^ (8 * k_dim)) :=
            add_mul B_mid B_far _
        _ ≤ C_poly2 * ((Real.log β_G) ^ 4 / β_G ^ 2) +
            C_lg_pref * ((β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) * Real.exp (-Λ_lg)) :=
            add_le_add hBmid_bd hBfar_bd
    set X1 : ℝ := (Real.log β_G) ^ 4 / β_G ^ 2
    set X2 : ℝ := Real.exp (-(α * δ_Z))
    set X3 : ℝ := (β_G ^ 2 + α ^ 2 + 1) * β_G ^ (8 * k_dim) * Real.exp (-Λ_lg)
    have hX1_nn : 0 ≤ X1 := by dsimp only [X1]; positivity
    have hX2_nn : 0 ≤ X2 := (Real.exp_pos _).le
    have hX3_nn : 0 ≤ X3 := by dsimp only [X3]; positivity
    have hcp1_nn : 0 ≤ C_poly1 := by dsimp only [C_poly1]; positivity
    have hcp2_nn : 0 ≤ C_poly2 := by dsimp only [C_poly2]; positivity
    have hclg_nn : 0 ≤ C_lg_pref := by dsimp only [C_lg_pref]; positivity
    have hck_nn : 0 ≤ 3 * card_k ^ 2 := by positivity
    have hsum_c12 : C_poly1 + C_poly2 ≤ C_var := by
      dsimp only [C_var]; linarith only [hclg_nn, hck_nn]
    have hc3 : 3 * card_k ^ 2 ≤ C_var := by
      dsimp only [C_var]; linarith only [hcp1_nn, hcp2_nn, hclg_nn]
    have hc4 : C_lg_pref ≤ C_var := by
      dsimp only [C_var]; linarith only [hcp1_nn, hcp2_nn, hck_nn]
    calc ymExpect4D G_sc s_t 1 (cube4 M)
            (fun U ↦ (Y_p U - ymExpect4D G_sc s_t 1 (cube4 M) Y_p) ^ 2)
        ≤ ymExpect4D G_sc s_t 1 (cube4 M) (fun U ↦ (Y_p U - C_vac) ^ 2) := hvar_shift
      _ ≤ ymExpect4D G_sc s_t 1 (cube4 M) maj := hexp_le
      _ ≤ (C_poly1 + C_poly2) * X1 + 3 * card_k ^ 2 * X2 + C_lg_pref * X3 := by
          rw [hexp_maj]; linarith only [hA_bd, hB_tot, add_mul C_poly1 C_poly2 X1]
      _ ≤ C_var * X1 + C_var * X2 + C_var * X3 :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right hsum_c12 hX1_nn)
            (mul_le_mul_of_nonneg_right hc3 hX2_nn))
            (mul_le_mul_of_nonneg_right hc4 hX3_nn)
      _ = C_var * (X1 + X2 + X3) := by ring
  refine ⟨⟨C_var, B_min, δ_0, hCvar_pos, hBmin_ge2, hδ0_pos, hpart1⟩, ?_⟩
  intro ℓ_conf hℓ M₁ _ β_cross hβc δβ hδ_lo hδ_zero K
  obtain ⟨ε_diffVar, hε_nn, hε_zero, hnear12_zero, hnear6_sqrt_zero, hev⟩ :=
    twoLoop_bridgeIIVar_rhs_tendsto_zero_cogs L hCvar_pos hBmin_ge2 hδ0_pos hδZ_pos k_dim
      hℓ (M₁ := M₁) hβc hδ_lo hδ_zero
  refine ⟨ε_diffVar, hε_nn, hε_zero, hnear12_zero, hnear6_sqrt_zero, ?_⟩
  filter_upwards [hev] with m ⟨hm_min, hα_nn, hrhs_le⟩ t ht p
  have : NeZero (twoLoopTorusSide M₁ K m) :=
    ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hside_even : twoLoopTorusSide M₁ K m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := by
    unfold twoLoopTorusSide; ring
  exact (hpart1 hside_even hm_min hα_nn t ht p).trans hrhs_le


private lemma ymExpect4D_sqrt_var_le_of_sup_cogs
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {f : (Link4D N → G) → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hsup : ∀ U : Link4D N → G, |f U| ≤ B) :
    Real.sqrt (ymExpect4D G s β N (fun U ↦ (f U - ymExpect4D G s β N f) ^ 2)) ≤ B := by
  have hvar_le := (ymExpect4D_var_le_sq_expect hs β hf).2
  have hdiff_nn : 0 ≤ ymExpect4D G s β N (fun U ↦ B ^ 2 - (f U) ^ 2) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun U ↦ by
      have hsq : (f U) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (f U)]; exact pow_le_pow_left₀ (abs_nonneg _) (hsup U) 2
      linarith
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N
      (F := fun _ ↦ B ^ 2) (F' := fun U ↦ (f U) ^ 2) continuous_const (hf.pow 2),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (B ^ 2)] at hdiff_nn
  exact (Real.sqrt_le_sqrt (hvar_le.trans (by linarith))).trans_eq (Real.sqrt_sq hB)

private lemma near_grow_le_div_pow6_cogs {m d : ℕ} (hd_lt : d < cogsNearRadius m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ ((cogsNearRadius m : ℝ) ^ 6 * ε) / ((d + 1 : ℕ) : ℝ) ^ 6 := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd_le : ((d + 1 : ℕ) : ℝ) ≤ (cogsNearRadius m : ℝ) := by
    have hnat : d + 1 ≤ cogsNearRadius m := by omega
    exact_mod_cast hnat
  have hpow_le : ((d + 1 : ℕ) : ℝ) ^ 6 ≤ (cogsNearRadius m : ℝ) ^ 6 :=
    pow_le_pow_left₀ hd1_pos.le hd_le 6
  rw [le_div_iff₀ (pow_pos hd1_pos 6)]
  have hm := mul_le_mul_of_nonneg_left hpow_le hε
  linarith

private lemma near4_le_div_pow6_cogs {d : ℕ} (hd_lt : d < 4) {ε : ℝ} (hε : 0 ≤ ε) :
    ε ≤ (4096 * ε) / ((d + 1 : ℕ) : ℝ) ^ 6 := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hd_le4 : ((d + 1 : ℕ) : ℝ) ≤ 4 := by
    have hnat : d + 1 ≤ 4 := by omega
    exact_mod_cast hnat
  have hpow_le : ((d + 1 : ℕ) : ℝ) ^ 6 ≤ 4096 := by
    calc ((d + 1 : ℕ) : ℝ) ^ 6 ≤ (4 : ℝ) ^ 6 := pow_le_pow_left₀ hd1_pos.le hd_le4 6
      _ = 4096 := by norm_num
  rw [le_div_iff₀ (pow_pos hd1_pos 6)]
  have hm := mul_le_mul_of_nonneg_left hpow_le hε
  linarith

/-- **`COGS2c-0` (`boundedObs_nearZone_duhamelCov_tendsto_zero` — `0` open hypotheses):**
    Unconditional Cauchy–Schwarz corollary of `COGS2b.2`: for **every** `m`-uniformly bounded
    observable family `|Ψ m U| ≤ B_Ψ` (`0 ≤ B_Ψ`, e.g. unrescaled `plaqCubeCellField` with
    `B_Ψ = 1`), both the good-event-restricted and full Duhamel covariances against
    `bridgeIIPlaqActionDiff` across all near-zone plaquettes `plaqMinSiteDist < cogsNearRadius m`
    are bounded by `ε_near_bdd m / (d_p + 1)^6` with `ε_near_bdd m → 0`! -/
theorem boundedObs_nearZone_duhamelCov_tendsto_zero
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    (Δβ : ℝ) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ)
    {B_Ψ : ℝ} (hBΨ : 0 ≤ B_Ψ)
    (Ψ : (m : ℕ) → (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hΨ_cont : ∀ m : ℕ, Continuous (Ψ m))
    (hΨ_sup : ∀ (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |Ψ m U| ≤ B_Ψ) :
    ∃ ε_near_bdd : ℕ → ℝ,
      (∀ m : ℕ, 0 ≤ ε_near_bdd m) ∧
      Tendsto ε_near_bdd atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ {n' : ℕ} (x_ins : Fin n' → Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m))),
          plaqMinSiteDist (twoLoopTorusSide M₁ K m) x_ins p < cogsNearRadius m →
          (∀ {E : Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)},
            MeasurableSet E →
            |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
              (wilsonAction4D F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ))
              (wilsonAction4D
                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                  L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (superAlphaSchedule
                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                    (twoLoopSpacing ℓ_conf M₁) m))
                (twoLoopBetaSchedule G L β_cross δβ m))
              (E.indicator fun U ↦
                (Ψ m U -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          Δβ))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (Ψ m) t) *
                (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
                    (plaquetteHolonomy4D U p) -
                  duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                    (wilsonAction4D F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          Δβ))
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                        L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m))
                      (twoLoopBetaSchedule G L β_cross δβ m))
                    (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                      hπG_ker_fin.fintype L.carrier.wilsonPlaq
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
                      (plaquetteHolonomy4D V p)) t)) t| ≤
              ε_near_bdd m /
                ((plaqMinSiteDist (twoLoopTorusSide M₁ K m) x_ins p + 1 : ℕ) : ℝ) ^ 6) ∧
          |duhamelActionCovPair (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
            (wilsonAction4D F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ))
            (wilsonAction4D
              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (superAlphaSchedule
                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                  (twoLoopSpacing ℓ_conf M₁) m))
              (twoLoopBetaSchedule G L β_cross δβ m))
            (Ψ m)
            (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (superAlphaSchedule
                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                (twoLoopSpacing ℓ_conf M₁) m)
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ)
              (plaquetteHolonomy4D U p)) t| ≤
            ε_near_bdd m /
              ((plaqMinSiteDist (twoLoopTorusSide M₁ K m) x_ins p + 1 : ℕ) : ℝ) ^ 6 := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨ε_dv, _hdv_nn, _hdv_z, _, hnear6_rt_z, hdv_ev⟩ :=
    (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero F_sc L π_G hπG_cont
      hπG_surj hπG_cent hπG_ker_fin π hπ_cont hπ_surj hπ_ker_fin hcompat hfaith_G Δβ).2
      hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent hsP_cont
    (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
    (fun g ↦ charPlaq_inv G L.carrier.rep g)
  let ε_near_bdd : ℕ → ℝ := fun m ↦ (cogsNearRadius m : ℝ) ^ 6 * (B_Ψ *
      Real.sqrt (ε_dv m))
  have hnn : ∀ m : ℕ, 0 ≤ ε_near_bdd m := fun m ↦
    mul_nonneg (by positivity) (mul_nonneg hBΨ (Real.sqrt_nonneg _))
  have hz : Tendsto ε_near_bdd atTop (𝓝 0) := by
    have hm := hnear6_rt_z.const_mul B_Ψ
    rw [mul_zero] at hm
    exact hm.congr fun m ↦ by dsimp only [ε_near_bdd]; ring
  refine ⟨ε_near_bdd, hnn, hz, ?_⟩
  filter_upwards [hdv_ev] with m hdv_m t ht _n' x_ins p hd_lt
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
  let α_m := superAlphaSchedule (centralKernelPlaqGap F_sc π_G) (twoLoopSpacing ℓ_conf M₁) m
  let β_scm := killingCouplingRatio F_sc L * β_Gm + Δβ
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_Gm α_m
  let s_t := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed β_scm β_Gm t
  have hs_t_c : Continuous s_t :=
    (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
      (hst_laws.1 β_Gm α_m) (fun g u ↦ hst_laws.2.1 β_Gm α_m u g)
      (hst_laws.2.2.1 β_Gm α_m)).1 β_scm β_Gm t |>.1
  let Yp : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
    bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_Gm α_m β_scm
      (plaquetteHolonomy4D U p)
  have hYp_c : Continuous Yp := by
    dsimp only [Yp]; unfold bridgeIIPlaqActionDiff
    exact ((continuous_const.mul (hst_laws.1 β_Gm α_m)).sub
      (continuous_const.mul hlaws.2.1)).comp (continuous_plaquetteHolonomy4D G_sc p)
  have hind : ∀ {E : Set (Link4D (cube4 N_m) → G_sc)}, MeasurableSet E →
      |duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm)
        (E.indicator fun U ↦
          (Ψ m U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm) (Ψ m) t) *
          (Yp U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm) Yp t)) t| ≤
        ε_near_bdd m / ((plaqMinSiteDist N_m x_ins p + 1 : ℕ) : ℝ) ^ 6 := by
    intro E hE
    rw [duhamelActionExpect_eq_ymExpect4D_bridge_cogs]
    let f_m : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
      Ψ m U - ymExpect4D G_sc s_t 1 (cube4 N_m) (Ψ m)
    let g_m : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
      Yp U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm) Yp t
    have hm_eq : duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm) (Ψ m) t =
        ymExpect4D G_sc s_t 1 (cube4 N_m) (Ψ m) :=
      duhamelActionExpect_eq_ymExpect4D_bridge_cogs _ _ _ _ t (Ψ m)
    simp_rw [hm_eq]
    have hcs := ymExpect4D_indicator_mul_le_sqrt_sq_cogs hs_t_c 1 hE
      (f := f_m) (g := g_m) ((hΨ_cont m).sub continuous_const) (hYp_c.sub continuous_const)
    have hrt1 : Real.sqrt (ymExpect4D G_sc s_t 1 (cube4 N_m) (fun U ↦ (f_m U) ^ 2)) ≤ B_Ψ :=
      ymExpect4D_sqrt_var_le_of_sup_cogs hs_t_c 1 (hΨ_cont m) hBΨ (hΨ_sup m)
    have h2 := hdv_m t ht p
    rw [duhamelActionExpect_eq_ymExpect4D_bridge_cogs] at h2
    have hprod : |ymExpect4D G_sc s_t 1 (cube4 N_m) (E.indicator fun U ↦ f_m U * g_m U)| ≤
        B_Ψ * Real.sqrt (ε_dv m) :=
      hcs.trans (mul_le_mul hrt1 (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) hBΨ)
    exact hprod.trans (near_grow_le_div_pow6_cogs hd_lt (mul_nonneg hBΨ (Real.sqrt_nonneg _)))
  refine ⟨fun hE ↦ hind hE, ?_⟩
  have huniv := hind MeasurableSet.univ
  rwa [Set.indicator_univ] at huniv

/-- Exact zero-hypothesis 2-point centering-shift identity (`§9CL.5` & `§9CM`):
    replacing `fieldMean s₁ β₁` by `fieldMean s₀ β₀` in `siteCorr s₀ β₀ ... 2 y`
    shifts the
    2-point correlation by `(Z * (fieldMean s₀ β₀ - fieldMean s₁ β₁)) ^ 2 = δ_μ ^ 2`
    identically — requiring **zero one-site `L²` or spectator-moment hypotheses**! -/
theorem twoPoint_siteCorr_centering_shift_eq_sq
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s₀ s₁ s : G_sc → ℝ} (hs₀ : Continuous s₀) (hs : Continuous s)
    (Z β₀ β₁ : ℝ) {M : ℕ} [NeZero M] (a : ℝ) (y : SpacetimeN 2) :
    siteCorr s₀ β₀ (cube4 M) a
        (aff Z (fieldMean s₁ β₁ (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s)) 2 y -
      siteCorr s₀ β₀ (cube4 M) a
        (aff Z (fieldMean s₀ β₀ (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s)) 2 y =
      (Z * (fieldMean s₀ β₀ (cube4 M) (plaqCubeCellField s) -
        fieldMean s₁ β₁ (cube4 M) (plaqCubeCellField s))) ^ 2 := by
  let φ₁ : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    aff Z (fieldMean s₁ β₁ (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s)
  let Φ₀ : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    aff Z (fieldMean s₀ β₀ (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s)
  have hcont_cell : ∀ x : Site4D (cube4 M), Continuous (plaqCubeCellField s x) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov_cell : ∀ (x v : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U :=
    fun x v U ↦ plaqCubeCellField_shift s x v U
  let κ₁ : ℝ := fieldMean s₁ β₁ (cube4 M) (plaqCubeCellField s)
  have hcent_eq : centred s₀ β₀ (cube4 M) φ₁ = Φ₀ := by
    dsimp only [φ₁, Φ₀, κ₁]
    rw [centred_aff hs₀ β₀ Z κ₁ hcont_cell]
    funext x U; unfold centred aff; rfl
  have htwo := siteCorr_two_centred (φ := φ₁) hs₀ β₀ a (cont_aff Z κ₁ hcont_cell)
    (cov_aff Z κ₁ hcov_cell) y
  rw [hcent_eq, fieldMean_aff hs₀ β₀ Z κ₁ hcont_cell] at htwo
  dsimp only [φ₁, Φ₀, κ₁] at htwo
  linarith only [htwo]

/-- Dyadic mesoscopic lattice radius `2 ^ (m / 2) + 4` (`cogsDyadicRadius m * a_m ~ 2^{-m/2} →
0`),
    outside which good-event ball Combes–Thomas decay `exp(-(γ_ct / 4) * 2 ^ (m / 2))` crushes
    all
    deterministic `O(2^{4 n m})` rescaled field sup bounds without any `M_L2` hypothesis. -/
def cogsDyadicRadius (m : ℕ) : ℕ :=
  2 ^ (m / 2) + 4

/-- **`§9CL.5` Separated-Shell `Φ₀`-Centered Bridge-II Collar Hypothesis
    (`SeparatedShellCollarBridgeIIHyp`):**
    Routes Bridge II strictly on separated shells `y ∈ offDiagShell4D n δ` (`2 ≤ n`) via the
    `(F_sc.wilsonPlaq, β_sc)`-centered intermediate field `Φ₀`, eliminating **100% of `n = 1`
    clauses (`0` `M_L2_1`, `0` `ε_col1`, `0` `ε_near1`), `0` `M_L2`, and `0` `M_spec`**! -/
def SeparatedShellCollarBridgeIIHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (_hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_col ε_near ε_cent ε_qcol : ℕ → ℝ),
          (∀ m : ℕ, 0 ≤ ε_col m) ∧ (∀ m : ℕ, 0 ≤ ε_near m) ∧
          (∀ m : ℕ, 0 ≤ ε_cent m) ∧ (∀ m : ℕ, 0 ≤ ε_qcol m) ∧
          Tendsto ε_col atTop (𝓝 0) ∧ Tendsto ε_near atTop (𝓝 0) ∧
          Tendsto ε_cent atTop (𝓝 0) ∧ Tendsto ε_qcol atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              4 ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p →
              ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p)) p.1,
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1,
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 W u_in)
                      (fun u_in ↦
                        @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) p))
                      (fun u_in ↦ 1 *
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in W) q) -
                        duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
                2 * Real.sqrt
                    (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun U ↦
                        ((∏ i : Fin n,
                            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
                                m)
                              (fieldMean
                                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (superAlphaSchedule
                                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                      hπG_ker_fin.fintype)
                                    (twoLoopSpacing ℓ_conf M₁) m))
                                (twoLoopBetaSchedule G L β_cross δβ m)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                          duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                            (wilsonAction4D F_sc.wilsonPlaq
                              (killingCouplingRatio F_sc L *
                                  twoLoopBetaSchedule G L β_cross δβ m +
                                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                            (wilsonAction4D
                              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                                (superAlphaSchedule
                                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype)
                                  (twoLoopSpacing ℓ_conf M₁) m))
                              (twoLoopBetaSchedule G L β_cross δβ m))
                            (fun V ↦ ∏ i : Fin n,
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean
                                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (superAlphaSchedule
                                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                        hπG_ker_fin.fintype)
                                      (twoLoopSpacing ℓ_conf M₁) m))
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) ^ 2) t) *
                  (768 * ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 +
                            2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt
                      (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                        (wilsonAction4D F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                        (wilsonAction4D
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m))
                        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                            (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                            p.1).indicator (fun W ↦ (η_col W) ^ 2)) t)) ≤
                  ε_col m /
                    ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p +
                            1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < 4 →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤ ε_near m) ∧
            |siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
              siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε_cent m ∧
            (∀ j : Fin n,
              ∃ η_qcol : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_qcol ∧ (∀ W, 0 ≤ η_qcol W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (2 ^ (m / 2) + 2)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)))
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) W u_in)
                      (fun u_in ↦
                        cubeQuarticDefectField F_sc L π_G (twoLoopSpacing ℓ_conf M₁ m)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                          (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in (fun _ ↦ 1)))
                      (fun u_in ↦
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
                          (F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in W) q) -
                            F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                                u_in (fun _ ↦ 1)) q))) τ| ≤ η_qcol W) ∧
                2 * Real.sqrt
                    (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (fun U ↦
                        ((∏ i ∈ Finset.univ.erase j,
                            (if i.1 < j.1 then
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean F_sc.wilsonPlaq
                                  (killingCouplingRatio F_sc L *
                                      twoLoopBetaSchedule G L β_cross δβ m +
                                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                             else
                              faithfulRescaledCubeField F_sc
                                (killingAmplitudeRatio F_sc L *
                                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                (killingCouplingRatio F_sc L *
                                    twoLoopBetaSchedule G L β_cross δβ m +
                                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)) -
                          ymExpect4D G_sc F_sc.wilsonPlaq
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (fun V ↦ ∏ i ∈ Finset.univ.erase j,
                              (if i.1 < j.1 then
                                aff (canonicalCubeScale (killingRatio L)
                                    (twoLoopSpacing ℓ_conf M₁) m)
                                  (fieldMean F_sc.wilsonPlaq
                                    (killingCouplingRatio F_sc L *
                                        twoLoopBetaSchedule G L β_cross δβ m +
                                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj
                                          hπ_ker_fin)
                                    (cube4 (twoLoopTorusSide M₁ K m))
                                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V
                               else
                                faithfulRescaledCubeField F_sc
                                  (killingAmplitudeRatio F_sc L *
                                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                  (killingCouplingRatio F_sc L *
                                      twoLoopBetaSchedule G L β_cross δβ m +
                                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V))) ^ 2)) *
                  (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                          (2 ^ (m / 2) + 2)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))).indicator
                        (fun W ↦ (η_qcol W) ^ 2)))) ≤ ε_qcol m)

/-- **Growing-Near-Radius Bridge-II Collar Hypothesis (`GrowingNearRadiusCollarBridgeIIHyp`):**
    Requires good-event ball collar bounds **only** outside the diverging dyadic mesoscopic radius
    `cogsDyadicRadius m = 2 ^ (m / 2) + 4 → +∞`
    (`0` `n = 1` clauses, `0` `M_L2`, `0` `M_spec`). -/
def GrowingNearRadiusCollarBridgeIIHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (_hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_col ε_near ε_cent ε_qcol : ℕ → ℝ),
          (∀ m : ℕ, 0 ≤ ε_col m) ∧ (∀ m : ℕ, 0 ≤ ε_near m) ∧
          (∀ m : ℕ, 0 ≤ ε_cent m) ∧ (∀ m : ℕ, 0 ≤ ε_qcol m) ∧
          Tendsto ε_col atTop (𝓝 0) ∧ Tendsto ε_near atTop (𝓝 0) ∧
          Tendsto ε_cent atTop (𝓝 0) ∧ Tendsto ε_qcol atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              cogsDyadicRadius m ≤ plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p →
              ∃ η_col : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_col ∧ (∀ W, 0 ≤ η_col W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                  (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p)) p.1,
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m)
                    (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1,
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m)
                        (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2) p.1)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 u_in +
                        ballCollarAction
                          (duhamelBridgePlaq F_sc.wilsonPlaq
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (twoLoopBetaSchedule G L β_cross δβ m) t)
                          1 (twoLoopTorusSide M₁ K m)
                          (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                            (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                          p.1 W u_in)
                      (fun u_in ↦
                        @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m)
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) p))
                      (fun u_in ↦ 1 *
                        (duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in W) q) -
                        duhamelBridgePlaq F_sc.wilsonPlaq
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopBetaSchedule G L β_cross δβ m) t
                          (plaquetteHolonomy4D
                            (patchBallLinks (twoLoopTorusSide M₁ K m)
                              (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2)
                              p.1 u_in (fun _ ↦ 1)) q))) τ| ≤ η_col W) ∧
                2 * Real.sqrt
                    (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun U ↦
                        ((∏ i : Fin n,
                            aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
                                m)
                              (fieldMean
                                (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (superAlphaSchedule
                                    (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                      hπG_ker_fin.fintype)
                                    (twoLoopSpacing ℓ_conf M₁) m))
                                (twoLoopBetaSchedule G L β_cross δβ m)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                              (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                          duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                            (wilsonAction4D F_sc.wilsonPlaq
                              (killingCouplingRatio F_sc L *
                                  twoLoopBetaSchedule G L β_cross δβ m +
                                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                            (wilsonAction4D
                              (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                                L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                                (superAlphaSchedule
                                  (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype)
                                  (twoLoopSpacing ℓ_conf M₁) m))
                              (twoLoopBetaSchedule G L β_cross δβ m))
                            (fun V ↦ ∏ i : Fin n,
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean
                                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G
                                    hπG_ker_fin.fintype L.carrier.wilsonPlaq
                                    (twoLoopBetaSchedule G L β_cross δβ m)
                                    (superAlphaSchedule
                                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                        hπG_ker_fin.fintype)
                                      (twoLoopSpacing ℓ_conf M₁) m))
                                  (twoLoopBetaSchedule G L β_cross δβ m)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) ^ 2) t) *
                  (768 * ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p / 2 +
                            2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt
                      (duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                        (wilsonAction4D F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                        (wilsonAction4D
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m))
                        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                            (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                            p.1).indicator (fun W ↦ (η_col W) ^ 2)) t)) ≤
                  ε_col m /
                    ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p +
                            1 : ℕ) : ℝ) ^ 6) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < cogsDyadicRadius m →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤
                ε_near m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6) ∧
            |siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
              siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε_cent m ∧
            (∀ j : Fin n,
              ∃ η_qcol : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ,
                Continuous η_qcol ∧ (∀ W, 0 ≤ η_qcol W) ∧
                (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (2 ^ (m / 2) + 2)
                    (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                  ∀ τ ∈ Set.Icc (0 : ℝ) 1,
                  ∀ q ∈ ballCollarPlaqFinset (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                      (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)),
                    |duhamelActionCovPair
                      (ballLinkHaar G_sc (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)))
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) (fun _ ↦ 1) u_in)
                      (fun u_in ↦
                        ballBulkAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in +
                        ballCollarAction F_sc.wilsonPlaq
                          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                          (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) W u_in)
                      (fun u_in ↦
                        cubeQuarticDefectField F_sc L π_G (twoLoopSpacing ℓ_conf M₁ m)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                          (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                            (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                              (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in (fun _ ↦ 1)))
                      (fun u_in ↦
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin) *
                          (F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j)) u_in W) q) -
                            F_sc.wilsonPlaq (plaquetteHolonomy4D
                              (patchBallLinks (twoLoopTorusSide M₁ K m) (2 ^ (m / 2))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))
                                u_in (fun _ ↦ 1)) q))) τ| ≤ η_qcol W) ∧
                2 * Real.sqrt
                    (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      (fun U ↦
                        ((∏ i ∈ Finset.univ.erase j,
                            (if i.1 < j.1 then
                              aff (canonicalCubeScale (killingRatio L)
                                  (twoLoopSpacing ℓ_conf M₁) m)
                                (fieldMean F_sc.wilsonPlaq
                                  (killingCouplingRatio F_sc L *
                                      twoLoopBetaSchedule G L β_cross δβ m +
                                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U
                             else
                              faithfulRescaledCubeField F_sc
                                (killingAmplitudeRatio F_sc L *
                                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                (killingCouplingRatio F_sc L *
                                    twoLoopBetaSchedule G L β_cross δβ m +
                                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                (cube4 (twoLoopTorusSide M₁ K m))
                                (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U)) -
                          ymExpect4D G_sc F_sc.wilsonPlaq
                            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                              hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (fun V ↦ ∏ i ∈ Finset.univ.erase j,
                              (if i.1 < j.1 then
                                aff (canonicalCubeScale (killingRatio L)
                                    (twoLoopSpacing ℓ_conf M₁) m)
                                  (fieldMean F_sc.wilsonPlaq
                                    (killingCouplingRatio F_sc L *
                                        twoLoopBetaSchedule G L β_cross δβ m +
                                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj
                                          hπ_ker_fin)
                                    (cube4 (twoLoopTorusSide M₁ K m))
                                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V
                               else
                                faithfulRescaledCubeField F_sc
                                  (killingAmplitudeRatio F_sc L *
                                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                                  (killingCouplingRatio F_sc L *
                                      twoLoopBetaSchedule G L β_cross δβ m +
                                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                                  (cube4 (twoLoopTorusSide M₁ K m))
                                  (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                                    (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V))) ^ 2)) *
                  (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
                    Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (cube4 (twoLoopTorusSide M₁ K m))
                      ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                          (2 ^ (m / 2) + 2)
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y j))).indicator
                        (fun W ↦ (η_qcol W) ^ 2)))) ≤ ε_qcol m)

/-- **`COGS2c-1` (`growingNearRadiusCollar_of_separatedShell`):**
    Every `SeparatedShellCollarBridgeIIHyp` witness satisfies `GrowingNearRadiusCollarBridgeIIHyp`
    by combining `4 ≤ cogsDyadicRadius m` with `shiftedSpanningCutSet_collar_split_of_le` +
    `SPQV2b` across `4 ≤ d_p < cogsDyadicRadius m`. -/
theorem growingNearRadiusCollar_of_separatedShell
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hsep : SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf) :
    GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨ε₀, hε₀_pos, hcore⟩ := hsep
  obtain ⟨_, _, _, _, _, hspqv2b_part2⟩ :=
    duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox F_sc L π_G
      hπG_cont hπG_surj hπG_cent hfaith_G hε₀_pos
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨ε₀, hε₀_pos,
      fun {M₁} iM₁ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
  have : NeZero M₁ := iM₁
  let Δβ := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  obtain ⟨hbI, hn_all⟩ := hcore hβc hδ_lo hδ_zero K hK_top hcold
  refine ⟨hbI, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  obtain ⟨ε_c, ε_nr, ε_ct, ε_qc,
    hc_nn, hnr_nn, hct_nn, hqc_nn, hc_z, hnr_z, hct_z, hqc_z, hn_ev⟩ := hn_all hn hδ
  obtain ⟨ε_tl, htl_nn, htl_z, htl_ev⟩ :=
    hspqv2b_part2 hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K Δβ n
  let ε_nr_dyad : ℕ → ℝ := fun m ↦ ε_c m + (2 : ℝ) ^ n * ε_tl m + 4096 * ε_nr m
  have hnr_d_nn : ∀ m : ℕ, 0 ≤ ε_nr_dyad m := fun m ↦ by
    dsimp only [ε_nr_dyad]; have := hc_nn m; have := htl_nn m; have := hnr_nn m; positivity
  have hnr_d_z : Tendsto ε_nr_dyad atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ (2 : ℝ) ^ n * ε_tl m) atTop (𝓝 0) := by
      simpa only [mul_zero] using htl_z.const_mul ((2 : ℝ) ^ n)
    have h2 : Tendsto (fun m ↦ 4096 * ε_nr m) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnr_z.const_mul 4096
    have h12 : Tendsto (fun m ↦ ε_c m + (2 : ℝ) ^ n * ε_tl m) atTop (𝓝 0) := by
      simpa only [add_zero] using hc_z.add h1
    simpa only [add_zero] using h12.add h2
  refine ⟨ε_c, ε_nr_dyad, ε_ct, ε_qc,
    hc_nn, hnr_d_nn, hct_nn, hqc_nn, hc_z, hnr_d_z, hct_z, hqc_z, ?_⟩
  filter_upwards [hn_ev, htl_ev] with m hm htl_m y hy_sh hy_bl
  obtain ⟨hcol_b, hnr_b, hcent_b, hqcol_b⟩ := hm y hy_sh hy_bl
  have hge4_dyad : 4 ≤ cogsDyadicRadius m := Nat.le_add_left 4 (2 ^ (m / 2))
  refine ⟨fun t ht p hd ↦ hcol_b t ht p (hge4_dyad.trans hd),
    fun t ht p _hd_lt ↦ ?_, hcent_b, hqcol_b⟩
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let a_m := twoLoopSpacing ℓ_conf M₁ m
  let Z_Gm := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
  let β_Gm := twoLoopBetaSchedule G L β_cross δβ m
  let α_m := superAlphaSchedule (centralKernelPlaqGap F_sc π_G) (twoLoopSpacing ℓ_conf M₁) m
  let β_scm := killingCouplingRatio F_sc L * β_Gm + Δβ
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_Gm α_m
  let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
  set d_p := plaqMinSiteDist N_m x_y p
  by_cases hd4 : 4 ≤ d_p
  · have hR1 : 1 ≤ d_p / 2 := by omega
    have hR_le : d_p / 2 + 2 ≤ spqvCutRadius m d_p := le_max_left _ _
    have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
    obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol_b t ht p hd4
    have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
      β_Gm α_m β_scm Z_Gm (M := N_m)
    have hΨ_cont : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
        ∏ i : Fin n,
          aff Z_Gm (fieldMean s_tamed β_Gm (cube4 N_m)
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) :=
      continuous_finsetProd Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub continuous_const)
    have hYp_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
        bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_Gm α_m β_scm
          (plaquetteHolonomy4D U p)) := by
      unfold bridgeIIPlaqActionDiff
      exact ((continuous_const.mul hbds.2.1).sub
        (continuous_const.mul hsF_cont)).comp (continuous_plaquetteHolonomy4D G_sc p)
    have hΨ_ext := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
      (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm
      (fieldMean s_tamed β_Gm (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      hdist_R
    have hYp_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
        (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
        bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_Gm α_m β_scm
          (plaquetteHolonomy4D U₁ p) =
        bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq β_Gm α_m β_scm
          (plaquetteHolonomy4D U₂ p) :=
      fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
    have hsplit := shiftedSpanningCutSet_collar_split_of_le F_sc ε₀ hsF_cont hbds.2.1
      β_scm β_Gm t hR1 hR_le p hΨ_cont hYp_c hΨ_ext hYp_loc (by positivity) hbds.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2 (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      hη_c hη_nn hcol_pt
    have htl_p := htl_m t ht d_p p.1
    have hmul := mul_le_mul_of_nonneg_left htl_p (pow_nonneg zero_le_two n)
    have hlhs : (2 : ℝ) ^ n * (4 * |Z_Gm| ^ n *
        bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_Gm α_m β_scm *
        duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm)
          ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (spqvCutRadius m d_p) p.1)ᶜ.indicator
            fun _ ↦ (1 : ℝ)) t) =
        4 * (2 * |Z_Gm|) ^ n *
          bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) β_Gm α_m β_scm *
          duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq β_scm) (wilsonAction4D s_tamed β_Gm)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (spqvCutRadius m d_p)
                p.1)ᶜ.indicator
              fun _ ↦ (1 : ℝ)) t := by
      rw [mul_pow]; ring
    rw [hlhs, mul_div_assoc'] at hmul
    have hnr_nn_d : 0 ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
      div_nonneg (mul_nonneg (by norm_num) (hnr_nn m)) (by positivity)
    calc _ ≤ ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
            ((2 : ℝ) ^ n * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
          hsplit.trans (add_le_add hcol_l2 hmul)
      _ ≤ ε_nr_dyad m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
          dsimp only [ε_nr_dyad]; rw [add_div, add_div]; linarith only [hnr_nn_d]
  · have hd_lt4 : d_p < 4 := Nat.lt_of_not_ge hd4
    have hnr_le := (hnr_b t ht p hd_lt4).trans (near4_le_div_pow6_cogs hd_lt4 (hnr_nn m))
    have hc_div : 0 ≤ (ε_c m + (2 : ℝ) ^ n * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
      div_nonneg (by have := hc_nn m; have := htl_nn m; positivity) (by positivity)
    calc _ ≤ (4096 * ε_nr m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := hnr_le
      _ ≤ ε_nr_dyad m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
          dsimp only [ε_nr_dyad]; rw [add_div]; linarith only [hc_div]

private lemma abs_aff_plaqCubeCellField_le_two_abs_cogs
    {G_sc : Type} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s_wt s : G_sc → ℝ} (hswt : Continuous s_wt) (hs : Continuous s)
    (hs_le1 : ∀ u : G_sc, |s u| ≤ s 1) (hs_1_pos : 0 < s 1)
    (Z β : ℝ) {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc) :
    |aff Z (fieldMean s_wt β (cube4 M) (plaqCubeCellField s)) (plaqCubeCellField s) x U| ≤
      2 * |Z| := by
  have hcell : ∀ (z : Site4D (cube4 M)) (V : Link4D (cube4 M) → G_sc),
      |plaqCubeCellField s z V| ≤ 1 :=
    fun z V ↦ abs_plaqCubeCellField_le s hs_le1 hs_1_pos z V
  have hmean : |fieldMean s_wt β (cube4 M) (plaqCubeCellField s)| ≤ 1 := by
    unfold fieldMean ymExpect4D
    have hZ_pos := wilsonPartition4D_pos G_sc hswt β (cube4 M)
    have hB_w := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hswt β
    have hi1 : Integrable (fun V ↦ wilsonBoltzmann4D s_wt β V * plaqCubeCellField s 0 V)
        (linkHaar4D G_sc (cube4 M)) :=
      (hB_w.mul (continuous_plaqCubeCellField hs 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun V ↦ wilsonBoltzmann4D s_wt β V) (linkHaar4D G_sc (cube4 M)) :=
      hB_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw_pos : ∀ V : Link4D (cube4 M) → G_sc, 0 < wilsonBoltzmann4D s_wt β V :=
      fun _ ↦ Real.exp_pos _
    rw [abs_div, abs_of_pos hZ_pos, div_le_one hZ_pos]
    calc |∫ V, wilsonBoltzmann4D s_wt β V *
            plaqCubeCellField s 0 V ∂(linkHaar4D G_sc (cube4 M))|
        ≤ ∫ V, wilsonBoltzmann4D s_wt β V ∂(linkHaar4D G_sc (cube4 M)) :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
            (integral_mono hi1.norm hi2 fun V ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos V)]
              exact mul_le_of_le_one_right (hw_pos V).le (hcell 0 V))
      _ = wilsonPartition4D G_sc s_wt β (cube4 M) := rfl
  unfold aff
  rw [abs_mul]
  calc |Z| * |plaqCubeCellField s x U - fieldMean s_wt β (cube4 M) (plaqCubeCellField s)|
      ≤ |Z| * (|plaqCubeCellField s x U| + |fieldMean s_wt β (cube4 M) (plaqCubeCellField s)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg Z)
    _ ≤ |Z| * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add (hcell x U) hmean) (abs_nonneg Z)
    _ = 2 * |Z| := by ring

private lemma stretchedExp_beats_dyadicPow_and_poly_cogs
    {c : ℝ} (hc : 0 < c) (P R_pow : ℕ) :
    Tendsto (fun m : ℕ ↦
      ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m *
        Real.exp (-(c * ((2 ^ (m / 2) : ℕ) : ℝ)))) atTop (𝓝 0) := by
  have hhalf_ge : ∀ m : ℕ, (2 : ℝ) ^ m ≤ 2 * ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := fun m ↦ by
    push_cast
    rw [← pow_mul]
    have hm_le : m ≤ 2 * (m / 2) + 1 := by omega
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * (m / 2) + 1) :=
          pow_le_pow_right₀ (by norm_num) hm_le
      _ = 2 * (2 : ℝ) ^ ((m / 2) * 2) := by rw [pow_succ, mul_comm 2 (m / 2), mul_comm]
  have hm_le_pow : ∀ m : ℕ, (m : ℝ) + 1 ≤ 3 * ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := fun m ↦
      by
    have h1 : m + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right m.lt_two_pow_self.le 1
    have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m + 1 := by exact_mod_cast h1
    have hge1 : (1 : ℝ) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) ^ 2 := by
      have hp : 1 ≤ 2 ^ (m / 2) := Nat.one_le_two_pow
      have hpr : (1 : ℝ) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) := Nat.one_le_cast.mpr hp
      nlinarith
    linarith [hhalf_ge m]
  set K_pow : ℕ := 2 * P + 2 * R_pow
  have hu_top : Tendsto (fun m : ℕ ↦ c * ((2 ^ (m / 2) : ℕ) : ℝ)) atTop atTop := by
    have hdiv_top : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    have h2_top : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact Tendsto.const_mul_atTop hc (h2_top.comp hdiv_top)
  have hexp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero K_pow).comp hu_top
  set C_maj : ℝ := (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * (c⁻¹) ^ K_pow
  have hmaj0 : Tendsto (fun m : ℕ ↦
      C_maj * ((c * ((2 ^ (m / 2) : ℕ) : ℝ)) ^ K_pow *
        Real.exp (-(c * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using hexp0.const_mul C_maj
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hmaj0
  set X : ℝ := ((2 ^ (m / 2) : ℕ) : ℝ)
  have hP_le : ((m : ℝ) + 1) ^ P ≤ (3 : ℝ) ^ P * X ^ (2 * P) := by
    calc ((m : ℝ) + 1) ^ P ≤ (3 *
        X ^ 2) ^ P := pow_le_pow_left₀ (by positivity) (hm_le_pow m) P
      _ = (3 : ℝ) ^ P * X ^ (2 * P) := by rw [mul_pow, ← pow_mul]
  have hR_le : ((2 : ℝ) ^ R_pow) ^ m ≤ (2 : ℝ) ^ R_pow * X ^ (2 * R_pow) := by
    rw [← pow_mul, mul_comm R_pow m, pow_mul]
    calc ((2 : ℝ) ^ m) ^ R_pow ≤ (2 * X ^ 2) ^ R_pow :=
          pow_le_pow_left₀ (by positivity) (hhalf_ge m) R_pow
      _ = (2 : ℝ) ^ R_pow * X ^ (2 * R_pow) := by rw [mul_pow, ← pow_mul]
  have hprod_le : ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m ≤
      (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow := by
    calc ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m
        ≤ ((3 : ℝ) ^ P * X ^ (2 * P)) * ((2 : ℝ) ^ R_pow * X ^ (2 * R_pow)) :=
          mul_le_mul hP_le hR_le (by positivity) (by positivity)
      _ = (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * (X ^ (2 * P) * X ^ (2 * R_pow)) := by ring
      _ = (3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow := by rw [← pow_add X (2 * P) (2 * R_pow)]
  have hcX : (c⁻¹) ^ K_pow * (c * X) ^ K_pow = X ^ K_pow := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
  calc ((m : ℝ) + 1) ^ P * ((2 : ℝ) ^ R_pow) ^ m * Real.exp (-(c * X))
      ≤ ((3 : ℝ) ^ P * (2 : ℝ) ^ R_pow * X ^ K_pow) * Real.exp (-(c * X)) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = C_maj * ((c * X) ^ K_pow * Real.exp (-(c * X))) := by
        dsimp only [C_maj]; rw [← hcX]; ring

private lemma quarticPeierlsTail_tendsto_zero_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁] (k : ℕ) (_hk : 1 ≤ k) :
    Tendsto (fun m : ℕ ↦
      8 * (2 * max |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m|
            |killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m|) ^ (k - 1) *
        cubeQuarticSupBound F_sc L (twoLoopSpacing ℓ_conf M₁ m) *
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) *
        Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))) atTop (𝓝 0) := by
  let a_lat := twoLoopSpacing ℓ_conf M₁
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  have hCp_pos : 0 < C_peierls := by
    dsimp only [C_peierls]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 100 / 81)
    positivity
  have hκ_pos : 0 < kappaBanachUV := by
    unfold kappaBanachUV kappaInf
    have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlog : 0 < Real.log (2 + Real.sqrt 3) := Real.log_pos (by linarith)
    linarith
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  let C_Zmax : ℝ := 2 * max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
    (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) + 1
  have hCZmax_pos : 0 < C_Zmax := by
    have hm_nn : 0 ≤ max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
        (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) :=
      le_max_of_le_left (by positivity)
    dsimp only [C_Zmax]; linarith
  let C_Dq : ℝ := (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4 *
    (2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) + 1
  have hCDq_pos : 0 < C_Dq := by dsimp only [C_Dq]; positivity
  have hstr := stretchedExp_beats_dyadicPow_and_poly_cogs hκ_pos 0 (4 * k)
  let K_qt : ℝ := 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls
  have hmaj0 : Tendsto (fun m : ℕ ↦
      K_qt * (((m : ℝ) + 1) ^ 0 * ((2 : ℝ) ^ (4 * k)) ^ m *
        Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstr.const_mul K_qt
  let B_spec_sup : ℕ → ℝ := fun m ↦
    (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
      |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1)
  have hDq_nn : ∀ m : ℕ, 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := fun m ↦ by
    unfold cubeQuarticSupBound; positivity
  refine squeeze_zero (fun m ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg zero_le_two
      (le_max_of_le_left (abs_nonneg _))) _)) (hDq_nn m)) hCp_pos.le) (Real.exp_pos _).le)
    (fun m ↦ ?_) hmaj0
  have ha_eq : a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
    dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
    push_cast; field_simp [hM1_pos.ne']
  have hB_le : B_spec_sup m ≤ C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
    have h1 : 2 * max |canonicalCubeScale (killingRatio L) a_lat m|
        |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m| ≤
        C_Zmax * ((2 : ℝ) ^ 4) ^ m := by
      have hg1 : |canonicalCubeScale (killingRatio L) a_lat m| =
          ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4) * ((2 : ℝ) ^ 4) ^ m := by
        unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul,
          abs_of_pos (inv_pos.mpr hkL_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul, mul_assoc]
      have hg2 : |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m| =
          (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) *
            ((2 : ℝ) ^ 4) ^ m := by
        unfold canonicalCubeScale
        rw [ha_eq, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos hamp_pos, abs_mul,
          abs_of_pos (inv_pos.mpr hcR_pos),
          abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
          abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul]
        ring
      rw [hg1, hg2, ← max_mul_of_nonneg _ _ (by positivity), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_Zmax]; linarith) (by positivity)
    dsimp only [B_spec_sup]
    calc _ ≤ (C_Zmax * ((2 : ℝ) ^ 4) ^ m) ^ (k - 1) :=
          pow_le_pow_left₀
            (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) h1 (k - 1)
      _ = C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m := by
          rw [mul_pow]; congr 1
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hD_le : cubeQuarticSupBound F_sc L (a_lat m) ≤ C_Dq * ((2 : ℝ) ^ 4) ^ m := by
    unfold cubeQuarticSupBound
    rw [ha_eq, abs_mul, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
      abs_of_pos (pow_pos two_pos m), mul_inv, inv_inv, mul_pow,
      ← pow_mul, mul_comm m 4, pow_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_Dq]; linarith) (by positivity)
  have hpow_k : ((2 : ℝ) ^ (4 * (k - 1))) ^ m * ((2 : ℝ) ^ 4) ^ m =
      ((2 : ℝ) ^ (4 * k)) ^ m := by
    have hk_pos : 1 ≤ k := _hk
    rw [← mul_pow, ← pow_add]
    congr 2; omega
  have hexp_le : Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) ≤
      Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ ((2 ^ (m / 2) + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    nlinarith
  have hprod1 := mul_le_mul hB_le hD_le (hDq_nn m)
    (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
  dsimp only [K_qt]
  rw [pow_zero, one_mul]
  calc 8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
        C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
      = (8 * (B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m)) * C_peierls) *
          Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) := by ring
    _ ≤ (8 * ((C_Zmax ^ (k - 1) * ((2 : ℝ) ^ (4 * (k - 1))) ^ m) *
          (C_Dq * ((2 : ℝ) ^ 4) ^ m)) * C_peierls) *
          Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
        have hm1 := mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 8)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hCp_pos.le
        exact mul_le_mul hm2 hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
              (mul_nonneg hCDq_pos.le (by positivity)))) hCp_pos.le)
    _ = 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls *
          ((((2 : ℝ) ^ (4 * (k - 1))) ^ m * ((2 : ℝ) ^ 4) ^ m) *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
    _ = 8 * C_Zmax ^ (k - 1) * C_Dq * C_peierls *
          (((2 : ℝ) ^ (4 * k)) ^ m *
            Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by rw [hpow_k]

private lemma hybrid_prod_telescope_zeroShift_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    (π : G_sc →* carrierRange L)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {M R : ℕ} [NeZero M] (hR1 : 1 ≤ R)
    (ε₀ β_sc : ℝ) (a_lat : ℕ → ℝ) (m : ℕ)
    (ε_qc B_bad : ℝ)
    {k : ℕ} (x_y : Fin k → Site4D (cube4 M))
    (hsep : ∀ i j : Fin k, i ≠ j → R + 2 ≤ torusInfDist M (x_y i) (x_y j))
    (hqcol_b : ∀ k₀ : Fin k,
      ∃ η_qcol : (Link4D (cube4 M) → G_sc) → ℝ,
        Continuous η_qcol ∧ (∀ W, 0 ≤ η_qcol W) ∧
        (∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀),
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ∀ q ∈ ballCollarPlaqFinset M R (x_y k₀),
            |duhamelActionCovPair (ballLinkHaar G_sc M R (x_y k₀))
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_sc M R (x_y k₀) (fun _ ↦ 1) u_in)
              (fun u_in ↦ ballBulkAction F_sc.wilsonPlaq β_sc M R (x_y k₀) u_in +
                ballCollarAction F_sc.wilsonPlaq β_sc M R (x_y k₀) W u_in)
              (fun u_in ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) (x_y k₀)
                (patchBallLinks M R (x_y k₀) u_in (fun _ ↦ 1)))
              (fun u_in ↦ β_sc *
                (F_sc.wilsonPlaq (plaquetteHolonomy4D (patchBallLinks M R (x_y k₀) u_in W) q) -
                F_sc.wilsonPlaq
                  (plaquetteHolonomy4D (patchBallLinks M R (x_y k₀) u_in (fun _ ↦
                      1)) q))) τ| ≤
              η_qcol W) ∧
        2 * Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
            (fun U ↦
              ((∏ i ∈ Finset.univ.erase k₀,
                  (if i.1 < k₀.1 then
                    aff (canonicalCubeScale (killingRatio L) a_lat m)
                      (fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U
                   else
                    faithfulRescaledCubeField F_sc
                      (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
                      β_sc (cube4 M) (x_y i) U)) -
                ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
                  (fun V ↦ ∏ i ∈ Finset.univ.erase k₀,
                    (if i.1 < k₀.1 then
                      aff (canonicalCubeScale (killingRatio L) a_lat m)
                        (fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) V
                     else
                      faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
                        β_sc (cube4 M) (x_y i) V))) ^ 2)) *
          (768 * ((R + 2 : ℕ) : ℝ) ^ 3 *
            Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀)).indicator
                fun W ↦ (η_qcol W) ^ 2))) ≤ ε_qc)
    (hpeierls_0 : ∀ k₀ : Fin k,
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤ B_bad) :
    |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ ∏ i : Fin k,
          aff (canonicalCubeScale (killingRatio L) a_lat m)
            (fieldMean F_sc.wilsonPlaq β_sc (cube4 M)
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U) -
      ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
        (fun U ↦ ∏ i : Fin k,
          faithfulRescaledCubeField F_sc
            (killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m)
            β_sc (cube4 M) (x_y i) U)| ≤
      (k : ℝ) * (ε_qc +
        8 * (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
              |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1) *
          cubeQuarticSupBound F_sc L (a_lat m) * B_bad) := by
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
  let Φ₀ : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (plaqCubeCellField s_pull))
      (plaqCubeCellField s_pull)
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm β_sc (cube4 M)
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous s_pull := L.carrier.continuous_wilsonPlaq.comp hπG_cont
  let D_ctr : Site4D (cube4 M) → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun z U ↦ cubeQuarticDefectField F_sc L π_G (a_lat m) z U -
      fieldMean F_sc.wilsonPlaq β_sc (cube4 M) (cubeQuarticDefectField F_sc L π_G (a_lat m))
  have hcent := (cubeQuarticDefectField_centering_and_quartic_bound F_sc L π_G hπG_cont
    π hπ_cont hπ_surj hπ_ker_fin hcompat).2.1 a_lat m β_sc (N := cube4 M)
  have hdiff_pt : ∀ (z : Site4D (cube4 M)) (U : Link4D (cube4 M) → G_sc),
      Φ₀ z U - φ_sc z U = D_ctr z U := fun z U ↦ hcent z U
  have hD_cont : ∀ z : Site4D (cube4 M), Continuous (D_ctr z) := fun z ↦ by
    dsimp only [D_ctr]; unfold cubeQuarticDefectField
    refine (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)).sub continuous_const
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  have hΦ0_cont : ∀ z, Continuous (Φ₀ z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsP_cont z).sub continuous_const)
  have hφs_cont : ∀ z, Continuous (φ_sc z) := fun z ↦
    continuous_const.mul ((continuous_plaqCubeCellField hsF_cont z).sub continuous_const)
  have hsP_le1 : ∀ v : G_sc, |s_pull v| ≤ s_pull 1 := fun v ↦ by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact abs_wilsonPlaq_le L.carrier (π_G v)
  have hsP_1_pos : 0 < s_pull 1 := by
    dsimp only [s_pull, Function.comp_apply]; rw [map_one]
    exact wilsonPlaq_one_pos L.carrier
  have hsF_le1 : ∀ v : G_sc, |F_sc.wilsonPlaq v| ≤ F_sc.wilsonPlaq 1 := fun v ↦ by
    rw [hlaws.2.2.2.2.1]; exact hlaws.2.2.2.2.2.1 v
  have hsF_1_pos : 0 < F_sc.wilsonPlaq 1 := by
    rw [hlaws.2.2.2.2.1]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
  let B_spec : ℝ := (2 * max |Z_Gm| |Z_scm|) ^ (k - 1)
  have hBspec_nn : 0 ≤ B_spec :=
    pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _
  have hDq_nn : 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := by
    unfold cubeQuarticSupBound
    have := killingRatio_pos L; have := F_sc.hc_R_pos
    have := (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    positivity
  have hpref_nn : 0 ≤ 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) :=
    mul_nonneg (mul_nonneg (by norm_num) hBspec_nn) hDq_nn
  let B_step : ℝ := ε_qc + 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad
  let stageP : ℕ → (Link4D (cube4 M) → G_sc) → ℝ := fun r U ↦
    ∏ i : Fin k, (if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U)
  have hrec : ∀ r : ℕ, r ≤ k →
      |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) -
        ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0)| ≤
        (r : ℝ) * B_step := by
    intro r
    induction r with
    | zero =>
        intro _; rw [sub_self, abs_zero, Nat.cast_zero, zero_mul]
    | succ r ih =>
        intro hr1
        have hr : r < k := Nat.lt_of_succ_le hr1
        let k₀ : Fin k := ⟨r, hr⟩
        let Spec0_r : (Link4D (cube4 M) → G_sc) → ℝ := fun U ↦
          ∏ i ∈ Finset.univ.erase k₀,
            (if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U)
        have hSpec_c : Continuous Spec0_r :=
          continuous_finsetProd _ fun i _ ↦ by
            split_ifs
            · exact hΦ0_cont (x_y i)
            · exact hφs_cont (x_y i)
        have hst_diff : ∀ U, stageP (r + 1) U - stageP r U =
            Spec0_r U * D_ctr (x_y k₀) U := fun U ↦ by
          dsimp only [stageP]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
          have hk1 : (if k₀.1 < r + 1 then Φ₀ (x_y k₀) U else φ_sc (x_y k₀) U) =
              Φ₀ (x_y k₀) U := by simp [k₀]
          have hk0 : (if k₀.1 < r then Φ₀ (x_y k₀) U else φ_sc (x_y k₀) U) =
              φ_sc (x_y k₀) U := by simp [k₀]
          have her : (∏ i ∈ Finset.univ.erase k₀,
                (if i.1 < r + 1 then Φ₀ (x_y i) U else φ_sc (x_y i) U)) = Spec0_r U := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : i.1 ≠ r := fun hv ↦ (Finset.ne_of_mem_erase hi) (Fin.ext hv)
            have hiff : (i.1 < r + 1) ↔ (i.1 < r) := by omega
            by_cases hlt : i.1 < r
            · simp only [hlt, hiff.mpr hlt, ↓reduceIte]
            · have hnl : ¬ i.1 < r + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hnl, ↓reduceIte]
          rw [hk1, hk0, her, ← sub_mul, hdiff_pt (x_y k₀) U, mul_comm]
        have hexp_sub : ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r) =
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              (fun U ↦ Spec0_r U * D_ctr (x_y k₀) U) := by
          have hc1 : Continuous (stageP (r + 1)) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hΦ0_cont _
              · exact hφs_cont _
          have hc0 : Continuous (stageP r) :=
            continuous_finsetProd _ fun i _ ↦ by
              split_ifs
              · exact hΦ0_cont _
              · exact hφs_cont _
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hsF_cont β_sc (cube4 M)
              (F := stageP (r + 1)) (F' := stageP r) hc1 hc0,
            congrArg (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)) (funext hst_diff)]
        have hSpec_ext : ∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
            (∀ e : Link4D (cube4 M), ¬ ballLinkPred M R (x_y k₀) e → U₁ e = U₂ e) →
            Spec0_r U₁ = Spec0_r U₂ := by
          intro U₁ U₂ hU
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hi_ne : i ≠ k₀ := Finset.ne_of_mem_erase hi
          have hdist_nat := hsep i k₀ hi_ne
          rw [torusInfDist_symm] at hdist_nat
          have hex_i : ∀ e : Link4D (cube4 M),
              ballLinkPred M 1 (x_y i) e → ¬ ballLinkPred M R (x_y k₀) e := by
            intro e he_in
            unfold ballLinkPred at he_in ⊢
            rw [torusInfDist_symm] at he_in
            have htr := torusInfDist_triangle (x_y k₀) e.1 (x_y i)
            omega
          split_ifs
          · dsimp only [Φ₀]; unfold aff; congr 2
            exact plaqCubeCellField_congr_ballLinkPred s_pull (le_rfl : 1 ≤ 1) (x_y i)
              fun e he ↦ hU e (hex_i e he)
          · dsimp only [φ_sc]; unfold faithfulRescaledCubeField aff; congr 2
            exact plaqCubeCellField_congr_ballLinkPred F_sc.wilsonPlaq (le_rfl : 1 ≤ 1) (x_y i)
              fun e he ↦ hU e (hex_i e he)
        have hSpec_sup : ∀ U, |Spec0_r U| ≤ B_spec := fun U ↦ by
          dsimp only [Spec0_r, B_spec]
          rw [Finset.abs_prod]
          have hcard_er : (Finset.univ.erase k₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
          calc (∏ i ∈ Finset.univ.erase k₀,
                |if i.1 < r then Φ₀ (x_y i) U else φ_sc (x_y i) U|)
              ≤ ∏ _i ∈ Finset.univ.erase k₀, (2 * max |Z_Gm| |Z_scm|) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
                split_ifs
                · exact (abs_aff_plaqCubeCellField_le_two_abs_cogs hsF_cont hsP_cont
                    hsP_le1 hsP_1_pos Z_Gm β_sc (x_y i) U).trans
                    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
                · exact (abs_aff_plaqCubeCellField_le_two_abs_cogs hsF_cont hsF_cont
                    hsF_le1 hsF_1_pos Z_scm β_sc (x_y i) U).trans
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
            _ = (2 * max |Z_Gm| |Z_scm|) ^ (k - 1) := by
                rw [Finset.prod_const, hcard_er]
        obtain ⟨η_qc, hηqc_c, hηqc_nn, hqc_pt, hqc_l2⟩ := hqcol_b k₀
        have hsep_bd := separated_cubeQuarticDefect_expect_collar_and_peierls_bound
          F_sc L π_G hπG_cont ε₀ β_sc (a_lat m) hR1 (x_y k₀)
          hSpec_c hSpec_ext hBspec_nn hSpec_sup hηqc_c hηqc_nn hqc_pt
        have hqc_term2 : 8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) *
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M)
              ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M (R + 2) (x_y k₀))ᶜ.indicator
                fun _ ↦ (1 : ℝ)) ≤
            8 * B_spec * cubeQuarticSupBound F_sc L (a_lat m) * B_bad :=
          mul_le_mul_of_nonneg_left (hpeierls_0 k₀) hpref_nn
        have hstep_le : |ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)) -
            ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r)| ≤ B_step := by
          rw [hexp_sub]
          exact hsep_bd.trans (add_le_add hqc_l2 hqc_term2)
        have hprev := ih hr.le
        have hr_eq : B_step + (r : ℝ) * B_step = ((r + 1 : ℕ) : ℝ) * B_step := by
            push_cast; ring
        exact ((abs_sub_le
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP (r + 1)))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP r))
          (ymExpect4D G_sc F_sc.wilsonPlaq β_sc (cube4 M) (stageP 0))).trans
          (add_le_add hstep_le hprev)).trans_eq hr_eq
  have hsk : stageP k = fun U ↦ ∏ i : Fin k, Φ₀ (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  have hs0 : stageP 0 = fun U ↦ ∏ i : Fin k, φ_sc (x_y i) U :=
    funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hsk, ← hs0]
  exact hrec k le_rfl

/-- **`COGS2c-2` (`hlayer3A_transfer_of_growingNearRadiusCollar`):**
    Discharges `J2`'s exact `hlayer3A_transfer` at
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin` from
    `GrowingNearRadiusCollarBridgeIIHyp` — requiring **zero `plaqQuarticDefectVar`**, **zero
    `t ∈ [0, 1]` bad-event tail**, **zero `n = 1` clauses**, and **zero `M_L2` / `M_spec`
    premises**! -/
theorem hlayer3A_transfer_of_growingNearRadiusCollar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hgrow : GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  obtain ⟨ε₀, hε₀_pos, hgrow_all⟩ := hgrow
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  let a_lat := twoLoopSpacing ℓ_conf M₁
  have ha_props := twoLoopSpacing_properties hℓ (NeZero.pos M₁)
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := ha_props.1
  have ha_zero : Tendsto a_lat atTop (𝓝 0) := ha_props.2.2.2
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ_1loop
  obtain ⟨_, _, _, _, _, hspqv2b_part2⟩ :=
    duhamelBridgePlaq_sheetTamed_peierls_badEvent_evenBox F_sc L π_G
      hπG_cont hπG_surj hπG_cent hfaith_G hε₀_pos
  obtain ⟨hbI_cond, hn_all⟩ := hgrow_all hβc hδ_lo hδ_zero K hK_top hcold_sc
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _hδ1 ↦ ?_⟩
  have hBridgeI : ∃ ε₁ : ℕ → ℝ, Tendsto ε₁ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * a_lat m / 4) →
        |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (rescaledCubeField L.carrier (canonicalCubeScale (killingRatio L) a_lat m) (β_G m)
              (cube4 (twoLoopTorusSide M₁ K m))) k y -
          siteCorr (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)) (β_G m)
            (cube4 (twoLoopTorusSide M₁ K m)) (a_lat m)
            (aff (canonicalCubeScale (killingRatio L) a_lat m)
              (fieldMean (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m))
                (β_G m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
              (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) k y| ≤ ε₁ m := by
    by_cases hex : ∃ z : π_G.ker, z ≠ 1
    · obtain ⟨L_box, hcol_bI⟩ := hbI_cond hex
      obtain ⟨ε_col, hε_col0, hcol_ev⟩ := hcol_bI hk hδ
      have hsup_poly :=
        (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).2.2
      let C_mon_k : ℝ := ((killingRatio L)⁻¹) ^ k *
        (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ))
      let ε₁ : ℕ → ℝ := fun m ↦
        48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
          C_mon_k * ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2))))
      have hε₁_zero : Tendsto ε₁ atTop (𝓝 0) := by
        have hc1 : Tendsto (fun m ↦ 48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 *
            ε_col m) atTop (𝓝 0) := by
          simpa only [mul_zero] using hε_col0.const_mul (48 * ((L_box + 1 : ℕ) : ℝ) ^ 3)
        have hc2 : Tendsto (fun m ↦ C_mon_k *
            ((a_lat m) ^ (-((4 * k : ℕ) : ℤ)) * Real.exp (-(α_seq m * (δ_Z / 2)))))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using (hsup_poly (4 * k)).const_mul C_mon_k
        simpa only [add_zero] using hc1.add hc2
      refine ⟨ε₁, hε₁_zero, ?_⟩
      filter_upwards [hcol_ev] with m hm y hy_sh hy_bl
      have hZG_pow : |canonicalCubeScale (killingRatio L) a_lat m| ^ k =
          ((killingRatio L)⁻¹) ^ k * (a_lat m) ^ (-((4 * k : ℕ) : ℤ)) := by
        have hZG_pos : 0 < canonicalCubeScale (killingRatio L) a_lat m :=
          mul_pos (inv_pos.mpr (killingRatio_pos L)) (pow_pos (inv_pos.mpr (ha_pos m)) 4)
        rw [abs_of_pos hZG_pos]; unfold canonicalCubeScale
        rw [mul_pow, _root_.zpow_neg, zpow_natCast, inv_pow, pow_mul, inv_pow, inv_pow]
      exact (hm y hy_sh hy_bl).trans_eq (by dsimp only [ε₁, C_mon_k]; rw [hZG_pow]; ring)
    · have htriv : ∀ z : π_G.ker, z = 1 := fun z ↦ by by_contra hzne; exact hex ⟨z, hzne⟩
      have hzero_bI := (piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero F_sc L π_G
        hπG_cont hπG_haar htriv).2.2
      refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K
          m).ne'⟩
      have heq := hzero_bI (β_G m) (α_seq m) (canonicalCubeScale (killingRatio L) a_lat m)
        (M := twoLoopTorusSide M₁ K m) (a_lat m) k y
      dsimp only at heq ⊢
      rw [heq, sub_self, abs_zero]
  obtain ⟨ε_c, ε_nr, ε_ct, ε_qc,
    hc_nn, hnr_nn, _hct_nn, _hqc_nn, hc_z, hnr_z, hct_z, hqc_z, hn_ev⟩ := hn_all hk hδ
  obtain ⟨ε_tl, htl_nn, htl_z, htl_ev⟩ :=
    hspqv2b_part2 hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K Δβ_1loop k
  obtain ⟨C_schf, _hCschf_pos, hschf⟩ := spanningCutSet_badEvent_expect_le_evenBox F_sc
  have hβG_top : Tendsto β_G atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  have hβsc_top : Tendsto β_sc atTop atTop :=
    (Tendsto.const_mul_atTop hrK_pos hβG_top).atTop_add tendsto_const_nhds
  have hschf_ev : ∀ᶠ m : ℕ in atTop,
      1 ≤ β_sc m ∧
      C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
        Real.exp (-(β_sc m * ε₀)) ≤ ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 := by
    let f_lin : ℝ → ℝ := fun x ↦ x * ε₀
    have hp0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
      (8 * Module.finrank ℝ F_sc.lieAlg)).comp (Tendsto.atTop_mul_const hε₀_pos hβsc_top)
    let K_c : ℝ := C_schf * (ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg))⁻¹
    have hlim0 : Tendsto (fun m : ℕ ↦
        C_schf * (β_sc m) ^ (8 * Module.finrank ℝ F_sc.lieAlg) *
          Real.exp (-(β_sc m * ε₀))) atTop (𝓝 0) := by
      have hm := hp0.const_mul K_c
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [hβsc_top.eventually_ge_atTop 1] with m _
      dsimp only [K_c, f_lin, Function.comp_apply]
      have hne : ε₀ ^ (8 * Module.finrank ℝ F_sc.lieAlg) ≠ 0 := (pow_pos hε₀_pos _).ne'
      rw [mul_pow]; field_simp [hne]
    have hu24 : 0 < ((200 * Real.exp kappaBanachUV)⁻¹) ^ 24 :=
      pow_pos (inv_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))) 24
    filter_upwards [hβsc_top.eventually_ge_atTop 1, hlim0.eventually (Iic_mem_nhds hu24)]
      with m h1 h2
    exact ⟨h1, h2⟩
  have hIR : Tendsto (fun m : ℕ ↦ (twoLoopTorusSide M₁ K m : ℝ) * a_lat m) atTop atTop := by
    have hprod_eq : ∀ m : ℕ, (twoLoopTorusSide M₁ K m : ℝ) * a_lat m =
        (2 : ℝ) * ℓ_conf * (2 : ℝ) ^ K m := fun m ↦ by
      dsimp only [a_lat]; unfold twoLoopTorusSide twoLoopSpacing dyadicConfBase
      have hM1 : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := (pow_pos two_pos m).ne'
      push_cast; field_simp [hM1, h2m]
    simp_rw [hprod_eq]
    exact Tendsto.const_mul_atTop (mul_pos two_pos hℓ)
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hK_top)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hsep_ev := eventually_siteNear4D_idxSite_cellIdx_disjoint_quarterBall
    (twoLoopTorusSide M₁ K) (fun _ ↦ 0) a_lat ha_pos ha_zero
    (by simp only [Nat.cast_zero, zero_mul, tendsto_const_nhds]) hIR k hδ
  have hrad_zero : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) + 2 : ℕ) : ℝ) *
      a_lat m) atTop (𝓝 0) := by
    have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
    have h1 : Tendsto (fun m : ℕ ↦ ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
      have hdiv_top : Tendsto (fun m : ℕ ↦ m - m / 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
      have hinv0 : Tendsto (fun n : ℕ ↦ (ℓ_conf / (M₁ : ℝ)) *
          ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
            (ℓ_conf / (M₁ : ℝ))
      refine squeeze_zero (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (ha_pos m).le) (fun m ↦ ?_)
        (hinv0.comp hdiv_top)
      dsimp only [a_lat, Function.comp_apply]; unfold twoLoopSpacing dyadicConfBase
      push_cast
      have hm_eq : (2 : ℝ) ^ m = (2 : ℝ) ^ (m / 2) * (2 : ℝ) ^ (m - m / 2) := by
        rw [← pow_add]; congr 1; omega
      have h2pos : ((2 : ℝ) ^ (m / 2)) ≠ 0 := (pow_pos two_pos _).ne'
      rw [inv_pow, hm_eq]
      field_simp [hM1_pos.ne', h2pos]
      exact le_rfl
    have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) * a_lat m) atTop (𝓝 0) := by
      simpa only [mul_zero] using ha_zero.const_mul 2
    have h12 : Tendsto (fun m : ℕ ↦
        ((2 ^ (m / 2) : ℕ) : ℝ) * a_lat m + (2 : ℝ) * a_lat m) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add h2
    exact h12.congr fun m ↦ by push_cast; ring
  have hrad_lt : ∀ᶠ m : ℕ in atTop, ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤ δ / 3 :=
    hrad_zero.eventually (Iic_mem_nhds (by linarith))
  let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
  set C_peierls : ℝ := 48 * 81 * (4 / Real.log (100 / 81)) ^ 4
  let B_spec_sup : ℕ → ℝ := fun m ↦
    (2 * max |canonicalCubeScale (killingRatio L) a_lat m|
      |killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m|) ^ (k - 1)
  let ε_qtail : ℕ → ℝ := fun m ↦
    8 * B_spec_sup m * cubeQuarticSupBound F_sc L (a_lat m) *
      C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ)))
  have hqtail_z : Tendsto ε_qtail atTop (𝓝 0) :=
    quarticPeierlsTail_tendsto_zero_cogs F_sc L hℓ k (by omega)
  let ε_good : ℕ → ℝ := fun m ↦ ε_c m + ε_nr m
  let ε₂ : ℕ → ℝ := fun m ↦
    6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) +
      ε_ct m + (k : ℝ) * (ε_qc m + ε_qtail m)
  have hε₂_zero : Tendsto ε₂ atTop (𝓝 0) := by
    have hg_z : Tendsto ε_good atTop (𝓝 0) := by
      simpa only [add_zero] using hc_z.add hnr_z
    have htlk_z : Tendsto (fun m ↦ 2 * (2 : ℝ) ^ k * ε_tl m) atTop (𝓝 0) := by
      simpa only [mul_zero] using htl_z.const_mul (2 * (2 : ℝ) ^ k)
    have hg_sum : Tendsto (fun m ↦ ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) atTop (𝓝 0) := by
      simpa only [add_zero] using hg_z.add htlk_z
    have hduh_n0 : Tendsto (fun m ↦
        6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg_sum.const_mul (6 * (k : ℝ) * S_inf)
    have hqt_sum : Tendsto (fun m ↦ (k : ℝ) * (ε_qc m + ε_qtail m)) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun m ↦ ε_qc m + ε_qtail m) atTop (𝓝 0) := by
        simpa only [add_zero] using hqc_z.add hqtail_z
      simpa only [mul_zero] using hsum0.const_mul (k : ℝ)
    have h12 : Tendsto (fun m ↦
        6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) +
            ε_ct m) atTop (𝓝 0) := by
      simpa only [add_zero] using hduh_n0.add hct_z
    simpa only [add_zero] using h12.add hqt_sum
  obtain ⟨ε₁, hε₁_zero, hev₁⟩ := hBridgeI
  refine ⟨fun m ↦ ε₁ m + ε₂ m, by simpa only [add_zero] using hε₁_zero.add hε₂_zero,
      ?_⟩
  have hk_pos : 0 < k := by omega
  filter_upwards [hev₁, hn_ev, htl_ev, hschf_ev, hsep_ev, hrad_lt]
    with m hm₁ hmn htl_m ⟨hβsc_ge1, hschf_m⟩ hsep_m hrad_m y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  let Z_Gm := canonicalCubeScale (killingRatio L) a_lat m
  let Z_scm := killingAmplitudeRatio F_sc L * canonicalCubeScale F_sc.c_R a_lat m
  let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
  let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean s_tamed (β_G m) (cube4 N_m)
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let Φ₀ : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
    aff Z_Gm (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
  let φ_sc := faithfulRescaledCubeField F_sc Z_scm (β_sc m) (cube4 N_m)
  let x_y : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) k y i)
  have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
    (β_G m) (α_seq m) (β_sc m) Z_Gm (M := N_m)
  have hs_tamed_c : Continuous s_tamed := hbds.2.1
  let B_Ym := bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
    (β_G m) (α_seq m) (β_sc m)
  have hBY_nn : 0 ≤ B_Ym := hbds.1
  have hY_diff_c : Continuous
      (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)) := by
    unfold bridgeIIPlaqActionDiff
    exact (continuous_const.mul hs_tamed_c).sub (continuous_const.mul hsF_cont)
  obtain ⟨hcol_b, hnr_b, hcent_b, hqcol_b⟩ := hmn y hy_sh hy_bl
  let G_kn : Plaquette4D (cube4 N_m) → Set (Link4D (cube4 N_m) → G_sc) :=
    fun p ↦ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m
      (spqvCutRadius m (plaqMinSiteDist N_m x_y p)) p.1
  have hGkn_m : ∀ p : Plaquette4D (cube4 N_m), MeasurableSet (G_kn p) := fun p ↦
    ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ p.1).2.1
  have hGkn_bad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      4 * (2 * |Z_Gm|) ^ k * B_Ym *
        duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
          ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t ≤
        ((2 : ℝ) ^ k * ε_tl m) / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    set d_p := plaqMinSiteDist N_m x_y p
    have htl_p := htl_m t ht d_p p.1
    have hmul := mul_le_mul_of_nonneg_left htl_p (pow_nonneg zero_le_two k)
    have hlhs : (2 : ℝ) ^ k * (4 * |Z_Gm| ^ k * B_Ym *
        duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
          (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
          ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t) =
        4 * (2 * |Z_Gm|) ^ k * B_Ym *
          duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            ((G_kn p)ᶜ.indicator fun _ ↦ (1 : ℝ)) t := by
      rw [mul_pow]; ring
    rw [hlhs, mul_div_assoc'] at hmul
    exact hmul
  have hΨ_cont : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
      ∏ i : Fin k, φ_tamed (x_y i) U) :=
    continuous_finsetProd Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub continuous_const)
  have hGkn_good : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
      |duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
        ((G_kn p).indicator fun U ↦
          ((∏ i : Fin k, φ_tamed (x_y i) U) -
            duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              (fun V ↦ ∏ i : Fin k, φ_tamed (x_y i) V) t) *
          (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
              (plaquetteHolonomy4D U p) -
            duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              (fun V ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
                (β_sc m) (plaquetteHolonomy4D V p)) t)) t| ≤
        (ε_good m + (2 : ℝ) ^ k * ε_tl m) /
          ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6 := by
    intro t ht p
    set d_p := plaqMinSiteDist N_m x_y p
    by_cases hdc : cogsDyadicRadius m ≤ d_p
    · have hd4 : 4 ≤ d_p := (Nat.le_add_left 4 (2 ^ (m / 2))).trans hdc
      have hR1 : 1 ≤ d_p / 2 := by omega
      have hR_le : d_p / 2 + 2 ≤ spqvCutRadius m d_p := le_max_left _ _
      have hdist_R : d_p / 2 + 2 ≤ d_p := by omega
      obtain ⟨η_col, hη_c, hη_nn, hcol_pt, hcol_l2⟩ := hcol_b t ht p hdc
      have hYp_c : Continuous (fun U : Link4D (cube4 N_m) → G_sc ↦
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U p)) :=
        hY_diff_c.comp (continuous_plaquetteHolonomy4D G_sc p)
      have hΨ_ext := prod_plaqCubeCellField_exterior_of_plaqMinSiteDist
        (s := L.carrier.wilsonPlaq ∘ π_G) Z_Gm
        (fieldMean s_tamed (β_G m) (cube4 N_m) (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
        hdist_R
      have hYp_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
          (∀ e : Link4D (cube4 N_m), ballLinkPred N_m (d_p / 2) p.1 e → U₁ e = U₂ e) →
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₁ p) =
          bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
            (plaquetteHolonomy4D U₂ p) :=
        fun U₁ U₂ hU ↦ congrArg _ ((plaq_holonomy_local_in_ballLinkPred hR1 p).2 U₁ U₂ hU)
      have hsplit := shiftedSpanningCutSet_collar_split_of_le F_sc ε₀ hsF_cont hs_tamed_c
        (β_sc m) (β_G m) t hR1 hR_le p hΨ_cont hYp_c hΨ_ext hYp_loc (by positivity) hBY_nn
        (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2 (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
        hη_c hη_nn hcol_pt
      have hnr_nn_d : 0 ≤ ε_nr m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (hnr_nn m) (by positivity)
      calc _ ≤ ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 6 +
              ((2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
            hsplit.trans (add_le_add hcol_l2 (hGkn_bad t ht p))
        _ ≤ (ε_good m + (2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]; rw [add_div, add_div]; linarith only [hnr_nn_d]
    · have hd_lt : d_p < cogsDyadicRadius m := Nat.lt_of_not_ge hdc
      have hc_nn_d : 0 ≤ ε_c m / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (hc_nn m) (by positivity)
      have htl_div_nn : 0 ≤ ((2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 :=
        div_nonneg (mul_nonneg (pow_nonneg zero_le_two k) (htl_nn m)) (by positivity)
      calc _ ≤ ε_nr m / ((d_p + 1 : ℕ) : ℝ) ^ 6 := hnr_b t ht p hd_lt
        _ ≤ (ε_good m + (2 : ℝ) ^ k * ε_tl m) / ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
            dsimp only [ε_good]; rw [add_div, add_div]; linarith only [hc_nn_d, htl_div_nn]
  have hduh_eq := ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov
    F_sc π_G hsP_cont (β_G m) (α_seq m) (β_sc m) (M := N_m) hΨ_cont
  have hduh_le : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y| ≤
      6 * (k : ℝ) * S_inf * (ε_good m + 2 * (2 : ℝ) ^ k * ε_tl m) := by
    unfold siteCorr siteCorrSites
    change |ymExpect4D G_sc s_tamed (β_G m) (cube4 N_m) (fun U ↦ ∏ i : Fin k,
        φ_tamed (x_y i) U) -
        ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (fun U ↦ ∏ i : Fin k, φ_tamed (x_y i) U)| ≤ _
    rw [hduh_eq]
    have hg_nn_m : 0 ≤ ε_good m + (2 : ℝ) ^ k * ε_tl m := by
      dsimp only [ε_good]; have := hc_nn m; have := hnr_nn m; have := htl_nn m; positivity
    have ht_nn_m : 0 ≤ (2 : ℝ) ^ k * ε_tl m :=
      mul_nonneg (pow_nonneg zero_le_two k) (htl_nn m)
    exact (duhamelCov_shell_of_goodEvent_and_badTail
      (linkHaar4D G_sc (cube4 N_m))
      hbds.2.2.2.2.1 hbds.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).1
      hbds.2.2.2.2.2.2.1 hbds.2.2.2.2.2.2.2.1
      (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2
      hk_pos x_y
      (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
        (β_G m) (α_seq m) (β_sc m) (plaquetteHolonomy4D U p))
      hbds.2.2.2.2.2.2.2.2.2.2.1
      (fun p U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p))
      G_kn hGkn_m hg_nn_m ht_nn_m hGkn_good hGkn_bad).trans_eq (by ring)
  have hM_even : N_m = 2 * (2 ^ K m * dyadicConfBase M₁ m) := by
    dsimp only [N_m]; unfold twoLoopTorusSide; ring
  have hsep_nat : ∀ i j : Fin k, i ≠ j → 2 ^ (m / 2) + 2 ≤
      torusInfDist N_m (x_y i) (x_y j) := by
    intro i j hij
    have hdist_r := (hsep_m y hy_sh hy_bl).2.2 i j hij
    have hmul_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) * a_lat m ≤
        a_lat m * (torusInfDist N_m (x_y i) (x_y j) : ℝ) := hrad_m.trans hdist_r
    have ha_p := ha_pos m
    have hcast_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ (torusInfDist N_m (x_y i) (x_y j) : ℝ) :=
      le_of_mul_le_mul_right (hmul_le.trans_eq (mul_comm _ _)) ha_p
    exact_mod_cast hcast_le
  have hpeierls_k : ∀ k₀ : Fin k,
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
        ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (2 ^ (m / 2) + 2) (x_y k₀))ᶜ.indicator
          fun _ ↦ (1 : ℝ)) ≤
      C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))) := fun k₀ ↦ by
    have hshift_bad := ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split
      F_sc ε₀ (M := N_m)).1 (2 ^ (m / 2) + 2) (x_y k₀)).2.2 F_sc.wilsonPlaq (β_sc m)
    rw [hshift_bad]
    exact hschf hM_even
      (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 (2 ^ (m / 2)))) hβsc_ge1 hschf_m
  have hop_le : |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) Φ₀ k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤
      (k : ℝ) * (ε_qc m + ε_qtail m) := by
    unfold siteCorr siteCorrSites
    have htel := hybrid_prod_telescope_zeroShift_cogs F_sc L π_G hπG_cont π hπ_cont hπ_surj
      hπ_ker_fin hcompat Nat.one_le_two_pow ε₀ (β_sc m) a_lat m (ε_qc m)
      (C_peierls * Real.exp (-(kappaBanachUV * ((2 ^ (m / 2) + 2 : ℕ) : ℝ))))
      x_y hsep_nat hqcol_b hpeierls_k
    exact htel.trans_eq (by dsimp only [ε_qtail, B_spec_sup, Z_Gm, Z_scm]; ring)
  have hcent_hop : |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤
      ε_ct m + (k : ℝ) * (ε_qc m + ε_qtail m) :=
    (abs_sub_le _ (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) Φ₀ k y) _).trans
      (add_le_add hcent_b hop_le)
  have hb₂ : |siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y -
      siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_sc k y| ≤ ε₂ m :=
    ((abs_sub_le _ (siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
      (add_le_add hduh_le hcent_hop)).trans_eq (by dsimp only [ε₂]; ring)
  exact (abs_sub_le _ (siteCorr s_tamed (β_G m) (cube4 N_m) (a_lat m) φ_tamed k y) _).trans
    (add_le_add (hm₁ y hy_sh hy_bl) hb₂)

/-- **`COGS2c-3` (`hlayer3A_transfer_of_separatedShellCollar`):**
    Composes `growingNearRadiusCollar_of_separatedShell` with
    `hlayer3A_transfer_of_growingNearRadiusCollar` to discharge `J2`'s exact `hlayer3A_transfer`
    from `SeparatedShellCollarBridgeIIHyp` (`0` `n = 1` clauses, `0` `M_L2`, `0` `M_spec`). -/
theorem hlayer3A_transfer_of_separatedShellCollar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hsep : SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_growingNearRadiusCollar F_sc L π_G π hπG_cont hπG_surj hπG_cent
      hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ
    (growingNearRadiusCollar_of_separatedShell F_sc L π_G π hπG_cont hπG_surj hπG_cent
      hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hfaith_G hℓ hsep)
    hβc hδ_lo hδ_zero K hK_top hcold_sc

private lemma torusInfDist_cubeShiftSite_le_one_cogs {M : ℕ} [NeZero M]
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) :
    torusInfDist M x (cubeShiftSite x ε) ≤ 1 := by
  have hval1 : (1 : ZMod M).val ≤ 1 := by
    by_cases hne : M = 1
    · subst hne; have hlt := ZMod.val_lt (1 : ZMod 1); omega
    · have : Fact (1 < M) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne M, hne⟩⟩
      rw [ZMod.val_one]
  unfold torusInfDist
  refine Finset.sup_le fun ν _ ↦ ?_
  let u : ZMod M := x ν
  change torusCoordDist M u (u + if ε ν then 1 else 0) ≤ 1
  unfold torusCoordDist
  cases ε ν
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_self, ZMod.val_zero, min_self,
      zero_le]
  · simp only [↓reduceIte]
    have hsub : u + 1 - u = (1 : ZMod M) := by ring
    exact (min_le_right _ _).trans (by rw [hsub]; exact hval1)

private lemma shiftSite4D_cubeShiftSite_eq_cogs {M : ℕ}
    (x : Site4D (cube4 M)) (ε : Fin 4 → Bool) {μ : Fin 4} (hμ : ε μ = false) :
    shiftSite4D (cubeShiftSite x ε) μ = cubeShiftSite x (Function.update ε μ true) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν; simp [shiftSite4D, cubeShiftSite, hμ]
  · simp [shiftSite4D, cubeShiftSite, hν]

private lemma ymExpect4D_indicator_const_sq_le_cogs
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {E : Set (Link4D N → G)} (hE : MeasurableSet E) (c : ℝ) :
    ymExpect4D G s β N (E.indicator fun _ ↦ c ^ 2) ≤ c ^ 2 := by
  have hZ_pos := wilsonPartition4D_pos G hs β N
  have hBw := continuous_wilsonBoltzmann4D G (N := N) hs β
  have hw_pos : ∀ U : Link4D N → G, 0 < wilsonBoltzmann4D s β U := fun _ ↦ by
    unfold wilsonBoltzmann4D; exact Real.exp_pos _
  have hi2 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * c ^ 2) (linkHaar4D G N) :=
    (hBw.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * E.indicator (fun _ ↦ c ^ 2) U)
      (linkHaar4D G N) := by
    refine hi2.mono'
      (hBw.aestronglyMeasurable.mul
        (measurable_const.indicator hE).aestronglyMeasurable)
      (Eventually.of_forall fun U ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos U)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU, abs_of_nonneg (sq_nonneg c)]
    · rw [Set.indicator_of_notMem hU, abs_zero]; exact sq_nonneg c
  have hle : ymExpect4D G s β N (E.indicator fun _ ↦ c ^ 2) ≤
      ymExpect4D G s β N (fun _ ↦ c ^ 2) := by
    unfold ymExpect4D
    refine div_le_div_of_nonneg_right (integral_mono hi1 hi2 fun U ↦ ?_) hZ_pos.le
    refine mul_le_mul_of_nonneg_left ?_ (hw_pos U).le
    by_cases hU : U ∈ E
    · rw [Set.indicator_of_mem hU]
    · rw [Set.indicator_of_notMem hU]; exact sq_nonneg c
  exact hle.trans_eq (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (c ^ 2))

private lemma pow9_mul_exp_neg_dyadicHalf_le_cogs
    {γ : ℝ} (hγ : 0 < γ) {m d : ℕ} (hd : cogsDyadicRadius m ≤ d) :
    ((d + 1 : ℕ) : ℝ) ^ 9 * Real.exp (-(γ * ((d / 2 : ℕ) : ℝ))) ≤
      ((4 : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) / (γ / 2) ^ 9) *
        Real.exp (-((γ / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
  have hd_p2 : 2 ^ (m / 2) + 4 ≤ d := hd
  have hd4 : 4 ≤ d := (Nat.le_add_left 4 (2 ^ (m / 2))).trans hd_p2
  have hdiv2 : 2 ^ (m / 2) ≤ 2 * (d / 2) := by
    have h1 : 2 ^ (m / 2) + 1 ≤ d :=
      (Nat.add_le_add_left (by decide : 1 ≤ 4) (2 ^ (m / 2))).trans hd_p2
    have h2 : d ≤ 2 * (d / 2) + 1 := by omega
    exact Nat.le_of_add_le_add_right (h1.trans h2)
  have hnat4 : d + 1 ≤ 4 * (d / 2) := by omega
  set R_r : ℝ := ((d / 2 : ℕ) : ℝ)
  have hd9 : ((d + 1 : ℕ) : ℝ) ^ 9 ≤ (4 : ℝ) ^ 9 * R_r ^ 9 := by
    have hr : ((d + 1 : ℕ) : ℝ) ≤ 4 * R_r := by dsimp only [R_r]; exact_mod_cast hnat4
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 9).trans_eq (mul_pow 4 R_r 9)
  have hexp_split : Real.exp (-(γ * R_r)) =
      Real.exp (-((γ / 2) * R_r)) * Real.exp (-((γ / 2) * R_r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac9 : R_r ^ 9 * Real.exp (-((γ / 2) * R_r)) ≤
      (Nat.factorial 9 : ℝ) / (γ / 2) ^ 9 := by
    have hpdf := Real.pow_div_factorial_le_exp ((γ / 2) * R_r) (by positivity) 9
    have hm := mul_le_mul_of_nonneg_right hpdf (Real.exp_pos (-((γ / 2) * R_r))).le
    have hrhs : Real.exp ((γ / 2) * R_r) * Real.exp (-((γ / 2) * R_r)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrhs, mul_pow, div_mul_eq_mul_div] at hm
    have hfac_pos : (0 : ℝ) < (Nat.factorial 9 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 9)
    have hg9_pos : 0 < (γ / 2) ^ 9 := pow_pos (half_pos hγ) 9
    have hm2 := (div_le_iff₀ hfac_pos).mp hm
    rw [one_mul] at hm2
    rw [le_div_iff₀' hg9_pos, ← mul_assoc]
    exact hm2
  have hhalf_mono : Real.exp (-((γ / 2) * R_r)) ≤
      Real.exp (-((γ / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have h2_le : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ 2 * R_r := by
      dsimp only [R_r]; exact_mod_cast hdiv2
    nlinarith
  calc ((d + 1 : ℕ) : ℝ) ^ 9 * Real.exp (-(γ * R_r))
      ≤ ((4 : ℝ) ^ 9 * R_r ^ 9) *
          (Real.exp (-((γ / 2) * R_r)) * Real.exp (-((γ / 2) * R_r))) := by
        rw [← hexp_split]
        exact mul_le_mul_of_nonneg_right hd9 (Real.exp_pos _).le
    _ = (4 : ℝ) ^ 9 * (R_r ^ 9 * Real.exp (-((γ / 2) * R_r))) *
          Real.exp (-((γ / 2) * R_r)) := by ring
    _ ≤ (4 : ℝ) ^ 9 * ((Nat.factorial 9 : ℝ) / (γ / 2) ^ 9) *
          Real.exp (-((γ / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hfac9 (by positivity))
          hhalf_mono (Real.exp_pos _).le (by positivity)
    _ = ((4 : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) / (γ / 2) ^ 9) *
          Real.exp (-((γ / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))) := by ring

/-- **`M_L2`-Free Uniform Good-Event Ball Combes–Thomas Collar Hypothesis
    (`CombesThomasGoodEventCollarHyp`):**
    Replaces **all** far-collar and quartic-collar error sequences (`ε_col`, `ε_qcol`, `ε_tail`)
    by a **single `m`-uniform deterministic ball covariance bound** with strictly positive
    Combes–Thomas decay rate `0 < γ_ct` on `shiftedSpanningCutSetGoodEvent4D` — requiring
    **zero
    `M_L2_1`, zero `M_L2`, and zero `M_spec` hypotheses** (`exp(-(γ_ct / 4) * 2 ^ (m / 2))`
    crushes deterministic `O(2^{4 n m})` rescaled sup bounds directly)! -/
def CombesThomasGoodEventCollarHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (_hπG_cont : Continuous π_G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (ℓ_conf : ℝ) : Prop :=
  ∃ (ε₀ C_ct γ_ct : ℝ), 0 < ε₀ ∧ 0 < C_ct ∧ 0 < γ_ct ∧
    (∀ {M R R_cut : ℕ} [NeZero M], 1 ≤ R → R + 2 ≤ R_cut →
      ∀ (z : Site4D (cube4 M)) {s_loc : G_sc → ℝ}, Continuous s_loc →
      ∀ (β_loc B_f B_s : ℝ), 0 ≤ B_f → 0 ≤ B_s →
      (∀ v : G_sc, |s_loc v| ≤ B_s) →
      ∀ {f_in : (Link4D (cube4 M) → G_sc) → ℝ}, Continuous f_in →
      (∀ U₁ U₂ : Link4D (cube4 M) → G_sc,
        (∀ e : Link4D (cube4 M), ballLinkPred M 1 z e → U₁ e = U₂ e) → f_in U₁ =
            f_in U₂) →
      (∀ U : Link4D (cube4 M) → G_sc, |f_in U| ≤ B_f) →
      ∀ W ∈ shiftedSpanningCutSetGoodEvent4D F_sc ε₀ M R_cut z,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ ballCollarPlaqFinset M R z,
        |duhamelActionCovPair (ballLinkHaar G_sc M R z)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z (fun _ ↦ 1) u_in)
          (fun u_in ↦ ballBulkAction s_loc β_loc M R z u_in +
            ballCollarAction s_loc β_loc M R z W u_in)
          (fun u_in ↦ f_in (patchBallLinks M R z u_in (fun _ ↦ 1)))
          (fun u_in ↦ β_loc *
            (s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in W) q) -
              s_loc (plaquetteHolonomy4D (patchBallLinks M R z u_in (fun _ ↦ 1)) q))) τ| ≤
        C_ct * B_f * (1 + |β_loc| * B_s) * Real.exp (-(γ_ct * (R : ℝ)))) ∧
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
            hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ((∃ z : π_G.ker, z ≠ 1) →
        ∃ L_box : ℕ,
          ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) *
                  twoLoopSpacing ℓ_conf M₁ m / 4) →
                |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G L β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                          hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                      (fieldMean
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                  48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                    |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m| ^ n *
                      (6 * (L_box : ℝ) ^ 4 *
                        (@Fintype.card π_G.ker hπG_ker_fin.fintype : ℝ) *
                        Real.exp (-(superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m *
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                            hπG_ker_fin.fintype / 2))))) ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ (ε_near ε_cent : ℕ → ℝ),
          (∀ m : ℕ, 0 ≤ ε_near m) ∧ (∀ m : ℕ, 0 ≤ ε_cent m) ∧
          Tendsto ε_near atTop (𝓝 0) ∧ Tendsto ε_cent atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 (twoLoopTorusSide M₁ K m)),
              plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                  (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p < cogsDyadicRadius m →
              |duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                (wilsonAction4D F_sc.wilsonPlaq
                  (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                    hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                (wilsonAction4D
                  (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                    L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                    (superAlphaSchedule
                      (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                      (twoLoopSpacing ℓ_conf M₁) m))
                  (twoLoopBetaSchedule G L β_cross δβ m))
                ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ (twoLoopTorusSide M₁ K m)
                    (spqvCutRadius m (plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                      (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                        (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p))
                    p.1).indicator (fun U ↦
                  ((∏ i : Fin n,
                      aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                        (fieldMean
                          (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                            L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                            (superAlphaSchedule
                              (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                hπG_ker_fin.fintype)
                              (twoLoopSpacing ℓ_conf M₁) m))
                          (twoLoopBetaSchedule G L β_cross δβ m)
                          (cube4 (twoLoopTorusSide M₁ K m))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                        (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                          (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) U) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ ∏ i : Fin n,
                        aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                          (fieldMean
                            (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                              L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                              (superAlphaSchedule
                                (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                                  hπG_ker_fin.fintype)
                                (twoLoopSpacing ℓ_conf M₁) m))
                            (twoLoopBetaSchedule G L β_cross δβ m)
                            (cube4 (twoLoopTorusSide M₁ K m))
                            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                          (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                          (idxSite (cube4 (twoLoopTorusSide M₁ K m))
                            (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) V) t) *
                  (@bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                      (plaquetteHolonomy4D U p) -
                    duhamelActionExpect (linkHaar4D G_sc (cube4 (twoLoopTorusSide M₁ K m)))
                      (wilsonAction4D F_sc.wilsonPlaq
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin))
                      (wilsonAction4D
                        (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                          L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                          (superAlphaSchedule
                            (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                            (twoLoopSpacing ℓ_conf M₁) m))
                        (twoLoopBetaSchedule G L β_cross δβ m))
                      (fun V ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G
                        hπG_ker_fin.fintype L.carrier.wilsonPlaq
                        (twoLoopBetaSchedule G L β_cross δβ m)
                        (superAlphaSchedule
                          (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G
                              hπG_ker_fin.fintype)
                          (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                        (plaquetteHolonomy4D V p)) t))) t| ≤
                ε_near m /
                  ((plaqMinSiteDist (twoLoopTorusSide M₁ K m)
                    (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₁ K m))
                      (cellIdx (twoLoopSpacing ℓ_conf M₁ m) n y i)) p + 1 : ℕ) : ℝ) ^ 6) ∧
            |siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean
                    (@sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype
                      L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                      (superAlphaSchedule
                        (@centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G hπG_ker_fin.fintype)
                        (twoLoopSpacing ℓ_conf M₁) m))
                    (twoLoopBetaSchedule G L β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
              siteCorr F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (aff (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                  (fieldMean F_sc.wilsonPlaq
                    (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                      hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                    (cube4 (twoLoopTorusSide M₁ K m))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                  (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤ ε_cent m)

private lemma bYm_poly_bound_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (Δβ : ℝ) :
    ∃ C_BY : ℝ, 0 < C_BY ∧ ∀ᶠ m : ℕ in atTop,
      bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker)
        (twoLoopBetaSchedule G L β_cross δβ m)
        (superAlphaSchedule (centralKernelPlaqGap F_sc π_G) (twoLoopSpacing ℓ_conf M₁) m)
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ) ≤
        C_BY * ((m : ℝ) + 1) ^ 2 ∧
      1 + |killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ| *
          (d_sc : ℝ) ≤
        C_BY * ((m : ℝ) + 1) ^ 2 := by
  let δ_Z := centralKernelPlaqGap F_sc π_G
  have hδZ_pos : 0 < δ_Z := (log_sheetWeight_smallField_neg_exp_bound F_sc π_G).1
  let a_lat := twoLoopSpacing ℓ_conf M₁
  have ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ
  let B_Ym : ℕ → ℝ := fun m ↦
    bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc m)
  set c₁ := oneLoopBetaSlope4D G L
  have hc₁_pos : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hβ_props := twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo
  have hδ_lt1 : ∀ᶠ m : ℕ in atTop, |δβ m| ≤ 1 :=
    (hδ_zero.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun m hm ↦ by
      rw [Real.dist_eq, sub_zero] at hm; exact hm.le
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  let C_lg0 : ℝ := |Real.log (ℓ_conf / (M₁ : ℝ))| + Real.log 2 + 1
  let C_α : ℝ := (2 / δ_Z) * (C_lg0 ^ 2 + 2) + 1
  let C_G : ℝ := |β_cross| + c₁ + c₁ * (|β_cross| / c₁ + 1) + 2
  have hCG_pos : 0 < C_G := by dsimp only [C_G]; positivity
  have hCα_pos : 0 < C_α := by dsimp only [C_α]; positivity
  have hrK_pos : 0 < killingCouplingRatio F_sc L := div_pos F_sc.hc_R_pos (killingRatio_pos L)
  let C_BY : ℝ :=
    C_G * (L.repDim : ℝ) + 2 * C_α * (d_sc : ℝ) + (Fintype.card π_G.ker : ℝ) +
      (killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * ((d_sc : ℝ) + 1) + 2
  refine ⟨C_BY, by dsimp only [C_BY]; positivity, ?_⟩
  filter_upwards [hδ_lt1] with m hδ1
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_sq_nn : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
  have hm1_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith only [hm_nn]
  have hm1_sq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    have hr : ((m : ℝ) + 1) ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by ring
    linarith only [hm_nn, hm_sq_nn, hr]
  have hm_sq_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := hm1_ge1.trans hm1_sq
  have hβG_pos : 0 < β_G m := hβ_props.2.1 m
  have hβG_lin : β_G m ≤ C_G * ((m : ℝ) + 1) := by
    dsimp only [β_G]; unfold twoLoopBetaSchedule
    have hb_ge2 : 2 ≤ β_cross / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith only [hβc])
    have hmlg : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm_nn hlog2_pos.le
    have harg_pos : 1 < β_cross / c₁ + (m : ℝ) * Real.log 2 := by linarith only [hb_ge2, hmlg]
    have hlog_le : Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
        (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) := by
      have hsub := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one harg_pos)
      have hb_le : β_cross / c₁ ≤ |β_cross| / c₁ :=
        div_le_div_of_nonneg_right (le_abs_self β_cross) hc₁_pos.le
      have hmlg_le : (m : ℝ) * Real.log 2 ≤ (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2_lt1.le hm_nn
      have hq : 0 ≤ (|β_cross| / c₁) * (m : ℝ) :=
        mul_nonneg (div_nonneg (abs_nonneg β_cross) hc₁_pos.le) hm_nn
      have hr2 : (|β_cross| / c₁ + 1) * ((m : ℝ) + 1) =
          |β_cross| / c₁ + (m : ℝ) + (|β_cross| / c₁) * (m : ℝ) + 1 := by ring
      linarith only [hsub, hb_le, hmlg_le, hq, hr2]
    have h2l : c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) ≤
        c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) := by
      have hlg_nn : 0 ≤ Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) :=
        (Real.log_pos harg_pos).le
      have h51 : c₁ * (51 / 121 : ℝ) ≤
          c₁ := mul_le_of_le_one_right hc₁_pos.le (by norm_num)
      exact (mul_le_mul_of_nonneg_right h51 hlg_nn).trans
        (mul_le_mul_of_nonneg_left hlog_le hc₁_pos.le)
    have hδ_hi : δβ m ≤ 1 := le_of_abs_le hδ1
    have hbc : β_cross ≤ |β_cross| := le_abs_self β_cross
    have hmc : (m : ℝ) * (c₁ * Real.log 2) ≤ c₁ * (m : ℝ) := by
      calc (m : ℝ) * (c₁ * Real.log 2) = c₁ * ((m : ℝ) * Real.log 2) := by ring
        _ ≤ c₁ * ((m : ℝ) * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2_lt1.le hm_nn) hc₁_pos.le
        _ = c₁ * (m : ℝ) := by ring
    have hbc_m : |β_cross| ≤ |β_cross| * ((m : ℝ) + 1) :=
      le_mul_of_one_le_right (abs_nonneg β_cross) hm1_ge1
    have hr_CG : C_G * ((m : ℝ) + 1) =
        |β_cross| * ((m : ℝ) + 1) + c₁ * (m : ℝ) + c₁ +
          c₁ * ((|β_cross| / c₁ + 1) * ((m : ℝ) + 1)) + 2 * (m : ℝ) + 2 := by
      dsimp only [C_G]; ring
    change β_cross + (m : ℝ) * (c₁ * Real.log 2) +
      c₁ * (51 / 121 : ℝ) * Real.log (β_cross / c₁ + (m : ℝ) * Real.log 2) + δβ m ≤ _
    linarith only [h2l, hδ_hi, hbc, hmc, hbc_m, hr_CG, hc₁_pos, hm_nn]
  have hβG_sq : |β_G m| ≤ C_G * ((m : ℝ) + 1) ^ 2 := by
    rw [abs_of_pos hβG_pos]
    exact hβG_lin.trans (mul_le_mul_of_nonneg_left hm1_sq hCG_pos.le)
  have hα_nn := (superAlphaSchedule_beats_all_freeAlpha_and_poly hδZ_pos a_lat ha_pos).1 m
  have hα_sq : |α_seq m| ≤ C_α * ((m : ℝ) + 1) ^ 2 := by
    rw [abs_of_nonneg hα_nn]
    have ha_val : a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := by
      dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
      push_cast; field_simp [hM1_pos.ne']
    have hlog_a : |Real.log (a_lat m)| ≤ C_lg0 * ((m : ℝ) + 1) := by
      rw [ha_val, Real.log_mul (div_pos hℓ hM1_pos).ne' (inv_ne_zero (pow_pos two_pos m).ne'),
        Real.log_inv, Real.log_pow]
      have htri := abs_add_le (Real.log (ℓ_conf / (M₁ : ℝ))) (-(m * Real.log 2))
      rw [abs_neg, abs_mul, abs_of_nonneg hm_nn, abs_of_pos hlog2_pos] at htri
      have hm_lg : |Real.log (ℓ_conf / (M₁ : ℝ))| ≤
          |Real.log (ℓ_conf / (M₁ : ℝ))| * ((m : ℝ) + 1) :=
        le_mul_of_one_le_right (abs_nonneg _) hm1_ge1
      have hr_lg : C_lg0 * ((m : ℝ) + 1) =
          |Real.log (ℓ_conf / (M₁ : ℝ))| * ((m : ℝ) + 1) +
            (m : ℝ) * Real.log 2 + Real.log 2 + (m : ℝ) + 1 := by
        dsimp only [C_lg0]; ring
      linarith only [htri, hm_lg, hr_lg, hm_nn, hlog2_pos]
    have hsq_a : (Real.log (a_lat m)) ^ 2 ≤ C_lg0 ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hlog_a 2
      rw [sq_abs, mul_pow] at hp; exact hp
    dsimp only [α_seq, C_α]; unfold superAlphaSchedule
    have hm2 : (m : ℝ) ^ 2 + (m : ℝ) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
      have hr : 2 * ((m : ℝ) + 1) ^ 2 =
          ((m : ℝ) ^ 2 + (m : ℝ)) + ((m : ℝ) ^ 2 + 3 * (m : ℝ) + 2) := by ring
      linarith only [hr, hm_sq_nn, hm_nn]
    have hsum : (Real.log (a_lat m)) ^ 2 + (m : ℝ) ^ 2 + (m : ℝ) ≤
        (C_lg0 ^ 2 + 2) * ((m : ℝ) + 1) ^ 2 := by
      have hr : (C_lg0 ^ 2 + 2) * ((m : ℝ) + 1) ^ 2 =
          C_lg0 ^ 2 * ((m : ℝ) + 1) ^ 2 + 2 * ((m : ℝ) + 1) ^ 2 := by ring
      linarith only [hsq_a, hm2, hr]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / δ_Z)
    have hm_le2 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by linarith only [hm_nn, hm1_sq]
    have hr_α : ((2 / δ_Z) * (C_lg0 ^ 2 + 2) + 1) * ((m : ℝ) + 1) ^ 2 =
        (2 / δ_Z) * ((C_lg0 ^ 2 + 2) * ((m : ℝ) + 1) ^ 2) + ((m : ℝ) + 1) ^ 2 := by ring
    linarith only [hmul, hm_le2, hr_α]
  have hβsc_sq : |β_sc m| ≤ (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) +
      1) ^ 2 := by
    dsimp only [β_sc]
    have htri := abs_add_le (killingCouplingRatio F_sc L * β_G m) Δβ
    rw [abs_mul, abs_of_pos hrK_pos] at htri
    have hm1 := mul_le_mul_of_nonneg_left hβG_sq hrK_pos.le
    have hm2 : |Δβ| ≤ |Δβ| * ((m : ℝ) + 1) ^ 2 :=
      le_mul_of_one_le_right (abs_nonneg Δβ) hm_sq_ge1
    have hr : (killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2 =
        killingCouplingRatio F_sc L * (C_G * ((m : ℝ) + 1) ^ 2) +
          |Δβ| * ((m : ℝ) + 1) ^ 2 := by ring
    linarith only [htri, hm1, hm2, hr]
  refine ⟨?_, ?_⟩
  · change B_Ym m ≤ C_BY * ((m : ℝ) + 1) ^ 2
    dsimp only [B_Ym]; unfold bridgeIIPlaqSupBound
    have p1 := mul_le_mul_of_nonneg_right hβG_sq (Nat.cast_nonneg L.repDim)
    have p2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hα_sq zero_le_two) (Nat.cast_nonneg d_sc)
    have p3 : (Fintype.card π_G.ker : ℝ) ≤ (Fintype.card π_G.ker : ℝ) * ((m : ℝ) +
        1) ^ 2 :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hm_sq_ge1
    have p4 := mul_le_mul_of_nonneg_right hβsc_sq (Nat.cast_nonneg d_sc)
    have p5 : 0 ≤ ((killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * 1 + (d_sc : ℝ) + 2) *
        ((m : ℝ) + 1) ^ 2 := by positivity
    have hr : C_BY * ((m : ℝ) + 1) ^ 2 =
        (C_G * ((m : ℝ) + 1) ^ 2) * (L.repDim : ℝ) +
          (2 * (C_α * ((m : ℝ) + 1) ^ 2)) * (d_sc : ℝ) +
          (Fintype.card π_G.ker : ℝ) * ((m : ℝ) + 1) ^ 2 +
          ((killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2) * (d_sc : ℝ) +
          ((killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * 1 + (d_sc : ℝ) + 2) *
            ((m : ℝ) + 1) ^ 2 := by
      dsimp only [C_BY]; ring
    linarith only [p1, p2, p3, p4, p5, hr]
  · change 1 + |β_sc m| * (d_sc : ℝ) ≤ C_BY * ((m : ℝ) + 1) ^ 2
    have p4 := mul_le_mul_of_nonneg_right hβsc_sq (Nat.cast_nonneg d_sc)
    have p0 : 0 ≤ (C_G * (L.repDim : ℝ) + 2 * C_α * (d_sc : ℝ) +
        (Fintype.card π_G.ker : ℝ) +
        (killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * 1 + (d_sc : ℝ) + 1) *
        ((m : ℝ) + 1) ^ 2 := by positivity
    have hr : C_BY * ((m : ℝ) + 1) ^ 2 =
        1 * ((m : ℝ) + 1) ^ 2 +
          ((killingCouplingRatio F_sc L * C_G + |Δβ|) * ((m : ℝ) + 1) ^ 2) * (d_sc : ℝ) +
          (C_G * (L.repDim : ℝ) + 2 * C_α * (d_sc : ℝ) +
            (Fintype.card π_G.ker : ℝ) +
            (killingCouplingRatio F_sc L * C_G + |Δβ| + 1) * 1 + (d_sc : ℝ) + 1) *
            ((m : ℝ) + 1) ^ 2 := by
      dsimp only [C_BY]; ring
    linarith only [hm_sq_ge1, p4, p0, hr]

private lemma cubeQuarticDefectField_ball1_local_and_sup_cogs
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    {N : ℕ} [NeZero N] (a : ℝ) (z : Site4D (cube4 N)) :
    Continuous (cubeQuarticDefectField F_sc L π_G a z) ∧
    (∀ U₁ U₂ : Link4D (cube4 N) → G_sc,
      (∀ e : Link4D (cube4 N), ballLinkPred N 1 z e → U₁ e = U₂ e) →
      cubeQuarticDefectField F_sc L π_G a z U₁ = cubeQuarticDefectField F_sc L π_G a z U₂) ∧
    (∀ U : Link4D (cube4 N) → G_sc,
      |cubeQuarticDefectField F_sc L π_G a z U| ≤ cubeQuarticSupBound F_sc L a) := by
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  refine ⟨?_, ?_, ?_⟩
  · unfold cubeQuarticDefectField
    refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ ?_)
    exact (continuous_const.mul (continuous_const.sub
      ((hsP_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))).sub
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        ((hsF_cont.comp (continuous_plaquetteHolonomy4D G_sc _)).div_const _))))
  · intro U₁ U₂ hU
    unfold cubeQuarticDefectField
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hhol : plaquetteHolonomy4D U₁ (cubeShiftSite z f.1.1, f.1.2) =
        plaquetteHolonomy4D U₂ (cubeShiftSite z f.1.1, f.1.2) := by
      unfold plaquetteHolonomy4D; dsimp only
      have hy1 : ballLinkPred N 1 z (cubeShiftSite z f.1.1, f.1.2.1.1) :=
        torusInfDist_cubeShiftSite_le_one_cogs z f.1.1
      have hy2 : ballLinkPred N 1 z (cubeShiftSite z f.1.1, f.1.2.1.2) := hy1
      have ha1 : ballLinkPred N 1 z
          (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.1, f.1.2.1.2) := by
        change torusInfDist N z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.1) ≤ 1
        rw [shiftSite4D_cubeShiftSite_eq_cogs z f.1.1 f.2.1]
        exact torusInfDist_cubeShiftSite_le_one_cogs z _
      have hb1 : ballLinkPred N 1 z
          (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.2, f.1.2.1.1) := by
        change torusInfDist N z (shiftSite4D (cubeShiftSite z f.1.1) f.1.2.1.2) ≤ 1
        rw [shiftSite4D_cubeShiftSite_eq_cogs z f.1.1 f.2.2]
        exact torusInfDist_cubeShiftSite_le_one_cogs z _
      rw [hU _ hy1, hU _ ha1, hU _ hb1, hU _ hy2]
    rw [hhol]
  · intro U
    unfold cubeQuarticDefectField
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_inv, show |(24 : ℝ)| = 24 by norm_num]
    have hd_sc_pos : (0 : ℝ) < (d_sc : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
    have hd_G_pos : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
    have hkL_pos : 0 < killingRatio L := killingRatio_pos L
    have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
    have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
      (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
    set C_term : ℝ := 2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L *
        (F_sc.c_R)⁻¹
    have hsum_le : |∑ f : CubeFace4D,
          ((killingRatio L)⁻¹ *
              (1 - L.carrier.wilsonPlaq
                (π_G (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2))) / (L.repDim : ℝ)) -
            killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ *
              (1 - F_sc.wilsonPlaq (plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)) /
                (d_sc : ℝ))))| ≤ 24 * C_term := by
      calc |∑ f : CubeFace4D, _|
          ≤ ∑ _f : CubeFace4D, C_term := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
            set u := plaquetteHolonomy4D U (cubeShiftSite z f.1.1, f.1.2)
            have hG_abs : |L.carrier.wilsonPlaq (π_G u)| ≤ (L.repDim : ℝ) :=
              abs_charPlaq_le_dim G L.carrier.rep (π_G u)
            have hF_abs : |F_sc.wilsonPlaq u| ≤ (d_sc : ℝ) := hlaws.2.2.2.2.2.1 u
            have hG_div : |1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)| ≤ 2 := by
              have h1 := neg_le_of_abs_le hG_abs; have h2 := le_of_abs_le hG_abs
              have hd1 : -(1 : ℝ) ≤ L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ) := by
                rw [le_div_iff₀ hd_G_pos]; linarith
              have hd2 := (div_le_one hd_G_pos).mpr h2
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hF_div : |1 - F_sc.wilsonPlaq u / (d_sc : ℝ)| ≤ 2 := by
              have h1 := neg_le_of_abs_le hF_abs; have h2 := le_of_abs_le hF_abs
              have hd1 : -(1 : ℝ) ≤ F_sc.wilsonPlaq u / (d_sc : ℝ) := by
                rw [le_div_iff₀ hd_sc_pos]; linarith
              have hd2 := (div_le_one hd_sc_pos).mpr h2
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have htri := abs_sub
              ((killingRatio L)⁻¹ * (1 - L.carrier.wilsonPlaq (π_G u) / (L.repDim : ℝ)))
              (killingAmplitudeRatio F_sc L *
                ((F_sc.c_R)⁻¹ * (1 - F_sc.wilsonPlaq u / (d_sc : ℝ))))
            rw [abs_mul, abs_of_pos (inv_pos.mpr hkL_pos), abs_mul, abs_of_pos hamp_pos,
              abs_mul, abs_of_pos (inv_pos.mpr hcR_pos)] at htri
            have hm1 := mul_le_mul_of_nonneg_left hG_div (inv_pos.mpr hkL_pos).le
            have hm2 := mul_le_mul_of_nonneg_left hF_div
              (mul_pos hamp_pos (inv_pos.mpr hcR_pos)).le
            dsimp only [C_term]; linarith
        _ = 24 * C_term := by
            rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D, nsmul_eq_mul]; norm_num
    calc |a|⁻¹ ^ 4 / 24 * |∑ f : CubeFace4D, _|
        ≤ |a|⁻¹ ^ 4 / 24 * (24 * C_term) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = cubeQuarticSupBound F_sc L a := by
          dsimp only [C_term]; unfold cubeQuarticSupBound; ring

/-- **`COGS2d` (`growingNearRadiusCollar_of_combesThomas`):**
    Proves that `m`-uniform good-event ball Combes–Thomas decay (`0 < γ_ct`) simultaneously
    discharges `ε_col → 0` (across `d_p ≥ cogsDyadicRadius m`) and `ε_qcol → 0` (at
    `t = 0, R = 2 ^ (m / 2)`) **without any `M_L2_1`, `M_L2`, or `M_spec` hypothesis**! -/
theorem growingNearRadiusCollar_of_combesThomas
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hct : CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf) :
    GrowingNearRadiusCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf := by
  let _ : Fintype π_G.ker := hπG_ker_fin.fintype
  obtain ⟨ε₀, C_ct, γ_ct, hε₀_pos, hCct_pos, hγ_pos, hct_ball, hct_sched⟩ := hct
  refine ⟨ε₀, hε₀_pos,
      fun {M₁} iM₁ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
  have : NeZero M₁ := iM₁
  let Δβ := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
  let δ_Z := centralKernelPlaqGap F_sc π_G
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let α_seq := superAlphaSchedule δ_Z a_lat
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let β_sc := fun m : ℕ ↦ killingCouplingRatio F_sc L * β_G m + Δβ
  have hlaws := faithful_wilsonPlaq_laws F_sc
  have hsF_cont : Continuous F_sc.wilsonPlaq := hlaws.2.1
  have hsP_cont : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
    L.carrier.continuous_wilsonPlaq.comp hπG_cont
  have hst_laws := sheetTamedCoverPlaq_laws F_sc π_G hπG_cent hsP_cont
    (fun g h ↦ charPlaq_conj G L.carrier.rep h g)
    (fun g ↦ charPlaq_inv G L.carrier.rep g)
  obtain ⟨hbI, hn_sched⟩ := hct_sched hβc hδ_lo hδ_zero K hK_top hcold
  let B_Ym : ℕ → ℝ := fun m ↦
    bridgeIIPlaqSupBound d_sc L.repDim (Fintype.card π_G.ker) (β_G m) (α_seq m) (β_sc m)
  let C_fac9 : ℝ := (4 : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) / (γ_ct / 2) ^ 9
  have hCfac9_pos : 0 < C_fac9 := by dsimp only [C_fac9]; positivity
  have hBY_nn : ∀ m : ℕ, 0 ≤ B_Ym m := fun m ↦ by
    have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K
        m).ne'⟩
    exact (sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
      (β_G m) (α_seq m) (β_sc m) 1 (M := twoLoopTorusSide M₁ K m)).1
  obtain ⟨C_BY, hCBY_pos, hBY_ev⟩ :=
    bYm_poly_bound_cogs F_sc L π_G hℓ (M₁ := M₁) hβc hδ_lo hδ_zero Δβ
  refine ⟨hbI, fun ⦃n⦄ hn {δ} hδ ↦ ?_⟩
  obtain ⟨ε_nr, ε_cent, hnr_nn, hcent_nn, hnr_z, hcent_z, hn_ev⟩ := hn_sched hn hδ
  have hM1_pos : 0 < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  have hamp_pos : 0 < killingAmplitudeRatio F_sc L :=
    (killingAmplitudeRatio_pos_and_plaq_quartic_diff F_sc L).1
  let Z_G : ℕ → ℝ := canonicalCubeScale (killingRatio L) a_lat
  let Z_sc : ℕ → ℝ := fun m ↦ killingAmplitudeRatio F_sc L *
      canonicalCubeScale F_sc.c_R a_lat m
  let ε_col_ct : ℕ → ℝ := fun m ↦
    2 * (2 * |Z_G m|) ^ n *
      (768 * C_ct * B_Ym m * (1 + 2 * B_Ym m) * C_fac9 *
        Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))))
  let c_qcol : ℕ → ℝ := fun m ↦
    C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
      Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))
  let ε_qcol_ct : ℕ → ℝ := fun m ↦
    2 * (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
      (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 * c_qcol m)
  have hDq_nn : ∀ m : ℕ, 0 ≤ cubeQuarticSupBound F_sc L (a_lat m) := fun m ↦ by
    unfold cubeQuarticSupBound; positivity
  have hcq_nn : ∀ m : ℕ, 0 ≤ c_qcol m := fun m ↦ by
    dsimp only [c_qcol]; have := hDq_nn m; positivity
  have hε_col_nn : ∀ m : ℕ, 0 ≤ ε_col_ct m := fun m ↦ by
    dsimp only [ε_col_ct]; have := hBY_nn m; positivity
  have hε_qcol_nn : ∀ m : ℕ, 0 ≤ ε_qcol_ct m := fun m ↦ by
    dsimp only [ε_qcol_ct]
    exact mul_nonneg (mul_nonneg zero_le_two
      (pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _))
      (mul_nonneg (by positivity) (hcq_nn m))
  have ha_eq : ∀ m : ℕ, a_lat m = (ℓ_conf / (M₁ : ℝ)) * ((2 : ℝ) ^ m)⁻¹ := fun m ↦
      by
    dsimp only [a_lat]; unfold twoLoopSpacing dyadicConfBase
    push_cast; field_simp [hM1_pos.ne']
  have hZG_eq : ∀ m : ℕ, |Z_G m| =
      ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4) *
          ((2 : ℝ) ^ 4) ^ m := fun m ↦ by
    dsimp only [Z_G]; unfold canonicalCubeScale
    rw [ha_eq m, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos (inv_pos.mpr hkL_pos),
      abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
      abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul, mul_assoc]
  have hZsc_eq : ∀ m : ℕ, |Z_sc m| =
      (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) *
        ((2 : ℝ) ^ 4) ^ m := fun m ↦ by
    dsimp only [Z_sc]; unfold canonicalCubeScale
    rw [ha_eq m, mul_inv, inv_inv, mul_pow, abs_mul, abs_of_pos hamp_pos, abs_mul,
      abs_of_pos (inv_pos.mpr hcR_pos),
      abs_mul, abs_pow, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
      abs_pow, abs_of_pos (pow_pos two_pos m), ← pow_mul, mul_comm m 4, pow_mul]
    ring
  have hε_col_zero : Tendsto ε_col_ct atTop (𝓝 0) := by
    let C_ZG : ℝ := 2 * ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
    have hCZG_pos : 0 < C_ZG := by dsimp only [C_ZG]; positivity
    let K_col : ℝ := 2 * C_ZG ^ n * (768 * C_ct * C_BY * (1 + 2 * C_BY) * C_fac9)
    have hγ4 : 0 < γ_ct / 4 := by positivity
    have hmaj := (stretchedExp_beats_dyadicPow_and_poly_cogs hγ4 4 (4 * n)).const_mul K_col
    rw [mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall hε_col_nn) ?_ hmaj
    filter_upwards [hBY_ev] with m ⟨hBY_m, _⟩
    have hm1_sq : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg (m : ℝ)
      have hr : ((m : ℝ) + 1) ^ 2 = (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 := by ring
      linarith only [hm0, hsq0, hr]
    have h12 : 1 + 2 * B_Ym m ≤ (1 + 2 * C_BY) * ((m : ℝ) + 1) ^ 2 := by
      have hr : (1 + 2 * C_BY) * ((m : ℝ) + 1) ^ 2 =
          ((m : ℝ) + 1) ^ 2 + 2 * (C_BY * ((m : ℝ) + 1) ^ 2) := by ring
      linarith only [hm1_sq, hBY_m, hr]
    have hprod_BY : B_Ym m * (1 + 2 * B_Ym m) ≤ C_BY * (1 + 2 * C_BY) * ((m : ℝ) + 1) ^ 4 := by
      have hm := mul_le_mul hBY_m h12 (by linarith only [hBY_nn m]) (by positivity)
      exact hm.trans_eq (by ring)
    have hZ_pow : (2 * |Z_G m|) ^ n = C_ZG ^ n * ((2 : ℝ) ^ (4 * n)) ^ m := by
      rw [hZG_eq m, ← mul_assoc]
      change (C_ZG * ((2 : ℝ) ^ 4) ^ m) ^ n = _
      rw [mul_pow]; congr 1
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    dsimp only [ε_col_ct, K_col]
    rw [hZ_pow]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_BY
        (by positivity : 0 ≤ 2 * C_ZG ^ n * 768 * C_ct))
      (mul_nonneg hCfac9_pos.le
        (Real.exp_pos (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ)))).le)
    calc 2 * (C_ZG ^ n * ((2 : ℝ) ^ (4 * n)) ^ m) *
            (768 * C_ct * B_Ym m * (1 + 2 * B_Ym m) * C_fac9 *
              Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))))
        = ((2 : ℝ) ^ (4 * n)) ^ m *
            ((2 * C_ZG ^ n * 768 * C_ct) * (B_Ym m * (1 + 2 * B_Ym m)) *
              (C_fac9 * Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))))) := by ring
      _ ≤ ((2 : ℝ) ^ (4 * n)) ^ m *
            ((2 * C_ZG ^ n * 768 * C_ct) * (C_BY * (1 + 2 * C_BY) * ((m : ℝ) + 1) ^ 4) *
              (C_fac9 * Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * C_ZG ^ n * (768 * C_ct * C_BY * (1 + 2 * C_BY) * C_fac9) *
            (((m : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (4 * n)) ^ m *
              Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
  have hε_qcol_zero : Tendsto ε_qcol_ct atTop (𝓝 0) := by
    let C_Zmax : ℝ := 2 * max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
      (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) + 1
    have hCZmax_pos : 0 < C_Zmax := by
      have hm_nn : 0 ≤ max ((killingRatio L)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)
          (killingAmplitudeRatio F_sc L * ((F_sc.c_R)⁻¹ * (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4)) :=
        le_max_of_le_left (by positivity)
      dsimp only [C_Zmax]; linarith
    let C_Dq : ℝ := (ℓ_conf / (M₁ : ℝ))⁻¹ ^ 4 *
      (2 * (killingRatio L)⁻¹ + 2 * killingAmplitudeRatio F_sc L * (F_sc.c_R)⁻¹) + 1
    have hCDq_pos : 0 < C_Dq := by dsimp only [C_Dq]; positivity
    let K_qc : ℝ := 2 * C_Zmax ^ (n - 1) * (768 * 27 * C_ct * C_Dq * C_BY)
    have hmaj := (stretchedExp_beats_dyadicPow_and_poly_cogs hγ_pos 2 (4 * n + 3)).const_mul K_qc
    rw [mul_zero] at hmaj
    refine squeeze_zero' (Eventually.of_forall hε_qcol_nn) ?_ hmaj
    filter_upwards [hBY_ev] with m ⟨_, hsc_m⟩
    have hB_le : (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) ≤
        C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m := by
      have h1 : 2 * max |Z_G m| |Z_sc m| ≤ C_Zmax * ((2 : ℝ) ^ 4) ^ m := by
        rw [hZG_eq m, hZsc_eq m, ← max_mul_of_nonneg _ _ (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C_Zmax]; linarith) (by positivity)
      calc _ ≤ (C_Zmax * ((2 : ℝ) ^ 4) ^ m) ^ (n - 1) :=
            pow_le_pow_left₀ (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) h1 (n -
                1)
        _ = C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m := by
            rw [mul_pow]; congr 1
            rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hD_le : cubeQuarticSupBound F_sc L (a_lat m) ≤ C_Dq * ((2 : ℝ) ^ 4) ^ m := by
      unfold cubeQuarticSupBound
      rw [ha_eq m, abs_mul, abs_inv, abs_of_pos (div_pos hℓ hM1_pos),
        abs_of_pos (pow_pos two_pos m), mul_inv, inv_inv, mul_pow,
        ← pow_mul, mul_comm m 4, pow_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by dsimp only [C_Dq]; linarith) (by positivity)
    have hcube_le : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ 27 * ((2 : ℝ) ^ 3) ^ m := by
      have h1 : 2 ^ (m / 2) + 2 ≤ 3 * 2 ^ m := by
        have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hp2 : 2 ^ (m / 2) ≤ 2 ^ m :=
          Nat.pow_le_pow_right Nat.zero_lt_two (Nat.div_le_self m 2)
        omega
      have hr : ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast h1
      calc ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 ≤ (3 * (2 : ℝ) ^ m) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3
        _ = 27 * ((2 : ℝ) ^ 3) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm m 3, pow_mul]; norm_num
    have hp_tot : ((2 : ℝ) ^ (4 * (n - 1))) ^ m * (((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m) =
        ((2 : ℝ) ^ (4 * n + 3)) ^ m := by
      rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
      congr 2; omega
    have hprod_in := mul_le_mul hcube_le
      (mul_le_mul hD_le hsc_m (by positivity) (by positivity))
      (mul_nonneg (hDq_nn m) (by positivity)) (by positivity)
    have hprod_all := mul_le_mul hB_le hprod_in
      (mul_nonneg (by positivity) (mul_nonneg (hDq_nn m) (by positivity)))
      (mul_nonneg (pow_nonneg hCZmax_pos.le _) (by positivity))
    have hm_all := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod_all (by positivity : 0 ≤ 2 * 768 * C_ct))
      (Real.exp_pos (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))).le
    dsimp only [ε_qcol_ct, c_qcol, K_qc]
    calc 2 * (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
            (768 * ((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
              (C_ct * cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ)) *
                Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))))
        = (2 * 768 * C_ct) *
            ((2 * max |Z_G m| |Z_sc m|) ^ (n - 1) *
              (((2 ^ (m / 2) + 2 : ℕ) : ℝ) ^ 3 *
                (cubeQuarticSupBound F_sc L (a_lat m) * (1 + |β_sc m| * (d_sc : ℝ))))) *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))) := by ring
      _ ≤ (2 * 768 * C_ct) *
            ((C_Zmax ^ (n - 1) * ((2 : ℝ) ^ (4 * (n - 1))) ^ m) *
              ((27 * ((2 : ℝ) ^ 3) ^ m) *
                ((C_Dq * ((2 : ℝ) ^ 4) ^ m) * (C_BY * ((m : ℝ) + 1) ^ 2)))) *
            Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ))) := hm_all
      _ = 2 * C_Zmax ^ (n - 1) * (768 * 27 * C_ct * C_Dq * C_BY) *
            (((m : ℝ) + 1) ^ 2 *
              (((2 : ℝ) ^ (4 * (n - 1))) ^ m * (((2 : ℝ) ^ 3) ^ m * ((2 : ℝ) ^ 4) ^ m)) *
              Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by ring
      _ = 2 * C_Zmax ^ (n - 1) * (768 * 27 * C_ct * C_Dq * C_BY) *
            (((m : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (4 * n + 3)) ^ m *
              Real.exp (-(γ_ct * ((2 ^ (m / 2) : ℕ) : ℝ)))) := by rw [hp_tot]
  refine ⟨ε_col_ct, ε_nr, ε_cent, ε_qcol_ct,
    hε_col_nn, hnr_nn, hcent_nn, hε_qcol_nn,
    hε_col_zero, hnr_z, hcent_z, hε_qcol_zero, ?_⟩
  filter_upwards [hn_ev] with m hm y hy_sh hy_bl
  have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K
      m).ne'⟩
  obtain ⟨hnr_b, hcent_b⟩ := hm y hy_sh hy_bl
  let N_m := twoLoopTorusSide M₁ K m
  let x_y : Fin n → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx (a_lat m) n y i)
  refine ⟨fun t ht p hdc ↦ ?_, hnr_b, hcent_b, fun j ↦ ?_⟩
  · -- Far-zone `cogsDyadicRadius m ≤ d_p` product collar bound (zero `M_L2`!)
    set d_p := plaqMinSiteDist N_m x_y p
    have hd4 : 4 ≤ d_p := (Nat.le_add_left 4 (2 ^ (m / 2))).trans hdc
    have hR1 : 1 ≤ d_p / 2 := by omega
    have hR_cut : d_p / 2 + 2 ≤ spqvCutRadius m d_p := le_max_left _ _
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m)
    let s_t := duhamelBridgePlaq F_sc.wilsonPlaq s_tamed (β_sc m) (β_G m) t
    have hs_t_c : Continuous s_t :=
      (duhamelBridgePlaq_symm_ceiling_and_multiPlaq_evenBox F_sc
        (hst_laws.1 (β_G m) (α_seq m)) (fun g u ↦ hst_laws.2.1 (β_G m) (α_seq m) u g)
        (hst_laws.2.2.1 (β_G m) (α_seq m))).1 (β_sc m) (β_G m) t |>.1
    have hbds := sheetTamed_and_bridgeII_measurable_and_sup_bounds F_sc L π_G hπG_cont
      (β_G m) (α_seq m) (β_sc m) (Z_G m) (M := N_m)
    have hs_t_sup : ∀ v : G_sc, |s_t v| ≤ 2 * B_Ym m := fun v ↦ by
      have hid : s_t v = (β_sc m) * F_sc.wilsonPlaq v +
          t * bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
            (β_G m) (α_seq m) (β_sc m) v := by
        dsimp only [s_t, s_tamed]; unfold duhamelBridgePlaq bridgeIIPlaqActionDiff; ring
      rw [hid]
      have h1 : |(β_sc m) * F_sc.wilsonPlaq v| ≤ B_Ym m := by
        rw [abs_mul]
        have hf := mul_le_mul_of_nonneg_left (hlaws.2.2.2.2.2.1 v) (abs_nonneg (β_sc m))
        dsimp only [B_Ym]; unfold bridgeIIPlaqSupBound
        have p1 : 0 ≤ |β_G m| * (L.repDim : ℝ) := by positivity
        have p2 : 0 ≤ 2 * |α_seq m| * (d_sc : ℝ) := by positivity
        have p3 : (0 : ℝ) ≤ (Fintype.card π_G.ker : ℝ) := Nat.cast_nonneg _
        linarith
      have h2 : |t * bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
          (β_G m) (α_seq m) (β_sc m) v| ≤ B_Ym m := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (hBY_nn m) ht.2).trans'
          (mul_le_mul_of_nonneg_left (hbds.2.2.2.1 v) ht.1)
      exact (abs_add_le _ _).trans (by linarith)
    let f_in : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
      bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m)
        (plaquetteHolonomy4D U p)
    have hf_c : Continuous f_in := by
      dsimp only [f_in]; unfold bridgeIIPlaqActionDiff
      exact ((continuous_const.mul hbds.2.1).sub
        (continuous_const.mul hsF_cont)).comp (continuous_plaquetteHolonomy4D G_sc p)
    have hf_loc : ∀ U₁ U₂ : Link4D (cube4 N_m) → G_sc,
        (∀ e : Link4D (cube4 N_m), ballLinkPred N_m 1 p.1 e → U₁ e = U₂ e) →
        f_in U₁ = f_in U₂ := fun U₁ U₂ hU ↦ by
      dsimp only [f_in]
      exact congrArg
        (bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq (β_G m) (α_seq m) (β_sc m))
        ((plaq_holonomy_local_in_ballLinkPred (le_rfl : 1 ≤ 1) p).2 U₁ U₂ hU)
    set c_val : ℝ :=
      C_ct * B_Ym m * (1 + 2 * B_Ym m) * Real.exp (-(γ_ct * ((d_p / 2 : ℕ) : ℝ)))
    have hc_nn : 0 ≤ c_val := by dsimp only [c_val]; have := hBY_nn m; positivity
    refine ⟨fun _ ↦ c_val, continuous_const, fun _ ↦ hc_nn, fun W hW τ hτ q hq ↦ ?_, ?_⟩
    · have hbd := hct_ball hR1 hR_cut p.1 hs_t_c 1 (B_Ym m) (2 * B_Ym m)
        (hBY_nn m) (mul_nonneg zero_le_two (hBY_nn m)) hs_t_sup hf_c hf_loc
        (fun U ↦ hbds.2.2.2.1 (plaquetteHolonomy4D U p)) W hW τ hτ q hq
      rw [abs_one, one_mul] at hbd
      exact hbd
    · let Ψn : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
        ∏ i : Fin n,
          aff (Z_G m) (fieldMean s_tamed (β_G m) (cube4 N_m)
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
            (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)) (x_y i) U
      have hΨn_c : Continuous Ψn :=
        continuous_finsetProd Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_plaqCubeCellField hsP_cont (x_y i)).sub
              continuous_const)
      have hrt_Ψ : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            (fun U ↦ (Ψn U - duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
              (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
              Ψn t) ^ 2) t) ≤ (2 * |Z_G m|) ^ n := by
        rw [duhamelActionExpect_eq_ymExpect4D_bridge_cogs]
        have hm_eq : duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m)) Ψn t =
            ymExpect4D G_sc s_t 1 (cube4 N_m) Ψn :=
          duhamelActionExpect_eq_ymExpect4D_bridge_cogs _ _ _ _ t Ψn
        simp_rw [hm_eq]
        exact ymExpect4D_sqrt_var_le_of_sup_cogs hs_t_c 1 hΨn_c (by positivity)
          (hbds.2.2.2.2.2.2.2.2.2.2.2 x_y).2
      have hG_m : MeasurableSet
          (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (spqvCutRadius m d_p) p.1) :=
        ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ p.1).2.1
      have hrt_η : Real.sqrt (duhamelActionExpect (linkHaar4D G_sc (cube4 N_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m)) (wilsonAction4D s_tamed (β_G m))
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (spqvCutRadius m d_p) p.1).indicator
              fun _ ↦ c_val ^ 2) t) ≤ c_val := by
        rw [duhamelActionExpect_eq_ymExpect4D_bridge_cogs]
        exact (Real.sqrt_le_sqrt
          (ymExpect4D_indicator_const_sq_le_cogs hs_t_c 1 hG_m c_val)).trans_eq
          (Real.sqrt_sq hc_nn)
      have hcol_div : 768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 * c_val ≤
          (768 * C_ct * B_Ym m * (1 + 2 * B_Ym m) * C_fac9 *
            Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ)))) /
            ((d_p + 1 : ℕ) : ℝ) ^ 6 := by
        have hd1_pos : (0 : ℝ) < ((d_p + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ (pow_pos hd1_pos 6)]
        have hle_nat : d_p / 2 + 2 ≤ d_p + 1 := by omega
        have hcube_le : ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 ≤ ((d_p + 1 : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hle_nat) 3
        have hp9 := pow9_mul_exp_neg_dyadicHalf_le_cogs hγ_pos hdc
        have hm1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcube_le (by norm_num : (0 : ℝ) ≤ 768))
          (mul_nonneg hc_nn (pow_pos hd1_pos 6).le)
        have hm2 := mul_le_mul_of_nonneg_left hp9
          (by have := hBY_nn m; positivity : 0 ≤ 768 * C_ct * B_Ym m * (1 + 2 * B_Ym m))
        calc 768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 * c_val * ((d_p + 1 : ℕ) : ℝ) ^ 6
            = 768 * ((d_p / 2 + 2 : ℕ) : ℝ) ^ 3 * (c_val * ((d_p + 1 : ℕ) : ℝ) ^ 6) := by
                ring
          _ ≤ 768 * ((d_p + 1 : ℕ) : ℝ) ^ 3 * (c_val * ((d_p + 1 : ℕ) : ℝ) ^ 6) := hm1
          _ = (768 * C_ct * B_Ym m * (1 + 2 * B_Ym m)) *
                (((d_p + 1 : ℕ) : ℝ) ^ 9 * Real.exp (-(γ_ct * ((d_p / 2 : ℕ) : ℝ)))) := by
              dsimp only [c_val]; ring
          _ ≤ (768 * C_ct * B_Ym m * (1 + 2 * B_Ym m)) *
                (C_fac9 * Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ)))) := hm2
          _ = 768 * C_ct * B_Ym m * (1 + 2 * B_Ym m) * C_fac9 *
                Real.exp (-((γ_ct / 4) * ((2 ^ (m / 2) : ℕ) : ℝ))) := by ring
      have hstep_η := (mul_le_mul_of_nonneg_left hrt_η (by positivity)).trans hcol_div
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hrt_Ψ zero_le_two) hstep_η
        (by positivity) (by positivity)).trans_eq (by dsimp only [ε_col_ct]; rw [mul_div_assoc'])
  · -- `t = 0` quartic-defect product collar bound (zero `M_spec`!)
    let z_j := x_y j
    obtain ⟨hfq_c, hfq_loc, hfq_sup⟩ :=
      cubeQuarticDefectField_ball1_local_and_sup_cogs F_sc L π_G hπG_cont (a_lat m) z_j
    refine ⟨fun _ ↦ c_qcol m, continuous_const, fun _ ↦ hcq_nn m,
      fun W hW τ hτ q hq ↦ ?_, ?_⟩
    · exact hct_ball Nat.one_le_two_pow le_rfl z_j hsF_cont (β_sc m)
        (cubeQuarticSupBound F_sc L (a_lat m)) (d_sc : ℝ)
        (hDq_nn m) (Nat.cast_nonneg d_sc) hlaws.2.2.2.2.2.1 hfq_c hfq_loc hfq_sup
        W hW τ hτ q hq
    · let s_pull : G_sc → ℝ := L.carrier.wilsonPlaq ∘ π_G
      let Φ₀ : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
        aff (Z_G m) (fieldMean F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
          (plaqCubeCellField s_pull)) (plaqCubeCellField s_pull)
      let φ_sc := faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m) (cube4 N_m)
      let Spec0_j : (Link4D (cube4 N_m) → G_sc) → ℝ := fun U ↦
        ∏ i ∈ Finset.univ.erase j, (if i.1 < j.1 then Φ₀ (x_y i) U else φ_sc (x_y i) U)
      have hSpec0_c : Continuous Spec0_j :=
        continuous_finsetProd _ fun i _ ↦ by
          split_ifs
          · exact continuous_const.mul ((continuous_plaqCubeCellField hsP_cont _).sub
              continuous_const)
          · exact continuous_const.mul ((continuous_plaqCubeCellField hsF_cont _).sub
              continuous_const)
      have hsP_le1 : ∀ v : G_sc, |s_pull v| ≤ s_pull 1 := fun v ↦ by
        dsimp only [s_pull, Function.comp_apply]; rw [map_one]
        exact abs_wilsonPlaq_le L.carrier (π_G v)
      have hsP_1_pos : 0 < s_pull 1 := by
        dsimp only [s_pull, Function.comp_apply]; rw [map_one]
        exact wilsonPlaq_one_pos L.carrier
      have hsF_le1 : ∀ v : G_sc, |F_sc.wilsonPlaq v| ≤ F_sc.wilsonPlaq 1 := fun v ↦ by
        rw [hlaws.2.2.2.2.1]; exact hlaws.2.2.2.2.2.1 v
      have hsF_1_pos : 0 < F_sc.wilsonPlaq 1 := by
        rw [hlaws.2.2.2.2.1]; exact Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two F_sc.two_le_dim)
      have hSpec0_sup : ∀ U, |Spec0_j U| ≤ (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) := fun U ↦ by
        dsimp only [Spec0_j]
        rw [Finset.abs_prod]
        have hcard_er : (Finset.univ.erase j).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        calc (∏ i ∈ Finset.univ.erase j,
              |if i.1 < j.1 then Φ₀ (x_y i) U else φ_sc (x_y i) U|)
            ≤ ∏ _i ∈ Finset.univ.erase j, (2 * max |Z_G m| |Z_sc m|) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
              split_ifs
              · exact (abs_aff_plaqCubeCellField_le_two_abs_cogs hsF_cont hsP_cont
                  hsP_le1 hsP_1_pos (Z_G m) (β_sc m) (x_y i) U).trans
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
              · exact (abs_aff_plaqCubeCellField_le_two_abs_cogs hsF_cont hsF_cont
                  hsF_le1 hsF_1_pos (Z_sc m) (β_sc m) (x_y i) U).trans
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
          _ = (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) := by
              rw [Finset.prod_const, hcard_er]
      have hrt_sp : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
            (fun U ↦ (Spec0_j U -
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m) Spec0_j) ^ 2)) ≤
          (2 * max |Z_G m| |Z_sc m|) ^ (n - 1) :=
        ymExpect4D_sqrt_var_le_of_sup_cogs hsF_cont (β_sc m) hSpec0_c
          (pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _) hSpec0_sup
      have hG_m : MeasurableSet
          (shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (2 ^ (m / 2) + 2) z_j) :=
        ((shiftedSpanningCutSet_exterior_and_bridgeII_duhamel_collar_split F_sc ε₀).1 _ z_j).2.1
      have hle_c2 := ymExpect4D_indicator_const_sq_le_cogs hsF_cont (β_sc m) hG_m (c_qcol m)
      have hrt_η : Real.sqrt (ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 N_m)
            ((shiftedSpanningCutSetGoodEvent4D F_sc ε₀ N_m (2 ^ (m / 2) + 2) z_j).indicator
              fun _ ↦ (c_qcol m) ^ 2)) ≤ c_qcol m :=
        (Real.sqrt_le_sqrt hle_c2).trans_eq (Real.sqrt_sq (hcq_nn m))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrt_sp zero_le_two)
        (mul_le_mul_of_nonneg_left hrt_η (by positivity))
        (by positivity)
        (mul_nonneg zero_le_two
          (pow_nonneg (mul_nonneg zero_le_two (le_max_of_le_left (abs_nonneg _))) _))

/-- Composes `growingNearRadiusCollar_of_combesThomas` (`COGS2d`) with
    `hlayer3A_transfer_of_growingNearRadiusCollar` (`COGS2c-2`) to discharge `J2`'s exact
    `hlayer3A_transfer` from `CombesThomasGoodEventCollarHyp` (`0` `M_L2_1`, `0` `M_L2`,
    `0` `M_spec`). -/
theorem hlayer3A_transfer_of_combesThomasGoodEventCollar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hct : CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
          hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq
              (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc
                (killingAmplitudeRatio F_sc L *
                  canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m :=
  hlayer3A_transfer_of_growingNearRadiusCollar F_sc L π_G π hπG_cont hπG_surj hπG_cent
      hπG_haar
    hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ
    (growingNearRadiusCollar_of_combesThomas F_sc L π_G π hπG_cont hπG_cent hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin hℓ hct)
    hβc hδ_lo hδ_zero K hK_top hcold_sc

/-!
## Section 3 (`COGS3`): Separated-Shell & Sheet-Tamed `Spin(4k)` Bridge and All-20-Family Layer-3A
Master Weld
-/

/-- **Separated-Shell Sheet-Tamed `Spin(4k)` Collar Hypothesis (`SeparatedShellSpin4kCollarHyp`):**
    Routes `Spin(4k)` (`2 ≤ k`) Dirac `S_+ ⊕ S_-` → chiral `S_+` transfer along
    `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k` under
    `SeparatedShellCollarBridgeIIHyp` — retiring `plaqQuarticDefectVar`, the `t ∈ [0, 1]`
    bad-event
    tail, and all `n = 1` / `M_L2` / `M_spec` premises! -/
def SeparatedShellSpin4kCollarHyp (k : ℕ) (hk : 2 ≤ k) (ℓ_conf : ℝ) : Prop :=
  SeparatedShellCollarBridgeIIHyp (spin4kDiracFaithfulCarrier k hk)
    (semiSpin4kIsCompactConnectedSimpleLieGroup k hk)
    (semiSpin4kCover k) (semiSpin4kCarrierHom k hk)
    (continuous_semiSpin4kCover k)
    (semiSpin4kCarrierHom_props k hk).1
    (semiSpin4kCarrierHom_props k hk).2.1
    (semiSpin4kCover_ker_finite hk)
    (semiSpin4kCarrierHom_props k hk).2.2.1
    ℓ_conf

/-- **`COGS3a` (`hlayer3A_transfer_of_separatedShellSpin4k`):**
    Discharges both global `r_UV = ∞` (`∀ δ > 0`) Bridge-II correlator transfer and `J2`'s
    exact
    `hlayer3A_transfer` on `Spin4kGroup k` (`2 ≤ k`) from `SeparatedShellSpin4kCollarHyp` — with
    **zero `plaqQuarticDefectVar`**, **zero `t ∈ [0, 1]` bad-event tail**, and **zero `n = 1` /
    `M_L2` / `M_spec` premises**! -/
theorem hlayer3A_transfer_of_separatedShellSpin4k
    (k : ℕ) (hk : 2 ≤ k) {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hsep : SeparatedShellSpin4kCollarHyp k hk ℓ_conf) :
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
          (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) *
            twoLoopBetaSchedule (Spin4kGroup k)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
            identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
              (twoLoopBetaSchedule (Spin4kGroup k)
                (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                (canonicalCubeScale
                  (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m))) n y -
            siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                    (twoLoopSpacing ℓ_conf M₁) m)
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk))
                (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
    (∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ},
      2 * oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
      ∀ {δβ : ℕ → ℝ},
      (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
          (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) *
            twoLoopBetaSchedule (Spin4kGroup k)
              (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
            identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
              (spin4kIsCompactConnectedSimpleLieGroup k hk))
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                  (canonicalCubeScale
                    (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                  twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                  identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk))
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                  (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                      (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) := by
  have hinv := spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq k hk
  obtain ⟨_, hfaith_ss, hcent, _, hhaar, _, hkr, hsl, hsch, hrK, hamp, hsh, hcorr⟩ := hinv
  let F_dir := spin4kDiracFaithfulCarrier k hk
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup k hk
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup k hk
  let hp_ss := semiSpin4kCarrierHom_props k hk
  have hmain : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k) L_sp ≤
          δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
          (killingCouplingRatio F_dir L_sp *
            twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
            identityHasenfratzShift F_dir L_sp)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                4) →
            |siteCorr L_sp.carrier.wilsonPlaq
                (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L_sp.carrier
                  (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
                  (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y -
              siteCorr F_dir.wilsonPlaq
                (killingCouplingRatio F_dir L_sp *
                  twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                  identityHasenfratzShift F_dir L_sp)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_dir
                  (killingAmplitudeRatio F_dir L_sp *
                    canonicalCubeScale F_dir.c_R (twoLoopSpacing ℓ_conf M₁) m)
                  (killingCouplingRatio F_dir L_sp *
                    twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m +
                    identityHasenfratzShift F_dir L_sp)
                  (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m := by
    intro M₁ _ β_cross hβc δβ hδ_lo hδ_zero K hK_top hcold
    have hβc_ss : 2 * oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ β_cross := by rwa [hsl]
    have hδ_ss : ∀ m : ℕ, -oneLoopBetaSlope4D (SemiSpin4kGroup k) L_ss ≤ δβ m :=
      fun m ↦ by rw [hsl]; exact hδ_lo m
    have hcold_ss : ∀ m : ℕ,
        swapDefect4D (Spin4kGroup k) F_dir.wilsonPlaq
          (killingCouplingRatio F_dir L_ss *
            twoLoopBetaSchedule (SemiSpin4kGroup k) L_ss β_cross δβ m +
            hasenfratzOneLoopShift F_dir L_ss (semiSpin4kCarrierHom k hk)
              hp_ss.1 hp_ss.2.1 hp_ss.2.2.1)
          (dyadicConfBase M₁ m) ≤ 1 / 80 := fun m ↦ by
      rw [hrK, hsch, hsh]; exact hcold m
    obtain ⟨r_UV, hr_pos, htr_ss⟩ := hlayer3A_transfer_of_separatedShellCollar F_dir L_ss
      (semiSpin4kCover k) (semiSpin4kCarrierHom k hk)
      (continuous_semiSpin4kCover k) (surjective_semiSpin4kCover k) hcent hhaar
      hp_ss.1 hp_ss.2.1 (semiSpin4kCover_ker_finite hk) hp_ss.2.2.1 hp_ss.2.2.2
      hfaith_ss hℓ hsep hβc_ss hδ_ss hδ_zero K hK_top hcold_ss
    refine ⟨r_UV, hr_pos, fun {n} hn {δ} hδ hδr ↦ ?_⟩
    obtain ⟨ε_seq, hε0, hev⟩ := htr_ss hn hδ hδr
    refine ⟨ε_seq, hε0, ?_⟩
    filter_upwards [hev] with m hm y hy_sh hy_bl
    have : NeZero (twoLoopTorusSide M₁ K m) :=
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    have hc_eq := hcorr (twoLoopBetaSchedule (Spin4kGroup k) L_sp β_cross δβ m)
      (canonicalCubeScale (killingRatio L_sp) (twoLoopSpacing ℓ_conf M₁) m)
      (twoLoopTorusSide M₁ K m) (twoLoopSpacing ℓ_conf M₁ m) n y
    dsimp only [L_ss, L_sp, F_dir, hp_ss] at hm hc_eq ⊢
    rw [hc_eq]
    simpa only [hkr, hsch, hrK, hamp, hsh] using hm y hy_sh hy_bl
  refine ⟨fun {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ⦃n⦄ hn {δ}
      hδ ↦ ?_,
    hmain⟩
  have : NeZero M₁ := iM₁
  obtain ⟨r_UV, hr_pos, h3A⟩ := hmain (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold
  by_cases hle : δ ≤ r_UV
  · exact h3A hn hδ hle
  · have hlt : r_UV < δ := lt_of_not_ge hle
    obtain ⟨ε_seq, hε0, hev⟩ := h3A hn hr_pos le_rfl
    refine ⟨ε_seq, hε0, ?_⟩
    filter_upwards [hev] with m hm y hy_sh hy_bl
    have hy_r : y ∈ offDiagShell4D n r_UV := fun i j hij ↦
      (pow_le_pow_left₀ hr_pos.le hlt.le 2).trans (hy_sh i j hij)
    exact hm y hy_r hy_bl

/-- Welds `SeparatedShellCollarBridgeIIHyp` directly into `CC4a`
    (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem centralCover_clusterFree_clayComplete4D_of_separatedShellCollar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 /
                80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hsep : SeparatedShellCollarBridgeIIHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG
        := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree L_sc F_sc L π_G hπG_ker_fin
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_separatedShellCollar F_sc L π_G π hπG_cont hπG_surj hπG_cent
          hπG_haar
        hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hsep
        hβc hδ_lo hδ_zero K hK_top hcold)
    hlayer3B_cf

/-- Welds `CombesThomasGoodEventCollarHyp` (`0` `M_L2_1`, `0` `M_L2`, `0` `M_spec`) directly into
    `CC4a` (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`) at explicit
    `Δβ_1loop = hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin`. -/
theorem centralCover_clusterFree_clayComplete4D_of_combesThomasGoodEventCollar
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (π : G_sc →* carrierRange L)
    (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    (hfaith_G : Function.Injective L.carrier.rep.ρ)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 /
                80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (hct : CombesThomasGoodEventCollarHyp F_sc L π_G π hπG_cont hπ_cont hπ_surj
      hπG_ker_fin hπ_ker_fin ℓ_conf)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG
        := hπG_ker_fin.fintype)
      L_sc F_sc π_G L ℓ_conf (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree L_sc F_sc L π_G hπG_ker_fin
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span
    (hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin)
    (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold ↦
      hlayer3A_transfer_of_combesThomasGoodEventCollar F_sc L π_G π hπG_cont hπG_surj hπG_cent
        hπG_haar hπ_cont hπ_surj hπG_ker_fin hπ_ker_fin hcompat hfaith_G hℓ hct
        hβc hδ_lo hδ_zero K hK_top hcold)
    hlayer3B_cf

/-- **`COGS3b` (`all20_separatedShell_and_combesThomas_layer3A_master_weld`):**
    Complete `9 + 1 + 10 = 20` Layer-3A synthesis across **all `20`** constructors
    `F : CompactSimpleGaugeFamily` with **zero** `plaqQuarticDefectVar`, **zero** `t ∈ [0, 1]`
    bad-event tails, and **zero** `M_L2_1` / `M_L2` / `M_spec` premises:
    1. **All `9` cyclic-center simply-connected families (`isCyclicSCTag20 F.tag = true`):**
       Unconditional (`0` open Layer-3A hypotheses) `J2.hlayer3A_transfer` at `Δβ_1loop = 0`;
    2. **`Spin(4k)` (`F = .spinDeven k hk`, `2 ≤ k`):**
       Routed via `semiSpin4kCover k : Spin4kGroup k →* SemiSpin4kGroup k` (`COGS1` + `COGS3a`),
       `SeparatedShellSpin4kCollarHyp k hk ℓ_conf` implies both `r_UV = ∞` (`∀ δ > 0`)
       Bridge-II
       correlator transfer and `J2.hlayer3A_transfer`;
    3. **All `10` non-simply-connected quotient families (`2 ≤ F.pi1Order`):**
       `¬ SimplyConnectedSpace G_F`, `Function.Injective L_F.carrier.rep.ρ`, `∃ z : π_G.ker, z
       ≠ 1`,
       unconditional `COGS2b.2` `(cogsNearRadius m)^6 * √(ε_diffVar m) → 0`, and both
       `SeparatedShellCollarBridgeIIHyp → J2.hlayer3A_transfer` and
       `CombesThomasGoodEventCollarHyp → J2.hlayer3A_transfer`. -/
theorem all20_separatedShell_and_combesThomas_layer3A_master_weld (F : CompactSimpleGaugeFamily) :
    (isCyclicSCTag20 F.tag = true ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (hfaith : Function.Injective L_F.carrier.rep.ρ),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        killingAmplitudeRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 1 ∧
        identityHasenfratzShift (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F = 0 ∧
        (∀ (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
          ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D G_F (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
              (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                    4) →
                |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField L_F.carrier
                      (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y -
                  siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).wilsonPlaq
                    (killingCouplingRatio (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                      twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith)
                      (killingAmplitudeRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio
                          (FaithfulGaugeCarrier.ofSimpleLieGroup L_F hfaith) L_F *
                        twoLoopBetaSchedule G_F L_F β_cross δβ m + 0)
                      (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), F = .spinDeven k hk ∧
      killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
        (spin4kIsCompactConnectedSimpleLieGroup k hk) = 1 / 2 ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        SeparatedShellSpin4kCollarHyp k hk ℓ_conf →
        (∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ},
          2 * oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                  4) →
              |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                  (twoLoopBetaSchedule (Spin4kGroup k)
                    (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                    (canonicalCubeScale
                      (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (twoLoopSpacing ℓ_conf M₁) m)
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m))) n y -
                siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                  (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                    twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                    identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk))
                  (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                    (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                        (twoLoopSpacing ℓ_conf M₁) m)
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m) ∧
        ∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ},
          2 * oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (Spin4kGroup k)
            (spin4kIsCompactConnectedSimpleLieGroup k hk) ≤ δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
          (∀ m : ℕ,
            swapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
              (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                twoLoopBetaSchedule (Spin4kGroup k)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                  (spin4kIsCompactConnectedSimpleLieGroup k hk))
              (dyadicConfBase M₁ m) ≤ 1 / 80) →
          ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
            ∀ {n : ℕ}, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
              ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
              ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m /
                    4) →
                |siteCorr (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier.wilsonPlaq
                    (twoLoopBetaSchedule (Spin4kGroup k)
                      (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (rescaledCubeField (spin4kIsCompactConnectedSimpleLieGroup k hk).carrier
                      (canonicalCubeScale
                        (killingRatio (spin4kIsCompactConnectedSimpleLieGroup k hk))
                        (twoLoopSpacing ℓ_conf M₁) m)
                      (twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m))) n y -
                  siteCorr (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
                    (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                      twoLoopBetaSchedule (Spin4kGroup k)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                      identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                        (spin4kIsCompactConnectedSimpleLieGroup k hk))
                    (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                    (faithfulRescaledCubeField (spin4kDiracFaithfulCarrier k hk)
                      (killingAmplitudeRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        canonicalCubeScale (spin4kDiracFaithfulCarrier k hk).c_R
                          (twoLoopSpacing ℓ_conf M₁) m)
                      (killingCouplingRatio (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) *
                        twoLoopBetaSchedule (Spin4kGroup k)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk) β_cross δβ m +
                        identityHasenfratzShift (spin4kDiracFaithfulCarrier k hk)
                          (spin4kIsCompactConnectedSimpleLieGroup k hk))
                      (cube4 (twoLoopTorusSide M₁ K m))) n y| ≤ ε_seq m)) ∨
    (2 ≤ F.pi1Order ∧
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc)
        (_ : IsTopologicalGroup G_sc) (_ : CompactSpace G_sc) (_ : T2Space G_sc)
        (_ : SecondCountableTopology G_sc) (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (_ : SimplyConnectedSpace G_sc)
        (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F)
        (hπG_cont : Continuous π_G) (_hπG_surj : Function.Surjective π_G)
        (_hπG_cent : π_G.ker ≤ Subgroup.center G_sc)
        (_hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G_F)
        (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
        (hπG_fin : (π_G.ker : Set G_sc).Finite)
        (hπ_fin : (π.ker : Set G_sc).Finite)
        (_hcompat : ∀ u : G_sc, π u = carrierOnto L_F (π_G u)),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        ¬ SimplyConnectedSpace G_F ∧
        Function.Injective L_F.carrier.rep.ρ ∧
        (∃ z : π_G.ker, z ≠ 1) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (_K : ℕ → ℕ),
              ∃ ε_diffVar : ℕ → ℝ,
                (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
                Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 * Real.sqrt (ε_diffVar m))
                  atTop (𝓝 0)) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          SeparatedShellCollarBridgeIIHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj
            hπG_fin hπ_fin ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
                      twoLoopSpacing ℓ_conf M₁ m / 4) →
                  |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L_F.carrier
                        (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L_F *
                          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L_F *
                            twoLoopBetaSchedule G_F L_F β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
        (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
          CombesThomasGoodEventCollarHyp F_sc L_F π_G π hπG_cont hπ_cont hπ_surj
            hπG_fin hπ_fin ℓ_conf →
          ∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G_F L_F ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G_F L_F ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                  hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) *
                      twoLoopSpacing ℓ_conf M₁ m / 4) →
                  |siteCorr L_F.carrier.wilsonPlaq (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L_F.carrier
                        (canonicalCubeScale (killingRatio L_F) (twoLoopSpacing ℓ_conf M₁) m)
                        (twoLoopBetaSchedule G_F L_F β_cross δβ m)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq
                      (killingCouplingRatio F_sc L_F * twoLoopBetaSchedule G_F L_F β_cross δβ m +
                        hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                      (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc
                        (killingAmplitudeRatio F_sc L_F *
                          canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m)
                        (killingCouplingRatio F_sc L_F *
                            twoLoopBetaSchedule G_F L_F β_cross δβ m +
                          hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)) := by
  rcases all20_collarOnly_layer3A_master_weld F with hcyc | ⟨k, hk, rfl, hrK, _⟩ | ⟨hquot,
      hq_ex⟩
  · exact Or.inl hcyc
  · exact Or.inr (Or.inl ⟨k, hk, rfl, hrK,
      fun {_ℓ_c} hℓ hsep ↦ hlayer3A_transfer_of_separatedShellSpin4k k hk hℓ hsep⟩)
  · refine Or.inr (Or.inr ⟨hquot, ?_⟩)
    obtain ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hq, hnot_sc, hfaith_F, _, _⟩ := hq_ex
    let _ := iG1; let _ := iG2; let _ := iG3; let _ := iG4
    let _ := iG5; let _ := iG6; let _ := iG7; let _ := iG8
    obtain ⟨G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, π_G,
      _, hπG_cont, hπG_surj, hπG_cent, hπG_fin, hπG_haar⟩ :=
      @exists_simplyConnected_universalCover_onto_group G_F iG1 iG2 iG3 iG4 iG5 iG6 iG7 iG8 L_F
    let _ := iS1; let _ := iS2; let _ := iS3; let _ := iS4
    let _ := iS5; let _ := iS6; let _ := iS7; let _ := iS8; let _ := iS9
    obtain ⟨d_sc, ⟨F_sc⟩⟩ := exists_faithfulGaugeCarrier_of_simple G_sc L_sc
    let π : G_sc →* carrierRange L_F := (carrierOnto L_F).comp π_G
    have hπ_cont : Continuous π := (carrierOntoCont L_F).comp hπG_cont
    have hπ_surj : Function.Surjective π := (carrierOntoSurj L_F).comp hπG_surj
    have hπ_cent : π.ker ≤ Subgroup.center G_sc := by
      have hcl : IsClosed (π.ker : Set G_sc) := isClosed_eq hπ_cont continuous_const
      rcases L_sc.hClosedNormal_dichotomy π.ker (MonoidHom.normal_ker π) hcl with htop | hle
      · exfalso
        refine (carrierRangeGaugeCarrier L_F).not_mul_comm fun a b ↦ ?_
        obtain ⟨ua, rfl⟩ := hπ_surj a; obtain ⟨ub, rfl⟩ := hπ_surj b
        have ha1 : π ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
        have hb1 : π ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
        rw [ha1, hb1]
      · exact hle
    have hπ_fin : (π.ker : Set G_sc).Finite := L_sc.hCenter_finite.subset hπ_cent
    let _ : Fintype π_G.ker := hπG_fin.fintype
    have hex_z : ∃ z : π_G.ker, z ≠ 1 :=
      (nontrivial_centralCover_ker_of_not_simplyConnected.{0, 0, 0} hnot_sc π_G hπG_cont
        hπG_surj).1
    refine ⟨G_F, iG1, iG2, iG3, iG4, iG5, iG6, iG7, iG8, L_F,
      G_sc, iS1, iS2, iS3, iS4, iS5, iS6, iS7, iS8, iS9, L_sc, d_sc, F_sc,
      π_G, π, hπG_cont, hπG_surj, hπG_cent, hπG_haar, hπ_cont, hπ_surj,
      hπG_fin, hπ_fin, (fun _ ↦ rfl),
      hq, hnot_sc, hfaith_F, hex_z,
      fun {_ℓ_conf} hℓ {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K ↦ ?_,
      fun {_ℓ_conf} hℓ hsep {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold
          ↦ ?_,
      fun {_ℓ_conf} hℓ hct {M₁} iM₁ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold
          ↦ ?_⟩
    · have : NeZero M₁ := iM₁
      obtain ⟨ε_dv, hnn, _, _, hrt6, _⟩ :=
        (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero F_sc L_F π_G hπG_cont
          hπG_surj hπG_cent hπG_fin π hπ_cont hπ_surj hπ_fin (fun _ ↦ rfl) hfaith_F
          (hasenfratzOneLoopShift F_sc L_F π hπ_cont hπ_surj hπ_fin)).2
          hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K
      exact ⟨ε_dv, hnn, hrt6⟩
    · have : NeZero M₁ := iM₁
      exact hlayer3A_transfer_of_separatedShellCollar F_sc L_F π_G π hπG_cont hπG_surj hπG_cent
        hπG_haar hπ_cont hπ_surj hπG_fin hπ_fin (fun _ ↦ rfl) hfaith_F hℓ hsep
        (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold
    · have : NeZero M₁ := iM₁
      exact hlayer3A_transfer_of_combesThomasGoodEventCollar F_sc L_F π_G π hπG_cont hπG_surj
        hπG_cent hπG_haar hπ_cont hπ_surj hπG_fin hπ_fin (fun _ ↦ rfl) hfaith_F hℓ hct
        (M₁ := M₁) hβc hδ_lo hδ_zero K hK_top hcold

/-!
## Section 4 (`COGS4`): Concrete `Spin(8) → SemiSpin(8)`, `SU(2) → SO(3)`, `SU(3)`, and
`E₆^{ad}`
Instantiations
-/

/-- **`COGS4a` (`spin8_semiSpin8_sheetTamed_and_separatedShell_weld`):**
    Concrete `Spin(8) → SemiSpin(8)` (`k = 2`) instantiation of `COGS1`–`COGS3`:
    1. `SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))`,
       `killingCouplingRatio = 1 / 2`, `killingAmplitudeRatio = 1 / 2`,
       `hasenfratzOneLoopShift = identityHasenfratzShift`, and `Nat.card (semiSpin4kCover 2).ker =
       2`;
    2. **Strict `sheetTamedCoverPlaq` peak vs untamed `z_-` degeneracy:** exhibits `z_minus :
       Spin4kGroup 2` with `z_minus ≠ 1` and `semiSpin4kCover 2 z_minus = 1` on which untamed
       chiral `S_+` is blind (`wilsonPlaq z_minus = wilsonPlaq 1`) whereas `sheetTamedCoverPlaq`
       along `semiSpin4kCover 2` satisfies the **strict peak** `sheetTamedCoverPlaq ... z_minus <
       sheetTamedCoverPlaq ... 1` for all `0 < β_G` and `0 < α`;
    3. Unconditional `COGS2b.2` `(cogsNearRadius m)^6 * √(ε_diffVar m) → 0` along
       `semiSpin4kCover
       2`;
    4. `SeparatedShellSpin4kCollarHyp 2 le_rfl ℓ_conf` (**zero `plaqQuarticDefectVar`, zero `t ∈
       [0, 1]` bad-event tail, zero `M_L2_1` / `M_L2` / `M_spec` premises**) implies `r_UV = ∞`
       correlator transfer and welds into `GroundedYangMills4D (Spin4kGroup 2)` &
       `ClayCompleteYangMills4D (Spin4kGroup 2)`. -/
theorem spin8_semiSpin8_sheetTamed_and_separatedShell_weld :
    SimplyConnectedSpace (UnivCover (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
    killingCouplingRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    killingAmplitudeRatio (spin4kDiracFaithfulCarrier 2 le_rfl)
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) = 1 / 2 ∧
    hasenfratzOneLoopShift (spin4kDiracFaithfulCarrier 2 le_rfl)
      (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
      (semiSpin4kCarrierHom 2 le_rfl)
      (semiSpin4kCarrierHom_props 2 le_rfl).1
      (semiSpin4kCarrierHom_props 2 le_rfl).2.1
      (semiSpin4kCarrierHom_props 2 le_rfl).2.2.1 =
      identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ∧
    Nat.card (semiSpin4kCover 2).ker = 2 ∧
    (∃ z_minus : Spin4kGroup 2, z_minus ≠ 1 ∧ semiSpin4kCover 2 z_minus = 1 ∧
      (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq z_minus =
        (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq 1 ∧
      ∀ {β_G α : ℝ}, 0 < β_G → 0 < α →
        @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
          (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
          (semiSpin4kCover_ker_finite le_rfl).fintype
          (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
          β_G α z_minus <
        @sheetTamedCoverPlaq (Spin4kGroup 2) (SemiSpin4kGroup 2) _ _ _ 16
          (spin4kDiracFaithfulCarrier 2 le_rfl) (semiSpin4kCover 2)
          (semiSpin4kCover_ker_finite le_rfl).fintype
          (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl).carrier.wilsonPlaq
          β_G α 1) ∧
    (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ},
        2 * oneLoopBetaSlope4D (SemiSpin4kGroup 2)
          (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ β_cross →
        ∀ {δβ : ℕ → ℝ},
        (∀ m : ℕ, -oneLoopBetaSlope4D (SemiSpin4kGroup 2)
          (semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (_K : ℕ → ℕ) (_Δβ : ℝ),
          ∃ ε_diffVar : ℕ → ℝ,
            (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
            Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 * Real.sqrt (ε_diffVar m))
              atTop (𝓝 0)) ∧
    (∀ [SimplyConnectedSpace (Spin4kGroup 2)] {ℓ_conf : ℝ}, 0 < ℓ_conf →
      ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
        2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₀ →
        ∀ {δβ_sc : ℕ → ℝ},
        (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ δβ_sc m) →
        Tendsto δβ_sc atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
            (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₀ δβ_sc m)
            (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope (spin4kDiracFaithfulCarrier 2 le_rfl) ≤
                δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D (Spin4kGroup 2) (spin4kDiracFaithfulCarrier 2 le_rfl).wilsonPlaq
                (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁
                    δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
              (spin4kDiracFaithfulCarrier 2 le_rfl) ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule (spin4kDiracFaithfulCarrier 2 le_rfl) β_sc₁
                  δβ_sc₁)) →
        SeparatedShellSpin4kCollarHyp 2 le_rfl ℓ_conf →
        Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
          (iFinKerG := (identityKerFin (Spin4kGroup 2)).fintype)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)
          (spin4kDiracFaithfulCarrier 2 le_rfl)
          (MonoidHom.id (Spin4kGroup 2))
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl) ℓ_conf
          (identityHasenfratzShift (spin4kDiracFaithfulCarrier 2 le_rfl)
            (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) →
        Nonempty (GroundedYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl)) ∧
        Nonempty (ClayCompleteYangMills4D (Spin4kGroup 2)
          (spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl))) := by
  have hinv := spin4k_to_semiSpin4k_exact_invariants_and_siteCorr_eq 2 le_rfl
  have hsp := spin4k_pureRepChangeBridgeII_and_layer3A_transfer 2 le_rfl
  let F₈ := spin4kDiracFaithfulCarrier 2 le_rfl
  let L_sp := spin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
  let L_ss := semiSpin4kIsCompactConnectedSimpleLieGroup 2 le_rfl
  let π₈ := semiSpin4kCover 2
  let _ : Fintype π₈.ker := (semiSpin4kCover_ker_finite le_rfl).fintype
  have hp₈ := semiSpin4kCarrierHom_props 2 le_rfl
  refine ⟨inferInstance, hsp.1, hsp.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.1, ?_, ?_,
      ?_⟩
  · have hcard_f : Fintype.card π₈.ker = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hinv.2.2.2.1
    have h1_lt : 1 < Fintype.card π₈.ker := by omega
    have : Nontrivial π₈.ker := Fintype.one_lt_card_iff_nontrivial.mp h1_lt
    obtain ⟨z₀, hz₀_ne⟩ := exists_ne (1 : π₈.ker)
    have hz_val_ne : (z₀.1 : Spin4kGroup 2) ≠ 1 := fun h ↦ hz₀_ne (Subtype.ext h)
    have hz_ker : π₈ z₀.1 = 1 := z₀.2
    have hw_blind : L_sp.carrier.wilsonPlaq z₀.1 = L_sp.carrier.wilsonPlaq 1 := by
      rw [← (hinv.2.2.2.2.2.1 z₀.1).2, ← (hinv.2.2.2.2.2.1 1).2, hz_ker, map_one]
    refine ⟨z₀.1, hz_val_ne, hz_ker, hw_blind, fun {β_G α} hβG hα ↦ ?_⟩
    have hlaws := faithful_wilsonPlaq_laws F₈
    have hF_lt : F₈.wilsonPlaq z₀.1 < F₈.wilsonPlaq 1 := by
      have hle : F₈.wilsonPlaq z₀.1 ≤ F₈.wilsonPlaq 1 := by
        rw [hlaws.2.2.2.2.1]; exact le_of_abs_le (hlaws.2.2.2.2.2.1 z₀.1)
      refine lt_of_le_of_ne hle fun heq ↦ hz_val_ne ?_
      rw [hlaws.2.2.2.2.1] at heq
      exact (hlaws.2.2.2.2.2.2.2 z₀.1).mp heq
    have hden_eq : (∑ w : π₈.ker, Real.exp (α * F₈.wilsonPlaq (w.1⁻¹ * z₀.1))) =
        ∑ w : π₈.ker, Real.exp (α * F₈.wilsonPlaq (w.1⁻¹ * 1)) := by
      refine Fintype.sum_equiv (Equiv.mulLeft z₀⁻¹) _ _ fun w ↦ ?_
      have hsub : ((Equiv.mulLeft z₀⁻¹ w).1 : Spin4kGroup 2) = z₀.1⁻¹ * w.1 := rfl
      have hgrp : w.1⁻¹ * z₀.1 = (z₀.1⁻¹ * w.1)⁻¹ * 1 := by group
      change Real.exp (α * F₈.wilsonPlaq (w.1⁻¹ * z₀.1)) =
        Real.exp (α * F₈.wilsonPlaq (((Equiv.mulLeft z₀⁻¹ w).1)⁻¹ * 1))
      rw [hsub, hgrp]
    have hden_pos : 0 < ∑ w : π₈.ker, Real.exp (α * F₈.wilsonPlaq (w.1⁻¹ * 1)) :=
      Finset.sum_pos (fun w _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hnum_lt : Real.exp (α * F₈.wilsonPlaq z₀.1) < Real.exp (α * F₈.wilsonPlaq 1) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hF_lt hα)
    have hsw_z_pos : 0 < sheetWeight F₈ π₈ α z₀.1 := by
      unfold sheetWeight; rw [hden_eq]; exact div_pos (Real.exp_pos _) hden_pos
    have hsw_lt : sheetWeight F₈ π₈ α z₀.1 < sheetWeight F₈ π₈ α 1 := by
      unfold sheetWeight; rw [hden_eq]; exact div_lt_div_of_pos_right hnum_lt hden_pos
    have hlog_lt : Real.log (sheetWeight F₈ π₈ α z₀.1) < Real.log (sheetWeight F₈ π₈ α
        1) :=
      Real.log_lt_log hsw_z_pos hsw_lt
    unfold sheetTamedCoverPlaq
    rw [hz_ker, map_one]
    have hmul_lt := mul_lt_mul_of_pos_left hlog_lt (inv_pos.mpr hβG)
    linarith
  · intro _ℓ_conf hℓ M₁ _ _β_cross hβc _δβ hδ_lo hδ_zero K Δβ
    obtain ⟨ε_dv, hnn, _, _, hrt6, _⟩ :=
      (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero F₈ L_ss π₈
        (continuous_semiSpin4kCover 2) (surjective_semiSpin4kCover 2) hinv.2.2.1
        (semiSpin4kCover_ker_finite le_rfl) (semiSpin4kCarrierHom 2 le_rfl)
        hp₈.1 hp₈.2.1 hp₈.2.2.1 hp₈.2.2.2 hinv.2.1 Δβ).2
        hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K
    exact ⟨ε_dv, hnn, hrt6⟩
  · intro _ _ℓ_conf hℓ _M₀ _ _β_sc₀ hβ_sc₀ _δβ_sc hδ_sc_lo hδ_sc_zero hcold h2A
      hsep h3B
    have hw := spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
      L_sp F₈ L_sp (MonoidHom.id (Spin4kGroup 2)) (identityKerFin (Spin4kGroup 2))
      hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A
      (identityHasenfratzShift F₈ L_sp)
      (fun {_M₁} _ {_β_cross} hβc {_δβ} hδ_lo hδ_zero K hK_top hcold_m ↦
        (hlayer3A_transfer_of_separatedShellSpin4k 2 le_rfl hℓ hsep).2
          hβc hδ_lo hδ_zero K hK_top hcold_m)
      h3B
    exact ⟨hw.1, hw.2.1⟩

/-- **`COGS4b` (`su2_so3_su3_e6Ad_separatedShell_and_actionDiffVar_checks`):**
    Concrete verifications of `COGS2`–`COGS3` + `SFLC1` across `SU(2) → SO(3)`, `SU(3)`, and
    `E₆^{ad}`:
    1. **`SU(2) → SO(3)` (`SUNGroup 2 →* SONGroup 3`):** `killingCouplingRatio = 4`,
       `killingAmplitudeRatio = 32 / 3`, `hasenfratzOneLoopShift = -5 / 8`, `SFLC1` vacuum
       `faithfulExpConfig F₂ 0 ∈ globalPlaqSmallFieldEvent F₂ 1 4`, unconditional
       `(cogsNearRadius m)^6 * √(ε_diffVar m) → 0`, and both `SeparatedShellCollarBridgeIIHyp`
       &
       `CombesThomasGoodEventCollarHyp` (`0` `M_L2_1` / `M_L2` / `M_spec`) →
       `GroundedYangMills4D (SONGroup 3)` & `ClayCompleteYangMills4D (SONGroup 3)`;
    2. **`SU(3)` (`SUNGroup 3`):** `SimplyConnectedSpace (SUNGroup 3)`, `killingCouplingRatio = 1`,
       and unconditional `COGS2b.1` `O((log β_G)^4 / β_G^2)` Duhamel variance bound on `cube4 (2 *
       n)`;
    3. **`E₆^{ad}` (`E6AdCompactGroup`):** `¬ SimplyConnectedSpace E6AdCompactGroup` and
       `Function.Injective e6AdIsCompactConnectedSimpleLieGroup.carrier.rep.ρ`. -/
theorem su2_so3_su3_e6Ad_separatedShell_and_actionDiffVar_checks :
    (killingCouplingRatio (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup = 4 ∧
      killingAmplitudeRatio (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup = 32 / 3 ∧
      hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
        so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
        sun2ToSO3Carrier_continuous_surjective_finiteKer.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
        sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 = -5 / 8 ∧
      faithfulExpConfig (sunFaithfulGaugeCarrier 2 le_rfl)
        (0 : Link4D (cube4 4) → (sunFaithfulGaugeCarrier 2 le_rfl).lieAlg) ∈
        globalPlaqSmallFieldEvent (sunFaithfulGaugeCarrier 2 le_rfl) 1 4 ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        ∀ {M₁ : ℕ} [NeZero M₁]
          {β_cross : ℝ}, 2 *
              oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤
            β_cross →
          ∀ {δβ : ℕ → ℝ},
          (∀ m : ℕ, -oneLoopBetaSlope4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup ≤
              δβ m) →
          Tendsto δβ atTop (𝓝 0) →
          ∀ (_K : ℕ → ℕ) (_Δβ : ℝ),
            ∃ ε_diffVar : ℕ → ℝ,
              (∀ m : ℕ, 0 ≤ ε_diffVar m) ∧
              Tendsto (fun m : ℕ ↦ (cogsNearRadius m : ℝ) ^ 6 * Real.sqrt (ε_diffVar m))
                atTop (𝓝 0)) ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
          2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀ →
          ∀ {δβ_sc : ℕ → ℝ},
          (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m) →
          Tendsto δβ_sc atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
              (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
              (dyadicConfBase M₀ m) ≤ 1 / 80) →
          (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
            ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
              2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₁ →
              (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤
                  δβ_sc₁ m) →
              Tendsto δβ_sc₁ atTop (𝓝 0) →
              (∀ m : ℕ,
                swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
                  (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁
                      δβ_sc₁ m)
                  (dyadicConfBase M₁ m) ≤ 1 / 80) →
              CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
                (sunFaithfulGaugeCarrier 2 le_rfl) ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁
                    δβ_sc₁)) →
          SeparatedShellCollarBridgeIIHyp (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
            sun2ToSO3Group_continuous_surjective_compat.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf →
          Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := sun2ToSO3GroupKerFin.fintype)
            (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
            (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group so3IsCompactConnectedSimpleLieGroup
            ℓ_conf
            (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
              so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
              sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) →
          Nonempty (GroundedYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) ∧
          Nonempty (ClayCompleteYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup)) ∧
      (∀ {ℓ_conf : ℝ}, 0 < ℓ_conf →
        ∀ {M₀ : ℕ} [NeZero M₀] {β_sc₀ : ℝ},
          2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₀ →
          ∀ {δβ_sc : ℕ → ℝ},
          (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ δβ_sc m) →
          Tendsto δβ_sc atTop (𝓝 0) →
          (∀ m : ℕ,
            swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
              (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₀ δβ_sc m)
              (dyadicConfBase M₀ m) ≤ 1 / 80) →
          (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
            ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
              2 * faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤ β_sc₁ →
              (∀ m : ℕ, -faithfulOneLoopSlope (sunFaithfulGaugeCarrier 2 le_rfl) ≤
                  δβ_sc₁ m) →
              Tendsto δβ_sc₁ atTop (𝓝 0) →
              (∀ m : ℕ,
                swapDefect4D (SUNGroup 2) (sunFaithfulGaugeCarrier 2 le_rfl).wilsonPlaq
                  (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁
                      δβ_sc₁ m)
                  (dyadicConfBase M₁ m) ≤ 1 / 80) →
              CoverSpanningCutSetLayer2AHyp (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
                (sunFaithfulGaugeCarrier 2 le_rfl) ℓ_conf M₁ K
                (faithfulTwoLoopBetaSchedule (sunFaithfulGaugeCarrier 2 le_rfl) β_sc₁
                    δβ_sc₁)) →
          CombesThomasGoodEventCollarHyp (sunFaithfulGaugeCarrier 2 le_rfl)
            so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group sun2ToSO3Carrier
            sun2ToSO3Group_continuous_surjective_compat.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.1
            sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
            sun2ToSO3GroupKerFin sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2 ℓ_conf →
          Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := sun2ToSO3GroupKerFin.fintype)
            (sunIsCompactConnectedSimpleLieGroup 2 le_rfl)
            (sunFaithfulGaugeCarrier 2 le_rfl) sun2ToSO3Group so3IsCompactConnectedSimpleLieGroup
            ℓ_conf
            (hasenfratzOneLoopShift (sunFaithfulGaugeCarrier 2 le_rfl)
              so3IsCompactConnectedSimpleLieGroup sun2ToSO3Carrier
              sun2ToSO3Carrier_continuous_surjective_finiteKer.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.1
              sun2ToSO3Carrier_continuous_surjective_finiteKer.2.2) →
          Nonempty (GroundedYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup) ∧
          Nonempty (ClayCompleteYangMills4D (SONGroup 3) so3IsCompactConnectedSimpleLieGroup))) ∧
    (SimplyConnectedSpace (SUNGroup 3) ∧
      killingCouplingRatio (sunFaithfulGaugeCarrier 3 (by decide))
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)) = 1 ∧
      ∃ (C_var B_min δ_0 : ℝ), 0 < C_var ∧ 2 ≤ B_min ∧ 0 < δ_0 ∧
        ∀ {M n : ℕ} [NeZero M], M = 2 * n →
          ∀ {β_G α : ℝ}, B_min ≤ β_G → 0 ≤ α →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (p : Plaquette4D (cube4 M)),
            duhamelActionExpect (linkHaar4D (SUNGroup 3) (cube4 M))
              (wilsonAction4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_G)
              (wilsonAction4D
                (@sheetTamedCoverPlaq (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                  (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                  (identityKerFin (SUNGroup 3)).fintype
                  (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G α)
                β_G)
              (fun U ↦
                (@bridgeIIPlaqActionDiff (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                    (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                    (identityKerFin (SUNGroup 3)).fintype
                    (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G α
                    β_G (plaquetteHolonomy4D U p) -
                  duhamelActionExpect (linkHaar4D (SUNGroup 3) (cube4 M))
                    (wilsonAction4D (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq β_G)
                    (wilsonAction4D
                      (@sheetTamedCoverPlaq (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                        (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                        (identityKerFin (SUNGroup 3)).fintype
                        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G
                        α) β_G)
                    (fun V ↦ @bridgeIIPlaqActionDiff (SUNGroup 3) (SUNGroup 3) _ _ _ 3
                      (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                      (identityKerFin (SUNGroup 3)).fintype
                      (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq β_G α
                      β_G (plaquetteHolonomy4D V p)) t) ^ 2) t ≤
            C_var * ((Real.log β_G) ^ 4 / β_G ^ 2 +
              Real.exp (-(α * (@centralKernelPlaqGap (SUNGroup 3) (SUNGroup 3) _ _ _ _ _ 3
                (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                (identityKerFin (SUNGroup 3)).fintype))) +
              (β_G ^ 2 + α ^ 2 + 1) *
                β_G ^ (8 * Module.finrank ℝ (sunFaithfulGaugeCarrier 3 (by decide)).lieAlg) *
                Real.exp (-((1 / 2 : ℝ) * min (β_G * δ_0)
                  (α * (@centralKernelPlaqGap (SUNGroup 3) (SUNGroup 3) _ _ _ _ _ 3
                    (sunFaithfulGaugeCarrier 3 (by decide)) (MonoidHom.id (SUNGroup 3))
                    (identityKerFin (SUNGroup 3)).fintype / 2)))))) ∧
    (¬ SimplyConnectedSpace Aperanton.ExceptionalCompactLieGroups4D.E6AdCompactGroup ∧
      Function.Injective
        Aperanton.ExceptionalCompactLieGroups4D.e6AdIsCompactConnectedSimpleLieGroup.carrier.rep.ρ)
      := by
  have hsp23 := su2_so3_collarOnly_and_clayComplete4D_weld
  have hpG := sun2ToSO3Group_continuous_surjective_compat
  have hpC := sun2ToSO3Carrier_continuous_surjective_finiteKer
  have hfaith3 : Function.Injective so3IsCompactConnectedSimpleLieGroup.carrier.rep.ρ :=
    (sonFaithfulGaugeCarrier 3 (by decide)).faithful
  have hcentG : sun2ToSO3Group.ker ≤ Subgroup.center (SUNGroup 2) := by
    let L₂ := sunIsCompactConnectedSimpleLieGroup 2 le_rfl
    have hcl : IsClosed (sun2ToSO3Group.ker : Set (SUNGroup 2)) :=
      isClosed_eq hpG.1 continuous_const
    rcases L₂.hClosedNormal_dichotomy sun2ToSO3Group.ker
      (MonoidHom.normal_ker _) hcl with htop | hle
    · exfalso
      refine so3IsCompactConnectedSimpleLieGroup.carrier.not_mul_comm fun a b ↦ ?_
      obtain ⟨ua, rfl⟩ := hpG.2.1 a; obtain ⟨ub, rfl⟩ := hpG.2.1 b
      have ha1 : sun2ToSO3Group ua = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ua)
      have hb1 : sun2ToSO3Group ub = 1 := MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top ub)
      rw [ha1, hb1]
    · exact hle
  have hhaar23 : Measure.map sun2ToSO3Group (probHaar (SUNGroup 2)) = probHaar (SONGroup 3) :=
    probHaar_map_of_continuous_surjective sun2ToSO3Group hpG.1 hpG.2.1
  let F₂ := sunFaithfulGaugeCarrier 2 le_rfl
  have hexp0 : faithfulExpConfig F₂ (0 : Link4D (cube4 4) → F₂.lieAlg) ∈
      globalPlaqSmallFieldEvent F₂ 1 4 := by
    have hsflc := (globalPlaqSmallFieldEvent_frobNorm_iff_and_action_deficit F₂ (M := 4)).2.2.1
      one_pos (faithfulExpConfig F₂ 0)
    refine hsflc.mpr fun p ↦ ?_
    have h1 : ∀ e : Link4D (cube4 4), faithfulExpConfig F₂ 0 e = 1 := fun e ↦ by
      unfold faithfulExpConfig faithfulLieExp
      let Z : F₂.lieAlg := (0 : Link4D (cube4 4) → F₂.lieAlg) e
      have hZ0 : Z.1 = 0 := by dsimp only [Z]; rw [Pi.zero_apply, Submodule.coe_zero]
      apply F₂.faithful
      change F₂.rep.ρ (F₂.hLie_exp Z.1 Z.2 1).choose = F₂.rep.ρ 1
      rw [(F₂.hLie_exp Z.1 Z.2 1).choose_spec, one_smul, hZ0,
        NormedSpace.exp_zero, F₂.rep.ρ_one]
    have hhol1 : plaquetteHolonomy4D (faithfulExpConfig F₂ 0) p = 1 := by
      unfold plaquetteHolonomy4D; simp only [h1, inv_one, mul_one]
    rw [hhol1, F₂.rep.ρ_one, sub_self, frobNorm_zero]
    exact Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨hsp23.2.1, hsp23.2.2.1, hsp23.2.2.2.1, hexp0, ?_, ?_, ?_⟩, ?_,
    ⟨exceptional_adjoint_not_simplyConnectedSpace.1,
      Aperanton.ExceptionalCompactLieGroups4D.e6AdFaithfulGaugeCarrier.faithful⟩⟩
  · intro _ℓ_conf hℓ M₁ _ _β_cross hβc _δβ hδ_lo hδ_zero K Δβ
    obtain ⟨ε_dv, hnn, _, _, hrt6, _⟩ :=
      (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero
        F₂ so3IsCompactConnectedSimpleLieGroup sun2ToSO3Group hpG.1 hpG.2.1 hcentG
        sun2ToSO3GroupKerFin sun2ToSO3Carrier hpC.1 hpC.2.1 hpC.2.2 hpG.2.2 hfaith3 Δβ).2
        hℓ (M₁ := M₁) hβc hδ_lo hδ_zero K
    exact ⟨ε_dv, hnn, hrt6⟩
  · intro _ℓ_conf hℓ _M₀ _ _β_sc₀ hβ_sc₀ _δβ_sc hδ_sc_lo hδ_sc_zero hcold h2A hsep
      h3B
    have hw := centralCover_clusterFree_clayComplete4D_of_separatedShellCollar
      (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) F₂ so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group sun2ToSO3Carrier hpG.1 hpG.2.1 hcentG hhaar23 hpC.1 hpC.2.1
      sun2ToSO3GroupKerFin hpC.2.2 hpG.2.2 hfaith3 hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A
      hsep h3B
    exact ⟨hw.1, hw.2.1⟩
  · intro _ℓ_conf hℓ _M₀ _ _β_sc₀ hβ_sc₀ _δβ_sc hδ_sc_lo hδ_sc_zero hcold h2A hct
      h3B
    have hw := centralCover_clusterFree_clayComplete4D_of_combesThomasGoodEventCollar
      (sunIsCompactConnectedSimpleLieGroup 2 le_rfl) F₂ so3IsCompactConnectedSimpleLieGroup
      sun2ToSO3Group sun2ToSO3Carrier hpG.1 hpG.2.1 hcentG hhaar23 hpC.1 hpC.2.1
      sun2ToSO3GroupKerFin hpC.2.2 hpG.2.2 hfaith3 hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold h2A
      hct h3B
    exact ⟨hw.1, hw.2.1⟩
  · let F₃ := sunFaithfulGaugeCarrier 3 (by decide)
    let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
    have hrK3 : killingCouplingRatio F₃ L₃ =
        1 := su3_spqv_quarticVar_and_badTail_unconditional.2.1
    have hid_cent : (MonoidHom.id (SUNGroup 3)).ker ≤ Subgroup.center (SUNGroup 3) := by
      rw [MonoidHom.ker_id]; exact bot_le
    obtain ⟨C_v, B_m, δ_0, hCv, hBm, hδ0, hp1⟩ :=
      (bridgeIIPlaqActionDiff_duhamel_var_evenBox_bound_and_tendsto_zero F₃ L₃
        (MonoidHom.id (SUNGroup 3)) continuous_id Function.surjective_id hid_cent
        (identityKerFin (SUNGroup 3)) (carrierOnto L₃) (carrierOntoCont L₃)
        (carrierOntoSurj L₃) (carrierOntoKerFin L₃) (fun _ ↦ rfl) F₃.faithful 0).1
    refine ⟨inferInstance, hrK3, C_v, B_m, δ_0, hCv, hBm, hδ0,
      fun {M n} _ hM {β_G α} hβG hα t ht p ↦ ?_⟩
    have hbd := hp1 hM hβG hα t ht p
    simpa only [hrK3, one_mul, add_zero] using hbd

end

end Aperanton.CollarOnlyGoodEventDuhamelAndSpin4kSheetBridge4D
