/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverClusterDischarge4D
import Aperanton.QuotientCurvedCollarAndDuhamelClosure4D

/-!
# Central-Cover Multi-Channel Cluster Discharge, Universal-Cover Four-Layer Join,
# `Spin(4k)`-Compatible Simply-Connected Bridge-I Vanishing, and Torus-Volume-Free
# Two-Bridge Reductions (`Aperanton.CentralCoverClusterAndBridgeDischarge4D`, `CC1`–`CC6`)

Upgrades the identity-cover cluster discharge `IC-C1`–`IC-C4`
(`Aperanton.IdentityCoverClusterDischarge4D`) and bridge reductions `IB1`–`IB7`
(`Aperanton.IdentityCoverLayer3BBridgeDischarge4D`) from the identity cover `MonoidHom.id G`
(`F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, `F_sc.c_R = killingRatio L`) to **every** compact
connected simple Lie group `(G, L)` across all `20` Cartan–quotient families via its simply
connected universal cover `(G_sc, L_sc, F_sc, π_G)`.

## Attribution (`W = 0`)

- Finite-product Haar pushforwards, elementary triangle / telescoping inequalities, and cellular
  relative cohomology / Duhamel calculus imported from `Aperanton.*` carry classical credit
  `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `decide +kernel`, no direct
  `Mathlib.*` import, `set_option autoImplicit false`, and zero linter suppressions.

## What this file proves

1. **`CC1` (`abs_centredShiftScale_le_abs`, `covCentredField`, `covPartnerField`,
   `covPartnerField_laws` — zero open hypotheses):**
   Generalizes `abs_centredShiftScale_le` to arbitrary signed amplitudes `Z : ℝ`
   (`|centredShiftScale s Z β N ψ σ U| ≤ 2 * |Z| * B`) and proves across **any** compact group
   `G_sc`, **any** `F_sc : FaithfulGaugeCarrier G_sc d_sc`, **any** `c_amp`, and **any**
   `G_sc`-gauge-invariant local shift-covariant continuous cover field `ψ_sc` that
   `covPartnerField` satisfies all six laws of `mc_meshContraction_twoLoop` at locality radius
   `r_max_sc m + 1` and bound `2 * (|c_amp α| * a_m⁻¹ ^ p_uv α) * B_raw α m`.
2. **`CC2` & `CC3` (`Layer3BCentralCoverClusterFreeHyp`,
   `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`, `layer3B_of_centralCover_clusterFree`,
   `layer3BAtLatticeLimit_of_centralCover_clusterFree`,
   `centralCover_clusterFree_of_identityCover_clusterFree`):**
   Eliminates the `4` clustering data (`Δ_full`, `δ_mesh`, `K_mesh`, `S_seq_full`) and `5`
   clustering conjuncts (`0 < Δ_full`, `Δ_full ≤ Δ`, `0 < δ_mesh`, `hS_seq_diff`, `hgapE_full`)
   of `Layer3BSubExpMGFWardOPEHyp` for **every** `(G, L)` and **every** central cover
   `π_G : G_sc →* G` (`Δβ_1loop : ℝ` arbitrary, including negative `hasenfratzOneLoopShift =
   -5 / 8` on `SU(2) → SO(3)`, handled via `max (β_sc m) 0` and `swapDefect4D_beta_zero`), with
   zero extra lattice-limit premises on `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`.
3. **`CC4` (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`,
   `subExpMGF_fourLayer_clayComplete4D_of_centralCover_clusterFree`,
   `allSimple_spanningCutSet_clayStatements4D_of_centralCover_clusterFree`,
   `univCover_exists_for_allSimple_and_twentyFamilies`):**
   Upgrades `J2`, `MGFW3a`, and `MGFW3b` so all `5` clustering conjuncts and `hlf` (via `J1`) are
   discharged across all `20` compact simple Lie families, and packages `UnivCover L` (`CQL1a`)
   with `every_compactSimpleGaugeFamily_realized`.
4. **`CC5` (`covPullbackTamedField`, `covPullbackTamedField_laws_and_simplyConnected_bridgeI_zero`,
   `covPullbackRawField`, `covPullbackRawField_laws`,
   `hdiff_refl_of_bridges_and_quotient_partner_asymp`):**
   - Proves `G_sc`-gauge invariance, `π_G.ker` 1-cochain invariance, and exact `(G, s_G) ↔
     (G_sc, s_G ∘ π_G)` correlator/Schwinger pullback of `covPullbackTamedField` and kinematic
     laws + compact-space sup-norm boundedness of `covPullbackRawField` (`idcRawField` pulled back
     along `π_G`) across all `FullChannelIdx4D`;
   - Proves via `not_simplyConnectedSpace_of_nontrivial_centralCover` (`AT_SC3a`) that whenever
     `[SimplyConnectedSpace G]` holds (**all `10` simply-connected families, including chiral
     `Spin(4k)` where `L.carrier` is non-faithful**), **every** central cover `π_G : G_sc →* G`
     from a compact connected simple `(G_sc, L_sc)` has `π_G.ker = ⊥` (`Function.Bijective π_G`)
     and satisfies `hbridge1_loc` identically with `ε_loc₁ = 0` and `C_mon = 0`;
   - Reduces `hdiff_refl` across every central cover to `hweib_joint` + `hbridge1_loc` +
     `hbridge2` + `hrefl_sc_asymp` + purely-quotient `hrefl_G_asymp` (which vanishes identically
     at every finite spacing on all `18` hypercube channels `0^{++} ⊕ 0^{-+} ⊕ 2^{++}`).
5. **`CC6` (`s_tamed_piG_disjoint_prod_quotient_sub_sheetTamed_le`,
   `ymExpect4D_cauchy_schwarz_and_relBox_spectator_bound`,
   `hbridge2_of_plaqDistShell_duhamelCov_and_opMatch`,
   `hlayer3A_transfer_of_qccd_twoBridge`,
   `hlayer3A_transfer_of_faithful_pullback_unconditional`):**
   - Upgrades `QSIB3a` + `MCUV2b` to `π_G` + `F_faith` across `k` disjoint relative boxes with
     `s_tamed`-measured `mcRelBoxCondProbLFPiG` (bypassing `QSIB1a`'s `≥ 1/2` `s_pull` floor and
     covering `embedAuxLoopPoly4D`), proves Cauchy–Schwarz spectator decoupling (`O(1)` `L^2`
     spectator moments in place of `O(a_m^{-4(n-1)})` sup-norms), and eliminates `M^4` factors;
   - Reduces multi-channel `hbridge2` via `QDBD3a` + `QCCD3a` (`(d + 1)^{-6}` Duhamel shells)
     with zero `M^4` torus-volume factor;
   - Welds `QCCD4a` directly into `MGFW3a` / `J2` / `CC4a`'s `hlayer3A_transfer` at
     `Δβ_1loop = hasenfratzOneLoopShift`, and proves `hlayer3A_transfer` unconditionally at
     `Δβ_1loop = 0` for every faithful pullback of `L.carrier`.

## What this file does not prove

- The four-layer master joins `CC4a`–`CC4c` remain conditional on:
  1. Cold boxes `swapDefect4D ≤ 1 / 80` along `faithfulTwoLoopBetaSchedule` on `(G_sc, F_sc)`;
  2. The spanning-cut-set Layer-2A bundle `CoverSpanningCutSetLayer2AHyp` (`hmgf`, `hmid_tendsto`,
     `hcoarse_af`, `hUrsell4_lb`);
  3. Non-trivial-kernel Bridge-I collar decay and Bridge-II single-plaquette Duhamel covariance /
     operator matching in `hlayer3A_transfer`, `hbridge1_loc`, and `hbridge2` when `F_sc` is not
     a faithful self-pullback of `L.carrier`;
  4. The remaining analytic clauses of `Layer3BCentralCoverClusterFreeHyp` (`hweib_joint`,
     `hrefl_sc_asymp`, `hrot_sc_mc`, `hward_G`, `h0mp`, `hst`, `hSpec_witnesses`, and
     `hsite_ope_sc`).
- `(UNB)` is not proved. `hoffB` is not proved. `hmgf` is not proved. No cold box at positive
  coupling is proved. The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.CentralCoverClusterAndBridgeDischarge4D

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
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.PathHomotopyUniversalCover4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.QuotientDuhamelAndTwoBridgeDischarge4D
open Aperanton.QuotientSheetInvariantAndCurvedBridge4D
open Aperanton.QuotientCurvedCollarAndDuhamelClosure4D
open Aperanton.CrossLayerLogRateAndCenteredSynthesisWeld4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.IdentityCoverLayer3ATransferAndSimplyConnectedClayJoin4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.MultiChannelLatticeChainForm4D Aperanton.MultiChannelChainWindow4D
open Aperanton.MultiChannelMeshContraction4D
open Aperanton.IdentityCoverClusterDischarge4D

noncomputable section

/-! ## Section 1 (`CC1`): General-Cover Partner Field Laws for Arbitrary Signed Amplitudes -/

/-- Signed-amplitude bound for `centredShiftScale`: for **any** `Z : ℝ` (positive, zero, or
    negative), a translation-covariant continuous field bounded by `B` at site `0` satisfies
    `|centredShiftScale s Z β N ψ σ U| ≤ 2 * |Z| * B`. -/
theorem abs_centredShiftScale_le_abs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (Z β : ℝ)
    (ψ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ σ, Continuous (ψ σ))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U)
    {B : ℝ} (hB : ∀ U : Link4D N → G, |ψ 0 U| ≤ B) (σ : Site4D N) (U : Link4D N → G) :
    |centredShiftScale s Z β N ψ σ U| ≤ 2 * |Z| * B := by
  have h1 := abs_le_of_site_zero ψ hcov hB σ U
  have h2 : |fieldMean s β N ψ| ≤ B := abs_ymExpect4D_le G hs β N (hcont 0) hB
  have h3 := (abs_sub (ψ σ U) (fieldMean s β N ψ)).trans (add_le_add h1 h2)
  unfold centredShiftScale aff
  rw [abs_mul]
  calc |Z| * |ψ σ U - fieldMean s β N ψ|
      ≤ |Z| * (B + B) := mul_le_mul_of_nonneg_left h3 (abs_nonneg Z)
    _ = 2 * |Z| * B := by ring

/-- Centred, UV-rescaled cover channel field on `(G_sc, F_sc)` with amplitude `c_amp α` and
    spacing power `(a_m)⁻¹ ^ p_uv α`. -/
def covCentredField
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (c_amp : FullChannelIdx4D → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ) :
    FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
  fun α m ↦
    have : NeZero (twoLoopTorusSide M₁ K m) :=
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m)

/-- Reflection-symmetrized partner of `covCentredField` with sign `θ_sign α`. -/
def covPartnerField
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (c_amp : FullChannelIdx4D → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ) :
    FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
  fun α m ↦
    cellRefl0SymPartner (θ_sign α) (covCentredField F_sc ℓ_conf M₁ K β_sc c_amp p_uv ψ_sc α m)

/-- **`CC1` (`covPartnerField_laws` — zero open hypotheses):**
    Across **any** compact group `G_sc` and **any** `F_sc : FaithfulGaugeCarrier G_sc d_sc`,
    whenever `ψ_sc` is continuous, `G_sc`-gauge invariant, translation covariant, and
    `r_max_sc m`-local, bounded at `0` by `B_raw α m`, `covPartnerField` satisfies all six laws
    required by `mc_meshContraction_twoLoop`: continuity, `G_sc`-gauge invariance, `cellRefl0`
    sign covariance, `shift0` covariance, `(r_max_sc m + 1)`-locality, and sup-norm bound
    `2 * (|c_amp α| * (a_m)⁻¹ ^ p_uv α) * B_raw α m`. -/
theorem covPartnerField_laws
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (K : ℕ → ℕ) (β_sc : ℕ → ℝ) (r_max_sc : ℕ → ℕ)
    (c_amp : FullChannelIdx4D → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ) (hθ : ∀ α, θ_sign α * θ_sign α = 1)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z))
    (hψ_gauge : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (gaugeTransform4D γ U) = ψ_sc α m z U)
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (α : FullChannelIdx4D) (m : ℕ) :
    let N_m := twoLoopTorusSide M₁ K m
    (∀ σ : Site4D (cube4 N_m),
      Continuous (covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ)) ∧
    (∀ (σ : Site4D (cube4 N_m)) (γ : Site4D (cube4 N_m) → G_sc)
      (U : Link4D (cube4 N_m) → G_sc),
      covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ
          (gaugeTransform4D γ U) =
        covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ U) ∧
    (∀ (σ : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m (cellRefl0 σ) U =
        θ_sign α *
          covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ
            (reflLinkConfig0 U)) ∧
    (∀ (j : ℤ) (σ : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m (shift0Site j σ) U =
        covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ (shift0Conf j U)) ∧
    (∀ (σ : Site4D (cube4 N_m)) (U V : Link4D (cube4 N_m) → G_sc),
      (∀ e : Link4D (cube4 N_m), SiteNear4D (cube4 N_m) (r_max_sc m + 1) σ e.1 → U e = V e) →
      covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ U =
        covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ V) ∧
    (∀ (σ : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      |covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m σ U| ≤
        2 * (|c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m) := by
  intro N_m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have ha_nn : 0 ≤ (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) := by
    have h := ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).le
    positivity
  have hZ_abs : |c_amp α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)| =
      |c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) := by
    rw [abs_mul, abs_of_nonneg ha_nn]
  refine ⟨fun σ ↦ ?_, fun σ γ U ↦ ?_, fun σ U ↦ ?_, fun j σ U ↦ ?_,
    fun σ U V h ↦ ?_, fun σ U ↦ ?_⟩
  · exact continuous_cellRefl0SymPartner (θ_sign α) _
      (fun y ↦ continuous_centredShiftScale _ _ _ _ (hψ_cont α m) y) σ
  · exact cellRefl0SymPartner_gauge (θ_sign α) _
      (fun y g V ↦ centredShiftScale_gauge _ _ _ _ (hψ_gauge α m) y g V) σ γ U
  · exact cellRefl0SymPartner_cellRefl0 (hθ α) _ σ U
  · exact cellRefl0SymPartner_shift0 (θ_sign α) _
      (fun j' y V ↦ centredShiftScale_shift0 _ _ _ _ (hψ_shift α m) j' y V) j σ U
  · exact cellRefl0SymPartner_local (θ_sign α) _ (r_max_sc m)
      (fun y V W hVW ↦ centredShiftScale_local _ _ _ _ (r_max_sc m) (hψ_loc α m) y V W hVW)
      σ U V h
  · refine abs_cellRefl0SymPartner_le (hθ α) _ (fun y V ↦ ?_) σ U
    have hb := abs_centredShiftScale_le_abs hs
      (c_amp α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) (β_sc m)
      (ψ_sc α m) (hψ_cont α m) (hψ_shift α m) (hψ_bdd α m) y V
    rwa [hZ_abs] at hb

/-! ## Section 2 (`CC2` & `CC3`): Central-Cover Cluster-Free Layer-3B Bundle & Discharge -/

/-- **`CC2` (`Layer3BCentralCoverClusterFreeHyp`):**
    General central-cover counterpart of `Layer3BIdentityCoverClusterFreeHyp` (`IC-C2`) for
    **any** compact connected simple `(G, L)` and **any** central cover `π_G : G_sc →* G`
    (`[Fintype π_G.ker]`): drops the `4` clustering data (`Δ_full`, `δ_mesh`, `K_mesh`,
    `S_seq_full`) and `5` clustering conjuncts (`0 < Δ_full`, `Δ_full ≤ Δ`, `0 < δ_mesh`,
    `hS_seq_diff`, `hgapE_full`) of `Layer3BSubExpMGFWardOPEHyp`, adding only kinematic
    `G_sc`-gauge invariance `hψ_gauge` on `ψ_sc`. -/
def Layer3BCentralCoverClusterFreeHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (r_max_sc : ℕ → ℕ) (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_amp c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (δ_Z : ℝ) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (secCurv : SectorIdx) (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ),
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
      fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    z_tr ≠ 0 ∧ Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d') ∧
    Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (gaugeTransform4D γ U) = ψ_sc α m z U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m 0 U| ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
            (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G_sc (cube4 M_m)) ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    0 < δ_Z ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                      (δ_Z / 2))))) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0)) ∧
    (∀ i : Fin (secDim secScalar), i = idxScalar) ∧
    basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim secPseudo), i = idxPseudo) ∧
    basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ u : Σ s : SectorIdx, Fin (secDim s), toBasis (basisChan u) = Finsupp.single u 1) ∧
    (∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α) ∧
    (∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m x U =
        ∑ u ∈ (toBasis α).support,
          toBasis α u *
            latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                (twoLoopBetaSchedule G L β_cross δβ j)
                (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U) ∧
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
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (p_uv (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0)) ∧
    (∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr (ξ₀ j) m) i₀
            (latRenormSymDivStress L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
              (fun r ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) r)
                (twoLoopBetaSchedule G L β_cross δβ r)
                (cube4 (twoLoopTorusSide M₁ K r))) P_ctr a_m m ν_dir)) G_s.1)
        atTop (𝓝 0)) ∧
    (∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
      ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
        (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D .pseudoscalar0mp) *
              a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
          v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp
                hf_0mp_bdd hf_0mp_pos).1).re) ∧
    (∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
      ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
        (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ_m := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.stress2pp 0 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
          v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
              (reflPairOffDiag R_st hR_st t_st ht_st f_st
                hf_st_bdd hf_st_pos).1).re) ∧
    (∀ (μ : ℕ → ℕ), StrictMono μ →
     ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
     ∀ (sys : MCTensorSO4System S S_mix θ_sign)
      (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        S_mix n αs (offDiagO4N n thetaMat4D F_s) =
          ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s),
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      let ms := mcGNSState W_sys hpos_sys
      (∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ_idx : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ_idx ν_idx • ch (embedTag4D (.stress2pp μ_idx ν_idx)) f) ∧
      (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
      (∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
      (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let F_r := schwartzProdOfCpt r R₀ f hR₀ hf
        let G_s := schwartzProdOfCpt s R₀ g hR₀ hg
        Tendsto (fun R_idx : ℕ ↦
          ⟪ms r αs F_r, ms (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
            (schwartzCons (canonicalSpatialCutoffSeq R_idx) G_s)⟫_ℂ)
          atTop
          (𝓝 ⟪ms r αs F_r, Complex.I • ms s βs
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))) ∧
    0 < r_base ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC a b K_ord k z‖ ≤
        ampBound a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
      (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
      0 < δ_spec → 0 < R_pkt →
      0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
      0 < ρ → 4 * ρ ≤ euclidNorm4 z →
      ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
      ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m_idx
        let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
          fun α ↦ centredShiftScale F_sc.wilsonPlaq
            (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
        let cid_m : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ∀ x : SpacetimeN (n + 2),
          x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
          x ∈ ballN (n + 2) R_pkt →
          x ∈ ballN (n + 2) ((M_m : ℝ) * a_m / 4) →
          euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
          (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
          (∀ i j : Fin n, i ≠ j →
            δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
          ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 2)
                (fun i ↦ φ_m ((Fin.cons (embedTag4D a)
                  (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i))
                x : ℝ) : ℂ) -
            (cid_m z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                  (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
              ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m (n + 1)
                  (fun i ↦ φ_m ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                    Fin (n + 1) → FullChannelIdx4D) i))
                  (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                    (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
            max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
              |ε_ope m_idx|)

/-- **`CC2-lim` (`Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`):**
    The central-cover cluster-free Layer-3B bundle under the **exact same `14` lattice-limit
    premises** as `Layer3BSubExpMGFAtLatticeLimitHyp` (`MGFW3-lim`). -/
def Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (ℓ_conf : ℝ) (Δβ_1loop : ℝ) : Prop :=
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
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + Δβ_1loop =
        β_sc m) →
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
    StrictMono ν₀ →
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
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
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ_G (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L_sc))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BCentralCoverClusterFreeHyp F_sc π_G L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`CC3a` (`layer3B_of_centralCover_clusterFree`):**
    Under one cold box at every level (`swapDefect4D ≤ 1 / 80`), `m ≤ K m`, and eventual
    non-negativity `∀ᶠ m in atTop, 0 ≤ β_sc m` (which permits negative finite-`m` values from a
    negative `Δβ_1loop` via zero-floor clamping `max (β_sc m) 0` and `swapDefect4D_beta_zero`),
    `Layer3BCentralCoverClusterFreeHyp` implies the full `Layer3BSubExpMGFWardOPEHyp` at rate
    `Real.log (20 / 17) / ℓ_conf`. -/
theorem layer3B_of_centralCover_clusterFree
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hβ_ev : ∀ᶠ m : ℕ in atTop, 0 ≤ β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hcf : Layer3BCentralCoverClusterFreeHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BSubExpMGFWardOPEHyp F_sc π_G L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_amp, c_weib, B_raw,
    ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_cont, hψ_gauge, hψ_shift, hψ_bdd, hψ_loc, hweib_joint,
    hδ_Z, hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩ := hcf
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₁
  have hθ : ∀ α, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h | h <;> rw [h] <;> norm_num
  -- Clamp `β_sc` at `0` so all levels are non-negative and cold, matching `β_sc` eventually
  let β_nn : ℕ → ℝ := fun m ↦ max (β_sc m) 0
  have hβ_nn0 : ∀ m : ℕ, 0 ≤ β_nn m := fun m ↦ le_max_right _ _
  have hcold_nn : ∀ m : ℕ,
      swapDefect4D G_sc (charPlaq G_sc F_sc.rep) (β_nn m) (dyadicConfBase M₁ m) ≤ 1 / 80 := by
    intro m
    dsimp only [β_nn]
    rcases le_total 0 (β_sc m) with hge | hle
    · rw [max_eq_left hge]
      exact hcold m
    · rw [max_eq_right hle, swapDefect4D_beta_zero]
      norm_num
  have hP := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    covPartnerField_laws F_sc hℓ M₁ K β_nn r_max_sc c_amp p_uv θ_sign hθ B_raw ψ_sc
      hψ_cont hψ_gauge hψ_shift hψ_bdd hψ_loc α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (|c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have h1 := (ha_pos m).le
    have h2 := hB_nn α m
    positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (|c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁)
      (2 * |c_amp α|) (p_uv α) (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) =
        Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
          Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc 2 * (|c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m
        = (2 * |c_amp α|) * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
            Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr1_zero : Tendsto
      (fun m : ℕ ↦ ((r_max_sc m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) := by
    have h := hr_sc_zero.add ha_zero
    rw [add_zero] at h
    refine h.congr fun m ↦ ?_
    push_cast
    ring
  have hmesh := fun (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ) ↦
    mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_nn hβ_nn0 hcold_nn
      (covPartnerField F_sc ℓ_conf M₁ K β_nn c_amp p_uv θ_sign ψ_sc)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ r_max_sc m + 1) hr1_zero (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (|c_amp α| * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m)
      hBnd0 hBndsub (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
  let S_seq_sc : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun m ↦
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
      latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G_sc F_sc.rep) (β_sc m)
        (twoLoopSpacing ℓ_conf M₁ m)
        (fun α ↦ covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m)
  let S_seq_nn : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun m ↦
      have : NeZero (twoLoopTorusSide M₁ K m) := ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
      latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G_sc F_sc.rep) (β_nn m)
        (twoLoopSpacing ℓ_conf M₁ m)
        (fun α ↦ covPartnerField F_sc ℓ_conf M₁ K β_nn c_amp p_uv θ_sign ψ_sc α m)
  have hS_eq_ev : ∀ᶠ m : ℕ in atTop, S_seq_nn m = S_seq_sc m := by
    filter_upwards [hβ_ev] with m hm
    have hβ_eq : β_nn m = β_sc m := max_eq_left hm
    have hpart_eq :
        (fun α ↦ covPartnerField F_sc ℓ_conf M₁ K β_nn c_amp p_uv θ_sign ψ_sc α m) =
        (fun α ↦ covPartnerField F_sc ℓ_conf M₁ K β_sc c_amp p_uv θ_sign ψ_sc α m) := by
      funext α
      unfold covPartnerField covCentredField
      rw [hβ_eq]
    dsimp only [S_seq_nn, S_seq_sc]
    rw [hβ_eq, hpart_eq]
  refine ⟨base_renorm, z_tr, r_max_sc, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_amp, c_weib, B_raw,
    ψ_sc, δ_Z, L_box, q_ord, C_mon, φ_tamed, θ_sign,
    Real.log (20 / 17) / ℓ_conf, ℓ_conf / (M₁ : ℝ), fun _ ↦ 0, S_seq_sc,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hr_sc_zero, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_cont, hψ_shift, hψ_bdd, hψ_loc, hweib_joint,
    hδ_Z, hbridge1_loc, hbridge2, hθ_tag, hθ_dichot, hdiff_refl, hrefl_sc_asymp,
    div_pos (Real.log_pos (by norm_num)) hℓ, le_rfl, div_pos hℓ hM₁r,
    fun n αs F_s ↦ hrefl_sc_asymp n αs F_s, ?_,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  intro x n
  obtain ⟨e, he, hev⟩ := hmesh x n
  have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by
    have h := he.abs
    rwa [abs_zero] at h
  refine ⟨fun m ↦ max
      (mcForm (S_seq_sc m) θ_sign x x -
        (mcForm (S_seq_sc m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
    fun m ↦ |e m|, he', Filter.Eventually.of_forall fun m ↦ ?_, ?_⟩
  · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
  · filter_upwards [hev, hS_eq_ev] with m hm hSm
    change |mcForm (S_seq_nn m) θ_sign x (mcShiftLin ((n : ℝ) * (ℓ_conf / (M₁ : ℝ))) x) -
        (mcForm (S_seq_nn m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
      max (mcForm (S_seq_nn m) θ_sign x x -
          (mcForm (S_seq_nn m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0 *
        Real.exp (-(Real.log (20 / 17) / ℓ_conf) * ((n : ℝ) * (ℓ_conf / (M₁ : ℝ)))) + e m at hm
    rw [hSm] at hm
    exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))

/-- **`CC3b` (`layer3BAtLatticeLimit_of_centralCover_clusterFree`):**
    At the lattice limit, `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp` implies
    `Layer3BSubExpMGFAtLatticeLimitHyp` unconditionally under `0 < ℓ_conf` for **every**
    `Δβ_1loop : ℝ` (`∀ᶠ m in atTop, 0 ≤ β_sc m` is derived automatically from
    `killingCouplingRatio F_sc L > 0` and `twoLoopBetaSchedule → +∞`). -/
theorem layer3BAtLatticeLimit_of_centralCover_clusterFree
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [iFinKerG : Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (Δβ_1loop : ℝ)
    (hcf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Layer3BSubExpMGFAtLatticeLimitHyp L_sc F_sc π_G L ℓ_conf Δβ_1loop := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hrK_pos : 0 < killingCouplingRatio F_sc L :=
    div_pos F_sc.hc_R_pos (killingRatio_pos L)
  have hβG_top : Tendsto (twoLoopBetaSchedule G L β_cross δβ_G) atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2
  have hβsc_top : Tendsto β_sc atTop atTop := by
    have hlin : Tendsto
        (fun m : ℕ ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m +
          Δβ_1loop) atTop atTop :=
      (Tendsto.const_mul_atTop hrK_pos hβG_top).atTop_add tendsto_const_nhds
    exact hlin.congr hmatch
  have hβ_ev : ∀ᶠ m : ℕ in atTop, 0 ≤ β_sc m :=
    hβsc_top.eventually (eventually_ge_atTop 0)
  exact layer3B_of_centralCover_clusterFree F_sc π_G L F_faith hℓ β_cross δβ_G β_sc K ν₀
    hC₀ S hlaws ho4 hreal hK_top hKm hβ_ev hcold
    (hcf (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF)

/-- **`CC3c` (`centralCover_clusterFree_of_identityCover_clusterFree`):**
    Compatibility bridge: at the identity cover `MonoidHom.id G` with
    `F_sc.wilsonPlaq = L.carrier.wilsonPlaq`, `F_sc.c_R = killingRatio L`, and `Δβ_1loop = 0`,
    `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp` (`IC-C2`) implies
    `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`. -/
theorem centralCover_clusterFree_of_identityCover_clusterFree
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hidc : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := (monoidHom_id_ker_finite G).fintype)
      L F_sc (MonoidHom.id G) L ℓ_conf 0 := by
  let _ : Fintype (MonoidHom.id G).ker := (monoidHom_id_ker_finite G).fintype
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  have hred := reducedAtLatticeLimit_of_clusterFree L F_sc hcR hℓ hidc
    (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
    hβc hδ_lo hδ_zero hK_top hKm hmatch hcold hν₀ hconv hEuc hgap h1pt hUrs hAF
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    _Δ_full, _δ_mesh, _K_mesh, _S_seq_full,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    _hΔ_pos, _hΔ_le, _hδ_pos, _hS_diff, _hgap_full,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩ := hred
  have hc_one : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hβ_eq : ∀ m : ℕ, β_sc m = twoLoopBetaSchedule G L β_cross δβ_G m := fun m ↦ by
    have hm := hmatch m
    rw [hc_one, one_mul, add_zero] at hm
    exact hm.symm
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
    (twoLoopBetaSchedule G L β_cross δβ_G) base_renorm
  let φ_G_obs : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
    fun α m ↦
      latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ_G j)
          (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m
  refine ⟨base_renorm, z_tr, id, γ_lf, M_mgf, r_UV, L_weib, p_uv, fun _ ↦ 1, c_weib, B_raw,
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv,
    1, 0, fun _ ↦ 0, fun _ ↦ 0, φ_G_obs, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm,
    tendsto_natCast_mul_twoLoopSpacing hℓ M₁,
    hγ_lf, hM_mgf, hr_uv, hc_weib, hB_nn, hB_sub,
    fun α m z ↦ (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv α m).1 z,
    fun α m z γ U ↦
      idcRawField_gauge L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv α m z γ U,
    fun α m x v U ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv α m).2.1 x v U,
    hψ_bdd,
    fun α m z U₁ U₂ h ↦
      (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv α m).2.2 z U₁ U₂ h,
    hweib_joint, one_pos, ?_, ?_, hθ_tag, hθ_dichot, ?_, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  · -- `hbridge1_loc` at `MonoidHom.id G`: `sheetTamedCoverPlaq ... = L.carrier.wilsonPlaq`
    intro n αs δ _hδ
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun m ↦ ?_⟩
    dsimp only [φ_G_obs, P_ctr]
    intro y _ _
    rw [sheetTamedCoverPlaq_monoidHom_id, sub_self, abs_zero]
    simp
  · -- `hbridge2` at `MonoidHom.id G`: from `m ≥ max_{i} idcSwitchLevel base_renorm (αs i)`, `= 0`
    intro n αs δ _hδ
    let m₀ : ℕ := Finset.univ.sup (fun i : Fin n ↦ idcSwitchLevel base_renorm (αs i))
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    filter_upwards [eventually_ge_atTop m₀] with m hm
    dsimp only
    intro y _ _
    have hfun : (fun i : Fin n ↦
        centredShiftScale L.carrier.wilsonPlaq
          (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
          (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))
          (idcRawField L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv (αs i) m)) =
        fun i : Fin n ↦ φ_G_obs (αs i) m := by
      funext i
      have hsw_i : idcSwitchLevel base_renorm (αs i) ≤ m :=
        (Finset.le_sup (f := fun j : Fin n ↦ idcSwitchLevel base_renorm (αs j))
          (Finset.mem_univ i)).trans hm
      exact centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ_G K base_renorm p_uv
        hsw_i (hmean0 (αs i) m)
    rw [sheetTamedCoverPlaq_monoidHom_id, hplaq, hβ_eq m, hfun, sub_self, abs_zero]
  · -- `hdiff_refl` at `MonoidHom.id G`: eventually `0` above `m₀`
    intro n αs F_s
    let m₀ : ℕ := Finset.univ.sup (fun i : Fin n ↦ idcSwitchLevel base_renorm (αs i))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    dsimp only
    have hfun : (fun i : Fin n ↦
        cellRefl0SymPartner (θ_sign (αs i))
          (centredShiftScale L.carrier.wilsonPlaq
            (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (αs i)))
            (twoLoopBetaSchedule G L β_cross δβ_G m) (cube4 (twoLoopTorusSide M₁ K m))
            (idcRawField L F_faith ℓ_conf M₁ β_cross δβ_G K base_renorm p_uv (αs i) m))) =
        fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_obs (αs i) m) := by
      funext i
      have hsw_i : idcSwitchLevel base_renorm (αs i) ≤ m :=
        (Finset.le_sup (f := fun j : Fin n ↦ idcSwitchLevel base_renorm (αs j))
          (Finset.mem_univ i)).trans hm
      exact congrArg (cellRefl0SymPartner (θ_sign (αs i)))
        (centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ_G K base_renorm p_uv
          hsw_i (hmean0 (αs i) m))
    dsimp only [φ_G_obs, P_ctr] at hfun
    rw [hplaq, hβ_eq m, hfun, sub_self]

/-! ## Section 3 (`CC4`): General-Group & Universal-Cover Four-Layer Master Joins -/

/-- **`CC4a` (`spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree`):**
    Upgrades `J2` (`spanningCutSet_fourLayer_clayComplete4D`) across **every** compact connected
    simple `(G, L)` and **every** simply-connected central cover `(G_sc, L_sc, F_sc, π_G)` by
    discharging all `5` clustering conjuncts of `Layer3BSubExpMGFAtLatticeLimitHyp`. -/
theorem spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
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
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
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
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (hlayer3A_transfer : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span Δβ_1loop hlayer3A_transfer
    (layer3BAtLatticeLimit_of_centralCover_clusterFree (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L hℓ Δβ_1loop hlayer3B_cf)

/-- **`CC4a-univ` (`universalCover_fourLayer_clayComplete4D_of_clusterFree`):**
    Specializes `CC4a` directly to `UnivCover L` (`[SimplyConnectedSpace (UnivCover L)]`),
    `univCoverIsCompactConnectedSimpleLieGroup L`, and `univProjOntoGroup L` (finite central
    kernel) for **any** compact connected simple Lie group `(G, L)`. -/
theorem universalCover_fourLayer_clayComplete4D_of_clusterFree
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier (UnivCover L) d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D (UnivCover L) F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_span : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D (UnivCover L) F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSpanningCutSetLayer2AHyp (univCoverIsCompactConnectedSimpleLieGroup L) F_sc
          ℓ_conf M₁ K (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (hlayer3A_transfer : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D (UnivCover L) F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := (finite_univProjOntoGroup_ker L).fintype)
      (univCoverIsCompactConnectedSimpleLieGroup L) F_sc (univProjOntoGroup L) L
      ℓ_conf Δβ_1loop) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_fourLayer_clayComplete4D_of_centralCover_clusterFree
    (univCoverIsCompactConnectedSimpleLieGroup L) F_sc L
    (univProjOntoGroup L) (finite_univProjOntoGroup_ker L)
    hℓ hβ_sc₀ hδ_sc_lo hδ_sc_zero hcold_sc hlayer2A_span Δβ_1loop hlayer3A_transfer hlayer3B_cf

/-- **`CC4b` (`allSimple_spanningCutSet_clayStatements4D_of_centralCover_clusterFree`):**
    Upgrades `MGFW3b` (`subExpMGF_allSimple_clayStatements4D`) into
    `ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D`, simultaneously discharging
    `hlf` (via `J1` `CoverSpanningCutSetLayer2AHyp`) and all `5` multi-channel clustering conjuncts
    (via `CC3b`) across every compact connected simple Lie group `(G, L)`. -/
theorem allSimple_spanningCutSet_clayStatements4D_of_centralCover_clusterFree
    (hall : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type)
        (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
        (ℓ_conf : ℝ) (_ : 0 < ℓ_conf) (M₀ : ℕ) (_ : NeZero M₀)
        (β_sc₀ : ℝ) (_ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
        (δβ_sc : ℕ → ℝ) (_ : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
        (_ : Tendsto δβ_sc atTop (𝓝 0)),
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
        (∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
          ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
            2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
            (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
            Tendsto δβ_sc₁ atTop (𝓝 0) →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            CoverSpanningCutSetLayer2AHyp L_sc F_sc ℓ_conf M₁ K
              (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)) ∧
        ∃ Δβ_1loop : ℝ,
          (∀ {M₁ : ℕ} [NeZero M₁]
            {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
            ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
            Tendsto δβ atTop (𝓝 0) →
            ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
            (∀ m : ℕ,
              swapDefect4D G_sc F_sc.wilsonPlaq
                (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
                (dyadicConfBase M₁ m) ≤ 1 / 80) →
            ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
              ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
                ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
                  y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
                  let β_G := twoLoopBetaSchedule G L β_cross δβ m
                  let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
                  let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
                  let Z_sc := killingAmplitudeRatio F_sc L *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
                  |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                      (twoLoopSpacing ℓ_conf M₁ m)
                      (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                    siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                      (twoLoopSpacing ℓ_conf M₁ m)
                      (faithfulRescaledCubeField F_sc Z_sc β_sc
                        (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m) ∧
          Layer3BCentralCoverClusterFreeAtLatticeLimitHyp (iFinKerG := hπG_ker_fin.fintype)
            L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    ClayYangMillsUniformCarrierStatement4D ∧ ClayYangMillsStatement4D := by
  refine subExpMGF_allSimple_clayStatements4D fun G _ _ _ _ _ _ _ _ L ↦ ?_
  obtain ⟨G_sc, iG, iT, iTG, iC, iT2, iSC2, iM, iB, iSC, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, M₀, iM₀, β_sc₀, hβ_sc₀, δβ_sc, hδ_sc_lo, hδ_sc_zero,
    hcold_sc, hlayer2A_span, Δβ_1loop, hlayer3A, hlayer3B_cf⟩ := hall G L
  refine ⟨G_sc, iG, iT, iTG, iC, iT2, iSC2, iM, iB, iSC, L_sc, d_sc, F_sc, π_G, hπG_ker_fin,
    ℓ_conf, hℓ, M₀, iM₀, β_sc₀, hβ_sc₀, δβ_sc, hδ_sc_lo, hδ_sc_zero, Δβ_1loop, hcold_sc,
    fun {M₁} _iM₁ K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁_lo hδ₁_zero hcold₁ ↦ ?_,
    hlayer3A,
    layer3BAtLatticeLimit_of_centralCover_clusterFree (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L hℓ Δβ_1loop hlayer3B_cf⟩
  have hasym := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc hℓ (NeZero.pos M₁) hβ₁
    hδ₁_lo hδ₁_zero strictMono_id
  exact coverSubExpMGFLayer2AHyp_of_spanningCutSet L_sc F_sc hasym.2.2.1
    (hlayer2A_span K hK_top β_sc₁ δβ_sc₁ hβ₁ hδ₁_lo hδ₁_zero hcold₁)

/-- **`CC4c` (`subExpMGF_fourLayer_clayComplete4D_of_centralCover_clusterFree`):**
    Upgrades `MGFW3a` (`subExpMGF_fourLayer_clayComplete4D`) across every compact connected
    simple `(G, L)` and central cover `(G_sc, L_sc, F_sc, π_G)` by replacing
    `Layer3BSubExpMGFAtLatticeLimitHyp` with `Layer3BCentralCoverClusterFreeAtLatticeLimitHyp`. -/
theorem subExpMGF_fourLayer_clayComplete4D_of_centralCover_clusterFree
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
    (π_G : G_sc →* G) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc₀ : ℝ} (hβ_sc₀ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₀)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc₀ δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hlayer2A_sc : ∀ {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∀ (β_sc₁ : ℝ) (δβ_sc₁ : ℕ → ℝ),
        2 * faithfulOneLoopSlope F_sc ≤ β_sc₁ →
        (∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m) →
        Tendsto δβ_sc₁ atTop (𝓝 0) →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m) (dyadicConfBase M₁ m) ≤ 1 / 80) →
        CoverSubExpMGFLayer2AHyp L_sc F_sc ℓ_conf M₁ K
          (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁))
    (Δβ_1loop : ℝ)
    (hlayer3A_transfer : ∀ {M₁ : ℕ} [NeZero M₁]
      {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
      ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
      Tendsto δβ atTop (𝓝 0) →
      ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      (∀ m : ℕ,
        swapDefect4D G_sc F_sc.wilsonPlaq
          (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
          (dyadicConfBase M₁ m) ≤ 1 / 80) →
      ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
        ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
          ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            let β_G := twoLoopBetaSchedule G L β_cross δβ m
            let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
            let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
            let Z_sc := killingAmplitudeRatio F_sc L *
              canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
            |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
              siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc Z_sc β_sc
                  (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m)
    (hlayer3B_cf : Layer3BCentralCoverClusterFreeAtLatticeLimitHyp
      (iFinKerG := hπG_ker_fin.fintype) L_sc F_sc π_G L ℓ_conf Δβ_1loop) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  subExpMGF_fourLayer_clayComplete4D L_sc F_sc L π_G hπG_ker_fin hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_sc Δβ_1loop hlayer3A_transfer
    (layer3BAtLatticeLimit_of_centralCover_clusterFree (iFinKerG := hπG_ker_fin.fintype)
      L_sc F_sc π_G L hℓ Δβ_1loop hlayer3B_cf)

/-- **`CC4d` (`univCover_exists_for_allSimple_and_twentyFamilies` — zero open hypotheses):**
    1. Every compact connected simple Lie group `(G, L)` admits a `[SimplyConnectedSpace G_sc]`
       universal cover `(G_sc, L_sc)` with a faithful carrier `F_sc : FaithfulGaugeCarrier G_sc
       d_sc` and compatible central covers `π_G : G_sc →* G`, `π : G_sc →* carrierRange L` pushing
       `probHaar G_sc` onto `probHaar G` and `probHaar (carrierRange L)`;
    2. Across all `20` Cartan–quotient constructors `F : CompactSimpleGaugeFamily`, `F` is
       concretely realized by `(G_F, L_F)` equipped simultaneously with a faithful quotient carrier
       `FaithfulGaugeCarrier G_F F.faithfulRepDim` and such a `[SimplyConnectedSpace G_sc]`
       universal cover + faithful `F_sc`. -/
theorem univCover_exists_for_allSimple_and_twentyFamilies :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      [MeasurableSpace G] [BorelSpace G]
      (L : IsCompactConnectedSimpleLieGroup G),
      ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G) (π : G_sc →* carrierRange L),
        L_sc.quotientDatum.pi1Order = 1 ∧
        Continuous π_G ∧ Function.Surjective π_G ∧
        π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
        Measure.map π_G (probHaar G_sc) = probHaar G ∧
        Continuous π ∧ Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
        Measure.map π (probHaar G_sc) = probHaar (carrierRange L) ∧
        (∀ u : G_sc, π u = carrierOnto L (π_G u))) ∧
    (∀ F : CompactSimpleGaugeFamily,
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
        (_ : IsCompactConnectedSimpleLieGroup G_sc)
        (d_sc : ℕ) (_ : FaithfulGaugeCarrier G_sc d_sc)
        (π_G : G_sc →* G_F) (π : G_sc →* carrierRange L_F),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        (2 ≤ F.pi1Order → ¬ SimplyConnectedSpace G_F) ∧
        Continuous π_G ∧ Function.Surjective π_G ∧
        π_G.ker ≤ Subgroup.center G_sc ∧ (π_G.ker : Set G_sc).Finite ∧
        Measure.map π_G (probHaar G_sc) = probHaar G_F ∧
        Continuous π ∧ Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧ (π.ker : Set G_sc).Finite ∧
        Measure.map π (probHaar G_sc) = probHaar (carrierRange L_F) ∧
        (∀ u : G_sc, π u = carrierOnto L_F (π_G u))) := by
  refine ⟨fun G _ _ _ _ _ _ _ _ L ↦
    exists_simplyConnected_universalCover_faithful_of_simple G L, fun F ↦ ?_⟩
  obtain ⟨G_F, iG, iT, iTG, iC, iT2, iSC2, iM, iB, L_F, F_faith,
    _G_alg, _, _, _, _, _, _, _, _, _L_alg, _π_alg,
    _G_sc0, _, _, _, _, _, _, _, _, _, _L_sc0, _π0,
    hdat, hnotSC, _⟩ := every_compactSimpleGaugeFamily_realized F
  obtain ⟨G_sc, jG, jT, jTG, jC, jT2, jSC2, jM, jB, jSC, L_sc, d_sc, F_sc, π_G, π,
    _hpi1, hcG, hsG, hcentG, hfinG, hhaarG, hcP, hsP, hcentP, hfinP, hhaarP, hcompat⟩ :=
    exists_simplyConnected_universalCover_faithful_of_simple G_F L_F
  exact ⟨G_F, iG, iT, iTG, iC, iT2, iSC2, iM, iB, L_F, F_faith,
    G_sc, jG, jT, jTG, jC, jT2, jSC2, jM, jB, jSC, L_sc, d_sc, F_sc, π_G, π,
    hdat, hnotSC, hcG, hsG, hcentG, hfinG, hhaarG, hcP, hsP, hcentP, hfinP, hhaarP, hcompat⟩

/-! ## Section 4 (`CC5`): Cover-Pullback Tamed Fields, `Spin(4k)`-Compatible Simply-Connected
Bridge-I Vanishing, and Purely-Quotient `hdiff_refl` Reduction -/

/-- Canonical `π_G`-pullback of the quotient's mix-centred multi-channel observable
    `latticeChannelObs4D L.carrier F_faith.rep ... P_ctr α m x` onto `(G_sc, cube4 N_m)`. -/
def covPullbackTamedField
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (base_renorm : CurvatureRenormTower4D) :
    FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
  fun α m x U_sc ↦
    have : ∀ j : ℕ, NeZero (twoLoopTorusSide M₁ K j) :=
      fun j ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K j).ne'⟩
    latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j)))
      (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
      α m x (fun e ↦ π_G (U_sc e))

/-- **`CC5a` (`covPullbackTamedField_laws_and_simplyConnected_bridgeI_zero` — zero open
    hypotheses):**
    1. Along any continuous surjective `π_G : G_sc →* G`, `covPullbackTamedField` is continuous,
       `G_sc`-gauge invariant, `π_G.ker` 1-cochain invariant, and has the **exact same**
       `latticeMixedSiteCorr` and `latticeMixedSchwinger` under `(G_sc, L.carrier.wilsonPlaq ∘ π_G)`
       as `φ_G` has under `(G, L.carrier.wilsonPlaq)` across all four summands of
       `FullChannelIdx4D`;
    2. Whenever `[SimplyConnectedSpace G]` holds (**all `10` simply-connected simple Lie families,
       including chiral `Spin(4k)` where `L.carrier = S⁺` is non-faithful**), **every** continuous
       surjective central cover `π_G : G_sc →* G` from a compact connected simple `(G_sc, L_sc)`
       satisfies `π_G.ker = ⊥` (`Function.Bijective π_G`), and `hbridge1_loc` holds identically
       with `ε_loc₁ = fun _ ↦ 0` and `C_mon = fun _ ↦ 0` at `φ_tamed = covPullbackTamedField`. -/
theorem covPullbackTamedField_laws_and_simplyConnected_bridgeI_zero
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ : ℕ → ℝ) (base_renorm : CurvatureRenormTower4D) :
    let _ : ∀ j : ℕ, NeZero (twoLoopTorusSide M₁ K j) :=
      fun j ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K j).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let φ_G : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m
    let φ_tamed := covPullbackTamedField L F_faith π_G ℓ_conf M₁ K β_cross δβ base_renorm
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ_tamed α m x)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (g_sc : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      φ_tamed α m x (gaugeTransform4D g_sc U_sc) = φ_tamed α m x U_sc) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (η : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → π_G.ker)
      (U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      φ_tamed α m x (fun e ↦ (η e).1 * U_sc e) = φ_tamed α m x U_sc) ∧
    (∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D) (y : SpacetimeN n),
      latticeMixedSiteCorr (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (twoLoopTorusSide M₁ K m)) a n
        (fun i ↦ φ_tamed (αs i) m) y =
      latticeMixedSiteCorr L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m)) a n
        (fun i ↦ φ_G (αs i) m) y) ∧
    (∀ (_L_sc : IsCompactConnectedSimpleLieGroup G_sc),
      π_G.ker ≤ Subgroup.center G_sc →
      [SimplyConnectedSpace G] →
      [Fintype π_G.ker] →
      π_G.ker = ⊥ ∧ Function.Bijective π_G ∧
      ∀ {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
        (δ_Z : ℝ) (q_ord : ℕ → ℕ) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
        (m : ℕ) (y : SpacetimeN n),
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ φ_G (αs i) m) y -
          latticeMixedSiteCorr
            (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
              (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
            β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| = 0) := by
  have : ∀ j : ℕ, NeZero (twoLoopTorusSide M₁ K j) :=
    fun j ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K j).ne'⟩
  intro _ P_ctr φ_G φ_tamed
  let φ_0pp : ∀ j : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K j)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K j)) → G) → ℝ :=
    fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j)
      (cube4 (twoLoopTorusSide M₁ K j))
  have hφ0_cont : ∀ (j : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K j))),
      Continuous (φ_0pp j x) := fun j x ↦ by
    dsimp only [φ_0pp, rescaledCubeField, aff]
    exact continuous_const.mul
      ((continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x).sub continuous_const)
  have hφ0_gauge_raw : ∀ (j : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K j)))
      (g : Site4D (cube4 (twoLoopTorusSide M₁ K j)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K j)) → G),
      φ_0pp j x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_0pp j x U :=
    fun j x g U ↦ by
      dsimp only [φ_0pp, rescaledCubeField, aff]
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_gauge : ∀ (j : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K j)))
      (g : Site4D (cube4 (twoLoopTorusSide M₁ K j)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K j)) → G),
      φ_0pp j x (gaugeTransform4D g U) = φ_0pp j x U := fun j x g U ↦ by
    have hfun : gaugeTransform4D g U =
        fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹ := by
      funext e
      simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
    rw [hfun, hφ0_gauge_raw j x g U]
  have hφ0_loc : ∀ (j : ℕ) (x : Site4D (cube4 (twoLoopTorusSide M₁ K j)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K j)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K j)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K j)) 1 x e.1 → U e = V e) →
      φ_0pp j x U = φ_0pp j x V := fun j x U V hUV ↦ by
    dsimp only [φ_0pp, rescaledCubeField, aff]
    rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφG_laws := latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    φ_0pp (fun _ ↦ 1) hφ0_gauge_raw
    (fun j ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq))
    hφ0_loc hφ0_cont P_ctr
  have hpull_eq := cover_pullback_latticeChannelObs4D_and_schwinger_eq
    π_G hπG_cont hπG_surj L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp hφ0_cont
    P_ctr (fun _ ↦ 1)
  have hpull_gauge := cover_pullback_latticeChannelObs4D_gauge_inv
    π_G hπG_cont hπG_surj L.carrier F_faith.rep (twoLoopTorusSide M₁ K) φ_0pp hφ0_cont
    hφ0_gauge P_ctr
  have hobs_pull_eq : ∀ (α : FullChannelIdx4D) (m : ℕ),
      φ_tamed α m = latticeChannelObs4D
        (pullbackGaugeCarrier π_G hπG_cont hπG_surj L.carrier)
        (pullbackContUnitaryRep π_G hπG_cont F_faith.rep)
        (twoLoopTorusSide M₁ K)
        (fun j x U ↦ φ_0pp j x (fun e ↦ π_G (U e))) P_ctr α m := by
    intro α m
    funext x U_sc
    exact (hpull_eq.2.1 α m x U_sc).symm
  have hcorr_eq : ∀ (m : ℕ) (β a : ℝ) (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (y : SpacetimeN n),
      latticeMixedSiteCorr (L.carrier.wilsonPlaq ∘ π_G) β (cube4 (twoLoopTorusSide M₁ K m)) a n
        (fun i ↦ φ_tamed (αs i) m) y =
      latticeMixedSiteCorr L.carrier.wilsonPlaq β (cube4 (twoLoopTorusSide M₁ K m)) a n
        (fun i ↦ φ_G (αs i) m) y := by
    intro m β a n αs y
    have hfn : (fun i : Fin n ↦ φ_tamed (αs i) m) =
        fun i ↦ latticeChannelObs4D
          (pullbackGaugeCarrier π_G hπG_cont hπG_surj L.carrier)
          (pullbackContUnitaryRep π_G hπG_cont F_faith.rep)
          (twoLoopTorusSide M₁ K)
          (fun j x U ↦ φ_0pp j x (fun e ↦ π_G (U e))) P_ctr (αs i) m :=
      funext fun i ↦ hobs_pull_eq (αs i) m
    rw [hfn]
    exact hpull_eq.2.2.2.2.1 m β a n αs y
  refine ⟨fun α m x ↦ ?_, fun α m x g_sc U_sc ↦ ?_, fun α m x η U_sc ↦ ?_,
    hcorr_eq, fun L_sc hπG_cent iSC _iFin ↦ ?_⟩
  · have hp : Continuous
        (fun U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
          fun e : Link4D (cube4 (twoLoopTorusSide M₁ K m)) ↦ π_G (U_sc e)) :=
      continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)
    exact (hφG_laws α m).2.2.2 x |>.comp hp
  · exact (hpull_gauge α m x g_sc U_sc).2
  · dsimp only [φ_tamed, covPullbackTamedField]
    congr 1
    funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  · have hbot : π_G.ker = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Subgroup.mem_bot]
      by_contra hzne
      have hnot := not_simplyConnectedSpace_of_nontrivial_centralCover L_sc π_G hπG_cont hπG_surj
        hπG_cent ⟨z, hzne, MonoidHom.mem_ker.mp hz⟩
      exact hnot iSC
    have hinj : Function.Injective π_G := fun a b hab ↦
      mul_inv_eq_one.mp (Subgroup.mem_bot.mp
        (hbot ▸ MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, hab, mul_inv_cancel])))
    have hbij : Function.Bijective π_G := ⟨hinj, hπG_surj⟩
    refine ⟨hbot, hbij, fun {d_sc} F_sc δ_Z q_ord n αs m y ↦ ?_⟩
    have hhaar : Measure.map π_G (probHaar G_sc) = probHaar G :=
      probHaar_map_of_continuous_surjective π_G hπG_cont hπG_surj
    have htriv : ∀ z : π_G.ker, z = 1 := fun z ↦
      Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ z.2))
    have hst_eq : sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m)
        (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m) =
        L.carrier.wilsonPlaq ∘ π_G :=
      (piG_trivial_ker_sheetTamed_and_bridgeI_eq_zero F_sc L π_G hπG_cont hhaar htriv).2.1
        L.carrier.wilsonPlaq _ _
    dsimp only
    rw [hst_eq, hcorr_eq, sub_self, abs_zero]

/-- Canonical `π_G`-pullback of `idcRawField` (`IB2`) onto `(G_sc, cube4 N_m)`: switches on at
    `idcSwitchLevel base α ≤ m` with prefactor `a_m ^ p_uv α`. -/
def covPullbackRawField
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ :=
  fun α m x U_sc ↦
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m x
      (fun e ↦ π_G (U_sc e))

/-- **`CC5c` (`covPullbackRawField_laws` — zero open hypotheses):**
    Across **every** compact group `G_sc` and continuous homomorphism `π_G : G_sc →* G`,
    `covPullbackRawField` satisfies `Tendsto (m * a_m) → 0` (`IB4`), continuity, `G_sc`-gauge
    invariance (`idcRawField_gauge` + `π_G`), `π_G.ker` 1-cochain invariance, translation
    covariance, `m`-locality, and unconditional compact-space sup-norm boundedness `B_raw α m ≥ 0`
    at every channel and level. -/
theorem covPullbackRawField_laws
    {G_sc G : Type}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [MeasurableSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    let ψ_sc := covPullbackRawField L F_faith π_G ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    Tendsto (fun m : ℕ ↦ (m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (gaugeTransform4D γ U) = ψ_sc α m z U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (η : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → π_G.ker)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m z (fun e ↦ (η e).1 * U e) = ψ_sc α m z U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) m z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂) ∧
    (∃ B_raw : FullChannelIdx4D → ℕ → ℝ,
      (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
      (∀ (α : FullChannelIdx4D) (m : ℕ)
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
        |ψ_sc α m 0 U| ≤ B_raw α m)) := by
  intro ψ_sc
  have hcont_all : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (ψ_sc α m z) := by
    intro α m z
    have hp : Continuous
        (fun U_sc : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
          fun e : Link4D (cube4 (twoLoopTorusSide M₁ K m)) ↦ π_G (U_sc e)) :=
      continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e)
    exact ((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m).1 z).comp hp
  refine ⟨tendsto_natCast_mul_twoLoopSpacing hℓ M₁, hcont_all,
    fun α m z γ U ↦ ?_, fun α m z η U ↦ ?_, fun α m x v U ↦ ?_,
    fun α m z U₁ U₂ hUV ↦ ?_, ?_⟩
  · dsimp only [ψ_sc, covPullbackRawField]
    have hgt : (fun e ↦ π_G (gaugeTransform4D γ U e)) =
        gaugeTransform4D (fun y ↦ π_G (γ y)) (fun e ↦ π_G (U e)) := by
      funext e
      simp [gaugeTransform4D, map_mul, map_inv]
    rw [hgt]
    exact idcRawField_gauge L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m z
      (fun y ↦ π_G (γ y)) (fun e ↦ π_G (U e))
  · dsimp only [ψ_sc, covPullbackRawField]
    congr 1
    funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  · dsimp only [ψ_sc, covPullbackRawField]
    have hsh : (fun e ↦ π_G (shiftConfig v U e)) =
        shiftConfig v (fun e ↦ π_G (U e)) := by
      funext ⟨y, μ⟩
      have h1 := shiftConfig_apply v U (y - v) μ
      have h2 := shiftConfig_apply v (fun e ↦ π_G (U e)) (y - v) μ
      rw [sub_add_cancel] at h1 h2
      rw [h1, h2]
    rw [hsh]
    exact (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m).2.1
      x v (fun e ↦ π_G (U e))
  · exact (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m).2.2
      z (fun e ↦ π_G (U₁ e)) (fun e ↦ π_G (U₂ e)) fun e he ↦ congrArg π_G (hUV e he)
  · have hex : ∀ (α : FullChannelIdx4D) (m : ℕ),
        ∃ b : ℝ, 0 ≤ b ∧
          ∀ U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc, |ψ_sc α m 0 U| ≤ b := by
      intro α m
      have : NeZero (twoLoopTorusSide M₁ K m) :=
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      have hc_abs : Continuous (fun U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc ↦
          |ψ_sc α m 0 U|) := (hcont_all α m 0).abs
      obtain ⟨U_max, _, hmax⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty hc_abs.continuousOn
      exact ⟨|ψ_sc α m 0 U_max|, abs_nonneg _,
        fun U ↦ isMaxOn_iff.mp hmax U (Set.mem_univ U)⟩
    exact ⟨fun α m ↦ Classical.choose (hex α m),
      fun α m ↦ (Classical.choose_spec (hex α m)).1,
      fun α m ↦ (Classical.choose_spec (hex α m)).2⟩

/-- **`CC5b` (`hdiff_refl_of_bridges_and_quotient_partner_asymp`):**
    1. (**Zero open hypotheses:**) On all `18` hypercube channels (`0^{++} ⊕ 0^{-+} ⊕ 2^{++}`)
       under `mcMixCenteredRenormTower4D`, `cellRefl0SymPartner` equals the channel observable
       pointwise, so `Schwinger_G(partner φ_G) - Schwinger_G(φ_G) = 0` identically at every finite
       spacing `m`;
    2. Across **every** central cover `π_G : G_sc →* G` (`[Fintype π_G.ker]`), `hweib_joint` +
       `hδ_Z` + `hbridge1_loc` + `hbridge2` + `hrefl_sc_asymp` together with purely-quotient
       asymptotic partner equivalence `hrefl_G_asymp` (involving **zero** cover variables!)
       discharges `hdiff_refl`. -/
theorem hdiff_refl_of_bridges_and_quotient_partner_asymp
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) [Fintype π_G.ker]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (base_renorm : CurvatureRenormTower4D) :
    let _ : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
      fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let φ_G : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
          (twoLoopBetaSchedule G L β_cross δβ j)
          (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m
    (∀ (m n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let β_m := twoLoopBetaSchedule G L β_cross δβ m
      latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
          (fun i ↦ cellRefl0SymPartner (mcTagThetaSign4D (hs i).toCurvatureTag)
            (φ_G (embedTag4D (hs i).toCurvatureTag) m)) F -
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
          (fun i ↦ φ_G (embedTag4D (hs i).toCurvatureTag) m) F = 0) ∧
    (∀ (r_max_sc : ℕ → ℕ)
      (_hr_sc_zero : Tendsto (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
        atTop (𝓝 0))
      {γ_lf M_mgf r_UV : ℝ} (_hγ_lf : 0 < γ_lf) (_hM_mgf : 1 ≤ M_mgf) (_hr_uv : 0 < r_UV)
      (L_weib p_uv : FullChannelIdx4D → ℕ) (c_amp c_weib : FullChannelIdx4D → ℝ)
      (B_raw : FullChannelIdx4D → ℕ → ℝ)
      (_hc_weib : ∀ α, 0 ≤ c_weib α)
      (_hB_nn : ∀ α m, 0 ≤ B_raw α m)
      (_hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
        B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
      (ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
      (_hψ_cont : ∀ α m z, Continuous (ψ_sc α m z))
      (_hψ_shift : ∀ α m x v U, ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
      (_hψ_bdd : ∀ α m U, |ψ_sc α m 0 U| ≤ B_raw α m)
      (_hψ_loc : ∀ α m z U₁ U₂,
        (∀ e, SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_max_sc m) z e.1 → U₁ e = U₂ e) →
        ψ_sc α m z U₁ = ψ_sc α m z U₂)
      (_hweib_joint : ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV → ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G_sc))
              (Y : Fin n → (Link4D (cube4 M_m) → G_sc) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G_sc F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G_sc (cube4 M_m)) ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
      {δ_Z : ℝ} (_hδ_Z : 0 < δ_Z) (L_box : ℕ) (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
      (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
        Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
          (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
      (_hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ, y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ φ_G (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m + |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                    (δ_Z / 2)))))
      (_hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          ∀ y ∈ offDiagShell4D n δ, y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
      (θ_sign : FullChannelIdx4D → ℝ)
      (_hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
        (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
                (centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
            latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
          atTop (𝓝 0))
      (_hrefl_G_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
        (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
              (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) m)) F_s.1 -
            latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
              (fun i ↦ φ_G (αs i) m) F_s.1)
          atTop (𝓝 0))
      (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0)) := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  intro _ P_ctr φ_G
  have h18 : ∀ (m n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      let β_m := twoLoopBetaSchedule G L β_cross δβ m
      latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
          (fun i ↦ cellRefl0SymPartner (mcTagThetaSign4D (hs i).toCurvatureTag)
            (φ_G (embedTag4D (hs i).toCurvatureTag) m)) F -
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
          (fun i ↦ φ_G (embedTag4D (hs i).toCurvatureTag) m) F = 0 := by
    intro m n hs F
    have hex := hypercube18_cellRefl0SymPartner_eq_self_exact L.carrier F_faith.rep
      (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j)))
      (fun j x U ↦ by
        unfold rescaledCubeField aff
        rw [plaqCubeCellField_cellRefl0 L.carrier.wilsonPlaq L.carrier.wilsonPlaq_conj
          L.carrier.wilsonPlaq_inv x U])
      P_ctr
    exact hex.2.2.2 m n (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₁ m) hs F
  refine ⟨h18, fun r_max_sc hr_sc_zero {γ_lf M_mgf r_UV} hγ_lf hM_mgf hr_uv
    L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont hψ_shift hψ_bdd hψ_loc
    hweib_joint {δ_Z} hδ_Z L_box q_ord C_mon φ_tamed hbridge1_loc hbridge2 θ_sign
    hrefl_sc_asymp hrefl_G_asymp n αs F_s ↦ ?_⟩
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc r_max_sc hr_sc_zero L_weib p_uv c_amp c_weib B_raw hc_weib hB_nn hB_sub ψ_sc hψ_cont
    hψ_shift hψ_bdd hψ_loc hweib_joint
  let C_loc : FullChannelIdx4D → ℝ := fun α ↦
    c_weib α * M_mgf * (L_weib α : ℝ) ^ (L_weib α) * (24 : ℝ) ^ (p_uv α)
  let A_chan : FullChannelIdx4D → ℝ := fun α ↦
    max 1 (|c_amp α| * C_loc α) * (max 1 r_UV⁻¹) ^ (p_uv α)
  let M_shell_sc : ∀ k_n : ℕ, (Fin k_n → FullChannelIdx4D) → ℝ → ℝ := fun k_n βs δ ↦
    (∏ i : Fin k_n, A_chan (βs i)) * (Nat.factorial k_n : ℝ) ^ 2 *
      (1 + δ ^ (-(∑ i : Fin k_n, (p_uv (βs i) : ℤ)))) + 1
  have hbr := mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII F_sc π_G L.carrier.wilsonPlaq
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) ha_props.1 hIR
    (twoLoopBetaSchedule G L β_cross δβ) β_sc hδ_Z L_box q_ord C_mon φ_G φ_tamed
    (fun α m ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m))
    M_shell_sc huv.2.1 hbridge1_loc hbridge2 strictMono_id
  have hcomb := ((hrefl_G_asymp n αs F_s).add (hbr.2.2 n αs F_s)).sub (hrefl_sc_asymp n αs F_s)
  simp only [add_zero, sub_self] at hcomb
  exact hcomb.congr fun m ↦ by dsimp only [Function.id_def]; ring

/-! ## Section 5 (`CC6`): Torus-Volume-Free `π_G`-Kernel `s_tamed` Multi-Channel Bridge I,
`(d + 1)^{-6}` Duhamel Shell Bridge II, and `QCCD4a` → `MGFW3a` `hlayer3A_transfer` Weld -/

private lemma prod_sub_const_prod_le_relBox_cc
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M L_box : ℕ} [NeZero M]
    {k : ℕ} (z : Fin k → Site4D (cube4 M))
    (hdisj : ∀ i j : Fin k, i ≠ j →
      ∀ e : Link4D (cube4 M), relBoxLinkPred M L_box (z i) e → ¬ relBoxLinkPred M L_box (z j) e)
    (Φ : Fin k → (Link4D (cube4 M) → G) → ℝ)
    (hΦ_cont : ∀ j : Fin k, Continuous (Φ j))
    (hΦ_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L_box (z j) e → U₁ e = U₂ e) → Φ j U₁ = Φ j U₂)
    {B_Φ : ℝ} (hB_Φ : 0 ≤ B_Φ)
    (hΦ_le : ∀ (j : Fin k) (U : Link4D (cube4 M) → G), |Φ j U| ≤ B_Φ)
    (c E_step : Fin k → ℝ)
    (hc_le : ∀ j : Fin k, |c j| ≤ B_Φ)
    (hstep : ∀ j : Fin k,
      ymExpect4D G s β (cube4 M)
        (fun W ↦ |relBoxCondExpect G s β M L_box (z j) (Φ j) W - c j|) ≤ E_step j) :
    |ymExpect4D G s β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ j U) - ∏ j : Fin k, c j| ≤
      ∑ j : Fin k, B_Φ ^ (k - 1) * E_step j := by
  let stageFn : ℕ → Fin k → (Link4D (cube4 M) → G) → ℝ :=
    fun m j U ↦ if j.1 < m then c j else Φ j U
  let H : ℕ → (Link4D (cube4 M) → G) → ℝ := fun m U ↦ ∏ j : Fin k, stageFn m j U
  have hstage_cont : ∀ (m : ℕ) (j : Fin k), Continuous (stageFn m j) := fun m j ↦ by
    dsimp only [stageFn]
    split_ifs
    · exact continuous_const
    · exact hΦ_cont j
  have hrec : ∀ m : ℕ, m ≤ k →
      |ymExpect4D G s β (cube4 M) (H 0) - ymExpect4D G s β (cube4 M) (H m)| ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), B_Φ ^ (k - 1) * E_step j := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [sub_self, abs_zero]
        have hempty : Finset.univ.filter (fun j : Fin k ↦ j.1 < 0) = ∅ := by ext j; simp
        rw [hempty, Finset.sum_empty]
    | succ m ih =>
        intro hm1
        have hm : m < k := Nat.lt_of_succ_le hm1
        let j₀ : Fin k := ⟨m, hm⟩
        have hprev := ih hm.le
        have hflt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          change j.1 < m + 1 ↔ j.1 = m ∨ j.1 < m
          omega
        have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin k ↦ j.1 < m) := by simp [j₀]
        let G_ext : (Link4D (cube4 M) → G) → ℝ :=
          fun U ↦ ∏ j ∈ Finset.univ.erase j₀, stageFn m j U
        have hG_cont : Continuous G_ext :=
          continuous_finsetProd _ fun j _ ↦ hstage_cont m j
        have hHm : H m = fun U ↦ G_ext U * Φ j₀ U := by
          funext U
          dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn m j U) (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn m j₀ U = Φ j₀ U := by simp [stageFn, j₀]
          rw [hj₀_eq, mul_comm]
        have hHm1 : H (m + 1) = fun U ↦ G_ext U * c j₀ := by
          funext U
          dsimp only [H, G_ext]
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ stageFn (m + 1) j U)
            (Finset.mem_univ j₀)]
          have hj₀_eq : stageFn (m + 1) j₀ U = c j₀ := by simp [stageFn, j₀]
          have her_eq : (∏ j ∈ Finset.univ.erase j₀, stageFn (m + 1) j U) =
              ∏ j ∈ Finset.univ.erase j₀, stageFn m j U := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j.1 ≠ m := fun hv ↦ (Finset.ne_of_mem_erase hj) (Fin.ext hv)
            have hiff : (j.1 < m + 1) ↔ (j.1 < m) := by omega
            dsimp only [stageFn]
            by_cases hlt : j.1 < m
            · have hlt1 : j.1 < m + 1 := hiff.mpr hlt
              simp only [hlt, hlt1, ↓reduceIte]
            · have hlt1 : ¬ j.1 < m + 1 := fun h ↦ hlt (hiff.mp h)
              simp only [hlt, hlt1, ↓reduceIte]
          rw [hj₀_eq, her_eq, mul_comm]
        have hG_le : ∀ U, |G_ext U| ≤ B_Φ ^ (k - 1) := by
          intro U
          dsimp only [G_ext]
          rw [Finset.abs_prod]
          have hcard : (Finset.univ.erase j₀).card = k - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
          calc (∏ j ∈ Finset.univ.erase j₀, |stageFn m j U|)
              ≤ ∏ _j ∈ Finset.univ.erase j₀, B_Φ := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
                dsimp only [stageFn]
                split_ifs
                · exact hc_le j
                · exact hΦ_le j U
            _ = B_Φ ^ (k - 1) := by rw [Finset.prod_const, hcard]
        have hG_indep : ∀ U₁ U₂ : Link4D (cube4 M) → G,
            (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L_box (z j₀) e → U₁ e = U₂ e) →
              G_ext U₁ = G_ext U₂ := by
          intro U₁ U₂ hU
          dsimp only [G_ext]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          dsimp only [stageFn]
          split_ifs
          · rfl
          · exact hΦ_loc j U₁ U₂ fun e he ↦ hU e (hdisj j j₀ hne e he)
        set C_j₀ := relBoxCondExpect G s β M L_box (z j₀) (Φ j₀)
        have hCj₀_cont : Continuous C_j₀ :=
          (continuous_relBoxCondExpect G hs β M L_box (z j₀) (hΦ_cont j₀)).2
        have htow : ymExpect4D G s β (cube4 M) (H m) =
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_j₀ U) := by
          rw [hHm]
          exact ymExpect4D_mul_relBoxCondExpect_eq G hs β (z j₀) (L := L_box)
            hG_cont (hΦ_cont j₀) hG_indep
        have hstep_diff : ymExpect4D G s β (cube4 M) (H m) -
              ymExpect4D G s β (cube4 M) (H (m + 1)) =
            ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (C_j₀ U - c j₀)) := by
          rw [htow, hHm1]
          exact (Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
            (F := fun U ↦ G_ext U * C_j₀ U) (F' := fun U ↦ G_ext U * c j₀)
            (hG_cont.mul hCj₀_cont) (hG_cont.mul continuous_const)).symm.trans
            (congrArg (ymExpect4D G s β (cube4 M))
              (funext fun U ↦ (mul_sub (G_ext U) (C_j₀ U) (c j₀)).symm))
        have hZ_pos := wilsonPartition4D_pos G hs β (cube4 M)
        have hB_w := continuous_wilsonBoltzmann4D G (N := cube4 M) hs β
        have hint1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (G_ext U * (C_j₀ U - c j₀)))
            (linkHaar4D G (cube4 M)) :=
          (hB_w.mul (hG_cont.mul (hCj₀_cont.sub continuous_const))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun U ↦ wilsonBoltzmann4D s β U *
            (B_Φ ^ (k - 1) * |C_j₀ U - c j₀|)) (linkHaar4D G (cube4 M)) :=
          (hB_w.mul (continuous_const.mul
            (hCj₀_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hstep_abs : |ymExpect4D G s β (cube4 M) (H m) -
              ymExpect4D G s β (cube4 M) (H (m + 1))| ≤ B_Φ ^ (k - 1) * E_step j₀ := by
          rw [hstep_diff]
          have hmul_le : |ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (C_j₀ U - c j₀))| ≤
              B_Φ ^ (k - 1) * ymExpect4D G s β (cube4 M) (fun U ↦ |C_j₀ U - c j₀|) := by
            unfold ymExpect4D
            rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ hZ_pos.le
            have hn1 := norm_integral_le_integral_norm
              (f := fun U ↦ wilsonBoltzmann4D s β U * (G_ext U * (C_j₀ U - c j₀)))
              (μ := linkHaar4D G (cube4 M))
            rw [Real.norm_eq_abs] at hn1
            have hn2 := integral_mono hint1.norm hint2 fun U ↦ by
              have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw_pos]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hG_le U) (abs_nonneg _)) hw_pos.le
            have hn3 : (∫ U, wilsonBoltzmann4D s β U * (B_Φ ^ (k - 1) * |C_j₀ U - c j₀|)
                  ∂(linkHaar4D G (cube4 M))) =
                B_Φ ^ (k - 1) * ∫ U, wilsonBoltzmann4D s β U * |C_j₀ U - c j₀|
                  ∂(linkHaar4D G (cube4 M)) := by
              have hpt : (fun U ↦ wilsonBoltzmann4D s β U * (B_Φ ^ (k - 1) * |C_j₀ U - c j₀|)) =
                  fun U ↦ B_Φ ^ (k - 1) * (wilsonBoltzmann4D s β U * |C_j₀ U - c j₀|) :=
                funext fun _ ↦ by ring
              rw [hpt, integral_const_mul]
            exact hn1.trans (hn2.trans_eq hn3)
          exact hmul_le.trans (mul_le_mul_of_nonneg_left (hstep j₀) (pow_nonneg hB_Φ _))
        rw [hflt, Finset.sum_insert hj₀_not, add_comm (B_Φ ^ (k - 1) * E_step j₀)]
        exact (abs_sub_le _ (ymExpect4D G s β (cube4 M) (H m)) _).trans
          (add_le_add hprev hstep_abs)
  have hH0 : H 0 = fun U ↦ ∏ j : Fin k, Φ j U := by
    funext U
    dsimp only [H, stageFn]
    simp
  have hHk : ymExpect4D G s β (cube4 M) (H k) = ∏ j : Fin k, c j := by
    have hconst : H k = fun _ ↦ ∏ j : Fin k, c j := by
      funext U
      dsimp only [H, stageFn]
      exact Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hconst]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β (cube4 M) _
  have hfull : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by ext j; simp
  have hfinal := hrec k le_rfl
  rwa [hH0, hHk, hfull] at hfinal

/-- **`CC6a` (`s_tamed_piG_disjoint_prod_quotient_sub_sheetTamed_le` — zero open hypotheses):**
    Upgrades `QSIB3a` and `MCUV2b` simultaneously to `π_G : G_sc →* G` equipped with
    `F_faith : FaithfulGaugeCarrier G d_F` across `k` disjoint relative boxes (`relBoxLinkPred`):
    - Covers **all four summands of `FullChannelIdx4D`** (including `embedAuxLoopPoly4D` for
      `F_faith.rep`, which need not factor through `carrierRange L`);
    - Reverses the Markov telescoping orientation (`c j := relBoxCondExpect G_sc (s_G ∘ π_G) ... 1`)
      so the single-box mismatch is integrated **exclusively** against `ymExpect4D G_sc s_tamed`
      (bypassing `QSIB1a`'s `≥ 1 / 2` `s_pull` floor) with **zero `M^4` torus-volume factor**. -/
theorem s_tamed_piG_disjoint_prod_quotient_sub_sheetTamed_le
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (F_faith : FaithfulGaugeCarrier G d_F)
    {s_G : G → ℝ} (hs_G : Continuous s_G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hcent : π_G.ker ≤ Subgroup.center G_sc)
    [Fintype π_G.ker] :
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      ∀ {M L_box : ℕ} [NeZero M], 2 ≤ L_box → L_box + 2 ≤ M →
      ∀ {k : ℕ} (z : Fin k → Site4D (cube4 M)),
        (∀ i j : Fin k, i ≠ j → ∀ e : Link4D (cube4 M),
          relBoxLinkPred M L_box (z i) e → ¬ relBoxLinkPred M L_box (z j) e) →
      ∀ {β α : ℝ}, 0 < β → 0 ≤ α →
      ∀ {Φ_G : Fin k → (Link4D (cube4 M) → G) → ℝ},
        (∀ j : Fin k, Continuous (Φ_G j)) →
        (∀ (j : Fin k) (V₁ V₂ : Link4D (cube4 M) → G),
          (∀ e : Link4D (cube4 M), relBoxLinkPred M L_box (z j) e → V₁ e = V₂ e) →
            Φ_G j V₁ = Φ_G j V₂) →
      ∀ {B_Φ ω_pull : ℝ} (p_lf : Fin k → ℝ), 0 ≤ B_Φ →
        (∀ (j : Fin k) (V : Link4D (cube4 M) → G), |Φ_G j V| ≤ B_Φ) →
        (∀ (j : Fin k) (W₁ W₂ : Link4D (cube4 M) → G_sc),
          |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box (z j)
              (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W₁ -
            relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box (z j)
              (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W₂| ≤ ω_pull) →
        (∀ j : Fin k,
          ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β (cube4 M)
            (fun W ↦ |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box (z j)
                (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W -
              relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box (z j)
                (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W|) ≤
            4 * B_Φ *
              (p_lf j + 6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                Real.exp (-(α * (δ_Z / 2))))) →
        (∀ (j : Fin k) (W : Link4D (cube4 M) → G_sc),
          |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box (z j)
              (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W -
            relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box (z j)
              (fun U ↦ Φ_G j (fun e ↦ π_G (U e))) W| ≤
            4 * B_Φ *
              (mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box (z j) W +
                6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                  Real.exp (-(α * (δ_Z / 2))))) ∧
        |ymExpect4D G s_G β (cube4 M) (fun V ↦ ∏ j : Fin k, Φ_G j V) -
          ymExpect4D G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β (cube4 M)
            (fun U ↦ ∏ j : Fin k, Φ_G j (fun e ↦ π_G (U e)))| ≤
          ∑ j : Fin k, B_Φ ^ (k - 1) *
            (4 * B_Φ *
              (p_lf j + 6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                Real.exp (-(α * (δ_Z / 2)))) + 2 * ω_pull) := by
  obtain ⟨_hbot, δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, hmcuv⟩ :=
    mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le F_sc F_faith hs_G π_G hπG_cont hπG_surj
      hcent
  refine ⟨δ_sc, δ_lift, δ_Z, hδ_sc, hδ_lift, hδ_Z, ?_⟩
  intro M L_box _iM hL hM k z hdisj β α hβ hα Φ_G hΦG_cont hΦG_loc B_Φ ω_pull p_lf hB_Φ hΦ_le
    hosc_p htamed_lf
  let Φ_sc : Fin k → (Link4D (cube4 M) → G_sc) → ℝ :=
    fun j U ↦ Φ_G j (fun e ↦ π_G (U e))
  have hΦsc_cont : ∀ j : Fin k, Continuous (Φ_sc j) := fun j ↦
    (hΦG_cont j).comp (continuous_pi fun e ↦ hπG_cont.comp (continuous_apply e))
  have hΦsc_loc : ∀ (j : Fin k) (U₁ U₂ : Link4D (cube4 M) → G_sc),
      (∀ e : Link4D (cube4 M), relBoxLinkPred M L_box (z j) e → U₁ e = U₂ e) →
        Φ_sc j U₁ = Φ_sc j U₂ :=
    fun j U₁ U₂ hU ↦ hΦG_loc j _ _ fun e he ↦ congrArg π_G (hU e he)
  have hΦsc_inv : ∀ (j : Fin k) (η : Link4D (cube4 M) → π_G.ker)
      (U : Link4D (cube4 M) → G_sc),
      Φ_sc j (fun e ↦ (η e).1 * U e) = Φ_sc j U := fun j η U ↦ by
    dsimp only [Φ_sc]
    congr 1
    funext e
    rw [map_mul, MonoidHom.mem_ker.mp (η e).2, one_mul]
  have hpt_mcuv : ∀ (j : Fin k) (W : Link4D (cube4 M) → G_sc),
      |relBoxCondExpect G_sc (s_G ∘ π_G) β M L_box (z j) (Φ_sc j) W -
        relBoxCondExpect G_sc (sheetTamedCoverPlaq F_sc π_G s_G β α) β M L_box (z j) (Φ_sc j) W| ≤
        4 * B_Φ *
          (mcRelBoxCondProbLFPiG F_sc F_faith s_G π_G δ_sc δ_lift β M L_box (z j) W +
            6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
              Real.exp (-(α * (δ_Z / 2)))) :=
    fun j W ↦ hmcuv hL hM (z j) hβ hα (hΦsc_cont j) (hΦsc_inv j) hB_Φ (fun U ↦ hΦ_le j _) W
  refine ⟨hpt_mcuv, ?_⟩
  let s_pull : G_sc → ℝ := s_G ∘ π_G
  let s_tamed : G_sc → ℝ := sheetTamedCoverPlaq F_sc π_G s_G β α
  have hs_pull : Continuous s_pull := hs_G.comp hπG_cont
  have hs_tamed : Continuous s_tamed := by
    have hs_F := (faithful_wilsonPlaq_laws F_sc).2.1
    have hnum : Continuous (fun u : G_sc ↦ Real.exp (α * F_sc.wilsonPlaq u)) :=
      Real.continuous_exp.comp (continuous_const.mul hs_F)
    have hden : Continuous (fun u : G_sc ↦
        ∑ z' : π_G.ker, Real.exp (α * F_sc.wilsonPlaq (z'.1⁻¹ * u))) :=
      continuous_finsetSum Finset.univ fun z' _ ↦
        Real.continuous_exp.comp
          (continuous_const.mul (hs_F.comp (continuous_const.mul continuous_id)))
    have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π_G α u := fun u ↦
      div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
    have hsw_c : Continuous (sheetWeight F_sc π_G α) :=
      hnum.div hden fun _ ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π_G.ker), Finset.mem_univ 1⟩).ne'
    have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π_G α u)) :=
      Real.continuousOn_log.comp_continuous hsw_c fun u ↦ (hsw_pos u).ne'
    dsimp only [s_tamed]
    unfold sheetTamedCoverPlaq
    exact hs_pull.add (continuous_const.mul hlog_c)
  have hpull_G : ymExpect4D G s_G β (cube4 M) (fun V ↦ ∏ j : Fin k, Φ_G j V) =
      ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U) :=
    (ymExpect4D_pullback_of_continuous_surjective π_G hπG_cont hπG_surj hs_G β (cube4 M)).2
      (fun V ↦ ∏ j : Fin k, Φ_G j V)
      (continuous_finsetProd _ fun j _ ↦ hΦG_cont j)
  let c : Fin k → ℝ := fun j ↦ relBoxCondExpect G_sc s_pull β M L_box (z j) (Φ_sc j) 1
  have hc_le : ∀ j : Fin k, |c j| ≤ B_Φ := fun j ↦ by
    have : IsProbabilityMeasure (relBoxHaar G_sc M L_box (z j)) := by
      unfold relBoxHaar; infer_instance
    have hp_c : Continuous (fun u_in : Subtype (relBoxLinkPred M L_box (z j)) → G_sc ↦
        wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1)) :=
      (continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_pull β).comp
        (continuous_pi fun e ↦ by
          unfold patchRelBoxLinks
          by_cases he : relBoxLinkPred M L_box (z j) e
          · simp only [he, ↓reduceDIte]
            exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L_box (z j)))
          · simp only [he, ↓reduceDIte]
            exact continuous_const)
    have hpatch_c : Continuous (fun u_in : Subtype (relBoxLinkPred M L_box (z j)) → G_sc ↦
        patchRelBoxLinks M L_box (z j) u_in 1) :=
      continuous_pi fun e ↦ by
        unfold patchRelBoxLinks
        by_cases he : relBoxLinkPred M L_box (z j) e
        · simp only [he, ↓reduceDIte]
          exact continuous_apply (⟨e, he⟩ : Subtype (relBoxLinkPred M L_box (z j)))
        · simp only [he, ↓reduceDIte]
          exact continuous_const
    have hZ_p : 0 < relBoxCondPartition G_sc s_pull β M L_box (z j) 1 := by
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hp_c.continuousOn
      have hint : Integrable
          (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1))
          (relBoxHaar G_sc M L_box (z j)) :=
        hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hm := integral_mono (integrable_const _) hint
        (fun u ↦ isMinOn_iff.mp hu₀ u (Set.mem_univ u))
      rw [integral_const, probReal_univ, one_smul] at hm
      exact lt_of_lt_of_le (Real.exp_pos _) hm
    dsimp only [c]
    unfold relBoxCondExpect
    rw [abs_div, abs_of_pos hZ_p, div_le_iff₀ hZ_p]
    have hφ_c := (hΦsc_cont j).comp hpatch_c
    have hint1 : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1) *
          Φ_sc j (patchRelBoxLinks M L_box (z j) u_in 1))
        (relBoxHaar G_sc M L_box (z j)) :=
      (hp_c.mul hφ_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable
        (fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1) * B_Φ)
        (relBoxHaar G_sc M L_box (z j)) :=
      (hp_c.mul (continuous_const : Continuous fun _ ↦ B_Φ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hn1 := norm_integral_le_integral_norm
      (f := fun u_in ↦ wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1) *
        Φ_sc j (patchRelBoxLinks M L_box (z j) u_in 1))
      (μ := relBoxHaar G_sc M L_box (z j))
    rw [Real.norm_eq_abs] at hn1
    have hn2 := integral_mono hint1.norm hint2 fun u_in ↦ by
      have hw_pos : 0 < wilsonBoltzmann4D s_pull β (patchRelBoxLinks M L_box (z j) u_in 1) :=
        Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
      exact mul_le_mul_of_nonneg_left (hΦ_le j _) hw_pos.le
    rw [integral_mul_const, mul_comm _ B_Φ] at hn2
    unfold relBoxCondPartition
    exact hn1.trans hn2
  have hpull_step : ∀ j : Fin k,
      ymExpect4D G_sc s_pull β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_pull β M L_box (z j) (Φ_sc j) W - c j|) ≤ ω_pull := by
    intro j
    have hCj_c := (continuous_relBoxCondExpect G_sc hs_pull β M L_box (z j) (hΦsc_cont j)).2
    have hle := Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G_sc hs_pull β (cube4 M)
      ((hCj_c.sub continuous_const).abs) (fun W ↦ by rw [abs_abs]; exact hosc_p j W 1)
    exact (le_abs_self _).trans hle
  let ε_mon : ℝ :=
    6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) * Real.exp (-(α * (δ_Z / 2)))
  let E_tamed : Fin k → ℝ := fun j ↦ 4 * B_Φ * (p_lf j + ε_mon) + ω_pull
  have htamed_step : ∀ j : Fin k,
      ymExpect4D G_sc s_tamed β (cube4 M)
        (fun W ↦ |relBoxCondExpect G_sc s_tamed β M L_box (z j) (Φ_sc j) W - c j|) ≤
        E_tamed j := by
    intro j
    set C_p := relBoxCondExpect G_sc s_pull β M L_box (z j) (Φ_sc j)
    set C_t := relBoxCondExpect G_sc s_tamed β M L_box (z j) (Φ_sc j)
    have hCp_c := (continuous_relBoxCondExpect G_sc hs_pull β M L_box (z j) (hΦsc_cont j)).2
    have hCt_c := (continuous_relBoxCondExpect G_sc hs_tamed β M L_box (z j) (hΦsc_cont j)).2
    have hZ_pos := wilsonPartition4D_pos G_sc hs_tamed β (cube4 M)
    have hBt_c := continuous_wilsonBoltzmann4D G_sc (N := cube4 M) hs_tamed β
    have hf1_c : Continuous (fun W ↦ |C_t W - c j|) := (hCt_c.sub continuous_const).abs
    have hf2_c : Continuous (fun W ↦ |C_p W - C_t W| + ω_pull) :=
      ((hCp_c.sub hCt_c).abs).add continuous_const
    have hmono : ymExpect4D G_sc s_tamed β (cube4 M) (fun W ↦ |C_t W - c j|) ≤
        ymExpect4D G_sc s_tamed β (cube4 M) (fun W ↦ |C_p W - C_t W| + ω_pull) := by
      unfold ymExpect4D
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      refine integral_mono
        ((hBt_c.mul hf1_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((hBt_c.mul hf2_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun W ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have htri := abs_sub_le (C_t W) (C_p W) (c j)
      rw [abs_sub_comm (C_t W) (C_p W)] at htri
      exact htri.trans (add_le_add le_rfl (hosc_p j W 1))
    have hadd_eq : ymExpect4D G_sc s_tamed β (cube4 M) (fun W ↦ |C_p W - C_t W| + ω_pull) =
        ymExpect4D G_sc s_tamed β (cube4 M) (fun W ↦ |C_p W - C_t W|) + ω_pull := by
      have hsub := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G_sc hs_tamed β (cube4 M)
        (F := fun W ↦ |C_p W - C_t W| + ω_pull) (F' := fun _ ↦ ω_pull)
        hf2_c continuous_const
      have hconst := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_tamed β (cube4 M)
        ω_pull
      have hdiff_fn : (fun x ↦ |C_p x - C_t x| + ω_pull - ω_pull) = fun x ↦ |C_p x - C_t x| :=
        funext fun _ ↦ add_sub_cancel_right _ _
      rw [hdiff_fn, hconst] at hsub
      linarith
    rw [hadd_eq] at hmono
    exact hmono.trans (add_le_add (htamed_lf j) le_rfl)
  have hb1 := prod_sub_const_prod_le_relBox_cc hs_pull β z hdisj Φ_sc hΦsc_cont hΦsc_loc
    hB_Φ (fun j U ↦ hΦ_le j _) c (fun _ ↦ ω_pull) hc_le hpull_step
  have hb2 := prod_sub_const_prod_le_relBox_cc hs_tamed β z hdisj Φ_sc hΦsc_cont hΦsc_loc
    hB_Φ (fun j U ↦ hΦ_le j _) c E_tamed hc_le htamed_step
  rw [hpull_G]
  have htri := abs_sub_le
    (ymExpect4D G_sc s_pull β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U))
    (∏ j : Fin k, c j)
    (ymExpect4D G_sc s_tamed β (cube4 M) (fun U ↦ ∏ j : Fin k, Φ_sc j U))
  rw [abs_sub_comm (∏ j : Fin k, c j)] at htri
  refine (htri.trans (add_le_add hb1 hb2)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [E_tamed, ε_mon]
  ring

/-- **`CC6a-CS` (`ymExpect4D_cauchy_schwarz_and_relBox_spectator_bound` — zero open hypotheses):**
    1. **Wilson Cauchy–Schwarz inequality:** For any compact group `G`, continuous `s : G → ℝ`,
       `β : ℝ`, `N : Fin 4 → ℕ`, and continuous `A, B : (Link4D N → G) → ℝ`,
       `|ymExpect4D G s β N (A * B)| ≤ sqrt(ymExpect4D G s β N (A^2)) *
       sqrt(ymExpect4D G s β N (B^2))`;
    2. **Spectator-sup-norm-free relative-box bound:** Whenever `G_ext` does not read
       `relBoxLinkPred M L_box z₀`,
       `|ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (Φ U - c))| ≤
         sqrt(ymExpect4D G s β (cube4 M) (G_ext^2)) *
         sqrt(ymExpect4D G s β (cube4 M) (fun W ↦ (relBoxCondExpect ... Φ W - c)^2))`,
       replacing `O(a_m^{-4(n-1)})` spectator sup-norms by `O(1)` off-diagonal `L^2` moments. -/
theorem ymExpect4D_cauchy_schwarz_and_relBox_spectator_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    (∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      {A B : (Link4D N → G) → ℝ}, Continuous A → Continuous B →
      |ymExpect4D G s β N (fun U ↦ A U * B U)| ≤
        Real.sqrt (ymExpect4D G s β N (fun U ↦ (A U) ^ 2)) *
          Real.sqrt (ymExpect4D G s β N (fun U ↦ (B U) ^ 2))) ∧
    (∀ {M L_box : ℕ} [NeZero M] (z₀ : Site4D (cube4 M))
      {G_ext Φ : (Link4D (cube4 M) → G) → ℝ} (c : ℝ),
      Continuous G_ext → Continuous Φ →
      (∀ U₁ U₂ : Link4D (cube4 M) → G,
        (∀ e : Link4D (cube4 M), ¬ relBoxLinkPred M L_box z₀ e → U₁ e = U₂ e) →
          G_ext U₁ = G_ext U₂) →
      |ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (Φ U - c))| ≤
        Real.sqrt (ymExpect4D G s β (cube4 M) (fun U ↦ (G_ext U) ^ 2)) *
          Real.sqrt (ymExpect4D G s β (cube4 M)
            (fun W ↦ (relBoxCondExpect G s β M L_box z₀ Φ W - c) ^ 2))) := by
  have hcs : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      {A B : (Link4D N → G) → ℝ}, Continuous A → Continuous B →
      |ymExpect4D G s β N (fun U ↦ A U * B U)| ≤
        Real.sqrt (ymExpect4D G s β N (fun U ↦ (A U) ^ 2)) *
          Real.sqrt (ymExpect4D G s β N (fun U ↦ (B U) ^ 2)) := by
    intro N _ A B hA hB
    have hZ_pos := wilsonPartition4D_pos G hs β N
    have hBw := continuous_wilsonBoltzmann4D G (N := N) hs β
    set EA := ymExpect4D G s β N (fun U ↦ (A U) ^ 2)
    set EB := ymExpect4D G s β N (fun U ↦ (B U) ^ 2)
    have hEA_nn : 0 ≤ EA := div_nonneg
      (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
    have hEB_nn : 0 ≤ EB := div_nonneg
      (integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ_pos.le
    have heps : ∀ ε : ℝ, 0 < ε →
        |ymExpect4D G s β N (fun U ↦ A U * B U)| ≤
          (Real.sqrt EA + ε) * (Real.sqrt EB + ε) := by
      intro ε hε
      set a := Real.sqrt EA + ε
      set b := Real.sqrt EB + ε
      have ha_pos : 0 < a := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have hb_pos : 0 < b := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
      have hab_pos : 0 < 2 * a * b := by positivity
      have hEA_le : EA ≤ a ^ 2 := by
        calc EA = (Real.sqrt EA) ^ 2 := (Real.sq_sqrt hEA_nn).symm
          _ ≤ (Real.sqrt EA + ε) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      have hEB_le : EB ≤ b ^ 2 := by
        calc EB = (Real.sqrt EB) ^ 2 := (Real.sq_sqrt hEB_nn).symm
          _ ≤ (Real.sqrt EB + ε) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
      have hint1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (A U * B U))
          (linkHaar4D G N) :=
        (hBw.mul (hA.mul hB)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintA : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (A U) ^ 2)
          (linkHaar4D G N) :=
        (hBw.mul (hA.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintB : Integrable (fun U ↦ wilsonBoltzmann4D s β U * (B U) ^ 2)
          (linkHaar4D G N) :=
        (hBw.mul (hB.pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable
          (fun U ↦ wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2))
          (linkHaar4D G N) :=
        ((hBw.mul ((continuous_const.mul (hA.pow 2)).add
          (continuous_const.mul (hB.pow 2))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpt_amgm : ∀ U : Link4D N → G,
          2 * a * b * |A U * B U| ≤ b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2 := fun U ↦ by
        rw [abs_mul]
        have hsq : 0 ≤ (b * |A U| - a * |B U|) ^ 2 := sq_nonneg _
        have ha2 : |A U| ^ 2 = (A U) ^ 2 := sq_abs _
        have hb2 : |B U| ^ 2 = (B U) ^ 2 := sq_abs _
        nlinarith [hsq, ha2, hb2]
      have hmul_ab : 2 * a * b * |ymExpect4D G s β N (fun U ↦ A U * B U)| ≤
          b ^ 2 * EA + a ^ 2 * EB := by
        unfold ymExpect4D
        rw [abs_div, abs_of_pos hZ_pos, ← mul_div_assoc]
        have hn1 := norm_integral_le_integral_norm
          (f := fun U ↦ wilsonBoltzmann4D s β U * (A U * B U)) (μ := linkHaar4D G N)
        rw [Real.norm_eq_abs] at hn1
        have hn2 : (2 * a * b) * ∫ U, |wilsonBoltzmann4D s β U * (A U * B U)| ∂(linkHaar4D G N) ≤
            ∫ U, wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2)
              ∂(linkHaar4D G N) := by
          rw [← integral_const_mul]
          refine integral_mono (hint1.norm.const_mul (2 * a * b)) hint2 fun U ↦ ?_
          dsimp only
          have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
          rw [abs_mul, abs_of_pos hw_pos]
          calc (2 * a * b) * (wilsonBoltzmann4D s β U * |A U * B U|)
              = wilsonBoltzmann4D s β U * (2 * a * b * |A U * B U|) := by ring
            _ ≤ wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2) :=
                mul_le_mul_of_nonneg_left (hpt_amgm U) hw_pos.le
        have hsplit_int :
            (∫ U, wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2)
              ∂(linkHaar4D G N)) / wilsonPartition4D G s β N =
              b ^ 2 * EA + a ^ 2 * EB := by
          have hfn : (fun U ↦ wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2)) =
              fun U ↦ b ^ 2 * (wilsonBoltzmann4D s β U * (A U) ^ 2) +
                a ^ 2 * (wilsonBoltzmann4D s β U * (B U) ^ 2) := funext fun _ ↦ by ring
          rw [hfn, integral_add (hintA.const_mul _) (hintB.const_mul _),
            integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]
          rfl
        calc (2 * a * b * |∫ U, wilsonBoltzmann4D s β U * (A U * B U) ∂(linkHaar4D G N)|) /
              wilsonPartition4D G s β N
            ≤ (2 * a * b * ∫ U, |wilsonBoltzmann4D s β U * (A U * B U)| ∂(linkHaar4D G N)) /
                wilsonPartition4D G s β N :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hab_pos.le) hZ_pos.le
          _ ≤ (∫ U, wilsonBoltzmann4D s β U * (b ^ 2 * (A U) ^ 2 + a ^ 2 * (B U) ^ 2)
                ∂(linkHaar4D G N)) / wilsonPartition4D G s β N :=
              div_le_div_of_nonneg_right hn2 hZ_pos.le
          _ = b ^ 2 * EA + a ^ 2 * EB := hsplit_int
      have hrhs_le : b ^ 2 * EA + a ^ 2 * EB ≤ (2 * a * b) * (a * b) := by
        have h1 : b ^ 2 * EA ≤ b ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hEA_le (sq_nonneg b)
        have h2 : a ^ 2 * EB ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hEB_le (sq_nonneg a)
        nlinarith [h1, h2]
      exact le_of_mul_le_mul_left (hmul_ab.trans hrhs_le) hab_pos
    have hseq : Tendsto (fun n : ℕ ↦ (Real.sqrt EA + 1 / ((n : ℝ) + 1)) *
        (Real.sqrt EB + 1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.sqrt EA * Real.sqrt EB)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ha_t := (tendsto_const_nhds (x := Real.sqrt EA)).add h0
      have hb_t := (tendsto_const_nhds (x := Real.sqrt EB)).add h0
      rw [add_zero] at ha_t hb_t
      exact ha_t.mul hb_t
    exact ge_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦
      heps (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by positivity)))
  refine ⟨hcs, fun {M L_box} _ z₀ {G_ext Φ} c hG_c hΦ_c hG_indep ↦ ?_⟩
  set C_z := relBoxCondExpect G s β M L_box z₀ Φ
  have hCz_c : Continuous C_z := (continuous_relBoxCondExpect G hs β M L_box z₀ hΦ_c).2
  have htow : ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * Φ U) =
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * C_z U) :=
    ymExpect4D_mul_relBoxCondExpect_eq G hs β z₀ (L := L_box) hG_c hΦ_c hG_indep
  have heq : ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (Φ U - c)) =
      ymExpect4D G s β (cube4 M) (fun U ↦ G_ext U * (C_z U - c)) := by
    have hs1 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
      (F := fun U ↦ G_ext U * Φ U) (F' := fun U ↦ G_ext U * c)
      (hG_c.mul hΦ_c) (hG_c.mul continuous_const)
    have hs2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β (cube4 M)
      (F := fun U ↦ G_ext U * C_z U) (F' := fun U ↦ G_ext U * c)
      (hG_c.mul hCz_c) (hG_c.mul continuous_const)
    have hf1 : (fun x ↦ G_ext x * Φ x - G_ext x * c) = fun x ↦ G_ext x * (Φ x - c) :=
      funext fun _ ↦ (mul_sub _ _ _).symm
    have hf2 : (fun x ↦ G_ext x * C_z x - G_ext x * c) = fun x ↦ G_ext x * (C_z x - c) :=
      funext fun _ ↦ (mul_sub _ _ _).symm
    rw [hf1] at hs1
    rw [hf2] at hs2
    rw [hs1, htow, ← hs2]
  rw [heq]
  exact hcs (cube4 M) hG_c (hCz_c.sub continuous_const)

/-- **`CC6b` (`hbridge2_of_plaqDistShell_duhamelCov_and_opMatch`):**
    Combines `QDBD3a` (`ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov`),
    `QCCD3a` (`plaqDistShell_card_le_and_duhamelCov_sum_le`), and the exact `n = 0` identity
    (`1 - 1 = 0`) to reduce the multi-channel `hbridge2` clause across all `FullChannelIdx4D`
    with **zero `M_m^4` torus-volume factor** to:
    1. `(d + 1) ^ (-6)`-weighted single-plaquette Duhamel covariance decay (`ε_cov m → 0`), and
    2. Purely-on-`(G_sc, F_sc.wilsonPlaq, β_sc m)` operator matching (`ε_op m → 0`). -/
theorem hbridge2_of_plaqDistShell_duhamelCov_and_opMatch
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) [Fintype π_G.ker]
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (δ_Z : ℝ) (q_ord : ℕ → ℕ)
    (c_amp : FullChannelIdx4D → ℝ) (p_uv : FullChannelIdx4D → ℕ)
    (φ_tamed ψ_sc : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hφ_tamed_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (φ_tamed α m z))
    (hshell_bII : ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ (ε_cov ε_op : ℕ → ℝ),
        (∀ m : ℕ, 0 ≤ ε_cov m) ∧
        Tendsto ε_cov atTop (𝓝 0) ∧ Tendsto ε_op atTop (𝓝 0) ∧
        (∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let _ : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          let α_m := freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m
          let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m α_m
          ∀ y ∈ offDiagShell4D n δ, y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            let x_y : Fin n → Site4D (cube4 M_m) := fun i ↦ idxSite (cube4 M_m) (cellIdx a_m n y i)
            ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 M_m),
              |duhamelActionCovPair (linkHaar4D G_sc (cube4 M_m))
                (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
                (wilsonAction4D s_tamed β_m)
                (fun U ↦ ∏ i : Fin n, φ_tamed (αs i) m (x_y i) U)
                (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
                  β_m α_m (β_sc m) (plaquetteHolonomy4D U p)) t| ≤
                ε_cov m / ((plaqMinSiteDist M_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
        (∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let _ : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          ∀ y ∈ offDiagShell4D n δ, y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε_op m))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let _ : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
          |latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
              β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (p_uv (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m := by
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun m ↦ ?_⟩
    dsimp only
    intro y _ _
    have hs_pull : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
      L.carrier.continuous_wilsonPlaq.comp hπG_cont
    have hs_F : Continuous F_sc.wilsonPlaq := (faithful_wilsonPlaq_laws F_sc).2.1
    let α_m := freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord 0) m
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq
      (twoLoopBetaSchedule G L β_cross δβ m) α_m
    have hs_tamed : Continuous s_tamed := by
      have hnum : Continuous (fun u : G_sc ↦ Real.exp (α_m * F_sc.wilsonPlaq u)) :=
        Real.continuous_exp.comp (continuous_const.mul hs_F)
      have hden : Continuous (fun u : G_sc ↦
          ∑ z' : π_G.ker, Real.exp (α_m * F_sc.wilsonPlaq (z'.1⁻¹ * u))) :=
        continuous_finsetSum Finset.univ fun z' _ ↦
          Real.continuous_exp.comp
            (continuous_const.mul (hs_F.comp (continuous_const.mul continuous_id)))
      have hsw_pos : ∀ u : G_sc, 0 < sheetWeight F_sc π_G α_m u := fun u ↦
        div_pos (Real.exp_pos _)
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_univ 1⟩)
      have hsw_c : Continuous (sheetWeight F_sc π_G α_m) :=
        hnum.div hden fun _ ↦
          (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨(1 : π_G.ker), Finset.mem_univ 1⟩).ne'
      have hlog_c : Continuous (fun u : G_sc ↦ Real.log (sheetWeight F_sc π_G α_m u)) :=
        Real.continuousOn_log.comp_continuous hsw_c fun u ↦ (hsw_pos u).ne'
      dsimp only [s_tamed]
      unfold sheetTamedCoverPlaq
      exact hs_pull.add (continuous_const.mul hlog_c)
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_tamed _ _ 1,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs_F _ _ 1, sub_self, abs_zero]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_pos : 0 < n := hn1
    obtain ⟨ε_cov, ε_op, hε_cov_nn, hε_cov0, hε_op0, hcov_ev, hop_ev⟩ := hshell_bII hn1 αs hδ
    let S_inf : ℝ := ∑' d : ℕ, ((2 * d + 1 : ℕ) : ℝ) ^ 4 / ((d + 1 : ℕ) : ℝ) ^ 6
    let ε_duh : ℕ → ℝ := fun m ↦ 6 * (n : ℝ) * S_inf * ε_cov m
    have hε_duh0 : Tendsto ε_duh atTop (𝓝 0) := by
      have hm := hε_cov0.const_mul (6 * (n : ℝ) * S_inf)
      rwa [mul_zero] at hm
    refine ⟨fun m ↦ ε_duh m + ε_op m, by simpa using hε_duh0.add hε_op0, ?_⟩
    have hs_pull : Continuous (L.carrier.wilsonPlaq ∘ π_G) :=
      L.carrier.continuous_wilsonPlaq.comp hπG_cont
    filter_upwards [hcov_ev, hop_ev] with m hm_cov hm_op
    dsimp only at hm_cov hm_op ⊢
    let M_m := twoLoopTorusSide M₁ K m
    have : NeZero M_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let a_m := twoLoopSpacing ℓ_conf M₁ m
    let β_m := twoLoopBetaSchedule G L β_cross δβ m
    let α_m := freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m
    let s_tamed := sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m α_m
    intro y hy_sh hy_bl
    let x_y : Fin n → Site4D (cube4 M_m) := fun i ↦ idxSite (cube4 M_m) (cellIdx a_m n y i)
    let Ψ_y : (Link4D (cube4 M_m) → G_sc) → ℝ := fun U ↦ ∏ i : Fin n, φ_tamed (αs i) m (x_y i) U
    have hΨ_cont : Continuous Ψ_y :=
      continuous_finsetProd Finset.univ fun i _ ↦ hφ_tamed_cont (αs i) m (x_y i)
    have hduh_eq : latticeMixedSiteCorr s_tamed β_m (cube4 M_m) a_m n
          (fun i ↦ φ_tamed (αs i) m) y -
        latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ φ_tamed (αs i) m) y =
        ∫ t in (0 : ℝ)..1, ∑ p : Plaquette4D (cube4 M_m),
          duhamelActionCovPair (linkHaar4D G_sc (cube4 M_m))
            (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
            (wilsonAction4D s_tamed β_m)
            Ψ_y
            (fun U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
              β_m α_m (β_sc m) (plaquetteHolonomy4D U p)) t :=
      ymExpect4D_sheetTamed_sub_faithful_eq_intervalIntegral_plaqCov F_sc π_G hs_pull
        β_m α_m (β_sc m) hΨ_cont
    have hduh_le : |latticeMixedSiteCorr s_tamed β_m (cube4 M_m) a_m n
          (fun i ↦ φ_tamed (αs i) m) y -
        latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ φ_tamed (αs i) m) y| ≤ ε_duh m := by
      rw [hduh_eq]
      exact plaqDistShell_card_le_and_duhamelCov_sum_le.2.2
        (Ω := Link4D (cube4 M_m) → G_sc)
        (linkHaar4D G_sc (cube4 M_m))
        (wilsonAction4D F_sc.wilsonPlaq (β_sc m))
        (wilsonAction4D s_tamed β_m)
        Ψ_y hn_pos x_y
        (fun p U ↦ bridgeIIPlaqActionDiff F_sc π_G L.carrier.wilsonPlaq
          β_m α_m (β_sc m) (plaquetteHolonomy4D U p))
        (hε_cov_nn m) (hm_cov y hy_sh hy_bl)
    exact (abs_sub_le _
      (latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
        (fun i ↦ φ_tamed (αs i) m) y) _).trans (add_le_add hduh_le (hm_op y hy_sh hy_bl))

/-- **`CC6c-1` (`hlayer3A_transfer_of_qccd_twoBridge`):**
    Welds `QCCD4a` (`quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov`) directly into the
    exact `hlayer3A_transfer` binder signature of `MGFW3a`, `J2`, and `CC4a` (where Bridge I is
    automatically discharged with `0 = 0` whenever `∀ z : π_G.ker, z = 1`, covering all `10`
    simply-connected families including chiral `Spin(4k)`). -/
theorem hlayer3A_transfer_of_qccd_twoBridge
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
    (hπG_cent : π_G.ker ≤ Subgroup.center G_sc) (hπG_ker_fin : (π_G.ker : Set G_sc).Finite)
    (hπG_haar : Measure.map π_G (probHaar G_sc) = probHaar G)
    (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π)
    (hπ_cent : π.ker ≤ Subgroup.center G_sc) (hπ_ker_fin : (π.ker : Set G_sc).Finite)
    (hπ_haar : Measure.map π (probHaar G_sc) = probHaar (carrierRange L))
    (hcompat : ∀ u : G_sc, π u = carrierOnto L (π_G u))
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hshell_twoBridge :
      let Δβ_1loop := hasenfratzOneLoopShift F_sc L π hπ_cont hπ_surj hπ_ker_fin
      let iFinKerG : Fintype π_G.ker := hπG_ker_fin.fintype
      let δ_Z := @centralKernelPlaqGap G_sc G _ _ _ _ _ d_sc F_sc π_G iFinKerG
      ∀ {ℓ_c : ℝ}, 0 < ℓ_c → ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ (L_box : ℕ) (α_seq : ℕ → ℝ),
          ((∃ z : π_G.ker, z ≠ 1) →
            ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
              ∃ ε_col : ℕ → ℝ, Tendsto ε_col atTop (𝓝 0) ∧
                ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                  y ∈ ballN n
                    ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_c M₁ m / 4) →
                  let β_G := twoLoopBetaSchedule G L β_cross δβ
                  let a_m := twoLoopSpacing ℓ_c M₁ m
                  let N_m := twoLoopTorusSide M₁ K m
                  let s_tamed :=
                    @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                      L.carrier.wilsonPlaq (β_G m) (α_seq m)
                  let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_c M₁) m
                  |siteCorr L.carrier.wilsonPlaq (β_G m) (cube4 N_m) a_m
                      (rescaledCubeField L.carrier Z_G (β_G m) (cube4 N_m)) n y -
                    siteCorr s_tamed (β_G m) (cube4 N_m) a_m
                      (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                        (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y| ≤
                    48 * ((L_box + 1 : ℕ) : ℝ) ^ 3 * ε_col m +
                      |Z_G| ^ n * (6 * (L_box : ℝ) ^ 4 * (@Fintype.card π_G.ker iFinKerG : ℝ) *
                        Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_c M₁)
                          (4 * n) m * (δ_Z / 2))))) ∧
          (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
            ∃ (ε_cov ε_op : ℕ → ℝ),
              (∀ m : ℕ, 0 ≤ ε_cov m) ∧
              Tendsto ε_cov atTop (𝓝 0) ∧ Tendsto ε_op atTop (𝓝 0) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_c M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_c M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_c M₁) m
                let φ_tamed : Site4D (cube4 N_m) → (Link4D (cube4 N_m) → G_sc) → ℝ :=
                  aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                    (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))
                let x_y : Fin n → Site4D (cube4 N_m) :=
                  fun i ↦ idxSite (cube4 N_m) (cellIdx a_m n y i)
                have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
                ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : Plaquette4D (cube4 N_m),
                  |duhamelActionCovPair (linkHaar4D G_sc (cube4 N_m))
                    (wilsonAction4D F_sc.wilsonPlaq β_sc)
                    (wilsonAction4D s_tamed (β_G m))
                    (fun U ↦ ∏ i : Fin n, φ_tamed (x_y i) U)
                    (fun U ↦ @bridgeIIPlaqActionDiff G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                      L.carrier.wilsonPlaq (β_G m) (α_seq m) β_sc
                      (plaquetteHolonomy4D U p)) t| ≤
                    ε_cov m / ((plaqMinSiteDist N_m x_y p + 1 : ℕ) : ℝ) ^ 6) ∧
              (∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
                y ∈ ballN n
                  ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_c M₁ m / 4) →
                let β_G := twoLoopBetaSchedule G L β_cross δβ
                let β_sc := killingCouplingRatio F_sc L * β_G m + Δβ_1loop
                let N_m := twoLoopTorusSide M₁ K m
                let a_m := twoLoopSpacing ℓ_c M₁ m
                let s_tamed :=
                  @sheetTamedCoverPlaq G_sc G _ _ _ d_sc F_sc π_G iFinKerG
                    L.carrier.wilsonPlaq (β_G m) (α_seq m)
                let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_c M₁) m
                let Z_sc :=
                  killingAmplitudeRatio F_sc L *
                    canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_c M₁) m
                |siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (aff Z_G (fieldMean s_tamed (β_G m) (cube4 N_m)
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G)))
                      (plaqCubeCellField (L.carrier.wilsonPlaq ∘ π_G))) n y -
                  siteCorr F_sc.wilsonPlaq β_sc (cube4 N_m) a_m
                    (faithfulRescaledCubeField F_sc Z_sc β_sc (cube4 N_m)) n y| ≤ ε_op m))) :
    ∃ Δβ_1loop : ℝ,
      ∀ {M₁ : ℕ} [NeZero M₁]
        {β_cross : ℝ}, 2 * oneLoopBetaSlope4D G L ≤ β_cross →
        ∀ {δβ : ℕ → ℝ}, (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) →
        Tendsto δβ atTop (𝓝 0) →
        ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G_sc F_sc.wilsonPlaq
            (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop)
            (dyadicConfBase M₁ m) ≤ 1 / 80) →
        ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
          ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
            ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
            ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
              y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
              let β_G := twoLoopBetaSchedule G L β_cross δβ m
              let β_sc := killingCouplingRatio F_sc L * β_G + Δβ_1loop
              let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
              let Z_sc := killingAmplitudeRatio F_sc L *
                canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
              |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
                siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc Z_sc β_sc
                    (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  obtain ⟨Δβ_1loop, hqccd⟩ := quotient_layer3A_of_s_tamed_collar_and_shell_plaqCov
    L_sc F_sc L π_G π hπG_cont hπG_surj hπG_cent hπG_ker_fin hπG_haar
    hπ_cont hπ_surj hπ_cent hπ_ker_fin hπ_haar hcompat hshell_twoBridge
  refine ⟨Δβ_1loop, fun {M₁} _ {β_cross} hβc {δβ} hδ_lo hδ_zero K hK_top hcold ↦ ?_⟩
  refine ⟨1, one_pos, fun {k} hk {δ} hδ _hδ1 ↦ ?_⟩
  exact hqccd hℓ hβc hδ_lo hδ_zero K hK_top hcold hk hδ

/-- **`CC6c-2` (`hlayer3A_transfer_of_faithful_pullback_unconditional` — zero open hypotheses):**
    Generalizes `IC2` (`identityCover_layer3A_transfer`) from `MonoidHom.id G` to **any**
    continuous surjective cover `π_G : G_sc →* G` whose `F_sc : FaithfulGaugeCarrier G_sc d_sc`
    satisfies `∀ u, F_sc.wilsonPlaq u = L.carrier.wilsonPlaq (π_G u)` and
    `F_sc.c_R = killingRatio L`: `hlayer3A_transfer` holds unconditionally at `Δβ_1loop = 0`
    (`r_UV_3A = 1`, `ε_seq = fun _ ↦ 0`). -/
theorem hlayer3A_transfer_of_faithful_pullback_unconditional
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (π_G : G_sc →* G) (hπG_cont : Continuous π_G) (hπG_surj : Function.Surjective π_G)
    (hplaq : ∀ u : G_sc, F_sc.wilsonPlaq u = L.carrier.wilsonPlaq (π_G u))
    (hcR : F_sc.c_R = killingRatio L)
    (ℓ_conf : ℝ) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (_hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (_hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (_hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (_hK_top : Tendsto K atTop atTop)
    (_hcold : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0)
        (dyadicConfBase M₁ m) ≤ 1 / 80) :
    ∃ r_UV_3A : ℝ, 0 < r_UV_3A ∧
      ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ → δ ≤ r_UV_3A →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          let β_G := twoLoopBetaSchedule G L β_cross δβ m
          let β_sc := killingCouplingRatio F_sc L * β_G + 0
          let Z_G := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
          let Z_sc := killingAmplitudeRatio F_sc L *
            canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
          |siteCorr L.carrier.wilsonPlaq β_G (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier Z_G β_G (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq β_sc (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc Z_sc β_sc
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
  have hc_one : killingCouplingRatio F_sc L = 1 := by
    unfold killingCouplingRatio
    rw [hcR, div_self (killingRatio_pos L).ne']
  have hd_eq : (d_sc : ℝ) = (L.repDim : ℝ) := by
    have h1 := hplaq 1
    rw [(faithful_wilsonPlaq_laws F_sc).2.2.2.2.1, map_one,
      Aperanton.Peristrophe.wilsonPlaq_one L.carrier] at h1
    exact h1
  have hρ_one : killingAmplitudeRatio F_sc L = 1 := by
    have hk : 0 < killingRatio L := killingRatio_pos L
    have hd : (0 : ℝ) < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two L.hrepDim)
    unfold killingAmplitudeRatio
    rw [hd_eq, hcR]
    exact div_self (mul_pos hd (pow_pos hk 2)).ne'
  refine ⟨1, one_pos, fun {k} _hk {δ} _hδ _hδ1 ↦
    ⟨fun _ ↦ 0, tendsto_const_nhds, Filter.Eventually.of_forall fun m y _ _ ↦ ?_⟩⟩
  let N_m := twoLoopTorusSide M₁ K m
  have : NeZero N_m := ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
  let a_m := twoLoopSpacing ℓ_conf M₁ m
  let β_m := twoLoopBetaSchedule G L β_cross δβ m
  let Z_m := canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m
  have hβ_eq : killingCouplingRatio F_sc L * β_m + 0 = β_m := by rw [hc_one, one_mul, add_zero]
  have hZ_eq : killingAmplitudeRatio F_sc L *
      canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m = Z_m := by
    rw [hρ_one, one_mul, hcR]
  have hs_eq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq ∘ π_G := funext hplaq
  have hp := ymExpect4D_pullback_of_continuous_surjective π_G hπG_cont hπG_surj
    L.carrier.continuous_wilsonPlaq β_m (cube4 N_m)
  have hmean_eq : fieldMean F_sc.wilsonPlaq β_m (cube4 N_m) (plaqCubeCellField F_sc.wilsonPlaq) =
      fieldMean L.carrier.wilsonPlaq β_m (cube4 N_m)
        (plaqCubeCellField L.carrier.wilsonPlaq) := by
    unfold fieldMean
    have hcube0 : plaqCubeCellField F_sc.wilsonPlaq (0 : Site4D (cube4 N_m)) =
        fun U ↦ plaqCubeCellField L.carrier.wilsonPlaq 0 (fun e ↦ π_G (U e)) := by
      funext U
      unfold plaqCubeCellField plaquetteHolonomy4D
      simp only [hplaq, map_mul, map_inv, map_one]
    rw [hcube0, hs_eq]
    exact (hp.2 (plaqCubeCellField L.carrier.wilsonPlaq 0)
      (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq 0)).symm
  have hfield_pull : ∀ (x : Site4D (cube4 N_m)) (U : Link4D (cube4 N_m) → G_sc),
      faithfulRescaledCubeField F_sc Z_m β_m (cube4 N_m) x U =
        rescaledCubeField L.carrier Z_m β_m (cube4 N_m) x (fun e ↦ π_G (U e)) := by
    intro x U
    unfold faithfulRescaledCubeField rescaledCubeField aff
    rw [hmean_eq]
    congr 2
    unfold plaqCubeCellField plaquetteHolonomy4D
    simp only [hplaq, map_mul, map_inv, map_one]
  have hcorr_eq : siteCorr L.carrier.wilsonPlaq β_m (cube4 N_m) a_m
        (rescaledCubeField L.carrier Z_m β_m (cube4 N_m)) k y =
      siteCorr F_sc.wilsonPlaq β_m (cube4 N_m) a_m
        (faithfulRescaledCubeField F_sc Z_m β_m (cube4 N_m)) k y := by
    unfold siteCorr siteCorrSites
    let σ : Fin k → Site4D (cube4 N_m) := fun i ↦ idxSite (cube4 N_m) (cellIdx a_m k y i)
    have hG_c : Continuous (fun V : Link4D (cube4 N_m) → G ↦
        ∏ i : Fin k, rescaledCubeField L.carrier Z_m β_m (cube4 N_m) (σ i) V) :=
      continuous_finsetProd Finset.univ fun i _ ↦ by
        unfold rescaledCubeField aff
        exact continuous_const.mul
          ((continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq (σ i)).sub
            continuous_const)
    have hp_prod := hp.2 _ hG_c
    rw [hs_eq]
    refine hp_prod.trans (congrArg (ymExpect4D G_sc (L.carrier.wilsonPlaq ∘ π_G) β_m (cube4 N_m))
      (funext fun U ↦ Finset.prod_congr rfl fun i _ ↦ (hfield_pull (σ i) U).symm))
  dsimp only
  rw [hβ_eq, hZ_eq, hcorr_eq, sub_self, abs_zero]

end

end Aperanton.CentralCoverClusterAndBridgeDischarge4D

