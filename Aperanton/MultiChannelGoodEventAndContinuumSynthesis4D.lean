/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
import Aperanton.MixCenteredCurvatureRenormTower4D

/-!
# Stage-4 Layer-3B Zero-`Set.univ` `G_good` Cover-to-Continuum Synthesis (`MCGS1`–`MCGS4`)

Unifies `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D` (`MCUV1`–`MCUV4`) with
`Aperanton.MultiChannelGlaserBoostAndOPE4D` (`MCG1`–`MCG4`) and
`Aperanton.MultiChannelLatticeUVAndCover4D` (`MCLU1`–`MCLU5`) in pure smeared gauge-invariant
field-algebra and `G_good` Duhamel-collar form with **zero `Set.univ` Duhamel assumptions**:

1. **Section 1 (`MCGS1`, Centered `274`-Tag Riemann-Subtracted `JW-1` Bridge & `hSub_symm`
   Layer-3B Upgrade):**
   - `mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog` (`MCGS1a`): bridges
     `mcFullyCenteredRenormTower4D`'s non-zero diagonal subtraction `c_curvQuad_sub` into
     `curvQuadCenteredSub` (`fieldMean_latticeCurvQuadRaw_symmetries`) and
     `curvQuad_channelState_symmetries_with_sub`, proving all three rank-4 Riemann symmetries
     alongside continuum `1`-point vanishing `S_mix 1 ![embedTag4D t] = 0`,
     `tubeFn_mixed 0 ![embedTag4D t] = 0`, and vacuum orthogonality
     `⟪Ω_f, ch (embedTag4D t) f⟫_ℂ = 0` across all `274` primary curvature tags.
   - `layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope` (`MCGS1b`): upgrades
     `layer3B_clayComplete_of_tensor_system_and_ward_ope` by replacing `c_curvQuad_sub = 0` with
     rank-4 Riemann subtraction symmetries `hSub_symm`.
2. **Section 2 (`MCGS2`, Unconditional State-Kernel `V₀` Discharge & Cover Reflection-Pair
   Excitation Bridge):**
   - `mcSystemTubeStateKernel0` & `mcSystemTubeStateKernel0_vanishes_and_seam_inner` (`MCGS2a`):
     constructs the system-level `1`-point forward-tube vector kernel in
     `OSHilbertC (mcOSData sys.hmc_os)` and proves compact-support boundary uniqueness and
     `seamJoin` inner-product factorization unconditionally.
   - `gns_channel_excited_of_cover_reflPair_twoPoint_pos` (`MCGS2b`): discharges `MCLU4a`'s
     abstract `V₀` witness so cover reflection-pair `2`-point positivity `0 < v₀` directly yields
     compactly supported vacuum-orthogonal `ch α f' ≠ 0`.
3. **Section 3 (`MCGS3`, Zero-`Set.univ` `G_good` Cover-to-Quotient Extraction & Rate-Free `SO(4)`
   `MCTensorSO4System` Constructor):**
   - `goodEvent_cover_to_quotient_schwinger_and_shell_growth` (`MCGS3a`): welds `MCUV1b`,
     `MCUV2c`, diagonal subsequence extraction (`MCLU5a`), and `MCLU2c` +
     `timeRefl_mix_of_asymptotic_cellRefl0` along `ν = ν₀ ∘ μ` with factored `(E0')` shell growth,
     contravariant permutation covariance `S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) =
     S_mix n αs F`, reality, `Θ_0` covariance, and transferred multi-channel OS mass gap.
   - `buildMCTensorSO4System_from_cover_so4_defect` (`MCGS3b`): constructs
     `MCTensorSO4System S S_mix θ_sign` from rate-free `SO(4)` cover defect vanishing `hrot_sc → 0`.
4. **Section 4 (`MCGS4`, Master Zero-`Set.univ` Layer-3B Synthesis & `Set.univ` vs `G_good`
   Collar Dichotomy):**
   - `layer3B_clayComplete_of_goodEvent_cover_uv_ward_and_ope` (`MCGS4a`): master Stage-4 Layer-3B
     synthesis inhabiting `ClayCompleteYangMills4D G L` and
     `ClayCompleteFaithfulYangMills4D G F_faith` from measurable `G_good` Duhamel collar decay,
     two-bridge cover matching, rate-free `SO(4)` defect vanishing, lattice stress-divergence
     vanishing, cover reflection-pair positivity, and discrete `latticeMixedSiteCorr` OPE bounds.
   - `goodEvent_empty_tail_vs_setUniv_collar_dichotomy` (`MCGS4b`, zero open hypotheses): proves
     `ymExpect4D ... ((Set.univ)ᶜ.indicator 1) = 0` while any rough exterior configuration
     `W_rough ∉ G_good` with `c₀ / (r + 2)^2` collar amplitude refutes the uniform `Set.univ`
     `(r + 2)^{-7}` bound at large `r` yet satisfies `G_good`-restricted collar decay vacuously.

## What this file does not prove

- `MCGS1a` (part 1), `MCGS2a`, and `MCGS4b` hold with zero open lattice-dynamics hypotheses;
  `MCGS4a` (`layer3B_clayComplete_of_goodEvent_cover_uv_ward_and_ope`) retires `Set.univ` Duhamel
  collar bounds (`MCUV1b`), retires `hSub_zero : c_curvQuad_sub = 0` (`MCGS1`), and retires the
  abstract `V₀` state-kernel witness (`MCGS2`), while taking scalar continuum/AF inputs (`S`,
  `hlaws`, `hconv_G`, `ho4`, `hreal`, `hEuclid`, `hgap`, `hSchw1_zero`, `hUrs`, `hLat_af_ν₀`),
  measurable small-field `G_good` Duhamel collar covariance decay (`hcov_good`) and large-field
  tail (`hlf_mc`) on `(G_sc, F_sc)`, local relative-box / Bridge-II decay (`hbridge1_loc`,
  `hbridge2`, `hdiff_refl`, `hrefl_sc_asymp`), cover multi-channel OS gap (`hgapE`), rate-free
  `SO(4)` defect vanishing (`hrot_sc → 0`), lattice symmetric stress-divergence defect vanishing
  (`hward_G → 0`), compact-product Noether normalization (`hLocal_noether`), cover reflection-pair
  `2`-point positivity and filtration witnesses, and discrete `latticeMixedSiteCorr` OPE kernel
  bounds (`hsite_ope_sc`) as explicit hypotheses.
- Changed 2026-11-28 (section 9C of the Clay-synthesis stake page). Before this date the
  excited-channel hypothesis `hSpec_witnesses` of `MCGS4a` was asked of every
  mixed system over the limit. That form is refuted by a degenerate system, so the hypotheses
  of `MCGS4a` could not all hold. It is now asked only of a mixed family that is a limit of
  the lattice channel functionals along `ν₀ ∘ μ` (`IsQuotientMixedLatticeLimitAlong`). No
  hypothesis is proved by this change.
- Changed 2026-11-28 (sections 9H and 9I of the Clay-synthesis stake page). The tower of
  `MCGS4a` is `mcMixCenteredRenormTower4D`, which keeps the curvature mixing of the base tower
  (before: `mcFullyCenteredRenormTower4D`, which sets it to zero), and `MCGS4a` takes the index
  symmetries of that mixing (`hMix_symm`); `MCGS1b` takes `hMix_symm` in place of `hMix_zero`.
  Each is at least as general as before. No hypothesis is proved by this change.
- `(UNB)` is not proved. The four-dimensional continuum Yang-Mills mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.GaugeCurvatureDualAndStress4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LorentzForwardTube4D Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.L1Translates (trS)
open Aperanton.OSPoincareAndTube4D Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.OffDiagTimeGap Aperanton.OffDiagBoostCurves
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVMultiscaleCollarAndSymanzikAF4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.QuotientMonopoleAndTwistDecoupling4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.MixCenteredCurvatureRenormTower4D

noncomputable section

/-! ## Section 1 (`MCGS1`): Centered `274`-Tag Riemann-Subtracted `JW-1` Bridge & `hSub_symm`
Layer-3B Upgrade -/

/-- **`MCGS1a` (`mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog`):**
    Bridges `MCUV4a`'s `mcFullyCenteredRenormTower4D`
    (`c_curvQuad_sub = Z * fieldMean(curvQuadRaw)`)
    into `MCGBO`'s `curvQuadCenteredSub` and `curvQuad_channelState_symmetries_with_sub`:
    1. Proves unconditionally at every finite spacing `m` that `P_ctr.c_trace_sub = 0`,
       `P_ctr.curvQuadMix = 0`, `P_ctr.c_curvQuad_trace = 0`, `P_ctr.c_curvQuad_sub` equals
       `curvQuadCenteredSub`, and `P_ctr.c_curvQuad_sub` obeys all three rank-4 Riemann index
       symmetries whenever `base.Z_curvQuad` is symmetric;
    2. Proves in any continuum limit `S_mix` with forward-tube bridge that `mcGNSChannelState`
       satisfies all three rank-4 `curvQuad` Riemann symmetries while every primary tag
       `t : CurvatureChannelTag4D` (`274` tags) has `S_mix 1 ![embedTag4D t] = 0`,
       `tubeFn_mixed 0 ![embedTag4D t] = 0`, and `⟪Ω_f, ch (embedTag4D t) f⟫_ℂ = 0`. -/
theorem mcFullyCenteredRenormTower_curvQuad_sub_and_vac_orthog
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (β_lat : ℕ → ℝ) (base : CurvatureRenormTower4D)
    (hZ_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base.Z_curvQuad j i k l m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad i j l k m = base.Z_curvQuad i j k l m ∧
      base.Z_curvQuad k l i j m = base.Z_curvQuad i j k l m) :
    let P_ctr := mcFullyCenteredRenormTower4D C N_lat β_lat base
    ((∀ m : ℕ, P_ctr.c_trace_sub m = 0) ∧
      (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
        P_ctr.curvQuadMix i j k l m a b c d' = 0) ∧
      (∀ (i j k l : Fin 4) (m : ℕ), P_ctr.c_curvQuad_trace i j k l m = 0) ∧
      (∀ (i j k l : Fin 4) (m : ℕ),
        P_ctr.c_curvQuad_sub i j k l m =
          curvQuadCenteredSub C (β_lat m) (N_lat m)
            (fun a b c d' ↦ base.Z_curvQuad a b c d' m) i j k l) ∧
      (∀ (i j k l : Fin 4) (m : ℕ),
        P_ctr.c_curvQuad_sub j i k l m = -P_ctr.c_curvQuad_sub i j k l m ∧
        P_ctr.c_curvQuad_sub i j l k m = -P_ctr.c_curvQuad_sub i j k l m ∧
        P_ctr.c_curvQuad_sub k l i j m = P_ctr.c_curvQuad_sub i j k l m)) ∧
    (∀ (a_lat : ℕ → ℝ)
      (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ),
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_0pp m x)) →
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
        ymExpect4D G C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (φ_0pp m x) = 0) →
      ∀ (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ),
        (∀ s, ‖wickPhase_inr s‖ = 1) →
        ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun m : ℕ ↦
              latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (αs r) m) F_s.1)
              atTop (𝓝 (S_mix n αs F_s))) →
          ∀ (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
            (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
              DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
            (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
              HasBoundedImTubePolyBound m (tubeFn_mixed m αs)),
            (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
              (F_s : OffDiagSchwartzSubmodule (m + 1)),
              (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 →
                ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
              (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) *
                  S_mix (m + 1) αs F_s =
                ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn_mixed m αs (wickDiff m x)) →
            ∀ (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)),
              let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
              let ch := mcGNSChannelState W_mix hpos_W
              let Ω_f := mcGNSVacuum W_mix hpos_W
              ((∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad j i k l)) =
                    -ch (embedTag4D (.curvQuad i j k l))) ∧
                (∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad i j l k)) =
                    -ch (embedTag4D (.curvQuad i j k l))) ∧
                (∀ i j k l : Fin 4,
                  ch (embedTag4D (.curvQuad k l i j)) =
                    ch (embedTag4D (.curvQuad i j k l)))) ∧
              (∀ t : CurvatureChannelTag4D,
                (∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![embedTag4D t] F_s = 0) ∧
                (∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![embedTag4D t] ζ = 0) ∧
                (∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω_f, ch (embedTag4D t) f⟫_ℂ = 0))) := by
  intro P_ctr
  have hsub_def : ∀ (i j k l : Fin 4) (m : ℕ),
      P_ctr.c_curvQuad_sub i j k l m =
        curvQuadCenteredSub C (β_lat m) (N_lat m)
          (fun a b c d' ↦ base.Z_curvQuad a b c d' m) i j k l :=
    fun _ _ _ _ _ ↦ rfl
  have hsub_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      P_ctr.c_curvQuad_sub j i k l m = -P_ctr.c_curvQuad_sub i j k l m ∧
      P_ctr.c_curvQuad_sub i j l k m = -P_ctr.c_curvQuad_sub i j k l m ∧
      P_ctr.c_curvQuad_sub k l i j m = P_ctr.c_curvQuad_sub i j k l m := by
    intro i j k l m
    have hfm := fieldMean_latticeCurvQuadRaw_symmetries C (β_lat m) (N_lat m)
      (fun a b c d' ↦ base.Z_curvQuad a b c d' m)
      (fun a b c d' ↦ hZ_symm a b c d' m) i j k l
    exact ⟨hfm.1, hfm.2.1, hfm.2.2.1⟩
  refine ⟨⟨fun _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, hsub_def, hsub_symm⟩, ?_⟩
  intro a_lat φ_0pp hφ_cont hφ_mean0 wickPhase_inr hw_norm S_mix hLat_mix
    tubeFn_mixed hHolo hPoly hBridge hpos_W
  have hcurv_ch := curvQuad_channelState_symmetries_with_sub C R_aux N_lat a_lat β_lat φ_0pp
    P_ctr hZ_symm (fun _ _ _ _ _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (fun _ _ _ _ _ ↦ rfl) hsub_symm
    wickPhase_inr hw_norm S_mix hLat_mix tubeFn_mixed hHolo hPoly hBridge hpos_W
  have hexp0 := (mcFullyCenteredRenormTower_primary_expect_eq_zero C R_aux N_lat β_lat base
    φ_0pp hφ_cont hφ_mean0).2.2.1
  refine ⟨hcurv_ch, fun t ↦ ?_⟩
  have hS1_zero : ∀ F_s : OffDiagSchwartzSubmodule 1, S_mix 1 ![embedTag4D t] F_s = 0 := by
    intro F_s
    have hlat0 : ∀ m : ℕ,
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 1
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (![embedTag4D t] r) m) F_s.1 =
          0 := by
      intro m
      rw [latticeMixedSchwinger_apply_siteCorr]
      have hcorr0 : ∀ y : SpacetimeN 1,
          latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) 1
            (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P_ctr (![embedTag4D t] r) m) y =
            0 := by
        intro y
        unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
        exact hexp0 t m _
      simp_rw [hcorr0, Complex.ofReal_zero, mul_zero, integral_zero]
    exact tendsto_nhds_unique (hLat_mix 1 ![embedTag4D t] F_s)
      (tendsto_const_nhds.congr fun m ↦ (hlat0 m).symm)
  have hT0_zero : ∀ ζ : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![embedTag4D t] ζ = 0 := by
    intro ζ
    refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero (hHolo 0 ![embedTag4D t])
      (fun G_s {_τ₀} _hτ₀ _hgap ↦ ?_) ζ (fun j ↦ j.elim0)
    have hb := hBridge 0 ![embedTag4D t] G_s (fun _ _ j ↦ j.elim0)
    rw [hS1_zero G_s, mul_zero] at hb
    exact hb.symm
  have hW1_zero : ∀ F : SchwartzMap (SpacetimeN 1) ℂ,
      boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 1 ![embedTag4D t] F = 0 := by
    intro F
    have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
      0 ![embedTag4D t] timeAxisEta timeAxisEta_mem_forwardCone4D F
    have hev0 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN 1, F x *
          tubeFn_mixed 0 ![embedTag4D t] (minkowskiTubeDiff 0 timeAxisEta ε x)) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp_rw [hT0_zero _, mul_zero, integral_zero]
    exact tendsto_nhds_unique hbdry (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  refine ⟨hS1_zero, hT0_zero, fun f ↦ ?_⟩
  let f1 := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  change ⟪mcGNSVacuum _ hpos_W, mcGNSState _ hpos_W 1 ![embedTag4D t] f1⟫_ℂ = 0
  have hvac : mcGNSVacuum _ hpos_W =
      mcGNSState _ hpos_W 0 Fin.elim0
        (schwartzProdOfCpt 0 1 Fin.elim0 one_pos (fun k ↦ Fin.elim0 k)) := by
    rw [mcGNSState_zero]
    have h1 : schwartzProdOfCpt 0 1 Fin.elim0 one_pos (fun k ↦ Fin.elim0 k) 0 = 1 := by
      rw [schwartzProdOfCpt_apply]; simp
    rw [h1, one_smul]
  rw [hvac, mcGNSState_inner_general]
  have hα : Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k)) ![embedTag4D t] =
      ![embedTag4D t] := by
    funext k; fin_cases k; rfl
  rw [hα]
  exact hW1_zero _

/-- **`MCGS0-re` (`quotientLimit_im_eq_zero_of_conv`), added 2026-11-28.** A family that is the
    limit of the lattice Schwinger functionals of the quotient carrier along `ν₀` is real on real
    test functions: each lattice functional is (`latticeSchwinger_im_eq_zero`), and the imaginary
    part is continuous. With this the hypothesis `hreal` of `MCGS4a` and of its successors is
    derived from their hypothesis `hconv_G` and is no longer asked. -/
theorem quotientLimit_im_eq_zero_of_conv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ} {K : ℕ → ℕ} {ν₀ : ℕ → ℕ}
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) :
    ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 := by
  intro n F_s hF
  have him := (Complex.continuous_im.tendsto (S n F_s)).comp (hconv_G n F_s)
  refine tendsto_nhds_unique him (tendsto_const_nhds.congr fun k ↦ ?_)
  exact (Aperanton.RungSchwingerLimit.latticeSchwinger_im_eq_zero _ _ _ _ _ n F_s.1 hF).symm

/-- **`MCGS0-one` (`quotientLimit_onePoint_eq_zero_of_conv`), added 2026-11-28.** A family that is
    the limit of the lattice Schwinger functionals of the centred rescaled cube field of the
    quotient carrier along `ν₀` has the zero one-point functional: each lattice one-point
    functional is zero (`rescaledCubeField_latticeSchwinger_one_eq_zero`). With this the
    hypothesis `hSchw1_zero` of `MCGS4a` and of its successors is derived from their hypothesis
    `hconv_G` and is no longer asked. -/
theorem quotientLimit_onePoint_eq_zero_of_conv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} {δβ : ℕ → ℝ} {K : ℕ → ℕ} {ν₀ : ℕ → ℕ}
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s))) :
    ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) := by
  intro f₁
  have h0 : S 1 f₁ = 0 := tendsto_nhds_unique (hconv_G 1 f₁)
    (tendsto_const_nhds.congr fun k ↦
      (rescaledCubeField_latticeSchwinger_one_eq_zero L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
        (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
        (twoLoopSpacing ℓ_conf M₁ (ν₀ k)) (twoLoopTorusSide M₁ K (ν₀ k)) f₁.1).symm)
  rw [h0, zero_mul]

/-- **`MCGS1b` (`layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope`):**
    Upgrades `layer3B_clayComplete_of_tensor_system_and_ward_ope` (`MCGBO`) by replacing
    `hSub_zero : renorm.c_curvQuad_sub = 0` with rank-4 Riemann subtraction symmetries
    `hSub_symm` (supplied unconditionally on `mcFullyCenteredRenormTower4D` by `MCGS1a`),
    inhabiting both `ClayCompleteYangMills4D G L` and
    `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (twoLoopBetaSchedule G L β_cross δβ (ν k))
              (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (renorm : CurvatureRenormTower4D)
    (hc_sub_zero : ∀ k : ℕ, renorm.c_trace_sub k = 0)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.Z_curvQuad j i k l k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad i j l k k_idx = renorm.Z_curvQuad i j k l k_idx ∧
      renorm.Z_curvQuad k l i j k_idx = renorm.Z_curvQuad i j k l k_idx)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      renorm.curvQuadMix j i k l m b a c d' = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix i j l k m a b d' c = renorm.curvQuadMix i j k l m a b c d' ∧
      renorm.curvQuadMix k l i j m c d' a b = renorm.curvQuadMix i j k l m a b c d')
    (hTr_zero : ∀ i j k l k_idx, renorm.c_curvQuad_trace i j k l k_idx = 0)
    (hSub_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      renorm.c_curvQuad_sub j i k l k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub i j l k k_idx = -renorm.c_curvQuad_sub i j k l k_idx ∧
      renorm.c_curvQuad_sub k l i j k_idx = renorm.c_curvQuad_sub i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k)))
          (twoLoopSpacing ℓ_conf M₀ (ν k)) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ twoLoopTorusSide M₀ K (ν j))
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
              (twoLoopBetaSchedule G L β_cross δβ (ν j))
              (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop,
        ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((twoLoopTorusSide M₀ K (ν k) : ℝ) *
              twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq
            (twoLoopBetaSchedule G L β_cross δβ (ν k))
            (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep
              (fun j ↦ twoLoopTorusSide M₀ K (ν j))
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (twoLoopBetaSchedule G L β_cross δβ (ν j))
                (cube4 (twoLoopTorusSide M₀ K (ν j)))) renorm (αs r) k) y| ≤
            M_shell n αs δ)
    (hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    {Δ_full : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hgap_mc : Aperanton.W4Bridge.OSHasMassGap (mcOSData sys.hmc_os) Δ_full)
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (hExcited_curvQuad_weyl :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (i j k l : Fin 4) (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.curvQuad i j k l)) f⟫_ℂ = 0 ∧
        ∀ (c₀ c₁ : ℂ) (c₂ : Fin 4 → Fin 4 → ℂ),
          ch (embedTag4D (.curvQuad i j k l)) f ≠
            c₀ • ch (embedTag4D .scalar0pp) f +
              c₁ • ch (embedTag4D .pseudoscalar0mp) f +
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4, c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
    (hExcited_pseudoscalar0mp :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D .pseudoscalar0mp) f⟫_ℂ = 0 ∧
        ch (embedTag4D .pseudoscalar0mp) f ≠ 0)
    (hExcited_stress01 :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        ⟪Ω_f, ch (embedTag4D (.stress2pp 0 1)) f⟫_ℂ = 0 ∧
        ch (embedTag4D (.stress2pp 0 1)) f ≠ 0)
    (hPoly_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧
          ch (embedPoly4D w) f ≠ 0)
    (q_norm : ℕ)
    (hLoopPoly_norm_upper :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖ch (embedLoopPoly4D p) f - ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
    (hLoopPoly_norm_lower :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖)
    (hDim_filtration_unbounded :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ D : ℕ,
        ∃ (w : Fin D → DisplacedPlaqMonomial4D) (p : Fin D → ClosedLoopPoly4D)
          (f : Fin D → SchwartzMap Spacetime4 ℂ),
          (∀ i : Fin D, IsProperPlaqWord4D (w i)) ∧
          (∀ i : Fin D, IsNontrivialClosedLoopPoly4D L.carrier.rep (p i)) ∧
          (∀ i : Fin D,
            D ≤ fullChanDim4D (embedPoly4D (w i)) ∧ D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
          (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
          LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)))
    (hLocal_noether :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
            (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (remConst : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ)
    (hOPE_remainder :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ : ℝ)
        (f_left f_right : SchwartzMap Spacetime4 ℂ)
        (g : Fin n → SchwartzMap Spacetime4 ℂ)
        (F_ab : OffDiagSchwartzSubmodule (n + 2))
        (F_spec : OffDiagSchwartzSubmodule n)
        (F_center : OffDiagSchwartzSubmodule (n + 1)),
        0 < δ_spec →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        (∀ u : Spacetime4, f_left u ≠ 0 →
          euclidNormSq4 (u - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ v : Spacetime4, f_right v ≠ 0 →
          euclidNormSq4 (v - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2) →
        (∀ (j : Fin n) (y : Spacetime4), g j y ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y - x₀)) →
        (∀ (i j : Fin n), i ≠ j → ∀ y₁ y₂ : Spacetime4,
          g i y₁ ≠ 0 → g j y₂ ≠ 0 → δ_spec ^ 2 ≤ euclidNormSq4 (y₁ - y₂)) →
        (∀ x : SpacetimeN (n + 2),
          F_ab.1 x = f_left (x 0) * f_right (x 1) * ∏ j : Fin n, g j (x j.succ.succ)) →
        (∀ y : SpacetimeN n, F_spec.1 y = ∏ j : Fin n, g j (y j)) →
        (∀ y : SpacetimeN (n + 1),
          F_center.1 y = f_left (y 0 + (1 / 2 : ℝ) • z) * ∏ j : Fin n, g j (y j.succ)) →
        let cid : Spacetime4 → ℂ :=
          if a = .scalar0pp ∧ b = .scalar0pp then
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
              (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
                (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G)
              (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₀)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν) hconv_G
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  have hN_pos : ∀ k : ℕ, 0 < N_sub k := fun k ↦ twoLoopTorusSide_pos hM₀ K (ν k)
  have : ∀ k : ℕ, NeZero (N_sub k) := fun k ↦ ⟨(hN_pos k).ne'⟩
  have ha_pos : ∀ k : ℕ, 0 < a_sub k := fun k ↦ (twoLoopSpacing_properties hℓ hM₀).1 (ν k)
  have ha_zero : Tendsto a_sub atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₀).2.2.2.comp hν.tendsto_atTop
  have hIR : Tendsto (fun k : ℕ ↦ (N_sub k : ℝ) * a_sub k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2.comp hν.tendsto_atTop
  have hβ_pos : ∀ k : ℕ, 0 < β_sub k :=
    fun k ↦ (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 (ν k)
  have hβ_top : Tendsto β_sub atTop atTop :=
    (twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.2.comp hν.tendsto_atTop
  have hφ_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (g : Site4D (cube4 (N_sub k)) → G) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_sub k x U :=
    fun k x g U ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun k x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hΛ_pos := transmutedLambdaYM_pos G L hℓ hM₀ β_cross
  have hTwoLoop := (twoLoopBetaSchedule_subseq_asymptotics G L hℓ hM₀ β_cross hδ_zero hν).1
  let core := groundedCore_of_offDiagLimit N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap
  let base : GroundedYangMills4D G L :=
    { core with
      hPos_variance := hEuclid.2.2.2.2.2.2.2
      hExcited_nonempty := onePoint_laplace_schwartz_excited hC₀ hlaws ho4 hreal
        hEuclid.2.2.2.2.2.2.2
      hUrsell4_ne_zero := hUrs }
  let jw2_af := shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF L N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap hSchw1_zero hΛ_pos hc_AF hTwoLoop hLat_af
  let wickPhase_inr := canonicalWickPhaseInr θ_sign
  have hWick_norm := canonicalWickPhaseInr_norm θ_sign
  let tubeFn := mcSystemTubeKernel sys hTimeRefl
  have hHolo := mcSystemTubeKernel_differentiableOn sys hTimeRefl
  have hPoly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl
  have hScalar := mcSystemTubeKernel_scalar_eq sys hTimeRefl hC₀ hlaws ho4 hreal
  have hBridge := mcSystemTubeKernel_bridge sys hTimeRefl
  have hLoc := mc_boundaryDist_locality sys hHolo hPoly hBridge
  obtain ⟨hPseudo, hStress, hCurv_so4⟩ := pseudo_stress_curv_wick_so4 sys hHolo hBridge
  have hpos_W := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  have hCurv := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm hZ_curv_symm hMix_symm hTr_zero hSub_symm wickPhase_inr hWick_norm
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm wickPhase_inr S_mix hLat_mix hSO3_sp tubeFn hHolo hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm hc_sub_zero hz_tr_ne hZ_tr_lim wickPhase_inr S_mix hLat_mix tubeFn
    hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm wickPhase_inr hWick_norm
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly hScalar hBridge hLoc hPseudo hStress
    hCurv_so4 hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm wickPhase_inr S_mix hLat_mix tubeFn hHolo hPoly hBridge
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      pair.1.channelState (pair.1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly pair.1 hAnom.1 hAnom.2
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hNoether_pair :
      ∀ (r s : ℕ) (αs : Fin r → pair.1.ChannelIdx) (βs : Fin s → pair.1.ChannelIdx)
        {R₀ : ℝ} (hR₀ : 0 < R₀)
        (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
        (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
        (ν_dir : Fin 4),
        let φ_g := pair.1.mixedState r αs (schwartzProdOfCpt r R₀ f hR₀ hf)
        let ψ_g := pair.1.mixedState s βs (schwartzProdOfCpt s R₀ g hR₀ hg)
        Tendsto (fun R_idx : ℕ ↦
          ⟪φ_g, stressBorchersOp pair.1 0 ν_dir (canonicalSpatialCutoffSeq R_idx)
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ)
          atTop
          (𝓝 ⟪φ_g, P_borchers pair.1 ν_dir
            ⟨ψ_g, mixedState_mem_D_borchers pair.1 s βs _⟩⟫_ℂ) := by
    intro r s αs βs R₀ hR₀ f g hf hg ν_dir
    dsimp only
    simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
    exact hLocal_noether r s αs βs hR₀ f g hf hg ν_dir
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder pair.1 pair.2 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom.2 hStress00_nonzero hNoether_pair
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := pair.1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound remConst hOPE_remainder
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := pair.1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := pair.2 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  exact ⟨⟨Q⟩,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm.Z_auxLoop
       hZ_faithfulLoop_pos := renorm.hZ_auxLoop_pos
       faithfulLoopMix := renorm.auxLoopMix
       c_faithfulLoop := renorm.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩⟩

/-! ## Section 2 (`MCGS2`): Unconditional State-Kernel `V₀` Discharge & Cover Reflection-Pair
Excitation Bridge -/

/-- System-level `1`-point forward-tube vector kernel `mcSystemTubeStateKernel0` in
    `OSHilbertC (mcOSData sys.hmc_os)`. -/
def mcSystemTubeStateKernel0
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α : FullChannelIdx4D) :
    (Fin 1 → Fin 4 → ℂ) → OSHilbertC (mcOSData sys.hmc_os) :=
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  let hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  let hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  let hV := mcSpaceOpC_laws sys.hmc_os w
  mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix w hw_norm hw_dual
    sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2
    (mc_coneDecay sys) 0 ![α]

private lemma timeVec_mem_forwardCone4D_mcgs {t : ℝ} (ht : 0 < t) :
    timeVec t ∈ ForwardCone4D := by
  refine ⟨by simp [timeVec, ht], ?_⟩
  unfold minkowskiSq4 timeVec
  simp [sq_pos_of_pos ht]

private lemma integrable_one_add_norm_pow_sp1_mcgs (M : ℕ) (g : SchwartzMap (SpacetimeN 1) ℂ) :
    Integrable (fun x : SpacetimeN 1 ↦ ‖g x‖ * (1 + ‖x‖) ^ M) volume := by
  let deg : ℕ := 5
  let N_sem : ℕ := deg + M
  let S_sem : ℝ := (2 : ℝ) ^ N_sem *
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) g
  have hdom : Integrable (fun x : SpacetimeN 1 ↦ S_sem * (1 + ‖x‖) ^ (-(deg : ℝ))) volume := by
    have hd : (4 : ℝ) < (deg : ℝ) := by dsimp [deg]; norm_num
    have hfin : Module.finrank ℝ (SpacetimeN 1) < (deg : ℝ) := by
      have hfr : Module.finrank ℝ (SpacetimeN 1) = 4 := by
        simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
      rw [hfr]; exact hd
    exact (integrable_one_add_norm hfin).const_mul S_sem
  have hmeas : AEStronglyMeasurable (fun x : SpacetimeN 1 ↦ ‖g x‖ * (1 + ‖x‖) ^ M) volume :=
    (g.continuous.norm.mul ((continuous_const.add continuous_norm).pow M)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
  have hrew : ‖g x‖ * (1 + ‖x‖) ^ M * (1 + ‖x‖) ^ deg = (1 + ‖x‖) ^ N_sem * ‖g x‖ := by
    dsimp [N_sem]; rw [pow_add]; ring
  rw [hrew]
  calc (1 + ‖x‖) ^ N_sem * ‖g x‖
      ≤ ∑ k ∈ Finset.range (N_sem + 1), (N_sem.choose k : ℝ) * (‖x‖ ^ k * ‖g x‖) := by
        rw [add_comm (1 : ℝ) ‖x‖, add_pow, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [one_pow, mul_one]; linarith [norm_nonneg (g x)]
    _ ≤ ∑ k ∈ Finset.range (N_sem + 1), (N_sem.choose k : ℝ) *
          ((Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) g) := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hk_le : (k, 0) ≤ (N_sem, 0) :=
          Prod.mk_le_mk.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), le_rfl⟩
        have hsem : ‖x‖ ^ k * ‖g x‖ ≤ SchwartzMap.seminorm ℂ k 0 g := by
          simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ k 0 g x
        exact hsem.trans
          (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ)
            (Finset.mem_Iic.mpr hk_le)) g)
    _ = S_sem := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- **`MCGS2a` (`mcSystemTubeStateKernel0_vanishes_and_seam_inner` — zero open hypotheses):**
    Proves unconditionally for `V₀ := mcSystemTubeStateKernel0 sys hTimeRefl α`:
    1. Compact-support boundary uniqueness: if `ch α f' = 0` for all `f'` supported in Euclidean
       4-balls `B_{R'}` (`0 < R'`), then `V₀ ζ = 0` for all `ζ ∈ ForwardTubeSet 1`;
    2. Sesquilinear `seamJoin` factorization:
       `⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = mcSystemTubeKernel sys hTimeRefl 1 ![α, α] (seamJoin 0 0 ζ₁ ζ₂)`. -/
theorem mcSystemTubeStateKernel0_vanishes_and_seam_inner
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (α : FullChannelIdx4D) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let V₀ := mcSystemTubeStateKernel0 sys hTimeRefl α
    ((∀ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) → ch α f' = 0) →
      ∀ ζ ∈ ForwardTubeSet 1, V₀ ζ = 0) ∧
    (∀ ζ₁ ∈ ForwardTubeSet 1, ∀ ζ₂ ∈ ForwardTubeSet 1,
      ⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = mcSystemTubeKernel sys hTimeRefl 1 ![α, α] (seamJoin 0 0 ζ₁ ζ₂)) := by
  intro W_sys hpos_sys ch V₀
  let w := fullWickPhase4D (canonicalWickPhaseInr θ_sign)
  have hw_norm : ∀ β, ‖w β‖ = 1 :=
    fun β ↦ (fullWickPhase4D_norm_one_and_ne_zero (canonicalWickPhaseInr_norm θ_sign) β).1
  have hw_dual : ∀ β, star (w β) * (θ_sign β : ℂ) = w β :=
    fun β ↦ (star_fullWickPhase4D_mul_theta_eq sys.hθ_tag sys.hθ_dichot β).1
  let hV := mcSpaceOpC_laws sys.hmc_os w
  let D := mcOSData sys.hmc_os
  have hKh := mcTubeStateKernel_differentiableOn sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α]
  have hKp := mcTubeStateKernel_poly_le sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
    w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α]
  have hseam : ∀ ζ₁ ∈ ForwardTubeSet 1, ∀ ζ₂ ∈ ForwardTubeSet 1,
      ⟪V₀ ζ₁, V₀ ζ₂⟫_ℂ = mcSystemTubeKernel sys hTimeRefl 1 ![α, α] (seamJoin 0 0 ζ₁ ζ₂) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂
    have hinn := inner_mcTubeStateKernel_eq_mcTubeKernel sys.hmc_os sys.hPerm_mix hTimeRefl
      sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 0 ![α] ![α] hζ₁ hζ₂
    have hchan_eq : (fun k : Fin 2 ↦
        Fin.append (fun i : Fin 1 ↦ (![α] : Fin 1 → FullChannelIdx4D) (Fin.rev i)) ![α]
          (Fin.cast (Nat.add_assoc 1 0 1) k)) = ![α, α] := by
      funext k; fin_cases k <;> rfl
    exact hinn.trans (by rw [hchan_eq]; rfl)
  refine ⟨?_, hseam⟩
  intro hall_zero
  have hos_cpt_zero : ∀ (R' : ℝ) (_ : 0 < R') (g : SchwartzMap (SpacetimeN 1) ℂ),
      (∀ x : SpacetimeN 1, g x ≠ 0 → euclidNormSq4 (x 0) ≤ R' ^ 2) →
      mcGenWightmanStateSucc 0 V₀ hKh hKp g = 0 := by
    intro R' hR' g hg_bdd
    let f' : SchwartzMap Spacetime4 ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE.symm g
    have hf'_bdd : ∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2 := by
      intro v hv
      have hgv : g (onePtSpacetimeCLE.symm v) ≠ 0 := hv
      have hv0 : (onePtSpacetimeCLE.symm v) 0 = v := by
        change onePtSpacetimeCLE (onePtSpacetimeCLE.symm v) = v
        exact onePtSpacetimeCLE.apply_symm_apply v
      simpa only [hv0] using hg_bdd (onePtSpacetimeCLE.symm v) hgv
    have hcomp_eq : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f' = g := by
      ext x
      change g (onePtSpacetimeCLE.symm (onePtSpacetimeCLE x)) = g x
      rw [onePtSpacetimeCLE.symm_apply_apply]
    have hch0 : mcGNSState W_sys hpos_sys 1 ![α] g = 0 := by
      have h0 := hall_zero R' hR' f' hf'_bdd
      change mcGNSState W_sys hpos_sys 1 ![α]
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f') = 0 at h0
      rwa [hcomp_eq] at h0
    have hinn_os := mcOSWightmanState_inner sys.hmc_os sys.hPerm_mix hTimeRefl sys.hReal_mix
      w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth (mcSpaceOpC sys.hmc_os)
      hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 1 1 ![α] ![α] g g
    have hinn_gns := mcGNSState_inner_general W_sys hpos_sys 1 1 ![α] ![α] g g
    have hinn_zero : ⟪mcGenWightmanStateSucc 0 V₀ hKh hKp g,
        mcGenWightmanStateSucc 0 V₀ hKh hKp g⟫_ℂ = 0 := by
      have h1 : ⟪mcGenWightmanStateSucc 0 V₀ hKh hKp g,
          mcGenWightmanStateSucc 0 V₀ hKh hKp g⟫_ℂ =
          ⟪mcGNSState W_sys hpos_sys 1 ![α] g, mcGNSState W_sys hpos_sys 1 ![α] g⟫_ℂ :=
        hinn_os.trans hinn_gns.symm
      rw [h1, hch0, inner_zero_left]
    exact inner_self_eq_zero.mp hinn_zero
  have hV0_wick : ∀ (τ : ℝ) (_ : 0 < τ) (y : Fin 3 → ℝ),
      V₀ (stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y)) = 0 := by
    intro τ hτ y
    let a_sp : SpacetimeN 1 := fun _ ↦ spaceVec y
    have hV0_cont : Continuous (fun x : SpacetimeN 1 ↦
        V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) := by
      have hmap : Continuous (fun x : SpacetimeN 1 ↦
          shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        refine Fin.cases ?_ (fun i ↦ i.elim0) j
        by_cases hμ : μ = 0
        · simp only [shiftImagTime0, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
        · simp only [shiftImagTime0, Fin.cases_zero, hμ, ↓reduceIte]; fun_prop
      refine hKh.continuousOn.comp_continuous hmap fun x j ↦ Fin.cases ?_ (fun i ↦ i.elim0) j
      have him : imVec4 (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)) 0) = timeVec τ := by
        funext μ; by_cases hμ : μ = 0 <;> simp [imVec4, shiftImagTime0, timeVec, hμ]
      rw [him]; exact timeVec_mem_forwardCone4D_mcgs hτ
    let η := timeAxisEta
    have hη := timeAxisEta_mem_forwardCone4D
    let R_bd : ℝ := (τ + 1) * ‖η‖ + 1
    have hR_pos : 0 < R_bd := by dsimp [R_bd]; positivity
    obtain ⟨C, M, p, hC, hB⟩ := hKp R_bd hR_pos
    have hgn_int_zero : ∀ n : ℕ,
        let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
        (∫ x : SpacetimeN 1, gn x • V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))) =
          0 := by
      intro n
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      let R' : ℝ := 2 * (‖a_sp 0‖ + 1)
      have hR' : 0 < R' := by dsimp [R']; positivity
      have hgn_bdd : ∀ x : SpacetimeN 1, gn x ≠ 0 → euclidNormSq4 (x 0) ≤ R' ^ 2 := by
        intro x hx
        have hle1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hnear : ‖x - a_sp‖ ≤ (1 / 2 : ℝ) ^ n := by
          by_contra hgt
          exact hx (prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hgt))
        have hx0_norm : ‖x 0‖ ≤ ‖a_sp 0‖ + 1 := by
          have hsub0 : ‖x 0 - a_sp 0‖ ≤ ‖x - a_sp‖ := norm_le_pi_norm (x - a_sp) 0
          have htri : ‖x 0‖ ≤ ‖x 0 - a_sp 0‖ + ‖a_sp 0‖ := by
            simpa only [sub_add_cancel] using norm_add_le (x 0 - a_sp 0) (a_sp 0)
          linarith
        have hcoord : ∀ μ : Fin 4, (x 0 μ) ^ 2 ≤ (‖a_sp 0‖ + 1) ^ 2 := fun μ ↦ by
          have hμ : |x 0 μ| ≤ ‖a_sp 0‖ + 1 :=
            (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x 0) μ).trans hx0_norm
          have hsq := pow_le_pow_left₀ (abs_nonneg (x 0 μ)) hμ 2
          rwa [sq_abs] at hsq
        rw [euclidNormSq4_eq]
        have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
        dsimp [R']; nlinarith
      have hgn_os0 := hos_cpt_zero R' hR' gn hgn_bdd
      have hLHS : Tendsto
          (fun ε : ℝ ↦ osSemigroupC D τ (mcGenStateTubePairing 0 V₀ η ε gn))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have ht := ((osSemigroupC D τ).continuous.tendsto _).comp
          (tendsto_mcGenStateTubePairing 0 V₀ hKh hKp gn)
        rwa [hgn_os0, map_zero] at ht
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          osSemigroupC D τ (mcGenStateTubePairing 0 V₀ η ε gn) =
            mcGenStateTubePairing 0 V₀ η (τ + ε) gn := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin]
          with ε hε
        have hε1 : ε < 1 := hε.1
        have hεR : ε * ‖η‖ ≤ R_bd := by
          dsimp [R_bd]; nlinarith [hε1, hτ, norm_nonneg η]
        have hint : Integrable (fun x : SpacetimeN 1 ↦ gn x • V₀ (stateTubeDiff 0 η ε x)) volume :=
          (integrable_and_norm_mcGenStateTubePairing_le 0 hKh hR_pos hC hB hη hε.2 hεR gn).1
        unfold mcGenStateTubePairing
        rw [← (osSemigroupC D τ).integral_comp_comm hint]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [map_smul]
        have hsg : osSemigroupC D τ (V₀ (stateTubeDiff 0 η ε x)) =
            V₀ (shiftImagTime0 0 τ (stateTubeDiff 0 η ε x)) :=
          osSemigroupC_mcTubeStateKernel sys.hmc_os sys.hPerm_mix hTimeRefl
            sys.hReal_mix w hw_norm hw_dual sys.hC_chan_ge_one sys.hShell_growth
            (mcSpaceOpC sys.hmc_os) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 (mc_coneDecay sys) 0 ![α] hτ
            (stateTubeDiff_mem_forwardTube hη hε.2 x)
        rw [hsg]
        congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
        fin_cases μ
        · simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]; ring
        all_goals simp [shiftImagTime0, stateTubeDiff, η, timeAxisEta]
      have hInt_poly := integrable_one_add_norm_pow_sp1_mcgs M gn
      have hdom_t : ∀ {t : ℝ}, τ / 2 ≤ t → t ≤ τ + 1 → ∀ x : SpacetimeN 1,
          ‖gn x • V₀ (stateTubeDiff 0 η t x)‖ ≤
            (C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) *
              (‖gn x‖ * (1 + ‖x‖) ^ M) := by
        intro t ht_lo ht_hi x
        have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hτ) ht_lo
        have htR : t * ‖η‖ ≤ R_bd := by dsimp [R_bd]; nlinarith [norm_nonneg η]
        have hmem := stateTubeDiff_mem_forwardTube hη ht_pos x
        have him_le : ∀ j : Fin 1, ‖imVec4 (stateTubeDiff 0 η t x j)‖ ≤ R_bd := fun j ↦ by
          rw [imVec4_stateTubeDiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]; exact htR
        have h0 := hB _ hmem him_le
        rw [Fin.prod_univ_one, Fin.prod_univ_one, imVec4_stateTubeDiff] at h0
        rw [norm_smul]
        have hcg_smul : coneGap4D (t • η) = t * coneGap4D η := by
          unfold coneGap4D
          have hsq : (t * η 1) ^ 2 + (t * η 2) ^ 2 + (t * η 3) ^ 2 =
              t ^ 2 * (η 1 ^ 2 + η 2 ^ 2 + η 3 ^ 2) := by ring
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]; ring
        have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
        have hgap_le : (coneGap4D (t • η)) ^ (-(p : ℤ)) ≤
            ((τ / 2) * coneGap4D η) ^ (-(p : ℤ)) := by
          rw [hcg_smul, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos (mul_pos (half_pos hτ) hgap_pos) p)
            (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right ht_lo hgap_pos.le) p)
        have h1_le : 1 + ‖stateTubeDiff 0 η t x 0‖ ≤ (2 + R_bd) * (1 + ‖x‖) := by
          have hn_le : ‖stateTubeDiff 0 η t x 0‖ ≤ ‖x‖ + R_bd := by
            rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro μ
            dsimp [stateTubeDiff]
            have hxμ : |x 0 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
            have hημ : |t * η μ| ≤ R_bd := by
              have h1 : |t * η μ| = t * |η μ| := by rw [abs_mul, abs_of_pos ht_pos]
              have h2 : |η μ| ≤ ‖η‖ := norm_le_pi_norm η μ
              calc |t * η μ| = t * |η μ| := h1
                _ ≤ t * ‖η‖ := mul_le_mul_of_nonneg_left h2 ht_pos.le
                _ ≤ R_bd := htR
            calc ‖((x 0 μ : ℝ) : ℂ) + Complex.I * ((t * η μ : ℝ) : ℂ)‖
                ≤ |x 0 μ| + |t * η μ| := (norm_add_le _ _).trans_eq (by
                  rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs])
              _ ≤ ‖x‖ + R_bd := add_le_add hxμ hημ
          nlinarith [norm_nonneg x]
        have hcg_nn : 0 ≤ coneGap4D (t • η) := by rw [hcg_smul]; positivity
        have hV_le : ‖V₀ (stateTubeDiff 0 η t x)‖ ≤
            (C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) * (1 + ‖x‖) ^ M := by
          calc ‖V₀ (stateTubeDiff 0 η t x)‖
              ≤ C * ((2 + R_bd) * (1 + ‖x‖)) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ)) :=
                h0.trans (mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1_le M) hC)
                  hgap_le (zpow_nonneg hcg_nn _) (by positivity))
            _ = _ := by rw [mul_pow]; ring
        calc ‖gn x‖ * ‖V₀ (stateTubeDiff 0 η t x)‖
            ≤ ‖gn x‖ * ((C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) *
                (1 + ‖x‖) ^ M) := mul_le_mul_of_nonneg_left hV_le (norm_nonneg _)
          _ = _ := by ring
      have hcont_τ : ContinuousAt (fun t : ℝ ↦ mcGenStateTubePairing 0 V₀ η t gn) τ := by
        change ContinuousAt (fun t : ℝ ↦ ∫ x : SpacetimeN 1, gn x • V₀ (stateTubeDiff 0 η t x)) τ
        refine continuousAt_of_dominated
          (bound := fun x : SpacetimeN 1 ↦
            (C * (2 + R_bd) ^ M * ((τ / 2) * coneGap4D η) ^ (-(p : ℤ))) *
              (‖gn x‖ * (1 + ‖x‖) ^ M)) ?_ ?_ (hInt_poly.const_mul _) ?_
        · filter_upwards [Ioi_mem_nhds (half_lt_self hτ)] with t ht
          have ht0 : 0 < t := lt_trans (half_pos hτ) ht
          have hmx : Continuous (stateTubeDiff 0 η t) := by
            refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
            refine Fin.cases ?_ (fun i ↦ i.elim0) j
            unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
          exact (gn.continuous.smul (hKh.continuousOn.comp_continuous hmx
            fun x ↦ stateTubeDiff_mem_forwardTube hη ht0 x)).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhds (half_lt_self hτ) (lt_add_one τ)] with t ht
          exact Eventually.of_forall (hdom_t ht.1.le ht.2.le)
        · refine Eventually.of_forall fun x ↦ ?_
          have hmem := stateTubeDiff_mem_forwardTube hη hτ x
          have hmt : Continuous (fun t : ℝ ↦ stateTubeDiff 0 η t x) := by
            refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
            refine Fin.cases ?_ (fun i ↦ i.elim0) j
            unfold stateTubeDiff; simp only [Fin.cases_zero]; fun_prop
          exact ((continuous_const : Continuous fun _ : ℝ ↦ gn x).continuousAt).smul
            (ContinuousAt.comp (f := fun t : ℝ ↦ stateTubeDiff 0 η t x) (x := τ)
              (hKh.continuousOn.continuousAt ((isOpen_forwardTubeSet 1).mem_nhds hmem))
              hmt.continuousAt)
      have hRHS : Tendsto (fun ε : ℝ ↦ mcGenStateTubePairing 0 V₀ η (τ + ε) gn)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (mcGenStateTubePairing 0 V₀ η τ gn)) := by
        have hc_add : Tendsto (fun ε : ℝ ↦ τ + ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 τ) := by
          have h : Tendsto (fun ε : ℝ ↦ τ + ε) (𝓝 0) (𝓝 (τ + 0)) :=
            tendsto_const_nhds.add tendsto_id
          rw [add_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        exact hcont_τ.tendsto.comp hc_add
      have heq_τ := (tendsto_nhds_unique (hLHS.congr' hev) hRHS).symm
      refine Eq.trans ?_ heq_τ
      unfold mcGenStateTubePairing
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; congr 2; funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [stateTubeDiff, shiftImagTime0, η, timeAxisEta]
    have hlim_pt : Tendsto (fun n : ℕ ↦
        ∫ x : SpacetimeN 1,
          trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1) x •
            V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ))))
        atTop (𝓝 (V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨r_b, hr_b, hball⟩ := Metric.continuousAt_iff.mp
        (hV0_cont.continuousAt (x := a_sp)) (δ / 2) (half_pos hδ)
      obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hr_b)
      refine ⟨N, fun n hn ↦ ?_⟩
      let gn := trS a_sp (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1)
      let F_v := fun x : SpacetimeN 1 ↦ V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((x 0 μ : ℝ) : ℂ)))
      have hgn_int1 : ∫ x : SpacetimeN 1, gn x = 1 :=
        (integral_sub_right_eq_self (fun x ↦ prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x)
          a_sp).trans (integral_prodBump _ _ 1)
      have hgn_norm1 : ∫ x : SpacetimeN 1, ‖gn x‖ = 1 :=
        (integral_sub_right_eq_self (fun x ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) 1 x‖)
          a_sp).trans (integral_norm_prodBump _ _ 1)
      have hgn_supp : HasCompactSupport gn := by
        refine HasCompactSupport.intro (isCompact_closedBall a_sp ((1 / 2 : ℝ) ^ n)) fun x hx ↦ ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hx
        exact prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
      have hint_gnF : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v x) volume :=
        (gn.continuous.smul hV0_cont).integrable_of_hasCompactSupport hgn_supp.smul_right
      have hint_gnC : Integrable (fun x : SpacetimeN 1 ↦ gn x • F_v a_sp) volume :=
        (gn.integrable (μ := volume)).smul_const (F_v a_sp)
      have hc_int : ∫ x : SpacetimeN 1, gn x • F_v a_sp = F_v a_sp := by
        rw [integral_smul_const, hgn_int1, one_smul]
      rw [dist_eq_norm]
      change ‖(∫ x : SpacetimeN 1, gn x • F_v x) - F_v a_sp‖ < δ
      rw [← hc_int, ← integral_sub hint_gnF hint_gnC]
      have hpow_lt : (1 / 2 : ℝ) ^ n < r_b := by
        have := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN; linarith
      have hpt_bd : ∀ x : SpacetimeN 1, ‖gn x • F_v x - gn x • F_v a_sp‖ ≤ ‖gn x‖ * (δ / 2) := by
        intro x; rw [← smul_sub, norm_smul]
        by_cases hx : ‖x - a_sp‖ ≤ (1 / 2 : ℝ) ^ n
        · have hd : dist x a_sp < r_b := by rw [dist_eq_norm]; linarith
          have hlt : ‖F_v x - F_v a_sp‖ < δ / 2 := by simpa [dist_eq_norm] using hball hd
          exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
        · have hgn0 : gn x = 0 := prodBump_eq_zero_of_lt_norm (pow_half_pos n) (not_le.mp hx)
          simp only [hgn0, norm_zero, zero_mul, le_refl]
      have hle_int := norm_integral_le_of_norm_le
        ((gn.integrable (μ := volume)).norm.mul_const (δ / 2)) (Eventually.of_forall hpt_bd)
      rw [integral_mul_const, hgn_norm1, one_mul] at hle_int
      linarith
    have hV0_asp : V₀ (shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ))) = 0 :=
      tendsto_nhds_unique hlim_pt (tendsto_const_nhds.congr fun n ↦ (hgn_int_zero n).symm)
    have hcfg_eq : shiftImagTime0 0 τ (fun _ μ ↦ ((a_sp 0 μ : ℝ) : ℂ)) =
        stateWickDiff 0 (fun _ ↦ timeVec τ + spaceVec y) := by
      funext j μ; refine Fin.cases ?_ (fun i ↦ i.elim0) j
      fin_cases μ <;> simp [shiftImagTime0, stateWickDiff, a_sp, timeVec, spaceVec]
    rwa [← hcfg_eq]
  intro ζ hζ
  have h_inner_zero : ∀ ψ : OSHilbertC D, ⟪ψ, V₀ ζ⟫_ℂ = 0 := by
    intro ψ
    have hd_on : DifferentiableOn ℂ (fun z : Fin 1 → Fin 4 → ℂ ↦ ⟪ψ, V₀ z⟫_ℂ)
        (ForwardTubeSet 1) :=
      (innerSL ℂ ψ).differentiable.comp_differentiableOn hKh
    refine eq_zero_on_forwardTubeSet_of_wick_zero
      (H := fun z : Fin 1 → Fin 4 → ℂ ↦ ⟪ψ, V₀ z⟫_ℂ)
      (fun j₀ μ₀ ζ₀ hζ₀ ↦ tubeFn_coord_differentiableAt_of_differentiableOn hd_on j₀ μ₀ ζ₀ hζ₀)
      (fun τ y hτ ↦ ?_) ζ hζ
    have hpt : (fun j : Fin 1 ↦ wickVec4 (τ j) (y j)) =
        stateWickDiff 0 (fun _ ↦ timeVec (τ 0) + spaceVec (fun k ↦ y 0 k.succ)) := by
      funext j μ; fin_cases j; fin_cases μ <;> simp [wickVec4, stateWickDiff, timeVec, spaceVec]
        <;> rfl
    change ⟪ψ, V₀ (fun j ↦ wickVec4 (τ j) (y j))⟫_ℂ = 0
    rw [hpt, hV0_wick (τ 0) (hτ 0) (fun k ↦ y 0 k.succ), inner_zero_right]
  exact inner_self_eq_zero.mp (h_inner_zero (V₀ ζ))

/-- **`MCGS2b` (`gns_channel_excited_of_cover_reflPair_twoPoint_pos`):**
    Eliminates `MCLU4a`'s abstract state-kernel witness `V₀` via `MCGS2a`: from asymptotic
    `1`-point centering on `G` and cover reflection-pair `2`-point positivity `0 < v₀` on
    `(G_sc, s_sc)`, yields a compactly supported test function `f'` (`supp f' ⊆ B_{R'}`) with
    `⟪Ω_f, ch α f'⟫_ℂ = 0` and `ch α f' ≠ 0`. -/
theorem gns_channel_excited_of_cover_reflPair_twoPoint_pos
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (hφ_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N_lat k))) (U : Link4D (cube4 (N_lat k)) → G),
      φ_G β k (x + v) (shiftConfig v U) = φ_G β k x U)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F_s.1) atTop (𝓝 (S_mix n αs F_s)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F_s.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F_s.1) atTop (𝓝 0))
    (α : FullChannelIdx4D)
    (hmean0 : Tendsto (fun k : ℕ ↦ ymExpect4D G s_G (β_G k) (cube4 (N_lat k)) (φ_G α k 0))
      atTop (𝓝 0))
    {R t₀ v₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hv₀ : 0 < v₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hrefl_pos : ∀ᶠ k : ℕ in atTop,
      v₀ ≤ θ_sign α *
        (latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) 2
          ![φ_sc α k, φ_sc α k] (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    v₀ ≤ θ_sign α * (S_mix 2 ![α, α] (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re ∧
    ∃ (R' : ℝ) (_ : 0 < R') (f' : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f' v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2) ∧
      ⟪Ω_f, ch α f'⟫_ℂ = 0 ∧ ch α f' ≠ 0 := by
  intro W_sys hpos_sys ch Ω_f
  have hmclu := mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice s_G s_sc N_lat a_lat β_G
    β_sc φ_G hφ_shift φ_sc (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix hmixed_schwinger_diff
    (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
    hpos_sys θ_sign sys.hmc_os.1
  have hpart := hmclu.2.1 α hR ht₀ hv₀ f hf_bdd hf_pos hrefl_pos
  have hV0 := mcSystemTubeStateKernel0_vanishes_and_seam_inner sys hTimeRefl α
  exact ⟨hpart.2.1,
    hpart.2.2.2 (mcSystemTubeStateKernel0 sys hTimeRefl α) hV0.1 hV0.2 hmean0⟩

/-! ## Section 3 (`MCGS3`): Zero-`Set.univ` `G_good` Cover-to-Quotient Subsequence Extraction &
Rate-Free `SO(4)` `MCTensorSO4System` Constructor -/

private lemma latticeMixedSchwinger_perm_symm_mcgs
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {M : ℕ} [NeZero M] (a : ℝ) (n : ℕ)
    (φ : Fin n → Site4D (cube4 M) → (Link4D (cube4 M) → G) → ℝ)
    (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) (schwartzPermN n σ F) =
      latticeMixedSchwinger s β (cube4 M) a n φ F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm
  have he_app : ∀ x : SpacetimeN n, e x = permEquivN n σ x := by
    intro x; funext k
    change (Equiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) σ.symm) x k = x (σ k)
    simp [Equiv.piCongrLeft]
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
    (hmp.integral_comp' (fun y : SpacetimeN n ↦
      F y * ((latticeMixedSiteCorr s β (cube4 M) a n φ y : ℝ) : ℂ)))
  have hF_eq : schwartzPermN n σ F x = F (e x) := by
    change F (permEquivN n σ x) = F (e x)
    rw [he_app x]
  have hcorr_eq : latticeMixedSiteCorr s β (cube4 M) a n (fun i ↦ φ (σ.symm i)) x =
      latticeMixedSiteCorr s β (cube4 M) a n φ (e x) := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    congr 1; funext U
    have hcell : ∀ k : Fin n, cellIdx a n (e x) k = cellIdx a n x (σ k) := fun k ↦ by
      rw [he_app x]; rfl
    simp_rw [hcell]
    refine (Equiv.prod_comp σ (fun i : Fin n ↦
      φ (σ.symm i) (idxSite (cube4 M) (cellIdx a n x i)) U)).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  rw [hF_eq, hcorr_eq]

/-- **`MCGS3a` (`goodEvent_cover_to_quotient_schwinger_and_shell_growth`):**
    Zero-`Set.univ` `G_good` cover-to-quotient subsequence extraction and OS mass-gap transfer:
    welds `MCUV1b` (`mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay`), `MCUV2c`
    (`mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII`), `MCLU5a`
    (`layer3B_multichannel_subseq_and_parametric_jw2`), `MCLU2c`
    (`mixed_cellRefl0_schwinger_and_os_gap_transfer` on even-side `twoLoopTorusSide`), and
    `timeRefl_mix_of_asymptotic_cellRefl0` along `ν = ν₀ ∘ μ` to produce `S_mix`, factored
    `(E0')` `hShell_growth`, contravariant permutation covariance `hPerm`, `hTimeRefl`, `hReal`,
    and transferred multi-channel OS mass gap `hgap_mc` on `(G, L)`. -/
theorem goodEvent_cover_to_quotient_schwinger_and_shell_growth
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
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (P_full : CurvatureRenormTower4D)
    (β_sc : ℕ → ℝ) (r_loc_sc : FullChannelIdx4D → ℕ) (r_max_sc : ℕ → ℕ)
    (hr_le_max : ∀ (α : FullChannelIdx4D) (m : ℕ), r_loc_sc α ≤ r_max_sc m)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (c_amp C_dip B_ψ : FullChannelIdx4D → ℝ)
    (hCdip : ∀ α : FullChannelIdx4D, 0 ≤ C_dip α)
    (hBψ : ∀ α : FullChannelIdx4D, 0 ≤ B_ψ α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_loc_sc α) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m z U| ≤ B_ψ α)
    (G_good : ∀ m : ℕ, ℝ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → MeasurableSet (G_good m δ))
    {C_lf : ℝ} (hClf : 0 ≤ C_lf)
    (hlf_mc : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good m δ, ∀ W₁ ∈ G_good m δ,
            ∀ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                |mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W₀ W₁ p t| ≤
                  C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                  (twoLoopTorusSide M₁ K)
                  (fun j ↦ rescaledCubeField L.carrier
                    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                    (twoLoopBetaSchedule G L β_cross δβ j)
                    (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m) y -
              latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y| ≤
              ε_loc₁ m +
                |C_mon n| * a_m ^ (-(q_ord n : ℤ)) *
                  (6 * (L_box : ℝ) ^ 4 * (Fintype.card π_G.ker : ℝ) *
                    Real.exp (-(freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m *
                      (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1)
    (hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let β_m := twoLoopBetaSchedule G L β_cross δβ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
                  (twoLoopBetaSchedule G L β_cross δβ j)
                  (cube4 (twoLoopTorusSide M₁ K j))) P_full (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full : 0 < Δ_full) (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) :
    let c_loc : FullChannelIdx4D → ℝ := fun α ↦ max 1 (768 * C_dip α + 1)
    let A_chan : FullChannelIdx4D → ℝ := fun α ↦
      max 1 (|c_amp α| * c_loc α * (24 : ℝ) ^ (fullChanDim4D α))
    let C_chan : FullChannelIdx4D → ℝ := fun α ↦ 3 * A_chan α
    let M_shell_G : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
      max 0 ((∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
        δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1) + 1
    (∀ α : FullChannelIdx4D, 1 ≤ C_chan α) ∧
    ∃ (μ : ℕ → ℕ), StrictMono μ ∧
      let ν := fun k : ℕ ↦ ν₀ (μ k)
      let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν k)
      let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν k)
      let β'_G := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
      let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
        (ν k)
      let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_G k) (cube4 (N'_lat k))
      let renorm' := subseqRenormTower4D P_full ν
      let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
          Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
        fun α k ↦
          haveI : NeZero (N'_lat k) := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          centredShiftScale F_sc.wilsonPlaq
            (c_amp α * (a'_lat k)⁻¹ ^ (fullChanDim4D α))
            (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
      StrictMono ν ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          haveI : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              F_s.1)
            atTop (𝓝 (S_mix n αs F_s))) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          haveI : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          Tendsto (fun k : ℕ ↦
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
                F_s.1 -
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (αs i) k) F_s.1)
            atTop (𝓝 0)) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          haveI : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
          ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
              y| ≤ M_shell_G n αs δ) ∧
        (∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
          (F_s : OffDiagSchwartzSubmodule n),
          S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagO4N n thetaMat4D F_s) =
            ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) ∧
        (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
          ∀ F_s : OffDiagSchwartzSubmodule n,
            (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
            ‖S_mix n αs F_s‖ ≤
              (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
                (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
                ∫ x : SpacetimeN n, ‖F_s.1 x‖) ∧
        ∃ hmc_os : MCOffDiagOSHyp S_mix θ_sign,
          Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) Δ_full := by
  intro c_loc A_chan C_chan M_shell_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  have hC_ge1 : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α := fun α ↦ by
    have hA : 1 ≤ A_chan α := le_max_left 1 _
    dsimp [C_chan]; linarith
  refine ⟨hC_ge1, ?_⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have hN_pos_all : ∀ m : ℕ, 0 < N_lat m := fun m ↦ twoLoopTorusSide_pos hM₁ K m
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(hN_pos_all m).ne'⟩
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hIR_all := (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
  let φ_0pp_all : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m))
  let φ_G_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ :=
    fun α m ↦ latticeChannelObs4D L.carrier F_faith.rep N_lat φ_0pp_all P_full α m
  let φ_sc_all : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G_sc) → ℝ :=
    fun α m ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a_lat m)⁻¹ ^ (fullChanDim4D α)) (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have huv := mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay F_sc hℓ K hK_top β_sc r_loc_sc
    r_max_sc hr_le_max hr_sc_zero hκ c_amp C_dip B_ψ hCdip hBψ ψ_sc hψ_cont hψ_shift hψ_loc
    hψ_bdd G_good hG_meas hClf hlf_mc hcov_good
  let M_shell_sc : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ := fun n αs δ ↦
    (∏ i : Fin n, A_chan (αs i)) * (Nat.factorial n : ℝ) *
      δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ))) + 1
  have hbr := mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII F_sc π_G L.carrier.wilsonPlaq
    N_lat a_lat ha_props.1 hIR_all β_G β_sc hδ_Z L_box q_ord C_mon φ_G_all φ_tamed φ_sc_all
    M_shell_sc huv.2.1 hbridge1_loc hbridge2 hν₀
  have hM_shell_ν₀ : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat (ν₀ k) : ℝ) * a_lat (ν₀ k) / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G (ν₀ k)) (cube4 (N_lat (ν₀ k)))
          (a_lat (ν₀ k)) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
            (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
            (subseqRenormTower4D P_full ν₀) (αs i) k) y| ≤ M_shell_G n αs δ := by
    intro n αs δ hδ
    filter_upwards [hbr.2.1 n αs hδ] with k hk y hy_sh hy_bl
    have hfun : (fun i : Fin n ↦ latticeChannelObs4D L.carrier F_faith.rep
        (fun j ↦ N_lat (ν₀ j)) (fun j ↦ φ_0pp_all (ν₀ j))
        (subseqRenormTower4D P_full ν₀) (αs i) k) =
        fun i ↦ φ_G_all (αs i) (ν₀ k) :=
      funext fun i ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν₀
        (αs i) k
    rw [hfun]
    exact hk y hy_sh hy_bl
  obtain ⟨_hΛ_pos, μ, hμ, hν, _hN_pos, hN_even, ha'_pos, ha'_zero, hIR', _hβ_pos, _hβ_top,
    _hbase, ⟨S_mix, hLat_mix0, hM_shell0, hS_scal, hS_shift, hS_zero, hS_shell0⟩⟩ :=
    layer3B_multichannel_subseq_and_parametric_jw2 L F_faith hℓ hβc hδ_lo hδ_zero K hK_top
      hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF hLat_af_ν₀
      (subseqRenormTower4D P_full ν₀) M_shell_G hM_shell_ν₀
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp := fun k : ℕ ↦ φ_0pp_all (ν k)
  let renorm' := subseqRenormTower4D P_full ν
  have hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1)
        atTop (𝓝 (S_mix n αs F_s)) := hLat_mix0
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k = φ_G_all α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat φ_0pp_all P_full ν α k
  have hdiff_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
            F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hbr.2.2 n αs F_s).comp hμ.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ φ_G_all (αs i) (ν k)) =
        fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k :=
      funext fun i ↦ (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_def]
    rw [hf]
  have hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (fullChanDim4D (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    huv.2.2 S_mix hS_zero hS_shell0
  have hReal_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S_mix n αs F_s).im = 0 := by
    intro n αs F_s hFim
    have ht_im := (Complex.continuous_im.tendsto _).comp (hLat_mix n αs F_s)
    have hlat_im : ∀ k : ℕ,
        (latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
          F_s.1).im = 0 :=
      fun k ↦ latticeMixedSchwinger_im_eq_zero L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (a'_lat k) n _ F_s.1 hFim
    exact tendsto_nhds_unique ht_im (tendsto_const_nhds.congr fun k ↦ (hlat_im k).symm)
  have hPerm_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s) = S_mix n αs F_s := by
    intro n αs σ F_s
    refine tendsto_nhds_unique (hLat_mix n (αs ∘ σ.symm) (offDiagPermN n σ F_s))
      ((hLat_mix n αs F_s).congr fun k ↦ ?_)
    exact (latticeMixedSchwinger_perm_symm_mcgs L.carrier.wilsonPlaq (β'_G k) (a'_lat k) n
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) σ
      F_s.1).symm
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp φ_0pp_all rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hobs_laws := fun α k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' α k
  let r_chan : FullChannelIdx4D → ℕ → ℕ := fun α k ↦
    channelLocalityRadius4D (fun _ ↦ 1) renorm'.r_mix α k
  have hr_chan_zero : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ (r_chan α k : ℝ) * a'_lat k) atTop (𝓝 0) :=
    fun α ↦ channelLocalityRadius4D_tendsto_zero ha'_pos ha'_zero (by simpa using ha'_zero) α
  have hdiff_refl_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine ((hdiff_refl n αs F_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    have hf : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_G_all (αs i) (ν k))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
          (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) :=
      funext fun i ↦ congrArg (cellRefl0SymPartner (θ_sign (αs i))) (hobs_eq_ν (αs i) k).symm
    dsimp only [Function.comp_def]
    rw [hf]
  have hrefl_sc_ν : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_sc_all (αs i) (ν k))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1)
        atTop (𝓝 0) :=
    fun n αs F_s ↦ (hrefl_sc_asymp n αs F_s).comp hν.tendsto_atTop
  have hS_seq_conv : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq_full (ν k) n αs F_s) atTop (𝓝 (S_mix n αs F_s)) := by
    intro n αs F_s
    have h1 := (hS_seq_diff n αs F_s).comp hν.tendsto_atTop
    have hsc_lim : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ_sc_all (αs i) (ν k)) F_s.1) atTop (𝓝 (S_mix n αs F_s)) := by
      have h := (hLat_mix n αs F_s).sub (hdiff_ν n αs F_s)
      rw [sub_zero] at h
      exact h.congr fun k ↦ by ring
    have h := h1.add hsc_lim
    rw [zero_add] at h
    exact h.congr fun k ↦ sub_add_cancel _ _
  have hgapE_ν : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_k e_k : ℕ → ℝ,
      Tendsto κ_k atTop (𝓝 (K_mesh x)) ∧ Tendsto e_k atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
        |mcForm (S_seq_full (ν k)) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full (ν k)) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_k k * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_k k := by
    intro x n
    obtain ⟨κ_m, e_m, hκ_lim, he_lim, hev_m⟩ := hgapE_full x n
    exact ⟨fun k ↦ κ_m (ν k), fun k ↦ e_m (ν k),
      hκ_lim.comp hν.tendsto_atTop, he_lim.comp hν.tendsto_atTop,
      hν.tendsto_atTop.eventually hev_m⟩
  have hShell_ex : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ F_s : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F_s.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F_s‖ ≤ B * ∫ x : SpacetimeN n, ‖F_s.1 x‖ :=
    fun n αs {δ} hδ ↦ ⟨max 0 (M_shell_G n αs δ), le_max_left 0 _, hS_shell0 n αs hδ⟩
  have hmclu2c := mixed_cellRefl0_schwinger_and_os_gap_transfer N'_lat hN_even a'_lat β'_G
    (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' L.carrier.continuous_wilsonPlaq
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv F_sc.wilsonPlaq
    (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
    (fun α k ↦ φ_sc_all α (ν k)) r_chan hr_chan_zero
    (fun α k x U V hUV ↦ (hobs_laws α k).2.2.1 x U V hUV)
    (fun α k x ↦ (hobs_laws α k).2.2.2 x) θ_sign hθ_sq S_mix hLat_mix hdiff_ν hdiff_refl_ν
    hrefl_sc_ν hS_zero hS_shift hShell_ex hΔ_full hδ_mesh K_mesh (fun k ↦ S_seq_full (ν k))
    hS_seq_conv hgapE_ν
  have hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s := by
    refine timeRefl_mix_of_asymptotic_cellRefl0 N'_lat a'_lat β'_G ha'_pos
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      (latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm')
      θ_sign hθ_sq S_mix hLat_mix ?_
    intro n αs F_s
    have h := (hLat_mix n αs F_s).sub (hmclu2c.2.2.1 n αs F_s)
    rw [sub_self] at h
    exact h
  exact ⟨μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell0, hS_scal, hReal_mix, hPerm_mix,
    hTimeRefl, hShell_growth, hmclu2c.2.2.2⟩

/-- **`MCGS3b` (`buildMCTensorSO4System_from_cover_so4_defect`):**
    Combines multi-channel OS data `(hmc_os, hPerm_mix, hReal_mix, hShell_growth)` with `MCLU3c`
    (`multichannel_so4_schwinger_covariance_from_cover_defect` under **rate-free**
    `hrot_sc : Tendsto (...) atTop (𝓝 0)`, compatible with logarithmic marginal anisotropy
    contraction) and finite-dimensional tensor sector data to construct
    `MCTensorSO4System S S_mix θ_sign`. -/
def buildMCTensorSO4System_from_cover_so4_defect
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s_G : G → ℝ) (s_sc : G_sc → ℝ)
    (N_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N_lat k)]
    (a_lat β_G β_sc : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G) → ℝ)
    (φ_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N_lat k)) → (Link4D (cube4 (N_lat k)) → G_sc) → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hmc_os : MCOffDiagOSHyp S_mix θ_sign)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hScalar_eq : ∀ n : ℕ, S_mix n (fun _ ↦ embedTag4D .scalar0pp) = S n)
    (hReal_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0)
    (hPerm_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (σ : Equiv.Perm (Fin n))
      (F : OffDiagSchwartzSubmodule n),
      S_mix n (αs ∘ σ.symm) (offDiagPermN n σ F) = S_mix n αs F)
    (C_chan : FullChannelIdx4D → ℝ)
    (hC_chan_ge_one : ∀ α : FullChannelIdx4D, 1 ≤ C_chan α)
    (p_chan : FullChannelIdx4D → ℕ)
    (hShell_growth : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ F : OffDiagSchwartzSubmodule n,
        (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
        ‖S_mix n αs F‖ ≤
          (∏ i : Fin n, C_chan (αs i)) * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(∑ i : Fin n, (p_chan (αs i) : ℤ)))) *
            ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
          (fun i ↦ φ_G (αs i) k) F.1) atTop (𝓝 (S_mix n αs F)))
    (hmixed_schwinger_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_G (β_G k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_G (αs i) k) F.1 -
          latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (αs i) k) F.1) atTop (𝓝 0))
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_schwinger : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k : Fin n)
      (F : OffDiagSchwartzSubmodule n),
      S_mix n αs F =
        ∑ u ∈ (toBasis (αs k)).support,
          ((toBasis (αs k) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k (basisChan u)) F)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
            (fun i ↦ φ_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger s_sc (β_sc k) (cube4 (N_lat k)) (a_lat k) n
                (fun i ↦ φ_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0)) :
    MCTensorSO4System S S_mix θ_sign where
  hmc_os := hmc_os
  hθ_tag := hθ_tag
  hθ_dichot := hθ_dichot
  hScalar_eq := hScalar_eq
  hReal_mix := hReal_mix
  hPerm_mix := hPerm_mix
  C_chan := C_chan
  hC_chan_ge_one := hC_chan_ge_one
  p_chan := p_chan
  hShell_growth := hShell_growth
  SectorIdx := SectorIdx
  secDim := secDim
  basisChan := basisChan
  secScalar := secScalar
  idxScalar := idxScalar
  hSecScalar_dim := hSecScalar_dim
  hBasis_scalar := hBasis_scalar
  secPseudo := secPseudo
  idxPseudo := idxPseudo
  hSecPseudo_dim := hSecPseudo_dim
  hBasis_pseudo := hBasis_pseudo
  secStress := secStress
  equivStress := equivStress
  hBasis_stress := hBasis_stress
  secCurv := secCurv
  equivCurv := equivCurv
  hBasis_curv := hBasis_curv
  toBasis := toBasis
  hToBasis_basis := hToBasis_basis
  hToBasis_theta := hToBasis_theta
  hToBasis_schwinger := hToBasis_schwinger
  D_so4 := D_so4
  hD_one := hD_one
  hD_mul := hD_mul
  hD_cont := hD_cont
  hD_scalar := hD_scalar
  hD_pseudo := hD_pseudo
  hD_rot01_theta := hD_rot01_theta
  hD_so3_theta := hD_so3_theta
  M_cso4 := M_cso4
  hM_holo_rot01 := hM_holo_rot01
  hM_scalar := hM_scalar
  hM_pseudo := hM_pseudo
  hM_stress := hM_stress
  hM_curv := hM_curv
  hM_embedSO4 := hM_embedSO4
  hSchwinger_so4_basis :=
    multichannel_so4_schwinger_covariance_from_cover_defect s_G s_sc N_lat a_lat β_G β_sc
      φ_G φ_sc S_mix hLat_mix hmixed_schwinger_diff secDim basisChan D_so4 hrot_sc

/-! ## Section 4 (`MCGS4`): Master Zero-`Set.univ` Layer-3B Synthesis & `Set.univ` vs `G_good`
Collar Dichotomy -/

/-- **`MCGS4b` (`goodEvent_empty_tail_vs_setUniv_collar_dichotomy` — zero open hypotheses):**
    Two-sided control separating `Set.univ` from measurable small-field `G_good`:
    1. `(Set.univ)ᶜ.indicator 1 = 0` and `ymExpect4D G_sc s β (cube4 M) ((Set.univ)ᶜ.indicator 1) =
       0` unconditionally;
    2. Conversely, for any `G_good`, any rough exterior configuration `W_rough ∉ G_good`, any
       `0 < c₀`, and any `0 ≤ C_dip`, there exists `R_cut : ℕ` such that for all `r ≥ R_cut`, any
       collar observable `K_collar` with `c₀ / ((r : ℝ) + 2) ^ 2 ≤ |K_collar r W_rough|` violates
       the uniform `Set.univ` `(r + 2)⁻⁷` bound at `W_rough ∈ Set.univ` while satisfying the
       `G_good`-restricted `(r + 2)⁻⁷` bound vacuously at `W_rough`. -/
theorem goodEvent_empty_tail_vs_setUniv_collar_dichotomy
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {s : G_sc → ℝ} (hs : Continuous s) (β : ℝ) (M : ℕ) [NeZero M] :
    ((Set.univ : Set (Link4D (cube4 M) → G_sc))ᶜ.indicator (fun _ ↦ (1 : ℝ)) = 0 ∧
      ymExpect4D G_sc s β (cube4 M)
        ((Set.univ : Set (Link4D (cube4 M) → G_sc))ᶜ.indicator (fun _ ↦ (1 : ℝ))) = 0) ∧
    (∀ (G_good : Set (Link4D (cube4 M) → G_sc))
      (W_rough : Link4D (cube4 M) → G_sc),
      W_rough ∉ G_good →
      ∀ {c₀ C_dip : ℝ}, 0 < c₀ → 0 ≤ C_dip →
        ∃ R_cut : ℕ, ∀ (r : ℕ) (K_collar : ℕ → (Link4D (cube4 M) → G_sc) → ℝ),
          R_cut ≤ r →
          c₀ / ((r : ℝ) + 2) ^ 2 ≤ |K_collar r W_rough| →
          (W_rough ∈ (Set.univ : Set (Link4D (cube4 M) → G_sc)) ∧
            C_dip / ((r : ℝ) + 2) ^ 7 < |K_collar r W_rough|) ∧
          (∀ W ∈ G_good, W = W_rough →
            |K_collar r W| ≤ C_dip / ((r : ℝ) + 2) ^ 7)) := by
  have hind0 : (Set.univ : Set (Link4D (cube4 M) → G_sc))ᶜ.indicator (fun _ ↦ (1 : ℝ)) = 0 := by
    ext U; simp
  have hexp0 : ymExpect4D G_sc s β (cube4 M)
      ((Set.univ : Set (Link4D (cube4 M) → G_sc))ᶜ.indicator (fun _ ↦ (1 : ℝ))) = 0 := by
    rw [hind0]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G_sc hs β (cube4 M) 0
  refine ⟨⟨hind0, hexp0⟩, ?_⟩
  intro G_good W_rough hW_not c₀ C_dip hc₀ hCdip
  refine ⟨Nat.ceil ((C_dip + 1) / c₀) + 1, fun r K_collar hr hK_lb ↦ ?_⟩
  refine ⟨⟨Set.mem_univ W_rough, ?_⟩, fun W hW hWW ↦ (hW_not (hWW ▸ hW)).elim⟩
  let u : ℝ := (r : ℝ) + 2
  have hu1 : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hceil_lt : (C_dip + 1) / c₀ < u := by
    have h1 : (C_dip + 1) / c₀ ≤ (Nat.ceil ((C_dip + 1) / c₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((C_dip + 1) / c₀) + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    dsimp [u]; linarith
  have hu_le_u5 : u ≤ u ^ 5 := le_self_pow₀ hu1 (by decide)
  have hdiv_lt : C_dip < c₀ * u ^ 5 := by
    have hmul : C_dip + 1 < c₀ * u := (div_lt_iff₀' hc₀).mp hceil_lt
    have hmul5 : c₀ * u ≤ c₀ * u ^ 5 := mul_le_mul_of_nonneg_left hu_le_u5 hc₀.le
    linarith
  have h7_lt : C_dip / u ^ 7 < c₀ / u ^ 2 := by
    have hu5_pos : 0 < u ^ 5 := pow_pos hu_pos 5
    have hu7_pos : 0 < u ^ 7 := pow_pos hu_pos 7
    have hrew : (c₀ * u ^ 5) / u ^ 7 = c₀ / u ^ 2 := by
      have hp : u ^ 7 = u ^ 2 * u ^ 5 := by ring
      rw [hp, mul_div_mul_right c₀ (u ^ 2) hu5_pos.ne']
    rw [← hrew]
    exact div_lt_div_of_pos_right hdiv_lt hu7_pos
  exact lt_of_lt_of_le h7_lt hK_lb

/-- **`MCGS4-lim` (`IsQuotientMixedLatticeLimitAlong`), added 2026-11-28.** The mixed family
    `S_mix` is the limit of the centred lattice channel functionals of the quotient carrier along
    the sequence of steps `ν`. The body is the first conjunct that
    `goodEvent_cover_to_quotient_schwinger_and_shell_growth` returns for its family, with the
    renormalisation tower `P_full` and the steps `ν` as parameters. The excited-channel hypothesis
    of `MCGS4a` and of its successors is asked only of a family with this property. Asked of every
    family it is refuted: from any one `MCTensorSO4System` a second one over the same scalar
    family is built in which every displaced-plaquette channel has the zero state (the stake
    page's section 9C). -/
def IsQuotientMixedLatticeLimitAlong
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K : ℕ → ℕ)
    (P_full : CurvatureRenormTower4D) (ν : ℕ → ℕ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    Prop :=
  let N'_lat := fun k : ℕ ↦ twoLoopTorusSide M₁ K (ν k)
  let a'_lat := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₁ (ν k)
  let β'_G := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z'_lat := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁)
    (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z'_lat k) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_full ν
  ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
    have : ∀ k : ℕ, NeZero (N'_lat k) := fun k ↦ ⟨(twoLoopTorusSide_pos
      (Nat.pos_of_ne_zero (NeZero.ne M₁)) K (ν k)).ne'⟩
    Tendsto (fun k : ℕ ↦
      latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
        (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k)
        F_s.1)
      atTop (𝓝 (S_mix n αs F_s))

/-- **`MCGS4a` (`layer3B_clayComplete_of_goodEvent_cover_uv_ward_and_ope`):**
    Master Stage-4 Layer-3B zero-`Set.univ` synthesis theorem welding `MCGS1`
    (`mcFullyCenteredRenormTower4D`
    rank-4 Riemann subtraction bridge without `c_curvQuad_sub = 0`), `MCGS2` (unconditional `V₀`
    state-kernel discharge for `0^{-+}` and `2^{++}_{01}` reflection-pair excitations), `MCGS3`
    (`G_good` small-field Duhamel collar shell bound, two-bridge `freeAlphaSchedule` extraction,
    and rate-free `SO(4)` `MCTensorSO4System`), `MCLU3b` (`latRenormSymDivStress → 0`), and `MCUV4c`
    (`lattice_shortDistance_ope_of_siteCorr_ope_kernel`) to inhabit both
    `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_goodEvent_cover_uv_ward_and_ope
    {E_ope : OPERemainderExponent4D}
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
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq
          (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
          (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
          (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
            (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
            (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) n F_s.1)
        atTop (𝓝 (S n F_s)))
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hUrs : ∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0)
    {c_AF : ℝ} (hc_AF : 0 < c_AF)
    (hLat_af_ν₀ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
              (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))
              (twoLoopSpacing ℓ_conf M₁ (ν₀ k))
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) (ν₀ k))
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₁ K (ν₀ k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (β_sc : ℕ → ℝ) (r_loc_sc : FullChannelIdx4D → ℕ) (r_max_sc : ℕ → ℕ)
    (hr_le_max : ∀ (α : FullChannelIdx4D) (m : ℕ), r_loc_sc α ≤ r_max_sc m)
    (hr_sc_zero : Tendsto
      (fun m : ℕ ↦ (r_max_sc m : ℝ) * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {κ : ℝ} (hκ : 0 < κ)
    (c_amp C_dip B_ψ : FullChannelIdx4D → ℝ)
    (hCdip : ∀ α : FullChannelIdx4D, 0 ≤ C_dip α)
    (hBψ : ∀ α : FullChannelIdx4D, 0 ≤ B_ψ α)
    (ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hψ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (ψ_sc α m z))
    (hψ_shift : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      ψ_sc α m (x + v) (shiftConfig v U) = ψ_sc α m x U)
    (hψ_loc : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U₁ U₂ : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r_loc_sc α) z e.1 → U₁ e = U₂ e) →
      ψ_sc α m z U₁ = ψ_sc α m z U₂)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc),
      |ψ_sc α m z U| ≤ B_ψ α)
    (G_good : ∀ m : ℕ, ℝ → Set (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc))
    (hG_meas : ∀ (m : ℕ) {δ : ℝ}, 0 < δ → MeasurableSet (G_good m δ))
    {C_lf : ℝ} (hClf : 0 ≤ C_lf)
    (hlf_mc : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
      ymExpect4D G_sc F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
        ((G_good m δ)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          C_lf * Real.exp (-(2 * κ * (R_m : ℝ))))
    (hcov_good : ∀ (α : FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let R_m := uvAnnulusRadius δ (twoLoopSpacing ℓ_conf M₁ m)
        ∀ r : ℕ, R_m ≤ r → r < 2 * R_m →
          ∀ W₀ ∈ G_good m δ, ∀ W₁ ∈ G_good m δ,
            ∀ p ∈ mcCollarBoundaryPlaqs M_m r 0,
              ∀ t ∈ Set.Icc (0 : ℝ) 1,
                |mcDuhamelSinglePlaqCollarCov G_sc F_sc.wilsonPlaq (β_sc m) M_m r 0
                  (ψ_sc α m 0) W₀ W₁ p t| ≤
                  C_dip α / ((r : ℝ) + 2) ^ (3 + fullChanDim4D α))
    {δ_Z : ℝ} (hδ_Z : 0 < δ_Z) (L_box : ℕ)
    (q_ord : ℕ → ℕ) (C_mon : ℕ → ℝ)
    (φ_tamed : FullChannelIdx4D → ∀ m : ℕ,
      Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G_sc) → ℝ)
    (hbridge1_loc :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            ∀ y ∈ offDiagShell4D n δ,
              y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
              |latticeMixedSiteCorr L.carrier.wilsonPlaq β_m (cube4 M_m) a_m n
                  (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep
                    (twoLoopTorusSide M₁ K)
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
                        (δ_Z / 2)))))
    (hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let β_m := twoLoopBetaSchedule G L β_cross δβ m
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((M_m : ℝ) * a_m / 4) →
            |latticeMixedSiteCorr
                (sheetTamedCoverPlaq F_sc π_G L.carrier.wilsonPlaq β_m
                  (freeAlphaSchedule δ_Z (twoLoopSpacing ℓ_conf M₁) (q_ord n) m))
                β_m (cube4 M_m) a_m n (fun i ↦ φ_tamed (αs i) m) y -
              latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) y| ≤ ε₂ m)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (hθ_dichot : ∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1)
    (hdiff_refl :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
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
                  (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                  (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1)
          atTop (𝓝 0))
    (hrefl_sc_asymp : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
                (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    {Δ_full δ_mesh : ℝ} (hΔ_full_pos : 0 < Δ_full) (hΔ_full_le : Δ_full ≤ Δ)
    (hδ_mesh : 0 < δ_mesh)
    (K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ)
    (S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hS_seq_diff : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        S_seq_full m n αs F_s -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (αs i) * a_m⁻¹ ^ (fullChanDim4D (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
        atTop (𝓝 0))
    (hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto κ_m atTop (𝓝 (K_mesh x)) ∧ Tendsto e_m atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m)
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (secScalar : SectorIdx) (idxScalar : Fin (secDim secScalar))
    (hSecScalar_dim : ∀ i : Fin (secDim secScalar), i = idxScalar)
    (hBasis_scalar : basisChan ⟨secScalar, idxScalar⟩ = embedTag4D .scalar0pp)
    (secPseudo : SectorIdx) (idxPseudo : Fin (secDim secPseudo))
    (hSecPseudo_dim : ∀ i : Fin (secDim secPseudo), i = idxPseudo)
    (hBasis_pseudo : basisChan ⟨secPseudo, idxPseudo⟩ = embedTag4D .pseudoscalar0mp)
    (secStress : SectorIdx) (equivStress : (Fin 4 × Fin 4) ≃ Fin (secDim secStress))
    (hBasis_stress : ∀ p : Fin 4 × Fin 4,
      basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2))
    (secCurv : SectorIdx)
    (equivCurv : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin (secDim secCurv))
    (hBasis_curv : ∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨secCurv, equivCurv p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2))
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_basis : ∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta : ∀ (α : FullChannelIdx4D) (u : Σ s : SectorIdx, Fin (secDim s)),
      u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m : ℕ) (α : FullChannelIdx4D) (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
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
                  (cube4 (twoLoopTorusSide M₁ K j))) P_ctr (basisChan u) m x U)
    (D_so4 : ∀ s : SectorIdx,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ → Fin (secDim s) → Fin (secDim s) → ℝ)
    (hD_one : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0)
    (hD_mul : ∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j)
    (hD_cont : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j))
    (hD_scalar : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1)
    (hD_pseudo : ∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1)
    (hD_rot01_theta : ∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i)
    (hD_so3_theta : ∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i)
    (M_cso4 : ∀ s : SectorIdx,
      ComplexSO4 →* Matrix (Fin (secDim s)) (Fin (secDim s)) ℂ)
    (hM_holo_rot01 : ∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i))
    (hM_scalar : ∀ g : ComplexSO4, M_cso4 secScalar g idxScalar idxScalar = 1)
    (hM_pseudo : ∀ g : ComplexSO4, M_cso4 secPseudo g idxPseudo idxPseudo = 1)
    (hM_stress : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 secStress g (equivStress p) (equivStress q) = mcWickConjMat2 g p q)
    (hM_curv : ∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 secCurv g (equivCurv p) (equivCurv q) = mcWickConjMat4 g p q)
    (hM_embedSO4 : ∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ))
    (hrot_sc : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
          (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp (basisChan (us i)) * a_m⁻¹ ^ (fullChanDim4D (basisChan (us i))))
              (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
            (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                  (c_amp (basisChan ⟨(us i).1, js i⟩) *
                    a_m⁻¹ ^ (fullChanDim4D (basisChan ⟨(us i).1, js i⟩)))
                  (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
        atTop (𝓝 0))
    (hward_G :
      haveI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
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
          atTop (𝓝 0))
    {R_0mp t_0mp v_0mp : ℝ} (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp) (hv_0mp : 0 < v_0mp)
    (f_0mp : SchwartzMap Spacetime4 ℂ)
    (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
    (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0)
    (hrefl_0mp : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D .pseudoscalar0mp) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D .pseudoscalar0mp)))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
      v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    {R_st t_st v_st : ℝ} (hR_st : 0 < R_st) (ht_st : 0 < t_st) (hv_st : 0 < v_st)
    (f_st : SchwartzMap Spacetime4 ℂ)
    (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
    (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0)
    (hrefl_st : ∀ᶠ m : ℕ in atTop,
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
        (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩
      let φ_m := centredShiftScale F_sc.wilsonPlaq
        (c_amp (embedTag4D (.stress2pp 0 1)) *
          a_m⁻¹ ^ (fullChanDim4D (embedTag4D (.stress2pp 0 1))))
        (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
      v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
          (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (q_norm : ℕ)
    (hSpec_witnesses :
      ∀ (μ : ℕ → ℕ), StrictMono μ →
      ∀ (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
            ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m).ne'⟩;
         IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
            (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
              (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix) →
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
                ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                  c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f) ∧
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
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir) G_s)⟫_ℂ)))
    (r_base : ℝ) (hr_base_pos : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (hWilsonC_power_log_bound :
      ∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a b K_ord k z‖ ≤
          ampBound a b K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a) : ℝ) -
                (fullChanDim4D (embedTag4D b) : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k))
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hsite_ope_sc :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          haveI : NeZero M_m := ⟨(twoLoopTorusSide_pos
            (Nat.pos_of_ne_zero (NeZero.ne M₁)) K m_idx).ne'⟩
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G_sc) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (fullChanDim4D α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a = .scalar0pp ∧ b = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4
                (quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
                  (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G)
                (euclidNorm4 w) : ℂ)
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
                |ε_ope m_idx|) :
    Nonempty (ClayCompleteYangMills4D G L) ∧
    Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) := by
  have hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0 :=
    quotientLimit_im_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x) :=
    quotientLimit_onePoint_eq_zero_of_conv L (ℓ_conf := ℓ_conf) (M₁ := M₁)
      (β_cross := β_cross) (δβ := δβ) (K := K) (ν₀ := ν₀) hconv_G
  have hM₁ : 0 < M₁ := Nat.pos_of_ne_zero (NeZero.ne M₁)
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    goodEvent_cover_to_quotient_schwinger_and_shell_growth F_sc π_G L F_faith hℓ hβc hδ_lo
      hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs hc_AF
      hLat_af_ν₀ P_ctr β_sc r_loc_sc r_max_sc hr_le_max hr_sc_zero hκ c_amp C_dip B_ψ hCdip hBψ
      ψ_sc hψ_cont hψ_shift hψ_loc hψ_bdd G_good hG_meas hClf hlf_mc hcov_good hδ_Z L_box q_ord
      C_mon φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq hdiff_refl hrefl_sc_asymp hΔ_full_pos
      hδ_mesh K_mesh S_seq_full hS_seq_diff hgapE_full
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  let N'_lat := fun k : ℕ ↦ N_lat (ν k)
  let a'_lat := fun k : ℕ ↦ a_lat (ν k)
  let β'_G := fun k : ℕ ↦ β_G (ν k)
  let φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat (ν k)) (β'_G k) (cube4 (N'_lat k))
  let renorm' := subseqRenormTower4D P_ctr ν
  let φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' α k
  let φ'_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G_sc) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (c_amp α * (a'_lat k)⁻¹ ^ (fullChanDim4D α)) (β_sc (ν k)) (cube4 (N'_lat k))
      (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hToBasis_schwinger : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
      (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs F_s =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
    intro n αs k_slot F_s
    have hRHS_lim : Tendsto (fun k : ℕ ↦
        ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1)
        atTop
        (𝓝 (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            S_mix n (Function.update αs k_slot (basisChan u)) F_s)) :=
      tendsto_finsetSum _ fun u _ ↦ (hLat_mix n (Function.update αs k_slot (basisChan u))
        F_s).const_mul _
    refine tendsto_nhds_unique (hLat_mix n αs F_s) (hRHS_lim.congr fun k ↦ ?_)
    rw [latticeMixedSchwinger_apply_siteCorr]
    simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
    rw [← integral_finsetSum _ fun u _ ↦ by
      have hm : AEStronglyMeasurable (fun x : SpacetimeN n ↦
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)) volume :=
        (memLp_latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          _).aestronglyMeasurable
      exact ((F_s.1.integrable.bdd_mul
        (c := latticeMixedSiteCorrBound L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) n _) hm
        (Eventually.of_forall fun x ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_latticeMixedSiteCorr_le _ _ _ _ _ _ x)).congr
          (Eventually.of_forall fun x ↦ mul_comm _ _)).const_mul _]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
    have hpull_F : (∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) :
                ℂ))) =
        F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
          ((toBasis (αs k_slot) u : ℝ) : ℂ) *
            ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull_F]
    congr 1
    refine Eq.symm ?_
    have hcorr_lin : latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
          (a'_lat k) n (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support,
          toBasis (αs k_slot) u *
            latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
              (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
      unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
      have hfn_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦
          ∏ i : Fin n, φ'_G (αs i) k
            (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support,
            toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U := by
        funext U
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot)]
        have hslot := hToBasis_lat_eq (ν k) (αs k_slot)
          (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x k_slot)) U
        rw [← hobs_eq_ν (αs k_slot) k] at hslot
        rw [hslot, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
          Function.update_self, ← hobs_eq_ν (basisChan u) k, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hφ_cont_all : ∀ (β : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k))),
          Continuous (φ'_G β k z) := by
        intro β z
        have hφ0_g : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (g : Site4D (cube4 (N'_lat m)) → G) (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m y (fun e ↦ g e.1 * V e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp m y V :=
          fun _ _ _ _ ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_gauge_inv L.carrier]
        have hφ0_s : ∀ (m : ℕ) (y v : Site4D (cube4 (N'_lat m)))
            (V : Link4D (cube4 (N'_lat m)) → G),
            φ'_0pp m (y + v) (shiftConfig v V) = φ'_0pp m y V :=
          fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
        have hφ0_l : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m)))
            (V₁ V₂ : Link4D (cube4 (N'_lat m)) → G),
            (∀ e : Link4D (cube4 (N'_lat m)), SiteNear4D (cube4 (N'_lat m)) 1 y e.1 →
              V₁ e = V₂ e) → φ'_0pp m y V₁ = φ'_0pp m y V₂ :=
          fun _ y V₁ V₂ hV ↦ by
            unfold φ'_0pp rescaledCubeField aff
            rw [plaqCubeCellField_local L.carrier.wilsonPlaq y V₁ V₂ hV]
        have hφ0_c : ∀ (m : ℕ) (y : Site4D (cube4 (N'_lat m))), Continuous (φ'_0pp m y) :=
          fun _ y ↦ cont_aff _ _
            (fun w ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq w) y
        exact (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
          hφ0_g hφ0_s hφ0_l hφ0_c renorm' β k).2.2.2 z
      rw [hfn_sum]
      have hexp_sum : ∀ s_set : Finset (Σ s : SectorIdx, Fin (secDim s)),
          ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ s_set, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) =
          ∑ u ∈ s_set, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) := by
        intro s_set
        induction s_set using Finset.cons_induction with
        | empty =>
            simpa using Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G
              L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) 0
        | cons u₀ t_set hu₀ ih =>
            have hc_head : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                toBasis (αs k_slot) u₀ *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u₀) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            have hc_tail : Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦
                ∑ u ∈ t_set, toBasis (αs k_slot) u *
                  ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k
                    (idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)) U) :=
              continuous_finsetSum _ fun u _ ↦
                continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ_cont_all _ _)
            simp_rw [Finset.sum_cons]
            rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G
                L.carrier.continuous_wilsonPlaq (β'_G k) (cube4 (N'_lat k)) hc_head hc_tail,
              Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
      exact hexp_sum _
    rw [hcorr_lin, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ ↦ (Complex.ofReal_mul _ _).symm
  have hrot_sc_ν : ∀ (n : ℕ) (us : Fin n → Σ s : SectorIdx, Fin (secDim s))
      (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_sc (basisChan (us i)) k) (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
          ∑ js : (∀ i : Fin n, Fin (secDim (us i).1)),
            ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
              latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
                (fun i ↦ φ'_sc (basisChan ⟨(us i).1, js i⟩) k) F.1)
        atTop (𝓝 0) :=
    fun n us R F ↦ (hrot_sc n us R F).comp hν.tendsto_atTop
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 fullChanDim4D hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4 hrot_sc_ν
  have hSO3_sp : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
    intro R F_s
    let us : Fin 2 → Σ s : SectorIdx, Fin (secDim s) :=
      ![⟨secScalar, idxScalar⟩, ⟨secPseudo, idxPseudo⟩]
    have hus_chan : (fun k : Fin 2 ↦ basisChan (us k)) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
      funext k; fin_cases k
      · exact hBasis_scalar
      · exact hBasis_pseudo
    have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
        blockSO3Orthogonal R := Subtype.ext rfl
    have hcov : S_mix 2 (fun k ↦ basisChan (us k))
          (offDiagO4N 2 ⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ F_s) =
        ∑ js : (∀ i : Fin 2, Fin (secDim (us i).1)),
          ((∏ i : Fin 2, D_so4 (us i).1 (so4BlockSO3 R) (js i) (us i).2 : ℝ) : ℂ) *
            S_mix 2 (fun i ↦ basisChan ⟨(us i).1, js i⟩) F_s :=
      sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
    rw [hus_chan, hblk_eq] at hcov
    rw [hcov]
    let js₀ : ∀ i : Fin 2, Fin (secDim (us i).1) := fun i ↦ (us i).2
    have huniq : ∀ js : (∀ i : Fin 2, Fin (secDim (us i).1)), js = js₀ := by
      intro js; funext i; fin_cases i
      · exact hSecScalar_dim (js 0)
      · exact hSecPseudo_dim (js 1)
    rw [Finset.sum_eq_single js₀
      (fun js _ hne ↦ (hne (huniq js)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
    have hprod1 : (∏ k : Fin 2, D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
      rw [Fin.prod_univ_two]
      change D_so4 secScalar (so4BlockSO3 R) idxScalar idxScalar *
        D_so4 secPseudo (so4BlockSO3 R) idxPseudo idxPseudo = 1
      rw [hD_scalar, hD_pseudo, mul_one]
    have hjs0_chan : (fun k : Fin 2 ↦ basisChan ⟨(us k).1, js₀ k⟩) =
        ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := hus_chan
    rw [hprod1, Complex.ofReal_one, one_mul, hjs0_chan]
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k :=
    fun k ↦ (twoLoopSpacing_properties hℓ hM₁).1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) :=
    (twoLoopSpacing_properties hℓ hM₁).2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
    intro m_ord ξ₀ i₀ ν_dir G_s _hord
    have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
      (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G
      (fun k ↦ β_sc (ν k)) ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _
      hM_shell_ν m_ord ξ₀ i₀ ν_dir G_s).2.1
    have hw_ν : Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
      refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      congr 2
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hj]
        exact (hobs_eq_ν (ξ₀ j) k).symm
    have hsum0 := hw_iff.mp hw_ν
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun μ_dir _ ↦ congrArg _ ?_
    apply Subtype.ext; ext x
    change (schwartzDirDerivCLM (slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir)) G_s.1) x =
      (schwartzDirDerivCLM (Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir))
        G_s.1) x
    have hv_eq : slotBasisVec (m_ord + 1) i₀ (basisVec4 μ_dir) =
        Function.update (0 : SpacetimeN (m_ord + 1)) i₀ (basisVec4 μ_dir) := by
      funext j; by_cases hj : j = i₀ <;> simp [slotBasisVec, hj]
    rw [hv_eq]
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun k x g U ↦ by
      unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun k x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_G_shift : ∀ (β : FullChannelIdx4D) (k : ℕ)
      (x v : Site4D (cube4 (N'_lat k))) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G β k (x + v) (shiftConfig v U) = φ'_G β k x U :=
    fun β k ↦ (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
      hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.1
  have hφ0_mean0 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      ymExpect4D G L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m))
        (rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)) x) = 0 := by
    intro m x
    unfold rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_G m)
        (cube4 (N_lat m))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) L.carrier.wilsonPlaq (β_G m)
      (plaqCubeCellField L.carrier.wilsonPlaq) (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hexp0_all := (mcMixCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_lat β_G base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0).1
  have hmean0_tag : ∀ t : CurvatureChannelTag4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G (embedTag4D t) k 0)) atTop (𝓝 0) := by
    intro t
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [hobs_eq_ν]
    exact (hexp0_all t (ν k) 0).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp) (hmean0_tag .pseudoscalar0mp)
    hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ'_sc sys hTimeRefl
    hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1)) (hmean0_tag (.stress2pp 0 1))
    hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos (hν.tendsto_atTop.eventually hrefl_st)).2
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hsite_ope_ν :
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ k : ℕ in atTop,
          ∀ x : SpacetimeN (n + 2),
            x ∈ offDiagShell4D (n + 2) (euclidNorm4 z / 2) →
            x ∈ ballN (n + 2) R_pkt →
            x ∈ ballN (n + 2) ((N'_lat k : ℝ) * a'_lat k / 4) →
            euclidNormSq4 (x 0 - (x₀ + (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            euclidNormSq4 (x 1 - (x₀ - (1 / 2 : ℝ) • z)) ≤ ρ ^ 2 →
            (∀ j : Fin n, δ_spec ^ 2 ≤ euclidNormSq4 (x j.succ.succ - x₀)) →
            (∀ i j : Fin n, i ≠ j →
              δ_spec ^ 2 ≤ euclidNormSq4 (x i.succ.succ - x j.succ.succ)) →
            ‖((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                  (a'_lat k) (n + 2)
                  (fun i ↦ φ'_sc ((Fin.cons (embedTag4D a)
                    (Fin.cons (embedTag4D b) γs) : Fin (n + 2) → FullChannelIdx4D) i) k)
                  x : ℝ) : ℂ) -
              (cid_G a b z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) n (fun j ↦ φ'_sc (γs j) k)
                    (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a b K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k))
                    (a'_lat k) (n + 1)
                    (fun i ↦ φ'_sc ((Fin.cons (opeBasis a b K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i) k)
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a b K_ord n γs x₀ δ_spec) * (euclidNorm4 z) ^ (E_ope.M K_ord) +
                |ε_ope k| := by
    intro a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
      hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
    exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope hsite_ope_ν
  obtain ⟨hExc_weyl, hPoly_exc, hLoop_up, hLoop_lo, hDim_unb, hLoc_noether⟩ :=
    hSpec_witnesses μ hμ S_mix hLat_mix sys hTimeRefl
  have hconv_G_ν : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (φ'_0pp k) n F_s.1)
        atTop (𝓝 (S n F_s)) :=
    fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop
  have hLat_af_ν : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
            (φ'_0pp k) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
    exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
      hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩
  exact layer3B_clayComplete_of_subSymm_tensor_system_and_ward_ope
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws hconv_G_ν ho4 hEuclid hgap
    hUrs hc_AF hLat_af_ν renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix _ hM_shell_ν hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_full_le hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm hLoop_up hLoop_lo hDim_unb
    hLoc_noether r_base hr_base_pos opeBasis offScalarIdentityC wilsonC logPower ampBound
    hWilsonC_power_log_bound _ hOPE_rem

end

end Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
