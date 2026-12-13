/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelGlaserBoostAndOPE4D
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Centered-Renormalization Weld Between `MCUV4a` and `MCG4` (`SynthesisCrownCenteredRenormWeld`)

Cross-layer seam bridge resolving the `c_curvQuad_sub` interface gap between:
- **`MCUV4a`** (`mcFullyCenteredRenormTower4D` in `MultiChannelCurvedUVAndOPEDischarge4D`,
  `38ee1dd9be`), which MUST set `c_curvQuad_sub = Z_curvQuad * fieldMean(latticeCurvQuadRaw)`
  (`≠ 0` on diagonal components such as `(0, 1, 0, 1)`) so all `274` primary curvature tags have
  exact finite-torus 1-point vanishing `ymExpect4D = 0` (`O(a_k^{-4})` vacuum tadpole subtracted),
  and
- **`MCLU5b` / `MCG4`** (`layer3B_clayComplete_of_tensor_system_and_ward_ope` in
  `MultiChannelGlaserBoostAndOPE4D`, `d11f7092c8`), which previously asked for
  `hSub_zero : ∀ i j k l k, renorm.c_curvQuad_sub i j k l k = 0` solely to invoke `MCD3c`
  (`curvQuad_channelState_symmetries_of_renorm`).

We prove:
1. **`curvQuad_channelState_symmetries_of_pointwise_lattice`:** Generalizes `MCD3c` to require only
   pointwise lattice Riemann index symmetries of `latticeChannelObs4D ... (.curvQuad i j k l)`
   (eliminating `hSub_zero`, `hMix_zero`, and `hTr_zero`).
2. **`layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope`:** Specialization directly
   plugging `P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base` (`MCUV4a`) into
   `MCG4`, automatically discharging `hc_sub_zero` (`c_trace_sub = 0`) and pointwise Riemann
   symmetries from `base.Z_curvQuad` symmetry while preserving `ymExpect4D = 0` across all `274`
   primary curvature tags.

## What this file does not prove

- `layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope` is a conditional statement. Among
  its hypotheses are the mass gap (`hgap`, `hgap_mc`), the convergence of the lattice Schwinger
  functions (`hconv_G`, `hLat_mix`), short-distance asymptotic freedom (`hLat_af`), the
  off-diagonal laws (`hlaws`), and the Ward and operator-product hypotheses (`hEuclid_ward`,
  `hOPE_remainder`). None of them is proved here.
- `(UNB)` is not proved. `hoffB` is not proved. The four-dimensional continuum Yang–Mills mass gap
  is not proved.
- The drop-in form for an arbitrary renormalisation tower, named
  `layer3B_clayComplete_of_pointwise_curvQuad_and_ward_ope` in an earlier header of this file, is
  not declared in this file.
-/

set_option autoImplicit false

namespace SynthesisCrownCenteredRenormWeld

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecCellReflection4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagTimeGap
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSBoostForwardCone4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.OSGlobalPoincareGroupLaw4D
open Aperanton.OSRealTime
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.RadialTwoPointAndStressWard4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.QuotientCoverAndUVEquiv4D (faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange)

noncomputable section

/-- **Pointwise-Lattice Upgrade of `MCD3c`
    (`curvQuad_channelState_symmetries_of_pointwise_lattice`):**
    Transfers pointwise finite-torus Riemann index symmetries of
    `latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l))` to the continuum
    GNS `mcGNSChannelState`, with **zero `c_curvQuad_sub = 0` requirement** (hence compatible with
    vacuum-tadpole subtraction `mcFullyCenteredRenormTower4D` in `MCUV4a`). -/
theorem curvQuad_channelState_symmetries_of_pointwise_lattice
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_aux : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_aux)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_0pp : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (P : CurvatureRenormTower4D)
    (hCurv_pt : ∀ (i j k l : Fin 4) (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad j i k l)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j l k)) m x U =
        -latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U ∧
      latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad k l i j)) m x U =
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D (.curvQuad i j k l)) m x U)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun r ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (αs r) m) F.1)
        atTop (𝓝 (S_mix n αs F)))
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ r : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs r)) * S_mix (m + 1) αs F =
        ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn_mixed m αs (wickDiff m x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let ch := mcGNSChannelState (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly) hpos_W
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad j i k l)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad i j l k)) = -ch (embedTag4D (.curvQuad i j k l))) ∧
    (∀ i j k l : Fin 4,
      ch (embedTag4D (.curvQuad k l i j)) = ch (embedTag4D (.curvQuad i j k l))) := by
  intro ch
  let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
  have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
  have hsign_trans : ∀ (α₁ α₂ : CurvatureChannelTag4D) (s_gn : ℝ),
      tagWickPhase α₁ = tagWickPhase α₂ →
      (∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₁) m x U =
          s_gn * latticeChannelObs4D C R_aux N_lat φ_0pp P (embedTag4D α₂) m x U) →
      ch (embedTag4D α₁) = (s_gn : ℂ) • ch (embedTag4D α₂) := by
    intro α₁ α₂ s_gn hwick_eq hobs_eq
    ext f
    refine ext_of_mcGNSState_inner_eq W_mix hpos_W fun r βs F ↦ ?_
    let f1 : SchwartzMap (SpacetimeN 1) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
    change ⟪mcGNSState W_mix hpos_W r βs F, mcGNSState W_mix hpos_W 1 ![embedTag4D α₁] f1⟫_ℂ =
      ⟪mcGNSState W_mix hpos_W r βs F,
        (s_gn : ℂ) • mcGNSState W_mix hpos_W 1 ![embedTag4D α₂] f1⟫_ℂ
    rw [inner_smul_right, mcGNSState_inner_general, mcGNSState_inner_general]
    let ξ₁ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁]
    let ξ₂ : Fin (r + 1) → FullChannelIdx4D :=
      Fin.append (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂]
    have hS_rel : ∀ G_s : OffDiagSchwartzSubmodule (r + 1),
        S_mix (r + 1) ξ₁ G_s = (s_gn : ℂ) * S_mix (r + 1) ξ₂ G_s := by
      intro G_s
      have hlat : ∀ m : ℕ,
          latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
            (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) G_s.1 =
          (s_gn : ℂ) *
            latticeMixedSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m) (r + 1)
              (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) G_s.1 := by
        intro m
        rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
          ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hcorr : latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₁ a) m) x =
            s_gn * latticeMixedSiteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (r + 1) (fun a ↦ latticeChannelObs4D C R_aux N_lat φ_0pp P (ξ₂ a) m) x := by
          unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
          rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G C.wilsonPlaq (β_lat m)
            (cube4 (N_lat m))]
          congr 1; funext U
          rw [Fin.prod_univ_succAbove _ (Fin.last r), Fin.prod_univ_succAbove _ (Fin.last r)]
          have hlast₁ : ξ₁ (Fin.last r) = embedTag4D α₁ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₁] 0
          have hlast₂ : ξ₂ (Fin.last r) = embedTag4D α₂ :=
            Fin.append_right (fun a : Fin r ↦ βs (Fin.rev a)) ![embedTag4D α₂] 0
          have hinit : ∀ a : Fin r, ξ₁ ((Fin.last r).succAbove a) =
              ξ₂ ((Fin.last r).succAbove a) := fun a ↦ by
            have hcast : (Fin.last r).succAbove a = Fin.castAdd 1 a := by
              ext; simp [Fin.succAbove, Fin.lt_def]
            rw [hcast]; simp [ξ₁, ξ₂]
          simp only [hlast₁, hlast₂, hobs_eq, hinit]
          ring
        dsimp only
        rw [hcorr, Complex.ofReal_mul]; ring
      exact tendsto_nhds_unique (hLat_mix (r + 1) ξ₁ G_s)
        (((hLat_mix (r + 1) ξ₂ G_s).const_mul (s_gn : ℂ)).congr fun m ↦ (hlat m).symm)
    have hwick_prod : (∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₁ a)) =
        ∏ a : Fin (r + 1), fullWickPhase4D wickPhase_inr (ξ₂ a) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      refine Fin.addCases (fun _ ↦ by simp only [ξ₁, ξ₂, Fin.append_left]) (fun b ↦ ?_) a
      fin_cases b
      simp [ξ₁, ξ₂, fullWickPhase4D_tag, hwick_eq]
    have htube_eq : ∀ ζ ∈ ForwardTubeSet r,
        tubeFn_mixed r ξ₁ ζ = (s_gn : ℂ) * tubeFn_mixed r ξ₂ ζ := by
      intro ζ hζ
      suffices hz : (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) ζ = 0 from
        sub_eq_zero.mp hz
      have hH : DifferentiableOn ℂ
          (fun w ↦ tubeFn_mixed r ξ₁ w - (s_gn : ℂ) * tubeFn_mixed r ξ₂ w) (ForwardTubeSet r) :=
        (hHolo r ξ₁).sub ((hHolo r ξ₂).const_mul _)
      refine eq_zero_on_forwardTubeSet_of_schwinger_bridge_zero hH
        (fun G_s {τ₀} hτ₀ hgap ↦ ?_) ζ hζ
      have hord : ∀ x : SpacetimeN (r + 1), G_s.1 x ≠ 0 →
          ∀ j : Fin r, 0 < x j.succ 0 - x j.castSucc 0 :=
        fun x hx j ↦ lt_of_lt_of_le hτ₀ (hgap x hx j)
      have hb₁ := hBridge r ξ₁ G_s hord
      have hb₂ := hBridge r ξ₂ G_s hord
      have hint₁ := integrable_offDiag_mul_wick_of_gap (hHolo r ξ₁) G_s hτ₀ hgap
      have hint₂ := (integrable_offDiag_mul_wick_of_gap (hHolo r ξ₂) G_s hτ₀ hgap).const_mul
        (s_gn : ℂ)
      have hpt : ∀ x : SpacetimeN (r + 1),
          G_s.1 x * (tubeFn_mixed r ξ₁ (wickDiff r x) - (s_gn : ℂ) *
            tubeFn_mixed r ξ₂ (wickDiff r x)) =
          G_s.1 x * tubeFn_mixed r ξ₁ (wickDiff r x) -
            (s_gn : ℂ) * (G_s.1 x * tubeFn_mixed r ξ₂ (wickDiff r x)) := fun _ ↦ by ring
      simp_rw [hpt]
      rw [integral_sub hint₁ hint₂, integral_const_mul, ← hb₁, ← hb₂, hS_rel G_s, hwick_prod]
      ring
    have ht₁ := hbdry r ξ₁ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)
    have ht₂ := (hbdry r ξ₂ timeAxisEta timeAxisEta_mem_forwardCone4D
      (schwartzStarRevProd r 1 F f1)).const_mul (s_gn : ℂ)
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₁ (minkowskiTubeDiff r timeAxisEta ε x)) =
        (s_gn : ℂ) * (∫ x : SpacetimeN (r + 1),
          (schwartzStarRevProd r 1 F f1) x *
            tubeFn_mixed r ξ₂ (minkowskiTubeDiff r timeAxisEta ε x)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [htube_eq _ (fun j ↦ imVec4_minkowskiTubeDiff timeAxisEta_mem_forwardCone4D hε x j)]
      ring
    exact tendsto_nhds_unique (ht₁.congr' hev) ht₂
  refine ⟨fun i j k l ↦ ?_, fun i j k l ↦ ?_, fun i j k l ↦ ?_⟩
  · have h := hsign_trans (.curvQuad j i k l) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).1]; ring)
    simpa using h
  · have h := hsign_trans (.curvQuad i j l k) (.curvQuad i j k l) (-1)
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).2.1]; ring)
    simpa using h
  · have h := hsign_trans (.curvQuad k l i j) (.curvQuad i j k l) 1
      (by simp only [tagWickPhase]; ring)
      (fun m x U ↦ by rw [(hCurv_pt i j k l m x U).2.2, one_mul])
    simpa using h

/-- **Centered-Renormalization Upgrade of `MCG4`
    (`layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope`):**
    Welds `P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base` (`MCUV4a`) directly
    into `MCG4` (`MultiChannelGlaserBoostAndOPE4D`), removing `hSub_zero` (`c_curvQuad_sub = 0`),
    `hc_sub_zero`, `hMix_zero`, and `hTr_zero`, so `ymExpect4D = 0` holds across all `274` primary
    curvature tags at every finite spacing while inhabiting both `ClayCompleteYangMills4D G L` and
    `ClayCompleteFaithfulYangMills4D G F_faith`. -/
theorem layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope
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
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    {C_OS : ℝ} {q_OS : ℕ} (hEuclid : EuclideanFields S C_OS q_OS)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀)) Δ)
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1,
      S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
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
    (base_renorm : CurvatureRenormTower4D)
    {z_tr : ℝ} (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      let N_sub := fun j ↦ twoLoopTorusSide M₀ K (ν j)
      let β_sub := fun j ↦ twoLoopBetaSchedule G L β_cross δβ (ν j)
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (twoLoopSpacing ℓ_conf M₀ (ν k)) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell :
      let N_sub := fun j ↦ twoLoopTorusSide M₀ K (ν j)
      let β_sub := fun j ↦ twoLoopBetaSchedule G L β_cross δβ (ν j)
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * twoLoopSpacing ℓ_conf M₀ (ν k) / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (twoLoopSpacing ℓ_conf M₀ (ν k)) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν j))
                  (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) y| ≤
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
            fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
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
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  let N_sub := fun k : ℕ ↦ twoLoopTorusSide M₀ K (ν k)
  let a_sub := fun k : ℕ ↦ twoLoopSpacing ℓ_conf M₀ (ν k)
  let β_sub := fun k : ℕ ↦ twoLoopBetaSchedule G L β_cross δβ (ν k)
  let Z_sub := fun k : ℕ ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k)
  let φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ :=
    fun k ↦ rescaledCubeField L.carrier (Z_sub k) (β_sub k) (cube4 (N_sub k))
  let renorm := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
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
  have hφ_mean0 : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))),
      ymExpect4D G L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (φ_sub k x) = 0 := by
    intro k x
    unfold φ_sub rescaledCubeField aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k)) (continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x)
        continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq (β_sub k)
        (cube4 (N_sub k))]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 (N_sub k)) L.carrier.wilsonPlaq
      (β_sub k) (plaqCubeCellField L.carrier.wilsonPlaq)
      (plaqCubeCellField_shift L.carrier.wilsonPlaq)
    rw [hsh x, sub_self, mul_zero]
  have hCurv_pt := (mcFullyCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_sub β_sub base_renorm φ_sub hφ_cont hφ_mean0).2.2.2.2 hZ_curv_symm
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
    (canonicalWickPhaseInr θ_sign) S_mix tubeFn hHolo hPoly hBridge hEuclid_ward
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
  have hCurv := curvQuad_channelState_symmetries_of_pointwise_lattice L.carrier F_faith.rep
    N_sub a_sub β_sub φ_sub renorm hCurv_pt (canonicalWickPhaseInr θ_sign)
    S_mix hLat_mix tubeFn hHolo hPoly hBridge hpos_W
  have hExc0pp := excited_scalar0pp_of_pos_variance hC₀ hlaws ho4 hreal hEuclid hSchw1_zero
    tubeFn hHolo hPoly hScalar hpos_W
  have hPar := parity_orthog_of_lattice_reflAxis3_and_so3 L.carrier F_faith.rep N_sub a_sub β_sub
    Z_sub ha_pos renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix hSO3_sp tubeFn hHolo
    hPoly hBridge hpos_W
  have hAnom := quantum_trace_anomaly_of_renorm L.carrier F_faith.rep N_sub a_sub β_sub φ_sub
    hφ_cont renorm (fun _ ↦ rfl) hz_tr_ne hZ_tr_lim (canonicalWickPhaseInr θ_sign) S_mix hLat_mix
    tubeFn hHolo hPoly hBridge hpos_W
  let pair := reconstruct_jw1_and_cp10_with_wickPhase L N_sub hN_pos a_sub ha_pos ha_zero hIR
    β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap F_faith.rep renorm
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign)
    S_mix hLat_mix M_shell hM_shell tubeFn hHolo hPoly
    hScalar hBridge hLoc hPseudo hStress hCurv_so4
    hpos_W L_alg hL_one hL_mul hL_vac hL_shift hL_form hL_scalar hΔ_full_pos hΔ_full_le
    sys.hmc_os hgap_mc J_os hJ_vac hJ_time hCurv.1 hCurv.2.1 hCurv.2.2 hExcited_curvQuad_weyl
    hPar hExc0pp hExcited_pseudoscalar0mp hExcited_stress01 hPoly_excited q_norm
    hLoopPoly_norm_upper hLoopPoly_norm_lower hDim_filtration_unbounded
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub renorm (canonicalWickPhaseInr θ_sign) S_mix hLat_mix tubeFn hHolo hPoly hBridge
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

end

end SynthesisCrownCenteredRenormWeld

open SynthesisCrownCenteredRenormWeld in
#print axioms curvQuad_channelState_symmetries_of_pointwise_lattice
open SynthesisCrownCenteredRenormWeld in
#print axioms layer3B_clayComplete_of_mcFullyCenteredRenorm_and_ward_ope
