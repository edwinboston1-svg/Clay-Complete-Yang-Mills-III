/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelContinuumDischarges4D
import Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
import Aperanton.UVShortDistanceAFAndAnnulus4D
import Aperanton.UVPlanarSquareCumulantWeld4D

/-!
# Bridge helpers for `MCLU4a` and Intrinsic `UPSW3c` (`SynthesisCrownMCLU4aUrsell`)

A Lean `4.35.0` text providing:

1. `onePt_latticeMixedSiteCorr_and_schwinger_eq_origin` (`0` open hypotheses):
   exact torus-shift reduction of 1-point `latticeMixedSiteCorr` and `latticeMixedSchwinger` to
   `ymExpect4D G s β N (φ 0)`.
2. `onePt_schwinger_tube_and_vac_orthog_from_lattice` (`MCLU4a` Part 1):
   for any `α : FullChannelIdx4D` and arbitrary `wickPhase_inr`, asymptotic 1-point vanishing
   `ymExpect4D ... (φ_G α (ν' k) 0) → 0` implies `S_mix 1 ![α] = 0`, `tubeFn_mixed 0 ![α] = 0`,
   `boundaryDistOfTubeMixed ... 1 ![α] = 0`, and `⟪Ω_f, mcGNSChannelState ... α f⟫_ℂ = 0` for all
   `f : SchwartzMap Spacetime4 ℂ`.
3. `reflPair_cover_to_quotient_floor` (`MCLU4a` Part 2):
   transfers cover reflection-pair two-point positivity (`≥ v₀ > 0`) to `(G, L)` (`≥ v₀ / 2 > 0`
   eventually along `ν'` and `≥ v₀ > 0` on `S_mix 2 ![α, α]`).
4. `intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled` (intrinsic `(G_sc, L_sc, F_sc)` wrapper
   for `UPSW3c` with zero auxiliary quotient `L`).


## From which hypotheses
Each statement takes the hypotheses it names.

## Origin
A text of the working directory, compiled against the library and entered on 2026-12-14:
folder `STDLIB/build/aperanton/synthesis_crown_work`,
file `MCLU4aAndUrsellBridge.lean`.
-/

set_option autoImplicit false

namespace SynthesisCrownMCLU4aUrsell

open Filter Set Topology MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.LorentzForwardTube4D Aperanton.OSPoincareAndTube4D
open Aperanton.OSWightmanBoundaryAndLocality4D
open Aperanton.UVOctaveScales4D Aperanton.LatticePlanarSquareCumulant4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.ContinuumO4Restoration4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.OffDiagTubePolyBoundAndLocality4D
open Aperanton.OSBorchersPositivityAndWightmanTarget4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.BalabanMultiscaleDescent4D
open Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelOffDiagExtraction4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.UVPlanarSquareCumulantWeld4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-- **`MCLU4a` Origin Reduction (`onePt_latticeMixedSiteCorr_and_schwinger_eq_origin`,
    0 open hypotheses):**
    For any torus-shift-covariant site observable `φ`, the 1-point `latticeMixedSiteCorr` is
    identically constant equal to `ymExpect4D G s β N (φ 0)`, and 1-point `latticeMixedSchwinger`
    equals `(∫ x, F x) * ymExpect4D G s β N (φ 0)`. -/
theorem onePt_latticeMixedSiteCorr_and_schwinger_eq_origin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ_shift : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U) :
    (∀ x : SpacetimeN 1,
      latticeMixedSiteCorr s β N a 1 ![φ] x = ymExpect4D G s β N (φ 0)) ∧
    (∀ F : SchwartzMap (SpacetimeN 1) ℂ,
      latticeMixedSchwinger s β N a 1 ![φ] F =
        (∫ x : SpacetimeN 1, F x) * ((ymExpect4D G s β N (φ 0) : ℝ) : ℂ)) := by
  have hcorr : ∀ x : SpacetimeN 1,
      latticeMixedSiteCorr s β N a 1 ![φ] x = ymExpect4D G s β N (φ 0) := by
    intro x
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let v : Site4D N := idxSite N (cellIdx a 1 x 0)
    have hprod : (fun U : Link4D N → G ↦
        ∏ i : Fin 1, (![φ] : Fin 1 → Site4D N → (Link4D N → G) → ℝ) i
          (idxSite N (cellIdx a 1 x i)) U) = φ v := by
      funext U
      rw [Fin.prod_univ_one]
      rfl
    rw [hprod]
    refine (ymExpect4D_shiftConfig (G := G) (N := N) s β v (φ v)).symm.trans ?_
    refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
    have hsh := hφ_shift 0 v U
    rwa [zero_add] at hsh
  refine ⟨hcorr, fun F ↦ ?_⟩
  rw [latticeMixedSchwinger_apply_siteCorr]
  simp_rw [hcorr]
  exact integral_mul_const _ _

/-- **`MCLU4a` Part 1 (`onePt_schwinger_tube_and_vac_orthog_from_lattice`):**
    For any channel `α : FullChannelIdx4D` and arbitrary `wickPhase_inr`, asymptotic 1-point
    lattice expectation vanishing `ymExpect4D ... (φ_G α (ν' k) 0) → 0` implies:
    1. `S_mix 1 ![α] = 0` on `OffDiagSchwartzSubmodule 1`;
    2. `tubeFn_mixed 0 ![α] = 0` identically;
    3. `boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly 1 ![α] = 0`;
    4. `⟪mcGNSVacuum W_mix hpos_W, mcGNSChannelState W_mix hpos_W α f⟫_ℂ = 0` for ALL
       `f : SchwartzMap Spacetime4 ℂ`. -/
theorem onePt_schwinger_tube_and_vac_orthog_from_lattice
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (φ_G : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (ν' : ℕ → ℕ)
    (α : FullChannelIdx4D)
    (hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_lat (ν' k))))
      (U : Link4D (cube4 (N_lat (ν' k))) → G),
      φ_G α (ν' k) (x + v) (shiftConfig v U) = φ_G α (ν' k) x U)
    (hmean_zero : Tendsto (fun k : ℕ ↦
      ymExpect4D G s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (φ_G α (ν' k) 0)) atTop (𝓝 0))
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_one : ∀ F : OffDiagSchwartzSubmodule 1,
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (a_lat (ν' k)) 1
          ![φ_G α (ν' k)] F.1)
        atTop (𝓝 (S_mix 1 ![α] F)))
    (wickPhase_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → ℂ)
    (tubeFn_mixed : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn_mixed m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn_mixed m αs))
    (hBridge0 : ∀ F : OffDiagSchwartzSubmodule 1,
      (∀ x : SpacetimeN 1, F.1 x ≠ 0 → ∀ j : Fin 0, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin 1, fullWickPhase4D wickPhase_inr (![α] i)) * S_mix 1 ![α] F =
        ∫ x : SpacetimeN 1, F.1 x * tubeFn_mixed 0 ![α] (wickDiff 0 x))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly)) :
    let W_mix := boundaryDistOfTubeMixed tubeFn_mixed hHolo hPoly
    S_mix 1 ![α] = 0 ∧
    tubeFn_mixed 0 ![α] = 0 ∧
    W_mix 1 ![α] = 0 ∧
    (∀ f : SchwartzMap Spacetime4 ℂ,
      ⟪mcGNSVacuum W_mix hpos_W, mcGNSChannelState W_mix hpos_W α f⟫_ℂ = 0) := by
  intro W_mix
  have hS1_zero : S_mix 1 ![α] = 0 := by
    ext F
    have hmeanC : Tendsto (fun k : ℕ ↦
        (∫ x : SpacetimeN 1, F.1 x) *
          ((ymExpect4D G s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (φ_G α (ν' k) 0) : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have hc : Tendsto (fun k : ℕ ↦
          ((ymExpect4D G s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (φ_G α (ν' k) 0) : ℝ) : ℂ))
          atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hmean_zero
      simpa using hc.const_mul (∫ x : SpacetimeN 1, F.1 x)
    have hseq : (fun k : ℕ ↦
        latticeMixedSchwinger s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (a_lat (ν' k)) 1
          ![φ_G α (ν' k)] F.1) =
        fun k ↦ (∫ x : SpacetimeN 1, F.1 x) *
          ((ymExpect4D G s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (φ_G α (ν' k) 0) : ℝ) : ℂ) :=
      funext fun k ↦ (onePt_latticeMixedSiteCorr_and_schwinger_eq_origin
        s (β_lat (ν' k)) (cube4 (N_lat (ν' k))) (a_lat (ν' k))
        (φ_G α (ν' k)) (hφ_shift k)).2 F.1
    exact tendsto_nhds_unique (hLat_one F) (hseq ▸ hmeanC)
  let c₀ : ℂ := tubeFn_mixed 0 ![α] 0
  have hT0_const : ∀ z : Fin 0 → Fin 4 → ℂ, tubeFn_mixed 0 ![α] z = c₀ :=
    fun z ↦ congrArg _ (Subsingleton.elim z 0)
  have hc₀_zero : c₀ = 0 := by
    let B := afAlignedRefBump4D 1 one_pos
    let F_fn : SchwartzMap (SpacetimeN 1) ℂ :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE B.f
    have hF_sep : IsOffDiagWithSep 1 1 B.R F_fn :=
      ⟨one_pos, B.hR, fun x hx ↦ ⟨fun i ↦ by
        fin_cases i
        exact B.hf_bdd (x 0) hx,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩
    let B₁ : OffDiagSchwartzSubmodule 1 := ⟨F_fn, ⟨1, B.R, hF_sep⟩⟩
    have hbr := hBridge0 B₁ (fun _ _ j ↦ j.elim0)
    rw [hS1_zero, LinearMap.zero_apply, mul_zero] at hbr
    have hcongr : ∀ x : SpacetimeN 1,
        B₁.1 x * tubeFn_mixed 0 ![α] (wickDiff 0 x) = B₁.1 x * c₀ :=
      fun x ↦ by rw [hT0_const]
    simp_rw [hcongr, integral_mul_const] at hbr
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) Spacetime4
    have hB1_int : (∫ x : SpacetimeN 1, B₁.1 x) = ∫ v : Spacetime4, B.f v := by
      have h1 := hmp.integral_comp' (fun v : Spacetime4 ↦ B.f v)
      exact (integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)).trans h1
    have hB1_ne : (∫ x : SpacetimeN 1, B₁.1 x) ≠ 0 := by
      intro hz
      have hre : (∫ v : Spacetime4, B.f v).re = 0 := by
        rw [← hB1_int, hz, Complex.zero_re]
      linarith [B.hf_int_pos]
    exact (mul_eq_zero.mp hbr.symm).resolve_left hB1_ne
  have hT0_zero : tubeFn_mixed 0 ![α] = 0 := by
    funext z; rw [hT0_const z, hc₀_zero]; rfl
  have hW1_zero : W_mix 1 ![α] = 0 := by
    ext g
    have hbdry := (boundaryDistOfTubeMixed_zero_and_shift tubeFn_mixed hHolo hPoly).2.1
      0 ![α] timeAxisEta timeAxisEta_mem_forwardCone4D g
    have h0_ε : ∀ ε : ℝ, (∫ x : SpacetimeN 1,
        g x * tubeFn_mixed 0 ![α] (minkowskiTubeDiff 0 timeAxisEta ε x)) = 0 :=
      fun ε ↦ by simp_rw [hT0_zero, Pi.zero_apply, mul_zero, integral_zero]
    simp_rw [h0_ε] at hbdry
    exact tendsto_nhds_unique hbdry tendsto_const_nhds
  refine ⟨hS1_zero, hT0_zero, hW1_zero, fun f ↦ ?_⟩
  let F₁ : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  change ⟪mcGNSVacuum W_mix hpos_W, mcGNSState W_mix hpos_W 1 ![α] F₁⟫_ℂ = 0
  have hvac : mcGNSVacuum W_mix hpos_W = mcGNSState W_mix hpos_W 0 Fin.elim0 vacTest0 := by
    have hv0 : vacTest0 0 = 1 := by simp [vacTest0]
    rw [mcGNSState_zero, hv0, one_smul]
  rw [hvac, mcGNSState_inner_general]
  have hchan : Fin.append (fun k : Fin 0 ↦ Fin.elim0 (Fin.rev k)) ![α] = ![α] := by
    funext k; fin_cases k; rfl
  rw [hchan, hW1_zero]
  rfl

/-- **`MCLU4a` Part 2 (`reflPair_cover_to_quotient_floor`):**
    Transfers reflection-pair two-point positivity (`v₀ ≤ (L_sc k).re`, `0 < v₀`) from
    `(G_sc, F_sc)`
    to `(G, L)` (`v₀ / 2 ≤ (L_G k).re` eventually and `v₀ ≤ (S_val).re`). -/
theorem reflPair_cover_to_quotient_floor
    (L_G L_sc : ℕ → ℂ)
    (S_val : ℂ)
    {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hLat_G : Tendsto L_G atTop (𝓝 S_val))
    (hdiff_zero : Tendsto (fun k : ℕ ↦ L_G k - L_sc k) atTop (𝓝 0))
    (hfloor_sc : ∀ᶠ k : ℕ in atTop, v₀ ≤ (L_sc k).re) :
    (∀ᶠ k : ℕ in atTop, v₀ / 2 ≤ (L_G k).re) ∧ v₀ ≤ S_val.re := by
  have hre_diff : Tendsto (fun k : ℕ ↦ (L_G k - L_sc k).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp hdiff_zero
  have hev_half : ∀ᶠ k : ℕ in atTop, -(v₀ / 2) < (L_G k - L_sc k).re :=
    hre_diff.eventually (Ioi_mem_nhds (by linarith))
  have hfloor_G : ∀ᶠ k : ℕ in atTop, v₀ / 2 ≤ (L_G k).re := by
    filter_upwards [hfloor_sc, hev_half] with k hk_sc hk_d
    have hsub : (L_G k - L_sc k).re = (L_G k).re - (L_sc k).re := Complex.sub_re _ _
    linarith
  have hsc_lim : Tendsto L_sc atTop (𝓝 S_val) := by
    have h := hLat_G.sub hdiff_zero
    rw [sub_zero] at h
    exact h.congr fun k ↦ by ring
  have hre_sc : Tendsto (fun k : ℕ ↦ (L_sc k).re) atTop (𝓝 S_val.re) :=
    (Complex.continuous_re.tendsto S_val).comp hsc_lim
  exact ⟨hfloor_G, ge_of_tendsto hre_sc hfloor_sc⟩

private instance instNeZeroUvCoarseSide {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (s₁ m : ℕ) :
    NeZero (uvCoarseSide M₀ K s₁ m) :=
  ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) (fun _ ↦ K m) s₁).ne'⟩

/-- **Intrinsic `(G_sc, L_sc, F_sc)` Wrapper for `UPSW3c`
    (`intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled`):**
    Specializes `iterStapled_local_transfer_to_faithful_hUrsell4_lb` to `(G := G_sc, L := L_sc)`
    along `faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁` with **zero** auxiliary quotient `L`. -/
theorem intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₁ : ℕ} [NeZero M₁]
    {β_sc₁ : ℝ} (hβ_sc₁ : 2 * faithfulOneLoopSlope F_sc ≤ β_sc₁)
    {δβ_sc₁ : ℕ → ℝ} (hδ_sc₁ : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc₁ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₁ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_loc ε_tail ε_fib2 ε_fib4 : ℕ → ℝ)
    (hdesc : ∀ᶠ m : ℕ in atTop,
      let Nc := cube4 (uvCoarseSide M₁ K s₁ m)
      let r := m - s₁
      let β_sc := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_tail m ∧ 0 ≤ ε_fib2 m ∧
      g_floor ≤ |g_eff m| ∧
      ε_fib4 m + 4 * (B_loc + ε_tail m) ^ 3 * ε_tail m +
          6 * (B_loc + ε_tail m) ^ 2 * (2 * B_loc * ε_tail m + (ε_tail m) ^ 2) +
          3 * (2 * (B_loc + ε_tail m) ^ 2 * ε_fib2 m + (ε_fib2 m) ^ 2) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) *
          (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₁ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc),
          |iterCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V -
            ζ * Φ m x i V| ≤ ε_tail m) ∧
        (∀ V : Link4D Nc → G_sc,
          |iterCondProdDefect4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun i U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V| ≤ ε_fib4 m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ V : Link4D Nc → G_sc,
          |iterCondCov2 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U)
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x j) U) V| ≤ ε_fib2 m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r (Φ m x) -
            ymFreeUrsell4 (lieDimOf G_sc L_sc) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G_sc L_sc) (squareConfig4D r₀) *
            (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁)
            (faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)) m) T₀‖ := by
  let r_K : ℝ := killingCouplingRatio F_sc L_sc
  have hcov0 := faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule
    F_sc L_sc ℓ_conf M₁ (β_sc₁ / r_K) (fun k ↦ δβ_sc₁ k / r_K) 0
  have hr_pos : 0 < r_K := hcov0.1
  have hr_ne : r_K ≠ 0 := hr_pos.ne'
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G_sc L_sc := hcov0.2.1
  let β_c : ℝ := β_sc₁ / r_K
  let δβ_c : ℕ → ℝ := fun k ↦ δβ_sc₁ k / r_K
  have hsched_eq : ∀ m : ℕ,
      r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c m =
        faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ m := by
    intro m
    have hm := (faithfulTwoLoopBetaSchedule_eq_mul_twoLoopBetaSchedule
      F_sc L_sc ℓ_conf M₁ β_c δβ_c m).2.2.2
    have hb : r_K * β_c = β_sc₁ := mul_div_cancel₀ β_sc₁ hr_ne
    have hd : (fun k ↦ r_K * δβ_c k) = δβ_sc₁ :=
      funext fun k ↦ mul_div_cancel₀ (δβ_sc₁ k) hr_ne
    rw [hb, hd] at hm
    exact hm.symm
  have hβc : 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_c := by
    rw [le_div_iff₀ hr_pos]
    calc 2 * oneLoopBetaSlope4D G_sc L_sc * r_K
        = 2 * (r_K * oneLoopBetaSlope4D G_sc L_sc) := by ring
      _ = 2 * faithfulOneLoopSlope F_sc := by rw [← hsl_eq]
      _ ≤ β_sc₁ := hβ_sc₁
  have hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ_c m := by
    intro m
    rw [le_div_iff₀ hr_pos]
    calc -oneLoopBetaSlope4D G_sc L_sc * r_K
        = -(r_K * oneLoopBetaSlope4D G_sc L_sc) := by ring
      _ = -faithfulOneLoopSlope F_sc := by rw [← hsl_eq]
      _ ≤ δβ_sc₁ m := hδ_sc₁ m
  let C_Z_c : ℝ := C_Z / r_K ^ 2
  have hCZ_c : 0 ≤ C_Z_c := div_nonneg hC_Z (sq_nonneg r_K)
  have hs1_c : 1024 * C_Z_c ≤ (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) := by
    dsimp only [C_Z_c]
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hr_pos)]
    calc 1024 * C_Z
        ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ) := hs₁_large
      _ = (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) * r_K ^ 2 := by
          rw [hsl_eq]; ring
  have hε_c : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z_c / (twoLoopBetaSchedule G_sc L_sc β_c δβ_c (s₁ + j)) ^ 2 := by
    intro m j hj
    refine (hε_jac m j hj).trans_eq ?_
    rw [← hsched_eq (s₁ + j)]
    dsimp only [C_Z_c]
    field_simp [hr_ne]
  obtain ⟨T₀, δ4, hδ4, hUrs⟩ := iterStapled_local_transfer_to_faithful_hUrsell4_lb
    F_sc L_sc hℓ hβc hδ_lo K s₀ hs₁_pos hCZ_c hs1_c ε_jac aSeq hε_c hg_floor g_eff
    Φ hΦ_cont M_loc ε_tail ε_fib2 ε_fib4 (hdesc.mono fun m hm ↦ by
      dsimp only at hm ⊢
      rwa [hsched_eq m])
  refine ⟨T₀, δ4, hδ4, hUrs.mono fun m hm ↦ ?_⟩
  have hfun : (fun j : ℕ ↦ r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c j) =
      faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁ := funext hsched_eq
  rwa [hfun] at hm

end

end SynthesisCrownMCLU4aUrsell

open SynthesisCrownMCLU4aUrsell in
#print axioms onePt_latticeMixedSiteCorr_and_schwinger_eq_origin
open SynthesisCrownMCLU4aUrsell in
#print axioms onePt_schwinger_tube_and_vac_orthog_from_lattice
open SynthesisCrownMCLU4aUrsell in
#print axioms reflPair_cover_to_quotient_floor
open SynthesisCrownMCLU4aUrsell in
#print axioms intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled
