/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IdentityCoverClusterDischarge4D
import Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D

/-!
# Partner Reflection, Kronecker `SO(4)`/`ComplexSO4` Sectors, and Layer-3B Spectral/Weyl/Loop
  Discharges at the Identity Cover (`Aperanton.IdentityCoverSpecSO4AndReflDischarge4D`,
  `IC-S1` to `IC-S4` and `IC-C5`)

Staked in `DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`,
sections 9C–9G and 9Y.8 (Wall 3B.2).

## What this file proves

- `IC-S1a` (`centredShiftScale_cellRefl0_and_partner_eq_self`): for any continuous shift-covariant
  lattice observable `ψ` transforming by `θ ∈ {1, -1}` under `(cellRefl0, reflLinkConfig0)`,
  `fieldMean` vanishes identically when `θ = -1`, `centredShiftScale` inherits exact `cellRefl0`
  sign covariance, and `cellRefl0SymPartner θ (centredShiftScale ... ψ)` equals
  `centredShiftScale ... ψ` pointwise identically.
- `IC-S1b` (`idcRawField_and_schwinger_refl_exact_on_primary18`): at the identity cover
  (`F_sc.wilsonPlaq = L.carrier.wilsonPlaq`), across all `18` hypercube-centered primary tags
  `{.scalar0pp, .pseudoscalar0mp, .stress2pp μ ν}` and every finite level `m : ℕ` (both below and
  above `idcSwitchLevel`), `idcRawField` and its centred scaled partner have **identically zero**
  `hrefl_sc_asymp` Schwinger defect (`e_refl m = 0`).
- `IC-S1c` (`latticeCurvQuadRaw_electric_and_magnetic_cellRefl0`): proves exact zero-shift
  `cellRefl0` invariance of electric-electric `latticeCurvQuadRaw R 0 j 0 l` (`j, l ≠ 0`) and
  exact `+e_0` shift covariance of magnetic-magnetic `latticeCurvQuadRaw R i j k l`
  (`i, j, k, l ≠ 0`).
- `IC-S1d` (`hrefl_sc_asymp_of_shift_refl_and_shell_bound`): discharges multi-channel
  `hrefl_sc_asymp` (`e_refl m → 0` as `a_m → 0`) from continuity of Schwartz test functions under
  `O(a_m)` translations and a uniform off-diagonal shell bound (supplied automatically inside
  Layer 3B by `hweib_joint` + `hB_sub`) whenever `θ_sign α * φ α m (cellRefl0 x) (reflLinkConfig0 U)
  = φ α m (x + idxSite (cube4 (N_lat m)) (v_refl α)) U` eventually in `m`.
- `IC-S1e` (`cellRefl0SymPartner_wrong_parity_kills_plaq01`): Law-51 sharpness control proving
  that `w₀ := [(0, 0, 1)]` is strictly `cellRefl0`-even (`θ = +1`), so assigning `θ_sign = -1` on
  `embedPoly4D w₀` (permitted by `hθ_tag` and `hθ_dichot`) forces `cellRefl0SymPartner (-1) = 0`
  identically while the observable is non-zero on `SU2Group` (`cube4 2`).
- `IC-S2` (`KroneckerSectorIdx`, `kroneckerSectorPackage_laws`): constructive center-faithful
  `SO(4)`/`ComplexSO4` sector package over arbitrary `Higher : Type`, `higherRank : Higher → ℕ`,
  and `higherEmbed` into `DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D`
  (explicitly covering `embedAuxLoopPoly4D` so center-sensitive faithful loops never collapse into
  `MCTensorSO4DegenerateSystemControl4D`), discharging all `23` algebraic `θ_sign` / `SectorIdx` /
  `D_so4` / `M_cso4` / Wick-intertwining conjuncts with zero open hypotheses.
- `IC-S3` (`mcGNSChannelState_universal_seminorm_bound_of_p_uv_linear`,
  `mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear`,
  `identityCover_weyl_excited_of_reflPair_diff_pos`,
  `dim_filtration_unbounded_of_strictly_diag_dominant_gram`): upgrades `MCTW1a`/`MCTW1b` from
  `p_chan = fullChanDim4D` to arbitrary Round-R9 linearly bounded `p_uv`, discharges
  `hExcited_curvQuad_weyl` inside `Layer3BIdentityCoverClusterFreeHyp` from a single lattice
  magnetic-Weyl reflection-pair floor `hrefl_weyl`, and reduces `hDim_filtration_unbounded` to
  strict Gram diagonal dominance on `properPlaqPowerWord` and `nontrivialLoopPowerPoly`.
- `IC-S4` & `IC-C5` (`clusterFree_of_kroneckerSectors_shiftRefl_weyl_and_gram`,
  `Layer3BIdentityCoverSpecSO4ReducedHyp`, `Layer3BIdentityCoverSpecSO4ReducedAtLatticeLimitHyp`,
  `spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced`,
  `specSO4Reduced_of_kroneckerSectors_shiftRefl_and_gram`): keeps conjuncts `#1–#13, #40, #44–#46`
  byte-identical to `Layer3BIdentityCoverClusterFreeHyp` for seamless composition with Wall 3B.1,
  while retiring `q_norm`, `hLoopPoly_norm_upper`, `hLoopPoly_norm_lower`,
  `hExcited_curvQuad_weyl`, and the `r = 0 ∨ s = 0` vacuum edges of `hLocal_noether`, and
  delivering `GroundedYangMills4D`, `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`,
  global 2-point `HasTubePolyBound 1`, and `MCTA4a` CFT / IR-scale / trace-anomaly exclusions.

## What this file does not prove

- `(UNB)` (`swapDefect4D ≤ 1 / 80` along the faithful two-loop schedule) is not proved.
- `hoffB`, `hseq`, and `hmgf` (Layer-2A UV polymer / MGF inputs) are not proved.
- Remaining Layer-3B dynamical inputs (`hweib_joint`, `hrot_sc_mc`, `hward_G`, reflection-pair
  floors `hrefl_0mp`/`hrefl_st`/`hrefl_weyl`, single-channel poly/loop nonvanishing, Gram
  separation, excited-state `1 ≤ r ∧ 1 ≤ s` Noether normalization, and short-distance OPE) remain
  explicit hypotheses.
- The four-dimensional continuum Yang–Mills existence and mass gap problem is not proved.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverSpecSO4AndReflDischarge4D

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
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.PeterWeylFiniteCenterCore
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
open Aperanton.MultiChannelTraceAnomalyAndScaleExclusion4D
open Aperanton.MultiChannelTubeBoundO3WeylAndLoopNorm4D
open Aperanton.OSWightmanBoundaryAndLocality4D

noncomputable section

/-! ## Section 1 (`IC-S1`): Exact & Continuity Partner-Reflection Discharges (`hrefl_sc_asymp`) -/

section PartnerReflection

/-- **`IC-S1a` (`centredShiftScale_cellRefl0_and_partner_eq_self` — zero open hypotheses):**
    For any shift-covariant continuous observable `ψ` obeying `ψ (cellRefl0 x) U =
    θ * ψ x (reflLinkConfig0 U)` with `θ = 1 ∨ θ = -1`:
    1. When `θ = -1`, `fieldMean s β N ψ = 0` identically;
    2. `centredShiftScale s A β N ψ` inherits exact `cellRefl0` sign covariance;
    3. `cellRefl0SymPartner θ (centredShiftScale s A β N ψ) = centredShiftScale s A β N ψ`. -/
theorem centredShiftScale_cellRefl0_and_partner_eq_self
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (A β θ : ℝ) (hθ : θ = 1 ∨ θ = -1)
    (ψ : Site4D N → (Link4D N → G) → ℝ)
    (hψ_shift : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), ψ (cellRefl0 x) U = θ * ψ x (reflLinkConfig0 U)) :
    (θ = -1 → fieldMean s β N ψ = 0) ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      centredShiftScale s A β N ψ (cellRefl0 x) U =
        θ * centredShiftScale s A β N ψ x (reflLinkConfig0 U)) ∧
    (∀ (x : Site4D N) (U : Link4D N → G),
      cellRefl0SymPartner θ (centredShiftScale s A β N ψ) x U =
        centredShiftScale s A β N ψ x U) := by
  have hodd_mean : θ = -1 → fieldMean s β N ψ = 0 := by
    intro hm1
    unfold fieldMean
    have hsite := ymExpect4D_site_const (G := G) (N := N) s β ψ hψ_shift (cellRefl0 0)
    have hfn : ψ (cellRefl0 (0 : Site4D N)) = fun U ↦ -(ψ 0 (reflLinkConfig0 U)) := by
      funext U
      rw [hcell 0 U, hm1, neg_one_mul]
    rw [hfn, ymExpect4D_neg G s β N,
      ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (ψ 0)] at hsite
    linarith
  have hcs_cell : ∀ (x : Site4D N) (U : Link4D N → G),
      centredShiftScale s A β N ψ (cellRefl0 x) U =
        θ * centredShiftScale s A β N ψ x (reflLinkConfig0 U) := by
    intro x U
    unfold centredShiftScale aff
    rcases hθ with rfl | rfl
    · rw [hcell x U, one_mul, one_mul]
    · rw [hodd_mean rfl, hcell x U]
      ring
  refine ⟨hodd_mean, hcs_cell, fun x U ↦ ?_⟩
  unfold cellRefl0SymPartner
  have hinv := hcs_cell x (reflLinkConfig0 U)
  rw [reflLinkConfig0_involutive] at hinv
  have hθ_sq : θ * θ = 1 := by rcases hθ with rfl | rfl <;> norm_num
  calc (1 / 2 : ℝ) * (centredShiftScale s A β N ψ x U +
          θ * centredShiftScale s A β N ψ (cellRefl0 x) (reflLinkConfig0 U))
      = (1 / 2 : ℝ) * (centredShiftScale s A β N ψ x U +
          (θ * θ) * centredShiftScale s A β N ψ x U) := by rw [hinv, mul_assoc]
    _ = centredShiftScale s A β N ψ x U := by rw [hθ_sq]; ring

/-- Lifts site-shifted `cellRefl0` reflection covariance from a shift-covariant raw observable `ψ`
    (`θ * ψ (cellRefl0 x) (reflLinkConfig0 U) = ψ (x + v) U`, `θ ∈ {1, -1}`) directly to
    `centredShiftScale s A β N ψ` for arbitrary lattice shift `v : Site4D N`. -/
theorem centredShiftScale_shift_cellRefl0
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (A β θ : ℝ) (hθ : θ = 1 ∨ θ = -1) (v : Site4D N)
    (ψ : Site4D N → (Link4D N → G) → ℝ)
    (hψ_shift : ∀ (x w : Site4D N) (U : Link4D N → G), ψ (x + w) (shiftConfig w U) = ψ x U)
    (hshift_refl : ∀ (x : Site4D N) (U : Link4D N → G),
      θ * ψ (cellRefl0 x) (reflLinkConfig0 U) = ψ (x + v) U)
    (x : Site4D N) (U : Link4D N → G) :
    θ * centredShiftScale s A β N ψ (cellRefl0 x) (reflLinkConfig0 U) =
      centredShiftScale s A β N ψ (x + v) U := by
  rcases hθ with rfl | rfl
  · unfold centredShiftScale aff
    have h1 := hshift_refl x U
    rw [one_mul] at h1 ⊢
    rw [h1]
  · have hmean0 : fieldMean s β N ψ = 0 := by
      unfold fieldMean
      have hsv := ymExpect4D_site_const (G := G) (N := N) s β ψ hψ_shift v
      have hsc := ymExpect4D_site_const (G := G) (N := N) s β ψ hψ_shift (cellRefl0 0)
      have hfn : ψ v = fun W ↦ -(ψ (cellRefl0 0) (reflLinkConfig0 W)) := by
        funext W
        have h0 := hshift_refl 0 W
        rw [zero_add, neg_one_mul] at h0
        exact h0.symm
      rw [hfn, ymExpect4D_neg G s β N,
        ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (ψ (cellRefl0 0)), hsc] at hsv
      linarith
    unfold centredShiftScale aff
    rw [hmean0, ← hshift_refl x U]
    ring

/-- Predicate identifying the `18` hypercube-centered primary tags
    `{.scalar0pp, .pseudoscalar0mp, .stress2pp μ ν}` that carry exact finite-torus `cellRefl0`
    sign covariance at every level `m : ℕ`. -/
def IsPrimary18Tag4D : CurvatureChannelTag4D → Prop
  | .scalar0pp => True
  | .pseudoscalar0mp => True
  | .stress2pp _ _ => True
  | .curvQuad _ _ _ _ => False

/-- **`IC-S1b` (`idcRawField_and_schwinger_refl_exact_on_primary18` — zero open hypotheses):**
    At the identity cover (`F_sc.wilsonPlaq = L.carrier.wilsonPlaq`), for all `18` primary tags
    satisfying `IsPrimary18Tag4D` and every level `m : ℕ` (both below and above `idcSwitchLevel`),
    `idcRawField` and its `centredShiftScale` satisfy exact `cellRefl0` sign covariance, and for
    every tuple `ts : Fin n → CurvatureChannelTag4D` of such tags the `hrefl_sc_asymp` Schwinger
    difference vanishes **identically (`= 0`) at every finite `m : ℕ`**. -/
theorem idcRawField_and_schwinger_refl_exact_on_primary18
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) :
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    (∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      ψ_sc (embedTag4D t) m (cellRefl0 x) U =
        θ_sign (embedTag4D t) * ψ_sc (embedTag4D t) m x (reflLinkConfig0 U)) ∧
    (∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ),
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      cellRefl0SymPartner (θ_sign (embedTag4D t))
        (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m) (cube4 M_m)
          (ψ_sc (embedTag4D t) m)) =
      centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m) (cube4 M_m)
        (ψ_sc (embedTag4D t) m)) ∧
    (∀ (n : ℕ) (ts : Fin n → CurvatureChannelTag4D),
      (∀ i : Fin n, IsPrimary18Tag4D (ts i)) →
      ∀ (F_s : OffDiagSchwartzSubmodule n) (m : ℕ),
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ cellRefl0SymPartner (θ_sign (embedTag4D (ts i)))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv (embedTag4D (ts i)))) (β_sc m) (cube4 M_m)
                (ψ_sc (embedTag4D (ts i)) m))) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
            (fun i ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (ts i)))) (β_sc m) (cube4 M_m)
              (ψ_sc (embedTag4D (ts i)) m)) F_s.1 = 0) := by
  intro _ ψ_sc
  have hraw_cell : ∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      ψ_sc (embedTag4D t) m (cellRefl0 x) U =
        θ_sign (embedTag4D t) * ψ_sc (embedTag4D t) m x (reflLinkConfig0 U) := by
    intro t ht m x U
    dsimp only [ψ_sc, idcRawField]
    rw [hθ_tag t]
    by_cases hsw : idcSwitchLevel base_renorm (embedTag4D t) ≤ m
    · simp only [ite_eq_left hsw]
      have hex := hypercubeTag_cellRefl0_exact L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁))
        (twoLoopBetaSchedule G L β_cross δβ)
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_renorm) m x U
      cases t with
      | scalar0pp =>
          rw [hex.1]; simp [tagThetaSign4D]
      | pseudoscalar0mp =>
          rw [hex.2.1]; simp [tagThetaSign4D]
      | stress2pp μ ν =>
          rw [hex.2.2 μ ν]; simp [tagThetaSign4D]
      | curvQuad i j k l => exact False.elim ht
    · simp only [ite_eq_right hsw, mul_zero]
  have hpart_eq : ∀ (t : CurvatureChannelTag4D), IsPrimary18Tag4D t → ∀ (m : ℕ),
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      cellRefl0SymPartner (θ_sign (embedTag4D t))
        (centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m) (cube4 M_m)
          (ψ_sc (embedTag4D t) m)) =
      centredShiftScale F_sc.wilsonPlaq (1 * a_m⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m) (cube4 M_m)
        (ψ_sc (embedTag4D t) m) := by
    intro t ht m
    funext x U
    have hθ_d : θ_sign (embedTag4D t) = 1 ∨ θ_sign (embedTag4D t) = -1 := by
      rw [hθ_tag t]
      cases t with
      | scalar0pp => left; rfl
      | pseudoscalar0mp => right; rfl
      | stress2pp μ ν =>
          by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [tagThetaSign4D, hμ, hν]
      | curvQuad _ _ _ _ => exact False.elim ht
    have hsh := (idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      (embedTag4D t) m).2.1
    have hconj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u := by
      rw [hplaq]; exact L.carrier.wilsonPlaq_conj
    have hinv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u := by
      rw [hplaq]; exact L.carrier.wilsonPlaq_inv
    exact (centredShiftScale_cellRefl0_and_partner_eq_self hconj hinv
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D t))) (β_sc m)
      (θ_sign (embedTag4D t)) hθ_d (ψ_sc (embedTag4D t) m) hsh (hraw_cell t ht m)).2.2 x U
  refine ⟨hraw_cell, hpart_eq, fun n ts hts F_s m ↦ ?_⟩
  have hfn : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (embedTag4D (ts i)))
      (centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i)))) (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m))) =
      fun i ↦ centredShiftScale F_sc.wilsonPlaq
        (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv (embedTag4D (ts i)))) (β_sc m)
        (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc (embedTag4D (ts i)) m) :=
    funext fun i ↦ hpart_eq (ts i) (hts i) m
  dsimp only
  rw [hfn, sub_self]

private lemma orientedPlaqHolonomy4D_reflLinkConfig0_temporal
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {j : Fin 4} (hj : j ≠ 0) :
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) 0 j =
      (U (x, 0))⁻¹ * (orientedPlaqHolonomy4D U x 0 j)⁻¹ * U (x, 0) := by
  have hx0 : Function.update (cellRefl0 x) 0 (-(cellRefl0 x 0) - 1) = x :=
    cellRefl0_involutive x
  have hs1 : reflSite0 (shiftSite4D (cellRefl0 x) 0) = x := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]
      ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hs2 : Function.update (shiftSite4D (cellRefl0 x) j) 0
      (-(shiftSite4D (cellRefl0 x) j 0) - 1) = shiftSite4D x j := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [shiftSite4D, Function.update_of_ne hj.symm, Function.update_self, cellRefl0]
      ring
    · by_cases hνj : ν = j
      · subst hνj; simp [shiftSite4D, hj, cellRefl0]
      · simp [shiftSite4D, hν, hνj, cellRefl0]
  have hs3 : reflSite0 (cellRefl0 x) = shiftSite4D x 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]
      ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  unfold orientedPlaqHolonomy4D reflLinkConfig0
  simp only [reflLinkPerm0_apply, hj, ↓reduceIte, hx0, hs1, hs2, hs3]
  group

private lemma orientedPlaqHolonomy4D_reflLinkConfig0_spatial
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) i j =
      orientedPlaqHolonomy4D U (shiftSite4D x 0) i j := by
  have hs0 : reflSite0 (cellRefl0 x) = shiftSite4D x 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, cellRefl0, Function.update_self]
      ring
    · simp [reflSite0, shiftSite4D, cellRefl0, hν]
  have hsi : reflSite0 (shiftSite4D (cellRefl0 x) i) = shiftSite4D (shiftSite4D x 0) i := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, Function.update_of_ne hi.symm, Function.update_self,
        cellRefl0]
      ring
    · by_cases hνi : ν = i
      · subst hνi; simp [reflSite0, shiftSite4D, hν, cellRefl0]
      · simp [reflSite0, shiftSite4D, hν, hνi, cellRefl0]
  have hsj : reflSite0 (shiftSite4D (cellRefl0 x) j) = shiftSite4D (shiftSite4D x 0) j := by
    ext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [reflSite0, shiftSite4D, Function.update_of_ne hj.symm, Function.update_self,
        cellRefl0]
      ring
    · by_cases hνj : ν = j
      · subst hνj; simp [reflSite0, shiftSite4D, hν, cellRefl0]
      · simp [reflSite0, shiftSite4D, hν, hνj, cellRefl0]
  unfold orientedPlaqHolonomy4D reflLinkConfig0
  simp only [reflLinkPerm0_apply, hi, hj, ↓reduceIte, hs0, hsi, hsj]

/-- **`IC-S1c` (`latticeCurvQuadRaw_electric_and_magnetic_cellRefl0` — zero open hypotheses):**
    Exact finite-torus reflection identities for `latticeCurvQuadRaw`:
    1. Electric-electric components `(0, j, 0, l)` (`j, l ≠ 0`) satisfy **exact zero-shift**
       `cellRefl0` invariance (`U(x, 0)` conjugation cancels inside the trace);
    2. Magnetic-magnetic components `(i, j, k, l)` (`i, j, k, l ≠ 0`) satisfy **exact `+e_0`
       time-slice shift** covariance. -/
theorem latticeCurvQuadRaw_electric_and_magnetic_cellRefl0
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (x : Site4D N) (U : Link4D N → G) :
    (∀ {j l : Fin 4}, j ≠ 0 → l ≠ 0 →
      latticeCurvQuadRaw R 0 j 0 l (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw R 0 j 0 l x U) ∧
    (∀ {i j k l : Fin 4}, i ≠ 0 → j ≠ 0 → k ≠ 0 → l ≠ 0 →
      latticeCurvQuadRaw R i j k l (cellRefl0 x) (reflLinkConfig0 U) =
        latticeCurvQuadRaw R i j k l (shiftSite4D x 0) U) := by
  refine ⟨fun {j l} hj hl ↦ ?_, fun {i j k l} hi hj hk hl ↦ ?_⟩
  · unfold latticeCurvQuadRaw
    have h0j := orientedPlaqHolonomy4D_reflLinkConfig0_temporal U x hj
    have hj0 : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) j 0 =
        (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x 0 j * U (x, 0) := by
      rw [orientedPlaqHolonomy4D_swap_inv, h0j]
      group
    have h0l := orientedPlaqHolonomy4D_reflLinkConfig0_temporal U x hl
    have hl0 : orientedPlaqHolonomy4D (reflLinkConfig0 U) (cellRefl0 x) l 0 =
        (U (x, 0))⁻¹ * orientedPlaqHolonomy4D U x 0 l * U (x, 0) := by
      rw [orientedPlaqHolonomy4D_swap_inv, h0l]
      group
    rw [h0j, hj0, h0l, hl0,
      ← orientedPlaqHolonomy4D_swap_inv U x 0 j,
      ← orientedPlaqHolonomy4D_swap_inv U x 0 l]
    set g := R.ρ (U (x, 0))
    set gi := R.ρ (U (x, 0))⁻¹
    have hgi_g : gi * g = 1 := by
      dsimp only [gi, g]; rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
    have hg_gi : g * gi = 1 := by
      dsimp only [gi, g]; rw [← R.ρ_mul, mul_inv_cancel, R.ρ_one]
    have hconj : ∀ u : G, R.ρ ((U (x, 0))⁻¹ * u * U (x, 0)) = gi * R.ρ u * g := fun u ↦ by
      rw [R.ρ_mul, R.ρ_mul]
    rw [hconj, hconj, hconj, hconj]
    set A := R.ρ (orientedPlaqHolonomy4D U x 0 j)
    set A' := R.ρ (orientedPlaqHolonomy4D U x j 0)
    set B := R.ρ (orientedPlaqHolonomy4D U x 0 l)
    set B' := R.ρ (orientedPlaqHolonomy4D U x l 0)
    have hprod : (gi * A' * g - gi * A * g) * (gi * B' * g - gi * B * g) =
        gi * ((A - A') * (B - B')) * g := by
      have h1 : gi * A' * g - gi * A * g = -(gi * (A - A') * g) := by noncomm_ring
      have h2 : gi * B' * g - gi * B * g = -(gi * (B - B') * g) := by noncomm_ring
      rw [h1, h2, neg_mul_neg]
      calc (gi * (A - A') * g) * (gi * (B - B') * g)
          = gi * (A - A') * (g * gi) * (B - B') * g := by noncomm_ring
        _ = gi * ((A - A') * (B - B')) * g := by rw [hg_gi]; noncomm_ring
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hg_gi, Matrix.one_mul]
  · unfold latticeCurvQuadRaw
    rw [orientedPlaqHolonomy4D_reflLinkConfig0_spatial U x hi hj,
      orientedPlaqHolonomy4D_reflLinkConfig0_spatial U x hj hi,
      orientedPlaqHolonomy4D_reflLinkConfig0_spatial U x hk hl,
      orientedPlaqHolonomy4D_reflLinkConfig0_spatial U x hl hk]

private lemma cellIdx_add_intVec {a : ℝ} (ha : 0 < a) (n : ℕ) (x : SpacetimeN n)
    (w : Fin n → Fin 4 → ℤ) :
    cellIdx a n (x + a • (fun i μ ↦ (w i μ : ℝ))) =
      fun i μ ↦ cellIdx a n x i μ + w i μ := by
  funext i μ
  change ⌊(x i μ + a * (w i μ : ℝ)) / a⌋ = ⌊x i μ / a⌋ + w i μ
  rw [add_div, mul_div_cancel_left₀ _ ha.ne', Int.floor_add_intCast]

private lemma euclidNorm4_le_two_norm (u : Spacetime4) :
    euclidNorm4 u ≤ 2 * ‖u‖ := by
  unfold euclidNorm4
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  have h3 : |u 3| ≤ ‖u‖ := norm_le_pi_norm u 3
  have hsq : euclidNormSq4 u ≤ (2 * ‖u‖) ^ 2 := by
    rw [euclidNormSq4_eq]
    have s0 : (u 0) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 : (u 1) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : (u 2) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have s3 : (u 3) ^ 2 ≤ ‖u‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma ballN_subset_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ballN n R ⊆ Metric.closedBall (0 : SpacetimeN n) R := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ ?_
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun μ ↦ ?_
  have hi : euclidNormSq4 (x i) ≤ R ^ 2 := hx i
  have hμ : (x i μ) ^ 2 ≤ euclidNormSq4 (x i) := by
    rw [euclidNormSq4_eq]
    fin_cases μ
    · change (x i 0) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 1) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 2), sq_nonneg (x i 3)]
    · change (x i 2) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 3)]
    · change (x i 3) ^ 2 ≤ _; nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2)]
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hμ.trans hi) hR)

private lemma euclidNorm4_neg (p : Spacetime4) :
    euclidNorm4 (-p) = euclidNorm4 p := by
  unfold euclidNorm4
  congr 1
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  simp

private lemma euclidNorm4_add_le (p q : Spacetime4) :
    euclidNorm4 (p + q) ≤ euclidNorm4 p + euclidNorm4 q := by
  unfold euclidNorm4
  have a0 : 0 ≤ euclidNormSq4 p := by rw [euclidNormSq4_eq]; positivity
  have b0 : 0 ≤ euclidNormSq4 q := by rw [euclidNormSq4_eq]; positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcs : (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤
      euclidNormSq4 p * euclidNormSq4 q := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
      sq_nonneg (p 0 * q 3 - p 3 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1),
      sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hpq : p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤
      Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q) := by
    have hrt : (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) ^ 2 =
        euclidNormSq4 p * euclidNormSq4 q := by
      rw [mul_pow, Real.sq_sqrt a0, Real.sq_sqrt b0]
    exact (abs_le_of_sq_le_sq' (hrt ▸ hcs) (by positivity)).2
  have hexp : (Real.sqrt (euclidNormSq4 p) + Real.sqrt (euclidNormSq4 q)) ^ 2 =
      euclidNormSq4 p + euclidNormSq4 q +
        2 * (Real.sqrt (euclidNormSq4 p) * Real.sqrt (euclidNormSq4 q)) := by
    nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0]
  have hsum : euclidNormSq4 (p + q) = euclidNormSq4 p + euclidNormSq4 q +
      2 * (p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3) := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
    simp only [Pi.add_apply]; ring
  linarith

private lemma integrable_schwartz_mul_mixedSiteCorr_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (n : ℕ)
    (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (g : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun x : SpacetimeN n ↦
      g x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume := by
  have hml : AEStronglyMeasurable (fun x : SpacetimeN n ↦
      ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp
      (measurable_latticeMixedSiteCorr s β N a n φs)).aestronglyMeasurable
  exact (g.integrable.bdd_mul (c := latticeMixedSiteCorrBound s β N n φs) hml
    (Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_latticeMixedSiteCorr_le s β N a n φs x)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- **`IC-S1d` (`hrefl_sc_asymp_of_shift_refl_and_shell_bound`):**
    Discharges multi-channel asymptotic `cellRefl0SymPartner` Schwinger convergence
    `hrefl_sc_asymp` (`e_refl m → 0` as `a_lat m → 0`) from continuity of Schwartz test functions
    under `O(a_lat m)` translations and a uniform off-diagonal shell bound `hM_shell`, whenever
    each channel satisfies the site-shifted reflection relation
    `θ_sign α * φ α m (cellRefl0 x) (reflLinkConfig0 U) =
     φ α m (x + idxSite (cube4 (N_lat m)) (v_refl α)) U` eventually in `m`. -/
theorem hrefl_sc_asymp_of_shift_refl_and_shell_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ α m x))
    (θ_sign : FullChannelIdx4D → ℝ)
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) y| ≤ M_shell n αs δ)
    (hshift_refl : ∀ α : FullChannelIdx4D, ∀ᶠ m : ℕ in atTop,
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        θ_sign α * φ α m (cellRefl0 x) (reflLinkConfig0 U) =
          φ α m (x + idxSite (cube4 (N_lat m)) (v_refl α)) U)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    Tendsto (fun m : ℕ ↦
      latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) F_s.1 -
        latticeMixedSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) F_s.1)
      atTop (𝓝 0) := by
  obtain ⟨δ, R, hδ, hR, hsep⟩ := F_s.2
  let wVec : (Fin n → Bool) → SpacetimeN n := fun b i μ ↦
    if b i then (v_refl (αs i) μ : ℝ) else 0
  have hterm_zero : ∀ b : Fin n → Bool,
      Tendsto (fun m : ℕ ↦
        ∫ z : SpacetimeN n,
          (F_s.1 (z - a_lat m • wVec b) - F_s.1 z) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ))
        atTop (𝓝 0) := by
    intro b
    let u := wVec b
    have hC₁_lip : ∀ z h : SpacetimeN n, ‖F_s.1 (z + h) - F_s.1 z‖ ≤
        (SchwartzMap.seminorm ℂ 0 1 F_s.1) * ‖h‖ := by
      intro z h
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun t : ℝ ↦ F_s.1 (z + t • h))
            (fderiv ℝ (⇑F_s.1) (z + t • h) h) (Set.Icc 0 1) t := by
        intro t _
        have hf := ((F_s.1.smooth'.differentiable (by simp)) (z + t • h)).hasFDerivAt
        have hp : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
          have hs0 := ((hasDerivAt_id t).smul_const h).const_add z
          rwa [one_smul] at hs0
        exact (hf.comp_hasDerivAt t hp).hasDerivWithinAt
      have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (⇑F_s.1) (z + t • h) h‖ ≤
            (SchwartzMap.seminorm ℂ 0 1 F_s.1) * ‖h‖ := by
        intro t _
        have hle := SchwartzMap.le_seminorm ℂ 0 1 F_s.1 (z + t • h)
        rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at hle
        exact (ContinuousLinearMap.le_opNorm _ h).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg h))
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
        (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      simpa only [one_smul, zero_smul, add_zero, sub_zero, Real.norm_eq_abs, abs_one, mul_one]
        using hmv
    let L_lip : ℝ := SchwartzMap.seminorm ℂ 0 1 F_s.1
    have hL_nn : 0 ≤ L_lip := apply_nonneg _ _
    let K_ball : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
    have hK_meas : MeasurableSet K_ball := measurableSet_closedBall
    have hK_fin : volume K_ball < ⊤ := (isCompact_closedBall 0 (2 * R)).measure_lt_top
    let V_ball : ℝ := (volume K_ball).toReal
    let M_b : ℝ := max 0 (M_shell n αs (δ / 2))
    have hM_nn : 0 ≤ M_b := le_max_left 0 _
    have hmaj_zero : Tendsto
        (fun m : ℕ ↦ (M_b * V_ball * L_lip * ‖u‖) * a_lat m) atTop (𝓝 0) := by
      simpa using ha_zero.const_mul (M_b * V_ball * L_lip * ‖u‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj_zero)
    have hev_a : ∀ᶠ m : ℕ in atTop, a_lat m * (2 * ‖u‖ + 1) ≤ min (δ / 4) R := by
      have hlim : Tendsto (fun m : ℕ ↦ a_lat m * (2 * ‖u‖ + 1)) atTop (𝓝 0) := by
        simpa using ha_zero.mul_const (2 * ‖u‖ + 1)
      exact hlim.eventually (Iic_mem_nhds (lt_min (by positivity) hR))
    have hev_ir : ∀ᶠ m : ℕ in atTop, 8 * R ≤ (N_lat m : ℝ) * a_lat m :=
      (tendsto_atTop.mp hIR) (8 * R)
    filter_upwards [hev_a, hev_ir, hM_shell n αs (half_pos hδ)] with m hm_a hm_ir hm_sh
    have ha_u_δ : a_lat m * (2 * ‖u‖) ≤ δ / 4 := by
      have h1 : a_lat m * (2 * ‖u‖) ≤ a_lat m * (2 * ‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (ha_pos m).le
      exact h1.trans (hm_a.trans (min_le_left _ _))
    have ha_u_R : a_lat m * (2 * ‖u‖) ≤ R := by
      have h1 : a_lat m * (2 * ‖u‖) ≤ a_lat m * (2 * ‖u‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (ha_pos m).le
      exact h1.trans (hm_a.trans (min_le_right _ _))
    have hsupp_diff : ∀ z : SpacetimeN n,
        F_s.1 (z - a_lat m • u) - F_s.1 z ≠ 0 →
        z ∈ offDiagShell4D n (δ / 2) ∧ z ∈ ballN n (2 * R) := by
      intro z hne
      have hor : F_s.1 (z - a_lat m • u) ≠ 0 ∨ F_s.1 z ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hne (by rw [hboth.1, hboth.2, sub_self])
      rcases hor with h1 | h2
      · have hsp := hsep (z - a_lat m • u) h1
        have hdu : ∀ i : Fin n, euclidNorm4 ((a_lat m • u) i) ≤ a_lat m * (2 * ‖u‖) := fun i ↦ by
          have hni : ‖(a_lat m • u) i‖ ≤ a_lat m * ‖u‖ := by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (ha_pos m).le]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (ha_pos m).le
          linarith [euclidNorm4_le_two_norm ((a_lat m • u) i)]
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · have hge_sep : δ ≤ euclidNorm4 ((z - a_lat m • u) i - (z - a_lat m • u) j) :=
            (Real.le_sqrt hδ.le (by rw [euclidNormSq4_eq]; positivity)).mpr (hsp.2 i j hij)
          have hdec : (z - a_lat m • u) i - (z - a_lat m • u) j =
              (z i - z j) + (-((a_lat m • u) i) + (a_lat m • u) j) := by
            ext μ; simp [sub_eq_add_neg]; ring
          have htri : euclidNorm4 ((z - a_lat m • u) i - (z - a_lat m • u) j) ≤
              euclidNorm4 (z i - z j) +
                (euclidNorm4 ((a_lat m • u) i) + euclidNorm4 ((a_lat m • u) j)) := by
            rw [hdec]
            have t1 := euclidNorm4_add_le (z i - z j) (-((a_lat m • u) i) + (a_lat m • u) j)
            have t2 := (euclidNorm4_add_le (-((a_lat m • u) i)) ((a_lat m • u) j)).trans_eq
              (by rw [euclidNorm4_neg])
            linarith
          have hge2 : δ / 2 ≤ euclidNorm4 (z i - z j) := by
            linarith [hge_sep, htri, hdu i, hdu j, ha_u_δ]
          have hnn : 0 ≤ euclidNormSq4 (z i - z j) := by rw [euclidNormSq4_eq]; positivity
          have hsq := pow_le_pow_left₀ (by positivity) hge2 2
          unfold euclidNorm4 at hsq
          rwa [Real.sq_sqrt hnn] at hsq
        · have hle_r : euclidNorm4 ((z - a_lat m • u) i) ≤ R :=
            Real.sqrt_le_iff.mpr ⟨hR.le, hsp.1 i⟩
          have htri : euclidNorm4 (z i) ≤
              euclidNorm4 ((z - a_lat m • u) i) + euclidNorm4 ((a_lat m • u) i) := by
            have hpq : z i = (z - a_lat m • u) i + (a_lat m • u) i := by ext μ; simp
            rw [hpq]
            exact euclidNorm4_add_le _ _
          have hle2 : euclidNorm4 (z i) ≤ 2 * R := by linarith [htri, hle_r, hdu i, ha_u_R]
          have hnn : 0 ≤ euclidNormSq4 (z i) := by rw [euclidNormSq4_eq]; positivity
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
          rwa [Real.sq_sqrt hnn] at hsq
      · have hsp := hsep z h2
        exact ⟨offDiagShell4D_anti n (half_pos hδ).le (by linarith) hsp.2,
          fun i ↦ (hsp.1 i).trans (pow_le_pow_left₀ hR.le (by linarith) 2)⟩
    let g_diff : SchwartzMap (SpacetimeN n) ℂ :=
      SchwartzMap.compSubConstCLM ℂ (a_lat m • u) F_s.1 - F_s.1
    have hint_g : Integrable (fun z : SpacetimeN n ↦
        ‖(F_s.1 (z - a_lat m • u) - F_s.1 z) *
          ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖) volume := by
      have hi := integrable_schwartz_mul_mixedSiteCorr_ics s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) g_diff
      exact hi.norm.congr (Eventually.of_forall fun z ↦ rfl)
    have hint_ind : Integrable (K_ball.indicator fun _ : SpacetimeN n ↦
        (M_b * L_lip * ‖u‖) * a_lat m) volume :=
      (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
    calc ‖∫ z : SpacetimeN n,
            (F_s.1 (z - a_lat m • u) - F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖
        ≤ ∫ z : SpacetimeN n,
            ‖(F_s.1 (z - a_lat m • u) - F_s.1 z) *
              ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : SpacetimeN n,
            K_ball.indicator (fun _ ↦ (M_b * L_lip * ‖u‖) * a_lat m) z := by
          refine integral_mono hint_g hint_ind fun z ↦ ?_
          by_cases hzero : F_s.1 (z - a_lat m • u) - F_s.1 z = 0
          · rw [hzero, zero_mul, norm_zero]
            by_cases hzK : z ∈ K_ball
            · rw [Set.indicator_of_mem hzK]
              exact mul_nonneg (mul_nonneg (mul_nonneg hM_nn hL_nn) (norm_nonneg u)) (ha_pos m).le
            · rw [Set.indicator_of_notMem hzK]
          · obtain ⟨hz_sh, hz_bl⟩ := hsupp_diff z hzero
            have hzK : z ∈ K_ball := ballN_subset_closedBall (by positivity) hz_bl
            rw [Set.indicator_of_mem hzK, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hz_ir : z ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) := fun i ↦
              (hz_bl i).trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            have hcorr_le : |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                (fun i ↦ φ (αs i) m) z| ≤ M_b :=
              (hm_sh z hz_sh hz_ir).trans (le_max_right 0 _)
            have hlip_z : ‖F_s.1 (z - a_lat m • u) - F_s.1 z‖ ≤ L_lip * (a_lat m * ‖u‖) := by
              have h1 := hC₁_lip z (-(a_lat m • u))
              rw [← sub_eq_add_neg, norm_neg, norm_smul, Real.norm_of_nonneg (ha_pos m).le] at h1
              exact h1
            calc ‖F_s.1 (z - a_lat m • u) - F_s.1 z‖ *
                  |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
                    (fun i ↦ φ (αs i) m) z|
                ≤ (L_lip * (a_lat m * ‖u‖)) * M_b :=
                  mul_le_mul hlip_z hcorr_le (abs_nonneg _)
                    (mul_nonneg hL_nn (mul_nonneg (ha_pos m).le (norm_nonneg u)))
              _ = (M_b * L_lip * ‖u‖) * a_lat m := by ring
      _ = (M_b * V_ball * L_lip * ‖u‖) * a_lat m := by
          rw [integral_indicator hK_meas, setIntegral_const, Measure.real, smul_eq_mul]
          dsimp only [V_ball]; ring
  have hsum_zero : Tendsto (fun m : ℕ ↦
      ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          (F_s.1 (z - a_lat m • wVec b) - F_s.1 z) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have hs0 := (tendsto_finsetSum Finset.univ fun b _ ↦ hterm_zero b).const_mul ((1 / 2 : ℂ) ^ n)
    simpa using hs0
  have hev_refl : ∀ᶠ m : ℕ in atTop, ∀ i : Fin n,
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        θ_sign (αs i) * φ (αs i) m (cellRefl0 x) (reflLinkConfig0 U) =
          φ (αs i) m (x + idxSite (cube4 (N_lat m)) (v_refl (αs i))) U :=
    Filter.eventually_all.mpr fun i ↦ hshift_refl (αs i)
  refine hsum_zero.congr' ?_
  filter_upwards [hev_refl] with m hm_refl
  have hcorr_exp : ∀ y : SpacetimeN n,
      latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y =
      (1 / 2 : ℝ) ^ n * ∑ b : Fin n → Bool,
        latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) := by
    intro y
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    have hpt_U : (fun U : Link4D (cube4 (N_lat m)) → G ↦
        ∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)
          (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) =
        fun U ↦ (1 / 2 : ℝ) ^ n * ∑ b : Fin n → Bool,
          ∏ i : Fin n, φ (αs i) m
            (idxSite (cube4 (N_lat m))
              (cellIdx (a_lat m) n (y + a_lat m • wVec b) i)) U := by
      funext U
      have h1 : (∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)
            (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) =
          (1 / 2 : ℝ) ^ n * ∏ i : Fin n,
            (φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U +
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U) := by
        calc (∏ i : Fin n, cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)
                (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U)
            = ∏ i : Fin n, ((1 / 2 : ℝ) *
                (φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U +
                  φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                    idxSite (cube4 (N_lat m)) (v_refl (αs i))) U)) :=
              Finset.prod_congr rfl fun i _ ↦ by
                unfold cellRefl0SymPartner
                rw [hm_refl i (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U]
          _ = (1 / 2 : ℝ) ^ n * _ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h1]
      congr 1
      have hbool := (Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
        if b then
          φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
            idxSite (cube4 (N_lat m)) (v_refl (αs i))) U
        else
          φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U)
      have h2 : (∏ i : Fin n,
            (φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U +
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U)) =
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            (if b i then
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
                idxSite (cube4 (N_lat m)) (v_refl (αs i))) U
            else
              φ (αs i) m (idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i)) U) := by
        rw [← hbool]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool]; simp [add_comm]
      rw [h2]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      let wInt : Fin n → Fin 4 → ℤ := fun j μ ↦ if b j then v_refl (αs j) μ else 0
      have hw_eq : wVec b = fun j μ ↦ (wInt j μ : ℝ) := by
        funext j μ; by_cases hb : b j <;> simp [wVec, wInt, hb]
      rw [hw_eq, cellIdx_add_intVec (ha_pos m) n y wInt]
      have hidx : idxSite (cube4 (N_lat m)) (fun μ ↦ cellIdx (a_lat m) n y i μ + wInt i μ) =
          if b i then
            idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) +
              idxSite (cube4 (N_lat m)) (v_refl (αs i))
          else idxSite (cube4 (N_lat m)) (cellIdx (a_lat m) n y i) := by
        by_cases hbi : b i
        · simp only [hbi, ↓reduceIte]; funext μ; simp [idxSite, wInt, hbi]
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte]; funext μ; simp [idxSite, wInt, hbi]
      rw [hidx]; split_ifs <;> rfl
    rw [hpt_U, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s (β_lat m)
      (cube4 (N_lat m)),
      Aperanton.Peristrophe.ymExpect4D_sum hs (β_lat m) Finset.univ _
        (fun b _ ↦ continuous_finsetProd Finset.univ fun i _ ↦ hφ_cont (αs i) m _)]
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
  have hint_shift : ∀ b : Fin n → Bool,
      Integrable (fun y : SpacetimeN n ↦
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ)) volume := by
    intro b
    have hm_sh : AEStronglyMeasurable (fun y : SpacetimeN n ↦
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ)) volume :=
      ((Complex.measurable_ofReal.comp
        (measurable_latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m))).comp
        (measurable_id.add_const (a_lat m • wVec b))).aestronglyMeasurable
    refine (F_s.1.integrable.bdd_mul
      (c := latticeMixedSiteCorrBound s (β_lat m) (cube4 (N_lat m)) n (fun i ↦ φ (αs i) m)) hm_sh
      (Eventually.of_forall fun y ↦ ?_)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_latticeMixedSiteCorr_le s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ (αs i) m) _
  have hint_orig : Integrable (fun z : SpacetimeN n ↦
      F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) volume :=
    integrable_schwartz_mul_mixedSiteCorr_ics s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ (αs i) m) F_s.1
  have hlhs_int : (∫ y : SpacetimeN n,
      F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y : ℝ) : ℂ)) =
      ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          F_s.1 (z - a_lat m • wVec b) *
            ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ (αs i) m) z : ℝ) : ℂ) := by
    have hpt : (fun y : SpacetimeN n ↦
        F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ (αs i) m)) y : ℝ) : ℂ)) =
        fun y ↦ ((1 / 2 : ℂ) ^ n) * ∑ b : Fin n → Bool,
          F_s.1 y * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) (y + a_lat m • wVec b) : ℝ) : ℂ) := by
      funext y
      rw [hcorr_exp y]
      push_cast
      rw [← mul_assoc, mul_comm (F_s.1 y) ((1 / 2 : ℂ) ^ n), mul_assoc, Finset.mul_sum]
    rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hint_shift b]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcov := integral_add_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
      (fun z : SpacetimeN n ↦ F_s.1 (z - a_lat m • wVec b) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) (a_lat m • wVec b)
    rw [← hcov]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [add_sub_cancel_right])
  have hcard : ((1 / 2 : ℂ) ^ n) * ((Finset.univ : Finset (Fin n → Bool)).card : ℂ) = 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hrhs_int : (∫ z : SpacetimeN n,
      F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) =
      ((1 / 2 : ℂ) ^ n) * ∑ _b : Fin n → Bool,
        ∫ z : SpacetimeN n,
          F_s.1 z * ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ φ (αs i) m) z : ℝ) : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]
  rw [hlhs_int, hrhs_int, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hint_sub_b : Integrable (fun z : SpacetimeN n ↦
      F_s.1 (z - a_lat m • wVec b) *
        ((latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ (αs i) m) z : ℝ) : ℂ)) volume := by
    simpa only [SchwartzMap.compSubConstCLM_apply] using
      integrable_schwartz_mul_mixedSiteCorr_ics s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
        (fun i ↦ φ (αs i) m) (SchwartzMap.compSubConstCLM ℂ (a_lat m • wVec b) F_s.1)
  rw [← integral_sub hint_sub_b hint_orig]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ sub_mul _ _ _)

/-- **`IC-S1e` (`cellRefl0SymPartner_wrong_parity_kills_plaq01` — Law-51 Sharpness Control):**
    The elementary temporal-spatial plaquette monomial `w₀ := [(0, 0, 1)]` (`embedPoly4D w₀`) is
    strictly `cellRefl0`-even (`θ = +1`). Consequently, assigning `θ_sign (embedPoly4D w₀) = -1`
    (permitted by `hθ_tag` and `hθ_dichot`, which constrain `θ_sign` only on `embedTag4D`)
    annihilates `cellRefl0SymPartner (-1)` identically while the observable itself is strictly
    positive (`= 2`) on `(SU2Group, cube4 2)` at `U = 1`. -/
theorem cellRefl0SymPartner_wrong_parity_kills_plaq01 :
    let w₀ : DisplacedPlaqMonomial4D := [((0 : Fin 4 → ℤ), (0 : Fin 4), (1 : Fin 4))]
    (∀ {G : Type} [Group G] {N : Fin 4 → ℕ} (s : G → ℝ),
      (∀ g u : G, s (g * u * g⁻¹) = s u) → (∀ u : G, s u⁻¹ = s u) →
      ∀ (x : Site4D N) (U : Link4D N → G),
        displacedPlaqMonomial s w₀ (cellRefl0 x) (reflLinkConfig0 U) =
          displacedPlaqMonomial s w₀ x U ∧
        cellRefl0SymPartner (-1 : ℝ) (displacedPlaqMonomial s w₀) x U = 0) ∧
    (let s_su2 := su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
     displacedPlaqMonomial s_su2 w₀ (0 : Site4D (cube4 2)) (fun _ ↦ 1) ≠ 0 ∧
     cellRefl0SymPartner (-1 : ℝ) (displacedPlaqMonomial s_su2 w₀)
       (0 : Site4D (cube4 2)) (fun _ ↦ 1) = 0) := by
  intro w₀
  have heven : ∀ {G : Type} [Group G] {N : Fin 4 → ℕ} (s : G → ℝ),
      (∀ g u : G, s (g * u * g⁻¹) = s u) → (∀ u : G, s u⁻¹ = s u) →
      ∀ (x : Site4D N) (U : Link4D N → G),
        displacedPlaqMonomial s w₀ (cellRefl0 x) (reflLinkConfig0 U) =
          displacedPlaqMonomial s w₀ x U ∧
        cellRefl0SymPartner (-1 : ℝ) (displacedPlaqMonomial s w₀) x U = 0 := by
    intro G _ N s hs_conj hs_inv x U
    have hidx0 : idxSite N 0 = 0 := funext fun _ ↦ by simp [idxSite]
    have h1 : displacedPlaqMonomial s w₀ (cellRefl0 x) (reflLinkConfig0 U) =
        displacedPlaqMonomial s w₀ x U := by
      simp only [w₀, displacedPlaqMonomial, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, hidx0, add_zero]
      rw [orientedPlaqHolonomy4D_reflLinkConfig0_temporal U x (by decide : (1 : Fin 4) ≠ 0)]
      have hconj := hs_conj (U (x, 0))⁻¹ (orientedPlaqHolonomy4D U x 0 1)⁻¹
      simp only [inv_inv] at hconj
      rw [hconj, hs_inv]
    refine ⟨h1, ?_⟩
    unfold cellRefl0SymPartner
    rw [h1]; ring
  refine ⟨heven, ?_⟩
  let L_su2 := su2IsCompactConnectedSimpleLieGroup
  refine ⟨?_, (heven L_su2.carrier.wilsonPlaq L_su2.carrier.wilsonPlaq_conj
    L_su2.carrier.wilsonPlaq_inv 0 (fun _ ↦ 1)).2⟩
  have hidx0 : idxSite (cube4 2) 0 = 0 := funext fun _ ↦ by simp [idxSite]
  have hhol1 : orientedPlaqHolonomy4D (fun _ : Link4D (cube4 2) ↦ (1 : SU2Group)) 0 0 1 = 1 := by
    simp [orientedPlaqHolonomy4D]
  have hval : displacedPlaqMonomial L_su2.carrier.wilsonPlaq w₀
      (0 : Site4D (cube4 2)) (fun _ ↦ 1) = (L_su2.repDim : ℝ) := by
    simp only [w₀, displacedPlaqMonomial, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, hidx0, add_zero, hhol1]
    change (L_su2.carrier.rep.char 1).re = (L_su2.repDim : ℝ)
    simp [ContUnitaryRep.char, L_su2.carrier.rep.ρ_one, Matrix.trace_one]
  rw [hval]
  have hd : (2 : ℝ) ≤ (L_su2.repDim : ℝ) := by exact_mod_cast L_su2.hrepDim
  linarith

end PartnerReflection


/-! ## Section 2 (`IC-S2`): Constructive Center-Faithful Kronecker `SO(4)` / `ComplexSO4`
    Sector Package -/

section KroneckerSectorPackage

/-- Parametric sector index adjoining primary `.scalar`, `.pseudo`, `.stress`, `.curv` blocks to
    an arbitrary family `Higher : Type` of Kronecker `(ℝ⁴)^{⊗ r}` tensor blocks (including
    center-sensitive `embedAuxLoopPoly4D` channels). -/
inductive KroneckerSectorIdx (Higher : Type) : Type
  | scalar : KroneckerSectorIdx Higher
  | pseudo : KroneckerSectorIdx Higher
  | stress : KroneckerSectorIdx Higher
  | curv : KroneckerSectorIdx Higher
  | higher : Higher → KroneckerSectorIdx Higher
  deriving DecidableEq

/-- Sector dimension `1, 1, 16, 256, 4 ^ (higherRank h)` on `KroneckerSectorIdx Higher`. -/
abbrev kroneckerSecDim {Higher : Type} (higherRank : Higher → ℕ) : KroneckerSectorIdx Higher → ℕ
  | .scalar => 1
  | .pseudo => 1
  | .stress => 16
  | .curv => 256
  | .higher h => 4 ^ higherRank h

/-- Injective basis embedding into `FullChannelIdx4D` from any `higherEmbed` into the non-tag
    summands `DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D`. -/
def kroneckerBasisEmbed {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) :
    (Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) ↪ FullChannelIdx4D where
  toFun
    | ⟨.scalar, _⟩ => embedTag4D .scalar0pp
    | ⟨.pseudo, _⟩ => embedTag4D .pseudoscalar0mp
    | ⟨.stress, idx⟩ =>
        let p := equivStress16.symm idx
        embedTag4D (.stress2pp p.1 p.2)
    | ⟨.curv, idx⟩ =>
        let p := equivCurv256.symm idx
        embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)
    | ⟨.higher h, idx⟩ => Sum.inr (higherEmbed ⟨h, idx⟩)
  inj' := by
    rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ heq
    cases s₁ <;> cases s₂
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim i₁ i₂))
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · exact nomatch heq
    · cases embedTag4D.injective heq
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim i₁ i₂))
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · exact nomatch heq
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · have ht := embedTag4D.injective heq
      injection ht with h1 h2
      exact Sigma.ext rfl (heq_of_eq (equivStress16.symm.injective (Prod.ext h1 h2)))
    · cases embedTag4D.injective heq
    · exact nomatch heq
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · cases embedTag4D.injective heq
    · have ht := embedTag4D.injective heq
      injection ht with h1 h2 h3 h4
      exact Sigma.ext rfl (heq_of_eq (equivCurv256.symm.injective
        (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))))
    · exact nomatch heq
    · exact nomatch heq
    · exact nomatch heq
    · exact nomatch heq
    · exact nomatch heq
    · have hinr := Sum.inr.inj heq
      have hsig := higherEmbed.injective hinr
      rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hi⟩
      exact Sigma.ext rfl hi

/-- Canonical `θ_sign : FullChannelIdx4D → ℝ` aligned with `tagThetaSign4D` on `embedTag4D` and
    `(-1) ^ countZeroIndices` on `Set.range higherEmbed`. -/
def kroneckerThetaSign {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) :
    FullChannelIdx4D → ℝ
  | Sum.inl t => tagThetaSign4D t
  | Sum.inr s =>
      @dite ℝ (∃ u : Σ h : Higher, Fin (4 ^ higherRank h), higherEmbed u = s)
        (Classical.propDecidable _)
        (fun hex ↦ (-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 (higherRank hex.choose.1)).symm
          hex.choose.2))
        (fun _ ↦ 1)

/-- Real `SO(4, ℝ)` block representation on `KroneckerSectorIdx Higher`. -/
def kroneckerD_so4 {Higher : Type} (higherRank : Higher → ℕ) :
    ∀ s : KroneckerSectorIdx Higher,
      Matrix.specialOrthogonalGroup (Fin 4) ℝ →
        Fin (kroneckerSecDim higherRank s) → Fin (kroneckerSecDim higherRank s) → ℝ
  | .scalar, _, _, _ => 1
  | .pseudo, _, _, _ => 1
  | .stress, R, i, j =>
      let p := equivStress16.symm i
      let q := equivStress16.symm j
      R.1 p.1 q.1 * R.1 p.2 q.2
  | .curv, R, i, j =>
      let p := equivCurv256.symm i
      let q := equivCurv256.symm j
      R.1 p.1 q.1 * R.1 p.2.1 q.2.1 * R.1 p.2.2.1 q.2.2.1 * R.1 p.2.2.2 q.2.2.2
  | .higher h, R, i, j => tensorSO4MatGauged (higherRank h) R i j

/-- Holomorphic `ComplexSO4` block representation on `KroneckerSectorIdx Higher`. -/
def kroneckerM_cso4 {Higher : Type} (higherRank : Higher → ℕ) :
    ∀ s : KroneckerSectorIdx Higher,
      ComplexSO4 →* Matrix (Fin (kroneckerSecDim higherRank s))
        (Fin (kroneckerSecDim higherRank s)) ℂ
  | .scalar =>
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ (Matrix.one_mul 1).symm }
  | .pseudo =>
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ (Matrix.one_mul 1).symm }
  | .stress =>
      { toFun := fun g ↦ Matrix.of fun i j ↦
          mcWickConjMat2 g (equivStress16.symm i) (equivStress16.symm j)
        map_one' := by
          ext i j
          change mcWickConjMat2 1 (equivStress16.symm i) (equivStress16.symm j) = _
          rw [map_one]
          by_cases h : i = j
          · subst h; simp
          · have h' : equivStress16.symm i ≠ equivStress16.symm j :=
              fun he ↦ h (equivStress16.symm.injective he)
            simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h']
        map_mul' := fun g₁ g₂ ↦ Matrix.ext fun i j ↦
          ((congrFun (congrFun (mcWickConjMat2.map_mul g₁ g₂)
            (equivStress16.symm i)) (equivStress16.symm j)).trans
            (Matrix.mul_apply (M := mcWickConjMat2 g₁) (N := mcWickConjMat2 g₂))).trans
            ((Equiv.sum_comp equivStress16.symm fun p ↦
              mcWickConjMat2 g₁ (equivStress16.symm i) p *
                mcWickConjMat2 g₂ p (equivStress16.symm j)).symm.trans
              (Matrix.mul_apply
                (M := Matrix.of fun a b ↦
                  mcWickConjMat2 g₁ (equivStress16.symm a) (equivStress16.symm b))
                (N := Matrix.of fun a b ↦
                  mcWickConjMat2 g₂ (equivStress16.symm a) (equivStress16.symm b))).symm) }
  | .curv =>
      { toFun := fun g ↦ Matrix.of fun i j ↦
          mcWickConjMat4 g (equivCurv256.symm i) (equivCurv256.symm j)
        map_one' := by
          ext i j
          change mcWickConjMat4 1 (equivCurv256.symm i) (equivCurv256.symm j) = _
          rw [map_one]
          by_cases h : i = j
          · subst h; simp
          · have h' : equivCurv256.symm i ≠ equivCurv256.symm j :=
              fun he ↦ h (equivCurv256.symm.injective he)
            simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h']
        map_mul' := fun g₁ g₂ ↦ Matrix.ext fun i j ↦
          ((congrFun (congrFun (mcWickConjMat4.map_mul g₁ g₂)
            (equivCurv256.symm i)) (equivCurv256.symm j)).trans
            (Matrix.mul_apply (M := mcWickConjMat4 g₁) (N := mcWickConjMat4 g₂))).trans
            ((Equiv.sum_comp equivCurv256.symm fun p ↦
              mcWickConjMat4 g₁ (equivCurv256.symm i) p *
                mcWickConjMat4 g₂ p (equivCurv256.symm j)).symm.trans
              (Matrix.mul_apply
                (M := Matrix.of fun a b ↦
                  mcWickConjMat4 g₁ (equivCurv256.symm a) (equivCurv256.symm b))
                (N := Matrix.of fun a b ↦
                  mcWickConjMat4 g₂ (equivCurv256.symm a) (equivCurv256.symm b))).symm) }
  | .higher h => tensorWickMat (higherRank h)

private lemma mcRot01SO4_entry_theta (α : ℝ) (μ ν : Fin 4) :
    (mcRot01SO4 (-α)).1 μ ν =
      (if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1) *
        (mcRot01SO4 α).1 μ ν := by
  change rot01Matrix (Real.cos (-α)) (Real.sin (-α)) μ ν =
    (if μ = 0 then (-1 : ℝ) else 1) * (if ν = 0 then (-1 : ℝ) else 1) *
      rot01Matrix (Real.cos α) (Real.sin α) μ ν
  rw [Real.cos_neg, Real.sin_neg]
  fin_cases μ <;> fin_cases ν <;> simp [rot01Matrix]

private lemma so4BlockSO3_entry_theta (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ ν : Fin 4) :
    (if ν = 0 then (-1 : ℝ) else 1) * (so4BlockSO3 M).1 μ ν =
      (if μ = 0 then (-1 : ℝ) else 1) * (so4BlockSO3 M).1 μ ν := by
  change (if ν = 0 then (-1 : ℝ) else 1) * blockSO3Mat M.1 μ ν =
    (if μ = 0 then (-1 : ℝ) else 1) * blockSO3Mat M.1 μ ν
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp

private lemma prod_ite_zero_eq_pow {r : ℕ} (I : Fin r → Fin 4) :
    (∏ a : Fin r, (if I a = 0 then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ countZeroIndices I := by
  unfold countZeroIndices
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin r ↦ I a = 0)]
  have h1 : (∏ a ∈ Finset.univ.filter (fun a : Fin r ↦ I a = 0),
      (if I a = 0 then (-1 : ℝ) else 1)) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun a : Fin r ↦ I a = 0)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
  have h2 : (∏ a ∈ Finset.univ.filter (fun a : Fin r ↦ ¬ I a = 0),
      (if I a = 0 then (-1 : ℝ) else 1)) = 1 :=
    Finset.prod_eq_one fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
  rw [h1, h2, mul_one]

/-- **`IC-S2a` (`tensorSO4MatGauged_rot01_and_so3_theta` — zero open hypotheses):**
    Proves the `mcRot01SO4` reflection-conjugation identity (`hD_rot01_theta`) and spatial `SO(3)`
    block parity conservation (`hD_so3_theta`) for `tensorSO4MatGauged r` at every rank `r : ℕ`. -/
theorem tensorSO4MatGauged_rot01_and_so3_theta (r : ℕ) :
    (∀ (α : ℝ) (l i : Fin (4 ^ r)),
      ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 r).symm i)) *
          tensorSO4MatGauged r (mcRot01SO4 (-α)) l i =
        ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 r).symm l)) *
          tensorSO4MatGauged r (mcRot01SO4 α) l i) ∧
    (∀ (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (l i : Fin (4 ^ r)),
      ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 r).symm i)) *
          tensorSO4MatGauged r (so4BlockSO3 M) l i =
        ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 r).symm l)) *
          tensorSO4MatGauged r (so4BlockSO3 M) l i) := by
  refine ⟨fun α l i ↦ ?_, fun M l i ↦ ?_⟩
  · set L := (finTupleEquiv4 r).symm l
    set I := (finTupleEquiv4 r).symm i
    change ((-1 : ℝ) ^ countZeroIndices I) *
        (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
          ∏ a : Fin r, (mcRot01SO4 (-α)).1 (L a) (I a)) =
      ((-1 : ℝ) ^ countZeroIndices L) *
        (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
          ∏ a : Fin r, (mcRot01SO4 α).1 (L a) (I a))
    have hprod : (∏ a : Fin r, (mcRot01SO4 (-α)).1 (L a) (I a)) =
        ((-1 : ℝ) ^ countZeroIndices L) * ((-1 : ℝ) ^ countZeroIndices I) *
          ∏ a : Fin r, (mcRot01SO4 α).1 (L a) (I a) := by
      simp_rw [mcRot01SO4_entry_theta α]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_ite_zero_eq_pow L,
        prod_ite_zero_eq_pow I]
    have hsq : ((-1 : ℝ) ^ countZeroIndices I) * ((-1 : ℝ) ^ countZeroIndices I) = 1 := by
      rw [← pow_add, ← two_mul]; exact (even_two_mul _).neg_one_pow
    rw [hprod]
    calc ((-1 : ℝ) ^ countZeroIndices I) *
          (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
            (((-1 : ℝ) ^ countZeroIndices L) * ((-1 : ℝ) ^ countZeroIndices I) *
              ∏ a : Fin r, (mcRot01SO4 α).1 (L a) (I a)))
        = (((-1 : ℝ) ^ countZeroIndices I) * ((-1 : ℝ) ^ countZeroIndices I)) *
            (((-1 : ℝ) ^ countZeroIndices L) *
              (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
                ∏ a : Fin r, (mcRot01SO4 α).1 (L a) (I a))) := by ring
      _ = _ := by rw [hsq, one_mul]
  · set L := (finTupleEquiv4 r).symm l
    set I := (finTupleEquiv4 r).symm i
    change ((-1 : ℝ) ^ countZeroIndices I) *
        (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
          ∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a)) =
      ((-1 : ℝ) ^ countZeroIndices L) *
        (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
          ∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a))
    have hprod : ((-1 : ℝ) ^ countZeroIndices I) * (∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a)) =
        ((-1 : ℝ) ^ countZeroIndices L) * (∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a)) := by
      rw [← prod_ite_zero_eq_pow I, ← prod_ite_zero_eq_pow L, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ so4BlockSO3_entry_theta M (L a) (I a)
    calc ((-1 : ℝ) ^ countZeroIndices I) *
          (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I) *
            ∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a))
        = (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I)) *
            (((-1 : ℝ) ^ countZeroIndices I) * ∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a)) := by
            ring
      _ = (wickCountSignGauge (countZeroIndices L) * wickCountSignGauge (countZeroIndices I)) *
            (((-1 : ℝ) ^ countZeroIndices L) * ∏ a : Fin r, (so4BlockSO3 M).1 (L a) (I a)) := by
            rw [hprod]
      _ = _ := by ring

/-- **`IC-S2b` (`differentiable_tensorWickMat_rot01` — zero open hypotheses):**
    Proves entire `ℂ`-differentiability of `z ↦ tensorWickMat r (complexSO4Rot01 (I * z)) j i`
    for every rank `r : ℕ`. -/
theorem differentiable_tensorWickMat_rot01 (r : ℕ) (i j : Fin (4 ^ r)) :
    Differentiable ℂ (fun z : ℂ ↦ tensorWickMat r (complexSO4Rot01 (Complex.I * z)) j i) := by
  suffices ∀ s : Finset (Fin r), Differentiable ℂ (fun z : ℂ ↦
      ∏ a ∈ s, wickConjMat (complexSO4Rot01 (Complex.I * z))
        ((finTupleEquiv4 r).symm j a) ((finTupleEquiv4 r).symm i a)) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const 1
  | cons a s _ ih =>
      simp_rw [Finset.prod_cons]
      exact (differentiable_wickConjMat_rot01 _ _).mul ih

/-- **`IC-S2c` (`kroneckerSectorPackage_laws` — zero open hypotheses):**
    Unconditionally discharges all `23` algebraic `θ_sign` / `SectorIdx` / `D_so4` / `M_cso4` /
    Wick-intertwining conjuncts of `Layer3BIdentityCoverClusterFreeHyp` for any `Higher : Type`,
    `higherRank : Higher → ℕ`, and `higherEmbed` into the non-tag summands of
    `FullChannelIdx4D`. -/
theorem kroneckerSectorPackage_laws {Higher : Type} (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) :
    let SectorIdx := KroneckerSectorIdx Higher
    let secDim := kroneckerSecDim higherRank
    let basisChan := kroneckerBasisEmbed higherEmbed
    let θ_sign := kroneckerThetaSign higherEmbed
    let D_so4 := kroneckerD_so4 higherRank
    let M_cso4 := kroneckerM_cso4 higherRank
    let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
    (∀ i : Fin (secDim .scalar), i = idx0) ∧
    basisChan ⟨.scalar, idx0⟩ = embedTag4D .scalar0pp ∧
    (∀ i : Fin (secDim .pseudo), i = idx0) ∧
    basisChan ⟨.pseudo, idx0⟩ = embedTag4D .pseudoscalar0mp ∧
    (∀ p : Fin 4 × Fin 4, basisChan ⟨.stress, equivStress16 p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
    (∀ p : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      basisChan ⟨.curv, equivCurv256 p⟩ = embedTag4D (.curvQuad p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)), D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 .scalar R idx0 idx0 = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ, D_so4 .pseudo R idx0 idx0 = 1) ∧
    (∀ (s : SectorIdx) (α : ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (mcRot01SO4 (-α)) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (mcRot01SO4 α) l i) ∧
    (∀ (s : SectorIdx) (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (l i : Fin (secDim s)),
      θ_sign (basisChan ⟨s, i⟩) * D_so4 s (so4BlockSO3 M) l i =
        θ_sign (basisChan ⟨s, l⟩) * D_so4 s (so4BlockSO3 M) l i) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Differentiable ℂ (fun z : ℂ ↦ M_cso4 s (complexSO4Rot01 (Complex.I * z)) j i)) ∧
    (∀ g : ComplexSO4, M_cso4 .scalar g idx0 idx0 = 1) ∧
    (∀ g : ComplexSO4, M_cso4 .pseudo g idx0 idx0 = 1) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4),
      M_cso4 .stress g (equivStress16 p) (equivStress16 q) = mcWickConjMat2 g p q) ∧
    (∀ (g : ComplexSO4) (p q : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      M_cso4 .curv g (equivCurv256 p) (equivCurv256 q) = mcWickConjMat4 g p q) ∧
    (∀ (s : SectorIdx) (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (j i : Fin (secDim s)),
      M_cso4 s (embedSO4Real R) j i *
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, j⟩) =
        fullWickPhase4D (canonicalWickPhaseInr θ_sign) (basisChan ⟨s, i⟩) *
          (D_so4 s R j i : ℂ)) := by
  dsimp only
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hθ_stress : ∀ m : Fin 16,
      kroneckerThetaSign higherEmbed (kroneckerBasisEmbed higherEmbed ⟨.stress, m⟩) =
      (if (equivStress16.symm m).1 = 0 then (-1 : ℝ) else 1) *
        (if (equivStress16.symm m).2 = 0 then (-1 : ℝ) else 1) := fun _ ↦ rfl
  have hθ_curv : ∀ m : Fin 256,
      kroneckerThetaSign higherEmbed (kroneckerBasisEmbed higherEmbed ⟨.curv, m⟩) =
      (if (equivCurv256.symm m).1 = 0 then (-1 : ℝ) else 1) *
        (if (equivCurv256.symm m).2.1 = 0 then (-1 : ℝ) else 1) *
        (if (equivCurv256.symm m).2.2.1 = 0 then (-1 : ℝ) else 1) *
        (if (equivCurv256.symm m).2.2.2 = 0 then (-1 : ℝ) else 1) := fun _ ↦ rfl
  have hθ_higher : ∀ (h : Higher) (idx : Fin (4 ^ higherRank h)),
      kroneckerThetaSign higherEmbed (kroneckerBasisEmbed higherEmbed ⟨.higher h, idx⟩) =
        (-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 (higherRank h)).symm idx) := by
    intro h idx
    change @dite ℝ (∃ u : Σ h' : Higher, Fin (4 ^ higherRank h'),
        higherEmbed u = higherEmbed ⟨h, idx⟩) (Classical.propDecidable _)
      (fun hex ↦ (-1 : ℝ) ^ countZeroIndices
        ((finTupleEquiv4 (higherRank hex.choose.1)).symm hex.choose.2))
      (fun _ ↦ 1) = _
    split_ifs with hex
    · have heq : hex.choose = ⟨h, idx⟩ := higherEmbed.injective hex.choose_spec
      rw [heq]
    · exact absurd ⟨⟨h, idx⟩, rfl⟩ hex
  have hθ_dichot : ∀ α : FullChannelIdx4D,
      kroneckerThetaSign higherEmbed α = 1 ∨ kroneckerThetaSign higherEmbed α = -1 := by
    rintro (t | s)
    · cases t with
      | scalar0pp => left; rfl
      | pseudoscalar0mp => right; rfl
      | stress2pp μ ν =>
          dsimp only [kroneckerThetaSign]
          by_cases hμ : μ = 0 <;> by_cases hν : ν = 0 <;> simp [tagThetaSign4D, hμ, hν]
      | curvQuad a b c d =>
          dsimp only [kroneckerThetaSign]
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
            by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
            simp [tagThetaSign4D, ha, hb, hc, hd]
    · dsimp only [kroneckerThetaSign]
      split_ifs
      · exact neg_one_pow_eq_or ℝ _
      · left; rfl
  have hentry_cont : ∀ a b : Fin 4,
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ R.1 a b) :=
    fun a b ↦ (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  refine ⟨fun _ ↦ rfl, hθ_dichot,
    fun i ↦ Subsingleton.elim i idx0, rfl,
    fun i ↦ Subsingleton.elim i idx0, rfl,
    fun p ↦ by
      change embedTag4D (.stress2pp (equivStress16.symm (equivStress16 p)).1
        (equivStress16.symm (equivStress16 p)).2) = _
      simp,
    fun p ↦ by
      change embedTag4D (.curvQuad (equivCurv256.symm (equivCurv256 p)).1
        (equivCurv256.symm (equivCurv256 p)).2.1
        (equivCurv256.symm (equivCurv256 p)).2.2.1
        (equivCurv256.symm (equivCurv256 p)).2.2.2) = _
      simp,
    ?hDone, ?hDmul, ?hDcont,
    fun _ ↦ rfl, fun _ ↦ rfl, ?hDrot, ?hDso3, ?hMholo,
    fun _ ↦ by simp [kroneckerM_cso4],
    fun _ ↦ by simp [kroneckerM_cso4],
    fun g p q ↦ by simp [kroneckerM_cso4],
    fun g p q ↦ by simp [kroneckerM_cso4],
    ?hMembed⟩
  case hDone =>
    intro s i j
    cases s with
    | scalar => rw [Subsingleton.elim i j]; simp [kroneckerD_so4]
    | pseudo => rw [Subsingleton.elim i j]; simp [kroneckerD_so4]
    | stress =>
        dsimp only [kroneckerD_so4]
        change (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ * (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ = _
        by_cases h : i = j
        · subst h; simp
        · have hne : equivStress16.symm i ≠ equivStress16.symm j :=
            fun heq ↦ h (equivStress16.symm.injective heq)
          by_cases h1 : (equivStress16.symm i).1 = (equivStress16.symm j).1
          · have h2 : (equivStress16.symm i).2 ≠ (equivStress16.symm j).2 :=
              fun he ↦ hne (Prod.ext h1 he)
            simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h2, mul_zero]
          · simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h1, zero_mul]
    | curv =>
        dsimp only [kroneckerD_so4]
        change (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ * (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ *
          (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ * (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _ = _
        by_cases h : i = j
        · subst h; simp
        · have hne : equivCurv256.symm i ≠ equivCurv256.symm j :=
            fun heq ↦ h (equivCurv256.symm.injective heq)
          set p := equivCurv256.symm i
          set q := equivCurv256.symm j
          by_cases h1 : p.1 = q.1
          · by_cases h2 : p.2.1 = q.2.1
            · by_cases h3 : p.2.2.1 = q.2.2.1
              · have h4 : p.2.2.2 ≠ q.2.2.2 :=
                  fun h4 ↦ hne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
                simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h4, mul_zero]
              · simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h3, mul_zero, zero_mul]
            · simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h2, mul_zero, zero_mul]
          · simp only [Matrix.one_apply, ite_eq_right h, ite_eq_right h1, zero_mul]
    | higher h =>
        change tensorSO4MatGauged (higherRank h) 1 i j = if i = j then 1 else 0
        rw [map_one]; rfl
  case hDmul =>
    intro s R₁ R₂ i j
    cases s with
    | scalar => rw [Fin.sum_univ_one]; simp [kroneckerD_so4]
    | pseudo => rw [Fin.sum_univ_one]; simp [kroneckerD_so4]
    | stress =>
        dsimp only [kroneckerD_so4]
        rw [← Equiv.sum_comp equivStress16]
        simp only [Equiv.symm_apply_apply]
        change (R₁.1 * R₂.1) _ _ * (R₁.1 * R₂.1) _ _ = _
        simp only [Matrix.mul_apply, Fintype.sum_prod_type]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    | curv =>
        dsimp only [kroneckerD_so4]
        rw [← Equiv.sum_comp equivCurv256]
        simp only [Equiv.symm_apply_apply]
        change (R₁.1 * R₂.1) _ _ * (R₁.1 * R₂.1) _ _ *
          (R₁.1 * R₂.1) _ _ * (R₁.1 * R₂.1) _ _ = _
        simp only [Matrix.mul_apply, Fintype.sum_prod_type]
        conv_lhs => rw [mul_assoc, mul_assoc]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
    | higher h =>
        exact congrFun (congrFun ((tensorSO4MatGauged (higherRank h)).map_mul R₁ R₂) i) j
  case hDcont =>
    intro s i j
    cases s with
    | scalar => exact continuous_const
    | pseudo => exact continuous_const
    | stress => exact (hentry_cont _ _).mul (hentry_cont _ _)
    | curv =>
        exact (((hentry_cont _ _).mul (hentry_cont _ _)).mul (hentry_cont _ _)).mul
          (hentry_cont _ _)
    | higher h =>
        dsimp only [kroneckerD_so4, tensorSO4MatGauged, MonoidHom.coe_mk, OneHom.coe_mk]
        exact continuous_const.mul (continuous_finsetProd Finset.univ fun a _ ↦ hentry_cont _ _)
  case hDrot =>
    intro s α l i
    cases s with
    | scalar =>
        rw [Subsingleton.elim l idx0, Subsingleton.elim i idx0]
        rfl
    | pseudo =>
        rw [Subsingleton.elim l idx0, Subsingleton.elim i idx0]
        rfl
    | stress =>
        rw [hθ_stress i, hθ_stress l]
        dsimp only [kroneckerD_so4]
        set p := equivStress16.symm l
        set q := equivStress16.symm i
        rw [mcRot01SO4_entry_theta α p.1 q.1, mcRot01SO4_entry_theta α p.2 q.2]
        have hs1 : (if q.1 = 0 then (-1 : ℝ) else 1) * (if q.1 = 0 then (-1 : ℝ) else 1) = 1 := by
          split_ifs <;> norm_num
        have hs2 : (if q.2 = 0 then (-1 : ℝ) else 1) * (if q.2 = 0 then (-1 : ℝ) else 1) = 1 := by
          split_ifs <;> norm_num
        calc ((if q.1 = 0 then (-1 : ℝ) else 1) * (if q.2 = 0 then (-1 : ℝ) else 1)) *
              (((if p.1 = 0 then (-1 : ℝ) else 1) * (if q.1 = 0 then (-1 : ℝ) else 1) *
                  (mcRot01SO4 α).1 p.1 q.1) *
                ((if p.2 = 0 then (-1 : ℝ) else 1) * (if q.2 = 0 then (-1 : ℝ) else 1) *
                  (mcRot01SO4 α).1 p.2 q.2))
            = ((if q.1 = 0 then (-1 : ℝ) else 1) * (if q.1 = 0 then (-1 : ℝ) else 1)) *
                ((if q.2 = 0 then (-1 : ℝ) else 1) * (if q.2 = 0 then (-1 : ℝ) else 1)) *
                (((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2 = 0 then (-1 : ℝ) else 1)) *
                  ((mcRot01SO4 α).1 p.1 q.1 * (mcRot01SO4 α).1 p.2 q.2)) := by ring
          _ = _ := by rw [hs1, hs2, one_mul, one_mul]
    | curv =>
        rw [hθ_curv i, hθ_curv l]
        dsimp only [kroneckerD_so4]
        set p := equivCurv256.symm l
        set q := equivCurv256.symm i
        rw [mcRot01SO4_entry_theta α p.1 q.1, mcRot01SO4_entry_theta α p.2.1 q.2.1,
          mcRot01SO4_entry_theta α p.2.2.1 q.2.2.1, mcRot01SO4_entry_theta α p.2.2.2 q.2.2.2]
        have hs1 : (if q.1 = 0 then (-1 : ℝ) else 1) * (if q.1 = 0 then (-1 : ℝ) else 1) = 1 := by
          split_ifs <;> norm_num
        have hs2 : (if q.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.1 = 0 then (-1 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
        have hs3 : (if q.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.1 = 0 then (-1 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
        have hs4 : (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) = 1 := by split_ifs <;> norm_num
        linear_combination
          ((if q.2.1 = 0 then (-1 : ℝ) else 1) * (if q.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.1 = 0 then (-1 : ℝ) else 1) * (if q.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) * (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            ((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
              (if p.2.2.1 = 0 then (-1 : ℝ) else 1) * (if p.2.2.2 = 0 then (-1 : ℝ) else 1)) *
            ((mcRot01SO4 α).1 p.1 q.1 * (mcRot01SO4 α).1 p.2.1 q.2.1 *
              (mcRot01SO4 α).1 p.2.2.1 q.2.2.1 * (mcRot01SO4 α).1 p.2.2.2 q.2.2.2)) * hs1 +
          ((if q.2.2.1 = 0 then (-1 : ℝ) else 1) * (if q.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) * (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            ((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
              (if p.2.2.1 = 0 then (-1 : ℝ) else 1) * (if p.2.2.2 = 0 then (-1 : ℝ) else 1)) *
            ((mcRot01SO4 α).1 p.1 q.1 * (mcRot01SO4 α).1 p.2.1 q.2.1 *
              (mcRot01SO4 α).1 p.2.2.1 q.2.2.1 * (mcRot01SO4 α).1 p.2.2.2 q.2.2.2)) * hs2 +
          ((if q.2.2.2 = 0 then (-1 : ℝ) else 1) * (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            ((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
              (if p.2.2.1 = 0 then (-1 : ℝ) else 1) * (if p.2.2.2 = 0 then (-1 : ℝ) else 1)) *
            ((mcRot01SO4 α).1 p.1 q.1 * (mcRot01SO4 α).1 p.2.1 q.2.1 *
              (mcRot01SO4 α).1 p.2.2.1 q.2.2.1 * (mcRot01SO4 α).1 p.2.2.2 q.2.2.2)) * hs3 +
          (((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
              (if p.2.2.1 = 0 then (-1 : ℝ) else 1) * (if p.2.2.2 = 0 then (-1 : ℝ) else 1)) *
            ((mcRot01SO4 α).1 p.1 q.1 * (mcRot01SO4 α).1 p.2.1 q.2.1 *
              (mcRot01SO4 α).1 p.2.2.1 q.2.2.1 * (mcRot01SO4 α).1 p.2.2.2 q.2.2.2)) * hs4
    | higher h =>
        rw [hθ_higher h i, hθ_higher h l]
        exact (tensorSO4MatGauged_rot01_and_so3_theta (higherRank h)).1 α l i
  case hDso3 =>
    intro s M l i
    cases s with
    | scalar =>
        rw [Subsingleton.elim l idx0, Subsingleton.elim i idx0]
    | pseudo =>
        rw [Subsingleton.elim l idx0, Subsingleton.elim i idx0]
    | stress =>
        rw [hθ_stress i, hθ_stress l]
        dsimp only [kroneckerD_so4]
        set p := equivStress16.symm l
        set q := equivStress16.symm i
        have h1 := so4BlockSO3_entry_theta M p.1 q.1
        have h2 := so4BlockSO3_entry_theta M p.2 q.2
        linear_combination
          ((if q.2 = 0 then (-1 : ℝ) else 1) * (so4BlockSO3 M).1 p.2 q.2) * h1 +
          ((if p.1 = 0 then (-1 : ℝ) else 1) * (so4BlockSO3 M).1 p.1 q.1) * h2
    | curv =>
        rw [hθ_curv i, hθ_curv l]
        dsimp only [kroneckerD_so4]
        set p := equivCurv256.symm l
        set q := equivCurv256.symm i
        have h1 := so4BlockSO3_entry_theta M p.1 q.1
        have h2 := so4BlockSO3_entry_theta M p.2.1 q.2.1
        have h3 := so4BlockSO3_entry_theta M p.2.2.1 q.2.2.1
        have h4 := so4BlockSO3_entry_theta M p.2.2.2 q.2.2.2
        linear_combination
          ((if q.2.1 = 0 then (-1 : ℝ) else 1) * (if q.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            (so4BlockSO3 M).1 p.2.1 q.2.1 * (so4BlockSO3 M).1 p.2.2.1 q.2.2.1 *
            (so4BlockSO3 M).1 p.2.2.2 q.2.2.2) * h1 +
          ((if p.1 = 0 then (-1 : ℝ) else 1) * (if q.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            (so4BlockSO3 M).1 p.1 q.1 * (so4BlockSO3 M).1 p.2.2.1 q.2.2.1 *
            (so4BlockSO3 M).1 p.2.2.2 q.2.2.2) * h2 +
          ((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
            (if q.2.2.2 = 0 then (-1 : ℝ) else 1) *
            (so4BlockSO3 M).1 p.1 q.1 * (so4BlockSO3 M).1 p.2.1 q.2.1 *
            (so4BlockSO3 M).1 p.2.2.2 q.2.2.2) * h3 +
          ((if p.1 = 0 then (-1 : ℝ) else 1) * (if p.2.1 = 0 then (-1 : ℝ) else 1) *
            (if p.2.2.1 = 0 then (-1 : ℝ) else 1) *
            (so4BlockSO3 M).1 p.1 q.1 * (so4BlockSO3 M).1 p.2.1 q.2.1 *
            (so4BlockSO3 M).1 p.2.2.1 q.2.2.1) * h4
    | higher h =>
        rw [hθ_higher h i, hθ_higher h l]
        exact (tensorSO4MatGauged_rot01_and_so3_theta (higherRank h)).2 M l i
  case hMholo =>
    intro s i j
    cases s with
    | scalar => exact differentiable_const _
    | pseudo => exact differentiable_const _
    | stress =>
        exact (differentiable_wickConjMat_rot01 _ _).mul (differentiable_wickConjMat_rot01 _ _)
    | curv =>
        exact (((differentiable_wickConjMat_rot01 _ _).mul
          (differentiable_wickConjMat_rot01 _ _)).mul
          (differentiable_wickConjMat_rot01 _ _)).mul (differentiable_wickConjMat_rot01 _ _)
    | higher h => exact differentiable_tensorWickMat_rot01 (higherRank h) i j
  case hMembed =>
    intro s R j i
    cases s with
    | scalar =>
        rw [Subsingleton.elim j idx0, Subsingleton.elim i idx0]
        simp [kroneckerM_cso4, kroneckerD_so4, kroneckerBasisEmbed]
    | pseudo =>
        rw [Subsingleton.elim j idx0, Subsingleton.elim i idx0]
        simp [kroneckerM_cso4, kroneckerD_so4, kroneckerBasisEmbed]
    | stress =>
        dsimp only [kroneckerM_cso4, kroneckerD_so4, kroneckerBasisEmbed,
          fullWickPhase4D_tag, tagWickPhase]
        set p := equivStress16.symm j
        set q := equivStress16.symm i
        have w1 := wickConjMat_embedSO4Real_mul_wickFactor R p.1 q.1
        have w2 := wickConjMat_embedSO4Real_mul_wickFactor R p.2 q.2
        unfold indexWickFactor at w1 w2
        change (wickConjMat (embedSO4Real R) p.1 q.1 * wickConjMat (embedSO4Real R) p.2 q.2) *
            ((if p.1 = 0 then -Complex.I else 1) * (if p.2 = 0 then -Complex.I else 1)) =
          ((if q.1 = 0 then -Complex.I else 1) * (if q.2 = 0 then -Complex.I else 1)) *
            ((R.1 p.1 q.1 * R.1 p.2 q.2 : ℝ) : ℂ)
        push_cast
        linear_combination
          (wickConjMat (embedSO4Real R) p.2 q.2 * (if p.2 = 0 then -Complex.I else 1)) * w1 +
          ((if q.1 = 0 then -Complex.I else 1) * (R.1 p.1 q.1 : ℂ)) * w2
    | curv =>
        dsimp only [kroneckerM_cso4, kroneckerD_so4, kroneckerBasisEmbed,
          fullWickPhase4D_tag, tagWickPhase]
        set p := equivCurv256.symm j
        set q := equivCurv256.symm i
        have w1 := wickConjMat_embedSO4Real_mul_wickFactor R p.1 q.1
        have w2 := wickConjMat_embedSO4Real_mul_wickFactor R p.2.1 q.2.1
        have w3 := wickConjMat_embedSO4Real_mul_wickFactor R p.2.2.1 q.2.2.1
        have w4 := wickConjMat_embedSO4Real_mul_wickFactor R p.2.2.2 q.2.2.2
        unfold indexWickFactor at w1 w2 w3 w4
        change (wickConjMat (embedSO4Real R) p.1 q.1 * wickConjMat (embedSO4Real R) p.2.1 q.2.1 *
              wickConjMat (embedSO4Real R) p.2.2.1 q.2.2.1 *
              wickConjMat (embedSO4Real R) p.2.2.2 q.2.2.2) *
            ((if p.1 = 0 then -Complex.I else 1) * (if p.2.1 = 0 then -Complex.I else 1) *
              (if p.2.2.1 = 0 then -Complex.I else 1) *
              (if p.2.2.2 = 0 then -Complex.I else 1)) =
          ((if q.1 = 0 then -Complex.I else 1) * (if q.2.1 = 0 then -Complex.I else 1) *
              (if q.2.2.1 = 0 then -Complex.I else 1) *
              (if q.2.2.2 = 0 then -Complex.I else 1)) *
            ((R.1 p.1 q.1 * R.1 p.2.1 q.2.1 * R.1 p.2.2.1 q.2.2.1 *
              R.1 p.2.2.2 q.2.2.2 : ℝ) : ℂ)
        push_cast
        linear_combination
          (wickConjMat (embedSO4Real R) p.2.1 q.2.1 * wickConjMat (embedSO4Real R) p.2.2.1 q.2.2.1 *
            wickConjMat (embedSO4Real R) p.2.2.2 q.2.2.2 *
            (if p.2.1 = 0 then -Complex.I else 1) * (if p.2.2.1 = 0 then -Complex.I else 1) *
            (if p.2.2.2 = 0 then -Complex.I else 1)) * w1 +
          ((if q.1 = 0 then -Complex.I else 1) * (R.1 p.1 q.1 : ℂ) *
            wickConjMat (embedSO4Real R) p.2.2.1 q.2.2.1 *
            wickConjMat (embedSO4Real R) p.2.2.2 q.2.2.2 *
            (if p.2.2.1 = 0 then -Complex.I else 1) *
            (if p.2.2.2 = 0 then -Complex.I else 1)) * w2 +
          ((if q.1 = 0 then -Complex.I else 1) * (if q.2.1 = 0 then -Complex.I else 1) *
            (R.1 p.1 q.1 : ℂ) * (R.1 p.2.1 q.2.1 : ℂ) *
            wickConjMat (embedSO4Real R) p.2.2.2 q.2.2.2 *
            (if p.2.2.2 = 0 then -Complex.I else 1)) * w3 +
          ((if q.1 = 0 then -Complex.I else 1) * (if q.2.1 = 0 then -Complex.I else 1) *
            (if q.2.2.1 = 0 then -Complex.I else 1) *
            (R.1 p.1 q.1 : ℂ) * (R.1 p.2.1 q.2.1 : ℂ) * (R.1 p.2.2.1 q.2.2.1 : ℂ)) * w4
    | higher h =>
        have hw_j : fullWickPhase4D (canonicalWickPhaseInr (kroneckerThetaSign higherEmbed))
            (kroneckerBasisEmbed higherEmbed ⟨.higher h, j⟩) =
            if ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 (higherRank h)).symm j)) = -1
            then -Complex.I else 1 := by
          have h1 : fullWickPhase4D (canonicalWickPhaseInr (kroneckerThetaSign higherEmbed))
              (kroneckerBasisEmbed higherEmbed ⟨.higher h, j⟩) =
              if kroneckerThetaSign higherEmbed
                (kroneckerBasisEmbed higherEmbed ⟨.higher h, j⟩) = -1
              then -Complex.I else 1 := rfl
          rw [h1, hθ_higher h j]
        have hw_i : fullWickPhase4D (canonicalWickPhaseInr (kroneckerThetaSign higherEmbed))
            (kroneckerBasisEmbed higherEmbed ⟨.higher h, i⟩) =
            if ((-1 : ℝ) ^ countZeroIndices ((finTupleEquiv4 (higherRank h)).symm i)) = -1
            then -Complex.I else 1 := by
          have h1 : fullWickPhase4D (canonicalWickPhaseInr (kroneckerThetaSign higherEmbed))
              (kroneckerBasisEmbed higherEmbed ⟨.higher h, i⟩) =
              if kroneckerThetaSign higherEmbed
                (kroneckerBasisEmbed higherEmbed ⟨.higher h, i⟩) = -1
              then -Complex.I else 1 := rfl
          rw [h1, hθ_higher h i]
        rw [hw_j, hw_i]
        exact tensorWickMat_embedSO4Real_intertwine (higherRank h) R j i

end KroneckerSectorPackage


/-! ## Section 3 (`IC-S3`): `p_uv`-Generalized Universal `q_norm`, Loop Rescaling,
    Identity-Cover Magnetic-Weyl Discharge, and Gram Filtration Reduction -/

section SpectralAndLoopDischarges

private lemma norm_rampShiftVec1_timeAxisEta_ics :
    ‖rampShiftVec 1 timeAxisEta‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  fin_cases k <;> fin_cases μ <;> simp [rampShiftVec, timeAxisEta]

private lemma iteratedFDeriv_succ_cons_eq_fderiv_ics
    {g : SpacetimeN 2 → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (m : ℕ)
    (v₀ : SpacetimeN 2) (vt : Fin m → SpacetimeN 2) (z : SpacetimeN 2) :
    iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt) =
      fderiv ℝ (fun w : SpacetimeN 2 ↦ iteratedFDeriv ℝ m g w vt) z v₀ := by
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) z :=
    (hg.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m))) z
  have hcomp := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpacetimeN 2) ℂ vt).hasFDerivAt
    |>.comp z hd.hasFDerivAt).fderiv
  exact (ContinuousLinearMap.ext_iff.mp hcomp v₀).symm

private lemma fderiv_iteratedFDeriv_apply_comm_ics
    {g : SpacetimeN 2 → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ∀ (m : ℕ) (vs : Fin m → SpacetimeN 2) (y u : SpacetimeN 2),
      fderiv ℝ (fun z : SpacetimeN 2 ↦ iteratedFDeriv ℝ m g z vs) y u =
        iteratedFDeriv ℝ m (fun z : SpacetimeN 2 ↦ fderiv ℝ g z u) y vs := by
  intro m
  induction m with
  | zero =>
    intro vs y u
    simp only [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro vs y u
    rw [← Fin.cons_self_tail vs]
    set v₀ := vs 0
    set vt := Fin.tail vs
    have hgu_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : SpacetimeN 2 ↦ fderiv ℝ g z u) :=
      (ContinuousLinearMap.apply ℝ ℂ u).contDiff.comp (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
    have hL_eq : (fun z : SpacetimeN 2 ↦ iteratedFDeriv ℝ (m + 1) g z (Fin.cons v₀ vt)) =
        fun z : SpacetimeN 2 ↦ fderiv ℝ (fun w : SpacetimeN 2 ↦ iteratedFDeriv ℝ m g w vt) z v₀ :=
      funext fun z ↦ iteratedFDeriv_succ_cons_eq_fderiv_ics hg m v₀ vt z
    have hR : iteratedFDeriv ℝ (m + 1) (fun z : SpacetimeN 2 ↦ fderiv ℝ g z u) y (Fin.cons v₀ vt) =
        fderiv ℝ
          (fun z : SpacetimeN 2 ↦ iteratedFDeriv ℝ m (fun w : SpacetimeN 2 ↦ fderiv ℝ g w u) z vt)
          y v₀ :=
      iteratedFDeriv_succ_cons_eq_fderiv_ics hgu_cd m v₀ vt y
    have hih_fn :
        (fun z : SpacetimeN 2 ↦ iteratedFDeriv ℝ m (fun w : SpacetimeN 2 ↦ fderiv ℝ g w u) z vt) =
          fun z : SpacetimeN 2 ↦ fderiv ℝ (fun w : SpacetimeN 2 ↦ iteratedFDeriv ℝ m g w vt) z u :=
      funext fun z ↦ (ih vt z u).symm
    rw [hL_eq, hR, hih_fn]
    let ψ : SpacetimeN 2 → ℂ := fun w ↦ iteratedFDeriv ℝ m g w vt
    have hψ_diff : Differentiable ℝ (fderiv ℝ ψ) := by
      have hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpacetimeN 2) ℂ vt).contDiff.comp
          (contDiff_infty.mpr fun k ↦
            hg.iteratedFDeriv_right (m := (k : ℕ∞)) (i := m) (by exact_mod_cast le_top))
      exact (hψ_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    have hψ_c2 : ContDiffAt ℝ 2 ψ y := by
      have hψ_2 : ContDiff ℝ 2 ψ :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ SpacetimeN 2) ℂ vt).contDiff.comp
          (hg.iteratedFDeriv_right (m := (2 : ℕ∞)) (i := m) (by exact_mod_cast le_top))
      exact hψ_2.contDiffAt
    have heval_v₀ : fderiv ℝ (fun z : SpacetimeN 2 ↦ fderiv ℝ ψ z v₀) y =
        (ContinuousLinearMap.apply ℝ ℂ v₀).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ v₀).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    have heval_u : fderiv ℝ (fun z : SpacetimeN 2 ↦ fderiv ℝ ψ z u) y =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ ψ) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp y (hψ_diff y).hasFDerivAt).fderiv
    change fderiv ℝ (fun z : SpacetimeN 2 ↦ fderiv ℝ ψ z v₀) y u =
      fderiv ℝ (fun z : SpacetimeN 2 ↦ fderiv ℝ ψ z u) y v₀
    rw [heval_v₀, heval_u]
    exact (hψ_c2.isSymmSndFDerivAt (by simp)).eq u v₀

private lemma seminorm_rampDerivCLM1_le_ics (a j : ℕ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    SchwartzMap.seminorm ℂ a j (rampDerivCLM 1 timeAxisEta F) ≤
      SchwartzMap.seminorm ℂ a (j + 1) F := by
  refine SchwartzMap.seminorm_le_bound ℂ a j _ (apply_nonneg _ _) fun x ↦ ?_
  have hnorm_j : ‖iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ := by
    refine (iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x).opNorm_le_bound
      (norm_nonneg _) fun vs ↦ ?_
    let e := rampShiftVec 1 timeAxisEta
    let ws : Fin (j + 1) → SpacetimeN 2 := Fin.cons e vs
    have h1 : iteratedFDeriv ℝ j (⇑(rampDerivCLM 1 timeAxisEta F)) x vs =
        iteratedFDeriv ℝ (j + 1) (⇑F) x ws := by
      have hfn : (⇑(rampDerivCLM 1 timeAxisEta F) : SpacetimeN 2 → ℂ) =
          fun z ↦ fderiv ℝ (⇑F) z e := rfl
      have hF_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑F) := F.smooth'
      rw [hfn, ← fderiv_iteratedFDeriv_apply_comm_ics hF_cd j vs x e,
        iteratedFDeriv_succ_cons_eq_fderiv_ics hF_cd j e vs x]
    rw [h1]
    calc ‖iteratedFDeriv ℝ (j + 1) (⇑F) x ws‖
        ≤ ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * ∏ l : Fin (j + 1), ‖ws l‖ :=
          (iteratedFDeriv ℝ (j + 1) (⇑F) x).le_opNorm ws
      _ = ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * (‖e‖ * ∏ l : Fin j, ‖vs l‖) := by
          rw [Fin.prod_univ_succ]; simp only [ws, Fin.cons_zero, Fin.cons_succ]
      _ ≤ ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * (1 * ∏ l : Fin j, ‖vs l‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right norm_rampShiftVec1_timeAxisEta_ics
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
            (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (j + 1) (⇑F) x‖ * ∏ l : Fin j, ‖vs l‖ := by rw [one_mul]
  exact (mul_le_mul_of_nonneg_left hnorm_j (by positivity)).trans
    (SchwartzMap.le_seminorm ℂ a (j + 1) F x)

private lemma seminorm_rampDerivCLM1_pow_le_ics (r a j : ℕ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    SchwartzMap.seminorm ℂ a j (((rampDerivCLM 1 timeAxisEta) ^ r) F) ≤
      SchwartzMap.seminorm ℂ a (j + r) F := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      refine (seminorm_rampDerivCLM1_le_ics a j _).trans ?_
      have h := ih (j + 1)
      rwa [show j + 1 + r = j + (r + 1) by omega] at h

private lemma seminorm_onePtSpacetimeCLE_le_ics (a j : ℕ) (f : SchwartzMap Spacetime4 ℂ) :
    SchwartzMap.seminorm ℂ a j
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f) ≤
      SchwartzMap.seminorm ℂ a j f := by
  refine SchwartzMap.seminorm_le_bound ℂ a j _ (apply_nonneg _ _) fun x ↦ ?_
  have hnorm_x : ‖x‖ = ‖onePtSpacetimeCLE x‖ := by
    have h1 : ‖x‖ = ‖x 0‖ := by
      refine le_antisymm ?_ (norm_le_pi_norm x 0)
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro k; rw [Subsingleton.elim k 0]
    exact h1
  have hderiv : ‖iteratedFDeriv ℝ j
        (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f)) x‖ ≤
      ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ := by
    have hcomp : (⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f) :
        SpacetimeN 1 → ℂ) = (⇑f) ∘ (onePtSpacetimeCLE : SpacetimeN 1 →L[ℝ] Spacetime4) := rfl
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (onePtSpacetimeCLE : _ →L[ℝ] _)
      (f.smooth ⊤) x (by simp)]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun vs ↦ ?_
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    calc ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x) (fun k ↦ onePtSpacetimeCLE (vs k))‖
        ≤ ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ *
            ∏ k : Fin j, ‖onePtSpacetimeCLE (vs k)‖ :=
          (iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ j (⇑f) (onePtSpacetimeCLE x)‖ * ∏ k : Fin j, ‖vs k‖ := by
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ le_antisymm (norm_le_pi_norm (vs k) 0) ?_
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro i; rw [Subsingleton.elim i 0]; exact le_rfl
  rw [hnorm_x]
  exact (mul_le_mul_of_nonneg_left hderiv (by positivity)).trans
    (SchwartzMap.le_seminorm ℂ a j f (onePtSpacetimeCLE x))

/-- **`IC-S3a` (`mcGNSChannelState_universal_seminorm_bound_of_p_uv_linear`):**
    Upgrades `mcGNSChannelState_universal_seminorm_bound` (`MCTW1a` Part 2) from `sys.p_chan =
    fullChanDim4D` to arbitrary Round-R9 UV exponents obeying `sys.p_chan α ≤
    c_p * (fullChanDim4D α + 1)` on a channel class `P_cls`, producing a single `α`-independent
    universal `q_norm : ℕ`. -/
theorem mcGNSChannelState_universal_seminorm_bound_of_p_uv_linear
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (c_p : ℕ) (P_cls : FullChannelIdx4D → Prop)
    (hp_le : ∀ α : FullChannelIdx4D, P_cls α → sys.p_chan α ≤ c_p * (fullChanDim4D α + 1))
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    ∃ q_norm : ℕ, ∀ α : FullChannelIdx4D, P_cls α → ∃ C_α : ℝ, 0 < C_α ∧
      ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖mcGNSChannelState W_sys hpos_sys α f‖ ≤
          C_α * (Finset.Iic (q_norm * (fullChanDim4D α + 1),
            q_norm * (fullChanDim4D α + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f := by
  intro W_sys hpos_sys
  obtain ⟨_, _, d_g1, C_pair, hCp_nn, hunif⟩ :=
    mcSystemTubeKernel_hasGlobalTubePolyBound1 sys hTimeRefl
  let q_norm : ℕ := 2 * d_g1 + 2 * c_p + 11
  refine ⟨q_norm, fun α hα_cls ↦ ?_⟩
  let p_α : ℕ := 2 * d_g1 + sys.p_chan α + sys.p_chan α
  have hB_α : ∀ ζ ∈ ForwardTubeSet 1,
      ‖mcSystemTubeKernel sys hTimeRefl 1 ![α, α] ζ‖ ≤
        C_pair α α * (∏ j : Fin 1, (1 + ‖ζ j‖) ^ p_α) *
          (∏ j : Fin 1, (coneGap4D (imVec4 (ζ j))) ^ (-(p_α : ℤ))) := by
    intro ζ hζ
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hgap_pos : 0 < coneGap4D (imVec4 (ζ 0)) := coneGap4D_pos (hζ 0)
    have hgap_le : coneGap4D (imVec4 (ζ 0)) ≤ 1 + ‖ζ 0‖ := by
      have h1 : coneGap4D (imVec4 (ζ 0)) ≤ imVec4 (ζ 0) 0 := by
        unfold coneGap4D
        linarith [Real.sqrt_nonneg ((imVec4 (ζ 0) 1) ^ 2 + (imVec4 (ζ 0) 2) ^ 2 +
          (imVec4 (ζ 0) 3) ^ 2)]
      have h2 : imVec4 (ζ 0) 0 ≤ ‖ζ 0 0‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm (ζ 0 0))
      linarith [norm_le_pi_norm (ζ 0) 0]
    have hrat : (min 1 (coneGap4D (imVec4 (ζ 0)))) ^ (-(p_α : ℤ)) ≤
        (1 + ‖ζ 0‖) ^ p_α * (coneGap4D (imVec4 (ζ 0))) ^ (-(p_α : ℤ)) := by
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      rcases le_total 1 (coneGap4D (imVec4 (ζ 0))) with hge | hle
      · rw [min_eq_left hge, one_pow, inv_one]
        exact (le_mul_inv_iff₀ (pow_pos hgap_pos p_α)).mpr
          (by rw [one_mul]; exact pow_le_pow_left₀ hgap_pos.le hgap_le p_α)
      · rw [min_eq_right hle]
        have h1 : (1 : ℝ) ≤ (1 + ‖ζ 0‖) ^ p_α := one_le_pow₀ (by linarith [norm_nonneg (ζ 0)])
        calc ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹
            = 1 * ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹ := (one_mul _).symm
          _ ≤ (1 + ‖ζ 0‖) ^ p_α * ((coneGap4D (imVec4 (ζ 0))) ^ p_α)⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (hunif α α ζ hζ).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrat (hCp_nn α α))
  let η := timeAxisEta
  have hη : η ∈ ForwardCone4D := timeAxisEta_mem_forwardCone4D
  let T_α := mcSystemTubeKernel sys hTimeRefl 1 ![α, α]
  have hT_holo := mcSystemTubeKernel_differentiableOn sys hTimeRefl 1 ![α, α]
  have hT_poly := mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl 1 ![α, α]
  have hT_glob : HasTubePolyBound 1 T_α := ⟨C_pair α α, p_α, p_α, hCp_nn α α, hB_α⟩
  let deg : ℕ := 4 * (1 + 1) + 1
  let K_sem : ℕ := deg + 1 * p_α
  let I_deg : ℝ := ∫ x : SpacetimeN 2, (1 + ‖x‖) ^ (-(deg : ℝ))
  have hI_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C_η : ℝ := C_pair α α * (2 + 2 * ‖η‖) ^ (1 * p_α) * (coneGap4D η) ^ (-(1 * p_α : ℤ)) *
      (2 : ℝ) ^ K_sem * I_deg
  have hCη_nn : 0 ≤ C_η := by have := coneGap4D_pos hη; have := hCp_nn α α; dsimp [C_η]; positivity
  let C_W : ℝ := C_η * ((p_α + 2 : ℕ) : ℝ)
  have hCW_nn : 0 ≤ C_W := by positivity
  have hW_bd : ∀ F : SchwartzMap (SpacetimeN 2) ℂ,
      ‖W_sys 2 ![α, α] F‖ ≤
        C_W * (Finset.Iic ((9 + p_α, p_α + 1) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) F := by
    intro F
    let q_all : Seminorm ℂ (SchwartzMap (SpacetimeN 2) ℂ) :=
      (Finset.Iic ((9 + p_α, p_α + 1) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ)
    have htend_W := (tendsto_boundedIm_boundary T_α hT_holo hT_poly η hη F).norm
    have hq_ramp : ∀ r : ℕ, r ≤ p_α + 1 →
        (Finset.Iic ((K_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ)
          (((rampDerivCLM 1 η) ^ r) F) ≤ q_all F := by
      intro r hr
      refine Seminorm.finset_sup_apply_le (apply_nonneg q_all F) fun kl hkl ↦ ?_
      rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hk, hl⟩
      have hl0 : kl.2 = 0 := Nat.le_zero.mp hl
      change SchwartzMap.seminorm ℂ kl.1 kl.2 (((rampDerivCLM 1 η) ^ r) F) ≤ q_all F
      rw [hl0]
      refine (seminorm_rampDerivCLM1_pow_le_ics r kl.1 0 F).trans ?_
      rw [zero_add]
      have hmem : (kl.1, r) ∈ Finset.Iic ((9 + p_α, p_α + 1) : ℕ × ℕ) :=
        Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨by dsimp [K_sem, deg] at hk; omega, hr⟩)
      exact Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) hmem) F
    have hpair_bd : ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ (r : ℕ), r ≤ p_α + 1 →
        ‖tubePairing 1 T_α η s (((rampDerivCLM 1 η) ^ r) F)‖ ≤
          C_η * s ^ (-(p_α : ℤ)) * q_all F := by
      intro s hs0 hs1 r hr
      have hpb := norm_tubePairing_le (hCp_nn α α) hB_α hη hs0 (by linarith)
        (((rampDerivCLM 1 η) ^ r) F)
      dsimp only at hpb
      have hpow_eq : s ^ (-(((1 : ℕ) : ℤ) * (p_α : ℤ))) = s ^ (-(p_α : ℤ)) := by simp
      rw [hpow_eq] at hpb
      exact hpb.trans (mul_le_mul_of_nonneg_left (hq_ramp r hr)
        (mul_nonneg hCη_nn (zpow_nonneg hs0.le _)))
    refine le_of_tendsto htend_W ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 := hε.2.le
    rw [tubePairing_taylor_eq hT_holo hT_glob hη hε0 hε1 p_α F]
    have h1 : ‖∑ r ∈ Finset.range (p_α + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing 1 T_α η 1 (((rampDerivCLM 1 η) ^ r) F)‖ ≤
        ∑ _r ∈ Finset.range (p_α + 1), C_η * q_all F := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos r))
      have hcoef1 : (1 : ℝ) / (Nat.factorial r : ℝ) * (1 - ε) ^ r ≤ 1 :=
        (mul_le_mul hfac1 (pow_le_one₀ (by linarith) (by linarith))
          (pow_nonneg (by linarith) r) zero_le_one).trans (by rw [one_mul])
      have hpb := hpair_bd one_pos le_rfl r (by have := Finset.mem_range.mp hr; omega)
      rw [_root_.one_zpow, mul_one] at hpb
      exact (mul_le_mul hcoef1 hpb (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : ‖(Complex.I ^ (p_α + 1) / (Nat.factorial p_α : ℂ)) *
          ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ p_α *
            tubePairing 1 T_α η s (((rampDerivCLM 1 η) ^ (p_α + 1)) F)‖ ≤
        C_η * q_all F := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial p_α : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos p_α))).mpr
          (Nat.one_le_cast.mpr (Nat.factorial_pos p_α))
      have hint : ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ p_α *
            tubePairing 1 T_α η s (((rampDerivCLM 1 η) ^ (p_α + 1)) F)‖ ≤ C_η * q_all F := by
        have hbd_int : ∀ s ∈ Set.Ioc ε 1,
            ‖((s - ε : ℝ) : ℂ) ^ p_α *
              tubePairing 1 T_α η s (((rampDerivCLM 1 η) ^ (p_α + 1)) F)‖ ≤
            C_η * q_all F := by
          intro s hs
          have hs0 : 0 < s := lt_trans hε0 hs.1
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
          have hpb := hpair_bd hs0 hs.2 (p_α + 1) le_rfl
          have hse : (s - ε) ^ p_α ≤ s ^ p_α :=
            pow_le_pow_left₀ (by linarith [hs.1]) (by linarith) p_α
          have hcan : s ^ p_α * s ^ (-(p_α : ℤ)) = 1 := by
            rw [_root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero p_α hs0.ne')]
          calc (s - ε) ^ p_α * ‖tubePairing 1 T_α η s (((rampDerivCLM 1 η) ^ (p_α + 1)) F)‖
              ≤ s ^ p_α * (C_η * s ^ (-(p_α : ℤ)) * q_all F) :=
                mul_le_mul hse hpb (norm_nonneg _) (pow_nonneg hs0.le p_α)
            _ = C_η * (s ^ p_α * s ^ (-(p_α : ℤ))) * q_all F := by ring
            _ = C_η * q_all F := by rw [hcan, mul_one]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := 1)
          (C := C_η * q_all F) fun s hs ↦ by
            rw [Set.uIoc_of_le hε1] at hs
            exact hbd_int s hs
        rw [abs_of_nonneg (by linarith)] at hle
        exact hle.trans (mul_le_of_le_one_right (mul_nonneg hCη_nn (apply_nonneg _ _))
          (by linarith))
      exact (mul_le_mul hfac1 hint (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    refine (norm_add_le _ _).trans ?_
    have hle_tot := add_le_add h1 h2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_tot
    refine hle_tot.trans_eq ?_
    dsimp only [C_W]; push_cast; ring
  let K_prod : ℝ := (2 : ℝ) ^ (p_α + 2)
  let C_α : ℝ := Real.sqrt (C_W * K_prod) + 1
  refine ⟨C_α, by dsimp [C_α]; linarith [Real.sqrt_nonneg (C_W * K_prod)], fun f ↦ ?_⟩
  let F₁ : SchwartzMap (SpacetimeN 1) ℂ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ onePtSpacetimeCLE f
  let q_f : ℝ := (Finset.Iic (q_norm * (fullChanDim4D α + 1),
      q_norm * (fullChanDim4D α + 1))).sup
        (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hqf_nn : 0 ≤ q_f := apply_nonneg _ f
  have hN_le : 9 + p_α ≤ q_norm * (fullChanDim4D α + 1) := by
    have h1 := hp_le α hα_cls
    dsimp [q_norm, p_α]; nlinarith
  have hp_le' : p_α + 1 ≤ q_norm * (fullChanDim4D α + 1) := by omega
  have hF1_le : ∀ a j : ℕ, a ≤ 9 + p_α → j ≤ p_α + 1 →
      (Finset.Iic ((a, j) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁ ≤ q_f := by
    intro a j ha hj
    refine Seminorm.finset_sup_apply_le hqf_nn fun kl hkl ↦ ?_
    rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hka, hlj⟩
    change SchwartzMap.seminorm ℂ kl.1 kl.2 F₁ ≤ q_f
    refine (seminorm_onePtSpacetimeCLE_le_ics kl.1 kl.2 f).trans ?_
    have hmem : kl ∈ Finset.Iic (q_norm * (fullChanDim4D α + 1),
        q_norm * (fullChanDim4D α + 1)) :=
      Finset.mem_Iic.mpr
        (Prod.mk_le_mk.mpr ⟨hka.trans (ha.trans hN_le), hlj.trans (hj.trans hp_le')⟩)
    exact Seminorm.le_def.mp
      (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) hmem) f
  have hstar_le : (Finset.Iic ((9 + p_α, p_α + 1) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) (schwartzStarRevProd 1 1 F₁ F₁) ≤
      K_prod * q_f ^ 2 := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun kl hkl ↦ ?_
    rcases Prod.mk_le_mk.mp (Finset.mem_Iic.mp hkl) with ⟨hk9, hlp⟩
    change SchwartzMap.seminorm ℂ kl.1 kl.2 (schwartzStarRevProd 1 1 F₁ F₁) ≤ K_prod * q_f ^ 2
    refine (schwartzStarRevProd_seminorm_le 1 1 F₁ F₁ kl.1 kl.2).trans ?_
    have hpow2 : (2 : ℝ) ^ (kl.2 + 1) ≤ K_prod := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : ((Finset.Iic (kl.1, kl.2)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁) *
        ((Finset.Iic (kl.1, kl.2)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN 1) ℂ) F₁) ≤ q_f ^ 2 := by
      rw [sq]
      exact mul_le_mul (hF1_le kl.1 kl.2 hk9 hlp) (hF1_le kl.1 kl.2 hk9 hlp)
        (apply_nonneg _ F₁) hqf_nn
    rw [mul_assoc]
    exact mul_le_mul hpow2 hsq (mul_nonneg (apply_nonneg _ F₁) (apply_nonneg _ F₁)) (by positivity)
  have hnorm_sq : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 ≤ (C_W * K_prod) * q_f ^ 2 := by
    have hinner : ⟪mcGNSChannelState W_sys hpos_sys α f,
        mcGNSChannelState W_sys hpos_sys α f⟫_ℂ =
        W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁) := by
      change ⟪mcGNSState W_sys hpos_sys 1 ![α] F₁, mcGNSState W_sys hpos_sys 1 ![α] F₁⟫_ℂ = _
      rw [mcGNSState_inner_general]
      have happ : Fin.append (fun k : Fin 1 ↦ (![α] : Fin 1 → FullChannelIdx4D) (Fin.rev k)) ![α] =
          ![α, α] := by funext k; fin_cases k <;> rfl
      rw [happ]
    have hre : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 =
        (W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁)).re := by
      have h1 : RCLike.re ⟪mcGNSChannelState W_sys hpos_sys α f,
          mcGNSChannelState W_sys hpos_sys α f⟫_ℂ =
          ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [← h1, hinner]; rfl
    have hle_norm : ‖mcGNSChannelState W_sys hpos_sys α f‖ ^ 2 ≤
        ‖W_sys 2 ![α, α] (schwartzStarRevProd 1 1 F₁ F₁)‖ := by
      rw [hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    exact hle_norm.trans ((hW_bd (schwartzStarRevProd 1 1 F₁ F₁)).trans
      ((mul_le_mul_of_nonneg_left hstar_le hCW_nn).trans_eq (by ring)))
  have hrt : ‖mcGNSChannelState W_sys hpos_sys α f‖ ≤ Real.sqrt (C_W * K_prod) * q_f := by
    have h1 := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hqf_nn] at h1
  exact hrt.trans (mul_le_mul_of_nonneg_right (by dsimp [C_α]; linarith) hqf_nn)

/-- **`IC-S3b` (`mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear`):**
    Upgrades `mcLoopPoly_rescaling_discharges_norm_bounds` (`MCTW1b` Part 3) to arbitrary
    Round-R9 linearly bounded `p_uv` (`∀ p, sys.p_chan (embedLoopPoly4D p) ≤
    c_p * (fullChanDim4D (embedLoopPoly4D p) + 1)`), eliminating `q_norm`, `hLoopPoly_norm_upper`,
    and `hLoopPoly_norm_lower` in favor of bare single-channel loop nonvanishing. -/
theorem mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R_rep : ContUnitaryRep G d)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (c_p : ℕ)
    (hp_loop_le : ∀ p : ClosedLoopPoly4D,
      sys.p_chan (embedLoopPoly4D p) ≤ c_p * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F)
    (hLoop_orth :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      ∀ (p : ClosedLoopPoly4D) (f : SchwartzMap Spacetime4 ℂ),
        ⟪mcGNSVacuum W_sys hpos_sys,
          mcGNSChannelState W_sys hpos_sys (embedLoopPoly4D p) f⟫_ℂ = 0)
    (hLoop_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      ∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
          mcGNSChannelState W_sys hpos_sys (embedLoopPoly4D p) f₀ ≠ 0) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    let ch := mcGNSChannelState W_sys hpos_sys
    let Ω_f := mcGNSVacuum W_sys hpos_sys
    ∃ (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ),
      (∀ p : ClosedLoopPoly4D, 0 < α_loop p) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∀ f : SchwartzMap Spacetime4 ℂ,
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
      (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D R_rep p →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          (Finset.Iic (q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1),
            q_norm * (fullChanDim4D (embedLoopPoly4D p) + 1))).sup
              (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖) := by
  intro W_sys hpos_sys ch Ω_f
  obtain ⟨q_norm, hq_bd⟩ := mcGNSChannelState_universal_seminorm_bound_of_p_uv_linear sys c_p
    (fun α ↦ ∃ p : ClosedLoopPoly4D, α = embedLoopPoly4D p)
    (fun α ⟨p, hp⟩ ↦ hp ▸ hp_loop_le p) hTimeRefl
  have hW0 : ∀ (αs : Fin 0 → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN 0) ℂ),
      W_sys 0 αs F = F 0 :=
    (boundaryDistOfTubeMixed_zero_and_shift (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)).1
  have hΩ_norm : ‖Ω_f‖ = 1 := mcGNSVacuum_norm W_sys hpos_sys hW0
  obtain ⟨α_loop, hα_pos, hup, hlo⟩ := loopPoly_schwartz_ball_rescaling R_rep Ω_f hΩ_norm q_norm
    (fun p ↦ ch (embedLoopPoly4D p)) hLoop_orth (fun p _ ↦ hq_bd (embedLoopPoly4D p) ⟨p, rfl⟩)
    hLoop_excited
  have hcoe_smul : ∀ (r : ℝ) (v : mcSeparableHilbert W_sys hpos_sys),
      ((r : ℝ) : ℂ) • v = r • v := fun r v ↦ algebraMap_smul ℂ r v
  refine ⟨q_norm, α_loop, hα_pos, fun p hp f hf ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hcoe_smul]; exact hup p hp f hf
  · obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hlo p hp
    refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
    · rw [hcoe_smul]; exact hvac
    · rw [hcoe_smul]; exact hnorm

/-- **`IC-S3c` (`identityCover_weyl_excited_of_reflPair_diff_pos`):**
    At the identity cover (`F_sc.wilsonPlaq = L.carrier.wilsonPlaq` and `β_sc m = β_G m`),
    discharges the universally quantified `∀ μ, ∀ S_mix, ∀ sys, ∀ hTimeRefl` GNS
    `hExcited_curvQuad_weyl` clause inside `Layer3BIdentityCoverClusterFreeHyp` from a single
    lattice magnetic-Weyl reflection-pair lower bound `hrefl_weyl` (`MCTW2` + `MCTW3` + `IB3`). -/
theorem identityCover_weyl_excited_of_reflPair_diff_pos
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ) (hν₀ : StrictMono ν₀)
    (hβ_eq : ∀ m : ℕ, β_sc m = twoLoopBetaSchedule G L β_cross δβ m)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (θ_sign : FullChannelIdx4D → ℝ)
    {R_w t_w v_w : ℝ} (hR_w : 0 < R_w) (ht_w : 0 < t_w) (hv_w : 0 < v_w)
    (f_w : SchwartzMap Spacetime4 ℂ)
    (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
    (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0)
    (hrefl_weyl :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let φ₁ := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
          (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
        let φ₂ := centredShiftScale F_sc.wilsonPlaq
          (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
          (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
        let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
          fun x U ↦ φ₁ x U - φ₂ x U
        v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
          (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
            (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (μ : ℕ → ℕ) (hμ : StrictMono μ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s) :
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
            ∑ μ' : Fin 4, ∑ ν' : Fin 4,
              c₂ μ' ν' • ch (embedTag4D (.stress2pp μ' ν')) f := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  let ν := fun k : ℕ ↦ ν₀ (μ k)
  have hν : StrictMono ν := hν₀.comp hμ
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
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = latticeChannelObs4D L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
        P_ctr α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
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
        (cube4 (N_lat m)),
      ymExpect4D_site_const (G := G) (N := cube4 (N_lat m)) L.carrier.wilsonPlaq (β_G m)
        (plaqCubeCellField L.carrier.wilsonPlaq) (plaqCubeCellField_shift L.carrier.wilsonPlaq) x,
      sub_self, mul_zero]
  have hprim0 := (mcMixCenteredRenormTower_primary_expect_eq_zero L.carrier F_faith.rep
    N_lat β_G base_renorm
    (fun m ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) a_lat m) (β_G m) (cube4 (N_lat m)))
    (fun m x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    hφ0_mean0).1
  have hctr_sym := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier F_faith.rep
    N_lat β_G base_renorm hZ_curv_symm hMix_symm
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun _ _ _ _ ↦ by unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun _ x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_shift := fun β k ↦ (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.1
  have hφ_sc_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N'_lat k))),
      Continuous (φ'_sc β k x) := fun β k x ↦ by
    unfold φ'_sc centredShiftScale
    exact continuous_const.mul
      (((idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv β (ν k)).1 x).sub
        continuous_const)
  let isWeyl2 : FullChannelIdx4D → Prop := fun α ↦
    α = embedTag4D (.curvQuad 0 1 2 3) ∨ α = embedTag4D (.curvQuad 0 2 3 1)
  let φ''_sc : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ := fun α k ↦
    @dite _ (isWeyl2 α) (Classical.propDecidable _) (fun _ ↦ φ'_sc α k) (fun _ ↦ φ'_G α k)
  have hφ''_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N'_lat k))),
      Continuous (φ''_sc β k x) := by
    intro β k x
    dsimp only [φ''_sc]
    split_ifs
    · exact hφ_sc_cont β k x
    · exact (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp (fun _ ↦ 1)
        hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.2.2 x
  have hφ''_eq_G_eventually : ∀ α : FullChannelIdx4D, ∀ᶠ k : ℕ in atTop,
      φ''_sc α k = φ'_G α k := by
    intro α
    dsimp only [φ''_sc]
    split_ifs with hα
    · filter_upwards [hν.tendsto_atTop.eventually
        (Filter.eventually_ge_atTop (idcSwitchLevel base_renorm α))] with k hk
      have hm0 : ymExpect4D G L.carrier.wilsonPlaq (β_G (ν k)) (cube4 (N_lat (ν k)))
          (latticeChannelObs4D L.carrier F_faith.rep N_lat
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j)))
            P_ctr α (ν k) 0) = 0 := by
        rcases hα with rfl | rfl <;> exact hprim0 _ (ν k) 0
      dsimp only [φ'_sc, a'_lat, N'_lat]
      rw [hplaq, hβ_eq (ν k),
        centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base_renorm p_uv hk hm0,
        ← hobs_eq_ν α k]
    · exact Eventually.of_forall fun _ ↦ rfl
  have hdiff_all : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (αs i) k) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ''_sc (αs i) k) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_all.mpr fun i : Fin n ↦ hφ''_eq_G_eventually (αs i)]
      with k hk
    have hfn : (fun i : Fin n ↦ φ''_sc (αs i) k) = fun i ↦ φ'_G (αs i) k := funext hk
    rw [hfn, hplaq, hβ_eq (ν k), sub_self]
  have hCurv_sym := curvQuad_channelState_symmetries_with_sub L.carrier F_faith.rep N'_lat a'_lat
    β'_G φ'_0pp renorm'
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_sym.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_sym.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_sym.2.2.2.1 i j k l (ν k_idx))
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign) S_mix hLat_mix
    (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl)
  have hmean_q1 : Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k)
      (cube4 (N'_lat k)) (φ'_G (embedTag4D (.curvQuad 0 1 2 3)) k 0)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hprim0 _ (ν k) 0).symm
  have hmean_q2 : Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k)
      (cube4 (N'_lat k)) (φ'_G (embedTag4D (.curvQuad 0 2 3 1)) k 0)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hprim0 _ (ν k) 0).symm
  have hrefl_weyl'' : ∀ᶠ k : ℕ in atTop,
      let φ_d : Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
        fun x U ↦ φ''_sc (embedTag4D (.curvQuad 0 1 2 3)) k x U -
          φ''_sc (embedTag4D (.curvQuad 0 2 3 1)) k x U
      v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
        (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc (ν k)) (cube4 (N'_lat k)) (a'_lat k) 2
          ![φ_d, φ_d]
          (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re := by
    filter_upwards [hν.tendsto_atTop.eventually hrefl_weyl] with k hk
    have hq1 : φ''_sc (embedTag4D (.curvQuad 0 1 2 3)) k =
        φ'_sc (embedTag4D (.curvQuad 0 1 2 3)) k := by
      dsimp only [φ''_sc]
      cases Classical.propDecidable (isWeyl2 (embedTag4D (.curvQuad 0 1 2 3))) with
      | isTrue _ => rfl
      | isFalse hno => exact absurd (Or.inl rfl) hno
    have hq2 : φ''_sc (embedTag4D (.curvQuad 0 2 3 1)) k =
        φ'_sc (embedTag4D (.curvQuad 0 2 3 1)) k := by
      dsimp only [φ''_sc]
      cases Classical.propDecidable (isWeyl2 (embedTag4D (.curvQuad 0 2 3 1))) with
      | isTrue _ => rfl
      | isFalse hno => exact absurd (Or.inr rfl) hno
    dsimp only; rw [hq1, hq2]; exact hk
  exact weyl_excited_of_cover_reflPair_diff_pos L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G hφ_G_shift φ''_sc hφ''_cont
    F_sc.continuous_wilsonPlaq sys hTimeRefl hLat_mix hdiff_all hmean_q1 hmean_q2
    (hCurv_sym.2.1 0 2 3 1) hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl''

/-- **`IC-S3d` (`dim_filtration_unbounded_of_strictly_diag_dominant_gram` — zero open
    hypotheses):**
    Combines `proper_and_nontrivial_power_sequences` (`MultiChannelGlaserBoostAndOPE4D`) with
    `linearIndependent_of_strictly_diag_dominant_gram` (`MCTW3` Part 2) to discharge
    `hDim_filtration_unbounded` from finite-dimensional 2-point Gram strict diagonal dominance on
    `properPlaqPowerWord` and `nontrivialLoopPowerPoly` (inferring operator-level
    `LinearIndependent` automatically from smeared-state `LinearIndependent`). -/
theorem dim_filtration_unbounded_of_strictly_diag_dominant_gram
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω_f : H) (ch : FullChannelIdx4D → SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (hgram : ∀ D : ℕ,
      ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
        (∀ i : Fin D,
          ⟪Ω_f, ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀⟫_ℂ = 0) ∧
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
              ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ <
            ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
        (∀ i : Fin D,
          ∑ j ∈ Finset.univ.erase i,
            ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
              ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ <
            ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) :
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
        LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i)) := by
  intro D
  obtain ⟨f₀, g₀, hvac, hdom_w, hdom_p⟩ := hgram D
  let w : Fin D → DisplacedPlaqMonomial4D := fun i ↦ properPlaqPowerWord (i.1 + D + 1)
  let p : Fin D → ClosedLoopPoly4D := fun i ↦ nontrivialLoopPowerPoly (i.1 + D + 1)
  have hpseq := fun i : Fin D ↦ proper_and_nontrivial_power_sequences L
    (show 1 ≤ i.1 + D + 1 by omega)
  have hli_wf : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) f₀) :=
    linearIndependent_of_strictly_diag_dominant_gram _ hdom_w
  have hli_pg : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i)) g₀) :=
    linearIndependent_of_strictly_diag_dominant_gram _ hdom_p
  have hli_w : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) := by
    rw [Fintype.linearIndependent_iff] at hli_wf ⊢
    intro c hc
    refine hli_wf c ?_
    have h0 := ContinuousLinearMap.ext_iff.mp hc f₀
    simpa only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, _root_.zero_apply] using h0
  have hli_p : LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) := by
    rw [Fintype.linearIndependent_iff] at hli_pg ⊢
    intro c hc
    refine hli_pg c ?_
    have h0 := ContinuousLinearMap.ext_iff.mp hc g₀
    simpa only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, _root_.zero_apply] using h0
  refine ⟨w, p, fun _ ↦ f₀, fun i ↦ (hpseq i).1, fun i ↦ (hpseq i).2.1, fun i ↦ ⟨?_, ?_⟩,
    hvac, hli_w, hli_p, hli_wf⟩
  · dsimp only [w]; rw [(hpseq i).2.2.1]; omega
  · dsimp only [p]; rw [(hpseq i).2.2.2]; omega

/-- **`IC-S3e` (`mcGNSChannelState_vac_orthog_of_hmean0`):**
    Discharges GNS vacuum orthogonality `⟪Ω_f, ch α f⟫_ℂ = 0` across all channels
    `α : FullChannelIdx4D` and all Schwartz test functions `f` directly from lattice zero-mean
    centering `hmean0` (`#1` of `Layer3BIdentityCoverClusterFreeHyp`). -/
theorem mcGNSChannelState_vac_orthog_of_hmean0
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ : ℕ → ℝ) (K ν₀ : ℕ → ℕ) (_hν₀ : StrictMono ν₀)
    (base_renorm : CurvatureRenormTower4D)
    (hmean0 :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (α : FullChannelIdx4D) (m : ℕ),
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0)
    (θ_sign : FullChannelIdx4D → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (μ : ℕ → ℕ) (_hμ : StrictMono μ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K
        (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
          (twoLoopBetaSchedule G L β_cross δβ) base_renorm)
        (fun k : ℕ ↦ ν₀ (μ k)) S_mix)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    (α : FullChannelIdx4D) (f : SchwartzMap Spacetime4 ℂ) :
    let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
      (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
      (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
    ⟪mcGNSVacuum W_sys hpos_sys, mcGNSChannelState W_sys hpos_sys α f⟫_ℂ = 0 := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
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
    fun β k ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' β k
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun _ _ _ _ ↦ by unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun _ x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_shift := fun β k ↦ (latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k).2.1
  have hmean0_α : Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
      (φ'_G α k 0)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      dsimp only [φ'_G]
      rw [latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
        (fun j ↦ rescaledCubeField L.carrier
          (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k]
      exact (hmean0 α (ν k)).symm
  exact ((mcGNSChannelState_vac_orthog_and_pos_norm_from_lattice L.carrier.wilsonPlaq
    L.carrier.wilsonPlaq N'_lat a'_lat β'_G β'_G φ'_G hφ_G_shift φ'_G
    (canonicalWickPhaseInr θ_sign) (canonicalWickPhaseInr_norm θ_sign) S_mix hLat_mix
    (fun _ _ _ ↦ tendsto_const_nhds.congr fun _ ↦ (sub_self _).symm)
    (mcSystemTubeKernel sys hTimeRefl)
    (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
    (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
    (mcSystemTubeKernel_bridge sys hTimeRefl)
    (mcSystemBoundaryDist_borchersPosDef sys hTimeRefl) θ_sign sys.hmc_os.1).1
    α hmean0_α).2.2 f

end SpectralAndLoopDischarges


/-! ## Section 4 (`IC-S4` & `IC-C5`): Direct Cluster-Free Reduction, Loop/Weyl/Noether-Reduced
    Identity-Cover Bundle, and Simply-Connected Clay-Complete Route -/

section MasterReductionAndRoute

/-- **`IC-S4a` (`clusterFree_of_kroneckerSectors_shiftRefl_weyl_and_gram`):**
    Direct reduction into `Layer3BIdentityCoverClusterFreeHyp` keeping Wall-3B.1 conjuncts
    `#1–#13, #40, #44–#46` byte-identical while discharging:
    - `θ_sign` + `SectorIdx`..`M_cso4` (`14` data and `22` algebraic conjuncts via
      `kroneckerSectorPackage_laws` over arbitrary `(Higher, higherRank, higherEmbed)`),
    - `#16 hrefl_sc_asymp` from site-shifted reflection `v_refl` on `idcRawField` (`IC-S1d` +
      `centredShiftScale_shift_cellRefl0` + `mcJointWeibull_shell_and_e0prime_of_annulus_mgf`),
    - `hExcited_curvQuad_weyl` from `hrefl_weyl` (`IC-S3c`),
    - `⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0` in `hPoly_excited` and `hDim_filtration_unbounded`
      from `hmean0` + strict Gram diagonal dominance `hgram` (`IC-S3d` + `IC-S3e`). -/
theorem clusterFree_of_kroneckerSectors_shiftRefl_weyl_and_gram
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (hν₀ : StrictMono ν₀)
    (hβ_eq : ∀ m : ℕ, β_sc m = twoLoopBetaSchedule G L β_cross δβ m)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (toBasis : FullChannelIdx4D →
      ((Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ))
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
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
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hmean0 :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (α : FullChannelIdx4D) (m : ℕ),
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0)
    (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (hψ_bdd :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        |ψ_sc α m 0 U| ≤ B_raw α m)
    (hweib_joint :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
              (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (hshift_refl_raw :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ α : FullChannelIdx4D, ∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          θ_sign α * ψ_sc α m (cellRefl0 x) (reflLinkConfig0 U) =
            ψ_sc α m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) U)
    (hToBasis_basis :
      let basisChan := kroneckerBasisEmbed higherEmbed
      ∀ u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s),
        toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta :
      let basisChan := kroneckerBasisEmbed higherEmbed
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ (α : FullChannelIdx4D)
        (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
        u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let basisChan := kroneckerBasisEmbed higherEmbed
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
    (hrot_sc_mc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let basisChan := kroneckerBasisEmbed higherEmbed
      let D_so4 := kroneckerD_so4 higherRank
      ∀ (n : ℕ)
        (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv (basisChan (us i))))
                (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0))
    (hward_G :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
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
    (h0mp :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    (hst :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (hw_floor :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
        ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
          (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ₁ := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
            let φ₂ := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
            let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
              fun x U ↦ φ₁ x U - φ₂ x U
            v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
                (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re)
    (hSpec_cf_core :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ (μ : ℕ → ℕ), StrictMono μ →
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
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ch (embedPoly4D w) f ≠ 0) ∧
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
            (1 / 2 : ℝ) ≤ ‖ch (embedLoopPoly4D p) f‖) ∧
        (∀ D : ℕ,
          ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
            (∀ i : Fin D,
              ∑ j ∈ Finset.univ.erase i,
                ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
                  ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ <
                ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
            (∀ i : Fin D,
              ∑ j ∈ Finset.univ.erase i,
                ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
                  ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ <
                ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) ∧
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
    (hr_base_pos : 0 < r_base)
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
    (hsite_ope_sc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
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
                |ε_ope m_idx|) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv (fun _ ↦ 1) c_weib
    B_raw hc_weib hB_nn hB_sub ψ_sc (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
  let φ_sc_cs : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (φ_sc_cs α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hshift_cs : ∀ α : FullChannelIdx4D, ∀ᶠ m : ℕ in atTop,
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        θ_sign α * φ_sc_cs α m (cellRefl0 x) (reflLinkConfig0 U) =
          φ_sc_cs α m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) U := by
    intro α
    filter_upwards [hshift_refl_raw α] with m hm x U
    exact centredShiftScale_shift_cellRefl0 (charPlaq_conj G F_sc.rep) (charPlaq_inv G F_sc.rep)
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) (β_sc m) (θ_sign α) (hpkg.2.1 α)
      (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) (ψ_sc α m)
      (fun y w W ↦ (hraw_laws α m).2.1 y w W) hm x U
  have hrefl_sc_asymp := hrefl_sc_asymp_of_shift_refl_and_shell_bound (twoLoopTorusSide M₁ K)
    (twoLoopSpacing ℓ_conf M₁) β_sc (twoLoopSpacing_properties hℓ hM₁).1
    (twoLoopSpacing_properties hℓ hM₁).2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
    (continuous_charPlaq G F_sc.rep) φ_sc_cs hφ_sc_cont θ_sign v_refl _ huv.2.1 hshift_cs
  obtain ⟨hR_w, ht_w, hv_w, hf_w_bdd, hf_w_pos, hrefl_weyl⟩ := hw_floor
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank, kroneckerBasisEmbed higherEmbed,
    .scalar, idx0, .pseudo, idx0, .stress, equivStress16, .curv, equivCurv256, toBasis,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint,
    hpkg.1, hpkg.2.1, hrefl_sc_asymp,
    hpkg.2.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2.1, hpkg.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.1,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hpkg.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hrot_sc_mc, hward_G, h0mp, hst, ?_, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩
  intro μ hμ S_mix hLat_mix sys hTimeRefl
  have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
    hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
  have hweyl := identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
    β_cross δβ β_sc K ν₀ hν₀ hβ_eq base_renorm p_uv hZ_curv_symm hMix_symm θ_sign
    hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl S μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨hPoly_ne, hLoop_up, hLoop_lo_raw, hgram_raw, hLoc_noether⟩ :=
    hSpec_cf_core μ hμ S_mix hLat_mix sys hTimeRefl
  refine ⟨hweyl, fun w hw ↦ ?_, hLoop_up, fun p hp ↦ ?_, ?_, hLoc_noether⟩
  · obtain ⟨R, hR, f, hf, hne⟩ := hPoly_ne w hw
    exact ⟨R, hR, f, hf, hvac_orth (embedPoly4D w) f, hne⟩
  · obtain ⟨R, hR, f, hf, hsem, hnorm⟩ := hLoop_lo_raw p hp
    exact ⟨R, hR, f, hf, hsem, hvac_orth (embedLoopPoly4D p) f, hnorm⟩
  · refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L _ _ fun D ↦ ?_
    obtain ⟨f₀, g₀, hdw, hdp⟩ := hgram_raw D
    exact ⟨f₀, g₀, fun i ↦ hvac_orth _ f₀, hdw, hdp⟩

/-- **Wall-3B.2 Reduced Identity-Cover Bundle (`Layer3BIdentityCoverSpecSO4ReducedHyp`):**
    Preserves Wall-3B.1 conjuncts `#1–#13, #40, #44–#46` byte-identical to
    `Layer3BIdentityCoverClusterFreeHyp`, while retiring:
    - `q_norm : ℕ` (eliminated via `IC-S3a` from `c_p_uv : ℕ` bounding `p_uv (embedLoopPoly4D p)`),
    - `hLoopPoly_norm_upper` and `hLoopPoly_norm_lower` (retired via `IC-S3b` + `IC-S3e` to bare
      single-channel loop nonvanishing),
    - `⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0` in `hPoly_excited` (automatic from `hmean0` via `IC-S3e`),
    - `hExcited_curvQuad_weyl` (retired via `IC-S3c` to lattice reflection-pair floor `hrefl_weyl`),
    - `r = 0 ∨ s = 0` vacuum edges of `hLocal_noether` (restricted to `1 ≤ r → 1 ≤ s` via `MCTA3`).
-/
def Layer3BIdentityCoverSpecSO4ReducedHyp
    {G : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_p_uv : ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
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
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
    (r_base : ℝ)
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
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base_renorm
    let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
    let ψ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
        (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
    (∀ (α : FullChannelIdx4D) (m : ℕ),
      ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₁ K m))
        (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
          (fun j ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
            (twoLoopBetaSchedule G L β_cross δβ j)
            (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0) ∧
    z_tr ≠ 0 ∧
    Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr) ∧
    (∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m) ∧
    (∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d') ∧
    0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
    (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m) ∧
    (∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m)) ∧
    (∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
      0 < δ → δ ≤ r_UV →
      ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
        let M_m := twoLoopTorusSide M₁ K m
        let a_m := twoLoopSpacing ℓ_conf M₁ m
        let R_m := uvAnnulusRadius δ a_m
        ∀ σ : Fin n → Site4D (cube4 M_m),
          (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
          ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
            (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
            MeasurableSet G_joint ∧
            (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
            (∀ i : Fin n, ∀ U ∈ G_joint,
              |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                  (ψ_sc (αs i) m) (σ i) U| ≤
                c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                  (Y i U) ^ (L_weib (αs i))) ∧
            Integrable
              (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
              (linkHaar4D G (cube4 M_m)) ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
            ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
              (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
              C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
    (∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
    (∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t) ∧
    (∀ α : FullChannelIdx4D, θ_sign α = 1 ∨ θ_sign α = -1) ∧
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
    (∀ u : Σ s : SectorIdx, Fin (secDim s),
      toBasis (basisChan u) = Finsupp.single u 1) ∧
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
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      D_so4 s 1 i j = if i = j then 1 else 0) ∧
    (∀ (s : SectorIdx) (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (i j : Fin (secDim s)),
      D_so4 s (R₁ * R₂) i j = ∑ m : Fin (secDim s), D_so4 s R₁ i m * D_so4 s R₂ m j) ∧
    (∀ (s : SectorIdx) (i j : Fin (secDim s)),
      Continuous (fun R : Matrix.specialOrthogonalGroup (Fin 4) ℝ ↦ D_so4 s R i j)) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secScalar R idxScalar idxScalar = 1) ∧
    (∀ R : Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      D_so4 secPseudo R idxPseudo idxPseudo = 1) ∧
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
              (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re) ∧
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
              (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re) ∧
    (∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
      ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
        (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
        ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let φ₁ := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.curvQuad 0 1 2 3)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
          let φ₂ := centredShiftScale F_sc.wilsonPlaq
            (c_amp (embedTag4D (.curvQuad 0 2 3 1)) *
              a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
            (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
          let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun x U ↦ φ₁ x U - φ₂ x U
          v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
            (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
              (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re) ∧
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
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
            ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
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
        (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
          ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
        let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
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

/-- **Wall-3B.2 Reduced Identity-Cover Hypothesis at the Lattice Limit.** -/
def Layer3BIdentityCoverSpecSO4ReducedAtLatticeLimitHyp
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
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-- **`IC-C5'` (`specSO4Reduced_of_kroneckerSectors_shiftRefl_and_gram`):**
    Combines `KroneckerSectorIdx Higher` (`IC-S2c`), site-shifted reflection `v_refl` (`IC-S1d` +
    `centredShiftScale_shift_cellRefl0` + `mcJointWeibull_shell_and_e0prime_of_annulus_mgf`),
    vacuum orthogonality (`IC-S3e`), and strict Gram diagonal dominance (`IC-S3d`) directly into
    `Layer3BIdentityCoverSpecSO4ReducedHyp`. -/
theorem specSO4Reduced_of_kroneckerSectors_shiftRefl_and_gram
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop) (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib p_uv : FullChannelIdx4D → ℕ) (c_p_uv : ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (toBasis : FullChannelIdx4D →
      ((Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)) →₀ ℝ))
    (v_refl : FullChannelIdx4D → Fin 4 → ℤ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
    (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hmean0 :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      ∀ (α : FullChannelIdx4D) (m : ℕ),
        ymExpect4D G L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₁ K m))
          (latticeChannelObs4D L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
            (fun j ↦ rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
              (twoLoopBetaSchedule G L β_cross δβ j)
              (cube4 (twoLoopTorusSide M₁ K j))) P_ctr α m 0) = 0)
    (hz_tr_ne : z_tr ≠ 0)
    (hZ_tr_lim : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (hZ_curv_symm : ∀ (i j k l : Fin 4) (m : ℕ),
      base_renorm.Z_curvQuad j i k l m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad i j l k m = base_renorm.Z_curvQuad i j k l m ∧
      base_renorm.Z_curvQuad k l i j m = base_renorm.Z_curvQuad i j k l m)
    (hMix_symm : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      base_renorm.curvQuadMix j i k l m b a c d' = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix i j l k m a b d' c = base_renorm.curvQuadMix i j k l m a b c d' ∧
      base_renorm.curvQuadMix k l i j m c d' a b = base_renorm.curvQuadMix i j k l m a b c d')
    (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (hc_weib : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    (hB_nn : ∀ (α : FullChannelIdx4D) (m : ℕ), 0 ≤ B_raw α m)
    (hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / twoLoopSpacing ℓ_conf M₁ m))
    (hψ_bdd :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        |ψ_sc α m 0 U| ≤ B_raw α m)
    (hweib_joint :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j → δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
            ∃ (G_joint : Set (Link4D (cube4 M_m) → G))
              (Y : Fin n → (Link4D (cube4 M_m) → G) → ℝ),
              MeasurableSet G_joint ∧
              (∀ i : Fin n, ∀ U ∈ G_joint, 0 ≤ Y i U) ∧
              (∀ i : Fin n, ∀ U ∈ G_joint,
                |annulusCondCentred G F_sc.wilsonPlaq (β_sc m) M_m R_m
                    (ψ_sc (αs i) m) (σ i) U| ≤
                  c_weib (αs i) * ((R_m : ℝ)⁻¹) ^ (p_uv (αs i)) *
                    (Y i U) ^ (L_weib (αs i))) ∧
              Integrable
                (fun U ↦ wilsonBoltzmann4D F_sc.wilsonPlaq (β_sc m) U *
                  G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W)) U)
                (linkHaar4D G (cube4 M_m)) ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤ M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (hp_loop_le : ∀ p : ClosedLoopPoly4D,
      p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1))
    (hshift_refl_raw :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ α : FullChannelIdx4D, ∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          θ_sign α * ψ_sc α m (cellRefl0 x) (reflLinkConfig0 U) =
            ψ_sc α m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) U)
    (hToBasis_basis :
      let basisChan := kroneckerBasisEmbed higherEmbed
      ∀ u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s),
        toBasis (basisChan u) = Finsupp.single u 1)
    (hToBasis_theta :
      let basisChan := kroneckerBasisEmbed higherEmbed
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ (α : FullChannelIdx4D)
        (u : Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s)),
        u ∈ (toBasis α).support → θ_sign (basisChan u) = θ_sign α)
    (hToBasis_lat_eq :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let basisChan := kroneckerBasisEmbed higherEmbed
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
    (hrot_sc_mc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let basisChan := kroneckerBasisEmbed higherEmbed
      let D_so4 := kroneckerD_so4 higherRank
      ∀ (n : ℕ)
        (us : Fin n → Σ s : KroneckerSectorIdx Higher, Fin (kroneckerSecDim higherRank s))
        (R : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        Tendsto (fun m : ℕ ↦
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * a_m⁻¹ ^ (p_uv (basisChan (us i))))
                (β_sc m) (cube4 M_m) (ψ_sc (basisChan (us i)) m))
              (offDiagO4N n ⟨R.1, R.2.1⟩ F).1 -
            ∑ js : (∀ i : Fin n, Fin (kroneckerSecDim higherRank (us i).1)),
              ((∏ i : Fin n, D_so4 (us i).1 R (js i) (us i).2 : ℝ) : ℂ) *
                latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
                  (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                    (1 * a_m⁻¹ ^ (p_uv (basisChan ⟨(us i).1, js i⟩)))
                    (β_sc m) (cube4 M_m) (ψ_sc (basisChan ⟨(us i).1, js i⟩) m)) F.1)
          atTop (𝓝 0))
    (hward_G :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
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
    (h0mp :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_0mp : 0 < R_0mp) (ht_0mp : 0 < t_0mp), 0 < v_0mp ∧
        ∃ (hf_0mp_bdd : ∀ v : Spacetime4, f_0mp v ≠ 0 → euclidNormSq4 v ≤ R_0mp ^ 2)
          (hf_0mp_pos : ∀ v : Spacetime4, f_0mp v ≠ 0 → t_0mp ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D .pseudoscalar0mp)))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D .pseudoscalar0mp) m)
            v_0mp ≤ θ_sign (embedTag4D .pseudoscalar0mp) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_0mp hR_0mp t_0mp ht_0mp f_0mp hf_0mp_bdd hf_0mp_pos).1).re)
    (hst :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_st : 0 < R_st) (ht_st : 0 < t_st), 0 < v_st ∧
        ∃ (hf_st_bdd : ∀ v : Spacetime4, f_st v ≠ 0 → euclidNormSq4 v ≤ R_st ^ 2)
          (hf_st_pos : ∀ v : Spacetime4, f_st v ≠ 0 → t_st ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ_m := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.stress2pp 0 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.stress2pp 0 1)) m)
            v_st ≤ θ_sign (embedTag4D (.stress2pp 0 1)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st hf_st_bdd hf_st_pos).1).re)
    (hw_floor :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEmbed
      ∃ (hR_w : 0 < R_w) (ht_w : 0 < t_w), 0 < v_w ∧
        ∃ (hf_w_bdd : ∀ v : Spacetime4, f_w v ≠ 0 → euclidNormSq4 v ≤ R_w ^ 2)
          (hf_w_pos : ∀ v : Spacetime4, f_w v ≠ 0 → t_w ≤ v 0),
          ∀ᶠ m : ℕ in atTop,
            let M_m := twoLoopTorusSide M₁ K m
            let a_m := twoLoopSpacing ℓ_conf M₁ m
            let φ₁ := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 1 2 3))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 1 2 3)) m)
            let φ₂ := centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (embedTag4D (.curvQuad 0 2 3 1))))
              (β_sc m) (cube4 M_m) (ψ_sc (embedTag4D (.curvQuad 0 2 3 1)) m)
            let φ_diff : Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
              fun x U ↦ φ₁ x U - φ₂ x U
            v_w ≤ θ_sign (embedTag4D (.curvQuad 0 1 2 3)) *
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2 ![φ_diff, φ_diff]
                (reflPairOffDiag R_w hR_w t_w ht_w f_w hf_w_bdd hf_w_pos).1).re)
    (hSpec_gram :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let θ_sign := kroneckerThetaSign higherEmbed
      ∀ (μ : ℕ → ℕ), StrictMono μ →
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
        let ms := mcGNSState W_sys hpos_sys
        (∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
          ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
            ch (embedPoly4D w) f ≠ 0) ∧
        (∀ p : ClosedLoopPoly4D, IsNontrivialClosedLoopPoly4D L.carrier.rep p →
          ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
            (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧
            ch (embedLoopPoly4D p) f₀ ≠ 0) ∧
        (∀ D : ℕ,
          ∃ (f₀ g₀ : SchwartzMap Spacetime4 ℂ),
            (∀ i : Fin D,
              ∑ j ∈ Finset.univ.erase i,
                ‖⟪ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀,
                  ch (embedPoly4D (properPlaqPowerWord (j.1 + D + 1))) f₀⟫_ℂ‖ <
                ‖ch (embedPoly4D (properPlaqPowerWord (i.1 + D + 1))) f₀‖ ^ 2) ∧
            (∀ i : Fin D,
              ∑ j ∈ Finset.univ.erase i,
                ‖⟪ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀,
                  ch (embedLoopPoly4D (nontrivialLoopPowerPoly (j.1 + D + 1))) g₀⟫_ℂ‖ <
                ‖ch (embedLoopPoly4D (nontrivialLoopPowerPoly (i.1 + D + 1))) g₀‖ ^ 2)) ∧
        (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
          ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
    (hr_base_pos : 0 < r_base)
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
    (hsite_ope_sc :
      have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      ∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
        (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) → (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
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
                |ε_ope m_idx|) :
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv K hK_top
    β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv (fun _ ↦ 1) c_weib
    B_raw hc_weib hB_nn hB_sub ψ_sc (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
  let φ_sc_cs : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (twoLoopTorusSide M₁ K m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (x : Site4D (cube4 (twoLoopTorusSide M₁ K m))), Continuous (φ_sc_cs α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hshift_cs : ∀ α : FullChannelIdx4D, ∀ᶠ m : ℕ in atTop,
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        θ_sign α * φ_sc_cs α m (cellRefl0 x) (reflLinkConfig0 U) =
          φ_sc_cs α m (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) U := by
    intro α
    filter_upwards [hshift_refl_raw α] with m hm x U
    exact centredShiftScale_shift_cellRefl0 (charPlaq_conj G F_sc.rep) (charPlaq_inv G F_sc.rep)
      (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) (β_sc m) (θ_sign α) (hpkg.2.1 α)
      (idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_refl α)) (ψ_sc α m)
      (fun y w W ↦ (hraw_laws α m).2.1 y w W) hm x U
  have hrefl_sc_asymp := hrefl_sc_asymp_of_shift_refl_and_shell_bound (twoLoopTorusSide M₁ K)
    (twoLoopSpacing ℓ_conf M₁) β_sc (twoLoopSpacing_properties hℓ hM₁).1
    (twoLoopSpacing_properties hℓ hM₁).2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2
    (continuous_charPlaq G F_sc.rep) φ_sc_cs hφ_sc_cont θ_sign v_refl _ huv.2.1 hshift_cs
  let idx0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, B_raw, θ_sign,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank, kroneckerBasisEmbed higherEmbed,
    .scalar, idx0, .pseudo, idx0, .stress, equivStress16, .curv, equivCurv256, toBasis,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hp_loop_le,
    hpkg.1, hpkg.2.1, hrefl_sc_asymp,
    hpkg.2.2.1, hpkg.2.2.2.1, hpkg.2.2.2.2.1, hpkg.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.1,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hpkg.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpkg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hrot_sc_mc, hward_G, h0mp, hst, hw_floor, ?_, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  intro μ hμ S_mix hLat_mix sys hTimeRefl
  have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
    hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨hPoly_ne, hLoop_ne, hgram_raw, hLoc_noether_exc⟩ :=
    hSpec_gram μ hμ S_mix hLat_mix sys hTimeRefl
  refine ⟨hPoly_ne, hLoop_ne, ?_, hLoc_noether_exc⟩
  refine dim_filtration_unbounded_of_strictly_diag_dominant_gram L _ _ fun D ↦ ?_
  obtain ⟨f₀, g₀, hdw, hdp⟩ := hgram_raw D
  exact ⟨f₀, g₀, fun i ↦ hvac_orth _ f₀, hdw, hdp⟩

private def fullLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ) : FullChannelIdx4D → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl p)) => α_loop p
  | .inr (.inr (.inr _)) => 1

private lemma fullLoopRescale_ics_pos {α_loop : ClosedLoopPoly4D → ℝ}
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) :
    ∀ α : FullChannelIdx4D, 0 < fullLoopRescale_ics α_loop α
  | .inl _ => one_pos
  | .inr (.inl _) => one_pos
  | .inr (.inr (.inl p)) => hα_pos p
  | .inr (.inr (.inr _)) => one_pos

private def cprodRescale_ics (α_loop : ClosedLoopPoly4D → ℝ) {n : ℕ}
    (αs : Fin n → FullChannelIdx4D) : ℝ :=
  ∏ i, fullLoopRescale_ics α_loop (αs i)

private lemma cprodRescale_ics_pos {α_loop : ClosedLoopPoly4D → ℝ}
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) {n : ℕ}
    (αs : Fin n → FullChannelIdx4D) :
    0 < cprodRescale_ics α_loop αs :=
  Finset.prod_pos fun i _ ↦ fullLoopRescale_ics_pos hα_pos (αs i)

private lemma cprodRescale_ics_tag (α_loop : ClosedLoopPoly4D → ℝ) {n : ℕ}
    (ts : Fin n → CurvatureChannelTag4D) :
    cprodRescale_ics α_loop (fun i ↦ embedTag4D (ts i)) = 1 :=
  Finset.prod_eq_one fun _ _ ↦ rfl

private def renormLoopRescale_ics (renorm : CurvatureRenormTower4D)
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p) :
    CurvatureRenormTower4D :=
  { renorm with
    Z_loopPoly := fun p k ↦ α_loop p * renorm.Z_loopPoly p k
    hZ_loopPoly_pos := fun p k ↦ mul_pos (hα_pos p) (renorm.hZ_loopPoly_pos p k) }

private def schwingerLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
  ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • S_mix n αs

private def tubeLoopRescale_ics (α_loop : ClosedLoopPoly4D → ℝ)
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D) (ζ : Fin m → Fin 4 → ℂ) : ℂ :=
  ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * tubeFn m αs ζ

private lemma latticeMixedSiteCorr_const_mul_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (y : SpacetimeN n) :
    latticeMixedSiteCorr s β N a n (fun i x U ↦ c i * φs i x U) y =
      (∏ i : Fin n, c i) * latticeMixedSiteCorr s β N a n φs y := by
  unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
  have hprod : (fun U : Link4D N → G ↦ ∏ i : Fin n,
        c i * φs i (idxSite N (cellIdx a n y i)) U) =
      fun U ↦ (∏ i : Fin n, c i) * ∏ i : Fin n, φs i (idxSite N (cellIdx a n y i)) U :=
    funext fun _ ↦ Finset.prod_mul_distrib
  rw [hprod, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]

private lemma latticeMixedSchwinger_const_mul_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (c : Fin n → ℝ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β N a n (fun i x U ↦ c i * φs i x U) F =
      ((∏ i : Fin n, c i : ℝ) : ℂ) * latticeMixedSchwinger s β N a n φs F := by
  rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [latticeMixedSiteCorr_const_mul_ics, Complex.ofReal_mul]
  ring

private lemma rescaled_schwinger_and_tube_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub β_sub : ℕ → ℝ)
    (φ_sub : ∀ k : ℕ, Site4D (cube4 (N_sub k)) → (Link4D (cube4 (N_sub k)) → G) → ℝ)
    (renorm : CurvatureRenormTower4D)
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (wickPhase_inr : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D → ℂ)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (a_sub k) n
          (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs r) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn m αs))
    (hBridge : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) * S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeFn m αs (wickDiff m x))
    (hEuclid_ward : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0) :
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k)) (a_sub k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
            (renormLoopRescale_ics renorm α_loop hα_pos) (αs i) k) F_s.1)
        atTop (𝓝 (schwingerLoopRescale_ics α_loop S_mix n αs F_s))) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D)
      (F_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), F_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∏ i : Fin (m + 1), fullWickPhase4D wickPhase_inr (αs i)) *
          schwingerLoopRescale_ics α_loop S_mix (m + 1) αs F_s =
        ∫ x : SpacetimeN (m + 1), F_s.1 x * tubeLoopRescale_ics α_loop tubeFn m αs (wickDiff m x)) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeLoopRescale_ics α_loop tubeFn m αs) (ForwardTubeSet m)) ∧
    (∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeLoopRescale_ics α_loop tubeFn m αs)) ∧
    (∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        schwingerLoopRescale_ics α_loop S_mix (m + 1)
          (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0) := by
  have hobs_sc_eq : ∀ (α : FullChannelIdx4D) (k : ℕ) (x : Site4D (cube4 (N_sub k)))
      (U : Link4D (cube4 (N_sub k)) → G),
      latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
          (renormLoopRescale_ics renorm α_loop hα_pos) α k x U =
        fullLoopRescale_ics α_loop α *
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm α k x U := by
    intro α k x U
    rcases α with t | w | p | p
    · change latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
        (renormLoopRescale_ics renorm α_loop hα_pos) (embedTag4D t) k x U = 1 * _
      rw [one_mul]; cases t <;> rfl
    · change _ = 1 * _; rw [one_mul]; rfl
    · dsimp only [latticeChannelObs4D, renormLoopRescale_ics, fullLoopRescale_ics]
      rw [mul_assoc]
    · change _ = 1 * _; rw [one_mul]; rfl
  refine ⟨fun n αs F_s ↦ ?_, fun m αs F_s hord ↦ ?_, fun m αs ↦ (hHolo m αs).const_mul _,
    fun m αs R hR ↦ ?_, fun m ξ₀ i₀ ν_dir G_s hord ↦ ?_⟩
  · have ht := (hLat_mix n αs F_s).const_mul ((cprodRescale_ics α_loop αs : ℝ) : ℂ)
    simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    refine ht.congr fun k ↦ ?_
    have hfn : (fun i : Fin n ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub
          (renormLoopRescale_ics renorm α_loop hα_pos) (αs i) k) =
        fun i x U ↦ fullLoopRescale_ics α_loop (αs i) *
          latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k x U :=
      funext fun i ↦ funext fun x ↦ funext fun U ↦ hobs_sc_eq (αs i) k x U
    rw [hfn]
    exact (latticeMixedSchwinger_const_mul_ics L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
      (a_sub k) n (fun i ↦ fullLoopRescale_ics α_loop (αs i))
      (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub φ_sub renorm (αs i) k) F_s.1).symm
  · simp only [schwingerLoopRescale_ics, tubeLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    have hmul : (fun x : SpacetimeN (m + 1) ↦
          F_s.1 x * (((cprodRescale_ics α_loop αs : ℝ) : ℂ) * tubeFn m αs (wickDiff m x))) =
        fun x ↦ ((cprodRescale_ics α_loop αs : ℝ) : ℂ) *
          (F_s.1 x * tubeFn m αs (wickDiff m x)) :=
      funext fun _ ↦ by ring
    rw [hmul, integral_const_mul, ← hBridge m αs F_s hord]; ring
  · obtain ⟨C, M, p, hC, hB⟩ := hPoly m αs R hR
    have hpos := cprodRescale_ics_pos hα_pos αs
    refine ⟨cprodRescale_ics α_loop αs * C, M, p, mul_nonneg hpos.le hC, fun ζ hζ him ↦ ?_⟩
    dsimp [tubeLoopRescale_ics]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (mul_le_mul_of_nonneg_left (hB ζ hζ him) hpos.le).trans_eq (by ring)
  · let c_rest : ℝ := ∏ j ∈ Finset.univ.erase i₀, fullLoopRescale_ics α_loop (ξ₀ j)
    have hcp : ∀ μ : Fin 4,
        cprodRescale_ics α_loop (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir))) =
          c_rest := fun μ ↦ by
      dsimp [cprodRescale_ics, c_rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
      change 1 * _ = _; rw [one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [hcp, ← Finset.mul_sum, hEuclid_ward m ξ₀ i₀ ν_dir G_s hord, mul_zero]

private lemma rescaled_wightman_and_gns_ics
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (tubeFn : ∀ m : ℕ, (Fin (m + 1) → FullChannelIdx4D) → (Fin m → Fin 4 → ℂ) → ℂ)
    (hHolo : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeFn m αs) (ForwardTubeSet m))
    (hPoly : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeFn m αs))
    (hHolo_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      DifferentiableOn ℂ (tubeLoopRescale_ics α_loop tubeFn m αs) (ForwardTubeSet m))
    (hPoly_sc : ∀ (m : ℕ) (αs : Fin (m + 1) → FullChannelIdx4D),
      HasBoundedImTubePolyBound m (tubeLoopRescale_ics α_loop tubeFn m αs))
    (hpos_W : MCBorchersPosDef (boundaryDistOfTubeMixed tubeFn hHolo hPoly)) :
    let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
    let W_sc := boundaryDistOfTubeMixed (tubeLoopRescale_ics α_loop tubeFn) hHolo_sc hPoly_sc
    (∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sc n αs F = ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * W_sys n αs F) ∧
    Dense (Submodule.span ℂ
      (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
        Set.range (((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs)) :
      Set (mcSeparableHilbert W_sys hpos_W)) ∧
    (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
      (R : ℝ) (hR : 0 < R)
      (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
      (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
      ⟪(((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W r αs)
          (schwartzProdOfCpt r R f hR hf),
        (((cprodRescale_ics α_loop βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs)
          (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
        W_sc (r + s) (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs)
          (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))) := by
  intro W_sys W_sc
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  have hW_sc_eq : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F : SchwartzMap (SpacetimeN n) ℂ),
      W_sc n αs F = ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * W_sys n αs F := by
    intro n αs F
    rcases n with _ | m
    · dsimp [cprodRescale_ics]; rw [Fin.prod_univ_zero, Complex.ofReal_one, one_mul]; rfl
    · have hL := (boundaryDistOfTubeMixed_zero_and_shift (tubeLoopRescale_ics α_loop tubeFn)
        hHolo_sc hPoly_sc).2.1 m αs timeAxisEta timeAxisEta_mem_forwardCone4D F
      have hR := (hbdry.2.1 m αs timeAxisEta timeAxisEta_mem_forwardCone4D F).const_mul
        ((cprodRescale_ics α_loop αs : ℝ) : ℂ)
      refine tendsto_nhds_unique hL (hR.congr fun ε ↦ ?_)
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [tubeLoopRescale_ics]; ring)
  refine ⟨hW_sc_eq, ?_, fun r s αs βs R hR f g hf hg ↦ ?_⟩
  · have hsub : Submodule.span ℂ
          (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
            Set.range (mcGNSState W_sys hpos_W n αs)) ≤
        Submodule.span ℂ
          (⋃ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
            Set.range (((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs)) := by
      refine Submodule.span_le.mpr ?_
      rintro v hv
      rcases Set.mem_iUnion.mp hv with ⟨n, hv⟩
      rcases Set.mem_iUnion.mp hv with ⟨αs, hv⟩
      rcases hv with ⟨F, rfl⟩
      have hcne : ((cprodRescale_ics α_loop αs : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (cprodRescale_ics_pos hα_pos αs).ne'
      have heq : mcGNSState W_sys hpos_W n αs F =
          (((cprodRescale_ics α_loop αs : ℝ) : ℂ)⁻¹) •
            ((((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs) F) := by
        rw [_root_.smul_apply, smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [heq]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨αs, ⟨F, rfl⟩⟩⟩
    exact (mcGNSState_dense W_sys hpos_W).mono (SetLike.coe_subset_coe.mpr hsub)
  · simp only [_root_.smul_apply]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      mcGNSState_inner W_sys hpos_W r s αs βs R hR f g hf hg, hW_sc_eq, ← mul_assoc]
    have hcp_app : cprodRescale_ics α_loop (Fin.append (fun k : Fin r ↦ αs (Fin.rev k)) βs) =
        cprodRescale_ics α_loop αs * cprodRescale_ics α_loop βs := by
      dsimp [cprodRescale_ics]; rw [Fin.prod_univ_add]; congr 1
      · simpa only [Fin.append_left, Fin.revPerm_apply] using
          Equiv.prod_comp (Fin.revPerm (n := r)) (fun k : Fin r ↦ fullLoopRescale_ics α_loop (αs k))
      · exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.append_right]
    rw [hcp_app, Complex.ofReal_mul]

private lemma rescaled_ope_bounds_ics
    {E_ope : OPERemainderExponent4D}
    (α_loop : ClosedLoopPoly4D → ℝ) (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (r_base : ℝ)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (twoPointRad : ℝ → ℝ)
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
            fun w ↦ (twoPointRad (euclidNorm4 w) : ℂ)
          else offScalarIdentityC a b
        ‖S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
          (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
              S_mix n γs F_spec +
            ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
              S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
          remConst a b K_ord n γs x₀ δ_spec g *
            ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
              (euclidNorm4 z) ^ (E_ope.M K_ord)) :
    let resc := fullLoopRescale_ics α_loop
    let wilsonC_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → Spacetime4 → ℂ := fun a b K_ord k z ↦
      (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z
    let ampBound_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
        Fin K_ord → ℝ := fun a b K_ord k ↦
      (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k
    let remConst_sc : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
        (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ :=
      fun a b K_ord n γs x₀ δ_spec g ↦
        cprodRescale_ics α_loop γs * remConst a b K_ord n γs x₀ δ_spec g
    (∀ (a b : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
      0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
      ‖wilsonC_sc a b K_ord k z‖ ≤
        ampBound_sc a b K_ord k *
          (euclidNorm4 z) ^
            ((fullChanDim4D (opeBasis a b K_ord k) : ℝ) -
              (fullChanDim4D (embedTag4D a) : ℝ) -
              (fullChanDim4D (embedTag4D b) : ℝ)) *
          (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a b K_ord k)) ∧
    (∀ (a b : CurvatureChannelTag4D) (K_ord n : ℕ) (γs : Fin n → FullChannelIdx4D)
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
          fun w ↦ (twoPointRad (euclidNorm4 w) : ℂ)
        else offScalarIdentityC a b
      ‖schwingerLoopRescale_ics α_loop S_mix (n + 2)
          (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix n γs F_spec +
          ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix (n + 1)
              (Fin.cons (opeBasis a b K_ord k) γs) F_center)‖ ≤
        remConst_sc a b K_ord n γs x₀ δ_spec g *
          ((∫ u : Spacetime4, ‖f_left u‖) * (∫ v : Spacetime4, ‖f_right v‖)) *
            (euclidNorm4 z) ^ (E_ope.M K_ord)) := by
  intro resc wilsonC_sc ampBound_sc remConst_sc
  refine ⟨fun a b K_ord k z hz0 hz_le ↦ ?_,
    fun a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center hδ hz0 hz_le hρ0 h4ρ
      hρ_pow hfl hfr hgj hgij hFab hFsp hFct ↦ ?_⟩
  · have hrp : 0 < resc (opeBasis a b K_ord k) :=
      fullLoopRescale_ics_pos hα_pos (opeBasis a b K_ord k)
    change ‖(((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le)]
    exact (mul_le_mul_of_nonneg_left (hWilsonC_power_log_bound a b K_ord k z hz0 hz_le)
      (inv_nonneg.mpr hrp.le)).trans_eq
      ((mul_assoc _ _ _).symm.trans (congrArg (fun t ↦ t * _) (mul_assoc _ _ _).symm))
  · intro cid
    have hrem := hOPE_remainder a b K_ord n γs x₀ z δ_spec ρ f_left f_right g F_ab F_spec F_center
      hδ hz0 hz_le hρ0 h4ρ hρ_pow hfl hfr hgj hgij hFab hFsp hFct
    have hcp2 : cprodRescale_ics α_loop (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) =
        cprodRescale_ics α_loop γs := by
      dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]
      change 1 * (1 * _) = _; rw [one_mul, one_mul]
    have hcp1 : ∀ k : Fin K_ord,
        (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
          ((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) =
          ((cprodRescale_ics α_loop γs : ℝ) : ℂ) := fun k ↦ by
      dsimp [cprodRescale_ics, resc]
      rw [Fin.prod_univ_succ, Fin.cons_zero, Complex.ofReal_mul, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (fullLoopRescale_ics_pos hα_pos _).ne',
        Complex.ofReal_one, one_mul]
      simp_rw [Fin.cons_succ]
    have hdiff_eq :
        schwingerLoopRescale_ics α_loop S_mix (n + 2)
          (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
        (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix n γs F_spec +
          ∑ k : Fin K_ord, wilsonC_sc a b K_ord k z * (∫ v : Spacetime4, f_right v) *
            schwingerLoopRescale_ics α_loop S_mix (n + 1)
              (Fin.cons (opeBasis a b K_ord k) γs) F_center) =
        ((cprodRescale_ics α_loop γs : ℝ) : ℂ) *
          (S_mix (n + 2) (Fin.cons (embedTag4D a) (Fin.cons (embedTag4D b) γs)) F_ab -
            (cid z * (∫ u : Spacetime4, f_left u) * (∫ v : Spacetime4, f_right v) *
                S_mix n γs F_spec +
              ∑ k : Fin K_ord, wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) := by
      simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul, wilsonC_sc]
      rw [hcp2]
      have hsum : (∑ k : Fin K_ord,
            ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)) =
          ((cprodRescale_ics α_loop γs : ℝ) : ℂ) * ∑ k : Fin K_ord, wilsonC a b K_ord k z *
            (∫ v : Spacetime4, f_right v) *
            S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z) *
              (∫ v : Spacetime4, f_right v) *
              (((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center)
            = ((((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) *
                ((cprodRescale_ics α_loop (Fin.cons (opeBasis a b K_ord k) γs) : ℝ) : ℂ)) *
              (wilsonC a b K_ord k z * (∫ v : Spacetime4, f_right v) *
                S_mix (n + 1) (Fin.cons (opeBasis a b K_ord k) γs) F_center) := by ring
          _ = _ := by rw [hcp1 k]
      rw [hsum]; ring
    have hcpos := cprodRescale_ics_pos hα_pos γs
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    dsimp [remConst_sc]
    exact (mul_le_mul_of_nonneg_left hrem hcpos.le).trans_eq (by ring)

private theorem buildRescaledClayComplete_ics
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
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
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
        have : NeZero (twoLoopTorusSide M₀ K (ν k)) :=
          ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) K (ν k)).ne'⟩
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
              ∑ μ : Fin 4, ∑ ν_idx : Fin 4,
                c₂ μ ν_idx • ch (embedTag4D (.stress2pp μ ν_idx)) f)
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
    (q_norm : ℕ) (α_loop : ClosedLoopPoly4D → ℝ)
    (hα_pos : ∀ p : ClosedLoopPoly4D, 0 < α_loop p)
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
          ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f -
            ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1)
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
          ⟪Ω_f, ((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f⟫_ℂ = 0 ∧
          (1 / 2 : ℝ) ≤ ‖((α_loop p : ℝ) : ℂ) • ch (embedLoopPoly4D p) f‖)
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
    (hLocal_noether_excited :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ms := mcGNSState W_sys hpos_sys
      ∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
        ∀ (αs : Fin r → FullChannelIdx4D) (βs : Fin s → FullChannelIdx4D)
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
    ∃ Q : ClayCompleteYangMills4D G L,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) ∧
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) := by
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
    fun _ _ _ _ ↦ by unfold φ_sub rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N_sub k))) (U : Link4D (cube4 (N_sub k)) → G),
      φ_sub k (x + v) (shiftConfig v U) = φ_sub k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hr_zero : Tendsto (fun k : ℕ ↦ ((1 : ℕ) : ℝ) * a_sub k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ha_zero
  have hφ_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))) (U V : Link4D (cube4 (N_sub k)) → G),
      (∀ e : Link4D (cube4 (N_sub k)), SiteNear4D (cube4 (N_sub k)) 1 x e.1 → U e = V e) →
      φ_sub k x U = φ_sub k x V :=
    fun _ x U V hUV ↦ by
      unfold φ_sub rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N_sub k))), Continuous (φ_sub k x) :=
    fun _ x ↦ cont_aff _ _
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
  let W_sys := boundaryDistOfTubeMixed tubeFn hHolo hPoly
  have hbdry := boundaryDistOfTubeMixed_zero_and_shift tubeFn hHolo hPoly
  let L_alg := mcLorentzAlg sys
  obtain ⟨hL_one, hL_mul, hL_vac, hL_shift, hL_form, hL_scalar⟩ :=
    mcLorentzAlg_laws sys hHolo hPoly hBridge
  obtain ⟨J_os, hJ_vac, hJ_time⟩ :=
    exists_mcSystemGNS_isometry_to_OSHilbertC sys hTimeRefl L_alg hL_one hL_form
  let resc : FullChannelIdx4D → ℝ := fullLoopRescale_ics α_loop
  have hresc_tag : ∀ t : CurvatureChannelTag4D, resc (embedTag4D t) = 1 := fun _ ↦ rfl
  have hresc_poly : ∀ w : DisplacedPlaqMonomial4D, resc (embedPoly4D w) = 1 := fun _ ↦ rfl
  have hresc_loop : ∀ p : ClosedLoopPoly4D, resc (embedLoopPoly4D p) = α_loop p := fun _ ↦ rfl
  obtain ⟨hLat_mix_sc, hBridge_sc, hHolo_sc, hPoly_sc, hEuclid_ward_sc⟩ :=
    rescaled_schwinger_and_tube_ics L F_faith N_sub a_sub β_sub φ_sub renorm α_loop hα_pos
      wickPhase_inr S_mix hLat_mix tubeFn hHolo hPoly hBridge hEuclid_ward
  obtain ⟨hW_sc_eq, hDense_sc, hInner_sc⟩ :=
    rescaled_wightman_and_gns_ics α_loop hα_pos tubeFn hHolo hPoly hHolo_sc hPoly_sc hpos_W
  let W_sc := boundaryDistOfTubeMixed (tubeLoopRescale_ics α_loop tubeFn) hHolo_sc hPoly_sc
  have hW_scal : ∀ n : ℕ, W_sys n (fun _ ↦ embedTag4D .scalar0pp) = core.wightman n := fun n ↦ by
    ext F
    cases n with
    | zero => exact (hbdry.1 _ F).trans (core.hWightman_zero F).symm
    | succ m =>
      have h1 := hbdry.2.1 m (fun _ ↦ embedTag4D .scalar0pp) timeAxisEta
        timeAxisEta_mem_forwardCone4D F
      have hk : tubeFn m (fun _ ↦ embedTag4D CurvatureChannelTag4D.scalar0pp) =
          tubeKernel hC₀ hlaws ho4 hreal m := hScalar m
      rw [hk] at h1
      exact tendsto_nhds_unique h1
        (core.hTube_wightman_boundary m timeAxisEta timeAxisEta_mem_forwardCone4D F)
  let H_full : SeparableComplexHilbert := mcSeparableHilbert W_sys hpos_W
  let Ω_full : H_full := mcGNSVacuum W_sys hpos_W
  have hΩ_norm : ‖Ω_full‖ = 1 := mcGNSVacuum_norm W_sys hpos_W hbdry.1
  have hex_iota := exists_mcGNSIotaCore W_sys hpos_W (embedTag4D .scalar0pp)
    hW_scal core.hWightman_shift core.hWightman_lorentz
    core.Ω core.wightmanState core.hState_zero core.hState_dense
    (fun r s F G_fn ↦ wightmanGNSState_inner_general
      (wightmanOfOffDiag hC₀ hlaws ho4 hreal)
      (wightmanOfOffDiag_borchersPosDef hC₀ hlaws ho4 hreal) r s F G_fn)
  let iotaCore : core.H →ₗᵢ[ℂ] H_full := Classical.choose hex_iota
  have hiota_spec := Classical.choose_spec hex_iota
  let U_full := mcGNSPoincare W_sys hpos_W hbdry.2.2 L_alg hL_form
  have hU_laws := mcGNSPoincare_laws W_sys hpos_W hbdry.2.2 L_alg
    hL_one hL_mul hL_vac hL_shift hL_form
  have hU_iota : ∀ (g : PoincareProper4D) (ψ : core.H),
      U_full g (iotaCore ψ) = iotaCore (core.U_poincare g ψ) := by
    intro g
    let M_L : core.H →L[ℂ] H_full := (U_full g).comp iotaCore.toContinuousLinearMap
    let M_R : core.H →L[ℂ] H_full := iotaCore.toContinuousLinearMap.comp (core.U_poincare g)
    have hgen_eq : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
        M_L (core.wightmanState r F) = M_R (core.wightmanState r F) := fun r F ↦ by
      change U_full g (iotaCore (core.wightmanState r F)) =
        iotaCore (core.U_poincare g (core.wightmanState r F))
      rw [← hiota_spec.2 r F, core.hState_poincare r g.a g.Λ F, ← hiota_spec.2 r _]
      change U_full g (mcGNSEmbed W_sys hpos_W
          (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩ F)) =
        mcGNSEmbed W_sys hpos_W (DFinsupp.single ⟨r, fun _ ↦ embedTag4D .scalar0pp⟩
          (schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)))
      rw [mcGNSPoincare_embed, hL_scalar g.Λ r F, mcBorchersShift_single]
    have hspan : ∀ x ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (core.wightmanState r)),
        M_L x = M_R x := fun x hx ↦
      Submodule.span_induction (p := fun y _ ↦ M_L y = M_R y)
        (fun v hv ↦ by rcases Set.mem_iUnion.mp hv with ⟨r, F, rfl⟩; exact hgen_eq r F)
        (by rw [map_zero, map_zero])
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hx
    intro ψ
    exact (isClosed_eq M_L.continuous M_R.continuous).closure_subset_iff.mpr hspan
      (core.hState_dense ψ)
  have hboch := bochnerMomMeasure_cone_and_shell_of_osIsometry
    (mcOSData sys.hmc_os) (mcOS_hcont sys.hmc_os) hgap_mc Ω_full hΩ_norm
    U_full hU_laws.1 hU_laws.2.1 hU_laws.2.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    J_os hJ_vac hJ_time
  let U_tube_full := poincareTubeOp U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
  have htube_laws := poincareTubeOp_laws_and_cp10 Ω_full U_full
    hU_laws.1 hU_laws.2.1 hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2
    hΔ_full_pos (fun v ↦ (hboch.1 v).1) hboch.2.1
  have htube_iota : ∀ (x y : Spacetime4) (ψ : core.H),
      U_tube_full x y (iotaCore ψ) = iotaCore (core.U_tube x y ψ) := fun x y ψ ↦
    poincareTubeOp_intertwines_isometry core.U_poincare core.hU_unitary core.hU_trans_cont
      U_full hU_laws.2.2.2.1 hU_laws.2.2.2.2.2.2 iotaCore (fun a v ↦ hU_iota ⟨a, 1⟩ v) x y ψ
  have hlor_tags := pseudoscalar_stress_curvQuad_lorentz_of_wick_so4
    tubeFn hHolo hPoly hPseudo hStress hCurv_so4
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
  let I_mc : MultiChannelContinuumInput4D L core F_faith.rep :=
    { renorm := renormLoopRescale_ics renorm α_loop hα_pos
      wickPhase_inr := wickPhase_inr
      hWickPhase_inr_norm := hWick_norm
      H_full := H_full
      Ω_full := Ω_full
      hΩ_full_norm := hΩ_norm
      iotaCore := iotaCore
      hΩ_full_eq := hiota_spec.1
      U_full := U_full
      hU_full_one := hU_laws.1
      hU_full_mul := hU_laws.2.1
      hU_full_vacuum := hU_laws.2.2.1
      hU_full_unitary := hU_laws.2.2.2.1
      hU_full_trans_cont := hU_laws.2.2.2.2.2.2
      hU_full_iota := hU_iota
      Δ_full := Δ_full
      hΔ_full_pos := hΔ_full_pos
      hΔ_full_le_core := hΔ_full_le
      hFourier_spec_all_full := hboch.2.2.1
      hFourier_spec_perp_full := hboch.2.2.2
      U_tube_full := U_tube_full
      hTube_full_real := htube_laws.1
      hTube_full_semigroup := htube_laws.2.1
      hTube_full_lorentz := fun Λ x y _ ↦ htube_laws.2.2.1 Λ x y
      hTube_full_massGap := htube_laws.2.2.2.1
      hTube_full_iota := htube_iota
      schwinger_mixed := schwingerLoopRescale_ics α_loop S_mix
      hSchwinger_scalar_eq := fun n ↦ by
        dsimp [schwingerLoopRescale_ics]
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), one_smul]
        exact sys.hScalar_eq n
      hSchwinger_mixed_shift := fun n αs a F_s ↦ by
        simp only [schwingerLoopRescale_ics, LinearMap.smul_apply, smul_eq_mul, sys.hmc_os.2.2.1]
      hLattice_origin_mixed := hLat_mix_sc
      tubeFn_mixed := tubeLoopRescale_ics α_loop tubeFn
      hTube_mixed_holo_on := hHolo_sc
      hTube_mixed_poly := hPoly_sc
      hTube_scalar_eq := fun m ↦ by
        funext ζ
        change ((cprodRescale_ics α_loop (fun _ : Fin (m + 1) ↦ embedTag4D .scalar0pp) : ℝ) : ℂ) *
            tubeFn m (fun _ ↦ embedTag4D .scalar0pp) ζ = core.tubeFn m ζ
        rw [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_mul]
        exact congrFun (hScalar m) ζ
      hTube_mixed_schwinger_bridge := hBridge_sc
      hLocality_mixed := fun n αs i hi F hF ↦ by
        have hcp : cprodRescale_ics α_loop (αs ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) =
            cprodRescale_ics α_loop αs :=
          Equiv.prod_comp (Equiv.swap i ⟨i.1 + 1, hi⟩) (fun k ↦ resc (αs k))
        rw [hW_sc_eq, hW_sc_eq, hcp, hLoc n αs i hi F hF]
      hPseudoscalar_lorentz := fun n Λ F ↦ by
        rw [hW_sc_eq, hW_sc_eq, cprodRescale_ics_tag α_loop (fun _ ↦ .pseudoscalar0mp),
          Complex.ofReal_one, one_mul, one_mul]
        exact hlor_tags.1 n Λ F
      hStress1_lorentz := fun n γs hγs μ ν_idx Λ F ↦ by
        have hcp : ∀ a b : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp a b)) γs) = 1 :=
          fun a b ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun i _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs i with hi | hi <;> rw [hi] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp μ ν_idx)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ α : Fin 4, ∑ β : Fin 4, (Λ.mat α μ : ℂ) * (Λ.mat β ν_idx : ℂ) *
            W_sc (n + 1) (Fin.cons (embedTag4D (.stress2pp α β)) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.1 n γs hγs μ ν_idx Λ F
      hCurvQuad1_lorentz := fun n γs hγs i j k l Λ F ↦ by
        have hcp : ∀ a b c d' : Fin 4,
            cprodRescale_ics α_loop (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) = 1 :=
          fun a b c d' ↦ by
            dsimp [cprodRescale_ics]; rw [Fin.prod_univ_succ, Fin.cons_zero]
            change 1 * _ = 1; rw [one_mul]
            refine Finset.prod_eq_one fun r _ ↦ ?_
            rw [Fin.cons_succ]; rcases hγs r with hr | hr <;> rw [hr] <;> rfl
        change W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad i j k l)) γs)
            (schwartzLorentzN (n + 1) Λ F) =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d' : Fin 4,
            (Λ.mat a i : ℂ) * (Λ.mat b j : ℂ) * (Λ.mat c k : ℂ) * (Λ.mat d' l : ℂ) *
              W_sc (n + 1) (Fin.cons (embedTag4D (.curvQuad a b c d')) γs) F
        dsimp only [W_sc]
        simp_rw [hW_sc_eq, hcp, Complex.ofReal_one, one_mul]
        exact hlor_tags.2.2 n γs hγs i j k l Λ F
      channelState := fun α ↦ ((resc α : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W α
      hState_scalar0pp := fun R hR f hf ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]
        rw [← mcGNSState_one_eq_channelState W_sys hpos_W (embedTag4D .scalar0pp) R hR f hf]
        have h1 : (![embedTag4D .scalar0pp] : Fin 1 → FullChannelIdx4D) =
            fun _ ↦ embedTag4D .scalar0pp := by funext i; fin_cases i; rfl
        rw [h1]; exact hiota_spec.2 1 _
      hState_chan_trans := fun α a f ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((resc α : ℝ) : ℂ) • v) (hU_laws.2.2.2.2.2.1 α a f)
      hState_chan_vacuum_inner := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_right, mcGNSChannelState_vacuum_inner W_sys hpos_W α R hR f hf, hW_sc_eq]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hState_chan_inner := fun α β R hR f g hf hg ↦ by
        simp only [_root_.smul_apply]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          mcGNSChannelState_inner W_sys hpos_W α β R hR f g hf hg, hW_sc_eq, ← mul_assoc]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_two, Complex.ofReal_mul]; rfl
      mixedState := fun n αs ↦
        ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • mcGNSState W_sys hpos_W n αs
      hMixedState_zero := fun αs F ↦ by
        simp only [cprodRescale_ics, Fin.prod_univ_zero, Complex.ofReal_one, one_smul]
        exact mcGNSState_zero W_sys hpos_W αs F
      hMixedState_scalar := fun n F ↦ by
        simp only [cprodRescale_ics_tag α_loop (fun _ ↦ .scalar0pp), Complex.ofReal_one, one_smul]
        exact hiota_spec.2 n F
      hMixedState_one := fun α R hR f hf ↦ by
        simp only [_root_.smul_apply]
        rw [mcGNSState_one_eq_channelState W_sys hpos_W α R hR f hf]
        dsimp [cprodRescale_ics]; rw [Fin.prod_univ_one]; rfl
      hMixedState_dense := hDense_sc
      hMixedState_trans := fun n αs a F ↦ by
        simp only [_root_.smul_apply, map_smul]
        exact congrArg (fun v ↦ ((cprodRescale_ics α_loop αs : ℝ) : ℂ) • v)
          (hU_laws.2.2.2.2.1 n αs a F)
      hMixedState_inner := hInner_sc
      hCurvQuad_antisymm_left := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.1 i j k l
      hCurvQuad_antisymm_right := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.1 i j k l
      hCurvQuad_pair_symm := fun i j k l ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hCurv.2.2 i j k l
      hExcited_curvQuad_weyl := by
        obtain ⟨i, j, k, l, R, hR, f, hf, hvac, hne⟩ := hExcited_curvQuad_weyl
        refine ⟨i, j, k, l, R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · intro c₀ c₁ c₂
          simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne c₀ c₁ c₂
      hParity_orthog := fun f g ↦ by
        simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hPar f g
      hExcited_scalar0pp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExc0pp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_pseudoscalar0mp := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_pseudoscalar0mp
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hExcited_stress01 := by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hExcited_stress01
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_tag, Complex.ofReal_one, one_smul]; exact hne
      hPoly_excited := fun w hw ↦ by
        obtain ⟨R, hR, f, hf, hvac, hne⟩ := hPoly_excited w hw
        refine ⟨R, hR, f, hf, ?_, ?_⟩
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac
        · simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hne
      q_norm := q_norm
      hLoopPoly_norm_upper := fun p hp f hf ↦ by
        simp only [_root_.smul_apply, hresc_loop p]; exact hLoopPoly_norm_upper p hp f hf
      hLoopPoly_norm_lower := fun p hp ↦ by
        obtain ⟨R, hR, f, hsupp, hsem, hvac, hnorm⟩ := hLoopPoly_norm_lower p hp
        refine ⟨R, hR, f, hsupp, hsem, ?_, ?_⟩
        · simp only [_root_.smul_apply, hresc_loop p]; exact hvac
        · simp only [_root_.smul_apply, hresc_loop p]; exact hnorm
      hDim_filtration_unbounded := fun D ↦ by
        obtain ⟨w, p, f, hw, hp, hdim, hvac, hli_w, hli_p, hli_wf⟩ := hDim_filtration_unbounded D
        refine ⟨w, p, f, hw, hp, hdim, ?_, ?_, ?_, ?_⟩
        · intro i; simp only [hresc_poly, Complex.ofReal_one, one_smul]; exact hvac i
        · have heq : (fun i : Fin D ↦ ((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_w
        · let u_l : Fin D → ℂˣ := fun i ↦
            Units.mk0 ((α_loop (p i) : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (hα_pos (p i)).ne')
          have heq : (fun i : Fin D ↦ ((resc (embedLoopPoly4D (p i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i))) =
              fun i ↦ u_l i • mcGNSChannelState W_sys hpos_W (embedLoopPoly4D (p i)) :=
            funext fun _ ↦ rfl
          rw [heq]; exact hli_p.units_smul u_l
        · have heq : (fun i : Fin D ↦ (((resc (embedPoly4D (w i)) : ℝ) : ℂ) •
                mcGNSChannelState W_sys hpos_W (embedPoly4D (w i))) (f i)) =
              fun i ↦ mcGNSChannelState W_sys hpos_W (embedPoly4D (w i)) (f i) :=
            funext fun i ↦ by rw [hresc_poly, Complex.ofReal_one, one_smul]
          exact heq ▸ hli_wf }
  let jw1 := buildMultiChannelFieldSystem4D I_mc
  let cp10 := forwardTubeHolomorphy_of_groundedCore_and_fullTube N_sub hN_pos a_sub ha_pos
    ha_zero hIR β_sub hβ_pos hβ_top φ_sub hφ_gauge hφ_shift (fun _ ↦ 1) hr_zero hφ_loc hφ_cont
    S hconv_G hC₀ hlaws ho4 hreal hEuclid hgap jw1 htube_laws.2.2.2.2.1 htube_laws.2.2.2.2.2
  have hW_div := wightman_stress_div_zero_of_euclid_ward
    wickPhase_inr (schwingerLoopRescale_ics α_loop S_mix) (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc hEuclid_ward_sc
  have hW_symm := wightman_stress_symm_of_lattice_origin L.carrier F_faith.rep N_sub a_sub β_sub
    φ_sub (renormLoopRescale_ics renorm α_loop hα_pos) wickPhase_inr
    (schwingerLoopRescale_ics α_loop S_mix) hLat_mix_sc (tubeLoopRescale_ics α_loop tubeFn)
    hHolo_sc hPoly_sc hBridge_sc
  have hAnom_sc : ∀ f : SchwartzMap Spacetime4 ℂ,
      (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ μ)) f) =
        ((-z_tr : ℝ) : ℂ) • jw1.channelState (jw1.embedTag .scalar0pp) f := fun f ↦ by
    have hch : ∀ t : CurvatureChannelTag4D, jw1.channelState (jw1.embedTag t) =
        mcGNSChannelState W_sys hpos_W (embedTag4D t) := fun t ↦ by
      change ((resc (embedTag4D t) : ℝ) : ℂ) • mcGNSChannelState W_sys hpos_W (embedTag4D t) = _
      rw [hresc_tag, Complex.ofReal_one, one_smul]
    simp only [hch]
    exact hAnom.2 f
  have hStress00_nonzero : ∃ f : SchwartzMap Spacetime4 ℂ,
      jw1.channelState (jw1.embedTag (.stress2pp 0 0)) f ≠ 0 :=
    stress00_nonzero_of_trace_anomaly jw1 hAnom.1 hAnom_sc
  have hSchw1_core : ∀ f₁ : OffDiagSchwartzSubmodule 1, core.schwinger 1 f₁ = 0 :=
    fun f₁ ↦ (hSchw1_zero f₁).trans (zero_mul _)
  have hCons_state : ∀ (ν_dir : Fin 4) (f : SchwartzMap Spacetime4 ℂ),
      HasDerivAt (fun s : ℝ ↦ ∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
        jw1.channelState (jw1.embedTag (.stress2pp μ ν_dir))
          (SchwartzMap.compSubConstCLM ℂ (s • basisVec4 μ) f)) 0 0 :=
    (stressMatrixElem_and_state_conserved_of_borchers jw1
      (stressBorchersOp_conserved_of_wightman jw1 hW_div)).1
  have hNoether_pair := (local_noether_vacuum_edges_discharged jw1 hSchw1_core hCons_state
    hAnom_sc).2.2.2 (fun r s hr hs αs βs _ hR₀ f g hf hg ν_dir ↦ by
      dsimp only
      simp_rw [stressBorchersOp_apply_mixedState, P_borchers_apply_mixedState]
      have hcp_cons : cprodRescale_ics α_loop
          (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) = cprodRescale_ics α_loop βs :=
        (Fin.prod_univ_succ (fun i : Fin (s + 1) ↦
          resc ((Fin.cons (embedTag4D (CurvatureChannelTag4D.stress2pp 0 ν_dir)) βs :
            Fin (s + 1) → FullChannelIdx4D) i))).trans (one_mul _)
      have ht := (hLocal_noether_excited r s hr hs αs βs hR₀ f g hf hg ν_dir).const_mul
        (((cprodRescale_ics α_loop αs : ℝ) : ℂ) * ((cprodRescale_ics α_loop βs : ℝ) : ℂ))
      have hR_eq : (((cprodRescale_ics α_loop αs : ℝ) : ℂ) *
            ((cprodRescale_ics α_loop βs : ℝ) : ℂ)) *
          ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • mcGNSState W_sys hpos_W s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ⟪jw1.mixedState r αs (schwartzProdOfCpt r _ f hR₀ hf),
            Complex.I • jw1.mixedState s βs
              (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ := by
        have h2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
                mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              Complex.I • (((cprodRescale_ics α_loop βs : ℝ) : ℂ) • mcGNSState W_sys hpos_W s βs
                (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                  (schwartzProdOfCpt s _ g hR₀ hg)))⟫_ℂ =
            ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
              ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
                Complex.I • mcGNSState W_sys hpos_W s βs
                  (schwartzDirDerivCLM (fun _ : Fin s ↦ basisVec4 ν_dir)
                    (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
          rw [smul_comm, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        exact (mul_assoc _ _ _).trans h2.symm
      rw [hR_eq] at ht
      refine ht.congr fun R_idx ↦ ?_
      have hR2 : ⟪((cprodRescale_ics α_loop αs : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
            ((cprodRescale_ics α_loop (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs) : ℝ) : ℂ) •
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ =
          ((cprodRescale_ics α_loop αs : ℝ) : ℂ) * (((cprodRescale_ics α_loop βs : ℝ) : ℂ) *
            ⟪mcGNSState W_sys hpos_W r αs (schwartzProdOfCpt r _ f hR₀ hf),
              mcGNSState W_sys hpos_W (s + 1) (Fin.cons (embedTag4D (.stress2pp 0 ν_dir)) βs)
                (schwartzCons (canonicalSpatialCutoffSeq R_idx)
                  (schwartzProdOfCpt s _ g hR₀ hg))⟫_ℂ) := by
        rw [hcp_cons, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      exact (mul_assoc _ _ _).trans hR2.symm)
  let jw3 := buildConservedStressTensorClause4D_reehSchlieder jw1 cp10 hSchw1_core hW_symm
    hW_div hAnom.1 hAnom_sc hStress00_nonzero hNoether_pair
  obtain ⟨hWilsonC_sc, hOPE_rem_sc⟩ :=
    rescaled_ope_bounds_ics α_loop hα_pos S_mix r_base opeBasis
      (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal) offScalarIdentityC wilsonC logPower ampBound
      hWilsonC_power_log_bound remConst hOPE_remainder
  let jw4 := reconstruct_jw4_from_wilson_ope (base := base) (jw1 := jw1) (jw2 := jw2_af)
    r_base hr_base_pos opeBasis offScalarIdentityC
    (fun a b K_ord k z ↦ (((resc (opeBasis a b K_ord k))⁻¹ : ℝ) : ℂ) * wilsonC a b K_ord k z)
    logPower (fun a b K_ord k ↦ (resc (opeBasis a b K_ord k))⁻¹ * ampBound a b K_ord k)
    hWilsonC_sc
    (fun a b K_ord n γs x₀ δ_spec g ↦
      cprodRescale_ics α_loop γs * remConst a b K_ord n γs x₀ δ_spec g)
    hOPE_rem_sc
  let Q : ClayCompleteYangMills4D G L :=
    { toGroundedYangMills4D := base
      jw1_local_poly := jw1
      jw2_asymptotic_freedom := jw2_af
      jw3_stress_tensor := jw3
      jw4_wilson_ope := jw4
      cp10_tube_holo := cp10 }
  have hLieDim := faithfulGaugeCarrier_finrank_lieAlg_eq_carrierRange L F_faith
  have hglob1 := (mcSystemTubeKernel_hasGlobalTubePolyBound1 sys hTimeRefl).2.1
  let renorm_sc := renormLoopRescale_ics renorm α_loop hα_pos
  refine ⟨Q,
    ⟨{ L := L
       clay := Q
       hLieDim_eq := hLieDim
       faithfulLoopChan := embedAuxLoopPoly4D
       Z_faithfulLoop := renorm_sc.Z_auxLoop
       hZ_faithfulLoop_pos := renorm_sc.hZ_auxLoop_pos
       faithfulLoopMix := renorm_sc.auxLoopMix
       c_faithfulLoop := renorm_sc.c_auxLoop
       hPin_faithfulLoop := fun _ _ _ _ ↦ rfl }⟩,
    fun α β ↦ ?_⟩
  obtain ⟨C, M, p, hC, hB⟩ := hglob1 α β
  have hcpos := cprodRescale_ics_pos hα_pos ![α, β]
  refine ⟨cprodRescale_ics α_loop ![α, β] * C, M, p, mul_nonneg hcpos.le hC, fun ζ hζ ↦ ?_⟩
  change ‖((cprodRescale_ics α_loop ![α, β] : ℝ) : ℂ) * tubeFn 1 ![α, β] ζ‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
  exact (mul_le_mul_of_nonneg_left (hB ζ hζ) hcpos.le).trans_eq (by ring)

private lemma toBasis_schwinger_of_lat_eq_ics
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G : ℕ → ℝ)
    (φ'_G : FullChannelIdx4D → ∀ k : ℕ,
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ'_cont : ∀ (β : FullChannelIdx4D) (k : ℕ) (z : Site4D (cube4 (N'_lat k))),
      Continuous (φ'_G β k z))
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (SectorIdx : Type) (secDim : SectorIdx → ℕ)
    (basisChan : (Σ s : SectorIdx, Fin (secDim s)) ↪ FullChannelIdx4D)
    (toBasis : FullChannelIdx4D → ((Σ s : SectorIdx, Fin (secDim s)) →₀ ℝ))
    (hToBasis_eq : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U)
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (k_slot : Fin n)
    (F_s : OffDiagSchwartzSubmodule n) :
    S_mix n αs F_s =
      ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          S_mix n (Function.update αs k_slot (basisChan u)) F_s := by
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
  symm
  rw [latticeMixedSchwinger_apply_siteCorr]
  simp_rw [latticeMixedSchwinger_apply_siteCorr, ← integral_const_mul]
  have hint_u : ∀ u ∈ (toBasis (αs k_slot)).support,
      Integrable (fun x : SpacetimeN n ↦
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ)))
        volume := fun u _ ↦
    (integrable_schwartz_mul_mixedSiteCorr_ics L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
      (a'_lat k) n (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) F_s.1).const_mul _
  rw [← integral_finsetSum _ hint_u]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfac : (∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          (F_s.1 x * ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ))) =
      F_s.1 x * ∑ u ∈ (toBasis (αs k_slot)).support,
        ((toBasis (αs k_slot) u : ℝ) : ℂ) *
          ((latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x : ℝ) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac]; congr 1
  have hcorr_lin :
      latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ φ'_G (αs i) k) x =
        ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
            (fun i ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k) x := by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    let σ : Fin n → Site4D (cube4 (N'_lat k)) :=
      fun i ↦ idxSite (cube4 (N'_lat k)) (cellIdx (a'_lat k) n x i)
    have hprod_sum : (fun U : Link4D (cube4 (N'_lat k)) → G ↦ ∏ i : Fin n, φ'_G (αs i) k (σ i) U) =
        fun U ↦ ∑ u ∈ (toBasis (αs k_slot)).support, toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U := by
      funext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k_slot),
        hToBasis_eq k (αs k_slot) (σ k_slot) U, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U)
        (Finset.mem_univ k_slot), Function.update_self]
      congr 2
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hprod_sum]
    have hcont_t : ∀ u : Σ s : SectorIdx, Fin (secDim s),
        Continuous (fun U : Link4D (cube4 (N'_lat k)) → G ↦ toBasis (αs k_slot) u *
          ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := fun u ↦
      continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hφ'_cont _ k (σ i))
    have hexp_sum : ∀ (S_fin : Finset (Σ s : SectorIdx, Fin (secDim s))),
        ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
            (fun U ↦ ∑ u ∈ S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
          ∑ u ∈ S_fin, toBasis (αs k_slot) u *
            ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
              (fun U ↦ ∏ i : Fin n,
                φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) := by
      classical
      intro S_fin
      induction S_fin using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G L.carrier.continuous_wilsonPlaq
          (β'_G k) (cube4 (N'_lat k)) 0
      | @insert a S_fin ha ih =>
        have hfn_ins : (fun U ↦ ∑ u ∈ insert a S_fin, toBasis (αs k_slot) u *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U) =
            fun U ↦ (toBasis (αs k_slot) a *
              ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan a) i) k (σ i) U) +
              ∑ u ∈ S_fin, toBasis (αs k_slot) u *
                ∏ i : Fin n, φ'_G (Function.update αs k_slot (basisChan u) i) k (σ i) U :=
          funext fun _ ↦ Finset.sum_insert ha
        rw [hfn_ins, Finset.sum_insert ha,
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G L.carrier.continuous_wilsonPlaq
            (β'_G k) (cube4 (N'_lat k)) (hcont_t a)
            (continuous_finsetSum _ fun u _ ↦ hcont_t u),
          Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, ih]
    exact hexp_sum _
  rw [hcorr_lin, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Complex.ofReal_mul _ _

private lemma so3_scalar_pseudo_of_tensor_sys_ics
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {θ_sign : FullChannelIdx4D → ℝ}
    (sys : MCTensorSO4System S S_mix θ_sign)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2) :
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
      (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
    S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s := by
  let us : Fin 2 → Σ s : sys.SectorIdx, Fin (sys.secDim s) :=
    ![⟨sys.secScalar, sys.idxScalar⟩, ⟨sys.secPseudo, sys.idxPseudo⟩]
  have hus_chan : (fun k : Fin 2 ↦ sys.basisChan (us k)) =
      ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] := by
    funext k; fin_cases k
    · exact sys.hBasis_scalar
    · exact sys.hBasis_pseudo
  have hblk_eq : (⟨(so4BlockSO3 R).1, (so4BlockSO3 R).2.1⟩ : Matrix.orthogonalGroup (Fin 4) ℝ) =
      blockSO3Orthogonal R := Subtype.ext rfl
  have hcov := sys.hSchwinger_so4_basis 2 us (so4BlockSO3 R) F_s
  rw [hus_chan, hblk_eq] at hcov
  rw [hcov]
  let js₀ : ∀ i : Fin 2, Fin (sys.secDim (us i).1) := fun i ↦ (us i).2
  have huniq : ∀ js : (∀ i : Fin 2, Fin (sys.secDim (us i).1)), js = js₀ := by
    intro js; funext i; fin_cases i
    · exact sys.hSecScalar_dim (js 0)
    · exact sys.hSecPseudo_dim (js 1)
  rw [Finset.sum_eq_single js₀ (fun js _ hne ↦ (hne (huniq js)).elim)
    (fun hnot ↦ (hnot (Finset.mem_univ js₀)).elim)]
  have hprod1 : (∏ k : Fin 2, sys.D_so4 (us k).1 (so4BlockSO3 R) (js₀ k) (us k).2) = 1 := by
    rw [Fin.prod_univ_two]
    change sys.D_so4 sys.secScalar (so4BlockSO3 R) sys.idxScalar sys.idxScalar *
      sys.D_so4 sys.secPseudo (so4BlockSO3 R) sys.idxPseudo sys.idxPseudo = 1
    rw [sys.hD_scalar, sys.hD_pseudo, mul_one]
  rw [hprod1, Complex.ofReal_one, one_mul, hus_chan]

private lemma euclid_ward_of_lat_symDiv_ics
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (N'_lat : ℕ → ℕ) [∀ k : ℕ, NeZero (N'_lat k)]
    (a'_lat β'_G β'_sc : ℕ → ℝ)
    (ha'_pos : ∀ k : ℕ, 0 < a'_lat k)
    (ha'_zero : Tendsto a'_lat atTop (𝓝 0))
    (hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop)
    (φ'_0pp : ∀ k : ℕ, Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ)
    (hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x))
    (renorm' : CurvatureRenormTower4D)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hLat_mix : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) F_s.1)
        atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∀ᶠ k : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N'_lat k : ℝ) * a'_lat k / 4) →
        |latticeMixedSiteCorr L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k) n
          (fun i ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (αs i) k) y| ≤
          M_shell n αs δ)
    (hward' : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
      (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update
            (fun j ↦ latticeChannelObs4D L.carrier F_faith.rep N'_lat φ'_0pp renorm' (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0))
    (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D) (i₀ : Fin (m_ord + 1))
    (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)) :
    (∑ μ_dir : Fin 4,
      S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
        (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 := by
  have hw_iff := (euclid_stress_ward_iff_lattice_symDivStress_tendsto_zero
    (G_sc := G_sc) L.carrier F_faith.rep F_sc.wilsonPlaq N'_lat a'_lat β'_G β'_sc
    ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix M_shell hM_shell
    m_ord ξ₀ i₀ ν_dir G_s).2.1
  have hsum0 := hw_iff.mp (hward' m_ord ξ₀ i₀ ν_dir G_s)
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

/-- **`IC-S4b` (`layer3B_clayComplete_of_identityCover_specSO4Reduced`):**
    At the identity cover under cold boxes and `m ≤ K m`, discharges multi-channel clustering
    via `mc_meshContraction_twoLoop`, `q_norm` and `Z_loopPoly` rescaling via `IC-S3a`/`IC-S3b`,
    `hExcited_curvQuad_weyl` via `IC-S3c`, vacuum orthogonality via `IC-S3e`, and `r = 0 ∨ s = 0`
    Noether edges via `MCTA3`, inhabiting `ClayCompleteYangMills4D G L`,
    `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point `HasTubePolyBound 1`, and
    `MCTA4a` CFT / trace-anomaly exclusions. -/
theorem layer3B_clayComplete_of_identityCover_specSO4Reduced
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq) (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hδ_zero : Tendsto δβ atTop (𝓝 0))
    (β_sc : ℕ → ℝ) (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hmatch : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0 = β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ν₀ : ℕ → ℕ} (hν₀ : StrictMono ν₀)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (hconv_G : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        have : NeZero (twoLoopTorusSide M₁ K (ν₀ k)) :=
          ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K (ν₀ k)).ne'⟩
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
    (hSchw1_zero : ∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x))
    (hUrs : ∃ T₀ : SeparatedTestQuadruple4D, ursellCumulant4 S T₀ ≠ 0)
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
    (hΔ_ge : Real.log (20 / 17) / ℓ_conf ≤ Δ)
    (hspec : Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    ∃ Q : ClayCompleteYangMills4D G L,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) ∧
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo, idxPseudo,
    secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hp_loop_le, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G,
    ⟨hR_0mp, ht_0mp, hv_0mp, hf_0mp_bdd, hf_0mp_pos, hrefl_0mp⟩,
    ⟨hR_st, ht_st, hv_st, hf_st_bdd, hf_st_pos, hrefl_st⟩,
    ⟨hR_w, ht_w, hv_w, hf_w_bdd, hf_w_pos, hrefl_weyl⟩,
    hSpec_red, hr_base_pos, hWilsonC_power_log_bound, hsite_ope_sc⟩ := hspec
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  have : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  have : Fintype ↥(MonoidHom.id G).ker := (monoidHom_id_ker_finite G).fintype
  let P_ctr := mcMixCenteredRenormTower4D L.carrier N_lat β_G base_renorm
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
  have hc : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hβ_eq : ∀ m : ℕ, β_sc m = β_G m := fun m ↦ by
    rw [← hmatch m, hc, one_mul, add_zero]
  have hβ0 : ∀ m : ℕ, 0 ≤ β_sc m := fun m ↦ by
    rw [hβ_eq m]; exact ((twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 m).le
  have hθ_sq : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have ha_props := twoLoopSpacing_properties hℓ hM₁
  have hP := fun α m ↦ idcPartnerField_laws L F_sc F_faith hℓ M₁ β_cross δβ β_sc K
    base_renorm p_uv θ_sign hθ_sq B_raw hψ_bdd α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have := ha_props.1 m; have := hB_nn α m; positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m ≤ Real.exp (c / a_lat m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 2 (p_uv α)
      (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / a_lat m) =
        Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m
        = 2 * (a_lat m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / a_lat m) * Real.exp (c / 2 / a_lat m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr_zero_mesh : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add ha_props.2.2.2
    rw [add_zero] at h
    exact h.congr fun m ↦ by push_cast; ring
  let Δ_full : ℝ := Real.log (20 / 17) / ℓ_conf
  have hΔ_full_pos : 0 < Δ_full := div_pos (Real.log_pos (by norm_num)) hℓ
  let δ_mesh : ℝ := ℓ_conf / (M₁ : ℝ)
  have hδ_mesh : 0 < δ_mesh := div_pos hℓ (Nat.cast_pos.mpr hM₁)
  let K_mesh : (MCPChain FullChannelIdx4D →₀ ℝ) → ℝ := fun _ ↦ 0
  let S_seq_full : ℕ → ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun m ↦ latMixS (cube4 (N_lat m)) (charPlaq G F_sc.rep) (β_sc m) (a_lat m)
      (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv
        θ_sign α m)
  have hgapE_full : ∀ (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ), ∃ κ_m e_m : ℕ → ℝ,
      Tendsto e_m atTop (𝓝 0) ∧
      (∀ᶠ m : ℕ in atTop, κ_m m ≤ max (K_mesh x)
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) +
        e_m m) ∧
      (∀ᶠ m : ℕ in atTop,
        |mcForm (S_seq_full m) θ_sign x (mcShiftLin ((n : ℝ) * δ_mesh) x) -
            (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2| ≤
          κ_m m * Real.exp (-Δ_full * ((n : ℝ) * δ_mesh)) + e_m m) := by
    intro x n
    obtain ⟨e, he, hev⟩ := mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_sc hβ0 hcold
      (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ_sq
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ m + 1) hr_zero_mesh (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (1 * (a_lat m)⁻¹ ^ (p_uv α)) * B_raw α m) hBnd0 hBndsub
      (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
    have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by simpa using he.abs
    refine ⟨fun m ↦ max
        (mcForm (S_seq_full m) θ_sign x x -
          (mcForm (S_seq_full m) θ_sign x (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
      fun m ↦ |e m|, he', Eventually.of_forall fun m ↦ ?_, ?_⟩
    · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
    · filter_upwards [hev] with m hm
      exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv α m
  have hev_sw : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D),
      ∀ᶠ m : ℕ in atTop, ∀ i : Fin n, idcSwitchLevel base_renorm (αs i) ≤ m :=
    fun _ αs ↦ Filter.eventually_all.mpr fun i ↦ Filter.eventually_ge_atTop _
  let φ_tamed : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    latticeChannelObs4D L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr α m
  have hbridge1_loc : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε_loc₁ : ℕ → ℝ, Tendsto ε_loc₁ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y| ≤
            ε_loc₁ m + |(0 : ℝ)| * (a_lat m) ^ (-(0 : ℤ)) *
              (6 * ((0 : ℕ) : ℝ) ^ 4 * (Fintype.card (MonoidHom.id G).ker : ℝ) *
                Real.exp (-(freeAlphaSchedule 1 a_lat 0 m * (1 / 2)))) := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
    rw [sheetTamedCoverPlaq_monoidHom_id]; simp
  have hbridge2 : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
      ∃ ε₂ : ℕ → ℝ, Tendsto ε₂ atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
          |latticeMixedSiteCorr
              (sheetTamedCoverPlaq F_sc (MonoidHom.id G) L.carrier.wilsonPlaq (β_G m)
                (freeAlphaSchedule 1 a_lat 0 m))
              (β_G m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_tamed (αs i) m) y -
            latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
              (fun i ↦ centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m)) y| ≤ ε₂ m := by
    intro n αs _ _; refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    filter_upwards [hev_sw n αs] with m hm y _ _
    have hfam : (fun i : Fin n ↦ centredShiftScale F_sc.wilsonPlaq
          (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m)) (ψ_sc (αs i) m)) =
        fun i ↦ φ_tamed (αs i) m :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m]
        exact centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K base_renorm p_uv
          (hm i) (hmean0 (αs i) m)
    rw [sheetTamedCoverPlaq_monoidHom_id, hfam, hplaq, hβ_eq m, sub_self, abs_zero]
  have hdiff_refl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β_G m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m)) F_s.1 -
          latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 (N_lat m)) (a_lat m) n
            (fun i ↦ cellRefl0SymPartner (θ_sign (αs i))
              (centredShiftScale F_sc.wilsonPlaq
                (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m) (cube4 (N_lat m))
                (ψ_sc (αs i) m))) F_s.1)
        atTop (𝓝 0) := by
    intro n αs F_s; refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_sw n αs] with m hm
    have hfam : (fun i : Fin n ↦ cellRefl0SymPartner (θ_sign (αs i))
          (centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv (αs i))) (β_sc m)
            (cube4 (N_lat m)) (ψ_sc (αs i) m))) =
        fun i ↦ cellRefl0SymPartner (θ_sign (αs i)) (φ_tamed (αs i) m) :=
      funext fun i ↦ by
        rw [hplaq, hβ_eq m, centredShiftScale_idcRawField_eq L F_faith hℓ M₁ β_cross δβ K
          base_renorm p_uv (hm i) (hmean0 (αs i) m)]
    rw [hfam, hplaq, hβ_eq m, sub_self]
  obtain ⟨hC_ge1, μ, hμ, hν, S_mix, hLat_mix, hdiff_ν, hM_shell_ν, hS_scal, hReal_mix,
    hPerm_mix, hTimeRefl, hShell_growth, ⟨hmc_os, hgap_mc⟩⟩ :=
    subExpMGF_cover_to_quotient_schwinger_and_shell_growth F_sc (MonoidHom.id G) L F_faith hℓ
      hβc hδ_lo hδ_zero K hK_top hν₀ hC₀ S hlaws hconv_G ho4 hreal hEuclid hgap hSchw1_zero hUrs
      hc_AF hLat_af_ν₀ P_ctr β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁)
      hγ_lf hM_mgf hr_uv L_weib p_uv (fun _ ↦ 1) c_weib B_raw hc_weib hB_nn hB_sub ψ_sc
      (fun α m z ↦ (hraw_laws α m).1 z) (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
      (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hweib_joint
      one_pos 0 (fun _ ↦ 0) (fun _ ↦ 0) φ_tamed hbridge1_loc hbridge2 θ_sign hθ_sq
      hdiff_refl hrefl_sc_asymp hΔ_full_pos hδ_mesh K_mesh S_seq_full
      (fun n αs F_s ↦ hrefl_sc_asymp n αs F_s) hgapE_full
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
      Site4D (cube4 (N'_lat k)) → (Link4D (cube4 (N'_lat k)) → G) → ℝ :=
    fun α k ↦ centredShiftScale F_sc.wilsonPlaq
      (1 * (a'_lat k)⁻¹ ^ (p_uv α)) (β_sc (ν k)) (cube4 (N'_lat k)) (ψ_sc α (ν k))
  have hobs_eq_ν : ∀ (α : FullChannelIdx4D) (k : ℕ),
      φ'_G α k = φ_tamed α (ν k) :=
    fun α k ↦ latticeChannelObs4D_subseq L.carrier F_faith.rep N_lat
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))) P_ctr ν α k
  have hφ0_gauge : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (g : Site4D (cube4 (N'_lat k)) → G) (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ'_0pp k x U :=
    fun _ _ _ _ ↦ by unfold φ'_0pp rescaledCubeField aff; rw [plaqCubeCellField_gauge_inv L.carrier]
  have hφ0_shift : ∀ (k : ℕ) (x v : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_0pp k (x + v) (shiftConfig v U) = φ'_0pp k x U :=
    fun _ ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq)
  have hφ0_loc : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k)))
      (U V : Link4D (cube4 (N'_lat k)) → G),
      (∀ e : Link4D (cube4 (N'_lat k)), SiteNear4D (cube4 (N'_lat k)) 1 x e.1 → U e = V e) →
      φ'_0pp k x U = φ'_0pp k x V :=
    fun _ x U V hUV ↦ by
      unfold φ'_0pp rescaledCubeField aff
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV]
  have hφ0_cont : ∀ (k : ℕ) (x : Site4D (cube4 (N'_lat k))), Continuous (φ'_0pp k x) :=
    fun _ x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x
  have hφ_G_laws := fun β k ↦ latticeChannelObs4D_laws L.carrier F_faith.rep N'_lat φ'_0pp
    (fun _ ↦ 1) hφ0_gauge hφ0_shift hφ0_loc hφ0_cont renorm' β k
  have hToBasis_eq' : ∀ (k : ℕ) (α : FullChannelIdx4D) (z : Site4D (cube4 (N'_lat k)))
      (U : Link4D (cube4 (N'_lat k)) → G),
      φ'_G α k z U = ∑ u ∈ (toBasis α).support, toBasis α u * φ'_G (basisChan u) k z U := by
    intro k α z U; rw [hobs_eq_ν α k]; simp_rw [hobs_eq_ν _ k]; exact hToBasis_lat_eq (ν k) α z U
  have hToBasis_schwinger := toBasis_schwinger_of_lat_eq_ics L N'_lat a'_lat β'_G φ'_G
    (fun β k ↦ (hφ_G_laws β k).2.2.2) S_mix hLat_mix SectorIdx secDim basisChan toBasis
    hToBasis_eq'
  let sys := buildMCTensorSO4System_from_cover_so4_defect L.carrier.wilsonPlaq F_sc.wilsonPlaq
    N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G φ'_sc S S_mix θ_sign hmc_os hθ_tag hθ_dichot
    hS_scal hReal_mix hPerm_mix _ hC_ge1 p_uv hShell_growth hLat_mix hdiff_ν
    SectorIdx secDim basisChan secScalar idxScalar hSecScalar_dim hBasis_scalar secPseudo
    idxPseudo hSecPseudo_dim hBasis_pseudo secStress equivStress hBasis_stress secCurv equivCurv
    hBasis_curv toBasis hToBasis_basis hToBasis_theta hToBasis_schwinger D_so4 hD_one hD_mul
    hD_cont hD_scalar hD_pseudo hD_rot01_theta hD_so3_theta M_cso4 hM_holo_rot01 hM_scalar
    hM_pseudo hM_stress hM_curv hM_embedSO4
    (fun n us R F ↦ (hrot_sc_mc n us R F).comp hν.tendsto_atTop)
  have hSO3_sp := so3_scalar_pseudo_of_tensor_sys_ics sys
  have ha'_pos : ∀ k : ℕ, 0 < a'_lat k := fun k ↦ ha_props.1 (ν k)
  have ha'_zero : Tendsto a'_lat atTop (𝓝 0) := ha_props.2.2.2.comp hν.tendsto_atTop
  have hIR' : Tendsto (fun k : ℕ ↦ (N'_lat k : ℝ) * a'_lat k) atTop atTop :=
    (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2.comp hν.tendsto_atTop
  have hward_ν : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      Tendsto (fun k : ℕ ↦
        latticeMixedSchwinger L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k)) (a'_lat k)
          (m_ord + 1)
          (Function.update (fun j ↦ φ'_G (ξ₀ j) k) i₀
            (latRenormSymDivStress L.carrier F_faith.rep N'_lat φ'_0pp renorm'
              (a'_lat k) k ν_dir)) G_s.1)
        atTop (𝓝 0) := by
    intro m_ord ξ₀ i₀ ν_dir G_s
    refine ((hward_G m_ord ξ₀ i₀ ν_dir G_s).comp hν.tendsto_atTop).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; congr 2; funext j
    by_cases hj : j = i₀
    · subst hj; simp only [Function.update_self]; rfl
    · simp only [Function.update_of_ne hj]; exact (hobs_eq_ν (ξ₀ j) k).symm
  have hEuclid_ward : ∀ (m_ord : ℕ) (ξ₀ : Fin (m_ord + 1) → FullChannelIdx4D)
      (i₀ : Fin (m_ord + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m_ord + 1)),
      (∀ x : SpacetimeN (m_ord + 1), G_s.1 x ≠ 0 →
        ∀ j : Fin m_ord, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ_dir : Fin 4,
        S_mix (m_ord + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ_dir ν_dir)))
          (offDiagSlotDirDeriv (m_ord + 1) i₀ (basisVec4 μ_dir) G_s)) = 0 :=
    fun m_ord ξ₀ i₀ ν_dir G_s _ ↦
      euclid_ward_of_lat_symDiv_ics F_sc L F_faith N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k))
        ha'_pos ha'_zero hIR' φ'_0pp hφ0_cont renorm' S_mix hLat_mix _ hM_shell_ν hward_ν
        m_ord ξ₀ i₀ ν_dir G_s
  have hmean0_all : ∀ α : FullChannelIdx4D,
      Tendsto (fun k : ℕ ↦ ymExpect4D G L.carrier.wilsonPlaq (β'_G k) (cube4 (N'_lat k))
        (φ'_G α k 0)) atTop (𝓝 0) := fun α ↦
    tendsto_const_nhds.congr fun k ↦ by rw [hobs_eq_ν]; exact (hmean0 α (ν k)).symm
  have hExc_0mp := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D .pseudoscalar0mp)
    (hmean0_all (embedTag4D .pseudoscalar0mp)) hR_0mp ht_0mp hv_0mp f_0mp hf_0mp_bdd hf_0mp_pos
    (hν.tendsto_atTop.eventually hrefl_0mp)).2
  have hExc_st := (gns_channel_excited_of_cover_reflPair_twoPoint_pos L.carrier.wilsonPlaq
    F_sc.wilsonPlaq N'_lat a'_lat β'_G (fun k ↦ β_sc (ν k)) φ'_G (fun β k ↦ (hφ_G_laws β k).2.1)
    φ'_sc sys hTimeRefl hLat_mix hdiff_ν (embedTag4D (.stress2pp 0 1))
    (hmean0_all (embedTag4D (.stress2pp 0 1))) hR_st ht_st hv_st f_st hf_st_bdd hf_st_pos
    (hν.tendsto_atTop.eventually hrefl_st)).2
  have hExc_weyl := identityCover_weyl_excited_of_reflPair_diff_pos L F_sc F_faith hplaq hℓ M₁
    β_cross δβ β_sc K ν₀ hν₀ hβ_eq base_renorm p_uv hZ_curv_symm hMix_symm θ_sign
    hR_w ht_w hv_w f_w hf_w_bdd hf_w_pos hrefl_weyl S μ hμ S_mix hLat_mix sys hTimeRefl
  have hvac_orth := mcGNSChannelState_vac_orthog_of_hmean0 L F_faith ℓ_conf M₁ β_cross δβ K ν₀
    hν₀ base_renorm hmean0 θ_sign S μ hμ S_mix hLat_mix sys hTimeRefl
  obtain ⟨hPoly_ne, hLoop_exc, hDim_unb, hLoc_noether_exc⟩ :=
    hSpec_red μ hμ S_mix hLat_mix sys hTimeRefl
  have hPoly_exc :
      let W_sys := boundaryDistOfTubeMixed (mcSystemTubeKernel sys hTimeRefl)
        (mcSystemTubeKernel_differentiableOn sys hTimeRefl)
        (mcSystemTubeKernel_hasBoundedImTubePolyBound sys hTimeRefl)
      let hpos_sys := mcSystemBoundaryDist_borchersPosDef sys hTimeRefl
      let ch := mcGNSChannelState W_sys hpos_sys
      let Ω_f := mcGNSVacuum W_sys hpos_sys
      ∀ w : DisplacedPlaqMonomial4D, IsProperPlaqWord4D w →
        ∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
          (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
          ⟪Ω_f, ch (embedPoly4D w) f⟫_ℂ = 0 ∧ ch (embedPoly4D w) f ≠ 0 :=
    fun w hw ↦
      let ⟨R, hR, f, hf, hne⟩ := hPoly_ne w hw
      ⟨R, hR, f, hf, hvac_orth (embedPoly4D w) f, hne⟩
  obtain ⟨q_norm, α_loop, hα_pos, hLoop_up, hLoop_lo⟩ :=
    mcLoopPoly_rescaling_discharges_norm_bounds_of_p_uv_linear L.carrier.rep sys c_p_uv
      hp_loop_le hTimeRefl (fun p f ↦ hvac_orth (embedLoopPoly4D p) f) hLoop_exc
  let cid_G : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ := fun a b ↦
    if a = .scalar0pp ∧ b = .scalar0pp then
      fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
    else offScalarIdentityC a b
  have hOPE_rem := lattice_shortDistance_ope_of_siteCorr_ope_kernel F_sc L N'_lat a'_lat β'_G
    (fun k ↦ β_sc (ν k)) hIR' φ'_G φ'_sc S_mix hLat_mix hdiff_ν r_base opeBasis cid_G wilsonC
    C_ope (fun a b K_ord n γs x₀ z δ_spec ρ R_pkt hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow ↦ by
      obtain ⟨ε_m, hε_lim, hev_m⟩ := hsite_ope_sc a b K_ord n γs x₀ z δ_spec ρ R_pkt
        hδ hRp hz0 hz_le hρ0 h4ρ hρ_pow
      exact ⟨fun k ↦ ε_m (ν k), hε_lim.comp hν.tendsto_atTop, hν.tendsto_atTop.eventually hev_m⟩)
  have hctr_props := mcMixCenteredRenormTower_mix_and_sub_symmetries L.carrier
    F_faith.rep N_lat β_G base_renorm hZ_curv_symm hMix_symm
  obtain ⟨Q, hQF, hglob1⟩ := buildRescaledClayComplete_ics
    L F_faith hℓ hβc hδ_lo hδ_zero K hK_top hν hC₀ S hlaws
    (fun n F_s ↦ (hconv_G n F_s).comp hμ.tendsto_atTop) ho4 hEuclid hgap
    hUrs hc_AF
    (fun ε hε ↦ by
      obtain ⟨r₀, hr₀, haf⟩ := hLat_af_ν₀ ε hε
      exact ⟨r₀, hr₀, fun r hr0 hr_le {δ} hδ h4δ ↦
        hμ.tendsto_atTop.eventually (haf r hr0 hr_le hδ h4δ)⟩)
    renorm'
    (fun k ↦ hctr_props.1 (ν k)) hz_tr_ne (hZ_tr_lim.comp hν.tendsto_atTop)
    (fun i j k l k_idx ↦ hZ_curv_symm i j k l (ν k_idx))
    (fun i j k l k_idx a b c d' ↦ hctr_props.2.1 i j k l (ν k_idx) a b c d')
    (fun i j k l k_idx ↦ hctr_props.2.2.1 i j k l (ν k_idx))
    (fun i j k l k_idx ↦ hctr_props.2.2.2.1 i j k l (ν k_idx))
    S_mix hLat_mix hSO3_sp sys hTimeRefl hΔ_full_pos hΔ_ge hgap_mc
    hEuclid_ward hExc_weyl hExc_0mp hExc_st hPoly_exc q_norm α_loop hα_pos
    hLoop_up hLoop_lo hDim_unb hLoc_noether_exc r_base hr_base_pos opeBasis offScalarIdentityC
    wilsonC logPower ampBound hWilsonC_power_log_bound _ hOPE_rem
  have hexcl := clayComplete_excludes_cft_ir_scale_and_maxwell_u1 Q
  exact ⟨Q, hQF, hglob1, hexcl.1.1, hexcl.2.1.2⟩

/-- **`IC-C5` (`spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced`).**
    Upgrades `IC-C4` (`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`) from
    `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp` to
    `Layer3BIdentityCoverSpecSO4ReducedAtLatticeLimitHyp`, delivering `GroundedYangMills4D G L`,
    `ClayCompleteYangMills4D G L`, `ClayCompleteFaithfulYangMills4D G F_faith`, global 2-point
    `HasTubePolyBound 1`, and `MCTA4a` CFT / IR-scale / trace-anomaly exclusions. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_specSO4Reduced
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
    (hlayer3B_spec : Layer3BIdentityCoverSpecSO4ReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    (∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith)) ∧
    ∃ Q : ClayCompleteYangMills4D G L,
      (∀ α β : Q.jw1_local_poly.ChannelIdx,
        HasTubePolyBound 1 (Q.jw1_local_poly.tubeFn_mixed 1 ![α, β])) ∧
      (∀ (Δ_φ A : ℝ), A ≠ 0 →
        ¬ Tendsto (fun r : ℝ ↦ r ^ (2 * Δ_φ) * Q.jw2_asymptotic_freedom.twoPointRadial r)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 A)) ∧
      (¬ ∀ f : SchwartzMap Spacetime4 ℂ,
        (∑ μ : Fin 4, (minkowskiMetricSign μ : ℂ) •
          Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag (.stress2pp μ μ)) f) = 0) := by
  obtain ⟨d_F, ⟨F_faith⟩⟩ := exists_faithfulGaugeCarrier_of_simple G L
  obtain ⟨m₁, β_sc₁, δβ_sc₁, β_cross, δβ_G, hM₁_pos, hβ_sc₁, hδ_sc₁_lo, hδ_sc₁_zero,
    hcold₁, hβc, hδG_lo, hδG_zero, _hsp_eq, hβ_match⟩ :=
    hasenfratz_quotientSchedule_of_faithfulFormB F_sc L ℓ_conf hβ_sc₀ hδ_sc_lo
      hδ_sc_zero hcold_sc 0
  let M₁ : ℕ := dyadicConfBase M₀ m₁
  have : NeZero M₁ := ⟨hM₁_pos.ne'⟩
  let β_sc : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc₁ δβ_sc₁
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₁)
  obtain ⟨K₀, hK_spec⟩ := exists_rescaled_doublings (fun m : ℕ ↦ 1 + |Z_F m|)
  let K : ℕ → ℕ := fun m ↦ max (K₀ m) m
  have hK_ge : ∀ m : ℕ, K₀ m ≤ K m := fun m ↦ le_max_left _ _
  have hK_level : ∀ m : ℕ, m ≤ K m := fun m ↦ le_max_right _ _
  obtain ⟨hK_top, hdecay_raw⟩ := hK_spec K hK_ge
  have hdecay_F : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) atTop (𝓝 0) :=
    fun p ↦ (hdecay_raw p).congr fun m ↦ by
      rw [abs_of_nonneg (by linarith [abs_nonneg (Z_F m)])]
  have hasym₁ := faithfulTwoLoopBetaSchedule_subseq_asymptotics F_sc hℓ hM₁_pos hβ_sc₁
    hδ_sc₁_lo hδ_sc₁_zero strictMono_id
  obtain ⟨C_ann₀, M_mgf, C_lf, δ_uv, aSeq, s₁, G_good, T₀, δ4, hC₀_ann, hM_mgf, hClf_nn,
    huv_pos, huv_le1, hδ4, hG_meas, hmgf_branch, hlf_sc, hmid_tendsto, hcoarse_af, hUrs_F⟩ :=
    coverSubExpMGFLayer2AHyp_of_spanningCutSet L F_sc hasym₁.2.2.1
      (hlayer2A_span K hK_top β_sc₁ δβ_sc₁ hβ_sc₁ hδ_sc₁_lo hδ_sc₁_zero hcold₁)
  have h2A_unified :
      ∃ (C_lin : ℝ), 1 ≤ C_lin ∧
        0 < cAFCube L.repDim F_sc.c_R (simpleLieDim L) ∧
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤
              C_lin ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger F_sc.wilsonPlaq (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
                (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                  (cube4 (twoLoopTorusSide M₁ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (twoLoopSpacing ℓ_conf M₁ m)
                  (faithfulRescaledCubeField F_sc (Z_F m) (β_sc m)
                    (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
                twoPointRadialAF (cAFCube L.repDim F_sc.c_R (simpleLieDim L))
                  (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∃ (s₀ : ℕ) (v₀ : ℝ), 0 < v₀ ∧
          let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
          ∀ᶠ m : ℕ in atTop,
            v₀ ≤ (Z_F m) ^ 2 *
              latVar F_sc.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (twoLoopSpacing ℓ_conf M₁ m) (plaqCubeCellField F_sc.wilsonPlaq)
                B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
    rcases hmgf_branch with hmgf_rigid | ⟨stopCentred, hstop_meas, hstop_bdd, hstop_shift,
        hstop_tower, hmgf_stop⟩
    · obtain ⟨_, hClin_ge1, hcAF_sc_pos, _, hoffB_lin, _, hrot_F, hLat_af_F,
        ⟨s₀, _, v₀, _, hv₀, hv_floor_F⟩, _⟩ :=
        faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF L F_sc hℓ
          hC₀_ann hM_mgf huv_pos huv_le1 hK_top β_sc aSeq s₁ G_good hG_meas
          hmgf_rigid hlf_sc hmid_tendsto hcoarse_af
      refine ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-7 : ℤ)), hClin_ge1,
        hcAF_sc_pos, ?_, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
      intro k δ hδ
      refine (hoffB_lin k hδ).mono fun m hm y hy_sh hy_bl ↦ ?_
      have hfk : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
        nlinarith
      exact (hm y hy_sh hy_bl).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfk (pow_nonneg (zero_le_one.trans hClin_ge1) k))
        (by positivity))
    · obtain ⟨hCstop_ge1, hcAF_sc_pos, hoffB_sq, _, hrot_F, hLat_af_F,
        ⟨s₀, _, v₀, _, hv₀, hv_floor_F⟩, _⟩ :=
        faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF L F_sc hℓ
          hC₀_ann hM_mgf hClf_nn huv_pos huv_le1 hK_top β_sc aSeq s₁ stopCentred
          hstop_meas hstop_bdd hstop_shift hstop_tower G_good hG_meas
          hmgf_stop hlf_sc hmid_tendsto hcoarse_af
      exact ⟨2 * ((24 : ℝ) ^ 4 * (M_mgf * C_ann₀)) * (1 + δ_uv ^ (-4 : ℤ)), hCstop_ge1,
        hcAF_sc_pos, hoffB_sq, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩
  obtain ⟨C_lin, hClin_ge1, hcAF_sc_pos, hoffB_F, hrot_F, hLat_af_F, ⟨s₀, v₀, hv₀, hv_floor_F⟩⟩ :=
    h2A_unified
  have hNg_pos : 0 < simpleLieDim L := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hcAF_sc_pos; unfold cAFCube at hcAF_sc_pos; simp at hcAF_sc_pos
  have hklaws := killingAmplitudeRatio_and_cAFCube_laws F_sc L hNg_pos hcAF_sc_pos
  set ρ : ℝ := killingAmplitudeRatio F_sc L
  have hρ_pos : 0 < ρ := hklaws.1
  have hcAF_G_pos : 0 < cAFCube L.repDim (killingRatio L) (simpleLieDim L) := hklaws.2.2.1
  have hcAF_eq : ρ ^ 2 * cAFCube L.repDim F_sc.c_R (simpleLieDim L) =
      cAFCube L.repDim (killingRatio L) (simpleLieDim L) := hklaws.2.2.2.2.2.1
  have hscale := cover_uv_bounds_of_rescaled_Z_sc F_sc
    (twoLoopTorusSide M₁ K) (twoLoopSpacing ℓ_conf M₁) β_sc Z_F K hρ_pos
  let Z_sc : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hdecay_sc := hscale.2.2.2.1 hdecay_F
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  obtain ⟨hv₀_sc, hv_floor_sc⟩ := hscale.2.2.2.2.1 B.R B.hR B.t₀ B.ht₀ B.f
    B.hf_bdd B.hf_pos hv₀ hv_floor_F
  obtain ⟨hC₀_sc, hoffB_sc⟩ := hscale.2.2.2.2.2.1 hClin_ge1 hoffB_F
  have hrot_sc := hscale.2.2.2.2.2.2.1 hrot_F
  obtain ⟨hδ4_sc, hUrs_sc⟩ := hscale.2.2.2.2.2.2.2 T₀ hδ4 hUrs_F
  have hcold_match : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ_G m + 0)
        (dyadicConfBase M₁ m) ≤ 1 / 80 := fun m ↦ by
    rw [hβ_match m]; exact hcold₁ m
  obtain ⟨r_UV_3A, hr_uv_3A, hdiff_raw⟩ :=
    layer3A_transfer_of_same_plaq_and_killing L F_sc hplaq hcR ℓ_conf
      hβc hδG_lo hδG_zero K hK_top hcold_match
  have hsite_diff_ge2 : ∀ {k : ℕ}, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((twoLoopTorusSide M₁ K m : ℝ) * twoLoopSpacing ℓ_conf M₁ m / 4) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ_G m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) m)
                (twoLoopBetaSchedule G L β_cross δβ_G m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y -
            siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) k y| ≤ ε_seq m := by
    intro k hk δ hδ
    obtain ⟨ε_seq, hε_zero, hev⟩ := hdiff_raw hk (lt_min hδ hr_uv_3A) (min_le_right δ r_UV_3A)
    refine ⟨ε_seq, hε_zero, hev.mono fun m hm y hy_sh hy_bl ↦ ?_⟩
    have hy_eff : y ∈ offDiagShell4D k (min δ r_UV_3A) := fun i j hij ↦
      le_trans (pow_le_pow_left₀ (lt_min hδ hr_uv_3A).le (min_le_left δ r_UV_3A) 2) (hy_sh i j hij)
    have hm' := hm y hy_eff hy_bl
    dsimp only at hm'; rw [hβ_match m] at hm'; exact hm'
  obtain ⟨_, ν₀, hν₀, _, _, _, _, _, _, _, _, _, _, _, _, _,
    S, hlaws, hconv_G, _, ho4, hreal, hEuclid, hgap, hSchw1_zero, hUrs, hgrounded⟩ :=
    quotient_unpacked_continuum_tuple_of_cover_hoffB_and_siteCorr_diff_general F_sc L
      hℓ hβc hδG_lo hδG_zero K hK_top β_sc hasym₁.2.1 Z_sc hcold₁ hdecay_sc
      B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀_sc hv_floor_sc
      (max 1 ρ * C_lin) hC₀_sc hoffB_sc hrot_sc T₀ hδ4_sc hUrs_sc hsite_diff_ge2
  have hLat_af_sc_ρ : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc m)
              (cube4 (twoLoopTorusSide M₁ K m)) (twoLoopSpacing ℓ_conf M₁ m)
              (faithfulRescaledCubeField F_sc (Z_sc m) (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))) 2 x -
            twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
              (euclidNorm4 (x 0 - x 1))| ≤ ε := by
    intro ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_F (ε / ρ ^ 2) (div_pos hε hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    refine (hr₀ r hr hr_le hδ h4δ).mono fun m hm x hx0 hx1 ↦ ?_
    have hm_x := hm x hx0 hx1
    have hrad : twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L))
          (euclidNorm4 (x 0 - x 1)) =
        ρ ^ 2 * twoPointRadialAF (cAFCube L.repDim F_sc.c_R (simpleLieDim L))
          (euclidNorm4 (x 0 - x 1)) := by
      rw [← hcAF_eq]; unfold twoPointRadialAF; ring
    rw [hscale.1 m 2 x, hrad, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
    have hmul := mul_le_mul_of_nonneg_left hm_x hρ2_pos.le
    rw [mul_div_cancel₀ ε hρ2_pos.ne'] at hmul
    linarith
  have hLat_af_ν₀ := quotient_offDiag_hLat_af_general_cover F_sc L hℓ β_cross δβ_G β_sc Z_sc
    (twoPointRadialAF (cAFCube L.repDim (killingRatio L) (simpleLieDim L)))
    K hK_top hν₀ hLat_af_sc_ρ (fun {δ_s} hδ_s ↦ hsite_diff_ge2 le_rfl hδ_s)
  have hC₀_ge1 : 1 ≤ max 1 ρ * C_lin + 1 := by linarith
  have hspec_inst := hlayer3B_spec (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀_ge1 S hlaws ho4
    hreal ν₀ hβc hδG_lo hδG_zero hK_top hK_level hβ_match hcold₁ hν₀ hconv_G hEuclid hgap
    hSchw1_zero hUrs hLat_af_ν₀
  obtain ⟨Q, hQF, hglob1, hno_cft, hno_tr0⟩ :=
    layer3B_clayComplete_of_identityCover_specSO4Reduced L F_sc hplaq hcR hℓ F_faith hβc hδG_lo
      hδG_zero β_sc K hK_top hK_level hβ_match hcold₁ hν₀ hC₀_ge1 S hlaws hconv_G ho4 hreal
      hEuclid hgap hSchw1_zero hUrs hcAF_G_pos hLat_af_ν₀ le_rfl hspec_inst
  exact ⟨hgrounded, ⟨d_F, F_faith, hQF⟩, ⟨Q, hglob1, hno_cft, hno_tr0⟩⟩

end MasterReductionAndRoute

end

end Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
