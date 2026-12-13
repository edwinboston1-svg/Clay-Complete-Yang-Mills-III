import Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D
import Aperanton.IdentityCoverClusterDischarge4D

/-!
# The mass gap of the multi-channel system from the cold boxes, and the route to the
  Clay-complete target on the correlators in which no gap is a datum
  (`Aperanton.MultiChannelGapFromColdBoxesCorrelatorWeld4D`)

Staked before any library text of this file in section 13.18 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`MCG0` to `MCG6`. 2026-12-03.

## What this file proves

- `MCG0` (`DyadicRungFamilyConvergesTo`, a definition): on the dyadic geometry (tori of side
  `twoLoopTorusSide M₁ K m`, spacing `twoLoopSpacing ℓ M₁ m`), a family of lattice fields with
  the properties the library's mesh contraction asks (continuity, gauge invariance, covariance
  with the signs `θ` under the cell reflection, covariance under the time shift, locality at
  radii `r m` with `r m · a m → 0`, bounds that are sub-exponential in the inverse spacing)
  whose mixed lattice Schwinger functions converge to `S_mix` along a subsequence `ν`. Its
  text is cut from the statement of `mc_meshContraction_twoLoop`.
- `MCG1` (`mcOffDiag_hasMassGap_of_cold_dyadic_rungFamily`): for ANY schedule of couplings
  `β m ≥ 0` with one cold box `swapDefect4D ≤ 1/80` at every side `dyadicConfBase M₁ m` and
  doublings `K → ∞` with `m ≤ K m`: a family `MCG0` converging to a multi-channel system
  `S_mix` with the Osterwalder–Schrader hypotheses gives
  `OSHasMassGap (mcOSData hmc_os) (log (20/17) / ℓ)`. The composition of the library's
  `mc_meshContraction_twoLoop`, `mcGapE_along_subsequence` and
  `mcOffDiag_hasMassGap_of_mesh_limit`.
- `MCG2a` (`FreeScheduleLayer3BDataNoAFColdGapHyp`) and `MCG2b`
  (`FreeScheduleLayer3BColdGapAtLatticeLimitHyp`), definitions: the bundles `SAF0a` and `SAF0b`
  on the dyadic geometry with the four gap groups (the rate `Δ_full`, its two bounds and the
  gap of the mixed system) replaced by one group, `MCG0` for the signs and the mixed limits of
  the bundle. `MCG2` (`noAFAtLatticeLimit_of_coldGap`): under the cold boxes, `MCG2b` gives
  `SAF0b` at the rate `log (20/17) / ℓ_conf`: the gap of the mixed system is `MCG1`.
- `MCG3`: `SAF3` with `SAF0b` replaced by `MCG2b`, its hypotheses asked at the numbers of
  doublings with `m ≤ K m`. `MCG4`: the far-geometry form (`SAF4`). `MCG5`: from `(UNB)`.
  `MCG6`: from the step and the exit.

## The hypotheses its rows take

`MCG6` takes `StepS` and `ExitX`; along the last cold couplings, for every divergent number of
doublings with `m ≤ K m`, the bundle `SAF4a` (far-geometry increment bound, midpoint
approximation, two-loop matching, floor of the fourth cumulant) and `MCG2b` (the Layer-3B data
with `MCG0` in the place of the gap of the mixed system). Every mass gap of the conclusion is
derived from the cold boxes.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.MultiChannelGapFromColdBoxesCorrelatorWeld4D

/-! ## Section 1 (`MCG0`, `MCG1`). The gap of a multi-channel limit from the cold boxes -/

noncomputable section Gap

open Filter Topology MeasureTheory Finset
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

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`MCG0` (`DyadicRungFamilyConvergesTo`).** A family of lattice fields on the dyadic
    geometry with the properties the library's multi-channel mesh contraction asks, whose mixed
    lattice Schwinger functions converge to `S_mix` along the subsequence `ν`. -/
def DyadicRungFamilyConvergesTo {d : ℕ} (R : ContUnitaryRep G d) (ℓ : ℝ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (β : ℕ → ℝ) (ν : ℕ → ℕ)
    {ι : Type*} (θ : ι → ℝ)
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop :=
  ∃ (φ : ι → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (r : ℕ → ℕ) (B : ι → ℕ → ℝ),
    (∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ α m σ)) ∧
    (∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m σ (gaugeTransform4D γ U) = φ α m σ U) ∧
    (∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (cellRefl0 σ) U = θ α * φ α m σ (reflLinkConfig0 U)) ∧
    (∀ (α : ι) (m : ℕ) (j : ℤ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (shift0Site j σ) U = φ α m σ (shift0Conf j U)) ∧
    (Tendsto (fun m : ℕ ↦ (r m : ℝ) * twoLoopSpacing ℓ M₁ m) atTop (𝓝 0)) ∧
    (∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r m) σ e.1 → U e = V e) →
        φ α m σ U = φ α m σ V) ∧
    (∀ (α : ι) (m : ℕ), 0 ≤ B α m) ∧
    (∀ (α : ι) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m)) ∧
    (∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), |φ α m σ U| ≤ B α m) ∧
    ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latMixS (cube4 (twoLoopTorusSide M₁ K (ν k))) (charPlaq G R) (β (ν k))
          (twoLoopSpacing ℓ M₁ (ν k)) (fun α ↦ φ α (ν k)) n αs F)
        atTop (𝓝 (S_mix n αs F))

/-- **`MCG1` (`mcOffDiag_hasMassGap_of_cold_dyadic_rungFamily`).** One cold box at every dyadic
    side gives the mass gap `log (20/17) / ℓ` of every multi-channel limit of a family `MCG0`:
    the mesh contraction at every level, carried to the subsequence, then to the limit. -/
theorem mcOffDiag_hasMassGap_of_cold_dyadic_rungFamily {d : ℕ} (R : ContUnitaryRep G d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hKm : ∀ m : ℕ, m ≤ K m) (β : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 ≤ β m)
    (hcold : ∀ m : ℕ, swapDefect4D G (charPlaq G R) (β m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    {ι : Type*} (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    {ν : ℕ → ℕ} (hν : StrictMono ν)
    {S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hmc_os : MCOffDiagOSHyp S_mix θ)
    (hfam : DyadicRungFamilyConvergesTo R ℓ M₁ K β ν θ S_mix) :
    Aperanton.W4Bridge.OSHasMassGap (mcOSData hmc_os) (Real.log (20 / 17) / ℓ) := by
  obtain ⟨φ, r, B, hcont, hgauge, hcell, hshift, hr_zero, hloc, hB0, hBsub, hB, hconv⟩ := hfam
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos M₁)
  refine mcOffDiag_hasMassGap_of_mesh_limit hmc_os
    (fun k ↦ latMixS (cube4 (twoLoopTorusSide M₁ K (ν k))) (charPlaq G R) (β (ν k))
      (twoLoopSpacing ℓ M₁ (ν k)) (fun α ↦ φ α (ν k))) hconv
    (div_pos (Real.log_pos (by norm_num)) hℓ) (div_pos hℓ hM₁r)
    (fun x ↦ max ((fun _ : MCPChain ι →₀ ℝ ↦ (0 : ℝ)) x)
      (mcForm S_mix θ x x - (mcForm S_mix θ x (Finsupp.single (mcVac ι) 1)) ^ 2)) ?_
  refine mcGapE_along_subsequence
    (fun m ↦ latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
      (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) S_mix hν hconv (fun _ ↦ 0) (fun x n ↦ ?_)
  obtain ⟨e, he, hev⟩ := mc_meshContraction_twoLoop R hℓ M₁ K hK_top hKm β hβ hcold φ hcont
    hgauge θ hθ hcell hshift r hr_zero hloc B hB0 hBsub hB x n
  have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by
    have h := he.abs
    rw [abs_zero] at h
    exact h
  refine ⟨fun m ↦ max
        (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x x -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (Finsupp.single (mcVac ι) 1)) ^ 2) 0,
    fun m ↦ |e m|, he', Filter.Eventually.of_forall fun m ↦ ?_, ?_⟩
  · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
  · filter_upwards [hev] with m hm
    exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))

end Gap

/-! ## Section 2 (`MCG2a`). The Layer-3B data with the rung family in the place of the gap -/

noncomputable section Data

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
open SynthesisCrownCenteredRenormWeld
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D

/-- **`MCG2a` (`FreeScheduleLayer3BDataNoAFColdGapHyp`).** The data `SAF0a` with its four gap
    groups replaced by one: a family `MCG0` on the dyadic geometry for the signs `θ_sign` and
    the mixed limits `S_mix` of the data. The other 33 groups are the binder text of `FSW2`. -/
def FreeScheduleLayer3BDataNoAFColdGapHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (N_sub : ℕ → ℕ) [∀ k : ℕ, NeZero (N_sub k)]
    (a_sub β_sub Z_sub : ℕ → ℝ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (ℓ_conf : ℝ) (M₀ : ℕ) [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) (ν : ℕ → ℕ) : Prop :=
  ∃ (base_renorm : CurvatureRenormTower4D)
    (z_tr : ℝ)
    (_ : z_tr ≠ 0)
    (_ : Tendsto base_renorm.Z_trace_mix atTop (𝓝 z_tr))
    (_ : ∀ (i j k l : Fin 4) (k_idx : ℕ),
      base_renorm.Z_curvQuad j i k l k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad i j l k k_idx = base_renorm.Z_curvQuad i j k l k_idx ∧
      base_renorm.Z_curvQuad k l i j k_idx = base_renorm.Z_curvQuad i j k l k_idx)
    (S_mix : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
        Tendsto (fun k : ℕ ↦
          latticeMixedSchwinger L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
            (a_sub k) n
            (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
              (fun j ↦ rescaledCubeField L.carrier
                (Z_sub j)
                (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) F_s.1)
          atTop (𝓝 (S_mix n αs F_s)))
    (M_shell : ∀ n : ℕ, (Fin n → FullChannelIdx4D) → ℝ → ℝ)
    (_ :
      let P_ctr := mcFullyCenteredRenormTower4D L.carrier N_sub β_sub base_renorm
      ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) {δ : ℝ}, 0 < δ →
        ∀ᶠ k : ℕ in atTop,
          ∀ y ∈ offDiagShell4D n δ,
            y ∈ ballN n ((N_sub k : ℝ) * a_sub k / 4) →
            |latticeMixedSiteCorr L.carrier.wilsonPlaq (β_sub k) (cube4 (N_sub k))
              (a_sub k) n
              (fun r ↦ latticeChannelObs4D L.carrier F_faith.rep N_sub
                (fun j ↦ rescaledCubeField L.carrier
                  (Z_sub j)
                  (β_sub j) (cube4 (N_sub j))) P_ctr (αs r) k) y| ≤
              M_shell n αs δ)
    (_ : ∀ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (F_s : OffDiagSchwartzSubmodule 2),
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp]
        (offDiagO4N 2 (blockSO3Orthogonal R) F_s) =
      S_mix 2 ![embedTag4D .scalar0pp, embedTag4D .pseudoscalar0mp] F_s)
    (θ_sign : FullChannelIdx4D → ℝ)
    (sys : MCTensorSO4System S S_mix θ_sign)
    (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n),
      S_mix n αs (offDiagO4N n thetaMat4D F_s) =
        ((∏ i : Fin n, θ_sign (αs i) : ℝ) : ℂ) * S_mix n αs F_s)
    (_ : DyadicRungFamilyConvergesTo L.carrier.rep ℓ_conf M₀ K β_lat ν θ_sign S_mix)
    (_ : ∀ (m : ℕ) (ξ₀ : Fin (m + 1) → FullChannelIdx4D)
      (i₀ : Fin (m + 1)) (ν_dir : Fin 4) (G_s : OffDiagSchwartzSubmodule (m + 1)),
      (∀ x : SpacetimeN (m + 1), G_s.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      (∑ μ : Fin 4,
        S_mix (m + 1) (Function.update ξ₀ i₀ (embedTag4D (.stress2pp μ ν_dir)))
          (offDiagSlotDirDeriv (m + 1) i₀ (basisVec4 μ) G_s)) = 0)
    (_ :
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
    (_ :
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
    (_ :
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
    (_ :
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
    (_ :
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
    (_ :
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
    (_ :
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
    (_ :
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
    (r_base : ℝ)
    (_ : 0 < r_base)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D → Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) → Fin K_ord → ℝ)
    (_ :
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
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → (Fin n → SchwartzMap Spacetime4 ℂ) → ℝ),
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
              (euclidNorm4 z) ^ (E_ope.M K_ord)

end Data

/-! ## Sections 3 and 4 (`MCG2b` to `MCG6`). The lattice limit and the routes -/

noncomputable section Routes

open Filter Topology MeasureTheory Finset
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
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.PeriodicTwistFluxColdAndSUNFrustratedBarrier4D
open Aperanton.UnboundedCold
open Aperanton.CentreFluxSwapSplit4D Aperanton.ColdBoxCompanionSpecs4D
open Aperanton.SectorPurity
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.CorrelatorAsymptoticFreedomTarget4D
open Aperanton.CorrelatorClauseFromLatticeTwoLoopMatching4D
open Aperanton.CorrelatorTargetFreeScheduleWeld4D
open Aperanton.StepAndExitUnboundedCold4D
open Aperanton.FarGeometryOneLemmaHmgfHoffB4D
open Aperanton.HalfTorusExactClosureAndFullKScheduleMGF4D (halfTorusHoffBConst)
open Aperanton.SingleAsymptoticFreedomCorrelatorClayWeld4D

/-- **`MCG2b` (`FreeScheduleLayer3BColdGapAtLatticeLimitHyp`).** The data `MCG2a` at every
    subsequence `ν` of the dyadic schedule and every limit family `S` of the lattice Schwinger
    functions along `ν`, with the premises of `SAF0b` at the rate `log (20/17) / ℓ_conf`. -/
def FreeScheduleLayer3BColdGapAtLatticeLimitHyp
    (E_ope : OPERemainderExponent4D)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₀ : ℕ) [NeZero M₀] (K : ℕ → ℕ) (β_lat : ℕ → ℝ) : Prop :=
  ∀ {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {c_AF : ℝ}, 0 < c_AF →
    ∀ (ν : ℕ → ℕ), StrictMono ν →
    ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
      (hlaws : OffDiagLimitLaws C₀ S)
      (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
      (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
        (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0),
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k))
          (cube4 (twoLoopTorusSide M₀ K (ν k))) (twoLoopSpacing ℓ_conf M₀ (ν k))
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
            (β_lat (ν k)) (cube4 (twoLoopTorusSide M₀ K (ν k))))
          n F_s.1)
        atTop (𝓝 (S n F_s))) →
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀))
      (Real.log (20 / 17) / ℓ_conf) →
    (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) →
    (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) →
    (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (β_lat (ν k)) (cube4 (twoLoopTorusSide M₀ K (ν k)))
            (twoLoopSpacing ℓ_conf M₀ (ν k))
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
              (β_lat (ν k)) (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
            twoPointRadialAF c_AF (euclidNorm4 (x 0 - x 1))| ≤ ε) →
    FreeScheduleLayer3BDataNoAFColdGapHyp E_ope L F_faith
      (fun k ↦ twoLoopTorusSide M₀ K (ν k))
      (fun k ↦ twoLoopSpacing ℓ_conf M₀ (ν k)) (fun k ↦ β_lat (ν k))
      (fun k ↦ canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
      hC₀ S hlaws ho4 hreal ℓ_conf M₀ K β_lat ν

/-- **`MCG2` (`noAFAtLatticeLimit_of_coldGap`).** Under one cold box at every dyadic side and
    `m ≤ K m`, the hypothesis `MCG2b` gives `SAF0b` at the rate `log (20/17) / ℓ_conf`: the rate
    of the mixed system is that rate, and its gap is `MCG1`. -/
theorem noAFAtLatticeLimit_of_coldGap
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (h : FreeScheduleLayer3BColdGapAtLatticeLimitHyp E_ope L F_faith ℓ_conf M₀ K β_lat) :
    FreeScheduleLayer3BNoAFAtLatticeLimitHyp E_ope L F_faith (twoLoopTorusSide M₀ K)
      (twoLoopSpacing ℓ_conf M₀) β_lat
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
      (Real.log (20 / 17) / ℓ_conf) := by
  intro C₀ hC₀ c_AF hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat
  obtain ⟨base_renorm, z_tr, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, S_mix, hLat_mix, M_shell, hM_shell,
    hSO3_sp, θ_sign, sys, hTimeRefl, hpartner, hEuclid_ward, hExcited_curvQuad_weyl,
    hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, q_norm, hLoopPoly_norm_upper,
    hLoopPoly_norm_lower, hDim_filtration_unbounded, hLocal_noether, r_base, hr_base_pos, opeBasis,
    offScalarIdentityC, wilsonC, logPower, ampBound, hWilsonC_power_log_bound, remConst,
    hOPE_remainder⟩ :=
    h hC₀ hc_AF ν hν S hlaws ho4 hreal hconv hEuc hgap hS1 hUrs hLat
  have hθ : ∀ α : FullChannelIdx4D, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases sys.hθ_dichot α with h1 | h1 <;> rw [h1] <;> norm_num
  have hgap_mc := mcOffDiag_hasMassGap_of_cold_dyadic_rungFamily
    L.carrier.rep hℓ M₀ K hK_top hKm β_lat (fun m ↦ (hβ_pos m).le) hcold θ_sign hθ hν
    sys.hmc_os hpartner
  unfold FreeScheduleLayer3BDataNoAFHyp
  exact ⟨base_renorm, z_tr, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, S_mix, hLat_mix, M_shell, hM_shell,
    hSO3_sp, θ_sign, sys, hTimeRefl, (Real.log (20 / 17) / ℓ_conf),
    (div_pos (Real.log_pos (by norm_num)) hℓ), le_rfl, hgap_mc, hEuclid_ward,
    hExcited_curvQuad_weyl, hExcited_pseudoscalar0mp, hExcited_stress01, hPoly_excited, q_norm,
    hLoopPoly_norm_upper, hLoopPoly_norm_lower, hDim_filtration_unbounded, hLocal_noether, r_base,
    hr_base_pos, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound,
    hWilsonC_power_log_bound, remConst, hOPE_remainder⟩

/-- **`MCG3`.** `SAF3` with the Layer-3B hypothesis `MCG2b`: the number of doublings is chosen
    with `m ≤ K m`, the walls and `MCG2b` are asked at such numbers of doublings, `MCG2` gives
    `SAF0b`, and `SAF2` concludes. -/
theorem clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_coldGap_layer3B
    {E_ope : OPERemainderExponent4D}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_lat : ℕ → ℝ) (hβ_pos : ∀ m : ℕ, 0 < β_lat m) (hβ_top : Tendsto β_lat atTop atTop)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (hUV_walls : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀) (c_AF : ℝ) (_ : 0 < c_AF) (Λ_YM : ℝ) (_ : 0 < Λ_YM)
        (mdl₂ : ℝ → ℝ) (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
          Tendsto (fun m : ℕ ↦
            latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k
                (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
              latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (β_lat m) (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
            atTop (𝓝 0)) ∧
        ContinuousOn mdl₂ (Set.Ioi 0) ∧
        (∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
          mdl₂ r = twoLoopModelRadial c_AF (twoLoopRatio4D G L) Λ_YM r) ∧
        LatticeTwoPointMatch L (twoLoopTorusSide M₀ K)
          (fun m ↦ Nat.pos_of_ne_zero (NeZero.ne (twoLoopTorusSide M₀ K m)))
          (twoLoopSpacing ℓ_conf M₀) β_lat
          (fun m ↦ rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (β_lat m) (cube4 (twoLoopTorusSide M₀ K m)))
          (twoLoopMatchWeight (twoLoopRatio4D G L) Λ_YM) mdl₂ ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_lat
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (h3B : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
      FreeScheduleLayer3BColdGapAtLatticeLimitHyp E_ope L F_faith ℓ_conf M₀ K β_lat) :
    Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨K, hK_ge, hKm⟩ : ∃ K : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ K m) ∧ ∀ m : ℕ, m ≤ K m :=
    ⟨fun m ↦ max (K₀ m) m, fun m ↦ le_max_left _ _, fun m ↦ le_max_right _ _⟩
  obtain ⟨hK_top, hdecay⟩ := hK₀ K hK_ge
  obtain ⟨C₀, hC₀, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4, hδ4, hoffB, hrot, hmdl₂_cont,
    hmdl₂_eq, hLat_af2, hUrs4⟩ := hUV_walls K hK_top hKm
  have hLat_af := latticeLeadingMatch_of_twoLoopMatch L (twoLoopTorusSide M₀ K) _
    (twoLoopSpacing ℓ_conf M₀) β_lat _ c_AF (twoLoopRatio4D G L) hΛ_pos mdl₂ hmdl₂_eq hLat_af2
  obtain ⟨s₀, _, v₀, _, hv₀, _, hv_floor⟩ := rescaled_hv_floor_of_offDiag_hLat_af L hℓ hc_AF K
    β_lat hLat_af
  let B := deepUVAfAlignedBump4D ℓ_conf hℓ s₀
  have ha_props := twoLoopSpacing_properties hℓ hM₀
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  have hmesh := rescaled_cube_meshContraction_of_cold L.carrier (twoLoopTorusSide M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    K (dyadicConfBase M₀) (dyadicConfBase_pos hM₀) (fun _ ↦ rfl)
    hcold (fun m ↦ (ha_props.2.1 m).le)
    (fun m ↦ ⟨dyadicConfBase M₀ m, by rw [mul_comm, ha_props.2.1 m]⟩) hdecay
  have hΔ_pos : 0 < Real.log (20 / 17) / ℓ_conf := div_pos (Real.log_pos (by norm_num)) hℓ
  exact clayCompleteCorrelator_of_meshContraction_twoLoopMatch_and_layer3B_atLatticeLimit L
    F_faith (twoLoopTorusSide M₀ K) (twoLoopTorusSide_even M₀ K)
    (twoLoopSpacing ℓ_conf M₀) ha_props.1 ha_props.2.2.2 hIR β_lat hβ_pos hβ_top
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
    B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    hΔ_pos hℓ hmesh T₀ hδ4 hUrs4 hc_AF hΛ_pos mdl₂ hmdl₂_cont hmdl₂_eq hLat_af2
    (noAFAtLatticeLimit_of_coldGap L F_faith hℓ K hK_top hKm β_lat hβ_pos hcold
      (h3B K hK_top hKm))

/-- **`MCG4`.** There is `A_G ≥ 1` (the constant of `OL2`) such that, along any positive
    divergent schedule of couplings that is cold at the dyadic sides, the bundle `SAF4a` at
    `A_G` and `MCG2b`, asked at the numbers of doublings with `m ≤ K m`, give the Clay-complete
    target on the correlators. -/
theorem clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_coldGap_layer3B
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        (β_lat : ℕ → ℝ), (∀ m : ℕ, 0 < β_lat m) → Tendsto β_lat atTop atTop →
        (∀ m : ℕ,
          swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (dyadicConfBase M₀ m) ≤ 1 / 80) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K β_lat) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          FreeScheduleLayer3BColdGapAtLatticeLimitHyp E_ope L F_faith ℓ_conf M₀ K
            β_lat) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, hOL2⟩ := hmgf_and_hoffB_of_farGeometry_increment L
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ β_lat hβ_pos hβ_top hcold hfg
    h3B ↦ ?_⟩
  refine clayCompleteCorrelator_of_coldSchedule_twoLoopWalls_and_coldGap_layer3B L
    F_faith hℓ β_lat hβ_pos hβ_top hcold (fun K hK_top hKm ↦ ?_) h3B
  obtain ⟨C_ann₀, δ_uv, δ_band, c_AF, Λ_YM, mdl₂, T₀, δ4, hC₀, huv_pos, huv_le1, hband,
    hc_AF, hΛ_pos, hδ4, hOL, hmid, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩ := hfg K hK_top hKm
  obtain ⟨_hmgf, hC1, hoff_lin, hoff_sq⟩ :=
    hOL2 (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) rfl hℓ hC₀ (le_refl (12 : ℝ))
      huv_pos huv_le1 one_pos hband hK_top hβ_top hOL
  have hoff_shell : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ {δ : ℝ}, 0 < δ →
      ∃ B_shell : ℝ, 0 ≤ B_shell ∧ ∀ᶠ m : ℕ in atTop,
        ∀ x ∈ offDiagShell4D k δ,
          x ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
          |siteCorr (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).wilsonPlaq (β_lat m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
              (canonicalCubeScale (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith).c_R
                (twoLoopSpacing ℓ_conf M₀) m) (β_lat m)
              (cube4 (twoLoopTorusSide M₀ K m))) k x| ≤ B_shell := by
    intro k _hk δ hδ
    refine ⟨(halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k * (Nat.factorial k : ℝ) *
      (1 + δ ^ (-(4 * (k : ℤ) + 3))), ?_, hoff_lin k hδ⟩
    have h1 : 0 ≤ (halfTorusHoffBConst 12 C_ann₀ δ_uv) ^ k :=
      pow_nonneg (by linarith [hC1]) k
    have h2 : (0 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ 1 + δ ^ (-(4 * (k : ℤ) + 3)) := by
      linarith [zpow_nonneg hδ.le (-(4 * (k : ℤ) + 3))]
    positivity
  obtain ⟨_ho4, hrot⟩ := midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot
    (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith) hℓ β_lat K hK_top hoff_shell hmid
  exact ⟨halfTorusHoffBConst 12 C_ann₀ δ_uv, hC1, c_AF, hc_AF, Λ_YM, hΛ_pos, mdl₂, T₀, δ4,
    hδ4, hoff_sq, hrot, hmdl₂_cont, hmdl₂_eq, hmatch, hUrs⟩

/-- **`MCG5`.** `MCG4` along the last cold couplings at the sides `dyadicConfBase M₀ m`, which
    `(UNB)` makes divergent. -/
theorem clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_coldGap_layer3B
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀],
        UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          FreeScheduleLayer3BColdGapAtLatticeLimitHyp E_ope L F_faith ℓ_conf M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_coldSchedule_farGeometry_twoLoop_and_coldGap_layer3B L hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ hU hfg h3B ↦ ?_⟩
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  exact h F_faith hℓ (dyadicLastColdSchedule G L M₀) (dyadicLastColdSchedule_pos G L hM₀)
    ((unboundedCold_iff_tendsto_dyadicLastColdSchedule G L hM₀).mp hU)
    (dyadicLastColdSchedule_cold G L hM₀) hfg h3B

/-- **`MCG6`.** `MCG5` with `(UNB)` replaced by the step and the exit at one side `M_x` for a
    faithful carrier with the plaquette function of `L` (`SX2`). -/
theorem clayCompleteCorrelator_of_step_exit_farGeometry_twoLoop_and_coldGap_layer3B
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (hfaith : Function.Injective L.carrier.rep.ρ) :
    ∃ A_G : ℝ, 1 ≤ A_G ∧
      ∀ {E_ope : OPERemainderExponent4D} {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F)
        {ℓ_conf : ℝ}, 0 < ℓ_conf → ∀ {M₀ : ℕ} [NeZero M₀]
        {d : ℕ} (F : FaithfulGaugeCarrier G d), F.wilsonPlaq = L.carrier.wilsonPlaq →
        ∀ (r₀ : ℕ), 2 ≤ r₀ → ∀ {B_Φ C_rect β_floor β_target c_lo : ℝ},
        0 ≤ B_Φ → 0 ≤ C_rect → 0 ≤ β_floor → 0 < c_lo → β_floor ≤ β_target →
        ∀ (M_x : ℕ) [NeZero M_x],
        StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M_x →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M_x →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          CoverFarGeometryTwoLoopLayer2AHyp L (FaithfulGaugeCarrier.ofSimpleLieGroup L hfaith)
            ℓ_conf A_G M₀ K (dyadicLastColdSchedule G L M₀)) →
        (∀ (K : ℕ → ℕ), Tendsto K atTop atTop → (∀ m : ℕ, m ≤ K m) →
          FreeScheduleLayer3BColdGapAtLatticeLimitHyp E_ope L F_faith ℓ_conf M₀ K
            (dyadicLastColdSchedule G L M₀)) →
        Nonempty (ClayCompleteCorrelatorYangMills4D G L) := by
  obtain ⟨A_G, hAG, h⟩ :=
    clayCompleteCorrelator_of_unboundedCold_farGeometry_twoLoop_and_coldGap_layer3B L hfaith
  refine ⟨A_G, hAG, fun {E_ope d_F} F_faith {ℓ_conf} hℓ {M₀} _ {d} F hplaq r₀ hr₀
    {B_Φ C_rect β_floor β_target c_lo} hBΦ hC_rect hfloor_nn hc_lo hfl_t M_x _ hS hX hfg
    h3B ↦ ?_⟩
  have hU := (coldBox_and_unboundedCold_of_step_and_exit G F r₀ hr₀ hBΦ hC_rect hfloor_nn
    hc_lo hfl_t M_x hS hX).2
  rw [hplaq] at hU
  exact h F_faith hℓ hU hfg h3B

end Routes

end Aperanton.MultiChannelGapFromColdBoxesCorrelatorWeld4D
