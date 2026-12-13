import Aperanton.IdentityCoverLayer3BBridgeDischarge4D
import Aperanton.MultiChannelMeshContraction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.unusedSectionVars false

/-!
# At the identity cover the clustering conjuncts of the reduced Layer-3B bundle follow from the
  cold boxes (`Aperanton.IdentityCoverClusterDischarge4D`, `IC-C1` to `IC-C4`)

Staked before the first line of this file in
`DOCS/III-CLAY-COMPLETE-YANG-MILLS-SYNTHESIS-AND-CROWN-GATE-4D-PREREGISTRATION.md`, section 9V
(commit `6969254d64`) as corrected in section 9W.5 (commit `f9a26c7a37`), module 4 of four.
2026-11-29.

## What this file proves

- `IC-C1` (`idcRawField_gauge`, `idcPartnerField_laws`): the raw field of the identity cover is
  gauge invariant; the reflection-symmetrised partner of its centred scaled field (the field of
  the lattice families of the bundle's clustering clauses) is continuous, gauge invariant,
  covariant with the sign under the cell reflection, covariant under the time shift, local at
  the radius `m + 1` at the level `m`, and bounded by `2 a_m^(−p) B_raw α m`.
- `IC-C2` (`Layer3BIdentityCoverClusterFreeHyp`): THE CLUSTER-FREE REDUCED BUNDLE, the reduced
  bundle `Layer3BIdentityCoverReducedHyp` without the four data `Δ_full`, `δ_mesh`, `K_mesh`,
  `S_seq_full` and without the five conjuncts `0 < Δ_full`, `Δ_full ≤ Δ`, `0 < δ_mesh`,
  `hS_seq_diff`, `hgapE_full`, and with no new conjunct. Its text is cut from the library's
  definition of the reduced bundle by a script.
- `IC-C3` (`reduced_of_clusterFree`, `reducedAtLatticeLimit_of_clusterFree`): under the premises
  of the lattice limit (among them one cold box `swapDefect4D ≤ 1/80` at every level and
  `m ≤ K m`), the cluster-free bundle gives the reduced bundle at the rate
  `log(20/17)/ℓ_conf`: the family `S_seq_full` is the lattice family of the partners, its
  difference clause is the bundle's second reflection clause, the mesh is `ℓ_conf/M₁`, and the
  clustering clause is `MultiChannelMeshContraction4D.mc_meshContraction_twoLoop`, whose growth
  premise is discharged by the bundle's sub-exponential bound `hB_sub` of the raw fields.
- `IC-C4` (`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`): THE ROUTE. The
  conclusion of `IB7` from the cold boxes of the faithful two-loop schedule, the Layer-2A
  bundle and the cluster-free reduced bundle at the lattice limit.

## What this file does not prove

No cold box: the cold boxes are a premise of `IC-C3` and a hypothesis of `IC-C4`. The route
`IC-C4` has three hard hypotheses, as `IB7` has; its third is weaker than the third of `IB7`
by the five conjuncts above. The second reflection clause, the joint moment clause and every
other analytic clause of the bundle stay conjuncts. The discharge is at the identity cover
and at numbers of doublings `K m ≥ m`.

`(UNB)` is not proved. `hoffB` is not proved. `hseq` and `hmgf` are not proved. The
four-dimensional continuum Yang-Mills mass gap is not proved.
No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option autoImplicit false

namespace Aperanton.IdentityCoverClusterDischarge4D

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

noncomputable section

/-! ## Section 1. The time shift as a site translation -/

section Translate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ}

/-- The time shift of a site is the addition of a multiple of the unit vector of the axis `0`. -/
lemma shift0Site_eq_add (j : ℤ) (σ : Site4D N) :
    shift0Site j σ = σ + Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0)) := by
  funext ν
  by_cases hν : ν = 0
  · subst hν
    simp [shift0Site]
  · simp [shift0Site, Function.update_of_ne hν, Pi.single_eq_of_ne hν]

/-- The time shift of a configuration is a site translation. -/
lemma shift0Conf_eq_shiftConfig (j : ℤ) (U : Link4D N → G) :
    shift0Conf j U =
      shiftConfig (-(Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0)) : Site4D N)) U := by
  funext e
  obtain ⟨y, μ⟩ := e
  have h := shiftConfig_apply (-(Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0)) : Site4D N)) U
    (y + Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0))) μ
  rw [add_neg_cancel_right] at h
  rw [h]
  change U (shift0Site j y, μ) = _
  rw [shift0Site_eq_add]

/-- A field covariant under the site translations moves with the time shift. -/
theorem shift0_of_shiftConfig (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (j : ℤ) (σ : Site4D N) (U : Link4D N → G) :
    φ (shift0Site j σ) U = φ σ (shift0Conf j U) := by
  have h := hcov (σ + Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0)))
    (-(Pi.single (0 : Fin 4) ((j : ℤ) : ZMod (N 0)) : Site4D N)) U
  rw [add_neg_cancel_right] at h
  rw [shift0Conf_eq_shiftConfig, shift0Site_eq_add, h]

/-- A bound of a translation-covariant field at the site `0` is a bound at every site. -/
theorem abs_le_of_site_zero (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    {B : ℝ} (hB : ∀ U : Link4D N → G, |φ 0 U| ≤ B) (x : Site4D N) (U : Link4D N → G) :
    |φ x U| ≤ B := by
  have h := hcov 0 x ((shiftConfig x).symm U)
  rw [zero_add, MeasurableEquiv.apply_symm_apply] at h
  rw [h]
  exact hB _

end Translate

/-! ## Section 2. The centred scaled field -/

section Centred

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma centredShiftScale_gauge (s : G → ℝ) (Z β : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ)
    (hgauge : ∀ (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G),
      ψ σ (gaugeTransform4D γ U) = ψ σ U)
    (σ : Site4D N) (γ : Site4D N → G) (U : Link4D N → G) :
    centredShiftScale s Z β N ψ σ (gaugeTransform4D γ U) = centredShiftScale s Z β N ψ σ U := by
  unfold centredShiftScale aff
  rw [hgauge]

lemma centredShiftScale_local (s : G → ℝ) (Z β : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ)
    (r : ℕ)
    (hloc : ∀ (σ : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) → ψ σ U = ψ σ V)
    (σ : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) :
    centredShiftScale s Z β N ψ σ U = centredShiftScale s Z β N ψ σ V := by
  unfold centredShiftScale aff
  rw [hloc σ U V h]

lemma centredShiftScale_shift0 (s : G → ℝ) (Z β : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U)
    (j : ℤ) (σ : Site4D N) (U : Link4D N → G) :
    centredShiftScale s Z β N ψ (shift0Site j σ) U =
      centredShiftScale s Z β N ψ σ (shift0Conf j U) := by
  unfold centredShiftScale aff
  rw [shift0_of_shiftConfig ψ hcov j σ U]

lemma continuous_centredShiftScale (s : G → ℝ) (Z β : ℝ)
    (ψ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ σ, Continuous (ψ σ)) (σ : Site4D N) :
    Continuous (centredShiftScale s Z β N ψ σ) :=
  cont_aff Z (fieldMean s β N ψ) hcont σ

/-- The centred scaled field of a field bounded by `B` at the site `0` is bounded by `2 Z B`. -/
lemma abs_centredShiftScale_le {s : G → ℝ} (hs : Continuous s) {Z : ℝ} (hZ : 0 ≤ Z) (β : ℝ)
    (ψ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ σ, Continuous (ψ σ))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), ψ (x + v) (shiftConfig v U) = ψ x U)
    {B : ℝ} (hB : ∀ U : Link4D N → G, |ψ 0 U| ≤ B) (σ : Site4D N) (U : Link4D N → G) :
    |centredShiftScale s Z β N ψ σ U| ≤ 2 * Z * B := by
  have h1 := abs_le_of_site_zero ψ hcov hB σ U
  have h2 : |fieldMean s β N ψ| ≤ B := abs_ymExpect4D_le G hs β N (hcont 0) hB
  have h3 := (abs_sub (ψ σ U) (fieldMean s β N ψ)).trans (add_le_add h1 h2)
  unfold centredShiftScale aff
  rw [abs_mul, abs_of_nonneg hZ]
  calc Z * |ψ σ U - fieldMean s β N ψ| ≤ Z * (B + B) := mul_le_mul_of_nonneg_left h3 hZ
    _ = 2 * Z * B := by ring

end Centred

/-! ## Section 3 (`IC-C1`). The fields of the identity cover -/

section Fields

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`IC-C1`. THE RAW FIELD OF THE IDENTITY COVER IS GAUGE INVARIANT.** -/
theorem idcRawField_gauge (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ)
    (δβ : ℕ → ℝ) (K : ℕ → ℕ) (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (α : FullChannelIdx4D) (m : ℕ) (z : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
    (g : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
    (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) :
    idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z (gaugeTransform4D g U) =
      idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z U := by
  have hlaws := latticeChannelObs4D_laws L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
    (fun j ↦ rescaledCubeField L.carrier
      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
      (twoLoopBetaSchedule G L β_cross δβ j) (cube4 (twoLoopTorusSide M₁ K j)))
    (fun _ ↦ 1)
    (fun k x g U ↦ by
      dsimp only [rescaledCubeField, aff]
      rw [plaqCubeCellField_gauge_inv L.carrier])
    (fun k ↦ cov_aff _ _ (plaqCubeCellField_shift L.carrier.wilsonPlaq))
    (fun k x U V hUV ↦ by
      dsimp only [rescaledCubeField, aff]
      rw [plaqCubeCellField_local L.carrier.wilsonPlaq x U V hUV])
    (fun k x ↦ cont_aff _ _
      (fun y ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq y) x)
    (mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
      (twoLoopBetaSchedule G L β_cross δβ) base) α m
  have hfun : gaugeTransform4D g U =
      fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹ := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  unfold idcRawField
  by_cases hsw : idcSwitchLevel base α ≤ m
  · simp only [hsw, ↓reduceIte]
    rw [hfun, hlaws.1 z g U]
  · simp only [hsw, ↓reduceIte]

/-- The centred scaled raw field of the identity cover: the field of the lattice families of the
clustering clauses of the reduced bundle. -/
def idcCentredField (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ) :
    FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  fun α m ↦ centredShiftScale F_sc.wilsonPlaq
    (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) (β_sc m)
    (cube4 (twoLoopTorusSide M₁ K m))
    (idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m)

/-- The reflection-symmetrised partner of the centred scaled raw field, with the signs `θ`. -/
def idcPartnerField (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F) (ℓ_conf : ℝ)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ) :
    FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ :=
  fun α m ↦ cellRefl0SymPartner (θ_sign α)
    (idcCentredField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv α m)

/-- **`IC-C1`. THE LAWS OF THE PARTNER FIELD OF THE IDENTITY COVER.** Continuity, gauge
invariance, covariance with the sign under the cell reflection, covariance under the time
shift, locality at the radius `m + 1`, and the bound `2 a_m^(−p) B_raw α m`. -/
theorem idcPartnerField_laws (L : IsCompactConnectedSimpleLieGroup G) {d_sc d_F : ℕ}
    (F_sc : FaithfulGaugeCarrier G d_sc) (F_faith : FaithfulGaugeCarrier G d_F) {ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    (θ_sign : FullChannelIdx4D → ℝ) (hθ : ∀ α, θ_sign α * θ_sign α = 1)
    (B_raw : FullChannelIdx4D → ℕ → ℝ)
    (hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m 0 U| ≤ B_raw α m)
    (α : FullChannelIdx4D) (m : ℕ) :
    (∀ σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)),
      Continuous (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv
        θ_sign α m σ)) ∧
    (∀ (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ
          (gaugeTransform4D γ U) =
        idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ
          U) ∧
    (∀ (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m
          (cellRefl0 σ) U =
        θ_sign α * idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv
          θ_sign α m σ (reflLinkConfig0 U)) ∧
    (∀ (j : ℤ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m
          (shift0Site j σ) U =
        idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ
          (shift0Conf j U)) ∧
    (∀ (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (m + 1) σ e.1 → U e = V e) →
      idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ U =
        idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ
          V) ∧
    (∀ (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      |idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base p_uv θ_sign α m σ
          U| ≤
        2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m) := by
  obtain ⟨hcont, hcov, hloc⟩ :=
    idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m
  have hs : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hZ : 0 ≤ 1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) := by
    have h := ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).le
    positivity
  refine ⟨fun σ ↦ ?_, fun σ γ U ↦ ?_, fun σ U ↦ ?_, fun j σ U ↦ ?_, fun σ U V h ↦ ?_,
    fun σ U ↦ ?_⟩
  · exact continuous_cellRefl0SymPartner (θ_sign α) _
      (fun y ↦ continuous_centredShiftScale _ _ _ _ hcont y) σ
  · exact cellRefl0SymPartner_gauge (θ_sign α) _
      (fun y g V ↦ centredShiftScale_gauge _ _ _ _
        (fun z g' W ↦ idcRawField_gauge L F_faith ℓ_conf M₁ β_cross δβ K base p_uv α m z g' W)
        y g V) σ γ U
  · exact cellRefl0SymPartner_cellRefl0 (hθ α) _ σ U
  · exact cellRefl0SymPartner_shift0 (θ_sign α) _
      (fun j' y V ↦ centredShiftScale_shift0 _ _ _ _ hcov j' y V) j σ U
  · exact cellRefl0SymPartner_local (θ_sign α) _ m
      (fun y V W hVW ↦ centredShiftScale_local _ _ _ _ m hloc y V W hVW) σ U V h
  · exact abs_cellRefl0SymPartner_le (hθ α) _
      (fun y V ↦ abs_centredShiftScale_le hs hZ _ _ hcont hcov (hψ_bdd α m) y V) σ U

end Fields

/-! ## Section 4 (`IC-C2`). The cluster-free reduced bundle -/

/-- **`IC-C2`. THE CLUSTER-FREE REDUCED BUNDLE OF THE IDENTITY COVER.** The bundle
    `Layer3BIdentityCoverReducedHyp` without the four data `Δ_full`, `δ_mesh`, `K_mesh`,
    `S_seq_full` of its clustering clauses and without their five conjuncts (the positivity of
    the rate, the rate below the gap of the limit, the positivity of the mesh, the difference
    clause of the family, the clustering clause), with no new conjunct and the other forty-six
    word for word. Written by the script s3/repair/c2/gen_c2d.mjs from the text of that
    definition. -/
def Layer3BIdentityCoverClusterFreeHyp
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
  ∃ (base_renorm : CurvatureRenormTower4D) (z_tr : ℝ)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ)
    (p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ) (B_raw : FullChannelIdx4D → ℕ → ℝ)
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
    (∀ p : Fin 4 × Fin 4, basisChan ⟨secStress, equivStress p⟩ = embedTag4D (.stress2pp p.1 p.2)) ∧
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

/-- **The cluster-free reduced Layer-3B hypothesis at the lattice limit.** The cluster-free
    bundle, asked under the premises of `Layer3BIdentityCoverReducedAtLatticeLimitHyp` (among
    them the cold boxes and `m ≤ K m` at every level). -/
def Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp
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
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith
      ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4 hreal

/-! ## Section 5 (`IC-C3`). The cluster-free bundle gives the reduced bundle -/

/-- **`IC-C3`. UNDER ONE COLD BOX AT EVERY LEVEL AND `m ≤ K m`, THE CLUSTER-FREE REDUCED BUNDLE
GIVES THE REDUCED BUNDLE** at the rate `log(20/17)/ℓ_conf`. -/
theorem reduced_of_clusterFree
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    {d_F : ℕ} (F_faith : FaithfulGaugeCarrier G d_F) {M₁ : ℕ} [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hK_top : Tendsto K atTop atTop) (hKm : ∀ m : ℕ, m ≤ K m)
    (hmatch : ∀ m : ℕ,
      killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m + 0 = β_sc m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G F_sc.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (hcf : Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal) :
    Layer3BIdentityCoverReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal (Real.log (20 / 17) / ℓ_conf) := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩ := hcf
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have hM₁r : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hc : killingCouplingRatio F_sc L = 1 :=
    (killingRatios_eq_one_of_same_killing L F_sc hcR).1
  have hβ0 : ∀ m : ℕ, 0 ≤ β_sc m := fun m ↦ by
    rw [← hmatch m, hc, one_mul, add_zero]
    exact ((twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβc hδ_lo).2.1 m).le
  obtain ⟨ha_pos, -, -, ha_zero⟩ := twoLoopSpacing_properties hℓ hM₁
  have hθ : ∀ α, θ_sign α * θ_sign α = 1 := fun α ↦ by
    rcases hθ_dichot α with h | h <;> rw [h] <;> norm_num
  have hP := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    idcPartnerField_laws L F_sc F_faith hℓ M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign hθ
      B_raw hψ_bdd α m
  have hBnd0 : ∀ (α : FullChannelIdx4D) (m : ℕ),
      0 ≤ 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m := fun α m ↦ by
    have h1 := (ha_pos m).le
    have h2 := hB_nn α m
    positivity
  have hBndsub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c → ∀ᶠ m : ℕ in atTop,
      2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m ≤
        Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) := by
    intro α c hc0
    have h1 := const_mul_inv_twoLoopSpacing_pow_le_exp_div_eventually hℓ (M₁ := M₁) 2 (p_uv α)
      (half_pos hc0)
    have h2 := hB_sub α (half_pos hc0)
    filter_upwards [h1, h2] with m hm1 hm2
    have hsplit : Real.exp (c / twoLoopSpacing ℓ_conf M₁ m) =
        Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
          Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    calc 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m
        = 2 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α) * B_raw α m := by ring
      _ ≤ Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) *
            Real.exp (c / 2 / twoLoopSpacing ℓ_conf M₁ m) :=
          mul_le_mul hm1 hm2 (hB_nn α m) (Real.exp_pos _).le
  have hr_zero : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0) := by
    have h := (tendsto_natCast_mul_twoLoopSpacing hℓ M₁).add ha_zero
    rw [add_zero] at h
    refine h.congr fun m ↦ ?_
    push_cast
    ring
  have hmesh := fun (x : MCPChain FullChannelIdx4D →₀ ℝ) (n : ℕ) ↦
    mc_meshContraction_twoLoop F_sc.rep hℓ M₁ K hK_top hKm β_sc hβ0 hcold
      (idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv θ_sign)
      (fun α m σ ↦ (hP α m).1 σ) (fun α m σ γ U ↦ (hP α m).2.1 σ γ U) θ_sign hθ
      (fun α m σ U ↦ (hP α m).2.2.1 σ U) (fun α m j σ U ↦ (hP α m).2.2.2.1 j σ U)
      (fun m ↦ m + 1) hr_zero (fun α m σ U V h ↦ (hP α m).2.2.2.2.1 σ U V h)
      (fun α m ↦ 2 * (1 * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ (p_uv α)) * B_raw α m)
      hBnd0 hBndsub (fun α m σ U ↦ (hP α m).2.2.2.2.2 σ U) x n
  refine ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    Real.log (20 / 17) / ℓ_conf, ℓ_conf / (M₁ : ℝ), fun _ ↦ 0,
    fun m ↦ latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
      (twoLoopSpacing ℓ_conf M₁ m)
      (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm p_uv
        θ_sign α m),
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    ?hΔpos, le_rfl, ?hδpos, ?hdiff, ?hgap,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩
  case hΔpos => exact div_pos (Real.log_pos (by norm_num)) hℓ
  case hδpos => exact div_pos hℓ hM₁r
  case hdiff => exact fun n αs F_s ↦ hrefl_sc_asymp n αs F_s
  case hgap =>
    intro x n
    obtain ⟨e, he, hev⟩ := hmesh x n
    have he' : Tendsto (fun m : ℕ ↦ |e m|) atTop (𝓝 0) := by
      have h := he.abs
      rw [abs_zero] at h
      exact h
    refine ⟨fun m ↦ max
        (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
            (twoLoopSpacing ℓ_conf M₁ m)
            (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm
              p_uv θ_sign α m)) θ_sign x x -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G F_sc.rep) (β_sc m)
            (twoLoopSpacing ℓ_conf M₁ m)
            (fun α ↦ idcPartnerField L F_sc F_faith ℓ_conf M₁ β_cross δβ β_sc K base_renorm
              p_uv θ_sign α m)) θ_sign x
            (Finsupp.single (mcVac FullChannelIdx4D) 1)) ^ 2) 0,
      fun m ↦ |e m|, he', Filter.Eventually.of_forall fun m ↦ ?_, ?_⟩
    · exact (le_of_eq (max_comm _ _)).trans (le_add_of_nonneg_right (abs_nonneg (e m)))
    · filter_upwards [hev] with m hm
      exact hm.trans (add_le_add le_rfl (le_abs_self (e m)))

/-- **`IC-C3` at the lattice limit.** The cluster-free reduced hypothesis at the lattice limit
gives the reduced hypothesis at the lattice limit. -/
theorem reducedAtLatticeLimit_of_clusterFree
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (F_sc : FaithfulGaugeCarrier G L.repDim)
    (hcR : F_sc.c_R = killingRatio L)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (hcf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverReducedAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 h4 hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact reduced_of_clusterFree L F_sc hcR hℓ F_faith β_cross δβ_G β_sc K ν₀ hC₀ S hlaws ho4
    hreal h1 h2 h4 hKm hmatch h6
    (hcf (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 h4 hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-- **`IC-C2`, the other direction.** The reduced bundle gives the cluster-free bundle: four data
and five conjuncts are forgotten. So the cluster-free hypothesis is implied by the reduced one. -/
theorem clusterFree_of_reduced
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G) (F_faith : FaithfulGaugeCarrier G d_F)
    (ℓ_conf : ℝ) (M₁ : ℕ) [NeZero M₁]
    (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K ν₀ : ℕ → ℕ)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (Δ : ℝ)
    (hred : Layer3BIdentityCoverReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal Δ) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign, Δ_full,
    δ_mesh, K_mesh, S_seq_full, SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    -, -, -, -, -,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩ := hred
  exact ⟨base_renorm, z_tr, γ_lf, M_mgf, r_UV, L_weib, p_uv, c_weib, B_raw, θ_sign,
    SectorIdx, secDim, basisChan, secScalar, idxScalar, secPseudo,
    idxPseudo, secStress, equivStress, secCurv, equivCurv, toBasis, D_so4, M_cso4,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base, E_ope,
    opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    hmean0, hz_tr_ne, hZ_tr_lim, hZ_curv_symm, hMix_symm, hγ_lf, hM_mgf, hr_uv,
    hc_weib, hB_nn, hB_sub, hψ_bdd, hweib_joint, hθ_tag, hθ_dichot, hrefl_sc_asymp,
    hSecScalar_dim, hBasis_scalar, hSecPseudo_dim, hBasis_pseudo, hBasis_stress, hBasis_curv,
    hToBasis_basis, hToBasis_theta, hToBasis_lat_eq,
    hD_one, hD_mul, hD_cont, hD_scalar, hD_pseudo, hD_rot01_theta, hD_so3_theta,
    hM_holo_rot01, hM_scalar, hM_pseudo, hM_stress, hM_curv, hM_embedSO4,
    hrot_sc_mc, hward_G, h0mp, hst, hSpec_witnesses, hr_base_pos, hWilsonC_power_log_bound,
    hsite_ope_sc⟩

/-- The reduced hypothesis at the lattice limit gives the cluster-free one. -/
theorem clusterFreeAtLatticeLimit_of_reduced
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    {ℓ_conf : ℝ}
    (hred : Layer3BIdentityCoverReducedAtLatticeLimitHyp L F_sc ℓ_conf) :
    Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf := by
  intro d_F F_faith M₁ _ β_cross δβ_G β_sc K C₀ hC₀ S hlaws ho4 hreal ν₀
    h1 h2 h3 h4 hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13
  exact clusterFree_of_reduced F_sc L F_faith ℓ_conf M₁ β_cross δβ_G β_sc K ν₀ hC₀ S hlaws
    ho4 hreal _
    (hred (M₁ := M₁) F_faith β_cross δβ_G β_sc K hC₀ S hlaws ho4 hreal ν₀
      h1 h2 h3 h4 hKm hmatch h6 h7 h8 h9 h10 h11 h12 h13)

/-! ## Section 6 (`IC-C4`). The route -/

/-- **`IC-C4` (`spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree`). THE ROUTE.**
    The conclusion of `IB7` with its third hypothesis replaced by the cluster-free one: the
    clustering conjuncts of the reduced bundle are no longer asked. The cold boxes of the
    faithful two-loop schedule, the Layer-2A bundle and the cluster-free reduced Layer-3B
    hypothesis at the lattice limit are hypotheses. -/
theorem spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree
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
    (hlayer3B_cf : Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp L F_sc ℓ_conf) :
    Nonempty (GroundedYangMills4D G L) ∧
    Nonempty (ClayCompleteYangMills4D G L) ∧
    ∃ d_F : ℕ, ∃ F_faith : FaithfulGaugeCarrier G d_F,
      Nonempty (ClayCompleteFaithfulYangMills4D G F_faith) :=
  spanningCutSet_clayComplete4D_of_simplyConnected_reduced L F_sc hplaq hcR hℓ hβ_sc₀ hδ_sc_lo
    hδ_sc_zero hcold_sc hlayer2A_span
    (reducedAtLatticeLimit_of_clusterFree L F_sc hcR hℓ hlayer3B_cf)

end

#print axioms shift0_of_shiftConfig
#print axioms abs_le_of_site_zero
#print axioms abs_centredShiftScale_le
#print axioms idcRawField_gauge
#print axioms idcPartnerField_laws
#print axioms reduced_of_clusterFree
#print axioms reducedAtLatticeLimit_of_clusterFree
#print axioms clusterFree_of_reduced
#print axioms clusterFreeAtLatticeLimit_of_reduced
#print axioms spanningCutSet_clayComplete4D_of_simplyConnected_clusterFree

end Aperanton.IdentityCoverClusterDischarge4D
