/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.TowerWithTheFourKindsOfCurvatureRowsAndItsLawsAtTheClassWithGrowth4D
import Aperanton.FreeBaseTowerReductionWithGrowingCurvatureMultipliersAtABaseExponent4D

/-!
# The laws of the tower with four kinds at the class with growth at a base exponent

Namespace `Aperanton.FourKindTowerAtABaseExponent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The package at a base exponent `IsReflWiredRenormPackageWithGrowthAtBase4D` of root 2560, the
exponents `p_uv` of the channels, the tower with four-kind curvature rows `withFourKindRows`
of root 2553 and the tuned tower of root 846.

## What it proves

* `withCurvExponent p_uv q`: the exponents `p_uv` with the 256 curvature tags set to `q`;
  `withCurvExponent_curvQuad`, `withCurvExponent_inr`, `withCurvExponent_loopPoly`,
  `withCurvExponent_scalar`, `withCurvExponent_pseudoscalar`, `withCurvExponent_stress`: it is
  `q` at a curvature tag and `p_uv` at every other channel.
* `atBase_withCurvExponent`: THE PACKAGE AT A BASE EXPONENT DOES NOT SEE THE EXPONENT OF THE
  CURVATURE TAGS: a tower with the package at `p_uv` has it at `withCurvExponent p_uv q`, for
  every `q`.
* `classLaws_withFourKindRows_atBase`: for every tower with the laws of root 846 and the
  exponent `4` on its curvature tags, when `fourKindGrowth ^ k * a → 0` for every `k`: the
  tower with the four-kind rows has the polynomial bound of its multipliers, the package at
  the base exponent `4` with the growth `fourKindGrowth` at the exponents
  `withCurvExponent p_uv q` for every `q`, the same limit of the trace mixing, and
  `1 ≤ fourKindGrowth`.
* `tunedTower_withFourKindRows_classLaws_atBase`: the same for the tuned tower of root 846 on
  the spacing of the two-loop schedule, at the exponents
  `withCurvExponent canonicalReflWiredPUV q`.

## Why

The first dynamical conjunct of the tower statement bounds the annulus conditional of a
channel at the power `p_uv` of the channel. For the tower with four kinds at the factor of the
fourth kind of root 2557 that bound holds at the curvature tags with the exponent 5 and not
with the exponent 4 (argued, `proofplan_1219/hb/tower_1224/CLAUSES.md`, section 17; no kernel
statement). Here the three laws of the tower statement at a base exponent stand for that
tower with the curvature tags at any exponent.

## The controls

`withCurvExponent p_uv q` changes `p_uv` at the curvature tags only (six `rfl` lemmas); with
`q = p_uv` at the curvature tags it is `p_uv` there. The base exponent stays `4`, the
exponent of the figure-eight loops.

## The field it works towards

The tower statement with growth at a base exponent (the argument `hfb` of the end theorems,
retyped): its three law conjuncts and the two conditions on the growth, for the tower with
four kinds with its curvature tags at a free exponent. The thirteen dynamical conjuncts for
this tower are not in this module. It concludes no clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.FourKindTowerAtABaseExponent4D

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
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.LatticeGroup4D
open SignedPerm4
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.DisjointAnnulusJointWeibullMGF4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D
open Aperanton.UVSignedPerm384AndLayer2ASynthesis4D
open Aperanton.MultiChannelOffDiagExtraction4D Aperanton.MultiChannelOSReconstruction4D
open Aperanton.MultiChannelGoodEventAndContinuumSynthesis4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.MultiChannelContinuumDischarges4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.MultiChannelGlaserBoostAndOPE4D
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MixCenteredCurvatureRenormTower4D
open Aperanton.IdentityCoverLayer3BBridgeDischarge4D
open Aperanton.IdentityCoverClusterDischarge4D
open Aperanton.IdentityCoverWardOPEAndCenteringDischarge4D
open Aperanton.IdentityCoverSpecSO4AndReflDischarge4D
open Aperanton.IdentityCoverFullLayer3BWeldAndWeibullGram4D
open Aperanton.IdentityCoverAllChannelAsympReflAndFourSectorGram4D
open Aperanton.IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D
open Aperanton.OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D
open Aperanton.FreeBaseTowerClassLayer3BReduction4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
open Aperanton.TowerWithFourKindsOfCurvatureRows4D

noncomputable section

/-! ## Section 1: the exponents with the curvature tags set to a number -/

/-- The exponents `p_uv` of the channels with the 256 curvature tags set to `q`. -/
def withCurvExponent (p_uv : FullChannelIdx4D → ℕ) (q : ℕ) : FullChannelIdx4D → ℕ :=
  fun α ↦
    match α with
    | Sum.inl (.curvQuad _ _ _ _) => q
    | _ => p_uv α

theorem withCurvExponent_curvQuad (p_uv : FullChannelIdx4D → ℕ) (q : ℕ) (i j k l : Fin 4) :
    withCurvExponent p_uv q (embedTag4D (.curvQuad i j k l)) = q := rfl

theorem withCurvExponent_inr (p_uv : FullChannelIdx4D → ℕ) (q : ℕ)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) :
    withCurvExponent p_uv q (Sum.inr s) = p_uv (Sum.inr s) := rfl

theorem withCurvExponent_loopPoly (p_uv : FullChannelIdx4D → ℕ) (q : ℕ)
    (p : ClosedLoopPoly4D) :
    withCurvExponent p_uv q (embedLoopPoly4D p) = p_uv (embedLoopPoly4D p) := rfl

theorem withCurvExponent_scalar (p_uv : FullChannelIdx4D → ℕ) (q : ℕ) :
    withCurvExponent p_uv q (embedTag4D .scalar0pp) = p_uv (embedTag4D .scalar0pp) := rfl

theorem withCurvExponent_pseudoscalar (p_uv : FullChannelIdx4D → ℕ) (q : ℕ) :
    withCurvExponent p_uv q (embedTag4D .pseudoscalar0mp) =
      p_uv (embedTag4D .pseudoscalar0mp) := rfl

theorem withCurvExponent_stress (p_uv : FullChannelIdx4D → ℕ) (q : ℕ) (μ ν : Fin 4) :
    withCurvExponent p_uv q (embedTag4D (.stress2pp μ ν)) =
      p_uv (embedTag4D (.stress2pp μ ν)) := rfl

/-! ## Section 2: the package at a base exponent and the exponent of the curvature tags -/

/-- **THE PACKAGE AT A BASE EXPONENT DOES NOT SEE THE EXPONENT OF THE CURVATURE TAGS.** A tower
with the package of root 2560 at the exponents `p_uv` has it at the exponents with the
curvature tags set to any number `q`. -/
theorem atBase_withCurvExponent
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat g : ℕ → ℝ} {p₀ : ℕ}
    {base : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackageWithGrowthAtBase4D C R_aux M₁ K a_lat g p₀ base p_uv
      higherEmbed) (q : ℕ) :
    IsReflWiredRenormPackageWithGrowthAtBase4D C R_aux M₁ K a_lat g p₀ base
      (withCurvExponent p_uv q) higherEmbed :=
  { hp_curv_eq := fun _ _ _ _ ↦ rfl
    hcurv_growth := hw.hcurv_growth
    hmix_parity := hw.hmix_parity
    hfig8_mix := hw.hfig8_mix
    hp_fig8 := hw.hp_fig8
    hfig8_bare_lo := hw.hfig8_bare_lo
    hem_mix := hw.hem_mix
    hp_em := hw.hp_em
    hem_bare_lo := hw.hem_bare_lo
    hinr_shift_refl := hw.hinr_shift_refl }

/-! ## Section 3: the laws of the tower with four-kind rows -/

/-- **The laws of the tower with the four-kind rows at the class with growth at a base
exponent.** For every tower with the laws of root 846 and the exponent `4` on its curvature
tags: when `fourKindGrowth ^ k * a → 0` for every `k`, the tower with the four-kind rows has
the polynomial bound of its multipliers, the package at the base exponent `4` with the growth
`fourKindGrowth`, at the exponents with the curvature tags set to any `q`, the same limit of
the trace mixing, and `1 ≤ fourKindGrowth`. -/
theorem classLaws_withFourKindRows_atBase
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat : ℕ → ℝ}
    {T : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    {s1 : ℝ} {d_rep d_aux : ℕ} {z_tr₀ : ℝ}
    (hpoly : HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat T)
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat T p_uv higherEmbed)
    (htr : Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀))
    (hp4 : p_uv (embedTag4D (.curvQuad 0 1 2 3)) = 4)
    (ζs ζp ζT ζW : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m) (hW : ∀ m : ℕ, 0 < ζW m)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * a_lat m) atTop (𝓝 0))
    (q : ℕ) :
    HasPolyBoundedRenormMultipliers4D s1 d_rep d_aux a_lat
      (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) ∧
    IsReflWiredRenormPackageWithGrowthAtBase4D C R_aux M₁ K a_lat
      (fourKindGrowth ζs ζp ζT ζW) 4
      (withFourKindRows T a_lat ζs ζp ζT ζW ha hW) (withCurvExponent p_uv q) higherEmbed ∧
    Tendsto (withFourKindRows T a_lat ζs ζp ζT ζW ha hW).Z_trace_mix atTop (𝓝 z_tr₀) ∧
    (∀ m : ℕ, 1 ≤ fourKindGrowth ζs ζp ζT ζW m) := by
  obtain ⟨hP, hGr, htr', hone⟩ :=
    classLaws_withFourKindRows hpoly hw htr hp4 ζs ζp ζT ζW ha hW hrate
  have hB := atBase_withCurvExponent (atBase_of_growth hGr) q
  rw [hp4] at hB
  exact ⟨hP, hB, htr', hone⟩

/-- **The laws of the tuned tower of root 846 with the four-kind rows at a base exponent**, on
the spacing of the two-loop schedule, at the exponents `canonicalReflWiredPUV` with the
curvature tags set to any `q`. -/
theorem tunedTower_withFourKindRows_classLaws_atBase
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {d_F : ℕ}
    (F_faith : FaithfulGaugeCarrier G d_F)
    {ℓ_conf z_tr₀ : ℝ} (hℓ : 0 < ℓ_conf)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ)
    (β_G z_diag z_off z_tr ζs ζp ζT ζW : ℕ → ℝ)
    (polySub : DisplacedPlaqMonomial4D → ℕ → List (ℝ × DisplacedPlaqMonomial4D))
    (hβ_pos : ∀ m : ℕ, 0 < β_G m)
    (hzd_pos : ∀ m : ℕ, 0 < z_diag m)
    (hzo_pos : ∀ m : ℕ, 0 < z_off m)
    (hW : ∀ m : ℕ, 0 < ζW m)
    (hZ_tr : Tendsto z_tr atTop (𝓝 z_tr₀))
    (hβ_poly : ∃ (C_β : ℝ) (q_β : ℕ), 0 ≤ C_β ∧ ∀ m : ℕ,
      |β_G m| ≤ C_β * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_β)
    (hzd_poly : ∃ (C_d : ℝ) (q_d : ℕ), 0 ≤ C_d ∧ ∀ m : ℕ,
      |z_diag m| ≤ C_d * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_d)
    (hzo_poly : ∃ (C_o : ℝ) (q_o : ℕ), 0 ≤ C_o ∧ ∀ m : ℕ,
      |z_off m| ≤ C_o * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_o)
    (hsub_poly : ∀ w : DisplacedPlaqMonomial4D,
      ∃ (C_s : ℝ) (q_s : ℕ), 0 ≤ C_s ∧ ∀ m : ℕ,
        (((polySub w m).map fun r ↦ |r.1|).sum) ≤
          C_s * (twoLoopSpacing ℓ_conf M₁ m)⁻¹ ^ q_s)
    (hrate : ∀ k : ℕ, Tendsto
      (fun m : ℕ ↦ fourKindGrowth ζs ζp ζT ζW m ^ k * twoLoopSpacing ℓ_conf M₁ m)
      atTop (𝓝 0))
    (q : ℕ) :
    let ha_pos := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1
    let T := withFourKindRows
      (tunedHypercubicReflWiredTower4D (twoLoopSpacing ℓ_conf M₁)
        β_G z_diag z_off z_tr polySub ha_pos hβ_pos hzd_pos hzo_pos)
      (twoLoopSpacing ℓ_conf M₁) ζs ζp ζT ζW ha_pos hW
    HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) T ∧
    IsReflWiredRenormPackageWithGrowthAtBase4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) (fourKindGrowth ζs ζp ζT ζW) 4 T
      (withCurvExponent canonicalReflWiredPUV q) nonTagBijectiveEmbed ∧
    Tendsto T.Z_trace_mix atTop (𝓝 z_tr₀) ∧
    (∀ m : ℕ, 1 ≤ fourKindGrowth ζs ζp ζT ζW m) := by
  intro ha_pos T
  obtain ⟨hpolyT, hwiredT, htrT, -⟩ :=
    tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0 L F_faith hℓ M₁ K
      β_G z_diag z_off z_tr polySub hβ_pos hzd_pos hzo_pos hZ_tr hβ_poly hzd_poly hzo_poly
      hsub_poly
  exact classLaws_withFourKindRows_atBase hpolyT hwiredT htrT rfl ζs ζp ζT ζW ha_pos hW hrate q

end

end Aperanton.FourKindTowerAtABaseExponent4D
