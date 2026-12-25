/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerReductionAtTheClassLawWithGrowingCurvatureMultipliers4D

/-!
# The reduction of the free base tower with growing curvature multipliers at a base exponent

Namespace `Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The reduction of root 2548 (the 46-clause bundle of a free base tower from the class law with
a growth of the curvature rows), its package `IsReflWiredRenormPackageWithGrowth4D`, and the
exponents `p_uv` of the channels.

## What it proves

* `IsReflWiredRenormPackageWithGrowthAtBase4D`: the package of root 2548 with ONE change: the
  common power of the spacing in the growth bound of the curvature rows, the exponent of the
  figure-eight loops and the exponent of the electric-magnetic loops less one are a number
  `p₀` of the package, where root 2548 takes for it the exponent `p_uv` of the curvature
  channels. The exponent of the curvature channels is free.
* `atBase_of_growth`, `growthAtBase_of_bounded`: a tower with the package of root 2548, or of
  root 758, has this one at `p₀` the exponent of its curvature channels.
* `hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base`,
  `layer3BClusterFree_of_freeBaseTower_with_growth_at_base`,
  `layer3BClusterFree_of_freeBaseTowerClass_with_growth_at_base`: the three theorems of root
  2548 at this package, with their proofs unchanged but for the name of the exponent.

## Why

In the bundle the exponent `p_uv α` of a channel enters the bound of its annulus conditional,
`c (R⁻¹) ^ (p_uv α) Y ^ L` at every annulus radius, with constants that do not depend on the
radius. For the tower with four kinds (root 2553) with the factor of the fourth kind that
gives the first member of conjunct 43 (root 2557), the pair of the scaled difference field at
a distance `x` is of the order `x⁻⁸` times a positive power of `log (1 / x)` (argued,
`proofplan_1219/hb/tower_1224/CLAUSES.md`, section 17; no kernel statement), which the bound
at the exponent 4 does not admit and the bound at the exponent 5 does. Root 2548 ties the
exponent of the curvature channels to the exponent 4 of the figure-eight loops; here the tie
is cut.

## The controls

With `p₀` the exponent of the curvature channels the package is the package of root 2548
(`atBase_of_growth`). The proofs use `p₀` in two places only: the ratio of a curvature row to
the multiplier of a figure-eight loop, and to the multiplier of an electric-magnetic loop.

## How it is made

The text from the structure on is the text of root 2548, changed by
`proofplan_1219/hb/rg/gen_i.cjs` with exact changes, each checked for its count.

## The field it works towards

The tower statement at the class with growth (the argument `hfb` of the end theorems,
retyped): its reduction at a package whose exponents admit the tower with four kinds. The
tower statement at this package and its weld to the end theorems are not in this module. It
concludes no clause of the tower statement.
-/

set_option autoImplicit false

namespace Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D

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
open Aperanton.ReflectionAsymptoticsWithGrowingCoefficients4D
open Aperanton.FreeBaseTowerReductionWithGrowingCurvature4D

noncomputable section

/-- **The reflection-wired package with a growth of the curvature rows, at a base exponent.**
The package `IsReflWiredRenormPackageWithGrowth4D` of root 2548 with ONE change: the power of
the spacing in the growth bound of the curvature rows, the exponent of the figure-eight loops
and the exponent of the electric-magnetic loops less one are the number `p₀`, where root 2548
takes the exponent `p_uv` of the curvature channels. The exponent of the curvature channels is
free; the channels of the 256 curvature tags share it. -/
structure IsReflWiredRenormPackageWithGrowthAtBase4D
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (R_aux : ContUnitaryRep G d_F)
    (M₁ : ℕ) (K : ℕ → ℕ) (a_lat g : ℕ → ℝ) (p₀ : ℕ)
    (base : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)) : Prop where
  hp_curv_eq : ∀ a b c d' : Fin 4,
    p_uv (embedTag4D (.curvQuad a b c d')) = p_uv (embedTag4D (.curvQuad 0 1 2 3))
  hcurv_growth : ∃ B_curv : ℝ, 0 ≤ B_curv ∧ ∀ (a b c d' : Fin 4) (m : ℕ),
    a_lat m ^ p₀ *
      (|base.Z_curvQuad a b c d' m| +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          |base.curvQuadMix a b c d' m i j k l|) ≤ B_curv * g m
  hmix_parity : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
    tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
      base.curvQuadMix i j k l m a b c d' = 0
  hfig8_mix : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
    ∀ m : ℕ, base.loopPolyMix (figEightHead a b c d') m = figEightMix a b c d'
  hp_fig8 : ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 →
    p_uv (embedLoopPoly4D (figEightHead a b c d')) = p₀
  hfig8_bare_lo : ∃ c_fig8 : ℝ, 0 < c_fig8 ∧
    ∀ (a b c d' : Fin 4), a ≠ 0 → b ≠ 0 → c ≠ 0 → d' ≠ 0 → ∀ m : ℕ,
      c_fig8 ≤ a_lat m ^ p_uv (embedLoopPoly4D (figEightHead a b c d')) *
        base.Z_loopPoly (figEightHead a b c d') m
  hem_mix : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
    ∀ m : ℕ, base.loopPolyMix (emCovDerivHead j k l) m = emCovDerivMix j k l
  hp_em : ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 →
    p_uv (embedLoopPoly4D (emCovDerivHead j k l)) =
      p₀ + 1
  hem_bare_lo : ∃ c_em : ℝ, 0 < c_em ∧
    ∀ (j k l : Fin 4), j ≠ 0 → k ≠ 0 → l ≠ 0 → ∀ m : ℕ,
      c_em ≤ a_lat m ^ p_uv (embedLoopPoly4D (emCovDerivHead j k l)) *
        base.Z_loopPoly (emCovDerivHead j k l) m
  hinr_shift_refl :
    ∃ v_inr : (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) → Fin 4 →
      ℤ,
      ∀ s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D,
        ∀ᶠ m : ℕ in atTop,
          ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
            (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
            kroneckerThetaSign higherEmbed (Sum.inr s) *
                icnrInrCombo C R_aux base s m (cellRefl0 x) (reflLinkConfig0 U) =
              icnrInrCombo C R_aux base s m
                (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_inr s)) U

/-- **A tower with the package of root 2548 has the package at the base exponent**, at `p₀`
the exponent of its curvature channels. -/
theorem atBase_of_growth
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat g : ℕ → ℝ}
    {base : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackageWithGrowth4D C R_aux M₁ K a_lat g base p_uv higherEmbed) :
    IsReflWiredRenormPackageWithGrowthAtBase4D C R_aux M₁ K a_lat g
      (p_uv (embedTag4D (.curvQuad 0 1 2 3))) base p_uv higherEmbed :=
  { hp_curv_eq := hw.hp_curv_eq
    hcurv_growth := hw.hcurv_growth
    hmix_parity := hw.hmix_parity
    hfig8_mix := hw.hfig8_mix
    hp_fig8 := hw.hp_fig8
    hfig8_bare_lo := hw.hfig8_bare_lo
    hem_mix := hw.hem_mix
    hp_em := hw.hp_em
    hem_bare_lo := hw.hem_bare_lo
    hinr_shift_refl := hw.hinr_shift_refl }

/-- **A tower with the package of root 758 has the package at the base exponent with `g = 1`**,
at `p₀` the exponent of its curvature channels. -/
theorem growthAtBase_of_bounded
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} {C : CompactNonAbelianGaugeCarrier G d} {R_aux : ContUnitaryRep G d_F}
    {M₁ : ℕ} {K : ℕ → ℕ} {a_lat : ℕ → ℝ}
    {base : CurvatureRenormTower4D} {p_uv : FullChannelIdx4D → ℕ}
    {Higher : Type} {higherRank : Higher → ℕ}
    {higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)}
    (hw : IsReflWiredRenormPackage4D C R_aux M₁ K a_lat base p_uv higherEmbed) :
    IsReflWiredRenormPackageWithGrowthAtBase4D C R_aux M₁ K a_lat (fun _ ↦ 1)
      (p_uv (embedTag4D (.curvQuad 0 1 2 3))) base p_uv higherEmbed :=
  atBase_of_growth (growth_of_bounded hw)

private lemma closedLoopPolyCombo_shift_fbg
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {d_r : ℕ} (R : ContUnitaryRep G d_r) (p : ClosedLoopPoly4D)
    (mix : List (ℝ × ClosedLoopPoly4D)) (x v : Site4D N) (U : Link4D N → G) :
    closedLoopPolyCombo R p mix (x + v) (shiftConfig v U) =
      closedLoopPolyCombo R p mix x U := by
  have hpath_sh : ∀ (steps : List (Fin 4 × Bool)) (y : Site4D N),
      pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
    intro steps; induction steps with
    | nil => intro _; rfl
    | cons st rest ih =>
        intro y; simp only [pathHolonomy4D]
        have hst_el : stepLinkElem4D (shiftConfig v U) (y + v) st =
            stepLinkElem4D U y st := by
          unfold stepLinkElem4D
          cases st.2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by
              abel
            rw [hsub, shiftConfig_apply]
          · simp only [↓reduceIte]; exact shiftConfig_apply v U y st.1
        have hst_site : stepSite4D (y + v) st = stepSite4D y st + v := by
          unfold stepSite4D
          cases st.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> abel
        rw [hst_el, hst_site, ih (stepSite4D y st)]
  have hmon : ∀ q : ClosedLoopPoly4D,
      closedLoopMonomial R q (x + v) (shiftConfig v U) = closedLoopMonomial R q x U := by
    intro q; unfold closedLoopMonomial; congr 1
    refine List.map_congr_left fun item _ ↦ ?_
    unfold closedLoopTraceObs
    have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
    by_cases hd : netLoopDisp4D item.2.1 = 0
    · simp only [hd, ↓reduceIte, hadd, hpath_sh]
    · simp only [hd, ↓reduceIte]
  unfold closedLoopPolyCombo
  rw [hmon p]
  congr 2
  exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]

private lemma icnrInrCombo_shift_fbg
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
    (m : ℕ) (x v : Site4D N) (U : Link4D N → G) :
    icnrInrCombo C R_aux base s m (x + v) (shiftConfig v U) =
      icnrInrCombo C R_aux base s m x U := by
  have hplaq_sh : ∀ (y : Site4D N) (μ ν : Fin 4),
      orientedPlaqHolonomy4D (shiftConfig v U) (y + v) μ ν =
        orientedPlaqHolonomy4D U y μ ν := fun y μ ν ↦ by
    unfold orientedPlaqHolonomy4D
    have hs1 : shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    have hs2 : shiftSite4D (y + v) ν = shiftSite4D y ν + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    rw [hs1, hs2, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply,
      shiftConfig_apply]
  rcases s with w | (p | p)
  · change displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) (x + v)
        (shiftConfig v U) = displacedPlaqCombo C.wilsonPlaq w (base.polyMix w m) x U
    have hmon : ∀ u : DisplacedPlaqMonomial4D,
        displacedPlaqMonomial C.wilsonPlaq u (x + v) (shiftConfig v U) =
          displacedPlaqMonomial C.wilsonPlaq u x U := by
      intro u; unfold displacedPlaqMonomial; congr 1
      refine List.map_congr_left fun item _ ↦ ?_
      have hadd : x + v + idxSite N item.1 = (x + idxSite N item.1) + v := by abel
      rw [hadd, hplaq_sh]
    unfold displacedPlaqCombo
    rw [hmon w]
    congr 2
    exact List.map_congr_left fun q _ ↦ by rw [hmon q.2]
  · exact closedLoopPolyCombo_shift_fbg C.rep p (base.loopPolyMix p m) x v U
  · exact closedLoopPolyCombo_shift_fbg R_aux p (base.auxLoopMix p m) x v U

private lemma continuous_shiftConfig_fbg
    {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (v : Site4D N) : Continuous (shiftConfig (G := G) v) := by
  refine continuous_pi fun e ↦ ?_
  have heq : (fun W : Link4D N → G ↦ shiftConfig v W e) =
      fun W ↦ W (e.1 - v, e.2) := funext fun W ↦ by
    have h := shiftConfig_apply v W (e.1 - v) e.2
    rwa [sub_add_cancel] at h
  rw [heq]
  exact continuous_apply _

private lemma continuous_latticeCurvQuadRaw_zero_fbg
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (M : ℕ) [NeZero M] (a b c d' : Fin 4) :
    Continuous (latticeCurvQuadRaw C_carr.rep a b c d' (0 : Site4D (cube4 M))) := by
  let H1 := hypercubicReflWiredTower4D (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  have hl := latticeChannelObs4D_laws C_carr R_aux (fun _ ↦ M)
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) H1
    (Sum.inl (.curvQuad a b c d')) 0
  have hobs : latticeChannelObs4D C_carr R_aux (fun _ ↦ M) (fun _ _ _ ↦ 0) H1
      (Sum.inl (.curvQuad a b c d')) 0 (0 : Site4D (cube4 M)) =
      latticeCurvQuadRaw C_carr.rep a b c d' 0 := by
    funext V
    simp only [latticeChannelObs4D]
    change (1 : ℝ)⁻¹ ^ 4 * latticeCurvQuadRaw C_carr.rep a b c d' 0 V +
      (∑ _, ∑ _, ∑ _, ∑ _, 0 * _) + 0 * 0 - 0 = _
    simp
  have hc0 := hl.2.2.2 0
  rwa [hobs] at hc0

private lemma continuous_icnrInrCombo_zero_fbg
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (N_lat : ℕ → ℕ) [∀ m, NeZero (N_lat m)]
    (base : CurvatureRenormTower4D)
    (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D) (m : ℕ) :
    Continuous (icnrInrCombo C_carr R_aux base s m (0 : Site4D (cube4 (N_lat m)))) := by
  have hl := latticeChannelObs4D_laws C_carr R_aux N_lat
    (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ continuous_const) base (Sum.inr s) m
  let Z_s : ℝ := match s with
    | Sum.inl w => base.Z_poly w m
    | Sum.inr (Sum.inl p) => base.Z_loopPoly p m
    | Sum.inr (Sum.inr p) => base.Z_auxLoop p m
  let c_s : ℝ := match s with
    | Sum.inl w => base.c_poly w m
    | Sum.inr (Sum.inl p) => base.c_loopPoly p m
    | Sum.inr (Sum.inr p) => base.c_auxLoop p m
  have hZ_ne : Z_s ≠ 0 := by
    rcases s with w | (p | p)
    · exact (base.hZ_poly_pos w m).ne'
    · exact (base.hZ_loopPoly_pos p m).ne'
    · exact (base.hZ_auxLoop_pos p m).ne'
  have hobs : latticeChannelObs4D C_carr R_aux N_lat (fun _ _ _ ↦ 0) base
      (Sum.inr s) m (0 : Site4D (cube4 (N_lat m))) =
      fun V ↦ Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s) := by
    funext V
    dsimp only [Z_s, c_s]
    rcases s with w | (p | p) <;> rfl
  have hc0 := hl.2.2.2 0
  rw [hobs] at hc0
  have hc1 : Continuous (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) :=
    (continuous_const.mul hc0).add continuous_const
  have hid : (fun V : Link4D (cube4 (N_lat m)) → G ↦
      Z_s⁻¹ * (Z_s * (icnrInrCombo C_carr R_aux base s m 0 V - c_s)) + c_s) =
      icnrInrCombo C_carr R_aux base s m 0 := by
    funext V
    rw [← mul_assoc, inv_mul_cancel₀ hZ_ne, one_mul, sub_add_cancel]
  rwa [hid] at hc1

private lemma centredShiftScale_affine_fbg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β c d_sub : ℝ)
    (f : Site4D N → (Link4D N → G) → ℝ) (hf0 : Continuous (f 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ c * (f y W - d_sub)) x U =
      (A * c) * centredShiftScale s 1 β N f x U := by
  unfold centredShiftScale aff fieldMean
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hf0 continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]
  ring

private lemma centredShiftScale_finsetSum_fbg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (A β d_sub : ℝ)
    {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (f : ι → Site4D N → (Link4D N → G) → ℝ)
    (hf0 : ∀ i ∈ S, Continuous (f i 0))
    (x : Site4D N) (U : Link4D N → G) :
    centredShiftScale s A β N (fun y W ↦ (∑ i ∈ S, w i * f i y W) - d_sub) x U =
      A * ∑ i ∈ S, w i * centredShiftScale s 1 β N (f i) x U := by
  unfold centredShiftScale aff fieldMean
  have hsum_c : Continuous (fun W : Link4D N → G ↦ ∑ i ∈ S, w i * f i 0 W) :=
    continuous_finsetSum S fun i hi ↦ continuous_const.mul (hf0 i hi)
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hsum_c continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N,
    Aperanton.Peristrophe.ymExpect4D_sum hs β S (fun i W ↦ w i * f i 0 W)
      (fun i hi ↦ continuous_const.mul (hf0 i hi))]
  have hmul_each : (∑ i ∈ S, ymExpect4D G s β N (fun W ↦ w i * f i 0 W)) =
      ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) :=
    Finset.sum_congr rfl fun i _ ↦
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (w i) (f i 0)
  rw [hmul_each]
  have hdiff : (∑ i ∈ S, w i * f i x U) - d_sub -
        ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
      ∑ i ∈ S, w i * (1 * (f i x U - ymExpect4D G s β N (f i 0))) := by
    have hsub_d : (∑ i ∈ S, w i * f i x U) - d_sub -
          ((∑ i ∈ S, w i * ymExpect4D G s β N (f i 0)) - d_sub) =
        (∑ i ∈ S, w i * f i x U) - ∑ i ∈ S, w i * ymExpect4D G s β N (f i 0) := by
      ring
    rw [hsub_d, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]

private lemma tagThetaSign4D_curvQuad_symm_fbg (i j k l : Fin 4) :
    tagThetaSign4D (.curvQuad j i k l) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad i j l k) = tagThetaSign4D (.curvQuad i j k l) ∧
    tagThetaSign4D (.curvQuad k l i j) = tagThetaSign4D (.curvQuad i j k l) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [tagThetaSign4D] <;> ring

private lemma riemSymCurvMix_parity_zero_fbg
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ →
      Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hpar : ∀ (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4),
      tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l) →
        M i j k l m a b c d' = 0)
    (i j k l : Fin 4) (m : ℕ) (a b c d' : Fin 4)
    (hne : tagThetaSign4D (.curvQuad a b c d') ≠ tagThetaSign4D (.curvQuad i j k l)) :
    riemSymCurvMix M i j k l m a b c d' = 0 := by
  have hL : ∀ p q r s : Fin 4,
      tagThetaSign4D (.curvQuad p q r s) = tagThetaSign4D (.curvQuad i j k l) →
      ∀ u v w z : Fin 4,
      tagThetaSign4D (.curvQuad u v w z) = tagThetaSign4D (.curvQuad a b c d') →
      M p q r s m u v w z = 0 := fun p q r s h1 u v w z h2 ↦
    hpar p q r s m u v w z (by rw [h1, h2]; exact hne)
  have sL1 := (tagThetaSign4D_curvQuad_symm_fbg i j k l).1
  have sL2 := (tagThetaSign4D_curvQuad_symm_fbg i j k l).2.1
  have sL3 := (tagThetaSign4D_curvQuad_symm_fbg i j l k).1.trans sL2
  have sL4 := (tagThetaSign4D_curvQuad_symm_fbg i j k l).2.2
  have sL5 := (tagThetaSign4D_curvQuad_symm_fbg k l i j).1.trans sL4
  have sL6 := (tagThetaSign4D_curvQuad_symm_fbg k l i j).2.1.trans sL4
  have sL7 := (tagThetaSign4D_curvQuad_symm_fbg k l j i).1.trans sL6
  have sR1 := (tagThetaSign4D_curvQuad_symm_fbg a b c d').1
  have sR2 := (tagThetaSign4D_curvQuad_symm_fbg a b c d').2.1
  have sR3 := (tagThetaSign4D_curvQuad_symm_fbg a b d' c).1.trans sR2
  have sR4 := (tagThetaSign4D_curvQuad_symm_fbg a b c d').2.2
  have sR5 := (tagThetaSign4D_curvQuad_symm_fbg c d' a b).1.trans sR4
  have sR6 := (tagThetaSign4D_curvQuad_symm_fbg c d' a b).2.1.trans sR4
  have sR7 := (tagThetaSign4D_curvQuad_symm_fbg c d' b a).1.trans sR6
  unfold riemSymCurvMix
  rw [hL i j k l rfl a b c d' rfl, hL j i k l sL1 b a c d' sR1,
    hL i j l k sL2 a b d' c sR2, hL j i l k sL3 b a d' c sR3,
    hL k l i j sL4 c d' a b sR4, hL l k i j sL5 d' c a b sR5,
    hL k l j i sL6 c d' b a sR6, hL l k j i sL7 d' c b a sR7]
  ring

private lemma riemSym_single_coeff_abs_le_fbg
    {Z : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ → ℝ}
    {M : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ →
      Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {a_m B_curv : ℝ} {p_c m : ℕ} (ha_nn : 0 ≤ a_m)
    (hbdd : ∀ a b c d' : Fin 4,
      a_m ^ p_c * (|Z a b c d' m| +
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          |M a b c d' m i j k l|) ≤ B_curv)
    (i j k l a b c d' : Fin 4) :
    a_m ^ p_c *
      (|if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| +
        |riemSymCurvMix M i j k l m a b c d'|) ≤ 2 * B_curv := by
  have hZ_single : ∀ p q r s : Fin 4, a_m ^ p_c * |Z p q r s m| ≤ B_curv :=
    fun p q r s ↦ by
      have hsum_nn : 0 ≤ ∑ u : Fin 4, ∑ v : Fin 4, ∑ w : Fin 4, ∑ z : Fin 4,
          |M p q r s m u v w z| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h1 : a_m ^ p_c * |Z p q r s m| ≤
          a_m ^ p_c *
            (|Z p q r s m| + ∑ u, ∑ v, ∑ w, ∑ z, |M p q r s m u v w z|) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ha_nn p_c)
      exact h1.trans (hbdd p q r s)
  have hM_single : ∀ p q r s u v w z : Fin 4,
      a_m ^ p_c * |M p q r s m u v w z| ≤ B_curv := fun p q r s u v w z ↦ by
    have hle1 : |M p q r s m u v w z| ≤
        ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'| := by
      have s4 := Finset.single_le_sum (f := fun z' : Fin 4 ↦ |M p q r s m u v w z'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)
      have s3 := Finset.single_le_sum
        (f := fun w' : Fin 4 ↦ ∑ z', |M p q r s m u v w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
      have s2 := Finset.single_le_sum
        (f := fun v' : Fin 4 ↦ ∑ w', ∑ z', |M p q r s m u v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)
      have s1 := Finset.single_le_sum
        (f := fun u' : Fin 4 ↦ ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)
      linarith
    have h1 : a_m ^ p_c * |M p q r s m u v w z| ≤
        a_m ^ p_c *
          (|Z p q r s m| + ∑ u', ∑ v', ∑ w', ∑ z', |M p q r s m u' v' w' z'|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Z p q r s m)])
        (pow_nonneg ha_nn p_c)
    exact h1.trans (hbdd p q r s)
  have hZ_riem : a_m ^ p_c * |riemSymCurvZ Z i j k l m| ≤ B_curv := by
    unfold riemSymCurvZ
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
        Z k l i j m + Z l k i j m + Z k l j i m + Z l k j i m| ≤
        |Z i j k l m| + |Z j i k l m| + |Z i j l k m| + |Z j i l k m| +
        |Z k l i j m| + |Z l k i j m| + |Z k l j i m| + |Z l k j i m| := by
      linarith [abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m + Z k l j i m) (Z l k j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m + Z l k i j m) (Z k l j i m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m +
          Z k l i j m) (Z l k i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m + Z j i l k m)
          (Z k l i j m),
        abs_add_le (Z i j k l m + Z j i k l m + Z i j l k m) (Z j i l k m),
        abs_add_le (Z i j k l m + Z j i k l m) (Z i j l k m),
        abs_add_le (Z i j k l m) (Z j i k l m)]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hZ_single i j k l, hZ_single j i k l, hZ_single i j l k,
      hZ_single j i l k, hZ_single k l i j, hZ_single l k i j,
      hZ_single k l j i, hZ_single l k j i]
  have hM_riem : a_m ^ p_c * |riemSymCurvMix M i j k l m a b c d'| ≤ B_curv := by
    unfold riemSymCurvMix
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have h8 : |M i j k l m a b c d' + M j i k l m b a c d' +
        M i j l k m a b d' c + M j i l k m b a d' c +
        M k l i j m c d' a b + M l k i j m d' c a b +
        M k l j i m c d' b a + M l k j i m d' c b a| ≤
        |M i j k l m a b c d'| + |M j i k l m b a c d'| +
        |M i j l k m a b d' c| + |M j i l k m b a d' c| +
        |M k l i j m c d' a b| + |M l k i j m d' c a b| +
        |M k l j i m c d' b a| + |M l k j i m d' c b a| := by
      linarith [abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b + M k l j i m c d' b a)
          (M l k j i m d' c b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b + M l k i j m d' c a b) (M k l j i m c d' b a),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c +
          M k l i j m c d' a b) (M l k i j m d' c a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c + M j i l k m b a d' c) (M k l i j m c d' a b),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d' +
          M i j l k m a b d' c) (M j i l k m b a d' c),
        abs_add_le (M i j k l m a b c d' + M j i k l m b a c d')
          (M i j l k m a b d' c),
        abs_add_le (M i j k l m a b c d') (M j i k l m b a c d')]
    have hm := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ a_m ^ p_c * (1 / 8))
    linarith [hM_single i j k l a b c d', hM_single j i k l b a c d',
      hM_single i j l k a b d' c, hM_single j i l k b a d' c,
      hM_single k l i j c d' a b, hM_single l k i j d' c a b,
      hM_single k l j i c d' b a, hM_single l k j i d' c b a]
  have hZ_ite : a_m ^ p_c *
      |if (a, b, c, d') = (i, j, k, l) then riemSymCurvZ Z i j k l m else 0| ≤
      B_curv := by
    by_cases he : (a, b, c, d') = (i, j, k, l)
    · simp only [he, ↓reduceIte]; exact hZ_riem
    · simp only [he, ↓reduceIte, abs_zero, mul_zero]
      linarith [hZ_riem,
        mul_nonneg (pow_nonneg ha_nn p_c) (abs_nonneg (riemSymCurvZ Z i j k l m))]
  linarith

private lemma curvQuad_slot_decomp_fbg
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C_carr : CompactNonAbelianGaugeCarrier G d)
    (R_aux : ContUnitaryRep G d_F) (M₁ : ℕ) (K : ℕ → ℕ)
    [∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m)]
    (a_lat β_sc : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    {s_sc : G → ℝ} (hs_cont : Continuous s_sc)
    (hs_conj : ∀ g u : G, s_sc (g * u * g⁻¹) = s_sc u)
    (hs_inv : ∀ u : G, s_sc u⁻¹ = s_sc u)
    (base_renorm : CurvatureRenormTower4D) (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (g : ℕ → ℝ) (hg_one : ∀ m : ℕ, 1 ≤ g m)
    {p₀ : ℕ}
    (hwired : IsReflWiredRenormPackageWithGrowthAtBase4D C_carr R_aux M₁ K a_lat g p₀
      base_renorm p_uv higherEmbed)
    (θ_sign : FullChannelIdx4D → ℝ)
    (hθ_tag : ∀ t : CurvatureChannelTag4D, θ_sign (embedTag4D t) = tagThetaSign4D t)
    (φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (swLevel : FullChannelIdx4D → ℕ)
    (hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), swLevel (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => base_renorm.Z_poly w m
           | Sum.inr (Sum.inl p) => base_renorm.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => base_renorm.Z_auxLoop p m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrInrCombo C_carr R_aux base_renorm s m) x U)
    (hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      swLevel (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then
                riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix base_renorm.curvQuadMix i j k l m
                q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W)
    (i j k l : Fin 4) :
    ∃ (k_sh : ℕ) (c_sh : Fin k_sh → ℕ → ℝ) (B_sh : Fin k_sh → ℝ)
      (γ_sh : Fin k_sh → FullChannelIdx4D) (v_sh : Fin k_sh → Fin 4 → ℤ)
      (k_dm : ℕ) (c_dm : Fin k_dm → ℕ → ℝ) (B_dm : Fin k_dm → ℝ)
      (γ_dm : Fin k_dm → FullChannelIdx4D),
      (∀ r : Fin k_sh, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r * g m) ∧
      (∀ r : Fin k_dm, ∀ᶠ m : ℕ in atTop, |c_dm r m| ≤ B_dm r * (g m * a_lat m)) ∧
      (∀ᶠ m : ℕ in atTop,
        ∀ (x : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
          (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
          cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
              (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
            φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
          (∑ r : Fin k_sh, c_sh r m *
            (φ_sc (γ_sh r) m
              (x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (v_sh r)) U -
              φ_sc (γ_sh r) m x U)) +
          ∑ r : Fin k_dm, c_dm r m * φ_sc (γ_dm r) m x U) := by
  obtain ⟨B_curv, hB_curv0, hcurv_bdd⟩ := hwired.hcurv_growth
  have hg_pos : ∀ m : ℕ, 0 < g m := fun m ↦ lt_of_lt_of_le one_pos (hg_one m)
  obtain ⟨c_fig8, hc_fig8_pos, hfig8_lo⟩ := hwired.hfig8_bare_lo
  obtain ⟨c_em, hc_em_pos, hem_lo⟩ := hwired.hem_bare_lo
  let p_c : ℕ := p₀
  let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℕ → ℝ := fun q m ↦
    (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0) +
      riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
  have hw_bdd : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      a_lat m ^ p_c * |w_q q m| ≤ 2 * (B_curv * g m) := by
    intro q m
    have htri := abs_add_le
      (if q = (i, j, k, l) then riemSymCurvZ base_renorm.Z_curvQuad i j k l m else 0)
      (riemSymCurvMix base_renorm.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2)
    have hm1 := mul_le_mul_of_nonneg_left htri (pow_nonneg (ha_pos m).le p_c)
    exact hm1.trans (riemSym_single_coeff_abs_le_fbg (ha_pos m).le
      (fun a b c d' ↦ hcurv_bdd a b c d' m) i j k l q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hw_par : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : ℕ),
      w_q q m * θ_sign (Sum.inl (.curvQuad i j k l)) =
        w_q q m * tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    intro q m
    have hθ_eq : θ_sign (Sum.inl (.curvQuad i j k l)) =
        tagThetaSign4D (.curvQuad i j k l) := hθ_tag (.curvQuad i j k l)
    rw [hθ_eq]
    by_cases hsame : tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) =
        tagThetaSign4D (.curvQuad i j k l)
    · rw [hsame]
    · have hne_q : q ≠ (i, j, k, l) := by rintro rfl; exact hsame rfl
      have hmix0 := riemSymCurvMix_parity_zero_fbg hwired.hmix_parity i j k l m
        q.1 q.2.1 q.2.2.1 q.2.2.2 hsame
      dsimp only [w_q]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_q, zero_add, hmix0,
        zero_mul, zero_mul]
  let isMM : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → Prop := fun q ↦
    ¬ (q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2) ∧
      q.1 ≠ 0 ∧ q.2.1 ≠ 0 ∧ q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0
  let emSpec : (Fin 4 × Fin 4 × Fin 4 × Fin 4) →
      Option (ℝ × Fin 4 × Fin 4 × Fin 4) := fun q ↦
    let a := q.1; let b := q.2.1; let c := q.2.2.1; let d' := q.2.2.2
    if a = b ∨ c = d' then none
    else if a = 0 then
      if c = 0 ∨ d' = 0 then none else some (1, b, c, d')
    else if b = 0 then
      if c = 0 ∨ d' = 0 then none else some (-1, a, c, d')
    else if c = 0 then
      some (1, d', a, b)
    else if d' = 0 then
      some (-1, c, a, b)
    else none
  let γ_sh : Fin 256 → FullChannelIdx4D := fun r ↦
    let q := equivCurv256.symm r
    embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
  let v_sh : Fin 256 → Fin 4 → ℤ := fun _ ↦ Pi.single 0 1
  let c_sh : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    @dite ℝ (isMM q) (Classical.propDecidable _)
      (fun _ ↦ (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹)
      (fun _ ↦ 0)
  let B_sh : Fin 256 → ℝ := fun _ ↦ B_curv / c_fig8
  let γ_dm' : Fin 256 → FullChannelIdx4D := fun r ↦
    match emSpec (equivCurv256.symm r) with
    | some (_, j', k', l') => embedLoopPoly4D (emCovDerivHead j' k' l')
    | none => embedTag4D .scalar0pp
  let c_dm : Fin 256 → ℕ → ℝ := fun r m ↦
    let q := equivCurv256.symm r
    match emSpec q with
    | some (sgn, j', k', l') =>
        sgn * (1 / 2 : ℝ) * w_q q m *
          (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹
    | none => 0
  have hc_sh_bdd : ∀ r : Fin 256, ∀ᶠ m : ℕ in atTop, |c_sh r m| ≤ B_sh r * g m := by
    intro r
    refine Eventually.of_forall fun m ↦ ?_
    dsimp only [c_sh, B_sh]
    set q := equivCurv256.symm r
    by_cases hmm : isMM q
    · simp only [hmm, ↓reduceDIte]
      have hlo := hfig8_lo q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2 m
      rw [hwired.hp_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2
        hmm.2.1 hmm.2.2.1 hmm.2.2.2.1 hmm.2.2.2.2] at hlo
      have hZ_pos :=
        base_renorm.hZ_loopPoly_pos (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m
      have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos (ha_pos m) p_c
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_inv, abs_of_pos hZ_pos]
      have h1 : (1 / 2 : ℝ) * |w_q q m| *
            (base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m)⁻¹ =
          ((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
            (a_lat m ^ p_c *
              base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m) := by
        field_simp [ha_pow_pos.ne', hZ_pos.ne']
      have e : B_curv / c_fig8 * g m = B_curv * g m / c_fig8 := by ring
      rw [h1, e, div_le_div_iff₀ (hc_fig8_pos.trans_le hlo) hc_fig8_pos]
      have hw_m := hw_bdd q m
      have hBg0 : (0 : ℝ) ≤ 2 * (B_curv * g m) := by
        linarith [mul_nonneg hB_curv0 (hg_pos m).le]
      nlinarith [mul_le_mul hw_m hlo hc_fig8_pos.le hBg0]
    · simp only [hmm, ↓reduceDIte, abs_zero]
      exact mul_nonneg (div_nonneg hB_curv0 hc_fig8_pos.le) (hg_pos m).le
  have hemSpec_nz : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (sgn : ℝ)
      (j' k' l' : Fin 4),
      emSpec q = some (sgn, j', k', l') →
      (|sgn| = 1) ∧ j' ≠ 0 ∧ k' ≠ 0 ∧ l' ≠ 0 := by
    intro q sgn j' k' l' hsp_eq
    dsimp only [emSpec] at hsp_eq
    by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [hdeg] at hsp_eq
    · simp only [hdeg, ↓reduceIte] at hsp_eq
      have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
      by_cases ha0 : q.1 = 0
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [hcd0] at hsp_eq
        · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
          rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨by norm_num, fun hb0 ↦ hab (ha0.trans hb0.symm),
            fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
      · simp only [ha0, ↓reduceIte] at hsp_eq
        by_cases hb0 : q.2.1 = 0
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [hcd0] at hsp_eq
          · simp only [hcd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, ha0,
              fun hc0 ↦ hcd0 (Or.inl hc0), fun hd0 ↦ hcd0 (Or.inr hd0)⟩
        · simp only [hb0, ↓reduceIte] at hsp_eq
          by_cases hc0 : q.2.2.1 = 0
          · simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
            rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
            exact ⟨by norm_num, fun hd0 ↦ hcd (hc0.trans hd0.symm), ha0, hb0⟩
          · simp only [hc0, ↓reduceIte] at hsp_eq
            by_cases hd0 : q.2.2.2 = 0
            · simp only [hd0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsp_eq
              rcases hsp_eq with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by norm_num, hc0, ha0, hb0⟩
            · simp [hd0] at hsp_eq
  let B_dm : Fin 256 → ℝ := fun _ ↦ B_curv / c_em
  have hc_dm_bdd : ∀ r : Fin 256, ∀ᶠ m : ℕ in atTop,
      |c_dm r m| ≤ B_dm r * (g m * a_lat m) := by
    intro r
    refine Eventually.of_forall fun m ↦ ?_
    set q := equivCurv256.symm r
    cases hem_r : emSpec q with
    | none =>
        have h0 : c_dm r m = 0 := by simp [c_dm, q, hem_r]
        rw [h0, abs_zero]
        exact mul_nonneg (div_nonneg hB_curv0 hc_em_pos.le)
          (mul_nonneg (hg_pos m).le (ha_pos m).le)
    | some val =>
        rcases val with ⟨sgn, j', k', l'⟩
        obtain ⟨hsgn1, hj0, hk0, hl0⟩ := hemSpec_nz q sgn j' k' l' hem_r
        dsimp only [c_dm, B_dm]
        rw [show equivCurv256.symm r = q from rfl, hem_r]
        have hlo := hem_lo j' k' l' hj0 hk0 hl0 m
        rw [hwired.hp_em j' k' l' hj0 hk0 hl0, pow_succ'] at hlo
        have hZ_pos := base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m
        have ha_pos_m := ha_pos m
        have ha_pow_pos : 0 < a_lat m ^ p_c := pow_pos ha_pos_m p_c
        rw [abs_mul, abs_mul, abs_mul, hsgn1, one_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_inv, abs_of_pos hZ_pos]
        have h1 : (1 / 2 : ℝ) * |w_q q m| *
              (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹ =
            (((1 / 2 : ℝ) * (a_lat m ^ p_c * |w_q q m|)) /
              (a_lat m * a_lat m ^ p_c *
                base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)) * a_lat m := by
          field_simp [ha_pos_m.ne', ha_pow_pos.ne', hZ_pos.ne']
        have e : B_curv / c_em * (g m * a_lat m) = B_curv * g m / c_em * a_lat m := by
          ring
        rw [h1, e]
        refine mul_le_mul_of_nonneg_right ?_ ha_pos_m.le
        change _ / (a_lat m * a_lat m ^ p₀ *
          base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m) ≤ B_curv * g m / c_em
        rw [div_le_div_iff₀ (hc_em_pos.trans_le hlo) hc_em_pos]
        have hw_m := hw_bdd q m
        have hBg0 : (0 : ℝ) ≤ 2 * (B_curv * g m) := by
          linarith [mul_nonneg hB_curv0 (hg_pos m).le]
        nlinarith [mul_le_mul hw_m hlo hc_em_pos.le hBg0]
  have hev_tag : ∀ᶠ m : ℕ in atTop, swLevel (Sum.inl (.curvQuad i j k l)) ≤ m :=
    Filter.eventually_ge_atTop _
  have hev_f8 : ∀ᶠ m : ℕ in atTop, ∀ a b c d' : Fin 4,
      swLevel (embedLoopPoly4D (figEightHead a b c d')) ≤ m :=
    Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦
      Filter.eventually_all.mpr fun c ↦ Filter.eventually_all.mpr fun d' ↦
        Filter.eventually_ge_atTop _
  have hev_em : ∀ᶠ m : ℕ in atTop, ∀ j' k' l' : Fin 4,
      swLevel (embedLoopPoly4D (emCovDerivHead j' k' l')) ≤ m :=
    Filter.eventually_all.mpr fun j' ↦ Filter.eventually_all.mpr fun k' ↦
      Filter.eventually_all.mpr fun l' ↦ Filter.eventually_ge_atTop _
  refine ⟨256, c_sh, B_sh, γ_sh, v_sh, 256, c_dm, B_dm, γ_dm', hc_sh_bdd, hc_dm_bdd, ?_⟩
  filter_upwards [hev_tag, hev_f8, hev_em] with m hsw_tag hsw_fig8 hsw_em x U
  have hφ_curv_exp := hcurv_obs_eq i j k l m hsw_tag
  have hloop_all := curvQuadRaw_all256_cellRefl0_and_loopCombo
    (N := cube4 (twoLoopTorusSide M₁ K m)) C_carr.rep
  have hcurv_c0 := fun a b c d' ↦ continuous_latticeCurvQuadRaw_zero_fbg
    C_carr R_aux (twoLoopTorusSide M₁ K m) a b c d'
  have hrem_shift : ∀ (q : Fin 4 × Fin 4 × Fin 4 × Fin 4)
      (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
        (y + v) (shiftConfig v W) =
      icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
    intro q y v W
    have hraw_sh : ∀ (a b c d' : Fin 4)
        (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        latticeCurvQuadRaw C_carr.rep a b c d' (z + v) (shiftConfig v W) =
          latticeCurvQuadRaw C_carr.rep a b c d' z W := by
      intro a b c d' z
      rw [← (hloop_all.2.1 a b c d').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.1 a b c d').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_fbg C_carr.rep
        (figEightHead a b c d') (figEightMix a b c d') z v W
    have hcov_sh : ∀ (j' k' l' : Fin 4)
        (z : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' (z + v) (shiftConfig v W) =
          icnrCurvQuadCovDerivRem C_carr.rep j' k' l' z W := by
      intro j' k' l' z
      rw [← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 (z + v) (shiftConfig v W),
        ← (hloop_all.2.2.2.1 j' k' l').2.2.2.2 z W]
      exact closedLoopPolyCombo_shift_fbg C_carr.rep
        (emCovDerivHead j' k' l') (emCovDerivMix j' k' l') z v W
    have hs0 : shiftSite4D (y + v) 0 = shiftSite4D y 0 + v := by
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp [h2b]
        · simp only [h2b, ↓reduceIte]; exact hcov_sh _ _ _ y
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp [h3b]
          · simp only [h3b, ↓reduceIte, hcov_sh]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]; exact hcov_sh _ _ _ y
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte, hcov_sh]
            · simp only [h5, ↓reduceIte, hs0, hraw_sh]
  have hrem_cont0 : ∀ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      Continuous (icnrCurvQuadAllReflRem C_carr.rep
        q.1 q.2.1 q.2.2.1 q.2.2.2
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
    intro q
    have hcov_c : ∀ {j' k' l' : Fin 4}, j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
        Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      intro j' k' l' hj' hk' hl'
      have heq : icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
          (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m))) =
          icnrInrCombo C_carr R_aux base_renorm
            (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m 0 := by
        funext U'
        dsimp only [icnrInrCombo]
        rw [hwired.hem_mix j' k' l' hj' hk' hl' m,
          (hloop_all.2.2.2.1 j' k' l').2.2.2.2 0 U']
      rw [heq]
      exact continuous_icnrInrCombo_zero_fbg C_carr R_aux (twoLoopTorusSide M₁ K)
        base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
    unfold icnrCurvQuadAllReflRem
    by_cases h1 : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
    · simp only [h1, ↓reduceIte]; exact continuous_const
    · simp only [h1, ↓reduceIte]
      have hab : q.1 ≠ q.2.1 := fun h ↦ h1 (Or.inl h)
      have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ h1 (Or.inr h)
      by_cases h2 : q.1 = 0
      · simp only [h2, ↓reduceIte]
        by_cases h2b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · simp only [h2b, ↓reduceIte]; exact continuous_const
        · simp only [h2b, ↓reduceIte]
          exact hcov_c (fun hb ↦ hab (h2.trans hb.symm))
            (fun hc ↦ h2b (Or.inl hc)) (fun hd ↦ h2b (Or.inr hd))
      · simp only [h2, ↓reduceIte]
        by_cases h3 : q.2.1 = 0
        · simp only [h3, ↓reduceIte]
          by_cases h3b : q.2.2.1 = 0 ∨ q.2.2.2 = 0
          · simp only [h3b, ↓reduceIte]; exact continuous_const
          · simp only [h3b, ↓reduceIte]
            exact (hcov_c h2 (fun hc ↦ h3b (Or.inl hc))
              (fun hd ↦ h3b (Or.inr hd))).neg
        · simp only [h3, ↓reduceIte]
          by_cases h4 : q.2.2.1 = 0
          · simp only [h4, ↓reduceIte]
            exact hcov_c (fun hd ↦ hcd (h4.trans hd.symm)) h2 h3
          · simp only [h4, ↓reduceIte]
            by_cases h5 : q.2.2.2 = 0
            · simp only [h5, ↓reduceIte]; exact (hcov_c h4 h2 h3).neg
            · simp only [h5, ↓reduceIte]
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) := by
                have hraw_sh : ∀ W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G,
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W =
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := by
                  intro W
                  rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 _ W,
                    ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 0 _]
                  have hs := closedLoopPolyCombo_shift_fbg C_carr.rep
                    (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2)
                    (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs
                  exact hs.symm
                rw [funext hraw_sh]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_fbg (-(shiftSite4D 0 0)))
              exact hsh_c.sub (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hpart_diff : cellRefl0SymPartner (θ_sign (Sum.inl (.curvQuad i j k l)))
        (φ_sc (Sum.inl (.curvQuad i j k l)) m) x U -
      φ_sc (Sum.inl (.curvQuad i j k l)) m x U =
      ∑ r : Fin 256,
        ((1 / 2 : ℝ) * w_q (equivCurv256.symm r) m) *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (icnrCurvQuadAllReflRem C_carr.rep
              (equivCurv256.symm r).1 (equivCurv256.symm r).2.1
              (equivCurv256.symm r).2.2.1 (equivCurv256.symm r).2.2.2) x U := by
    unfold cellRefl0SymPartner
    rw [hφ_curv_exp x U, hφ_curv_exp (cellRefl0 x) (reflLinkConfig0 U)]
    have hmul_sum : θ_sign (Sum.inl (.curvQuad i j k l)) *
          (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hpq := hw_par q m
      linear_combination
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
          (cellRefl0 x) (reflLinkConfig0 U) * hpq
    rw [hmul_sum]
    have hhalf_sub : (1 / 2 : ℝ) *
          ((∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) +
            (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
              (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (cellRefl0 x) (reflLinkConfig0 U)))) -
        (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q m *
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) =
        ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, ((1 / 2 : ℝ) * w_q q m) *
          (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
              (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
              (cellRefl0 x) (reflLinkConfig0 U) -
          centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hhalf_sub, ← Equiv.sum_comp equivCurv256.symm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set q := equivCurv256.symm r
    have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
        (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
          (y + v) (shiftConfig v W) =
        latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
      intro y v W
      rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 (y + v) (shiftConfig v W),
        ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
      exact closedLoopPolyCombo_shift_fbg C_carr.rep
        (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
        (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
    have hcs_rel := centredShiftScale_cellRefl0_of_shift_add_rem hs_cont hs_conj hs_inv
      1 (β_sc m) (tagThetaSign4D (.curvQuad q.1 q.2.1 q.2.2.1 q.2.2.2)) 0
      (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
      (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2) (hrem_cont0 q) hraw_sh (hrem_shift q)
      (fun y W ↦ by rw [add_zero]; exact hloop_all.1 q.1 q.2.1 q.2.2.1 q.2.2.2 y W)
      x U
    rw [add_zero] at hcs_rel
    rw [hcs_rel, add_sub_cancel_left]
  rw [hpart_diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set q := equivCurv256.symm r
  have hcs_zero : centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
      (fun _ _ ↦ (0 : ℝ)) x U = 0 := by
    unfold centredShiftScale aff fieldMean
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs_cont (β_sc m)
      (cube4 (twoLoopTorusSide M₁ K m)), sub_self, mul_zero]
  have hem_match : ∀ (sgn : ℝ) (j' k' l' : Fin 4),
      j' ≠ 0 → k' ≠ 0 → l' ≠ 0 →
      icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
          C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
        (fun y W ↦ sgn * icnrCurvQuadCovDerivRem C_carr.rep j' k' l' y W) →
      ((1 / 2 : ℝ) * w_q q m) *
        centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
          (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
      (sgn * (1 / 2 : ℝ) * w_q q m *
        (base_renorm.Z_loopPoly (emCovDerivHead j' k' l') m)⁻¹) *
        φ_sc (embedLoopPoly4D (emCovDerivHead j' k' l')) m x U := by
    intro sgn j' k' l' hj' hk' hl' hrem_eq
    have hZ_ne := (base_renorm.hZ_loopPoly_pos (emCovDerivHead j' k' l') m).ne'
    have hobs_em := hinr_obs_eq (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
      (hsw_em j' k' l') x U
    have hcombo_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr R_aux base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m =
        icnrCurvQuadCovDerivRem C_carr.rep j' k' l' := by
      funext y W
      dsimp only [icnrInrCombo]
      rw [hwired.hem_mix j' k' l' hj' hk' hl' m]
      exact (hloop_all.2.2.2.1 j' k' l').2.2.2.2 y W
    rw [hcombo_eq] at hobs_em
    have hcov_c : Continuous (icnrCurvQuadCovDerivRem C_carr.rep j' k' l'
        (0 : Site4D (cube4 (twoLoopTorusSide M₁ K m)))) := by
      rw [← hcombo_eq]
      exact continuous_icnrInrCombo_zero_fbg C_carr R_aux (twoLoopTorusSide M₁ K)
        base_renorm (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) m
    have hlin := centredShiftScale_affine_fbg hs_cont 1 (β_sc m) sgn 0
      (icnrCurvQuadCovDerivRem C_carr.rep j' k' l') hcov_c x U
    simp only [sub_zero, one_mul] at hlin
    have hemb : embedLoopPoly4D (emCovDerivHead j' k' l') =
        Sum.inr (Sum.inr (Sum.inl (emCovDerivHead j' k' l'))) := rfl
    rw [hemb, hrem_eq, hlin, hobs_em]
    field_simp [hZ_ne]
  by_cases hdeg : q.1 = q.2.1 ∨ q.2.2.1 = q.2.2.2
  · have hmm_f : ¬ isMM q := fun hm ↦ hm.1 hdeg
    have hem_n : emSpec q = none := by
      unfold emSpec; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
        C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
      funext y W; unfold icnrCurvQuadAllReflRem
      exact ite_eq_left_iff.mpr fun h ↦ absurd hdeg h
    dsimp only [c_sh, c_dm]
    rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
    simp [hmm_f, hem_n]
  · have hab : q.1 ≠ q.2.1 := fun h ↦ hdeg (Or.inl h)
    have hcd : q.2.2.1 ≠ q.2.2.2 := fun h ↦ hdeg (Or.inr h)
    by_cases ha0 : q.1 = 0
    · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.1 ha0
      by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
      · have hem_n : emSpec q = none := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        dsimp only [c_sh, c_dm]
        rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
        simp [hmm_f, hem_n]
      · have hem_s : emSpec q = some (1, q.2.1, q.2.2.1, q.2.2.2) := by
          unfold emSpec; dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]
        have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
            C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
            fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
              q.2.1 q.2.2.1 q.2.2.2 y W := by
          funext y W; unfold icnrCurvQuadAllReflRem
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
          simp only [ha0, hcd0, ↓reduceIte]; ring
        dsimp only [c_sh, c_dm, γ_dm']
        rw [show equivCurv256.symm r = q from rfl, hem_s]
        simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
        exact hem_match 1 q.2.1 q.2.2.1 q.2.2.2
          (fun hb0 ↦ hab (ha0.trans hb0.symm))
          (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
    · by_cases hb0 : q.2.1 = 0
      · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.1 hb0
        by_cases hcd0 : q.2.2.1 = 0 ∨ q.2.2.2 = 0
        · have hem_n : emSpec q = none := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem0 : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun _ _ ↦ 0 := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          dsimp only [c_sh, c_dm]
          rw [show equivCurv256.symm r = q from rfl, hrem0, hcs_zero, mul_zero]
          simp [hmm_f, hem_n]
        · have hem_s : emSpec q = some (-1, q.1, q.2.2.1, q.2.2.2) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                q.1 q.2.2.1 q.2.2.2 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hcd0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match (-1) q.1 q.2.2.1 q.2.2.2 ha0
            (fun hc0 ↦ hcd0 (Or.inl hc0)) (fun hd0 ↦ hcd0 (Or.inr hd0)) hrem_e
      · by_cases hc0 : q.2.2.1 = 0
        · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.1 hc0
          have hem_s : emSpec q = some (1, q.2.2.2, q.1, q.2.1) := by
            unfold emSpec; dsimp only
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]
          have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
              C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
              fun y W ↦ 1 * icnrCurvQuadCovDerivRem C_carr.rep
                q.2.2.2 q.1 q.2.1 y W := by
            funext y W; unfold icnrCurvQuadAllReflRem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
            simp only [ha0, hb0, hc0, ↓reduceIte]; ring
          dsimp only [c_sh, c_dm, γ_dm']
          rw [show equivCurv256.symm r = q from rfl, hem_s]
          simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
          exact hem_match 1 q.2.2.2 q.1 q.2.1
            (fun hd0 ↦ hcd (hc0.trans hd0.symm)) ha0 hb0 hrem_e
        · by_cases hd0 : q.2.2.2 = 0
          · have hmm_f : ¬ isMM q := fun hm ↦ hm.2.2.2.2 hd0
            have hem_s : emSpec q = some (-1, q.2.2.1, q.1, q.2.1) := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hrem_e : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 =
                fun y W ↦ (-1) * icnrCurvQuadCovDerivRem C_carr.rep
                  q.2.2.1 q.1 q.2.1 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]; ring
            dsimp only [c_sh, c_dm, γ_dm']
            rw [show equivCurv256.symm r = q from rfl, hem_s]
            simp only [hmm_f, ↓reduceDIte, zero_mul, zero_add]
            exact hem_match (-1) q.2.2.1 q.1 q.2.1 hc0 ha0 hb0 hrem_e
          · have hmm_t : isMM q := ⟨hdeg, ha0, hb0, hc0, hd0⟩
            have hem_n : emSpec q = none := by
              unfold emSpec; dsimp only
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hZ_ne :=
              (base_renorm.hZ_loopPoly_pos
                (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m).ne'
            have hobs_f8 : ∀ y' W',
                φ_sc (embedLoopPoly4D
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)) m y' W' =
                base_renorm.Z_loopPoly (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) m *
                  centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                    (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y' W' := by
              intro y' W'
              have ho := hinr_obs_eq
                (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m
                (hsw_fig8 q.1 q.2.1 q.2.2.1 q.2.2.2) y' W'
              have hc_eq : icnrInrCombo (N := cube4 (twoLoopTorusSide M₁ K m))
                  C_carr R_aux base_renorm
                  (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) m =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 := by
                funext z' V'
                dsimp only [icnrInrCombo]
                rw [hwired.hfig8_mix q.1 q.2.1 q.2.2.1 q.2.2.2 ha0 hb0 hc0 hd0 m]
                exact (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 z' V'
              rw [hc_eq] at ho
              have hemb : embedLoopPoly4D (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2) =
                  Sum.inr (Sum.inr (Sum.inl (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2))) :=
                rfl
              rwa [hemb]
            have hrem_m : icnrCurvQuadAllReflRem (N := cube4 (twoLoopTorusSide M₁ K m))
                C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 = fun y W ↦
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                  (shiftSite4D y 0) W -
                latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
              funext y W; unfold icnrCurvQuadAllReflRem
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdeg]
              simp only [ha0, hb0, hc0, hd0, ↓reduceIte]
            have hidx1 : x + idxSite (cube4 (twoLoopTorusSide M₁ K m)) (Pi.single 0 1) =
                shiftSite4D x 0 := by
              rw [shiftSite4D_eq_add_single]
              congr 1; funext ν
              by_cases hν : ν = 0
              · subst hν; simp [idxSite]
              · simp [idxSite, hν]
            have hcs_diff : centredShiftScale s_sc 1 (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m))
                (icnrCurvQuadAllReflRem C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U =
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (shiftSite4D x 0) U -
                centredShiftScale s_sc 1 (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2) x U := by
              rw [hrem_m]
              unfold centredShiftScale aff fieldMean
              have hraw_sh : ∀ (y v : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
                  (W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                    (y + v) (shiftConfig v W) =
                  latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2 y W := by
                intro y v W
                rw [← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2
                    (y + v) (shiftConfig v W),
                  ← (hloop_all.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.2.2 y W]
                exact closedLoopPolyCombo_shift_fbg C_carr.rep
                  (figEightHead q.1 q.2.1 q.2.2.1 q.2.2.2)
                  (figEightMix q.1 q.2.1 q.2.2.1 q.2.2.2) y v W
              have hsh_c : Continuous
                  (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) := by
                have heq0 : (fun W : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G ↦
                    latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      (shiftSite4D 0 0) W) =
                    fun W ↦ latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2
                      0 (shiftConfig (-(shiftSite4D 0 0)) W) := funext fun W ↦ by
                  have hs := hraw_sh (shiftSite4D 0 0) (-(shiftSite4D 0 0)) W
                  rw [add_neg_cancel] at hs; exact hs.symm
                rw [heq0]
                exact (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2).comp
                  (continuous_shiftConfig_fbg (-(shiftSite4D 0 0)))
              rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs_cont (β_sc m)
                (cube4 (twoLoopTorusSide M₁ K m)) hsh_c
                (hcurv_c0 q.1 q.2.1 q.2.2.1 q.2.2.2),
                ymExpect4D_site_const s_sc (β_sc m)
                  (latticeCurvQuadRaw C_carr.rep q.1 q.2.1 q.2.2.1 q.2.2.2)
                  hraw_sh (shiftSite4D 0 0)]
              ring
            dsimp only [c_sh, c_dm, γ_sh, v_sh]
            rw [show equivCurv256.symm r = q from rfl, hem_n]
            simp only [hmm_t, ↓reduceDIte, zero_mul, add_zero]
            rw [hidx1, hcs_diff, hobs_f8 (shiftSite4D x 0) U, hobs_f8 x U]
            field_simp [hZ_ne]

/-- **Conjunct 16 for a free base tower at the package with growth.** The reflection
asymptotics `hrefl_sc_asymp` at every tuple of channels, for every free base tower `b` and
every exponent map `p_uv` with `HasPolyBoundedRenormMultipliers4D`, the package
`IsReflWiredRenormPackageWithGrowthAtBase4D` at a growth `g` with `1 ≤ g m` and
`g m ^ k * a_m → 0` for every `k`, and the limit of the trace mixing, from conjuncts 6 to 9 and
13. With `g = 1` it is `hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13` of root
846. -/
theorem hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr γ_lf M_mgf r_UV : ℝ}
    (hℓ : 0 < ℓ_conf) (hγ_lf : 0 < γ_lf) (hM_mgf : 1 ≤ M_mgf) (hr_uv : 0 < r_UV)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ) (K : ℕ → ℕ)
    (hK_top : Tendsto K atTop atTop)
    (b : CurvatureRenormTower4D)
    (hZ_tr_lim : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (L_weib p_uv : FullChannelIdx4D → ℕ)
    (c_weib : FullChannelIdx4D → ℝ)
    (hc_weib_nn : ∀ α : FullChannelIdx4D, 0 ≤ c_weib α)
    {Higher : Type} {higherRank : Higher → ℕ}
    (higherEmbed : (Σ h : Higher, Fin (4 ^ higherRank h)) ↪
      (DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D))
    (g : ℕ → ℝ) (hg_one : ∀ m : ℕ, 1 ≤ g m)
    (hg_rate : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {p₀ : ℕ}
    (hwired : IsReflWiredRenormPackageWithGrowthAtBase4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) g p₀ b p_uv higherEmbed)
    (hcollar13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
        (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
      ∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ))))
    (n : ℕ) (αs : Fin n → FullChannelIdx4D) (F_s : OffDiagSchwartzSubmodule n) :
    letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
      ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
    let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K
      (freeBaseRenorm4D L F_faith M₁ β_cross δβ K b) p_uv
    Tendsto (fun m : ℕ ↦
      let M_m := twoLoopTorusSide M₁ K m
      let a_m := twoLoopSpacing ℓ_conf M₁ m
      latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ cellRefl0SymPartner (kroneckerThetaSign higherEmbed (αs i))
            (centredShiftScale F_sc.wilsonPlaq
              (1 * a_m⁻¹ ^ (p_uv (αs i)))
              (β_sc m) (cube4 M_m) (ψ_sc (αs i) m))) F_s.1 -
        latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m n
          (fun i ↦ centredShiftScale F_sc.wilsonPlaq
            (1 * a_m⁻¹ ^ (p_uv (αs i)))
            (β_sc m) (cube4 M_m) (ψ_sc (αs i) m)) F_s.1)
      atTop (𝓝 0) := by
  have hM₁ : 0 < M₁ := NeZero.pos M₁
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
    ⟨(twoLoopTorusSide_pos hM₁ K m).ne'⟩
  let N_lat := twoLoopTorusSide M₁ K
  let a_lat := twoLoopSpacing ℓ_conf M₁
  let β_G := twoLoopBetaSchedule G L β_cross δβ
  let base_rl := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
  let φ_0pp := fun j : ℕ ↦ rescaledCubeField L.carrier
    (canonicalCubeScale (killingRatio L) a_lat j) (β_G j) (cube4 (N_lat j))
  let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv
  let θ_sign := kroneckerThetaSign higherEmbed
  let B_raw : FullChannelIdx4D → ℕ → ℝ := fun α m ↦ siteZeroSupNorm (ψ_sc α m)
  have hsp := twoLoopSpacing_properties hℓ hM₁
  have hpkg := kroneckerSectorPackage_laws higherRank higherEmbed
  have hrl := riemLoopCenteredRenormTower4D_laws L.carrier F_faith.rep N_lat β_G b φ_0pp
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).1)
    (fun m x ↦ (rescaledCubeField_cont_and_mean_zero L.carrier _ _ _ x).2)
  have hraw_laws := fun α m ↦ idcRawField_laws L F_faith ℓ_conf M₁ β_cross δβ K base_rl
    p_uv α m
  have hsup := fun (α : FullChannelIdx4D) (m : ℕ) ↦
    siteZeroSupNorm_laws (ψ_sc α m) ((hraw_laws α m).1 0)
  have hB_nn : ∀ α m, 0 ≤ B_raw α m := fun α m ↦ (hsup α m).1
  have hψ_bdd : ∀ (α : FullChannelIdx4D) (m : ℕ) (U : Link4D (cube4 (N_lat m)) → G),
      |ψ_sc α m 0 U| ≤ B_raw α m := fun α m U ↦ (hsup α m).2.1 U
  have hB_sub : ∀ (α : FullChannelIdx4D) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B_raw α m ≤ Real.exp (c / a_lat m) :=
    fun α {_} hc ↦ idcRawField_subExp_of_polyBoundedMultipliers L F_faith hℓ M₁
      β_cross δβ K b hZ_tr_lim hpoly p_uv α hc
  have huv := mcJointWeibull_shell_and_e0prime_of_annulus_mgf F_sc hℓ hγ_lf hM_mgf hr_uv
    K hK_top β_sc (fun m ↦ m) (tendsto_natCast_mul_twoLoopSpacing hℓ M₁) L_weib p_uv
    (fun _ ↦ 1) c_weib B_raw hc_weib_nn hB_nn hB_sub ψ_sc
    (fun α m z ↦ (hraw_laws α m).1 z)
    (fun α m x v U ↦ (hraw_laws α m).2.1 x v U) hψ_bdd
    (fun α m z U₁ U₂ h ↦ (hraw_laws α m).2.2 z U₁ U₂ h) hcollar13
  let φ_sc : FullChannelIdx4D → ∀ m : ℕ, Site4D (cube4 (N_lat m)) →
      (Link4D (cube4 (N_lat m)) → G) → ℝ := fun α m ↦
    centredShiftScale F_sc.wilsonPlaq (1 * (a_lat m)⁻¹ ^ (p_uv α))
      (β_sc m) (cube4 (N_lat m)) (ψ_sc α m)
  have hφ_sc_cont : ∀ (α : FullChannelIdx4D) (m : ℕ) (x : Site4D (cube4 (N_lat m))),
      Continuous (φ_sc α m x) :=
    fun α m x ↦ continuous_const.mul (((hraw_laws α m).1 x).sub continuous_const)
  have hs_cont : Continuous F_sc.wilsonPlaq := continuous_charPlaq G F_sc.rep
  have hs_conj : ∀ g u : G, F_sc.wilsonPlaq (g * u * g⁻¹) = F_sc.wilsonPlaq u :=
    charPlaq_conj G F_sc.rep
  have hs_inv : ∀ u : G, F_sc.wilsonPlaq u⁻¹ = F_sc.wilsonPlaq u :=
    charPlaq_inv G F_sc.rep
  have hprim18 := (idcRawField_and_schwinger_refl_exact_on_primary18 L F_sc F_faith
    hplaq ℓ_conf M₁ β_cross δβ β_sc K base_rl p_uv θ_sign hpkg.1).2.1
  have hinr_obs_eq : ∀ (s : DisplacedPlaqMonomial4D ⊕ ClosedLoopPoly4D ⊕ ClosedLoopPoly4D)
      (m : ℕ), idcSwitchLevel b (Sum.inr s) ≤ m →
      ∀ (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inr s) m x U =
          (match s with
           | Sum.inl w => b.Z_poly w m
           | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
           | Sum.inr (Sum.inr p) => b.Z_auxLoop p m) *
          centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
            (icnrInrCombo L.carrier F_faith.rep b s m) x U := by
    intro s m hsw x U
    have hsw_rl : idcSwitchLevel base_rl (Sum.inr s) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b) (Sum.inr s) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inr s)) *
        (a_lat m ^ p_uv (Sum.inr s)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    dsimp only [φ_sc, ψ_sc]
    have hraw_eq : idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_rl p_uv (Sum.inr s) m =
        fun y W ↦
          (a_lat m ^ p_uv (Sum.inr s) *
            (match s with
             | Sum.inl w => b.Z_poly w m
             | Sum.inr (Sum.inl p) => b.Z_loopPoly p m
             | Sum.inr (Sum.inr p) => b.Z_auxLoop p m)) *
          (icnrInrCombo L.carrier F_faith.rep b s m y W -
            (match s with
             | Sum.inl w => base_rl.c_poly w m
             | Sum.inr (Sum.inl p) => base_rl.c_loopPoly p m
             | Sum.inr (Sum.inr p) => base_rl.c_auxLoop p m)) := by
      let P_rl := riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b
      have hZp : P_rl.Z_poly = b.Z_poly := rfl
      have hMp : P_rl.polyMix = b.polyMix := rfl
      have hZl : P_rl.Z_loopPoly = b.Z_loopPoly := rfl
      have hMl : P_rl.loopPolyMix = b.loopPolyMix := rfl
      have hZa : P_rl.Z_auxLoop = b.Z_auxLoop := rfl
      have hMa : P_rl.auxLoopMix = b.auxLoopMix := rfl
      funext y W
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inr s) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G P_rl) (Sum.inr s) m y W = _
      rw [hrl.1]
      rcases s with w | (p | p)
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZp, hMp]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZl, hMl]; ring
      · simp only [latticeChannelObs4D, icnrInrCombo]; rw [hZa, hMa]; ring
    rw [hraw_eq, centredShiftScale_affine_fbg hs_cont _ _ _ _
      (icnrInrCombo L.carrier F_faith.rep b s m)
      (continuous_icnrInrCombo_zero_fbg L.carrier F_faith.rep N_lat b s m),
      ← mul_assoc, hcancel, one_mul]
  have hcurv_obs_eq : ∀ (i j k l : Fin 4) (m : ℕ),
      idcSwitchLevel b (Sum.inl (.curvQuad i j k l)) ≤ m →
      ∀ (y : Site4D (cube4 (N_lat m))) (W : Link4D (cube4 (N_lat m)) → G),
        φ_sc (Sum.inl (.curvQuad i j k l)) m y W =
          ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            ((if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
              riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2) *
            centredShiftScale F_sc.wilsonPlaq 1 (β_sc m) (cube4 (N_lat m))
              (latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2) y W := by
    intro i j k l m hsw y W
    have hsw_rl : idcSwitchLevel base_rl (Sum.inl (.curvQuad i j k l)) ≤ m := by
      change idcSwitchLevel
        (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b)
        (Sum.inl (.curvQuad i j k l)) ≤ m
      rwa [hrl.2.2.1]
    have ha_ne : a_lat m ≠ 0 := (hsp.1 m).ne'
    have hcancel : (1 * (a_lat m)⁻¹ ^ p_uv (Sum.inl (.curvQuad i j k l))) *
        a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) = 1 := by
      rw [one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
    let w_q : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℝ := fun q ↦
      (if q = (i, j, k, l) then riemSymCurvZ b.Z_curvQuad i j k l m else 0) +
        riemSymCurvMix b.curvQuadMix i j k l m q.1 q.2.1 q.2.2.1 q.2.2.2
    have hraw_eq : ψ_sc (Sum.inl (.curvQuad i j k l)) m =
        fun z V ↦ (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) -
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            base_rl.c_curvQuad_sub i j k l m := by
      funext z V
      dsimp only [ψ_sc]
      unfold idcRawField
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsw_rl h]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          latticeChannelObs4D L.carrier F_faith.rep N_lat _
            (mcMixCenteredRenormTower4D L.carrier N_lat β_G
              (riemLoopCenteredRenormTower4D L.carrier F_faith.rep N_lat β_G b))
            (Sum.inl (.curvQuad i j k l)) m z V = _
      rw [hrl.1]
      simp only [latticeChannelObs4D]
      change a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
          (riemSymCurvZ b.Z_curvQuad i j k l m *
            latticeCurvQuadRaw L.carrier.rep i j k l z V +
          (∑ a, ∑ b', ∑ c, ∑ d',
            riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
              latticeCurvQuadRaw L.carrier.rep a b' c d' z V) +
          0 * φ_0pp m z V - base_rl.c_curvQuad_sub i j k l m) = _
      rw [zero_mul, add_zero]
      have hprod_sum : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
            (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
            latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
          a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
            (riemSymCurvZ b.Z_curvQuad i j k l m *
              latticeCurvQuadRaw L.carrier.rep i j k l z V +
            ∑ a, ∑ b', ∑ c, ∑ d',
              riemSymCurvMix b.curvQuadMix i j k l m a b' c d' *
                latticeCurvQuadRaw L.carrier.rep a b' c d' z V) := by
        have h1 : (∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4,
              (a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) * w_q q) *
              latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V) =
            a_lat m ^ p_uv (Sum.inl (.curvQuad i j k l)) *
              ∑ q : Fin 4 × Fin 4 × Fin 4 × Fin 4, w_q q *
                latticeCurvQuadRaw L.carrier.rep q.1 q.2.1 q.2.2.1 q.2.2.2 z V := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1]; congr 1
        dsimp only [w_q]
        simp_rw [add_mul, ite_mul, zero_mul]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (i, j, k, l)]
        simp only [Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [Fintype.sum_prod_type]
      rw [hprod_sum]; ring
    dsimp only [φ_sc]
    rw [hraw_eq, centredShiftScale_finsetSum_fbg hs_cont _ _ _ Finset.univ _ _
      (fun q _ ↦ continuous_latticeCurvQuadRaw_zero_fbg L.carrier F_faith.rep
        (N_lat m) q.1 q.2.1 q.2.2.1 q.2.2.2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
  refine hrefl_sc_asymp_of_shiftDiff_and_damped_decomp_with_growth N_lat a_lat β_sc
    hsp.1 hsp.2.2.2 (twoLoopTorusSide_physical_ir hℓ hM₁ hK_top).2 hs_cont
    φ_sc hφ_sc_cont θ_sign _ huv.2.1 g hg_one hg_rate ?_ n αs F_s
  intro α
  rcases α with t | s
  · by_cases ht18 : IsPrimary18Tag4D t
    · refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, Fin.elim0, Fin.elim0,
        Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, Eventually.of_forall fun m x U ↦ ?_⟩
      have heq := congrFun (congrFun (hprim18 t ht18 m) x) U
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact sub_eq_zero.mpr heq
    · cases t with
      | scalar0pp => exact absurd trivial ht18
      | pseudoscalar0mp => exact absurd trivial ht18
      | stress2pp μ ν => exact absurd trivial ht18
      | curvQuad i j k l =>
          exact curvQuad_slot_decomp_fbg L.carrier F_faith.rep M₁ K a_lat β_sc hsp.1
            hs_cont hs_conj hs_inv b p_uv higherEmbed g hg_one hwired θ_sign
            hpkg.1 φ_sc (idcSwitchLevel b) hinr_obs_eq hcurv_obs_eq i j k l
  · obtain ⟨v_inr, hvinr⟩ := hwired.hinr_shift_refl
    refine ⟨1, (fun _ _ ↦ 1 / 2), (fun _ ↦ 1 / 2), (fun _ ↦ Sum.inr s),
      (fun _ ↦ v_inr s), 0, Fin.elim0, Fin.elim0, Fin.elim0,
      (fun _ ↦ Eventually.of_forall fun m ↦ ?hb),
      (fun r ↦ r.elim0), ?_⟩
    case hb =>
      change |(1 / 2 : ℝ)| ≤ 1 / 2 * g m
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hg_one m]
    filter_upwards [Filter.eventually_ge_atTop (idcSwitchLevel b (Sum.inr s)),
      hvinr s] with m hm_sw hm_refl x U
    have hZ_eq := hinr_obs_eq s m hm_sw
    have hcs_sh := centredShiftScale_shift_cellRefl0 hs_conj hs_inv 1 (β_sc m)
      (θ_sign (Sum.inr s)) (hpkg.2.1 (Sum.inr s))
      (idxSite (cube4 (N_lat m)) (v_inr s))
      (icnrInrCombo L.carrier F_faith.rep b s m)
      (icnrInrCombo_shift_fbg L.carrier F_faith.rep b s m) hm_refl x U
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    unfold cellRefl0SymPartner
    rw [hZ_eq x U, hZ_eq (cellRefl0 x) (reflLinkConfig0 U),
      hZ_eq (x + idxSite (cube4 (N_lat m)) (v_inr s)) U]
    rcases s with w | (p | p)
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_poly w m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_loopPoly p m * hcs_sh
    · dsimp only; linear_combination (1 / 2 : ℝ) * b.Z_auxLoop p m * hcs_sh

/-- **The 46-clause bundle from a free base tower at the package with growth.** The theorem
`layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv` of root 846 with the package
`IsReflWiredRenormPackageWithGrowthAtBase4D` in the place of `IsReflWiredRenormPackage4D`: 33 of the
46 conjuncts from the remaining 13 (conjuncts 6 to 9, 13, 39 to 46) at
`freeBaseRenorm4D … b`, for every base tower whose curvature rows grow at most like `g`. -/
theorem layer3BClusterFree_of_freeBaseTower_with_growth_at_base
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    {Higher : Type} (higherRank : Higher → ℕ)
    (higherEquiv : (Σ h : Higher, Fin (4 ^ higherRank h)) ≃ NonTagSummand4D)
    (g : ℕ → ℝ) (hg_one : ∀ m : ℕ, 1 ≤ g m)
    (hg_rate : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {p₀ : ℕ}
    (hwired : IsReflWiredRenormPackageWithGrowthAtBase4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) g p₀ b p_uv higherEquiv.toEmbedding)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D →
      Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign higherEquiv.toEmbedding
      let SectorIdx := KroneckerSectorIdx Higher
      let secDim := kroneckerSecDim higherRank
      let basisChan := kroneckerBasisEmbed higherEquiv.toEmbedding
      let D_so4 := kroneckerD_so4 higherRank
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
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
              ‖ch (embedLoopPoly4D p) f -
                ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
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
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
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
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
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
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                    (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  rcases hrem13 with ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, h43, h44, h45, h46⟩
  have h16 := hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base F_sc L F_faith
    hplaq hℓ h6 h7 h8 M₁ β_cross δβ β_sc K hK_top b hZ_tr hpoly L_weib p_uv c_weib h9
    higherEquiv.toEmbedding g hg_one hg_rate hwired h13
  exact ⟨freeBaseRenorm4D L F_faith M₁ β_cross δβ K b, z_tr, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, q_norm, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, h43, h44, h45, h46⟩

/-- **The 46-clause bundle from the class with growth and the 13 dynamical conjuncts.** At
rank zero, `layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses` of root
846 with the package `IsReflWiredRenormPackageWithGrowthAtBase4D`: the base tower, the limit of its
trace mixing, the exponent map and the growth `g` of its curvature rows are free. -/
theorem layer3BClusterFree_of_freeBaseTowerClass_with_growth_at_base
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    {d_sc d_F : ℕ} (F_sc : FaithfulGaugeCarrier G d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (F_faith : FaithfulGaugeCarrier G d_F)
    (hplaq : F_sc.wilsonPlaq = L.carrier.wilsonPlaq)
    {ℓ_conf z_tr : ℝ} (hℓ : 0 < ℓ_conf) (hz_ne : z_tr ≠ 0)
    (M₁ : ℕ) [NeZero M₁] (β_cross : ℝ) (δβ β_sc : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (ν₀ : ℕ → ℕ) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
      (F_s : OffDiagSchwartzSubmodule n), S n (offDiagO4N n Q F_s) = S n F_s)
    (hreal : ∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0)
    (b : CurvatureRenormTower4D)
    (hZ_tr : Tendsto b.Z_trace_mix atTop (𝓝 z_tr))
    (hpoly : HasPolyBoundedRenormMultipliers4D
      (L.carrier.wilsonPlaq 1) L.repDim d_F (twoLoopSpacing ℓ_conf M₁) b)
    (p_uv : FullChannelIdx4D → ℕ)
    (g : ℕ → ℝ) (hg_one : ∀ m : ℕ, 1 ≤ g m)
    (hg_rate : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦ g m ^ k * twoLoopSpacing ℓ_conf M₁ m) atTop (𝓝 0))
    {p₀ : ℕ}
    (hwired : IsReflWiredRenormPackageWithGrowthAtBase4D L.carrier F_faith.rep M₁ K
      (twoLoopSpacing ℓ_conf M₁) g p₀ b p_uv nonTagBijectiveEmbed)
    (γ_lf M_mgf r_UV : ℝ)
    (L_weib : FullChannelIdx4D → ℕ) (c_weib : FullChannelIdx4D → ℝ)
    (R_0mp t_0mp v_0mp : ℝ) (f_0mp : SchwartzMap Spacetime4 ℂ)
    (R_st t_st v_st : ℝ) (f_st : SchwartzMap Spacetime4 ℂ)
    (q_norm : ℕ) (r_base : ℝ)
    (E_ope : OPERemainderExponent4D)
    (opeBasis : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → FullChannelIdx4D)
    (offScalarIdentityC : CurvatureChannelTag4D → CurvatureChannelTag4D →
      Spacetime4 → ℂ)
    (wilsonC : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → Spacetime4 → ℂ)
    (logPower : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℕ)
    (ampBound : CurvatureChannelTag4D → CurvatureChannelTag4D → (K_ord : ℕ) →
      Fin K_ord → ℝ)
    (C_ope : CurvatureChannelTag4D → CurvatureChannelTag4D → ℕ → (n : ℕ) →
      (Fin n → FullChannelIdx4D) → Spacetime4 → ℝ → ℝ)
    (hrem13 :
      letI : ∀ m : ℕ, NeZero (twoLoopTorusSide M₁ K m) := fun m ↦
        ⟨(twoLoopTorusSide_pos (NeZero.pos M₁) K m).ne'⟩
      let base_renorm := freeBaseRenorm4D L F_faith M₁ β_cross δβ K b
      let P_ctr := mcMixCenteredRenormTower4D L.carrier (twoLoopTorusSide M₁ K)
        (twoLoopBetaSchedule G L β_cross δβ) base_renorm
      let c_amp : FullChannelIdx4D → ℝ := fun _ ↦ 1
      let ψ_sc := idcRawField L F_faith ℓ_conf M₁ β_cross δβ K base_renorm p_uv
      let θ_sign := kroneckerThetaSign nonTagBijectiveEmbed
      let SectorIdx := FullSectorIdx4D
      let secDim := fullSecDim4D
      let basisChan := fullBasisChan4D
      let D_so4 := fullDso4
      0 < γ_lf ∧ 1 ≤ M_mgf ∧ 0 < r_UV ∧
      (∀ α : FullChannelIdx4D, 0 ≤ c_weib α) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (αs : Fin n → FullChannelIdx4D) {δ : ℝ},
        0 < δ → δ ≤ r_UV →
        ∃ C_lf_joint : ℝ, 0 ≤ C_lf_joint ∧ ∀ᶠ m : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m
          let a_m := twoLoopSpacing ℓ_conf M₁ m
          let R_m := uvAnnulusRadius δ a_m
          ∀ σ : Fin n → Site4D (cube4 M_m),
            (∀ i j : Fin n, i ≠ j →
              δ / 3 ≤ a_m * (torusInfDist M_m (σ i) (σ j) : ℝ)) →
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
                (G_joint.indicator (fun W ↦ Real.exp (∑ i : Fin n, Y i W))) ≤
                  M_mgf ^ n ∧
              ymExpect4D G F_sc.wilsonPlaq (β_sc m) (cube4 M_m)
                (G_jointᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
                C_lf_joint * Real.exp (-(γ_lf * (R_m : ℝ)))) ∧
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_m, φ_m]
                (reflPairOffDiag R_st hR_st t_st ht_st f_st
                  hf_st_bdd hf_st_pos).1).re) ∧
      (∀ (μ : ℕ → ℕ), StrictMono μ →
        ∀ (S_mix : ∀ n : ℕ,
          (Fin n → FullChannelIdx4D) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
          IsQuotientMixedLatticeLimitAlong L F_faith ℓ_conf M₁ β_cross δβ K P_ctr
            (fun k : ℕ ↦ ν₀ (μ k)) S_mix →
        ∀ (sys : MCTensorSO4System S S_mix θ_sign)
          (hTimeRefl : ∀ (n : ℕ) (αs : Fin n → FullChannelIdx4D)
            (F_s : OffDiagSchwartzSubmodule n),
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
              ‖ch (embedLoopPoly4D p) f -
                ⟪Ω_f, ch (embedLoopPoly4D p) f⟫_ℂ • Ω_f‖ ≤ 1) ∧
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
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ) (αs : Fin r → FullChannelIdx4D)
            (βs : Fin s → FullChannelIdx4D) {R₀ : ℝ} (hR₀ : 0 < R₀)
            (f : Fin r → SchwartzMap Spacetime4 ℂ)
            (g : Fin s → SchwartzMap Spacetime4 ℂ)
            (hf : ∀ k : Fin r, ∀ v : Spacetime4,
              f k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
            (hg : ∀ k : Fin s, ∀ v : Spacetime4,
              g k v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2)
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
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord : ℕ) (k : Fin K_ord) (z : Spacetime4),
        0 < euclidNorm4 z → euclidNorm4 z ≤ r_base →
        ‖wilsonC a' b' K_ord k z‖ ≤
          ampBound a' b' K_ord k *
            (euclidNorm4 z) ^
              ((fullChanDim4D (opeBasis a' b' K_ord k) : ℝ) -
                (fullChanDim4D (embedTag4D a') : ℝ) -
                (fullChanDim4D (embedTag4D b') : ℝ)) *
            (1 + |Real.log (euclidNorm4 z)|) ^ (logPower a' b' K_ord k)) ∧
      (∀ (a' b' : CurvatureChannelTag4D) (K_ord n : ℕ)
        (γs : Fin n → FullChannelIdx4D) (x₀ z : Spacetime4) (δ_spec ρ R_pkt : ℝ),
        0 < δ_spec → 0 < R_pkt →
        0 < euclidNorm4 z → euclidNorm4 z ≤ min r_base (δ_spec / 2) →
        0 < ρ → 4 * ρ ≤ euclidNorm4 z →
        ρ ≤ (euclidNorm4 z) ^ (Nat.ceil (max 0 (E_ope.M K_ord)) + 9) →
        ∃ ε_ope : ℕ → ℝ, Tendsto ε_ope atTop (𝓝 0) ∧ ∀ᶠ m_idx : ℕ in atTop,
          let M_m := twoLoopTorusSide M₁ K m_idx
          let a_m := twoLoopSpacing ℓ_conf M₁ m_idx
          let φ_m : FullChannelIdx4D → Site4D (cube4 M_m) →
              (Link4D (cube4 M_m) → G) → ℝ :=
            fun α ↦ centredShiftScale F_sc.wilsonPlaq
              (c_amp α * a_m⁻¹ ^ (p_uv α)) (β_sc m_idx) (cube4 M_m) (ψ_sc α m_idx)
          let cid_m : Spacetime4 → ℂ :=
            if a' = .scalar0pp ∧ b' = .scalar0pp then
              fun w ↦ (twoPointRadialOfOffDiag hC₀ hlaws ho4 hreal (euclidNorm4 w) : ℂ)
            else offScalarIdentityC a' b'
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
                  (fun i ↦ φ_m ((Fin.cons (embedTag4D a')
                    (Fin.cons (embedTag4D b') γs) : Fin (n + 2) → FullChannelIdx4D) i))
                  x : ℝ) : ℂ) -
              (cid_m z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m n
                    (fun j ↦ φ_m (γs j)) (fun j ↦ x j.succ.succ) : ℝ) : ℂ) +
                ∑ k_idx : Fin K_ord, wilsonC a' b' K_ord k_idx z *
                  ((latticeMixedSiteCorr F_sc.wilsonPlaq (β_sc m_idx) (cube4 M_m) a_m
                    (n + 1)
                    (fun i ↦ φ_m ((Fin.cons (opeBasis a' b' K_ord k_idx) γs :
                      Fin (n + 1) → FullChannelIdx4D) i))
                    (Fin.cons (x 0 - (1 / 2 : ℝ) • z)
                      (fun j ↦ x j.succ.succ)) : ℝ) : ℂ))‖ ≤
              max 0 (C_ope a' b' K_ord n γs x₀ δ_spec) *
                (euclidNorm4 z) ^ (E_ope.M K_ord) + |ε_ope m_idx|)) :
    Layer3BIdentityCoverClusterFreeHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  layer3BClusterFree_of_freeBaseTower_with_growth_at_base F_sc L F_faith hplaq
    hℓ hz_ne M₁ β_cross δβ β_sc K hK_top ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv
    nonTagRankZero nonTagRankZeroEquiv g hg_one hg_rate hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st q_norm r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope hrem13

end

end Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D
