/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeBaseTowerReductionWithGrowingCurvatureMultipliersAtABaseExponent4D

/-!
# The reduced bundle of the spectral line from a free base tower with growth at a base exponent

Namespace `Aperanton.ReducedBundleFromAFreeBaseTowerWithGrowthAtABaseExponent4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The reduced bundle of the spectral line `Layer3BIdentityCoverSpecSO4ReducedHyp` (root 693); the
reflection-wired package with growth at a base exponent
`IsReflWiredRenormPackageWithGrowthAtBase4D` and the reflection asymptotics from it
(`hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base`, root 2560); the laws of every
free base tower (`freeBaseTower_outright_kinds123`) and of the Kronecker sectors
(`outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`) of root 846.

## What it proves

* `specSO4Reduced_of_freeBaseTower_with_growth_at_base`: for EVERY base tower `b` with
  polynomially bounded multipliers, a non-zero limit of its trace mixing and the package with
  growth at a base exponent, every exponent map `p_uv` and every Kronecker equivalence: the
  bundle of root 693 at `freeBaseRenorm4D … b` from fifteen dynamical conjuncts. They are the
  thirteen of root 2560 with the members on the channel states of every limit in the forms of
  root 693 (a state that is not zero for every proper word and for every non-trivial loop
  monomial; the linearly independent families; the charge relation at `1 ≤ r` and `1 ≤ s`),
  the floor of the reflected pair of the difference of the curvature channels `(0, 1, 2, 3)`
  and `(0, 2, 3, 1)` at the lattice, and the bound `c_p_uv * (dimension + 1)` of the exponents
  of the loop channels.
* `specSO4Reduced_of_freeBaseTowerClass_with_growth_at_base`: the same at rank zero, with the
  sector data of root 843.

## The row

Root 2560 holds these two theorems for the bundle of root 669 (in which every loop channel is
asked a norm between `1 / 2` and `1` at one order of seminorms and one curvature channel a
state outside the span of the scalar, pseudoscalar and stress states). Root 693 holds the
bundle used here and its weld to the complete theory; root 758 reaches it from the package
without growth (`specSO4Reduced_of_nonPrimaryReflReduced`). Here it is reached from a free base
tower at the package with growth at a base exponent, the class in which the curvature rows of
the tower with four kinds stand (root 2564).

## The constant at the values its hypotheses force

No new constant.

## The controls

The texts of the two theorems are those of root 2560, changed at the places where the two
bundles differ, each change checked by the number of places it is made at (generator
`proofplan_1219/hb/red1/mk_nf.cjs`). The proof is the proof of root 2560 with the two new
conjuncts handed to the bundle.

## The field it works towards

The tower statement, the third premise of the end theorems (`hfb`), for a free base tower of
the class with growth at a base exponent: with this root its members on the channel states of
every limit are those of root 693, and the end theorem that takes them is
`complete_of_cold_schedule_annulus_orders_and_reduced_tower`
(module `EndTheoremWithTheTowerHypothesisAtTheReducedSurfaceOfTheSpectralLine4D`).

## Domain of the theorems

A simply connected compact connected simple Lie group `G : Type`, a carrier `F_sc` with the
plaquette function of the group, a faithful carrier `F_faith`, a two-loop schedule, tori with
`K → ∞`, a limit family `S` with the laws.
-/

set_option autoImplicit false

namespace Aperanton.ReducedBundleFromAFreeBaseTowerWithGrowthAtABaseExponent4D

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
open Aperanton.FreeBaseTowerReductionWithGrowthAtABaseExponent4D

noncomputable section

/-- **THE REDUCED BUNDLE OF THE SPECTRAL LINE FROM A FREE BASE TOWER AT THE PACKAGE WITH GROWTH.**
The theorem `layer3BClusterFree_of_freeBaseTower_with_growth_at_base` of root 2560 with the bundle
of root 693 in the place of the bundle of root 669: for every base tower `b` with polynomially
bounded multipliers, a non-zero limit of its trace mixing and the reflection-wired package
with growth at a base exponent, every exponent map and every Kronecker equivalence, the
conjuncts that are laws of the tower and of the sectors and the reflection asymptotics are
proved, and the bundle follows from fifteen dynamical conjuncts: the thirteen of root 2560
with the members on the channel states of every limit in the forms of root 693, the floor of
the reflected pair of the difference of the curvature channels `(0, 1, 2, 3)` and
`(0, 2, 3, 1)` at the lattice, and the bound `c_p_uv * (dimension + 1)` of the exponents of the
loop channels. -/
theorem specSO4Reduced_of_freeBaseTower_with_growth_at_base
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
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
    (c_p_uv : ℕ) (r_base : ℝ)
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
    (hrem :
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_diff, φ_diff]
                (reflPairOffDiag R_w hR_w t_w ht_w f_w
                  hf_w_bdd hf_w_pos).1).re) ∧
      (∀ p : ClosedLoopPoly4D,
        p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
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
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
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
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal := by
  obtain ⟨h1, h2, h3, h4, h5, h10, h11, h12⟩ :=
    freeBaseTower_outright_kinds123 L F_faith hℓ hz_ne M₁ β_cross δβ K b hZ_tr hpoly p_uv
  obtain ⟨h14, h15, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
    h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ :=
    outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv higherRank higherEquiv
  rcases hrem with ⟨h6, h7, h8, h9, h13, h39, h40, h41, h42, hw, hpl, h43, h44, h45, h46⟩
  have h16 := hrefl_sc_asymp_freeBaseTower_of_clause13_with_growth_at_base F_sc L F_faith
    hplaq hℓ h6 h7 h8 M₁ β_cross δβ β_sc K hK_top b hZ_tr hpoly L_weib p_uv c_weib h9
    higherEquiv.toEmbedding g hg_one hg_rate hwired h13
  exact ⟨freeBaseRenorm4D L F_faith M₁ β_cross δβ K b, z_tr, γ_lf, M_mgf, r_UV,
    L_weib, p_uv, c_p_uv, c_weib,
    freeBaseRawBound4D L F_faith ℓ_conf M₁ β_cross δβ K b p_uv,
    kroneckerThetaSign higherEquiv.toEmbedding,
    KroneckerSectorIdx Higher, kroneckerSecDim higherRank,
    kroneckerBasisEmbed higherEquiv.toEmbedding,
    .scalar, idxZero1, .pseudo, idxZero1, .stress, equivStress16, .curv, equivCurv256,
    kroneckerBijectiveToBasis higherEquiv,
    kroneckerD_so4 higherRank, kroneckerM_cso4 higherRank,
    R_0mp, t_0mp, v_0mp, f_0mp, R_st, t_st, v_st, f_st, R_w, t_w, v_w, f_w, r_base,
    E_ope, opeBasis, offScalarIdentityC, wilsonC, logPower, ampBound, C_ope,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hpl, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24,
    fun m α x U ↦ h25 L.carrier F_faith.rep (twoLoopTorusSide M₁ K)
      (fun j ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₁) j)
        (twoLoopBetaSchedule G L β_cross δβ j)
        (cube4 (twoLoopTorusSide M₁ K j))) _ m α x U,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42, hw, h43, h44, h45, h46⟩

/-- **THE REDUCED BUNDLE FROM THE CLASS WITH GROWTH AT A BASE EXPONENT, AT RANK ZERO.** With the
sector data of root 843 (`nonTagBijectiveEmbed`) in the theorem above: the base tower, the
limit of its trace mixing, the exponent map and the growth of its curvature rows are free. -/
theorem specSO4Reduced_of_freeBaseTowerClass_with_growth_at_base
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
    (R_w t_w v_w : ℝ) (f_w : SchwartzMap Spacetime4 ℂ)
    (c_p_uv : ℕ) (r_base : ℝ)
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
    (hrem :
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
              (latticeMixedSchwinger F_sc.wilsonPlaq (β_sc m) (cube4 M_m) a_m 2
                ![φ_diff, φ_diff]
                (reflPairOffDiag R_w hR_w t_w ht_w f_w
                  hf_w_bdd hf_w_pos).1).re) ∧
      (∀ p : ClosedLoopPoly4D,
        p_uv (embedLoopPoly4D p) ≤ c_p_uv * (fullChanDim4D (embedLoopPoly4D p) + 1)) ∧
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
                D ≤ fullChanDim4D (embedPoly4D (w i)) ∧
                  D ≤ fullChanDim4D (embedLoopPoly4D (p i))) ∧
              (∀ i : Fin D, ⟪Ω_f, ch (embedPoly4D (w i)) (f i)⟫_ℂ = 0) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedLoopPoly4D (p i))) ∧
              LinearIndependent ℂ (fun i : Fin D ↦ ch (embedPoly4D (w i)) (f i))) ∧
          (∀ (r s : ℕ), 1 ≤ r → 1 ≤ s →
            ∀ (αs : Fin r → FullChannelIdx4D)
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
    Layer3BIdentityCoverSpecSO4ReducedHyp F_sc L F_faith ℓ_conf M₁ β_cross δβ β_sc K ν₀
      hC₀ S hlaws ho4 hreal :=
  specSO4Reduced_of_freeBaseTower_with_growth_at_base F_sc L F_faith hplaq
    hℓ hz_ne M₁ β_cross δβ β_sc K hK_top ν₀ hC₀ S hlaws ho4 hreal b hZ_tr hpoly p_uv
    nonTagRankZero nonTagRankZeroEquiv g hg_one hg_rate hwired γ_lf M_mgf r_UV L_weib c_weib
    R_0mp t_0mp v_0mp f_0mp R_st t_st v_st f_st R_w t_w v_w f_w c_p_uv r_base E_ope opeBasis
    offScalarIdentityC wilsonC logPower ampBound C_ope hrem

end

end Aperanton.ReducedBundleFromAFreeBaseTowerWithGrowthAtABaseExponent4D
