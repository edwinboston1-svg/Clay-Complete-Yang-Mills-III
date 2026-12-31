/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-!
# Known answers `K1`–`K4` for `Aperanton.MultiChannelCurvedUVAndOPEDischarge4D`

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`,
Section 15.3:

1. `K1` (`k1_su2_cube4_six_duhamel_collarCov_and_bool_quarter`): concrete verification of
   `mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius` on `SU2Group`, `cube4 6` at `r_loc = 2`,
   `r = 3` (including `latticeChannelObs4D` across `embedPoly4D` / `embedLoopPoly4D`) plus
   constant (`= 0`) vs `Bool` (`= 1 / 4 > 0`) Duhamel covariance controls.
2. `K2` (`k2_su2_so3_piG_dichotomy_and_relBox_sheetTamed`): concrete instantiation of
   `piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy` and
   `mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le` on `su2ToSO3 : SU2Group →* SONGroup 3` and
   trivial-kernel `MonoidHom.id SU2Group` (`sheetTamedCoverPlaq = wilsonPlaq`).
3. `K3` (`k3_su2_cube4_four_hypercube18_cellRefl0_and_signedPerm384`): concrete verification of
   `hypercube18_cellRefl0SymPartner_eq_self_exact` and
   `hypercube18_latticeMixedSchwinger_signedPerm384_equivariant` on `SU2Group`, `cube4 4`.
4. `K4` (`k4_su2_cube4_four_centered_primary274_and_reflPair_rp`): concrete verification of
   `mcFullyCenteredRenormTower_primary_expect_eq_zero` across `scalar0pp`, `pseudoscalar0mp`,
   `stress2pp`, and `curvQuad` on `SU2Group`, `cube4 4`, plus
   `cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos`.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelCurvedUVAndOPEDischarge4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.GaugeCurvatureDualAndStress4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.ClayCompleteJaffeWittenTarget4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.QuotientContinuumUniversality4D
open Aperanton.QuotientTwoBridgeCorrelator4D
open Aperanton.MultiChannelLatticeUVAndCover4D
open Aperanton.LatticeGroup4D
open Aperanton.LatticeGroup4D.SignedPerm4 (toOrthogonal)
open Aperanton.MultiChannelCurvedUVAndOPEDischarge4D

/-- **K1:** `mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius` on `SU2Group`, `cube4 6` at
    `r_loc = 2`, `r = 3` (plus `embedPoly4D` / `embedLoopPoly4D` at `channelLocalityRadius4D`)
    and two-sided constant (`= 0`) vs `Bool` (`= 1 / 4 > 0`) Duhamel controls. -/
theorem k1_su2_cube4_six_duhamel_collarCov_and_bool_quarter
    (β : ℝ) (z : Site4D (cube4 6))
    (Φ : (Link4D (cube4 6) → SU2Group) → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_loc : ∀ U V : Link4D (cube4 6) → SU2Group,
      (∀ e : Link4D (cube4 6), SiteNear4D (cube4 6) 2 z e.1 → U e = V e) → Φ U = Φ V)
    (P : CurvatureRenormTower4D) (w : DisplacedPlaqMonomial4D) (p : ClosedLoopPoly4D)
    (W₀ W₁ : Link4D (cube4 6) → SU2Group) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    let r_w := channelLocalityRadius4D (fun _ ↦ 1) P.r_mix (embedPoly4D w) 0
    let r_p := channelLocalityRadius4D (fun _ ↦ 1) P.r_mix (embedLoopPoly4D p) 0
    let Φ_w := latticeChannelObs4D C2 C2.rep (fun _ ↦ 6) (fun _ _ _ ↦ 0) P (embedPoly4D w) 0 z
    let Φ_p := latticeChannelObs4D C2 C2.rep (fun _ ↦ 6) (fun _ _ _ ↦ 0) P (embedLoopPoly4D p) 0 z
    (mcCollarBoundaryPlaqs 6 3 z).card ≤ 768 * (3 + 2) ^ 3 ∧
    ballCondExpect SU2Group C2.wilsonPlaq β 6 3 z Φ W₁ -
        ballCondExpect SU2Group C2.wilsonPlaq β 6 3 z Φ W₀ =
      (∫ t in (0 : ℝ)..1, ∑ q ∈ mcCollarBoundaryPlaqs 6 3 z,
        mcDuhamelSinglePlaqCollarCov SU2Group C2.wilsonPlaq β 6 3 z Φ W₀ W₁ q t) ∧
    ballCondExpect SU2Group C2.wilsonPlaq β 6 (r_w + 1) z Φ_w W₁ -
        ballCondExpect SU2Group C2.wilsonPlaq β 6 (r_w + 1) z Φ_w W₀ =
      (∫ t in (0 : ℝ)..1, ∑ q ∈ mcCollarBoundaryPlaqs 6 (r_w + 1) z,
        mcDuhamelSinglePlaqCollarCov SU2Group C2.wilsonPlaq β 6 (r_w + 1) z Φ_w W₀ W₁ q t) ∧
    ballCondExpect SU2Group C2.wilsonPlaq β 6 (r_p + 1) z Φ_p W₁ -
        ballCondExpect SU2Group C2.wilsonPlaq β 6 (r_p + 1) z Φ_p W₀ =
      (∫ t in (0 : ℝ)..1, ∑ q ∈ mcCollarBoundaryPlaqs 6 (r_p + 1) z,
        mcDuhamelSinglePlaqCollarCov SU2Group C2.wilsonPlaq β 6 (r_p + 1) z Φ_p W₀ W₁ q t) ∧
    mcDuhamelCov (ballLinkHaar SU2Group 6 3 z) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) 0 = 0 ∧
    mcDuhamelCov mcBoolUniformMeasure (fun _ ↦ 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) 0 = 1 / 4 ∧
    0 < mcDuhamelCov mcBoolUniformMeasure (fun _ ↦ 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0)
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) 0 := by
  intro C2 r_w r_p Φ_w Φ_p
  have hd := mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius SU2Group
    C2.continuous_wilsonPlaq β 6 2 3 le_rfl z hΦ_cont hΦ_loc W₀ W₁
  have hlaw_w := latticeChannelObs4D_laws C2 C2.rep (fun _ ↦ 6) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ ↦ continuous_const) P (embedPoly4D w) 0
  have hlaw_p := latticeChannelObs4D_laws C2 C2.rep (fun _ ↦ 6) (fun _ _ _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ ↦ continuous_const) P (embedLoopPoly4D p) 0
  have hdw := mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius SU2Group
    C2.continuous_wilsonPlaq β 6 r_w (r_w + 1) le_rfl z (hlaw_w.2.2.2 z) (hlaw_w.2.2.1 z) W₀ W₁
  have hdp := mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius SU2Group
    C2.continuous_wilsonPlaq β 6 r_p (r_p + 1) le_rfl z (hlaw_p.2.2.2 z) (hlaw_p.2.2.1 z) W₀ W₁
  exact ⟨hd.1, hd.2.2.2.1, hdw.2.2.2.1, hdp.2.2.2.1, hd.2.2.2.2 1 0,
    mcDuhamelCov_bool_half_eq_quarter.1, mcDuhamelCov_bool_half_eq_quarter.2⟩

/-- **K2:** `piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy` and
    `mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le` on `su2ToSO3 : SU2Group →* SONGroup 3`
    and trivial-kernel `MonoidHom.id SU2Group` (`sheetTamedCoverPlaq = wilsonPlaq`). -/
theorem k2_su2_so3_piG_dichotomy_and_relBox_sheetTamed
    (β α : ℝ) (u : SU2Group)
    (z₀ : Site4D (cube4 6)) (W : Link4D (cube4 6) → SU2Group)
    (hβ : 0 < β) (hα : 0 ≤ α) :
    let L2 := su2IsCompactConnectedSimpleLieGroup
    let L3 := so3IsCompactConnectedSimpleLieGroup
    let F2 := FaithfulGaugeCarrier.ofSimpleLieGroup L2
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h))
    let F3 := sonFaithfulGaugeCarrier 3 (by decide)
    haveI : Finite su2ToSO3.ker := Nat.finite_of_card_ne_zero (by
      rw [su2ToSO3_ker_eq_center, L2.hCenter_card]; decide)
    letI : Fintype su2ToSO3.ker := Fintype.ofFinite su2ToSO3.ker
    haveI : Subsingleton (MonoidHom.id SU2Group).ker :=
      ⟨fun a b ↦ Subtype.ext ((MonoidHom.mem_ker.mp a.2).trans (MonoidHom.mem_ker.mp b.2).symm)⟩
    letI : Fintype (MonoidHom.id SU2Group).ker := Fintype.ofFinite (MonoidHom.id SU2Group).ker
    su2ToSO3.ker ≤ ((carrierOnto L3).comp su2ToSO3).ker ∧
    sheetTamedCoverPlaq F2 (MonoidHom.id SU2Group) L2.carrier.wilsonPlaq β α u =
      L2.carrier.wilsonPlaq u ∧
    ∃ (δ_sc δ_lift δ_Z : ℝ),
      0 < δ_sc ∧ 0 < δ_lift ∧ 0 < δ_Z ∧
      |relBoxCondExpect SU2Group (L3.carrier.wilsonPlaq ∘ su2ToSO3) β 6 2 z₀ (fun _ ↦ 1) W -
        relBoxCondExpect SU2Group
          (sheetTamedCoverPlaq F2 su2ToSO3 L3.carrier.wilsonPlaq β α) β 6 2 z₀ (fun _ ↦ 1) W| ≤
        4 * 1 *
          (mcRelBoxCondProbLFPiG F2 F3 L3.carrier.wilsonPlaq su2ToSO3 δ_sc δ_lift β 6 2 z₀ W +
            6 * (2 : ℝ) ^ 4 * (Fintype.card su2ToSO3.ker : ℝ) *
              Real.exp (-(α * (δ_Z / 2)))) := by
  intro L2 L3 F2 F3
  have : Finite su2ToSO3.ker := Nat.finite_of_card_ne_zero (by
    rw [su2ToSO3_ker_eq_center, L2.hCenter_card]; decide)
  let _ : Fintype su2ToSO3.ker := Fintype.ofFinite su2ToSO3.ker
  have : Subsingleton (MonoidHom.id SU2Group).ker :=
    ⟨fun a b ↦ Subtype.ext ((MonoidHom.mem_ker.mp a.2).trans (MonoidHom.mem_ker.mp b.2).symm)⟩
  let _ : Fintype (MonoidHom.id SU2Group).ker := Fintype.ofFinite (MonoidHom.id SU2Group).ker
  have hdic := piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy L3 F3
    su2ToSO3 ((carrierOnto L3).comp su2ToSO3) (fun _ ↦ rfl)
  have hid_ker : (MonoidHom.id SU2Group).ker = ⊥ := MonoidHom.ker_id
  have htriv := (mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le F2 F2
    L2.carrier.continuous_wilsonPlaq (MonoidHom.id SU2Group) continuous_id
    Function.surjective_id (by rw [hid_ker]; exact bot_le)).1 hid_ker β α u
  obtain ⟨δ_sc, δ_lift, δ_Z, h1, h2, h3, hbd⟩ :=
    (mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le F2 F3
      L3.carrier.continuous_wilsonPlaq su2ToSO3 continuous_su2ToSO3
      surjective_su2ToSO3 su2ToSO3_ker_eq_center.le).2
  refine ⟨hdic.1, htriv, δ_sc, δ_lift, δ_Z, h1, h2, h3, ?_⟩
  exact hbd le_rfl (by decide) z₀ hβ hα continuous_const (fun _ _ ↦ rfl) zero_le_one
    (fun _ ↦ by norm_num) W

/-- **K3:** `hypercube18_cellRefl0SymPartner_eq_self_exact` and
    `hypercube18_latticeMixedSchwinger_signedPerm384_equivariant` on `SU2Group`, `cube4 4`. -/
theorem k3_su2_cube4_four_hypercube18_cellRefl0_and_signedPerm384
    (P : CurvatureRenormTower4D) (hZ_iso : P.Z_2pp_diag 0 = P.Z_2pp_off 0)
    (z β : ℝ) (h : HypercubeCurv18Tag4D) (x : Site4D (cube4 4))
    (U : Link4D (cube4 4) → SU2Group)
    (n : ℕ) (hs : Fin n → HypercubeCurv18Tag4D) (g : SignedPerm4)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    let φ_0pp : ℕ → Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ :=
      fun _ ↦ rescaledCubeField C2 z β (cube4 4)
    Fintype.card HypercubeCurv18Tag4D = 18 ∧
    Fintype.card SignedPerm4 = 384 ∧
    cellRefl0SymPartner (mcTagThetaSign4D h.toCurvatureTag)
        (latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) φ_0pp P (embedTag4D h.toCurvatureTag) 0) x U =
      latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) φ_0pp P (embedTag4D h.toCurvatureTag) 0 x U ∧
    latticeMixedSchwinger C2.wilsonPlaq β (cube4 4) (1 / 2) n
        (fun i ↦ latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) φ_0pp P
          (embedTag4D (hs i).toCurvatureTag) 0)
        (schwartzO4N n (toOrthogonal g⁻¹) F) =
      ((∏ i : Fin n, mcHypercubeSignedPermSign g (hs i) : ℝ) : ℂ) *
        latticeMixedSchwinger C2.wilsonPlaq β (cube4 4) (1 / 2) n
          (fun i ↦ latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) φ_0pp P
            (embedTag4D (mcHypercubeSignedPermTag g (hs i)).toCurvatureTag) 0) F := by
  intro C2 φ_0pp
  have hcell_resc : ∀ (m : ℕ) (y : Site4D (cube4 4)) (V : Link4D (cube4 4) → SU2Group),
      φ_0pp m (cellRefl0 y) V = φ_0pp m y (reflLinkConfig0 V) := by
    intro _ y V
    unfold φ_0pp rescaledCubeField ClaySpecLatticeVariance4D.aff
    rw [plaqCubeCellField_cellRefl0 C2.wilsonPlaq C2.wilsonPlaq_conj C2.wilsonPlaq_inv y V]
  have hb4_resc : ∀ (g₀ : SignedPerm4) (y : Site4D (cube4 4)) (V : Link4D (cube4 4) → SU2Group),
      φ_0pp 0 (actCellIso g₀ y) (actConfIso SU2Group g₀ V) = φ_0pp 0 y V := by
    intro g₀ y V
    unfold φ_0pp rescaledCubeField ClaySpecLatticeVariance4D.aff
    rw [plaqCubeCellField_actConfIso g₀ C2.wilsonPlaq C2.wilsonPlaq_conj C2.wilsonPlaq_inv y V]
  have h3a := hypercube18_cellRefl0SymPartner_eq_self_exact C2 C2.rep (fun _ ↦ 4) φ_0pp
    hcell_resc P
  have h3b := hypercube18_latticeMixedSchwinger_signedPerm384_equivariant C2 C2.rep (fun _ ↦ 4)
    φ_0pp 0 hb4_resc P hZ_iso (a := (1 / 2 : ℝ)) (by norm_num) β
  exact ⟨h3a.1, h3b.1, h3a.2.2.1 h 0 x U, (h3b.2.2.2 n hs g F).1⟩

/-- **K4:** `mcFullyCenteredRenormTower_primary_expect_eq_zero` across all `274` primary tags
    (`scalar0pp`, `pseudoscalar0mp`, `stress2pp`, and `curvQuad`) on `SU2Group`, `cube4 4`, plus
    `cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos`. -/
theorem k4_su2_cube4_four_centered_primary274_and_reflPair_rp
    (base : CurvatureRenormTower4D) (z β : ℝ)
    (t : CurvatureChannelTag4D) (x : Site4D (cube4 4))
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ (1 / 2 : ℝ) ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → (2 : ℝ) ≤ v 0) :
    let C2 := su2IsCompactConnectedSimpleLieGroup.carrier
    let φ_0pp : ℕ → Site4D (cube4 4) → (Link4D (cube4 4) → SU2Group) → ℝ :=
      fun _ ↦ rescaledCubeField C2 z β (cube4 4)
    let P_ctr := mcFullyCenteredRenormTower4D C2 (fun _ ↦ 4) (fun _ ↦ β) base
    let ψ_odd := cellRefl0SymPartner (-1)
      (plaqDualPseudoscalarField C2.wilsonPlaq :
        Site4D (cube4 (2 * 3)) → (Link4D (cube4 (2 * 3)) → SU2Group) → ℝ)
    let F₂ := reflPairOffDiag (1 / 2) (by norm_num) 2 (by norm_num) f hf_bdd hf_pos
    Fintype.card CurvatureChannelTag4D = 274 ∧
    ymExpect4D SU2Group C2.wilsonPlaq β (cube4 4)
        (latticeChannelObs4D C2 C2.rep (fun _ ↦ 4) φ_0pp P_ctr (embedTag4D t) 0 x) = 0 ∧
    0 ≤ (-1 : ℝ) * (latticeSchwinger C2.wilsonPlaq β (cube4 (2 * 3)) 1 ψ_odd 2 F₂.1).re := by
  intro C2 φ_0pp P_ctr ψ_odd F₂
  have hcont_resc : ∀ (m : ℕ) (y : Site4D (cube4 4)), Continuous (φ_0pp m y) := by
    intro _ y
    unfold φ_0pp rescaledCubeField ClaySpecLatticeVariance4D.aff
    exact continuous_const.mul
      ((continuous_plaqCubeCellField C2.continuous_wilsonPlaq y).sub continuous_const)
  have h0 := mcFullyCenteredRenormTower_primary_expect_eq_zero C2 C2.rep (fun _ ↦ 4) (fun _ ↦ β)
    base (fun _ _ _ ↦ 0) (fun _ _ ↦ continuous_const)
    (fun _ _ ↦ WilsonTimeSymmetries4D.ymExpect4D_const SU2Group
      C2.continuous_wilsonPlaq β (cube4 4) 0)
  have hctr := mcFullyCenteredRenormTower_primary_expect_eq_zero C2 C2.rep (fun _ ↦ 4) (fun _ ↦ β)
    base φ_0pp hcont_resc (fun m y ↦ h0.2.1 m z y)
  have hrp := cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos 3
    C2.continuous_wilsonPlaq C2.wilsonPlaq_conj C2.wilsonPlaq_inv β
    (a := (1 : ℝ)) (by norm_num) (θ := -1) (by norm_num)
    (plaqDualPseudoscalarField C2.wilsonPlaq)
    (fun y ↦ continuous_plaqDualPseudoscalarField C2.continuous_wilsonPlaq y) 1
    (fun y U V h ↦ plaqDualPseudoscalarField_local C2.wilsonPlaq y U V h)
    (1 / 2) (by norm_num) 2 (by norm_num) f hf_bdd hf_pos
    (by norm_num) (by norm_num)
  exact ⟨hctr.1, hctr.2.2.1 t 0 x, hrp.2.1⟩

end Aperanton.MultiChannelCurvedUVAndOPEDischarge4DProbe
