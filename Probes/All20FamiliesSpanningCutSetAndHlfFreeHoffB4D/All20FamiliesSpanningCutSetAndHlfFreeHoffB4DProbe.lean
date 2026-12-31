/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

/-!
# Probe for `Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D` (`Layer0 §28`, `SCHF1`–`SCHF4`)

Known-answer checks `K1`–`K4` covering `SU(2)`, `SU(3)`, `G_2`, `4^4` (`n = 2` even),
`6^4` (`n = 3` odd), separating small-field shell duality, `hlf`-free scalar & multi-channel
sub-exponential MGF `hann_uv`/`hoffB` reductions, all-20 `twoLoopBetaSchedule` synthesis, and
both sharp foils (`ε₀ = 0` and `#395` constant small magnetic field).
-/

set_option autoImplicit false

namespace Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DProbe

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.AllCompactSimpleLieGroups Aperanton.ExceptionalCompactLieGroups4D
open Aperanton.ContinuumO4Restoration4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum
open Aperanton.PerturbativeUVDriftCone4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.PlaquetteChessboard4D
open Aperanton.MultiChannelWightmanAndEMT4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D

noncomputable section

private def su2CarrierProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- `K1`: Concrete `SCHF1` volume-free multi-plaquette exponential moment bound on BOTH `4^4`
    (`n = 2` even) and `6^4` (`n = 3` odd!) tori for `SU(2)`, `SU(3)`, and `G_2`. -/
theorem schf_k1_multiPlaq_even_and_odd_halfSides :
    (∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 4))),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq 3 (cube4 4) (fun U ↦
            ∏ p ∈ J, Real.exp (3 * ((2 : ℝ) -
              su2CarrierProbe.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          (C₂ * (3 : ℝ) ^ (8 * Module.finrank ℝ su2CarrierProbe.lieAlg)) ^ J.card) ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 6))),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq 6 (cube4 6)
            (fun U ↦ ∏ p ∈ J, Real.exp (6 * ((3 : ℝ) -
              (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
                (plaquetteHolonomy4D U p)))) ≤
          (C₃ * (6 : ℝ) ^ (8 * Module.finrank ℝ
            (sunFaithfulGaugeCarrier 3 (by decide)).lieAlg)) ^ J.card) ∧
    (∃ Cg : ℝ, 0 < Cg ∧
      ∀ (cls : PlaqClass24) (J : Finset (Plaquette4D (cube4 6))),
        (∀ p ∈ J, plaqTransverseClass p = cls) →
        ymExpect4D G2CompactGroup g2FaithfulGaugeCarrier.wilsonPlaq 4 (cube4 6) (fun U ↦
            ∏ p ∈ J, Real.exp (4 * ((7 : ℝ) -
              g2FaithfulGaugeCarrier.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
          (Cg * (4 : ℝ) ^ (8 * Module.finrank ℝ g2FaithfulGaugeCarrier.lieAlg)) ^ J.card) := by
  obtain ⟨C₂, hC₂, h2⟩ := (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox su2CarrierProbe).1
  obtain ⟨C₃, hC₃, h3⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox
      (sunFaithfulGaugeCarrier 3 (by decide))).1
  obtain ⟨Cg, hCg, hg⟩ :=
    (faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox g2FaithfulGaugeCarrier).1
  refine ⟨⟨C₂, hC₂, fun cls J hJ ↦ h2 (fun _ ↦ 2) (fun _ ↦ rfl) (β := 3) (θ := 3)
    (by norm_num) (by norm_num) le_rfl cls J hJ⟩,
    ⟨C₃, hC₃, fun cls J hJ ↦ h3 (fun _ ↦ 3) (fun _ ↦ rfl) (β := 6) (θ := 6)
      (by norm_num) (by norm_num) le_rfl cls J hJ⟩,
    ⟨Cg, hCg, fun cls J hJ ↦ hg (fun _ ↦ 3) (fun _ ↦ rfl) (β := 4) (θ := 4)
      (by norm_num) (by norm_num) le_rfl cls J hJ⟩⟩

/-- `K2`: Concrete `SCHF2` openness, measurability, gauge invariance, and exact 100%-small-field
    separating shell cut-set duality on `SU(2)` and `SU(3)` (`cube4 8`, `R = 2`). -/
theorem schf_k2_open_gaugeInv_and_separatingShell :
    IsOpen (spanningCutSetGoodEvent4D su2CarrierProbe (1 / 4) 8 2) ∧
    MeasurableSet (spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) (1 / 4) 8 2) ∧
    (∀ (g : Site4D (cube4 8) → SU2Group) (U : Link4D (cube4 8) → SU2Group),
      gaugeTransform4D g U ∈ spanningCutSetGoodEvent4D su2CarrierProbe (1 / 4) 8 2 ↔
        U ∈ spanningCutSetGoodEvent4D su2CarrierProbe (1 / 4) 8 2) ∧
    (∀ U : Link4D (cube4 8) → SUNGroup 3,
      U ∈ spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 3 (by decide)) (1 / 4) 8 2 ↔
        ∃ S_cut : Finset (Site4D (cube4 8)),
          (∀ x ∈ S_cut, isSmallFieldSite4D (sunFaithfulGaugeCarrier 3 (by decide)) (1 / 4) U x ∧
            2 ≤ torusInfDist 8 0 x ∧ torusInfDist 8 0 x ≤ 4) ∧
          (∀ (π : List (Site4D (cube4 8))) (hne : π ≠ []),
            IsLInfPath4D 8 π →
            torusInfDist 8 0 (π.head hne) ≤ 2 →
            4 ≤ torusInfDist 8 0 (π.getLast hne) →
            ∃ x ∈ π, x ∈ S_cut)) := by
  have h2 := spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell su2CarrierProbe (1 / 4)
    (M := 8) (R := 2)
  have h3 := spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell
    (sunFaithfulGaugeCarrier 3 (by decide)) (1 / 4) (M := 8) (R := 2)
  exact ⟨h2.1, h3.2.1, h2.2.2.1, h3.2.2.2 (by decide)⟩

/-- `K3`: Concrete `SCHF3` unconditional `hlf` discharge and `hlf`-free scalar `hann_uv` + `hoffB`
    reduction on `SU(3)` for `β_sc m = (m : ℝ) + 1`, taking ONLY `hmgf` on `G_span`. -/
theorem schf_k3_su3_hlfFree_hann_and_hoffB
    {K : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hmgf : ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing 1 2 m ≤ (1 : ℝ) / 16 →
      ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq ((m : ℝ) + 1)
        (cube4 (twoLoopTorusSide 2 K m))
        (Set.indicator (spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 3 (by decide))
            (1 / 4) (twoLoopTorusSide 2 K m) R)
          (fun U ↦ Real.exp ((((sunFaithfulGaugeCarrier 3 (by decide)).c_R * 2)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
              ((m : ℝ) + 1) (twoLoopTorusSide 2 K m) R
              (plaqCubeCellField (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq) 0 U|))) ≤
          Real.exp 1) :
    (∀ᶠ m : ℕ in atTop, ∀ (M n R : ℕ) [NeZero M], M = 2 * n → 1 ≤ R →
      ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq ((m : ℝ) + 1)
          (cube4 M) ((spanningCutSetGoodEvent4D (sunFaithfulGaugeCarrier 3 (by decide))
            (1 / 4) M R)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
        (48 * 81 * (4 / Real.log (100 / 81)) ^ 4) * Real.exp (-(kappaBanachUV * (R : ℝ)))) ∧
    (let C_lin := 2 * ((24 : ℝ) ^ 4 * (Real.exp 1 * 2)) * (1 + (1 : ℝ) ^ (-7 : ℤ))
     1 ≤ C_lin ∧
     ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
       ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
         y ∈ ballN k ((twoLoopTorusSide 2 K m : ℝ) * twoLoopSpacing 1 2 m / 4) →
         |siteCorr (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq ((m : ℝ) + 1)
           (cube4 (twoLoopTorusSide 2 K m)) (twoLoopSpacing 1 2 m)
           (faithfulRescaledCubeField (sunFaithfulGaugeCarrier 3 (by decide))
             (canonicalCubeScale (sunFaithfulGaugeCarrier 3 (by decide)).c_R
               (twoLoopSpacing 1 2) m)
             ((m : ℝ) + 1) (cube4 (twoLoopTorusSide 2 K m))) k y| ≤
           C_lin ^ k * (Nat.factorial k : ℝ) * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) := by
  have hβ_top : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hhlf := spanningCutSet_hlf_discharge_of_tendsto_atTop (sunFaithfulGaugeCarrier 3 (by decide))
    (by norm_num : (0 : ℝ) < 1 / 4) hβ_top
  have hres := faithful_hann_uv_and_hoffB_hlfFree_of_spanningCutSet_subexp_mgf
    (sunFaithfulGaugeCarrier 3 (by decide)) (ℓ_conf := 1) (C_ann₀ := 2) (M_mgf := Real.exp 1)
    (δ_uv := 1) (ε₀ := 1 / 4) (M₁ := 2) zero_lt_one (by norm_num)
    (Real.one_le_exp zero_le_one) zero_lt_one le_rfl (by norm_num) hK_top hβ_top hmgf
  exact ⟨hhlf, hres.2.1, hres.2.2.2.1⟩

/-- `K4`: Concrete `SCHF4` all-20 binding across representative classical & exceptional families
    (`.suSC 1`, `.suQuot 2 3`, `.g2`, `.f4`, `.e7Ad`, `.e8`), plus BOTH sharp foils (`ε₀ = 0` and
    `#395` constant small magnetic field on `SU(2)`). -/
theorem schf_k4_all20_and_foils :
    (∀ F ∈ ([CompactSimpleGaugeFamily.suSC 1 le_rfl,
        CompactSimpleGaugeFamily.suQuot 2 3 (by decide) (by decide) ⟨1, rfl⟩,
        CompactSimpleGaugeFamily.g2, CompactSimpleGaugeFamily.f4,
        CompactSimpleGaugeFamily.e7Ad, CompactSimpleGaugeFamily.e8] :
        List CompactSimpleGaugeFamily),
      ∃ G_F : Type, ∃ (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F),
        L_F.quotientDatum = F.toCentralQuotientDatum) ∧
    (spanningCutSetGoodEvent4D su2CarrierProbe 0 4 1 = ∅ ∧
      ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq 100 (cube4 4)
        ((spanningCutSetGoodEvent4D su2CarrierProbe 0 4 1)ᶜ.indicator fun _ ↦ (1 : ℝ)) = 1) ∧
    (∃ (M_min : ℕ) (c₀ : ℝ), 3 ≤ M_min ∧ 0 < c₀ ∧ c₀ < 1 / 2 ∧
      ∀ (M : ℕ) [NeZero M], M_min ≤ M → ∀ {R : ℕ}, 1 ≤ R →
      ∃ (q : ℕ) (U_const : Link4D (cube4 M) → SU2Group),
        1 ≤ q ∧
        U_const ∈ spanningCutSetGoodEvent4D su2CarrierProbe (1 / 2) M R ∧
        ∀ x : Site4D (cube4 M),
          c₀ / 48 ≤ plaqCubeCellField su2CarrierProbe.wilsonPlaq x (fun _ ↦ 1) -
            plaqCubeCellField su2CarrierProbe.wilsonPlaq x U_const) := by
  have hfoils := spanningCutSet_zeroThreshold_and_constField_foils_4d
  refine ⟨fun F _ ↦ ?_, hfoils.1 su2CarrierProbe 100, ?_⟩
  · obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, _, _, _, _, _, _, _, _, _, _, _, _, hq, _⟩ :=
      all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis F
    exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, hq⟩
  · obtain ⟨M_min, c₀, hM3, hc0_pos, hc0_lt, hM⟩ := hfoils.2 (ε₀ := 1 / 2) (by norm_num)
    refine ⟨M_min, c₀, hM3, hc0_pos, hc0_lt, fun M _ hMge {R} hR ↦ ?_⟩
    obtain ⟨q, U_const, hq, hgood, _, _, hgap⟩ := hM M hMge hR
    exact ⟨q, U_const, hq, hgood, hgap⟩

end

end Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4DProbe
