/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-!
# Positive Probe for `Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D`

Exercises `FSSD1`–`FSSD4` (`card_domSeamPlaqs_and_wilsonAction_threeWay_split`,
`freeSeam_zero_decoupling_and_exact_ftc_diff`, `hmgf_shell_of_freeSeam_bdryCov_and_extMGF`,
`hoffB_of_freeSeam_bdryCov_and_extMGF`, `all20_freeSeam_decoupling_and_hcwFree_hoffB`,
`eightFaceExtFlux4D_gaugeInv_exterior_and_constField`,
`sun_eightFaceExtFlux_mgf_couplingRadii_and_schf_tail`, and
`su2_su3_freeSeam_decoupling_and_eightFace_checks`) on `ymExpect4D` with zero `: True` theorems.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.FaithfulRescaledCubeField4D
open Aperanton.RoughStoppingDomainStrongMarkov4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

namespace Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D

/-- **Probe 1 (`FSSD1`):** Verifies the `3750 * R ^ 4` seam-plaquette bound and exact `t = 0`
    free-seam decoupling (`domSeamCondExpect ... 0 Φ W = fullSeamInterpExpect ... 0 Φ`) plus exact
    `t = 1` recovery of `ymExpect4D`. -/
theorem probe_fssd1_seam_card_and_zero_decoupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {M R : ℕ} [NeZero M] (hR2 : 2 ≤ R) (hM : 4 * R + 4 ≤ M)
    (D : Finset (Site4D (cube4 M)))
    (hinner : ∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D)
    (houter : ∀ v ∈ D, torusInfDist M 0 v < 2 * R)
    (W : Link4D (cube4 M) → G) :
    (domSeamPlaqs M D).card ≤ 3750 * R ^ 4 ∧
    domSeamCondExpect G s β M D 0 (plaqCubeCellField s 0) W =
      fullSeamInterpExpect G s β M D 0 (plaqCubeCellField s 0) ∧
    fullSeamInterpExpect G s β M D 1 (plaqCubeCellField s 0) =
      ymExpect4D G s β (cube4 M) (plaqCubeCellField s 0) := by
  have h1 := card_domSeamPlaqs_and_wilsonAction_threeWay_split (G := G) (by omega : 1 ≤ R) hM D
  have h2 := freeSeam_zero_decoupling_and_exact_ftc_diff hs β D
    (continuous_plaqCubeCellField hs 0) W
    (fun u_in W₁ W₂ ↦ (h1.2.1 hR2 hinner).2 s u_in W₁ W₂)
  exact ⟨(h1.1 houter).2.2, h2.2.2.1, h2.2.1⟩

/-- **Probe 2 (`FSSD2`):** Verifies the `hcw_shift`-free `hmgf_shell` reduction and all-20-families
    free-seam decoupling instantiation on `CompactSimpleGaugeFamily`. -/
theorem probe_fssd2_hcwFree_shell_mgf_and_all20
    (tag : CompactSimpleGaugeFamily) :
    ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
      (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
      (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
      (L_F : IsCompactConnectedSimpleLieGroup G_F)
      (FC_F : FaithfulGaugeCarrier G_F tag.faithfulRepDim),
      L_F.quotientDatum = tag.toCentralQuotientDatum ∧
      ∀ (M R : ℕ) [NeZero M], 2 ≤ R → 4 * R + 4 ≤ M →
        ∀ (D : Finset (Site4D (cube4 M))),
          (∀ u : Site4D (cube4 M), torusInfDist M 0 u < R → u ∈ D) →
        ∀ (β : ℝ) (W : Link4D (cube4 M) → G_F),
          domSeamCondExpect G_F FC_F.wilsonPlaq β M D 0
              (plaqCubeCellField FC_F.wilsonPlaq 0) W =
            fullSeamInterpExpect G_F FC_F.wilsonPlaq β M D 0
              (plaqCubeCellField FC_F.wilsonPlaq 0) := by
  obtain ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, hdec, _⟩ :=
    all20_freeSeam_decoupling_and_hcwFree_hoffB tag
  exact ⟨G_F, i1, i2, i3, i4, i5, i6, i7, i8, L_F, FC_F, hq, hdec⟩

/-- **Probe 3 (`FSSD3` & `FSSD4`):** Verifies concrete `SU(2)` (`≤ exp 50`) and `SU(3)`
    (`≤ exp 225`) Boltzmann MGF bounds on `ymExpect4D` for `eightFaceExtFlux4D`, plus zero-wrapping
    `U_unif` scaling `(4 / 3) * R ^ 4 * θ₀ ^ 2 ≤ eightFaceExtFlux4D ... U_unif`. -/
theorem probe_fssd3_fssd4_su2_su3_mgf_and_constField
    {m R : ℕ} [NeZero (2 * m)] (hR : 1 ≤ R) (hM : 8 * R + 12 ≤ 2 * m)
    {β c_tilt δ₀ θ₀ : ℝ} (hβ : 0 < β) (hc_nn : 0 ≤ c_tilt)
    (hθβ : 48 * c_tilt * (R : ℝ) ^ 4 ≤ β)
    (hδ0_pos : 0 < δ₀) (hδ0_le2 : δ₀ ≤ 2)
    (hθ0_pos : 0 < θ₀) (hθ0_le_pi : θ₀ ≤ Real.pi)
    (hθ0_small : (1 - Real.cos θ₀) / 6 < δ₀) (h2pi : 2 * Real.pi ≤ θ₀ * (m : ℝ)) :
    ymExpect4D SU2Group fssdSU2FaithfulCarrier.wilsonPlaq
        β (cube4 (2 * m))
        (fun W ↦ Real.exp (c_tilt *
          eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R W)) ≤ Real.exp 50 ∧
    ymExpect4D (SUNGroup 3) (sunFaithfulGaugeCarrier 3 (by decide)).wilsonPlaq
        β (cube4 (2 * m))
        (fun W ↦ Real.exp (c_tilt * eightFaceExtFlux4D
          (sunFaithfulGaugeCarrier 3 (by decide)) (2 * m) R W)) ≤ Real.exp 225 ∧
    ∃ U_unif : Link4D (cube4 (2 * m)) → SU2Group,
      U_unif ∈ roughSpanGoodEvent su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        δ₀ (2 * m) 0 R ∧
      (4 / 3) * (R : ℝ) ^ 4 * θ₀ ^ 2 ≤
        eightFaceExtFlux4D fssdSU2FaithfulCarrier (2 * m) R U_unif := by
  have hm2 : 2 ≤ m := by omega
  have hchk := su2_su3_freeSeam_decoupling_and_eightFace_checks
  obtain ⟨hsu2, hsu3⟩ := hchk.2.1 hm2 hβ hc_nn hθβ
  obtain ⟨U_unif, hgood, hlow⟩ :=
    hchk.2.2.1 hR hM hδ0_pos hδ0_le2 hθ0_pos hθ0_le_pi hθ0_small h2pi
  exact ⟨hsu2, hsu3, U_unif, hgood, hlow⟩

end Aperanton.Probes.FreeSeamStoppingDuhamelAndTiledLoopBoltzmannMGF4D
