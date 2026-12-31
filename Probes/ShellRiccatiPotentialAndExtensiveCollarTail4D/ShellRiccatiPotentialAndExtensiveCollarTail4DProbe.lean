/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
import Aperanton.SUNCompactSimpleLieGroup4D

/-!
# Positive probe (`K1`–`K4`) for `Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D`

- `K1`: unconditional `SU2Group` witness on `cube4 16` at `r = 1` (`8 * 1 + 8 = 16`) of
  `card_evenBandPlaqSet = 1` and `EB1`
  (`evenCollarBandGoodEvent4D_open_exterior_and_constField_excl`: openness, Borel measurability,
  exteriority outside `ballLinkPred 16 2 0`, and `SCHF4` exclusion).
- `K2`: unconditional `SU2Group` witness of `EB2`
  (`evenCollarBandGoodEvent4D_compl_prob_le_evenBox`) giving the volume-free `(r ^ 4)`-power
  `SCHF1c` tail on every even torus `M = 2 * n`.
- `K3`: unconditional `SU2Group` witness of `EB3`
  (`evenCollarBand_dyadic_badTail_eventually_le_one`) along `K m = m + 3`, `β_sc m = m + 1`,
  `R_cut = dyadicConfBase 1`, discharging `M_bad ≤ 1` for all `1 ≤ R` eventually with zero
  external hypotheses.
- `K4`: unconditional `SU2Group` witness of `RP1` (`ymExpect4D_indicator_exp_riccati_potential_le`
  with non-zero potential `V j _ = -(j : ℝ)`) and `W2A4`
  (`spanningCutSet_hmgf_and_hoffB_of_bandRiccatiShells_above_coupling`).
-/

set_option autoImplicit false

namespace Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DProbe

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OffDiagOSDatum Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.RescaledScheduleGroundedBridge4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D

noncomputable section

private def su2CarrierProbe : FaithfulGaugeCarrier SU2Group 2 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup su2IsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ su2_ext_iff.mpr h)

/-- `K1`: on `cube4 16` at `r = 1`, `evenBandPlaqSet 16 1` has cardinality `1` and `EB1` gives
    openness, Borel measurability, exteriority outside `ballLinkPred 16 2 0`, and `SCHF4`
    constant-deficit exclusion on `SU2Group`. -/
theorem probe_k1_even_band_open_exterior_excl_su2 (δ_band : ℝ) :
    (evenBandPlaqSet 16 1).card = 1 ∧
    IsOpen (evenCollarBandGoodEvent4D su2CarrierProbe δ_band 16 1) ∧
    MeasurableSet (evenCollarBandGoodEvent4D su2CarrierProbe δ_band 16 1) ∧
    (∀ U₁ U₂ : Link4D (cube4 16) → SU2Group,
      (∀ e : Link4D (cube4 16), ¬ ballLinkPred 16 2 0 e → U₁ e = U₂ e) →
        (U₁ ∈ evenCollarBandGoodEvent4D su2CarrierProbe δ_band 16 1 ↔
          U₂ ∈ evenCollarBandGoodEvent4D su2CarrierProbe δ_band 16 1)) ∧
    (∀ U_const : Link4D (cube4 16) → SU2Group,
      (∀ x : Site4D (cube4 16),
        δ_band ≤ (2 : ℝ) - su2CarrierProbe.wilsonPlaq
          (plaquetteHolonomy4D U_const (x, plaqPlane01))) →
      U_const ∉ evenCollarBandGoodEvent4D su2CarrierProbe δ_band 16 1) := by
  have hcard : (evenBandPlaqSet 16 1).card = 1 := by
    simpa using card_evenBandPlaqSet (M := 16) (r := 1) (by decide)
  have heb1 := evenCollarBandGoodEvent4D_open_exterior_and_constField_excl
    su2CarrierProbe δ_band (M := 16) (r := 1)
  exact ⟨hcard, heb1.1, heb1.2.1, heb1.2.2.1 (by decide) (by decide),
    heb1.2.2.2 (by decide) (by decide)⟩

/-- `K2`: unconditional `SU2Group` `SCHF1c` tail bound (`EB2`) on `(evenCollarBandGoodEvent4D)ᶜ`. -/
theorem probe_k2_even_band_compl_prob_su2 :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {M n r : ℕ} [NeZero M], M = 2 * n → 8 * r + 8 ≤ M →
      ∀ {β δ_band : ℝ}, 1 ≤ β →
        ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq β (cube4 M)
            ((evenCollarBandGoodEvent4D su2CarrierProbe δ_band M r)ᶜ.indicator fun _ ↦ (1 : ℝ)) ≤
          (C_rate * β ^ (8 * Module.finrank ℝ su2CarrierProbe.lieAlg) *
            Real.exp (-(β * δ_band))) ^ (r ^ 4) :=
  evenCollarBandGoodEvent4D_compl_prob_le_evenBox su2CarrierProbe

/-- `K3`: unconditional `SU2Group` witness of `EB3` discharging `M_bad ≤ 1` for all `1 ≤ R` along
    `K m = m + 3`, `β_sc m = m + 1`, `R_cut = dyadicConfBase 1`. -/
theorem probe_k3_dyadic_bad_tail_eventually_le_one_su2 :
    let K : ℕ → ℕ := fun m ↦ m + 3
    let β_sc : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR : 1 ≤ R),
      ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide 1 K m))
        (((⋂ j ∈ Finset.range (dyadicStepsTo R hR (dyadicConfBase 1 m)),
          evenCollarBandGoodEvent4D su2CarrierProbe 1
            (twoLoopTorusSide 1 K m) (2 ^ j * R))ᶜ).indicator
            (fun U ↦ Real.exp (((1 : ℝ)⁻¹ * (R : ℝ) ^ 4) *
              |ballCondExpect SU2Group su2CarrierProbe.wilsonPlaq
                  (β_sc m) (twoLoopTorusSide 1 K m) R 0
                  (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U -
                fieldMean su2CarrierProbe.wilsonPlaq (β_sc m)
                  (cube4 (twoLoopTorusSide 1 K m))
                  (plaqCubeCellField su2CarrierProbe.wilsonPlaq)|))) ≤ 1 := by
  have hβ : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hfit : ∀ᶠ m : ℕ in atTop,
      8 * dyadicConfBase 1 m + 8 ≤ twoLoopTorusSide 1 (fun k ↦ k + 3) m := by
    refine Eventually.of_forall fun m ↦ ?_
    unfold twoLoopTorusSide
    have hN : 1 ≤ dyadicConfBase 1 m := by
      unfold dyadicConfBase
      exact Nat.mul_pos (pow_pos two_pos m) Nat.one_pos
    have h2K : 8 ≤ 2 ^ (m + 3) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  exact evenCollarBand_dyadic_badTail_eventually_le_one
    su2CarrierProbe zero_lt_one zero_lt_one hβ (dyadicConfBase 1) hfit

/-- `K4`: unconditional `SU2Group` 1-shell potential telescope (`RP1`) with non-zero potential
    `V j _ = -(j : ℝ)` (`V 0 = 0`, `V 1 = -1`, `v 0 = 1`) and `SU2Group` `W2A4` reduction. -/
theorem probe_k4_riccati_step_and_w2a4_su2 (β : ℝ) :
    ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq β (cube4 4)
        ((⋂ _j ∈ Finset.range 1, (Set.univ : Set (Link4D (cube4 4) → SU2Group))).indicator
          (fun U ↦ Real.exp ((0 : ℝ) * ((0 : ℝ) +
            ∑ j ∈ Finset.range 1, (1 : ℝ) * ballIncrement SU2Group
              su2CarrierProbe.wilsonPlaq β 4 (j + 1) (j + 2) 0
              (plaqCubeCellField su2CarrierProbe.wilsonPlaq 0) U) +
            (-(0 : ℕ) : ℝ)))) ≤
      Real.exp (∑ _j ∈ Finset.range 1, (1 : ℝ)) *
        ymExpect4D SU2Group su2CarrierProbe.wilsonPlaq β (cube4 4)
          (fun _ ↦ Real.exp ((0 : ℝ) * (0 : ℝ) + (-(1 : ℕ) : ℝ))) ∧
    ∃ A_su2 : ℝ, 1 ≤ A_su2 := by
  refine ⟨?_, ?_⟩
  · let s := su2CarrierProbe.wilsonPlaq
    have hs : Continuous s := continuous_charPlaq SU2Group su2CarrierProbe.rep
    have hΦ : Continuous (plaqCubeCellField s (0 : Site4D (cube4 4))) :=
      continuous_plaqCubeCellField hs 0
    refine ymExpect4D_indicator_exp_riccati_potential_le SU2Group hs β (M := 4) 0 hΦ 1
      (fun j ↦ j + 1) (fun _ _ ↦ by omega) (fun _ ↦ 1) (fun _ ↦ 1) 0 (fun _ ↦ 0)
      continuous_const (fun _ _ _ ↦ rfl) (fun j _ ↦ -(j : ℝ)) (fun _ _ ↦ continuous_const)
      (fun _ ↦ Set.univ) (fun _ _ ↦ MeasurableSet.univ) (fun _ _ _ _ _ ↦ Iff.rfl) ?_
    intro j hj W _
    have hj0 : j = 0 := by omega
    subst hj0
    have hconst : (fun U : Link4D (cube4 4) → SU2Group ↦
          Real.exp (((0 : ℝ) * 1) * ballIncrement SU2Group s β 4 1 2 0
            (plaqCubeCellField s 0) U + (-(0 : ℕ) : ℝ))) =
        fun _ ↦ (1 : ℝ) + 0 * (0 : ℝ) := by
      funext U; simp
    rw [hconst, ballCondExpect_affine SU2Group hs β (r := 2) 0
      (show Continuous (fun _ : Link4D (cube4 4) → SU2Group ↦ (0 : ℝ)) from continuous_const)
      1 0 W]
    simp
  · obtain ⟨A_G, hAG, _⟩ :=
      spanningCutSet_hmgf_and_hoffB_of_bandRiccatiShells_above_coupling
        su2IsCompactConnectedSimpleLieGroup
    exact ⟨A_G, hAG⟩

end

end Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4DProbe
