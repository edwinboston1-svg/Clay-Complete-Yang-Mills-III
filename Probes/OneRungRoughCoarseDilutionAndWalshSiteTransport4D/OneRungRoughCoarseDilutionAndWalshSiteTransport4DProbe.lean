/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D

/-!
# Consumer Probe for `OneRungRoughCoarseDilutionAndWalshSiteTransport4D`

Instantiates Task A5's `SU(2)` quarter-angle bed, `canonicalFineField` single-block and `1`-collar
dilution, one-rung rough-coarse dilution, multi-rung geometric threshold entry, single-level and
two-level Walsh sign-character ceilings, Abel-summed `O(1 / β_j)` cancellation, aligned-origin
coherent accumulation, and general-site pyramid MGF transport on `SU2Group`, and prints the kernel
footprint of every exported declaration.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.SUNCompactSimpleLieGroup4D Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.BallConditionalJensenAndAllOrderMoments4D
open Aperanton.AnnulusMeanWeightedExponentialMomentInnerRadius4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.BallConditionalMeanOntoLadderPyramidByBoxTransport4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.RegionBlockShellFlatReindexAndUVWindowOnlyClayWeld4D
open Aperanton.FaithfulRescaledCubeField4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungReferencePickupCoarseGaugeInvarianceAndLocality4D
open Aperanton.OneRungRefPickupCoarseChartLipschitzAndPyramidIteration4D
open Aperanton.TouchSplitBufferedChartEquipartitionAndBottleneckBumpMGF4D
open Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransport4D

namespace Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe

noncomputable section

/-- Concrete `SU(2)` quarter-angle four-square dilution bed (`4 - 2 * Real.sqrt 2 < 118 / 100`). -/
theorem probe_su2_quarterAngle_bed :
    ∃ q : SU2Group,
      q ^ (4 : ℕ) = su2NegOne ∧
      4 * (((2 : ℝ) - su2GaugeCarrier.wilsonPlaq q) / 2) <
        ((2 : ℝ) - su2GaugeCarrier.wilsonPlaq su2NegOne) / 2 := by
  obtain ⟨q, hq4, _, _, _, hlt⟩ := su2_minusOne_quarterAngle_fourSquares_deficit_lt_two
  exact ⟨q, hq4, hlt⟩

/-- Concrete `SU(2)` instantiation of `canonicalFineField_plaqTouchesBlock_deficitSum_le` on
    `2^4 -> 4^4`. -/
theorem probe_su2_canonicalFineField_dilution
    (Vc : Link4D (fun _ ↦ 2) → SU2Group) :
    blockFineDeficitSum su2IsCompactConnectedSimpleLieGroup (Nf := fun _ ↦ 4)
        (0 : Site4D (fun _ ↦ 2)) (canonicalFineField (fun _ ↦ rfl) Vc) =
      4 * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        ((su2IsCompactConnectedSimpleLieGroup.repDim : ℝ) -
          charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep
            (plaquetteHolonomy4D Vc (0, pq))) :=
  (canonicalFineField_plaqTouchesBlock_deficitSum_le
    su2IsCompactConnectedSimpleLieGroup (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4)
    (fun _ ↦ rfl) 0 Vc).1

/-- Concrete `SU(2)` instantiation of `oneRung_roughCoarse_dilution` (`5 < 16` and `14 < 16`). -/
theorem probe_su2_oneRung_roughCoarse_dilution :
    ∃ C_th : ℝ, 0 < C_th ∧
      ∀ (Vc : Link4D (fun _ ↦ 2) → SU2Group),
        oneRungRefPickup SU2Group (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
            (charPlaq SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.rep) (1 / 2) 2
            ({0} : Finset (Site4D (fun _ ↦ 2)))
            (blockFineDeficitSum su2IsCompactConnectedSimpleLieGroup
              (Nf := fun _ ↦ 4) (0 : Site4D (fun _ ↦ 2))) Vc ≤
          5 * coarseCollar1DeficitSum su2IsCompactConnectedSimpleLieGroup
              (0 : Site4D (fun _ ↦ 2)) Vc +
            C_th * (1 + Real.log 2) / 2 := by
  obtain ⟨C_th, hC, hdil⟩ := oneRung_roughCoarse_dilution su2IsCompactConnectedSimpleLieGroup
  refine ⟨C_th, hC, fun Vc ↦ ?_⟩
  exact (hdil (Nc := fun _ ↦ 2) (Nf := fun _ ↦ 4) (fun _ ↦ rfl)
    (by norm_num) (by norm_num) (by norm_num) (0 : Site4D (fun _ ↦ 2)) Vc).1

/-- Concrete instantiation of `multiRung_roughCoarse_dilution_to_threshold`. -/
theorem probe_multiRung_threshold_entry :
    ∃ m₀ : ℕ, ∀ (T : ℕ → ℝ),
      T 0 ≤ 12 →
      (∀ j : ℕ, T (j + 1) ≤ (7 / 8 : ℝ) * T j + (1 / 100 : ℝ) / 16) →
      ∀ k : ℕ, m₀ ≤ k → T k ≤ 1 / 100 :=
  multiRung_roughCoarse_dilution_to_threshold (by norm_num) (by norm_num)

/-- Concrete instantiation of Walsh single-level, Abel-summed, aligned-zero, and two-level
    character bounds. -/
theorem probe_walsh_character_bounds (n : ℕ) :
    |∑ j ∈ Finset.range n, blockSignChar ({0, 2} : Finset (Fin 4)) (fun μ ↦ walshBit μ j)| ≤ 8 ∧
    |∑ j ∈ Finset.range (n + 1),
      blockSignChar ({0} : Finset (Fin 4)) (fun μ ↦ walshBit μ j) * (3 / ((n + 2 - j : ℕ) : ℝ))| ≤
      16 * |3| / ((n + 2 - (n + 1 - 1) : ℕ) : ℝ) ∧
    (∑ _j ∈ Finset.range n, blockSignChar ({0} : Finset (Fin 4)) (fun _ ↦ false)) = (n : ℝ) ∧
    |∑ j ∈ Finset.range n,
      blockSignChar ({0} : Finset (Fin 4)) (fun μ ↦ twoLevelWalshBit μ j) *
        blockSignChar ({3} : Finset (Fin 4)) (fun μ ↦ twoLevelWalshBit μ (j + 1))| ≤ 8192 := by
  refine ⟨walshBit_signChar_sum_le_eight _ (by simp) n, ?_,
    alignedZeroSite_signChar_sum_eq _ n,
    twoLevelPairSignChar_sum_le _ _ (Or.inl (by simp)) n⟩
  refine abel_summation_walsh_invBeta_le ({0} : Finset (Fin 4)) (by simp) 3 (Nat.le_add_left 1 n)
    (fun j ↦ ((n + 2 - j : ℕ) : ℝ)) ?_ ?_
  · have hpos : 0 < n + 2 - (n + 1 - 1) := by omega
    exact Nat.cast_pos.mpr hpos
  · intro j hj
    have hle : n + 2 - (j + 1) ≤ n + 2 - j := by omega
    exact_mod_cast hle

/-- Concrete `SU(2)` instantiation of `anySite_multiRung_pyramid_origin_annulusCondCentred_mgf`
    at `walshSite 4 1` (`r = 0`, `M = 4`, `M' = 8`). -/
theorem probe_su2_walshSite_zero_telescope_mgf :
    let h8 : scaleBox4D 1 (cube4 4) = cube4 8 := by
      funext _μ; simp [scaleBox4D, cube4]
    let ψ : Site4D (cube4 8) → (Link4D (cube4 8) → SU2Group) → ℝ :=
      fun z U ↦ plaqCubeCellField su2GaugeCarrier.wilsonPlaq z U
    let μ_mean := fieldMean su2GaugeCarrier.wilsonPlaq 0 (cube4 8) ψ
    (∀ p : (Link4D (cube4 4) → SU2Group) × (TrajLink4D (cube4 4) 1 → SU2Group),
      pyrCondExpect SU2Group su2GaugeCarrier.wilsonPlaq (fun _ ↦ (1 : ℝ)) 0 4 1 1
          (coarseProjSite 1 (walshSite 4 1))
          (fun U ↦ ψ (castSite h8 (walshSite 4 1)) (castCfg h8 U)) p.1 p.2 - μ_mean =
        ∑ _j ∈ Finset.range 1, (fun _ ↦ (0 : ℝ)) p) →
    ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8)
        ((softGoodExteriorEvent SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0
          (fun _ ↦ (1 : ℝ))
          (1 / (((1 * 1)⁻¹ * ((4 : ℕ) : ℝ) ^ 4) * 2 + 1))).indicator
          (fun U ↦ Real.exp (((1 * 1)⁻¹ * ((4 : ℕ) : ℝ) ^ 4) *
            |annulusCondCentred SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 ψ 0 U|))) ≤
      Real.exp 1 * (2 * Real.exp 0 + 1) := by
  intro h8 ψ μ_mean htel
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := su2GaugeCarrier.continuous_wilsonPlaq
  have hB : ∀ U : Link4D (cube4 8) → SU2Group,
      |ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0 (ψ 0) U - μ_mean| ≤ 2 := by
    intro U
    have hcell : ∀ (x : Site4D (cube4 8)) (W : Link4D (cube4 8) → SU2Group), |ψ x W| ≤ 1 := by
      intro x W
      refine abs_plaqCubeCellField_le su2GaugeCarrier.wilsonPlaq (fun u ↦ ?_) ?_ x W
      · change |charPlaq SU2Group su2GaugeCarrier.rep u| ≤ charPlaq SU2Group su2GaugeCarrier.rep 1
        rw [charPlaq_one_dim su2GaugeCarrier.rep]
        exact abs_charPlaq_le_dim SU2Group su2GaugeCarrier.rep u
      · change 0 < charPlaq SU2Group su2GaugeCarrier.rep 1
        rw [charPlaq_one_dim su2GaugeCarrier.rep]
        norm_num
    have h1 : |ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0 (ψ 0) U| ≤ 1 := by
      refine (abs_ballCondExpect_le_ballCondExpect_abs SU2Group hs 0 0
        (continuous_plaqCubeCellField hs 0) U).trans ?_
      have hm := ballCondExpect_mono SU2Group hs 0 (r := 4) 0
        (continuous_plaqCubeCellField hs 0).abs
        (continuous_const : Continuous fun _ : Link4D (cube4 8) → SU2Group ↦ (1 : ℝ))
        (fun W ↦ hcell 0 W) U
      have hc1 : ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0
          (fun _ ↦ (1 : ℝ)) U = 1 := by
        simpa using ballCondExpect_affine SU2Group hs 0 (r := 4) 0
          (continuous_const : Continuous fun _ : Link4D (cube4 8) → SU2Group ↦ (0 : ℝ)) 1 0 U
      exact hm.trans_eq hc1
    have h2 : |μ_mean| ≤ 1 := by
      dsimp only [μ_mean]
      unfold fieldMean ymExpect4D
      have hZ := wilsonPartition4D_pos SU2Group hs 0 (cube4 8)
      have hW := continuous_wilsonBoltzmann4D SU2Group (N := cube4 8) hs 0
      rw [abs_div, abs_of_pos hZ, div_le_one hZ]
      calc |∫ W, wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq 0 W * ψ 0 W
              ∂(linkHaar4D SU2Group (cube4 8))|
          ≤ ∫ W, |wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq 0 W * ψ 0 W|
              ∂(linkHaar4D SU2Group (cube4 8)) := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun W : Link4D (cube4 8) → SU2Group ↦
                wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq 0 W * ψ 0 W)
        _ ≤ ∫ W, wilsonBoltzmann4D su2GaugeCarrier.wilsonPlaq 0 W
              ∂(linkHaar4D SU2Group (cube4 8)) := by
            refine integral_mono
              (((hW.mul (continuous_plaqCubeCellField hs 0)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun W ↦ ?_
            rw [abs_mul, abs_of_pos (wilsonBoltzmann4D_pos su2GaugeCarrier.wilsonPlaq 0 W)]
            exact mul_le_of_le_one_right
              (wilsonBoltzmann4D_pos su2GaugeCarrier.wilsonPlaq 0 W).le (hcell 0 W)
        _ = wilsonPartition4D SU2Group su2GaugeCarrier.wilsonPlaq 0 (cube4 8) := rfl
    have hab : |ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0 (ψ 0) U - μ_mean| ≤
        |ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0 (ψ 0) U| + |μ_mean| := by
      simpa [sub_eq_add_neg] using
        abs_add_le (ballCondExpect SU2Group su2GaugeCarrier.wilsonPlaq 0 8 4 0 (ψ 0) U) (-μ_mean)
    linarith
  have hout := (anySite_multiRung_pyramid_origin_annulusCondCentred_mgf
    SU2Group hs (fun _ ↦ (1 : ℝ)) 0 (M_base := 1) (M := 4) (r := 0) (R' := 1) (M' := 8) (R := 4)
    h8 (by decide) (by decide) (by decide) (by decide) (walshSite 4 1)
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun x u U ↦ plaqCubeCellField_shift su2GaugeCarrier.wilsonPlaq x u U)
    (c_R := 1) (C_ann₀ := 1) (B := 2) (C_step := 0) (ρ_pad := 0)
    zero_lt_one zero_lt_one le_rfl le_rfl (by norm_num) hB
    (χ := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ True) (fun _ _ hq ↦ hq)
    (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ continuous_const) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) htel
    (fun j _ V ω ↦ by
      simp only [mul_zero, zero_mul, Real.exp_zero]
      exact le_of_eq (trajCondExpect_const SU2Group hs (fun _ ↦ (1 : ℝ)) 0 (cube4 4) 1
        (fun _ ↦ True) V ω 1))
    (fun j _ V ω ↦ by
      simp only [mul_zero, zero_mul, Real.exp_zero]
      exact le_of_eq (trajCondExpect_const SU2Group hs (fun _ ↦ (1 : ℝ)) 0 (cube4 4) 1
        (fun _ ↦ True) V ω 1))).1
  simpa only [zero_mul, zero_div] using hout

end

end Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe

#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_su2_quarterAngle_bed
#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_su2_canonicalFineField_dilution
#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_su2_oneRung_roughCoarse_dilution
#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_multiRung_threshold_entry
#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_walsh_character_bounds
#print axioms Aperanton.OneRungRoughCoarseDilutionAndWalshSiteTransportProbe.probe_su2_walshSite_zero_telescope_mgf
