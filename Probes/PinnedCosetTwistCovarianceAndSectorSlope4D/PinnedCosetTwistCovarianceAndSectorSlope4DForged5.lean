import Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

set_option autoImplicit false

namespace Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DForged5

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.ColdBoxSectorMeans4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.UnboundedCold
open Aperanton.Klitys Aperanton.DefectSlopeLocalShift4D
open Aperanton.CouplingWeightedUR6bAndColoredSlabContraction4D
open Aperanton.KovacsTomboulisCosetTwistIdentity4D
open Aperanton.MidpointLocalShiftUnwrapping4D
open Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4D

-- Forged 5 (written 2026-12-02): the open HYPOTHESIS `hneut` of the (UNB) bridge `PCTC4c` is bent
-- and handed to the module's own row. The row asks the difference of the neutral-sector means of
-- the site plaquette sum between the half box and the full box at most
-- `C_neut β * (k + 1) / (16 * L ^ 4)`; here it is asked only at most
-- `C_neut β * (k + 1) / (16 * L ^ 3)`: one power of the side less. Every other hypothesis is as
-- the row asks it. The unbent copy is `unbent_forged5` of the second positive text.
theorem forged_unb_from_neutral_shift_one_power_short
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L₀ : IsCompactConnectedSimpleLieGroup G)
    (C : Subgroup G) [Fintype C]
    {A : Type} [AddCommGroup A] [Fintype A]
    {τ : A → Fin 4 → G} (hτ0 : τ 0 = 1) (hτc : ∀ a ν, τ a ν ∈ Subgroup.center G)
    {M₀ : ℕ} (hM₀ : 0 < M₀)
    {C_neut C_vort : ℝ → ℝ} (hCn_cont : Continuous C_neut) (hCv_cont : Continuous C_vort)
    (hneut_bent : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      sectorMean G L₀.carrier.wilsonPlaq β (boxHalf4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) -
        sectorMean G L₀.carrier.wilsonPlaq β (boxFull4D L) τ (0 : AddChar A ℂ)
          (sitePlaqSum G L₀.carrier.wilsonPlaq 0) ≤
        C_neut β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 3))
    (hvort_half : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxHalf4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxHalf4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4))
    (hvort_full : ∀ (k L : ℕ) [NeZero L] (β : ℝ),
      L = 2 ^ k * (2 * M₀) →
      lastColdOf G L₀ L ≤ β →
      swapDefect4D G L₀.carrier.wilsonPlaq β L ≤ 1 / 75 →
      ∀ a : A, ∃ (χ : (Link4D (boxFull4D L) → G) → ℝ) (η : ℝ),
        Continuous χ ∧ (∀ U, 0 ≤ χ U) ∧ (∀ U, χ U ≤ 1) ∧ 0 ≤ η ∧
        (∀ U, χ U * (1 - η) ≤ χ U * pinnedCosetTwistRatio G C (sitePlaqLinks4D 0)
          L₀.carrier.wilsonPlaq β (timeTwist 0 (τ a)) U) ∧
        η + ymExpect4D G L₀.carrier.wilsonPlaq β (boxFull4D L) (fun U ↦ 1 - χ U) ≤
          C_vort β * ((k : ℝ) + 1) / (16 * (L : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L₀.carrier.wilsonPlaq) :=
  @unboundedCold_of_neutralShift_and_oneSided_pinnedCoset G
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    L₀ C inferInstance A inferInstance inferInstance τ hτ0 hτc M₀ hM₀
    C_neut C_vort hCn_cont hCv_cont hneut_bent hvort_half hvort_full

end Aperanton.PinnedCosetTwistCovarianceAndSectorSlope4DForged5
