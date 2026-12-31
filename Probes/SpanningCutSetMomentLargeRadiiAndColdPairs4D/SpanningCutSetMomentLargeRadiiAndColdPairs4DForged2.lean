/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

/-!
# Forged control 2: `H4` along a schedule whose boxes are eventually HOT

`spanningCutSet_hmgf_of_coldPairs` asks the boxes of the schedule at the dyadic sides to be
eventually cold at `1 / 80`. Here they are eventually hot: a bent hypothesis on `swapDefect4D`.
-/
set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged2

open Filter Topology MeasureTheory Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.UVShortDistanceAFAndAnnulus4D
open Aperanton.All20FamiliesSpanningCutSetAndHlfFreeHoffB4D
open Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

noncomputable section

theorem forged2_hmgf_along_a_hot_schedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {η C_ann₀ M_mgf ε₀ δ_uv ℓ_conf : ℝ}
    (hℓ : 0 < ℓ_conf) (hδ : δ_uv ≤ 16 * η * ℓ_conf)
    (hpairs : ColdPairSpanningCutSetMGFHyp F η C_ann₀ M_mgf ε₀)
    {M₁ : ℕ} [NeZero M₁] (K : ℕ → ℕ) (β_sc : ℕ → ℝ)
    (hcold_bad : ∀ᶠ m : ℕ in atTop,
      1 / 80 ≤ swapDefect4D G F.wilsonPlaq (β_sc m) (dyadicConfBase M₁ m)) :
    ∀ᶠ m : ℕ in atTop, ∀ R : ℕ,
      1 ≤ R → (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
        (Set.indicator (spanningCutSetGoodEvent4D F ε₀ (twoLoopTorusSide M₁ K m) R)
          (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
            |annulusCondCentred G F.wilsonPlaq (β_sc m) (twoLoopTorusSide M₁ K m) R
              (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  spanningCutSet_hmgf_of_coldPairs F (η := η) (C_ann₀ := C_ann₀) (M_mgf := M_mgf) (ε₀ := ε₀)
    (δ_uv := δ_uv) (ℓ_conf := ℓ_conf) hℓ hδ hpairs K β_sc hcold_bad

end

end Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged2
