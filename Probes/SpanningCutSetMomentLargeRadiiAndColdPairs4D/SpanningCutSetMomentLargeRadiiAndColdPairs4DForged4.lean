/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

/-!
# Forged control 4: `H1` at a LARGE radius

`spanningCutSet_mgf_small_radii` asks `2 * R ^ 4 ≤ c_R * C_ann₀ * log M_mgf`. Here the radius is
on the other side, `c_R * C_ann₀ * log M_mgf ≤ 2 * R ^ 4`, where the moment bound is the open
statement.
-/
set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged4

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

theorem forged4_moment_bound_free_at_a_large_radius
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) {C_ann₀ M_mgf : ℝ} (ε₀ : ℝ)
    (hC₀ : 0 < C_ann₀) (hM : 0 < M_mgf)
    (β : ℝ) (N : ℕ) [NeZero N] (R : ℕ)
    (hR_bad : F.c_R * C_ann₀ * Real.log M_mgf ≤ 2 * (R : ℝ) ^ 4) :
    ymExpect4D G F.wilsonPlaq β (cube4 N)
      (Set.indicator (spanningCutSetGoodEvent4D F ε₀ N R)
        (fun U ↦ Real.exp (((F.c_R * C_ann₀)⁻¹ * (R : ℝ) ^ 4) *
          |annulusCondCentred G F.wilsonPlaq β N R
            (plaqCubeCellField F.wilsonPlaq) 0 U|))) ≤ M_mgf :=
  spanningCutSet_mgf_small_radii F (C_ann₀ := C_ann₀) (M_mgf := M_mgf) ε₀ hC₀ hM β N R hR_bad

end

end Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged4
