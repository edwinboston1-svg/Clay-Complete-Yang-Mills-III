/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4D

/-!
# Forged control 3: the single-shell bound of `H5` with the tail bound REVERSED

`sun_single_shell_mgf_of_cubeChartIdentity` asks the Wilson probability of the complement of the
small-field set to be at most `ε_lf`. Here it is at least `ε_lf`: a bent hypothesis on
`wilsonProb4D`.
-/
set_option autoImplicit false

namespace Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged3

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

theorem forged3_single_shell_bound_from_a_reversed_tail
    (D : ℕ) {r_sf κ L_lip : ℝ} (hr_sf : 0 < r_sf) (hκ : 0 < κ)
    {W f : (Fin D → ℝ) → ℝ} (hW_cont : Continuous W) (hf_cont : Continuous f)
    (hW_sc : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      W (fun i ↦ (x i + y i) / 2) ≤
        (W x + W y) / 2 - (κ / 8) * ∑ i : Fin D, (x i - y i) ^ 2)
    (hf_lip : ∀ x y : Fin D → ℝ,
      (∀ i, x i ∈ Set.Icc (-r_sf) r_sf) → (∀ i, y i ∈ Set.Icc (-r_sf) r_sf) →
      |f x - f y| ≤ L_lip * Real.sqrt (∑ i : Fin D, (x i - y i) ^ 2))
    (N : ℕ) (hN : 2 ≤ N) (M : ℕ) [NeZero M] (β : ℝ)
    (K_sf : Set (Link4D (cube4 M) → SUNGroup N)) (hK_meas : MeasurableSet K_sf)
    {F : (Link4D (cube4 M) → SUNGroup N) → ℝ} (hF_cont : Continuous F)
    {B_F ε_lf : ℝ} (hBF_nn : 0 ≤ B_F) (hF_bd : ∀ U, |F U| ≤ B_F)
    (hμK_bd : |cubeBoltzmannExpect D (-r_sf) r_sf W f| ≤ B_F)
    (hlf_bad : ε_lf ≤ wilsonProb4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M) K_sfᶜ)
    (hmean : ymExpect4D (SUNGroup N)
      (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
      (K_sf.indicator (fun U ↦ F U - cubeBoltzmannExpect D (-r_sf) r_sf W f)) = 0)
    (hchart : CubeChartMGFIdentityHyp N hN M β D r_sf W f K_sf F) (t : ℝ) :
    ymExpect4D (SUNGroup N)
        (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M)
        (fun U ↦ Real.exp (t * (F U -
          ymExpect4D (SUNGroup N)
            (sunIsCompactConnectedSimpleLieGroup N hN).carrier.wilsonPlaq β (cube4 M) F))) ≤
      Real.exp (2 * B_F * ε_lf * |t| + L_lip ^ 2 * t ^ 2 / κ) +
        ε_lf * Real.exp (2 * B_F * |t|) :=
  sun_single_shell_mgf_of_cubeChartIdentity D (r_sf := r_sf) (κ := κ) (L_lip := L_lip) hr_sf hκ
    (W := W) (f := f) hW_cont hf_cont hW_sc hf_lip N hN M β K_sf hK_meas (F := F) hF_cont
    (B_F := B_F) (ε_lf := ε_lf) hBF_nn hF_bd hμK_bd hlf_bad hmean hchart t

end

end Aperanton.SpanningCutSetMomentLargeRadiiAndColdPairs4DForged3
