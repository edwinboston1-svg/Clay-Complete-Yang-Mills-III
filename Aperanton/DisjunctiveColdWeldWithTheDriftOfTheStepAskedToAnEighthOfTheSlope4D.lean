/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AdjointRPAndPfaffianTwistDeletion4D
import Aperanton.FirstEntryOfTheBlockTowerIntoTheExitWindowFromADriftKnownToAnEighthOfTheSlope4D

/-!
# Cold boxes at unbounded couplings from the three routes, the drift asked to the first order

`disjunctive_route2_route4_q1_unboundedCold_weld` concludes that the boxes are cold at unbounded
couplings from one of three routes. Its first route is the block tower with the step witness
`ThreeZoneSmallFieldStepWitness` at one constant `C_rem` for every coupling, the field `hβ_drift`
to the order `1 / β²`.

* `disjunctive_unboundedCold_weld_of_eighthSlopeDrift`: the same conclusion from the same three
  routes, the first with a constant `C_rem ≤ (c₁ / 8) β²` of its own at every tower of coupling
  `β`, `c₁` the one-loop slope: the field `hβ_drift` asked to within `c₁ / 8`.

The first route is `faithful_threeZone_unboundedCold_of_eighthSlopeDrift_weld`; the other two are
handed to `disjunctive_route2_route4_q1_unboundedCold_weld`.
-/

set_option autoImplicit false

namespace Aperanton.DisjunctiveColdWeldEighthSlope

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.PlaquetteChessboard4D
open Aperanton.ContinuumRungBridge4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.AllTwentySimpleFamiliesComplete4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4
open Aperanton.CentreFluxSwapSplit4D
open Aperanton.CentreFluxBounds4D
open Aperanton.CentreFluxSU2Sectors4D
open Aperanton.SiteReflectionSchwarz4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CubicColdBoxCriterion4D
open Aperanton.CubicColdBoxEquivalence4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.UnboundedCold
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.FaithfulTwoLoopScheduleAndStaggeredSchur4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

open scoped Matrix.Norms.Frobenius
open Aperanton.AdjointRPAndPfaffianTwistDeletion4D
open Aperanton.FirstEntryIntoTheExitWindow

noncomputable section

/-- **Cold boxes at unbounded couplings from the three routes, the drift asked to the first
    order.** The hypothesis is the one of `disjunctive_route2_route4_q1_unboundedCold_weld` with
    its first route changed in one place: the step witness has, at every tower of coupling `β`
    above `β_uv_min`, a constant `C_rem ≤ (c₁ / 8) β²` of its own, `c₁` the one-loop slope. -/
theorem disjunctive_unboundedCold_weld_of_eighthSlopeDrift
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (hroute :
      (∃ (B_Φ C_rect κ B_banach m_gap γ₀ : ℝ)
         (ρ_r C_r1 ρ_p C_p1 C_p2 α_0 A_2 A_0 c_lf C_kp β_uv_min : ℝ),
        0 < κ ∧ 0 ≤ B_banach ∧ 0 < m_gap ∧ 0 < γ₀ ∧ 0 < B_Φ ∧ 0 < C_rect ∧
        0 ≤ ρ_r ∧ ρ_r < 1 ∧ 0 ≤ C_r1 ∧ 0 ≤ ρ_p ∧ ρ_p < 1 ∧ 0 ≤ C_p1 ∧ 0 ≤ C_p2 ∧
        0 < α_0 ∧ 0 ≤ A_2 ∧ 0 ≤ A_0 ∧ 0 < c_lf ∧ 0 ≤ C_kp ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ → 4 ≤ (κ / 2) * (M₀ : ℝ) →
          ∀ {K : ℕ} {β_top B_poly η_w η_l1 : ℝ}
            (W : CutoffBanachPolymerTower G_sc d_sc F_sc B_Φ B_poly 0 β_top C_rect
              η_w η_l1 M₀ (K + 1)),
            β_uv_min < W.β_eff →
            ∃ C_rem : ℝ, C_rem ≤ (1 / 8 : ℝ) * faithfulOneLoopSlope F_sc * W.β_eff ^ 2 ∧
              Nonempty (ThreeZoneSmallFieldStepWitness G_sc F_sc M₀ K B_Φ B_poly 0 β_top C_rect
                η_w η_l1 κ B_banach ρ_r C_r1 ρ_p C_p1 C_p2 C_rem α_0 A_2 A_0 c_lf C_kp W)) ∧
        (∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
          ∀ {B_poly β_lo β_hi η_w η_l1 : ℝ}
            (T : CutoffBanachPolymerExitTheory G_sc d_sc F_sc B_Φ B_poly M₀),
            InCutoffBanachPolymerTube G_sc F_sc B_Φ B_poly β_lo β_hi C_rect η_w η_l1 T →
            (let B_h := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun U' ↦ localPatchAction4D T.Φ_loc U' +
                ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U'))
            ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F_sc.wilsonPlaq T.δ_cut U) *
              B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀)) ≤
              (1 / 10240 : ℝ) * ∫ U, B_h U ∂(linkHaar4D G_sc (boxHalf4D M₀))) ∧
            (let B_f := dressedBoltzmann4D F_sc.wilsonPlaq T.β_eff T.c_rect
              (fun V' ↦ localPatchAction4D T.Φ_loc V' +
                ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V'))
            ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F_sc.wilsonPlaq T.δ_cut V) *
              B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)) ≤
              (2 * (1 / 10240 : ℝ)) * ∫ V, B_f V ∂(linkHaar4D G_sc (boxFull4D M₀)))) ∧
        (∀ β_min : ℝ, 2 * faithfulOneLoopSlope F_sc ≤ β_min →
          ∃ β_sc₀ : ℝ, β_min ≤ β_sc₀ ∧
            ∀ (M₀ : ℕ) [NeZero M₀], 48 ≤ M₀ →
              ∀ {β_eff c_rect : ℝ},
                faithfulTwoLoopTargetCenter F_sc β_sc₀ -
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc ≤ β_eff →
                β_eff ≤
                  faithfulTwoLoopTargetCenter F_sc β_sc₀ +
                    (1 / 2 : ℝ) * faithfulOneLoopSlope F_sc →
                |c_rect| ≤ C_rect →
                ∀ {Φ : (PatchLinkIdx 6 → G_sc) → ℝ},
                  Continuous Φ → IsPatchGaugeInvariant Φ → (∀ p, |Φ p| ≤ B_Φ) →
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f) ∧
                  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
                    ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
                      Measure.Obs f Kf → IsGaugeInvariantObs f →
                      γ₀ * gibbsVar (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f ≤
                        heatBathDirichlet (probHaar G_sc)
                          (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀
                            F_sc.wilsonPlaq β_eff c_rect Φ τ u) f))) ∨
      (∃ (β_seq : ℕ → ℝ) (n_seq : ℕ → ℕ) (z₁ z₂ : G_sc) (C_q : ℝ)
         (hn_pos : ∀ k, 0 < n_seq k),
        Tendsto β_seq atTop atTop ∧
        z₁ ∈ Subgroup.center G_sc ∧ z₂ ∈ Subgroup.center G_sc ∧
        0 ≤ C_q ∧
        (∀ k : ℕ,
          let M := 2 * n_seq k
          letI : NeZero M := ⟨by have := hn_pos k; omega⟩
          let N : Fin 4 → ℕ := fun _ ↦ M
          letI : ∀ μ, NeZero (N μ) := fun _ ↦ inferInstanceAs (NeZero M)
          C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ z₂) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N) ≤ 1 / 80 ∧
          swapDefect4D G_sc F_sc.wilsonPlaq (β_seq k) M ≤
            C_q * (1 - twPartition G_sc F_sc.wilsonPlaq (β_seq k) N (twoPlaneTwist4D z₁ 1) /
              wilsonPartition4D G_sc F_sc.wilsonPlaq (β_seq k) N))) ∨
      Nonempty (Route4AdiabaticTwistedGapWitness G_sc F_sc)) :
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    rcases hroute with hR2 | hrest
    · rcases hR2 with ⟨B_Φ, C_rect, κ, B_banach, m_gap, γ₀,
        ρ_r, C_r1, ρ_p, C_p1, C_p2, α_0, A_2, A_0, c_lf, C_kp, β_uv_min,
        hκ, hBb, hmg, hγ0, hBΦ, hCr, hρr0, hρr1, hCr1, hρp0, hρp1, hCp1, hCp2,
        hα, hA2, hA0, hclf, hCkp, hstep, hrem, hpoinc⟩
      obtain ⟨_, _, _, _, _, _, hs, _⟩ :=
        faithful_threeZone_unboundedCold_of_eighthSlopeDrift_weld G_sc F_sc
          hκ hBb hmg hγ0 hBΦ hCr hρr0 hρr1 hCr1 hρp0 hρp1 hCp1 hCp2 hα hA2 hA0 hclf hCkp
          hstep hrem hpoinc
      exact hs
    · exact (disjunctive_route2_route4_q1_unboundedCold_weld G_sc F_sc (Or.inr hrest)).2.1
  exact ⟨hunb_swap, (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap⟩

end

end Aperanton.DisjunctiveColdWeldEighthSlope
