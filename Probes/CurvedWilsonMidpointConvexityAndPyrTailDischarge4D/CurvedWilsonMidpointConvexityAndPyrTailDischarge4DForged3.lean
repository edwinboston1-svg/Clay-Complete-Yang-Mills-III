/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

/-!
# Forged Control 3 for `Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D`

Staked in `STAKE_WAVE9_CWMP.md`: relaxes the Bernstein pole condition
`t * ((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) < 1` to `≤ 2` in
`CWMP2a` (`dirichlet_ball_smallField_subgamma_mgf_unconditional`) and passes `ht_pole`
directly. Must fail with `errors=1, warnings=0, mvars=0`.
-/

set_option autoImplicit false

namespace Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged3

open Set MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.LieExpHaarJacobian4D Aperanton.AllSUNConvexCubeEvenBrascampLiebMGF4D
open Aperanton.ContinuumO4Restoration4D Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.RegionConditionalExpectation4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D
open Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4D

theorem forged3_dirichlet_ball_bernstein_with_relaxed_pole_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (r : ℕ) {c_0 : ℝ} (hc_0 : 0 < c_0) :
    ∃ β_0 : ℝ, 0 < β_0 ∧
      ∀ {M : ℕ} [NeZero M], 2 * (2 * r) + 2 < M →
      ∀ {β : ℝ} (W_ext : Link4D (cube4 M) → G),
        β_0 ≤ β →
        (∀ e : Link4D (cube4 M), ¬ ballLinkPred M (2 * r) 0 e →
          frobNorm ((carrierOnto L (W_ext e)).1.1 - 1) ≤ 2 * (c_0 / Real.sqrt β)) →
        ∀ (z₀ : Site4D (cube4 M)) {t : ℝ}, 0 ≤ t →
          t * ((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) ≤ 2 →
          (∫ u_in : Subtype (ballLinkPred M (2 * r) 0) → G,
              (ballForestExpCubeEvent L M (2 * r) 0 (c_0 / Real.sqrt β)).indicator
                (fun u_in ↦
                  wilsonBoltzmann4D L.carrier.wilsonPlaq β
                    (patchBallLinks M (2 * r) 0 u_in W_ext) *
                  Real.exp (t * ((1 - plaqCubeCellField L.carrier.wilsonPlaq z₀
                      (patchBallLinks M (2 * r) 0 u_in W_ext)) -
                    cubeBoltzmannExpect
                      (dynBallLinkCount M (2 * r) 0 *
                        lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                      (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                      (curvedBallCubeNegLogDensity L β M (2 * r) 0
                        (fun e ↦ carrierOnto L (W_ext e)))
                      (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                        (cubeVecToGroupField L M (2 * r) 0
                          (fun e ↦ carrierOnto L (W_ext e)) x))))) u_in
              ∂(ballLinkHaar G M (2 * r) 0)) /
            ballCondPartition G L.carrier.wilsonPlaq β M (2 * r) 0 W_ext ≤
          Real.exp (t ^ 2 *
            (((256 * ballForestPoincareConst (2 * r)) / ((L.repDim : ℝ) * β)) *
              cubeBoltzmannExpect
                (dynBallLinkCount M (2 * r) 0 *
                  lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
                (-(c_0 / Real.sqrt β)) (c_0 / Real.sqrt β)
                (curvedBallCubeNegLogDensity L β M (2 * r) 0
                  (fun e ↦ carrierOnto L (W_ext e)))
                (fun x ↦ 1 - plaqCubeCellField (matrixPlaq L) z₀
                  (cubeVecToGroupField L M (2 * r) 0
                    (fun e ↦ carrierOnto L (W_ext e)) x))) /
            (1 - t * ((256 * ballForestPoincareConst (2 * r)) /
              ((L.repDim : ℝ) * β)))) := by
  obtain ⟨β_0, hβ_0_pos, hcwmp2⟩ :=
    (dirichlet_ball_smallField_subgamma_mgf_unconditional L).2 r hc_0
  refine ⟨β_0, hβ_0_pos, ?_⟩
  intro M _ hM β W_ext hβ hW_ext z₀ t ht ht_pole
  have hup := (hcwmp2 (M := M) hM (β := β) W_ext hβ hW_ext).2.2.2.2.1
  exact hup z₀ (t := t) ht ht_pole

end Aperanton.CurvedWilsonMidpointConvexityAndPyrTailDischarge4DForged3
