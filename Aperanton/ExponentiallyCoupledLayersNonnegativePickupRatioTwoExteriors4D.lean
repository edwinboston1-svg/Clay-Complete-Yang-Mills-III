/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-!
# The ratio of the means of a nonnegative pickup at two exteriors for exponentially coupled layers

Namespace `Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed.

## What it binds

The flat box `[a, b]^(flatDim D M)` of layers `0, …, M`, a potential `W` on it with the modulus
`κ` of midpoint convexity (`MidConvexOn`) and couplings of the layers that decay like `γ` to the
distance (`ExpLayerCrossLipOn D a b ℓ₀ γ M W`), a function `h` whose change under a move of the
layer `k` is at most `Λ₀ γ^k` times the move (`ExpLayerForceLipOn D a b Λ₀ γ M h`), the mean
`boxProbExpect`, the free energy `boxFreeEnergy`, the marginal potential of the inner layers
`outerBlockMarginalNegLog D a b m r W` and the macro step `expLayerMacroStep (ℓ₀ / κ) γ` of root
925.

## What it proves

Write `N := expLayerMacroStep (ℓ₀ / κ) γ` and let `m + 1 = k N` with `1 ≤ k`: the outer block of
the layers `0, …, m` is `k` macro steps wide; the inner block is the layers `m + 1, …, m + 1 + r`.

1. `expLayerForce_condMean_halving_iter`: THE CONDITIONAL MEAN OF A FORCE GIVEN THE INNER BLOCK.
   For a continuous `W` with the modulus `κ` and the couplings `(ℓ₀, γ)` and a continuous `h`
   with the force constants `(Λ₀, γ)`: the mean of `h` over the outer block at a fixed inner
   block `y`, as a function of `y`, has the force constants `(Λ₀ (1/2)^k, γ)` on the inner
   layers.
2. `blockRatioOsc D a b Λ₀ γ k m r`: the number
   `Λ₀ (1/2)^k / sqrt (1 - γ^2) * (sqrt (flatDim (fun q ↦ D (m + 1 + q)) r) * (b - a))`.
3. `outerBlockMarginal_nonneg_ratio_two_exteriors`: THE RATIO. For two continuous potentials
   `W₀`, `W₁` with the modulus `κ` and the couplings `(ℓ₀, γ)` whose difference has the force
   constants `(Λ₀, γ)`, and every continuous function `F` of the inner block that is
   nonnegative on the box: the mean of `F` under the marginal potential of `W₁` is at most
   `exp (2 blockRatioOsc)` times its mean under the marginal potential of `W₀`.
4. `expCoupledFlatBox_twoExteriors_nonnegPickup_ratio`: THE RATIO FOR A PICKUP AT THE HEAD. For
   a continuous `Gp` of the last layer, nonnegative on the box: the mean of
   `Gp (flatHead D (m + 1 + r) z)` under `W₁` is at most `exp (2 blockRatioOsc)` times its mean
   under `W₀`.

## The row

Root 925 (`expCoupledFlatBox_twoExteriors_lipschitzPickup_fading`) bounds the DIFFERENCE of the
means of a Lipschitz pickup at two exteriors, by the Lipschitz constant of the pickup. Root 884
(`boxProbExpect_flatLayered_nonneg_pickup_ratio_two_exteriors`) bounds the RATIO of the means of
a nonnegative pickup, for layers of which only neighbours are coupled. The weight of a block
level couples the shells of an annulus at every distance, with an exponential decay, and the
functions that the levels of a ladder pair with the cell field are blocks of arbitrary bounded
functions of the outside: nonnegative after a split into two parts, with no Lipschitz constant.
The bound of such a pairing by the mean of the absolute value of the function (root 2511) asks
the ratio. No statement of the library held the ratio for couplings at every distance. Here it
is proved with the halving step of root 925: its induction over the macro steps is statement 1
(in root 925 it stands inside the proof of the fading theorem, for the path of two potentials),
and the ratio follows from the sandwich of the free energies along a subdivided path, whose
remainder is a telescoping sum divided by the number of the steps.

## The constants at the values the hypotheses force

`blockRatioOsc` is `Λ₀ (1/2)^k` times `sqrt (dimension of the inner block) (b - a)` over
`sqrt (1 - γ^2)`: it halves with every macro step between the exterior and the inner block, and
the macro step `N` depends on `ℓ₀ / κ` and `γ` alone. For a chart of side `b - a = 2 r_sf` and
an inner block of `d` coordinates the exponent is `4 Λ₀ (1/2)^k sqrt d r_sf / sqrt (1 - γ^2)`:
below one as soon as `2^k` exceeds `4 Λ₀ sqrt d r_sf / sqrt (1 - γ^2)`, a number of macro steps
of the order of the logarithm of the force constant `Λ₀`.

## The controls

With `Λ₀ = 0` the two potentials differ by a constant, `blockRatioOsc = 0` and statement 3 says
that the two means are equal in the two directions. Statement 1 at `k = 1` is
`macroBlock_expLayerForce_halving` of root 925.

## The field it works towards

The clause of the screens of the class of a level (the two-sided ratio of the one-step means of
a nonnegative function at two exteriors, for the weight of every level), which the bound of the
pairings of the cell field with the functions of the outside reads level by level (root 2511);
for the first clause of `CoverAnnulusOrdersLayer2AHyp` (root 2371), the second premise of the
end theorems in the form of root 2374. The flat form of the weight of a level in a chart (its
modulus, its couplings, the force constants of a change of the exterior) is a hypothesis here.

## The names it supplies

`expLayerForce_condMean_halving_iter`; `blockRatioOsc`;
`outerBlockMarginal_nonneg_ratio_two_exteriors`;
`expCoupledFlatBox_twoExteriors_nonnegPickup_ratio`.

## The domain of the statements

Every sequence of dimensions `D`, every box `a < b`, every `κ > 0`, `ℓ₀ ≥ 0`, `Λ₀ ≥ 0`,
`0 ≤ γ < 1`, every `k ≥ 1` and every `r`.
-/

set_option autoImplicit false

namespace Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D

noncomputable section

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SharpNonTreeCombesThomas4D
open Aperanton.LadderStepMidpointCoerciveEffectiveWeight4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.SchurMarginalStrongMidpointConvexityAndCoarseBlockSubGaussian4D
open Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.LocalLipschitzL2PoincareOnBox4D
open Aperanton.ConditionalMeanLocalSlopeOnBox4D
open Aperanton.IntegratedLayerCouplingContractionAndExteriorFading4D
open Aperanton.LayerSchurModulusAndExteriorFadingRate4D
open Aperanton.BoxIterIntegralProductMeasureBridge4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.NestedBoxTowerAndOneStepVarianceContraction4D
open Aperanton.LayerChainConditionalMeanVarianceDecay4D
open Aperanton.LayerChainConditionalMeanGlobalSlope4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D
open Aperanton.FlatBoxJointConvexityLayerChainAndTwoExteriorPickup4D
open Aperanton.GaugeFormSchurComplementAndTrilinearCochainBlockStep4D
open Aperanton.MultiscaleSchurFormRecursionAndCurvedTrilinearStageStep4D
open Aperanton.InhomogeneousPlaquetteDialBlockSchurAndSixteenthTiltShare4D
open Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

open private continuous_param_boxProbExpect_eclf continuous_precomp_equiv_eclf
  continuous_precomp_finCast_eclf expLayerCross_cast_eclf expLayerCross_convexCombo_eclf
  expLayerForce_cast_eclf expLayerForce_condExpect_cast_eclf expLayerMacroK expLayerMacroL
  expLayerUnifRatio midConvexOn_cast_eclf outerBlockMarginal_twoStep_eq_eclf
  continuous_outerBlockMarginal_eclf boxProbExpect_outerBlockMarginal_head_eq_eclf
  flatHead_mem_box_eclf from
  Aperanton.ExponentialCoupledLayerFadingAndInhomSchurIncrement4D

/-! ## Section 1. The conditional mean of a force given the inner block -/

/-- **(1) `expLayerForce_condMean_halving_iter`.** THE CONDITIONAL MEAN OF A FORCE GIVEN THE
    INNER BLOCK, AFTER `k` MACRO STEPS. For a continuous potential `W` on the layers `0, …, M`
    with the modulus `κ` and the couplings `(ℓ₀, γ)`, a continuous `h` with the force constants
    `(Λ₀, γ)`, and `m + 1 + r = M` with `m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ`, `1 ≤ k`: the
    mean of `h` over the outer layers `0, …, m` at a fixed inner block has the force constants
    `(Λ₀ (1/2)^k, γ)` on the inner layers. The induction over the macro steps of the proof of the
    fading theorem of root 925, for one potential. -/
theorem expLayerForce_condMean_halving_iter
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (M : ℕ)
    {W h : (Fin (flatDim D M) → ℝ) → ℝ} (hW : Continuous W) (hh_c : Continuous h)
    (hW_sc : MidConvexOn (flatDim D M) a b W κ)
    (hX : ExpLayerCrossLipOn D a b ℓ₀ γ M W)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ M h)
    {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ) (hmr : m + 1 + r = M)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ) :
    ExpLayerForceLipOn (fun p ↦ D (m + 1 + p)) a b (Λ₀ * (1 / 2 : ℝ) ^ k) γ r
      (fun y ↦ boxProbExpect (flatDim D m) a b
        (fun w ↦ W (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m r).symm (Fin.cast (congrArg (flatDim D) hmr.symm) idx))))
        (fun w ↦ h (fun idx ↦ Fin.append y w
          ((flatRangeSplitEquiv D m r).symm
            (Fin.cast (congrArg (flatDim D) hmr.symm) idx))))) := by
  let N_step := expLayerMacroStep (ℓ₀ / κ) γ
  have hN_pos : 0 < N_step := expLayerMacroStep_pos (ℓ₀ / κ) γ
  have h1m_pos : 0 < 1 - γ ^ 2 := by nlinarith
  have hmk' : m + 1 = k * N_step := hmk
  let W_s : ℝ → (Fin (flatDim D M) → ℝ) → ℝ := fun _ z ↦ W z
  have hWs_c : ∀ s : ℝ, Continuous (W_s s) := fun _ ↦ hW
  have hWs_sc : ∀ s ∈ Set.Icc (0 : ℝ) 1, MidConvexOn (flatDim D M) a b (W_s s) κ :=
    fun _ _ ↦ hW_sc
  have hWs_X : ∀ s ∈ Set.Icc (0 : ℝ) 1, ExpLayerCrossLipOn D a b ℓ₀ γ M (W_s s) :=
    fun _ _ ↦ hX
  let q_blk := M / N_step
  have hkN : k * N_step ≤ M := by omega
  have hkq : k ≤ q_blk := (Nat.le_div_iff_mul_le hN_pos).mpr hkN
  have hq_ge1 : 1 ≤ q_blk := hk1.trans hkq
  have hqM : q_blk * N_step ≤ M := Nat.div_mul_le_self M N_step
  let R_u := expLayerUnifRatio (ℓ₀ / κ) γ
  have hRu_nn : 0 ≤ R_u := by
    dsimp only [R_u, expLayerUnifRatio]
    exact add_nonneg (le_max_left 0 _) (div_nonneg (sq_nonneg _) h1m_pos.le)
  have hrat0_Ru : ℓ₀ / κ ≤ R_u := by
    dsimp only [R_u, expLayerUnifRatio]
    exact (le_max_right 0 (ℓ₀ / κ)).trans
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h1m_pos.le))
  let ℓ_unif := ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)
  have hℓ_unif_nn : 0 ≤ ℓ_unif :=
    add_nonneg hℓ (div_nonneg (mul_nonneg (sq_nonneg _) hγ0) (mul_pos h1m_pos hκ).le)
  have hrat_unif_Ru : ℓ_unif / κ ≤ R_u := by
    dsimp only [ℓ_unif, R_u, expLayerUnifRatio]
    have h1 : (ℓ₀ + ℓ₀ ^ 2 * γ / ((1 - γ ^ 2) * κ)) / κ =
        ℓ₀ / κ + (ℓ₀ / κ) ^ 2 * γ / (1 - γ ^ 2) := by
      field_simp [hκ.ne', h1m_pos.ne']
    rw [h1]
    have hm0 : ℓ₀ / κ ≤ max 0 (ℓ₀ / κ) := le_max_right 0 _
    have hsq : (ℓ₀ / κ) ^ 2 * γ ≤ (max 0 (ℓ₀ / κ)) ^ 2 * 1 := by
      have hp := pow_le_pow_left₀ (div_nonneg hℓ hκ.le) hm0 2
      nlinarith [sq_nonneg (ℓ₀ / κ)]
    rw [mul_one] at hsq
    exact add_le_add hm0 (div_le_div_of_nonneg_right hsq h1m_pos.le)
  -- Induction over `1 ≤ k ≤ q_blk` halving `ExpLayerForceLipOn` of the `k`-macro-block mean!
  have hhalve_ind : ∀ (k : ℕ) (hk1_b : 1 ≤ k) (hkq_b : k ≤ q_blk),
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        let m_k := k * N_step - 1
        let r_k := M - k * N_step
        let hm_eq : m_k + 1 + r_k = M := by
          have hk_pos : 0 < k * N_step := Nat.mul_pos (by omega) hN_pos
          have hk_le : k * N_step ≤ M := (Nat.mul_le_mul_right N_step hkq_b).trans hqM
          dsimp only [m_k, r_k]; omega
        let W_c : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
          fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
        let h_c : (Fin (flatDim D (m_k + 1 + r_k)) → ℝ) → ℝ :=
          fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_eq.symm) idx))
        let e_k := flatRangeSplitEquiv D m_k r_k
        ExpLayerForceLipOn (fun p ↦ D (m_k + 1 + p)) a b (Λ₀ * (1 / 2 : ℝ) ^ k) γ r_k
          (fun y ↦ boxProbExpect (flatDim D m_k) a b
            (fun w ↦ W_c (fun idx ↦ Fin.append y w (e_k.symm idx)))
            (fun w ↦ h_c (fun idx ↦ Fin.append y w (e_k.symm idx)))) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k' ih =>
        intro hk_le s hs
        by_cases hk0 : k' = 0
        · subst hk0
          dsimp only [Nat.zero_add]
          let m₁ := 1 * N_step - 1
          let r₁ := M - 1 * N_step
          have hm₁_eq : m₁ + 1 + r₁ = M := by
            have hle : 1 * N_step ≤ M :=
              (Nat.mul_le_mul_right N_step hq_ge1).trans hqM
            dsimp only [m₁, r₁]; omega
          have hm₁_def : m₁ = expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1 := by
            dsimp only [m₁, N_step, expLayerMacroStep, R_u]; rw [Nat.one_mul]
          have hstep1 :
              let W_c : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
                fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
              let h_c : (Fin (flatDim D (m₁ + 1 + r₁)) → ℝ) → ℝ :=
                fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm₁_eq.symm) idx))
              let e₁ := flatRangeSplitEquiv D m₁ r₁
              ExpLayerForceLipOn (fun p ↦ D (m₁ + 1 + p)) a b (Λ₀ / 2) γ r₁
                (fun y ↦ boxProbExpect (flatDim D m₁) a b
                  (fun w ↦ W_c (fun idx ↦ Fin.append y w (e₁.symm idx)))
                  (fun w ↦ h_c (fun idx ↦ Fin.append y w (e₁.symm idx)))) := by
            have hM_eq2 : (expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) + 1 + r₁ = M := by
              rw [← hm₁_def]; exact hm₁_eq
            let W_m : (Fin (flatDim D ((expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) +
                1 + r₁)) → ℝ) → ℝ :=
              fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_eq2.symm) idx))
            let h_m : (Fin (flatDim D ((expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1) +
                1 + r₁)) → ℝ) → ℝ :=
              fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_eq2.symm) idx))
            have hWm_c : Continuous W_m :=
              (hWs_c s).comp
                (continuous_precomp_finCast_eclf (congrArg (flatDim D) hM_eq2.symm))
            have hhm_c : Continuous h_m :=
              hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hM_eq2.symm))
            have hWm_sc : MidConvexOn _ a b W_m κ :=
              midConvexOn_cast_eclf (congrArg (flatDim D) hM_eq2) (hWs_sc s hs)
            have happ := macroBlock_expLayerForce_halving (D := D) hlt hκ hℓ hRu_nn
              hrat0_Ru hΛ hγ0 hγ1 r₁ hWm_c hhm_c hWm_sc
              (expLayerCross_cast_eclf hM_eq2 (hWs_X s hs))
              (expLayerForce_cast_eclf hM_eq2 hF)
            have htr : ∀ (m_v : ℕ) (hM_v : m_v + 1 + r₁ = M),
                let Wv : (Fin (flatDim D (m_v + 1 + r₁)) → ℝ) → ℝ :=
                  fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_v.symm) idx))
                let hv : (Fin (flatDim D (m_v + 1 + r₁)) → ℝ) → ℝ :=
                  fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hM_v.symm) idx))
                let ev := flatRangeSplitEquiv D m_v r₁
                m_v = expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1 →
                ExpLayerForceLipOn (fun p ↦ D (m_v + 1 + p)) a b (Λ₀ / 2) γ r₁
                  (fun y ↦ boxProbExpect (flatDim D m_v) a b
                    (fun w ↦ Wv (fun idx ↦ Fin.append y w (ev.symm idx)))
                    (fun w ↦ hv (fun idx ↦ Fin.append y w (ev.symm idx)))) := by
              intro m_v hM_v Wv hv ev hmv_eq
              subst hmv_eq
              exact happ
            exact htr m₁ hm₁_eq hm₁_def
          have hpow1 : Λ₀ * (1 / 2 : ℝ) ^ 1 = Λ₀ / 2 := by ring
          rw [hpow1]; exact hstep1
        · -- Step `k' ≥ 1` to `k' + 1 ≤ q_blk`
          have hk'_ge1 : 1 ≤ k' := by omega
          have hprev := ih hk'_ge1 (Nat.le_of_succ_le hk_le) s hs
          let m_lo := k' * N_step - 1
          let m_blk := expLayerMacroK R_u γ * expLayerMacroL R_u γ - 1
          let r_nx := M - (k' + 1) * N_step
          have hm_blk_N : m_blk + 1 = N_step := by
            change N_step - 1 + 1 = N_step
            exact Nat.sub_add_cancel hN_pos
          have hm_nx_eq : m_lo + 1 + m_blk = (k' + 1) * N_step - 1 := by
            have hp : 0 < k' * N_step := Nat.mul_pos (by omega) hN_pos
            dsimp only [m_lo]; rw [Nat.succ_mul]; omega
          have hr_p_eq : m_blk + 1 + r_nx = M - k' * N_step := by
            have hle : (k' + 1) * N_step ≤ M :=
              (Nat.mul_le_mul_right N_step hk_le).trans hqM
            dsimp only [r_nx]; rw [hm_blk_N, Nat.succ_mul]; omega
          have hm_tot : (m_lo + 1 + m_blk) + 1 + r_nx = M := by
            have hle : (k' + 1) * N_step ≤ M :=
              (Nat.mul_le_mul_right N_step hk_le).trans hqM
            have hp : 0 < (k' + 1) * N_step := Nat.mul_pos (by omega) hN_pos
            rw [hm_nx_eq]; dsimp only [r_nx]; omega
          have hm_prev_M : m_lo + 1 + (m_blk + 1 + r_nx) = M := by omega
          let W_pM : (Fin (flatDim D (m_lo + 1 + (m_blk + 1 + r_nx))) → ℝ) → ℝ :=
            fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_M.symm) idx))
          let h_pM : (Fin (flatDim D (m_lo + 1 + (m_blk + 1 + r_nx))) → ℝ) → ℝ :=
            fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_prev_M.symm) idx))
          have hreg_pM : Continuous W_pM ∧ Continuous h_pM ∧
              MidConvexOn _ a b W_pM κ ∧ ExpLayerCrossLipOn D a b ℓ₀ γ _ W_pM :=
            ⟨(hWs_c s).comp
               (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_prev_M.symm)),
             hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_prev_M.symm)),
             midConvexOn_cast_eclf (congrArg (flatDim D) hm_prev_M) (hWs_sc s hs),
             expLayerCross_cast_eclf hm_prev_M (hWs_X s hs)⟩
          obtain ⟨hWml_c, hWml_sc, hWml_X⟩ := outerBlockMarginal_midConvex_and_expLayerCross
            hlt hκ hℓ hγ0 hγ1 m_lo (m_blk + 1 + r_nx)
            hreg_pM.1 hreg_pM.2.2.1 hreg_pM.2.2.2
          let e_lo := flatRangeSplitEquiv D m_lo (m_blk + 1 + r_nx)
          let g_prev : (Fin (flatDim (fun p ↦ D (m_lo + 1 + p))
              (m_blk + 1 + r_nx)) → ℝ) → ℝ :=
            fun z_in ↦ boxProbExpect (flatDim D m_lo) a b
              (fun w ↦ W_pM (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
              (fun w ↦ h_pM (fun idx ↦ Fin.append z_in w (e_lo.symm idx)))
          have hg_prev_F : ExpLayerForceLipOn (fun p ↦ D (m_lo + 1 + p)) a b
              (Λ₀ * (1 / 2 : ℝ) ^ k') γ (m_blk + 1 + r_nx) g_prev :=
            expLayerForce_condExpect_cast_eclf (D := D) rfl hr_p_eq.symm
              (by
                have hk_pos : 0 < k' * N_step := Nat.mul_pos (by omega) hN_pos
                have hk_le' : k' * N_step ≤ M :=
                  (Nat.mul_le_mul_right N_step (Nat.le_of_succ_le hk_le)).trans hqM
                dsimp only [m_lo]; omega)
              hm_prev_M hprev
          have hg_prev_c : Continuous g_prev :=
            continuous_param_boxProbExpect_eclf hlt (flatDim D m_lo)
              (hreg_pM.1.comp ((continuous_precomp_equiv_eclf e_lo).comp
                (continuous_append_pair _ _)))
              (hreg_pM.2.1.comp ((continuous_precomp_equiv_eclf e_lo).comp
                (continuous_append_pair _ _)))
          -- Apply `macroBlock_expLayerForce_halving` on `D₁ := fun p ↦ D (m_lo + 1 + p)`!
          have hstep_nx := macroBlock_expLayerForce_halving
            (D := fun p ↦ D (m_lo + 1 + p)) hlt hκ hℓ_unif_nn hRu_nn hrat_unif_Ru
            (mul_nonneg hΛ (pow_nonneg (by norm_num) k')) hγ0 hγ1 r_nx
            hWml_c hg_prev_c hWml_sc hWml_X hg_prev_F
          -- Collapse two-step conditional expectation via `outerBlockMarginal_twoStep_eq_eclf`!
          let W_tM : (Fin (flatDim D ((m_lo + 1 + m_blk) + 1 + r_nx)) → ℝ) → ℝ :=
            fun z ↦ W_s s (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
          let h_tM : (Fin (flatDim D ((m_lo + 1 + m_blk) + 1 + r_nx)) → ℝ) → ℝ :=
            fun z ↦ h (fun idx ↦ z (Fin.cast (congrArg (flatDim D) hm_tot.symm) idx))
          have hW_tM_c : Continuous W_tM :=
            (hWs_c s).comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
          have hh_tM_c : Continuous h_tM :=
            hh_c.comp (continuous_precomp_finCast_eclf (congrArg (flatDim D) hm_tot.symm))
          obtain ⟨_, hf_two⟩ := outerBlockMarginal_twoStep_eq_eclf hlt m_lo m_blk r_nx
            hW_tM_c hh_tM_c
          have hpow_succ : Λ₀ * (1 / 2 : ℝ) ^ k' / 2 = Λ₀ * (1 / 2 : ℝ) ^ (k' + 1) := by
            rw [pow_succ]; ring
          rw [hpow_succ] at hstep_nx
          -- Align `(m_lo + 1) + (m_blk + 1 + q)` with `(m_lo + 1 + m_blk) + 1 + q`
          have hD_shift : (fun q ↦ D (m_lo + 1 + (m_blk + 1 + q))) =
              (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q)) := by
            funext q; congr 1; omega
          have hfn_eq : ∀ y : Fin (flatDim (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q))
              r_nx) → ℝ,
              boxProbExpect (flatDim D (m_lo + 1 + m_blk)) a b
                (fun xw ↦ W_tM (fun idx ↦ Fin.append y xw
                  ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))
                (fun xw ↦ h_tM (fun idx ↦ Fin.append y xw
                  ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx))) =
              boxProbExpect (flatDim (fun p ↦ D (m_lo + 1 + p)) m_blk) a b
                (fun u ↦ outerBlockMarginalNegLog D a b m_lo (m_blk + 1 + r_nx) W_pM
                  (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_shift]) k)) u
                    ((flatRangeSplitEquiv (fun p ↦ D (m_lo + 1 + p)) m_blk r_nx).symm idx)))
                (fun u ↦ g_prev
                  (fun idx ↦ Fin.append (fun k ↦ y (Fin.cast (by rw [hD_shift]) k)) u
                    ((flatRangeSplitEquiv (fun p ↦ D (m_lo + 1 + p))
                      m_blk r_nx).symm idx))) := by
            intro y
            rw [← hf_two y]
            dsimp only [W_tM, h_tM, W_pM, h_pM, g_prev, outerBlockMarginalNegLog, e_lo]
            simp_rw [Fin.cast_cast]
          have hstep_tM : ExpLayerForceLipOn
              (fun q ↦ D ((m_lo + 1 + m_blk) + 1 + q)) a b
              (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx
              (fun y ↦ boxProbExpect (flatDim D (m_lo + 1 + m_blk)) a b
                (fun xw ↦ W_tM (fun idx ↦ Fin.append y xw
                  ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))
                (fun xw ↦ h_tM (fun idx ↦ Fin.append y xw
                  ((flatRangeSplitEquiv D (m_lo + 1 + m_blk) r_nx).symm idx)))) := by
            simp_rw [hfn_eq]
            -- Transport `ExpLayerForceLipOn` across `hD_shift : Da = Db`
            have htr : ∀ (Da Db : ℕ → ℕ) (hD : Da = Db)
                (Φ : (Fin (flatDim Da r_nx) → ℝ) → ℝ),
                ExpLayerForceLipOn Da a b (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx Φ →
                ExpLayerForceLipOn Db a b (Λ₀ * (1 / 2 : ℝ) ^ (k' + 1)) γ r_nx
                  (fun y ↦ Φ (fun k ↦ y (Fin.cast (by rw [hD]) k))) := by
              intro Da Db hD Φ hΦ; subst hD; exact hΦ
            exact htr _ _ hD_shift _ hstep_nx
          exact expLayerForce_condExpect_cast_eclf (D := D) hm_nx_eq rfl hm_tot
            (by
              have hk_pos : 0 < (k' + 1) * N_step := Nat.mul_pos (by omega) hN_pos
              have hk_le' : (k' + 1) * N_step ≤ M :=
                (Nat.mul_le_mul_right N_step hk_le).trans hqM
              dsimp only [r_nx]; omega)
            hstep_tM
  have hres := hhalve_ind k hk1 hkq 0 ⟨le_rfl, zero_le_one⟩
  exact expLayerForce_condExpect_cast_eclf (D := D) (M := M) (m₁ := k * N_step - 1) (m₂ := m)
    (r₁ := M - k * N_step) (r₂ := r) (W := W) (h := h)
    (by omega) (by omega) (by omega) hmr hres

/-! ## Section 2. The ratio of the means under the marginal potentials of the inner block -/

/-- **(2) `blockRatioOsc`.** The bound of the oscillation, over the inner block, of the
    difference of the marginal potentials of two exteriors: the force constant after `k` macro
    steps, over `sqrt (1 - γ^2)`, times the diameter of the box of the inner block. -/
def blockRatioOsc (D : ℕ → ℕ) (a b Λ₀ γ : ℝ) (k m r : ℕ) : ℝ :=
  Λ₀ * (1 / 2 : ℝ) ^ k / Real.sqrt (1 - γ ^ 2) *
    (Real.sqrt (flatDim (fun q ↦ D (m + 1 + q)) r : ℝ) * (b - a))

/-- **(3) `outerBlockMarginal_nonneg_ratio_two_exteriors`.** THE TWO-SIDED RATIO OF THE MEANS OF
    A NONNEGATIVE FUNCTION OF THE INNER BLOCK AT TWO EXTERIORS. For continuous potentials `W₀`,
    `W₁` on the layers `0, …, m + 1 + r` with the modulus `κ` and the couplings `(ℓ₀, γ)` whose
    difference has the force constants `(Λ₀, γ)`, `m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ`
    with `1 ≤ k`, and a continuous `F` of the inner block that is nonnegative on the box: the
    mean of `F` under the marginal potential of `W₁` is at most `exp (2 blockRatioOsc)` times
    its mean under the marginal potential of `W₀`. -/
theorem outerBlockMarginal_nonneg_ratio_two_exteriors
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {W₀ W₁ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hW₀ : Continuous W₀) (hW₁ : Continuous W₁)
    (hW₀_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₀ κ)
    (hW₁_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₁ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₀)
    (hX₁ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₁)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ (m + 1 + r) (fun z ↦ W₁ z - W₀ z))
    {F : (Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ) → ℝ} (hFc : Continuous F)
    (hF0 : ∀ y : Fin (flatDim (fun q ↦ D (m + 1 + q)) r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → 0 ≤ F y) :
    boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
        (outerBlockMarginalNegLog D a b m r W₁) F ≤
      Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) *
        boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
          (outerBlockMarginalNegLog D a b m r W₀) F := by
  let D' : ℕ → ℕ := fun q ↦ D (m + 1 + q)
  let e := flatRangeSplitEquiv D m r
  let Ws : ℝ → (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ := fun s z ↦ (1 - s) * W₀ z + s * W₁ z
  let hd : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ := fun z ↦ W₁ z - W₀ z
  have hWs_c : ∀ s : ℝ, Continuous (Ws s) :=
    fun s ↦ (continuous_const.mul hW₀).add (continuous_const.mul hW₁)
  have hd_c : Continuous hd := hW₁.sub hW₀
  have hfib : ∀ {Φ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ}, Continuous Φ →
      ∀ y : Fin (flatDim D' r) → ℝ,
        Continuous (fun w : Fin (flatDim D m) → ℝ ↦
          Φ (fun idx ↦ Fin.append y w (e.symm idx))) :=
    fun hΦ y ↦ hΦ.comp ((continuous_pi fun idx ↦ continuous_apply (e.symm idx)).comp
      ((continuous_append_pair (flatDim D' r) (flatDim D m)).comp
        ((continuous_const (y := y)).prodMk continuous_id)))
  let ms : ℝ → (Fin (flatDim D' r) → ℝ) → ℝ := fun s y ↦
    boxProbExpect (flatDim D m) a b (fun w ↦ Ws s (fun idx ↦ Fin.append y w (e.symm idx)))
      (fun w ↦ hd (fun idx ↦ Fin.append y w (e.symm idx)))
  let V : ℝ → (Fin (flatDim D' r) → ℝ) → ℝ := fun s ↦
    outerBlockMarginalNegLog D a b m r (Ws s)
  -- the sandwich of the free energies along the path
  have hup : ∀ (s s' : ℝ) (y : Fin (flatDim D' r) → ℝ),
      V s' y - V s y ≤ (s' - s) * ms s y := by
    intro s s' y
    have h1 : V s' y - V s y ≤ boxProbExpect (flatDim D m) a b
        (fun w ↦ Ws s (fun idx ↦ Fin.append y w (e.symm idx)))
        (fun w ↦ Ws s' (fun idx ↦ Fin.append y w (e.symm idx)) -
          Ws s (fun idx ↦ Fin.append y w (e.symm idx))) :=
      Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D.boxFreeEnergy_sub_le hlt
        (hfib (hWs_c s) y) (hfib (hWs_c s') y)
    have e1 : (fun w : Fin (flatDim D m) → ℝ ↦
        Ws s' (fun idx ↦ Fin.append y w (e.symm idx)) -
          Ws s (fun idx ↦ Fin.append y w (e.symm idx))) =
        fun w ↦ (s' - s) * hd (fun idx ↦ Fin.append y w (e.symm idx)) := by
      funext w
      dsimp only [Ws, hd]
      ring
    have h2 : boxProbExpect (flatDim D m) a b
        (fun w ↦ Ws s (fun idx ↦ Fin.append y w (e.symm idx)))
        (fun w ↦ (s' - s) * hd (fun idx ↦ Fin.append y w (e.symm idx))) =
        (s' - s) * ms s y :=
      Aperanton.MidpointConvexFibreSharpVarianceAndMeanResponse4D.boxProbExpect_const_mul
        (hfib (hWs_c s) y) (hfib hd_c y) (s' - s)
    rw [e1, h2] at h1
    exact h1
  have hlow : ∀ (s s' : ℝ) (y : Fin (flatDim D' r) → ℝ),
      (s' - s) * ms s' y ≤ V s' y - V s y := by
    intro s s' y
    have h := hup s' s y
    have e2 : (s - s') * ms s' y = -((s' - s) * ms s' y) := by ring
    linarith only [h, e2]
  -- the oscillation of the conditional mean of the difference over the inner block
  have hpre_nn : 0 ≤ Λ₀ * (1 / 2 : ℝ) ^ k / Real.sqrt (1 - γ ^ 2) :=
    div_nonneg (mul_nonneg hΛ (pow_nonneg (by norm_num) k)) (Real.sqrt_nonneg _)
  have hA : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ExpLayerForceLipOn D' a b (Λ₀ * (1 / 2 : ℝ) ^ k) γ r (ms s) := fun s hs ↦
    expLayerForce_condMean_halving_iter hlt hκ hℓ hΛ hγ0 hγ1 (m + 1 + r) (hWs_c s) hd_c
      (midConvexOn_convexCombo hW₀_sc hW₁_sc hs.1 hs.2)
      (expLayerCross_convexCombo_eclf hX₀ hX₁ hs.1 hs.2) hF hk1 m r rfl hmk
  have hosc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y y' : Fin (flatDim D' r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      ms s y' - ms s y ≤ blockRatioOsc D a b Λ₀ γ k m r := by
    intro s hs y y' hy hy'
    have hb := expLayerForce_block_lip_le (mul_nonneg hΛ (pow_nonneg (by norm_num) k)) hγ0 hγ1
      (m₁ := 0) (hA s hs) hy hy' (fun j hj ↦ absurd hj (Nat.not_lt_zero j))
    rw [pow_zero, mul_one] at hb
    have hterm : ∀ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2 ≤ (b - a) ^ 2 := by
      intro idx
      have h1 := hy idx
      have h2 := hy' idx
      have h3 : |y' idx - y idx| ≤ b - a := by
        rw [abs_le]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
      calc (y' idx - y idx) ^ 2 = |y' idx - y idx| ^ 2 := (sq_abs _).symm
        _ ≤ (b - a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hsum : ∑ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2 ≤
        (flatDim D' r : ℝ) * (b - a) ^ 2 := by
      calc ∑ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2
          ≤ ∑ _idx : Fin (flatDim D' r), (b - a) ^ 2 :=
            Finset.sum_le_sum fun idx _ ↦ hterm idx
        _ = (flatDim D' r : ℝ) * (b - a) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt : Real.sqrt (∑ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2) ≤
        Real.sqrt (flatDim D' r : ℝ) * (b - a) := by
      calc Real.sqrt (∑ idx : Fin (flatDim D' r), (y' idx - y idx) ^ 2)
          ≤ Real.sqrt ((flatDim D' r : ℝ) * (b - a) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (flatDim D' r : ℝ) * (b - a) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hlt.le)]
    exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hsqrt hpre_nn))
  -- the telescoping sum along a subdivision of the path into `n` steps
  have hkey : ∀ n : ℕ, 0 < n → ∀ y y' : Fin (flatDim D' r) → ℝ,
      (∀ i, y i ∈ Set.Icc a b) → (∀ i, y' i ∈ Set.Icc a b) →
      (V 1 y - V 0 y) - (V 1 y' - V 0 y') ≤
        blockRatioOsc D a b Λ₀ γ k m r + (ms 0 y' - ms 1 y') / (n : ℝ) := by
    intro n hn y y' hy hy'
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have ht0 : ((0 : ℕ) : ℝ) / (n : ℝ) = 0 := by rw [Nat.cast_zero, zero_div]
    have htn : (n : ℝ) / (n : ℝ) = 1 := div_self hnR.ne'
    have htd : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      intro i
      push_cast
      ring
    have htI : ∀ i : ℕ, i ≤ n → (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro i hi
      refine ⟨div_nonneg (Nat.cast_nonneg i) hnR.le, ?_⟩
      rw [div_le_one hnR]
      exact_mod_cast hi
    have h1 : V 1 y - V 0 y = ∑ i ∈ Finset.range n,
        (V (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y - V ((i : ℝ) / (n : ℝ)) y) := by
      rw [Finset.sum_range_sub (fun i : ℕ ↦ V ((i : ℝ) / (n : ℝ)) y), htn, ht0]
    have h2 : V 1 y' - V 0 y' = ∑ i ∈ Finset.range n,
        (V (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y' - V ((i : ℝ) / (n : ℝ)) y') := by
      rw [Finset.sum_range_sub (fun i : ℕ ↦ V ((i : ℝ) / (n : ℝ)) y'), htn, ht0]
    have h3 : ms 0 y' - ms 1 y' = ∑ i ∈ Finset.range n,
        (ms ((i : ℝ) / (n : ℝ)) y' - ms (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y') := by
      rw [Finset.sum_range_sub' (fun i : ℕ ↦ ms ((i : ℝ) / (n : ℝ)) y'), ht0, htn]
    have hterm : ∀ i ∈ Finset.range n,
        (V (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y - V ((i : ℝ) / (n : ℝ)) y) -
            (V (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y' - V ((i : ℝ) / (n : ℝ)) y') ≤
          1 / (n : ℝ) * blockRatioOsc D a b Λ₀ γ k m r +
            1 / (n : ℝ) * (ms ((i : ℝ) / (n : ℝ)) y' -
              ms (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y') := by
      intro i hi
      have hu := hup ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y
      have hl := hlow ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y'
      rw [htd i] at hu hl
      have ho := hosc ((i : ℝ) / (n : ℝ)) (htI i (Finset.mem_range.mp hi).le) y' y hy' hy
      have hn' : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left ho hn'
      linarith only [hu, hl, hm,
        mul_sub (1 / (n : ℝ)) (ms ((i : ℝ) / (n : ℝ)) y) (ms ((i : ℝ) / (n : ℝ)) y'),
        mul_sub (1 / (n : ℝ)) (ms ((i : ℝ) / (n : ℝ)) y')
          (ms (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y')]
    have hsum : (V 1 y - V 0 y) - (V 1 y' - V 0 y') ≤
        ∑ i ∈ Finset.range n, (1 / (n : ℝ) * blockRatioOsc D a b Λ₀ γ k m r +
          1 / (n : ℝ) * (ms ((i : ℝ) / (n : ℝ)) y' -
            ms (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y')) := by
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hterm
    have hval : ∑ i ∈ Finset.range n, (1 / (n : ℝ) * blockRatioOsc D a b Λ₀ γ k m r +
          1 / (n : ℝ) * (ms ((i : ℝ) / (n : ℝ)) y' -
            ms (((i + 1 : ℕ) : ℝ) / (n : ℝ)) y')) =
        blockRatioOsc D a b Λ₀ γ k m r + (ms 0 y' - ms 1 y') / (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, ← h3]
      have e1 : (n : ℝ) * (1 / (n : ℝ) * blockRatioOsc D a b Λ₀ γ k m r) =
          blockRatioOsc D a b Λ₀ γ k m r := by
        rw [← mul_assoc, mul_one_div_cancel hnR.ne', one_mul]
      have e2 : 1 / (n : ℝ) * (ms 0 y' - ms 1 y') = (ms 0 y' - ms 1 y') / (n : ℝ) := by
        rw [one_div, inv_mul_eq_div]
      rw [e1, e2]
    exact hsum.trans_eq hval
  -- the remainder of the subdivision falls with the number of the steps
  have hoscV : ∀ y y' : Fin (flatDim D' r) → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      (∀ i, y' i ∈ Set.Icc a b) →
      (V 1 y - V 0 y) - (V 1 y' - V 0 y') ≤ blockRatioOsc D a b Λ₀ γ k m r := by
    intro y y' hy hy'
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (|ms 0 y' - ms 1 y'| / ε)
    have hnR : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hε.le) hn
    have hn0 : 0 < n := by exact_mod_cast hnR
    have h1 := hkey n hn0 y y' hy hy'
    have h2 : (ms 0 y' - ms 1 y') / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hnR]
      have h3 := (div_lt_iff₀ hε).mp hn
      linarith only [h3, le_abs_self (ms 0 y' - ms 1 y'), mul_comm ε (n : ℝ)]
    linarith only [h1, h2]
  -- the ratio of the means under two potentials whose difference stays in a band
  have hV_c : ∀ s : ℝ, Continuous (V s) := fun s ↦
    continuous_outerBlockMarginal_eclf hlt m r (hWs_c s)
  have hy₀ : ∀ _i : Fin (flatDim D' r), a ∈ Set.Icc a b := fun _ ↦ ⟨le_rfl, hlt.le⟩
  have hdb : ∀ y : Fin (flatDim D' r) → ℝ, (∀ i, y i ∈ Set.Icc a b) →
      (V 1 (fun _ ↦ a) - V 0 (fun _ ↦ a)) - blockRatioOsc D a b Λ₀ γ k m r ≤
          V 1 y - V 0 y ∧
        V 1 y - V 0 y ≤
          (V 1 (fun _ ↦ a) - V 0 (fun _ ↦ a)) + blockRatioOsc D a b Λ₀ γ k m r := by
    intro y hy
    have h1 := hoscV y (fun _ ↦ a) hy hy₀
    have h2 := hoscV (fun _ ↦ a) y hy₀ hy
    constructor <;> linarith only [h1, h2]
  have hrat :=
    Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D.boxProbExpect_le_exp_mul_of_diff_bounds
      hlt (hV_c 0) (hV_c 1) hFc hF0 hdb
  have hexp : (V 1 (fun _ ↦ a) - V 0 (fun _ ↦ a)) + blockRatioOsc D a b Λ₀ γ k m r -
      ((V 1 (fun _ ↦ a) - V 0 (fun _ ↦ a)) - blockRatioOsc D a b Λ₀ γ k m r) =
      2 * blockRatioOsc D a b Λ₀ γ k m r := by ring
  rw [hexp] at hrat
  have hW1 : Ws 1 = W₁ := by
    funext z
    dsimp only [Ws]
    ring
  have hW0 : Ws 0 = W₀ := by
    funext z
    dsimp only [Ws]
    ring
  have hV1 : V 1 = outerBlockMarginalNegLog D a b m r W₁ := by
    dsimp only [V]
    rw [hW1]
  have hV0 : V 0 = outerBlockMarginalNegLog D a b m r W₀ := by
    dsimp only [V]
    rw [hW0]
  rw [hV1, hV0] at hrat
  exact hrat

/-! ## Section 3. A nonnegative pickup at the head -/

/-- **(4) `expCoupledFlatBox_twoExteriors_nonnegPickup_ratio`.** THE RATIO OF THE MEANS OF A
    NONNEGATIVE PICKUP AT THE HEAD AT TWO EXTERIORS. Under the hypotheses of statement 3, for a
    continuous function `Gp` of the last layer that is nonnegative on the box: the mean of
    `Gp (flatHead D (m + 1 + r) z)` under `W₁` is at most `exp (2 blockRatioOsc)` times its mean
    under `W₀`. -/
theorem expCoupledFlatBox_twoExteriors_nonnegPickup_ratio
    {D : ℕ → ℕ} {a b κ ℓ₀ Λ₀ γ : ℝ}
    (hlt : a < b) (hκ : 0 < κ) (hℓ : 0 ≤ ℓ₀) (hΛ : 0 ≤ Λ₀)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {k : ℕ} (hk1 : 1 ≤ k) (m r : ℕ)
    (hmk : m + 1 = k * expLayerMacroStep (ℓ₀ / κ) γ)
    {W₀ W₁ : (Fin (flatDim D (m + 1 + r)) → ℝ) → ℝ} (hW₀ : Continuous W₀) (hW₁ : Continuous W₁)
    (hW₀_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₀ κ)
    (hW₁_sc : MidConvexOn (flatDim D (m + 1 + r)) a b W₁ κ)
    (hX₀ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₀)
    (hX₁ : ExpLayerCrossLipOn D a b ℓ₀ γ (m + 1 + r) W₁)
    (hF : ExpLayerForceLipOn D a b Λ₀ γ (m + 1 + r) (fun z ↦ W₁ z - W₀ z))
    {Gp : (Fin (D (m + 1 + r)) → ℝ) → ℝ} (hG : Continuous Gp)
    (hG0 : ∀ x : Fin (D (m + 1 + r)) → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ Gp x) :
    boxProbExpect (flatDim D (m + 1 + r)) a b W₁ (fun z ↦ Gp (flatHead D (m + 1 + r) z)) ≤
      Real.exp (2 * blockRatioOsc D a b Λ₀ γ k m r) *
        boxProbExpect (flatDim D (m + 1 + r)) a b W₀
          (fun z ↦ Gp (flatHead D (m + 1 + r) z)) := by
  have hhead_box : ∀ (D_seq : ℕ → ℕ) (r' : ℕ) {z : Fin (flatDim D_seq r') → ℝ},
      (∀ idx, z idx ∈ Set.Icc a b) → ∀ i, flatHead D_seq r' z i ∈ Set.Icc a b := by
    intro D_seq r' z hz i
    cases r' with
    | zero => exact hz i
    | succ r'' => exact flatHead_mem_box_eclf hz i
  have h1 : boxProbExpect (flatDim D (m + 1 + r)) a b W₁
        (fun z ↦ Gp (flatHead D (m + 1 + r) z)) =
      boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
        (outerBlockMarginalNegLog D a b m r W₁)
        (fun y ↦ Gp (flatHead (fun q ↦ D (m + 1 + q)) r y)) :=
    boxProbExpect_outerBlockMarginal_head_eq_eclf hlt m r hW₁ hG
  have h0 : boxProbExpect (flatDim D (m + 1 + r)) a b W₀
        (fun z ↦ Gp (flatHead D (m + 1 + r) z)) =
      boxProbExpect (flatDim (fun q ↦ D (m + 1 + q)) r) a b
        (outerBlockMarginalNegLog D a b m r W₀)
        (fun y ↦ Gp (flatHead (fun q ↦ D (m + 1 + q)) r y)) :=
    boxProbExpect_outerBlockMarginal_head_eq_eclf hlt m r hW₀ hG
  rw [h1, h0]
  exact outerBlockMarginal_nonneg_ratio_two_exteriors hlt hκ hℓ hΛ hγ0 hγ1 hk1 m r hmk hW₀ hW₁
    hW₀_sc hW₁_sc hX₀ hX₁ hF (hG.comp (continuous_flatHead (fun q ↦ D (m + 1 + q)) r))
    (fun y hy ↦ hG0 _ (hhead_box (fun q ↦ D (m + 1 + q)) r hy))

end

end Aperanton.ExponentiallyCoupledLayersNonnegativePickupRatioTwoExteriors4D
