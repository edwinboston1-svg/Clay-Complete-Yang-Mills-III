/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D
import Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
import Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
import Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
import Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

/-!
# Configuration-Adapted Skew-Haar Cramér–Rao Bound & Closed-Loop Side-Wall Torque

This module proves three unconditional lattice theorems for the two-wall non-abelian paramagnetic
softening mechanism on Wilson's expectation and the stapled block kernel:

1. **Section 1 — Configuration-Adapted Skew-Haar Link Flows & Cramér–Rao Bounds**:
   * `groupFlow_softFibreMean_deriv_eq`: zero-divergence Schwinger–Dyson identity along any
     continuous one-parameter group of link-Haar-preserving configuration homeomorphisms.
   * `groupFlow_softFibreMean_cramerRao`: Cramér–Rao fibre variance lower bound along any
     continuous one-parameter group of link-Haar-preserving configuration homeomorphisms.
   * `skewLinkField`, `skewLinkFlow`, `skewLinkFlow_zero`, `Z_skewLinkFlow_eq`, `skewLinkFlow_add`,
     `continuous_skewLinkFlow`, `measurePreserving_skewLinkFlow`: exact one-parameter group law,
     continuity, and link-Haar invariance for configuration-adapted single-link flows whose
     generator does not read the moved link.
   * `skewLinkFlow_softFibreMean_deriv_eq`, `skewLinkFlow_softFibreMean_cramerRao`: specialized
     Schwinger–Dyson and Cramér–Rao theorems for `skewLinkFlow`.
   * `selfReading_skewLinkFlow_breaks_invariance_foil`: Foil 1A proving that self-reading link
     generators fail invariance along `skewLinkFlow` on every compact connected simple Lie group.

2. **Section 2 — Closed-Loop Side-Wall Holonomy Identity & Gauge-Covariant Commutator Torque**:
   * `sideWallFarLink`, `closedNearLoop`,
     `classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop`: exact closed-loop factorization
     of Class-1 side-wall plaquettes under the transported co-moving turn inside any class
     function.
   * `closedNearLoop_indep_of_sideWallFarLink`, `adjointConjTangent`, `farEdgeLoop_skewLinkFlow_eq`:
     independence of `closedNearLoop` from `sideWallFarLink` and exact far-transport cancellation
     under adjoint-conjugated `skewLinkFlow`.
   * `coarseOneLinkCurve`, `sideWallPlaqTorque`, `hasDerivAt_sideWallPlaq_transMove_zero`: exact
     first-order co-moving commutator torque of a Class-1 side-wall plaquette.
   * `covSideWallGenerator`, `covSideWallGenerator_indep_of_sideWallFarLink`,
     `hasDerivAt_sideWallPlaqTorque_covSkewFlow`, `covSideWallTorqueDeriv_trivialFarLoop_nonneg`:
     gauge-covariant Lie-algebra generator and nonnegative directional torque derivative.
   * `abelian_commutator_sideWallTorque_eq_zero_foil`,
     `simpleLie_exists_config_pos_covSideWallTorqueDeriv`: commuting-turn zero foil versus strict
     positivity on every compact connected simple Lie group.

3. **Section 3 — Welded Co-Moving Second-Variation Bound & Two-Wall Softening**:
   * `coMoving_softFibreMean_jointDerivative_cramerRao_le`: welds Root 995's joint-derivative
     lift law with `skewLinkFlow_softFibreMean_cramerRao`.
   * `stapled_integratedSlice_secondDifference_le_mean_sub_skewCramerRao_of_transMove`: welds
     Root 1025's finite-turn second-difference inequality with
     `skewLinkFlow_softFibreMean_cramerRao`.
   * `twoWall_roughMisalignment_or_smoothParamagnetic_softening`: combines Root 1019's misalignment
     floor and Hessian-trace drop with the smooth co-moving Cramér–Rao variance lower bound.

## Domain of the theorems

`groupFlow_softFibreMean_deriv_eq` and `groupFlow_softFibreMean_cramerRao` hold for every compact
second-countable Hausdorff topological group on any 4D torus with nonzero sides.
`classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop` and
`closedNearLoop_indep_of_sideWallFarLink` hold for every group on any doubled 4D torus. All
remaining theorems hold for every compact connected simple Lie group.
GRADE AT ENTRY: CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D (root 1029)

Written by hand on 2026-12-10 at 01:58 EST. The text is the concurrent session's, staged at
01:40 (1808 lines), its records LEAN_RC=0 (module), LEAN_RC=0 (probe), LEAN_RC=1 (control).
It is the first module of the paste of 2026-12-10 (the two walls) and it IMPORTS root 1025
(CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D) and reads its `transFirstDiff`.

READ AT THE LETTER: the header, the list of declarations, and the statements of
groupFlow_softFibreMean_cramerRao, measurePreserving_skewLinkFlow,
selfReading_skewLinkFlow_breaks_invariance_foil,
classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop,
hasDerivAt_sideWallPlaq_transMove_zero, covSideWallTorqueDeriv_trivialFarLoop_nonneg,
abelian_commutator_sideWallTorque_eq_zero_foil,
simpleLie_exists_config_pos_covSideWallTorqueDeriv,
coMoving_softFibreMean_jointDerivative_cramerRao_le,
stapled_integratedSlice_secondDifference_le_mean_sub_skewCramerRao_of_transMove,
twoWall_roughMisalignment_or_smoothParamagnetic_softening. The proofs were not read line by
line: the kernel's record is the reading of the proofs.

WHAT IT PROVES, with no named hypothesis:
  1. A one-link flow whose generator reads every link but the moved one (`skewLinkFlow`) is a
     one-parameter group of continuous maps that preserve the Haar measure of the links; a
     generator that reads the moved link breaks the group law (the control of Section 1).
  2. Inside a class function, a side-wall plaquette under the transported move is the closed
     near loop times the conjugate of the far loop by the turn
     (`classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop`); the closed near loop does
     not read the far link of the side wall.
  3. The first-order term of a side-wall plaquette in a one-link turn is the commutator torque
     `sideWallPlaqTorque` (`hasDerivAt_sideWallPlaq_transMove_zero`); it and the covariant
     generator are `0` where the turn's generator commutes with the closed near loop (the
     commutative foil); on every compact connected simple Lie group SOME configuration has a
     positive derivative of the torque along the covariant generator
     (`simpleLie_exists_config_pos_covSideWallTorqueDeriv`).

WHAT IT PROVES FROM FLOW DATA (the derivatives of the weight and of the function along the
flow are hypotheses, as in root 985):
  4. Cramér-Rao along any one-parameter group of Haar-preserving maps and along the skew
     flow: `E[dp]² ≤ Var(p) E[S²]`.
  5. Root 995's second derivative is at most `E[J₂] - E[dJ]² / E[S²]` (cleared of the
     division), and root 1025's second difference is at most the two fibre means minus
     `(E[dpp]² + E[dpm]²) / (5 E[S²])`.
  6. The last statement joins root 1019's two results on the misalignment (the mean of the
     trace of the Hessian of the slice at most `2 d k a² / (k + 2 d a) < k a`; the pointwise
     drop where the mean misalignment is at least `η₀`) with item 5 where it is below `η₀`.

ITS STRENGTH. Items 4 to 6 give a number only when the mean derivative `E[dp]` of the first
difference along the skew flow and the mean square of the score are bounded on a band of
couplings; item 3 gives the positivity of the derivative at ONE configuration, and the mean
over the fibre law is the statement that the second wall reads next (W2 of the plan note of
2026-12-10 01:55). The count read from root 961 stays seven.

DEGENERATE INSTANCES READ: the identity flow in item 4 (`0 ≤ Var · 0`); a turn that commutes
with the near loop in item 3 (torque `0`); `a → 0` in item 6 (both sides tend to `0`).

RELATION TO THE LIBRARY: roots 1026 to 1028 hold the same second difference on the whole
ladder (any depth, the composite move `ladderMove`, the constant `1/2 - δ`); the skew flow of
this module acts on one level and can be put on the trajectory through
`measurePreserving_skewRightMul_pi` (root 1027).
-/

set_option autoImplicit false

namespace Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.FineFibreGaussianShift4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.IntegratedSliceStiffnessAtMostTheKernelContact4D
open Aperanton.IntegratedSliceSecondVariationAtEveryFineWeight4D
open Aperanton.IntegratedSliceSofteningByOneLinkFlowCramerRao4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.StapledKernelUnderTheCoMovingMoveOfTheExitLinks4D
open Aperanton.StapledKernelUnderTheTransportedCoMovingMove4D
open Aperanton.WilsonActionUnderTheCoMovingMoveAtCentralTurns4D
open Aperanton.GlobalConjugationSchurAdjointSofteningAndBandS24D
open Aperanton.CoMovingFirstDifferenceTorqueVarianceAndCramerRao4D

open private shiftSite4D_blockSite4D_false_lbrc shiftSite4D_blockSite4D_true_lbrc
  from Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D

noncomputable section

/-! ## Section 1 (`CMCR1`): Configuration-Adapted Skew-Haar Link Flows & Cramér–Rao Bounds -/

private lemma groupFlow_posWeight_deriv_integral_zero
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
    [MeasurableSpace G'] [BorelSpace G']
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {T : ℝ → (Link4D N → G') → (Link4D N → G')} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G' N) (linkHaar4D G' N))
    (hT0 : ∀ U, T 0 U = U)
    (hTadd : ∀ (k r : ℝ) (U : Link4D N → G'), T (k + r) U = T r (T k U))
    {W₀ dW₀ : (Link4D N → G') → ℝ} (hWc : Continuous W₀) (hWpos : ∀ U, 0 < W₀ U)
    (hdWc : Continuous dW₀)
    (hdW : ∀ U, HasDerivAt (fun r : ℝ ↦ W₀ (T r U)) (dW₀ U) 0) :
    ∫ U : Link4D N → G', dW₀ U ∂(linkHaar4D G' N) = 0 := by
  let φ : (Link4D N → G') → ℝ := fun U ↦ -Real.log (W₀ U)
  have hφ : Continuous φ := (hWc.log fun U ↦ (hWpos U).ne').neg
  let D₀ : (Link4D N → G') → ℝ := fun U ↦ -(dW₀ U / W₀ U)
  have hD₀ : Continuous D₀ := (hdWc.div hWc fun U ↦ (hWpos U).ne').neg
  let D : ℝ → (Link4D N → G') → ℝ := fun k U ↦ D₀ (T k U)
  have hDc : ∀ k, Continuous (D k) := fun k ↦ hD₀.comp (hTc k)
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G'))).exists_bound_of_continuousOn
      hD₀.continuousOn
  have hC₁_all : ∀ (k : ℝ) (U : Link4D N → G'), |D k U| ≤ C₁ := fun k U ↦ by
    simpa [D, Real.norm_eq_abs] using hC₁ (T k U) (Set.mem_univ _)
  have hd0 : ∀ V : Link4D N → G', HasDerivAt (fun r : ℝ ↦ φ (T r V)) (D₀ V) 0 := fun V ↦ by
    have hlog := (hdW V).log (by rw [hT0 V]; exact (hWpos V).ne')
    rw [hT0 V] at hlog
    exact hlog.neg
  have hd_all : ∀ (k : ℝ) (U : Link4D N → G'),
      HasDerivAt (fun h : ℝ ↦ φ (T h U)) (D k U) k := fun k U ↦ by
    let subk : ℝ → ℝ := fun h ↦ h - k
    have hsub : HasDerivAt subk 1 k := (hasDerivAt_id k).sub_const k
    have hb : HasDerivAt (fun r : ℝ ↦ φ (T r (T k U))) (D₀ (T k U)) (subk k) := by
      change HasDerivAt (fun r : ℝ ↦ φ (T r (T k U))) (D₀ (T k U)) (k - k)
      rw [sub_self]
      exact hd0 (T k U)
    have hcomp := (HasDerivAt.comp k hb hsub).congr_deriv (mul_one (D₀ (T k U)))
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun h ↦ ?_)
    change φ (T h U) = φ (T (h - k) (T k U))
    rw [← hTadd k (h - k) U, show k + (h - k) = h by ring]
  have hmean := haarFibreMean_flowDerivative_eq_zero hTc hTmp hT0 hφ hDc hC₁_all hd_all
  have hden : 0 < ∫ U : Link4D N → G', Real.exp (-φ U) ∂(linkHaar4D G' N) :=
    integral_linkHaar4D_pos (Real.continuous_exp.comp hφ.neg) fun _ ↦ Real.exp_pos _
  change (∫ U : Link4D N → G', Real.exp (-φ U) * D 0 U ∂(linkHaar4D G' N)) /
      (∫ U : Link4D N → G', Real.exp (-φ U) ∂(linkHaar4D G' N)) = 0 at hmean
  have hnum : ∫ U : Link4D N → G', Real.exp (-φ U) * D 0 U ∂(linkHaar4D G' N) = 0 :=
    (div_eq_zero_iff.mp hmean).resolve_right hden.ne'
  have hpt : (fun U : Link4D N → G' ↦ Real.exp (-φ U) * D 0 U) = fun U ↦ -dW₀ U := by
    funext U
    dsimp [φ, D, D₀]
    rw [hT0 U, neg_neg, Real.exp_log (hWpos U)]
    have hne : W₀ U ≠ 0 := (hWpos U).ne'
    field_simp [hne]
  rw [hpt, integral_neg, neg_eq_zero] at hnum
  exact hnum

/-- **`CMCR1` (`groupFlow_softFibreMean_deriv_eq`).**
    Zero-divergence Schwinger–Dyson integration by parts along any continuous one-parameter group
    of `linkHaar4D`-preserving configuration homeomorphisms, requiring derivatives only at `0`. -/
theorem groupFlow_softFibreMean_deriv_eq
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
    [MeasurableSpace G'] [BorelSpace G']
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G' → ℝ} (hs : Continuous s) (β : ℝ)
    {T : ℝ → (Link4D N → G') → (Link4D N → G')} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G' N) (linkHaar4D G' N))
    (hT0 : ∀ U, T 0 U = U)
    (hTadd : ∀ (k r : ℝ) (U : Link4D N → G'), T (k + r) U = T r (T k U))
    {κ f S dw₀ df₀ : (Link4D N → G') → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hf : Continuous f) (hdw_c : Continuous dw₀) (hdf_c : Continuous df₀)
    (hdw : ∀ U, HasDerivAt (fun r : ℝ ↦ wilsonBoltzmann4D s β (T r U) * κ (T r U)) (dw₀ U) 0)
    (hdf : ∀ U, HasDerivAt (fun r : ℝ ↦ f (T r U)) (df₀ U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G' s β κ df₀ = softFibreMean G' s β κ (fun U ↦ f U * -S U) := by
  let W₀ : (Link4D N → G') → ℝ := fun U ↦ wilsonBoltzmann4D s β U * κ U
  have hWc : Continuous W₀ := (continuous_wilsonBoltzmann4D G' hs β).mul hκ
  have hWpos : ∀ U, 0 < W₀ U := fun U ↦ mul_pos (wilsonBoltzmann4D_pos s β U) (hκpos U)
  have hI₀ : ∫ U : Link4D N → G', dw₀ U ∂(linkHaar4D G' N) = 0 :=
    groupFlow_posWeight_deriv_integral_zero hTc hTmp hT0 hTadd hWc hWpos hdw_c hdw
  obtain ⟨Bf, hBf⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Link4D N → G'))).exists_bound_of_continuousOn
      hf.continuousOn
  let c₀ : ℝ := |Bf| + 1
  let f_pos : (Link4D N → G') → ℝ := fun U ↦ f U + c₀
  have hfpos_c : Continuous f_pos := hf.add continuous_const
  have hfpos_pos : ∀ U : Link4D N → G', 0 < f_pos U := fun U ↦ by
    have hb : |f U| ≤ Bf := by simpa [Real.norm_eq_abs] using hBf U (Set.mem_univ U)
    have habs : |f U| ≤ |Bf| := hb.trans (le_abs_self Bf)
    have hneg : -|Bf| ≤ f U := (neg_le_neg habs).trans (neg_abs_le (f U))
    dsimp [f_pos, c₀]; linarith
  let W₁ : (Link4D N → G') → ℝ := fun U ↦ W₀ U * f_pos U
  let dW₁ : (Link4D N → G') → ℝ := fun U ↦ dw₀ U * f_pos U + W₀ U * df₀ U
  have hdW₁ : ∀ U : Link4D N → G', HasDerivAt (fun r : ℝ ↦ W₁ (T r U)) (dW₁ U) 0 := fun U ↦ by
    have h1 := hdw U
    have h2 : HasDerivAt (fun r : ℝ ↦ f_pos (T r U)) (df₀ U) 0 := (hdf U).add_const c₀
    have hm := h1.mul h2
    rw [hT0 U] at hm
    exact hm
  have hI₁ : ∫ U : Link4D N → G', dW₁ U ∂(linkHaar4D G' N) = 0 :=
    groupFlow_posWeight_deriv_integral_zero hTc hTmp hT0 hTadd (hWc.mul hfpos_c)
      (fun U ↦ mul_pos (hWpos U) (hfpos_pos U))
      ((hdw_c.mul hfpos_c).add (hWc.mul hdf_c)) hdW₁
  have hint_a : Integrable (fun U : Link4D N → G' ↦ dw₀ U * f U + W₀ U * df₀ U)
      (linkHaar4D G' N) :=
    ((hdw_c.mul hf).add (hWc.mul hdf_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun U : Link4D N → G' ↦ c₀ * dw₀ U) (linkHaar4D G' N) :=
    (continuous_const.mul hdw_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : dW₁ = fun U ↦ (dw₀ U * f U + W₀ U * df₀ U) + c₀ * dw₀ U := by
    funext U; dsimp [dW₁, f_pos]; ring
  rw [hsplit, integral_add hint_a hint_b, integral_const_mul, hI₀, mul_zero, add_zero] at hI₁
  have hint_l : Integrable (fun U : Link4D N → G' ↦ W₀ U * df₀ U) (linkHaar4D G' N) :=
    (hWc.mul hdf_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun U : Link4D N → G' ↦ dw₀ U * f U) (linkHaar4D G' N) :=
    (hdw_c.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm_fn : (fun U : Link4D N → G' ↦ dw₀ U * f U + W₀ U * df₀ U) =
      fun U ↦ W₀ U * df₀ U + dw₀ U * f U := funext fun _ ↦ add_comm _ _
  rw [hcomm_fn, integral_add hint_l hint_r] at hI₁
  have heq_int : (∫ U : Link4D N → G', wilsonBoltzmann4D s β U * (κ U * df₀ U)
        ∂(linkHaar4D G' N)) =
      ∫ U : Link4D N → G', wilsonBoltzmann4D s β U * (κ U * (f U * -S U))
        ∂(linkHaar4D G' N) := by
    have hl : (fun U : Link4D N → G' ↦ wilsonBoltzmann4D s β U * (κ U * df₀ U)) =
        fun U ↦ W₀ U * df₀ U := funext fun U ↦ by dsimp [W₀]; ring
    have hr : (fun U : Link4D N → G' ↦ wilsonBoltzmann4D s β U * (κ U * (f U * -S U))) =
        fun U ↦ -(dw₀ U * f U) := funext fun U ↦ by rw [hscore U]; ring
    rw [hl, hr, integral_neg]
    linarith [hI₁]
  unfold softFibreMean ymExpect4D
  rw [heq_int]

/-- **`CMCR1` (`groupFlow_softFibreMean_cramerRao`).**
    Cramér–Rao variance lower bound along any continuous one-parameter group of `linkHaar4D`-
    preserving configuration homeomorphisms. -/
theorem groupFlow_softFibreMean_cramerRao
    {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [T2Space G'] [SecondCountableTopology G']
    [MeasurableSpace G'] [BorelSpace G']
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G' → ℝ} (hs : Continuous s) (β : ℝ)
    {T : ℝ → (Link4D N → G') → (Link4D N → G')} (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k) (linkHaar4D G' N) (linkHaar4D G' N))
    (hT0 : ∀ U, T 0 U = U)
    (hTadd : ∀ (k r : ℝ) (U : Link4D N → G'), T (k + r) U = T r (T k U))
    {κ p S dw₀ dp₀ : (Link4D N → G') → ℝ} (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U)
    (hp : Continuous p) (hS : Continuous S) (hdw_c : Continuous dw₀) (hdp_c : Continuous dp₀)
    (hdw : ∀ U, HasDerivAt (fun r : ℝ ↦ wilsonBoltzmann4D s β (T r U) * κ (T r U)) (dw₀ U) 0)
    (hdp : ∀ U, HasDerivAt (fun r : ℝ ↦ p (T r U)) (dp₀ U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D s β U * κ U * S U) :
    softFibreMean G' s β κ dp₀ ^ 2 ≤
      softFibreVar G' s β κ p * softFibreMean G' s β κ (fun U ↦ S U ^ 2) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = softFibreMean G' s β κ p := ⟨_, rfl⟩
  have hD : 0 < ymExpect4D G' s β N κ := ymExpect4D_pos_of_pos hs β hκ hκpos
  have hDne : ymExpect4D G' s β N κ ≠ 0 := hD.ne'
  have hpm : Continuous fun U : Link4D N → G' ↦ p U - m := hp.sub continuous_const
  have hsd := groupFlow_softFibreMean_deriv_eq hs β hTc hTmp hT0 hTadd
    (f := fun U ↦ p U - m) (S := S) hκ hκpos hpm hdw_c hdp_c hdw
    (fun U ↦ (hdp U).sub_const m) hscore
  have hcs := softFibreMean_cauchy_schwarz hs β hκ hκpos hpm (H := fun U ↦ -S U) hS.neg
  have hκp : Continuous fun U : Link4D N → G' ↦ κ U * p U := hκ.mul hp
  have hκp2 : Continuous fun U : Link4D N → G' ↦ κ U * p U ^ 2 := hκ.mul (hp.pow 2)
  have hfun : (fun U : Link4D N → G' ↦ κ U * (p U - m) ^ 2) =
      fun U ↦ (κ U * p U ^ 2 - 2 * m * (κ U * p U)) + m ^ 2 * κ U := funext fun _ ↦ by ring
  have e1 : ymExpect4D G' s β N
        (fun U ↦ (κ U * p U ^ 2 - 2 * m * (κ U * p U)) + m ^ 2 * κ U) =
      ymExpect4D G' s β N (fun U ↦ κ U * p U ^ 2 - 2 * m * (κ U * p U)) +
        ymExpect4D G' s β N (fun U ↦ m ^ 2 * κ U) :=
    WilsonTimeSymmetries4D.ymExpect4D_add G' hs β N
      (hκp2.sub (continuous_const.mul hκp)) (continuous_const.mul hκ)
  have e2 : ymExpect4D G' s β N (fun U ↦ κ U * p U ^ 2 - 2 * m * (κ U * p U)) =
      ymExpect4D G' s β N (fun U ↦ κ U * p U ^ 2) -
        ymExpect4D G' s β N (fun U ↦ 2 * m * (κ U * p U)) :=
    WilsonTimeSymmetries4D.ymExpect4D_sub G' hs β N hκp2 (continuous_const.mul hκp)
  have e3 : ymExpect4D G' s β N (fun U ↦ 2 * m * (κ U * p U)) =
      2 * m * ymExpect4D G' s β N (fun U ↦ κ U * p U) :=
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G' s β N (2 * m) _
  have e4 : ymExpect4D G' s β N (fun U ↦ m ^ 2 * κ U) = m ^ 2 * ymExpect4D G' s β N κ :=
    WilsonTimeSymmetries4D.ymExpect4D_const_mul G' s β N (m ^ 2) κ
  have hm' : m = ymExpect4D G' s β N (fun U ↦ κ U * p U) / ymExpect4D G' s β N κ := hm
  have hvar : softFibreMean G' s β κ (fun U ↦ (p U - m) ^ 2) = softFibreVar G' s β κ p := by
    unfold softFibreVar softFibreMean
    rw [hfun, e1, e2, e3, e4, hm']
    field_simp
    ring
  have hneg : (fun U : Link4D N → G' ↦ (-S U) ^ 2) = fun U ↦ S U ^ 2 := funext fun _ ↦ by ring
  rw [hvar, hneg] at hcs
  rw [hsd]
  exact hcs

/-- **`CMCR1` (`skewLinkField`).**
    Configuration-dependent turn field concentrated on link `e₀`: `oneParam L (Z U) s` at `e₀`
    and `1` on every link `e ≠ e₀`. -/
def skewLinkField {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (Z : (Link4D N → carrierRange L) → rangeTangent L)
    (s : ℝ) (U : Link4D N → carrierRange L) : Link4D N → carrierRange L :=
  fun e ↦ if e = e₀ then oneParam L (Z U) s else 1

/-- **`CMCR1` (`skewLinkFlow`).**
    Configuration-adapted single-link right flow `U ↦ configRightMul (skewLinkField L e₀ Z s U) U`.
    When `Z` does not read `U e₀`, this is an exact `linkHaar4D`-preserving one-parameter group. -/
def skewLinkFlow {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (Z : (Link4D N → carrierRange L) → rangeTangent L)
    (s : ℝ) (U : Link4D N → carrierRange L) : Link4D N → carrierRange L :=
  configRightMul (skewLinkField L e₀ Z s U) U

/-- **`CMCR1` (`skewLinkFlow_zero`).** At `s = 0`, `skewLinkFlow` is the identity map. -/
theorem skewLinkFlow_zero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (Z : (Link4D N → carrierRange L) → rangeTangent L)
    (U : Link4D N → carrierRange L) :
    skewLinkFlow L e₀ Z 0 U = U := by
  funext e
  change U e * (if e = e₀ then oneParam L (Z U) 0 else 1) = U e
  by_cases h : e = e₀
  · rw [ite_eq_left h, oneParam_zero, mul_one]
  · rw [ite_eq_right h, mul_one]

/-- **`CMCR1` (`Z_skewLinkFlow_eq`).**
    If `Z` does not read `U e₀`, then `Z` is invariant along its own `skewLinkFlow`. -/
theorem Z_skewLinkFlow_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    (s : ℝ) (U : Link4D N → carrierRange L) :
    Z (skewLinkFlow L e₀ Z s U) = Z U := by
  refine hZ _ _ fun e he ↦ ?_
  change U e * (if e = e₀ then oneParam L (Z U) s else 1) = U e
  rw [ite_eq_right he, mul_one]

/-- **`CMCR1` (`skewLinkFlow_add`).**
    When `Z` does not read `U e₀`, `skewLinkFlow` satisfies the exact one-parameter group law
    `skewLinkFlow L e₀ Z (k + r) U = skewLinkFlow L e₀ Z r (skewLinkFlow L e₀ Z k U)`. -/
theorem skewLinkFlow_add {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    (k r : ℝ) (U : Link4D N → carrierRange L) :
    skewLinkFlow L e₀ Z (k + r) U = skewLinkFlow L e₀ Z r (skewLinkFlow L e₀ Z k U) := by
  have hZk : Z (skewLinkFlow L e₀ Z k U) = Z U := Z_skewLinkFlow_eq L e₀ hZ k U
  funext e
  by_cases h : e = e₀
  · subst h
    change U e * (if e = e then oneParam L (Z U) (k + r) else 1) =
      (U e * (if e = e then oneParam L (Z U) k else 1)) *
        (if e = e then oneParam L (Z (skewLinkFlow L e Z k U)) r else 1)
    simp only [↓reduceIte, hZk, oneParam_add, mul_assoc]
  · change U e * (if e = e₀ then oneParam L (Z U) (k + r) else 1) =
      (U e * (if e = e₀ then oneParam L (Z U) k else 1)) *
        (if e = e₀ then oneParam L (Z (skewLinkFlow L e₀ Z k U)) r else 1)
    simp only [h, ↓reduceIte, mul_one]

private lemma continuous_oneParam_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (s : ℝ) :
    Continuous fun X : rangeTangent L ↦ oneParam L X s := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  change Continuous fun X : rangeTangent L ↦ NormedSpace.exp (s • X.1)
  have hsm : Continuous fun X : rangeTangent L ↦ s • X.1 :=
    (continuous_const : Continuous fun _ : rangeTangent L ↦ s).smul continuous_subtype_val
  exact continuous_matrix_exp.comp hsm

/-- **`CMCR1` (`continuous_skewLinkFlow`).**
    If `Z` is continuous, `skewLinkFlow L e₀ Z s` is continuous on `Link4D N → carrierRange L`. -/
theorem continuous_skewLinkFlow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ}
    (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z) (s : ℝ) :
    Continuous (skewLinkFlow L e₀ Z s) := by
  refine continuous_pi fun e ↦ (continuous_apply e).mul ?_
  by_cases h : e = e₀
  · have hfn : (fun U : Link4D N → carrierRange L ↦ skewLinkField L e₀ Z s U e) =
        fun U ↦ oneParam L (Z U) s := funext fun U ↦ by simp [skewLinkField, h]
    rw [hfn]
    exact (continuous_oneParam_left L s).comp hZc
  · have hfn : (fun U : Link4D N → carrierRange L ↦ skewLinkField L e₀ Z s U e) =
        fun _ ↦ (1 : carrierRange L) := funext fun U ↦ by simp [skewLinkField, h]
    rw [hfn]
    exact continuous_const

/-- **`CMCR1` (`measurePreserving_skewLinkFlow`).**
    If `Z` is continuous and does not read `U e₀`, `skewLinkFlow L e₀ Z s` preserves
    `linkHaar4D (carrierRange L) N`. -/
theorem measurePreserving_skewLinkFlow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z)
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    (s : ℝ) :
    MeasurePreserving (skewLinkFlow L e₀ Z s)
      (linkHaar4D (carrierRange L) N) (linkHaar4D (carrierRange L) N) := by
  have hΦc : Continuous (skewLinkField L e₀ Z s) := by
    refine continuous_pi fun e ↦ ?_
    by_cases h : e = e₀
    · have hfn : (fun U : Link4D N → carrierRange L ↦ skewLinkField L e₀ Z s U e) =
          fun U ↦ oneParam L (Z U) s := funext fun U ↦ by simp [skewLinkField, h]
      rw [hfn]
      exact (continuous_oneParam_left L s).comp hZc
    · have hfn : (fun U : Link4D N → carrierRange L ↦ skewLinkField L e₀ Z s U e) =
          fun _ ↦ (1 : carrierRange L) := funext fun U ↦ by simp [skewLinkField, h]
      rw [hfn]
      exact continuous_const
  refine measurePreserving_skewRightMul_linkHaar4D (p := fun e ↦ e ≠ e₀) hΦc
    (fun U e he ↦ ?_) (fun U U' h ↦ ?_)
  · simp [skewLinkField, he]
  · funext e
    simp only [skewLinkField, hZ U U' h]

/-- **`CMCR1` (`skewLinkFlow_softFibreMean_deriv_eq`).**
    Exact zero-divergence Schwinger–Dyson identity along `skewLinkFlow L e₀ Z`. -/
theorem skewLinkFlow_softFibreMean_deriv_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z)
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    {κ f S dw₀ df₀ : (Link4D N → carrierRange L) → ℝ}
    (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) (hf : Continuous f)
    (hdw_c : Continuous dw₀) (hdf_c : Continuous df₀)
    (hdw : ∀ U, HasDerivAt
      (fun r : ℝ ↦ wilsonBoltzmann4D (matrixPlaq L) β (skewLinkFlow L e₀ Z r U) *
        κ (skewLinkFlow L e₀ Z r U)) (dw₀ U) 0)
    (hdf : ∀ U, HasDerivAt (fun r : ℝ ↦ f (skewLinkFlow L e₀ Z r U)) (df₀ U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D (matrixPlaq L) β U * κ U * S U) :
    softFibreMean (carrierRange L) (matrixPlaq L) β κ df₀ =
      softFibreMean (carrierRange L) (matrixPlaq L) β κ (fun U ↦ f U * -S U) :=
  groupFlow_softFibreMean_deriv_eq (continuous_matrixPlaq L) β
    (continuous_skewLinkFlow L e₀ hZc) (measurePreserving_skewLinkFlow L e₀ hZc hZ)
    (skewLinkFlow_zero L e₀ Z) (skewLinkFlow_add L e₀ hZ)
    hκ hκpos hf hdw_c hdf_c hdw hdf hscore

/-- **`CMCR1` (`skewLinkFlow_softFibreMean_cramerRao`).**
    Cramér–Rao variance lower bound along `skewLinkFlow L e₀ Z`. -/
theorem skewLinkFlow_softFibreMean_cramerRao
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z)
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    {κ p S dw₀ dp₀ : (Link4D N → carrierRange L) → ℝ}
    (hκ : Continuous κ) (hκpos : ∀ U, 0 < κ U) (hp : Continuous p) (hS : Continuous S)
    (hdw_c : Continuous dw₀) (hdp_c : Continuous dp₀)
    (hdw : ∀ U, HasDerivAt
      (fun r : ℝ ↦ wilsonBoltzmann4D (matrixPlaq L) β (skewLinkFlow L e₀ Z r U) *
        κ (skewLinkFlow L e₀ Z r U)) (dw₀ U) 0)
    (hdp : ∀ U, HasDerivAt (fun r : ℝ ↦ p (skewLinkFlow L e₀ Z r U)) (dp₀ U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D (matrixPlaq L) β U * κ U * S U) :
    softFibreMean (carrierRange L) (matrixPlaq L) β κ dp₀ ^ 2 ≤
      softFibreVar (carrierRange L) (matrixPlaq L) β κ p *
        softFibreMean (carrierRange L) (matrixPlaq L) β κ (fun U ↦ S U ^ 2) :=
  groupFlow_softFibreMean_cramerRao (continuous_matrixPlaq L) β
    (continuous_skewLinkFlow L e₀ hZc) (measurePreserving_skewLinkFlow L e₀ hZc hZ)
    (skewLinkFlow_zero L e₀ Z) (skewLinkFlow_add L e₀ hZ)
    hκ hκpos hp hS hdw_c hdp_c hdw hdp hscore

/-- **`CMCR1` (`selfReading_skewLinkFlow_breaks_invariance_foil`).**
    Foil 1A: when `Z` reads `U e₀` itself, `Z` ceases to be invariant along `skewLinkFlow L e₀ Z`
    on every compact connected simple Lie group `(G, L)`. -/
theorem selfReading_skewLinkFlow_breaks_invariance_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e₀ : Link4D N) :
    ∃ (Z : (Link4D N → carrierRange L) → rangeTangent L) (s : ℝ)
      (U : Link4D N → carrierRange L),
      Continuous Z ∧ Z (skewLinkFlow L e₀ Z s U) ≠ Z U := by
  have hdim : 0 < lieDim L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  let i₀ : Fin (lieDim L) := ⟨0, hdim⟩
  let e_gen : rangeTangent L := canonicalLieBasis L i₀
  have hnorm1 : frobNorm e_gen.1 = 1 := (isFrobOrthonormal_canonicalLieBasis L).1 i₀
  have he_ne : e_gen ≠ 0 := by
    intro h0
    have hn : frobNorm e_gen.1 = 0 := by rw [h0]; exact frobNorm_zero
    linarith
  let Z : (Link4D N → carrierRange L) → rangeTangent L :=
    fun U ↦ (1 + trPair L e_gen.1ᴴ (U e₀)) • e_gen
  have hZc : Continuous Z :=
    (continuous_const.add ((continuous_trPair L e_gen.1ᴴ).comp (continuous_apply e₀))).smul
      continuous_const
  let U₀ : Link4D N → carrierRange L := fun _ ↦ 1
  have htr0 : trPair L e_gen.1ᴴ 1 = 0 := by
    unfold trPair
    have h1 : (1 : carrierRange L).1.1 = 1 := rfl
    rw [h1, Matrix.mul_one, e_gen.2.1, Matrix.trace_neg, Complex.neg_re,
      re_trace_eq_zero_of_skew e_gen.2.1, neg_zero]
  have hZ0 : Z U₀ = e_gen := by
    dsimp [Z, U₀]; rw [htr0, add_zero, one_smul]
  have hd_f : HasDerivAt (fun s : ℝ ↦ trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s))
      1 0 := by
    have hd0 := hasDerivAt_trPair L e_gen.1ᴴ 1 e_gen 0
    refine hd0.congr_deriv ?_
    rw [oneParam_zero, mul_one]
    unfold trPair
    have h1 : (1 : carrierRange L).1.1 = 1 := rfl
    rw [h1, Matrix.mul_one, Matrix.trace_mul_comm e_gen.1 e_gen.1ᴴ]
    change frobInner e_gen.1 e_gen.1 = 1
    rw [frobInner_self_eq_frobNorm_sq, hnorm1, one_pow]
  have hex_s : ∃ s₀ : ℝ, trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s₀) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hfn : (fun s : ℝ ↦ trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s)) =
        fun _ ↦ 0 := funext hall0
    rw [hfn] at hd_f
    exact one_ne_zero (hd_f.unique (hasDerivAt_const 0 0))
  obtain ⟨s₀, hs₀⟩ := hex_s
  refine ⟨Z, s₀, U₀, hZc, ?_⟩
  intro heq
  have hflow : skewLinkFlow L e₀ Z s₀ U₀ e₀ = (1 : carrierRange L) * oneParam L e_gen s₀ := by
    change U₀ e₀ * (if e₀ = e₀ then oneParam L (Z U₀) s₀ else 1) = _
    simp [U₀, hZ0]
  have hsmul : (1 + trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s₀)) • e_gen =
      (1 : ℝ) • e_gen := by
    have h1 : Z (skewLinkFlow L e₀ Z s₀ U₀) =
        (1 + trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s₀)) • e_gen := by
      dsimp [Z]; rw [hflow]
    rw [← h1, heq, hZ0, one_smul]
  have hsub : trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s₀) • e_gen = 0 := by
    have h2 : ((1 + trPair L e_gen.1ᴴ ((1 : carrierRange L) * oneParam L e_gen s₀)) - 1) • e_gen =
        0 := by rw [sub_smul, hsmul, sub_self]
    simpa using h2
  exact hs₀ ((smul_eq_zero.mp hsub).resolve_right he_ne)

/-! ## Section 2 (`CMCR2`): Closed-Loop Side-Wall Holonomy Identity & Gauge-Covariant Torque -/

/-- **`CMCR2` (`sideWallFarLink`).**
    The non-tree far link `e_far = (blockSite4D (shiftSite4D X pq.1.1) (update ξ pq.1.1 false),
    pq.1.2)` traversed by a Class-1 side-wall fine plaquette (`ξ pq.1.1 = true`,
    `ξ pq.1.2 = false`). -/
def sideWallFarLink {Nc Nf : Fin 4 → ℕ} (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : Link4D Nf :=
  (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1) (Function.update ξ pq.1.1 false), pq.1.2)

/-- **`CMCR2` (`closedNearLoop`).**
    The closed loop `K̃_p(U) = F_3 * u_3⁻¹ * u_4⁻¹ * u_1 * F_1⁻¹` based at the far coarse site
    `dblSite4D (shiftSite4D X pq.1.1)` obtained after stripping `sideWallFarLink` via
    `farEdgeLoop`. -/
def closedNearLoop {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    (σ₀ : Equiv.Perm (Fin 4)) (U : Link4D Nf → G) (X : Site4D Nc)
    (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : G :=
  let a := pq.1.1
  let b := pq.1.2
  let η := Function.update ξ a false
  farTrans σ₀ U (X, a) (Function.update η b true) *
    (U (blockSite4D (Nf := Nf) X (Function.update ξ b true), a))⁻¹ *
    (U (blockSite4D (Nf := Nf) X ξ, b))⁻¹ *
    U (blockSite4D (Nf := Nf) X ξ, a) *
    (farTrans σ₀ U (X, a) η)⁻¹

/-- **`CMCR2` (`classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop`).**
    Exact closed-loop factorization of a side-wall plaquette (`ξ a = true`, `ξ b = false`) under
    `transMove` inside any class function `s`: `U (sideWallFarLink X ξ pq)` cancels out of the
    near-cell factor identically, leaving `s (K̃_p * W(X, a) * g_loop * W(X, a)⁻¹)`. -/
theorem classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {s : G → ℝ}
    (hs : ∀ x y : G, s (x * y) = s (y * x))
    (σ₀ : Equiv.Perm (Fin 4)) (W : Link4D Nc → G) (U : Link4D Nf → G)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false) :
    s (plaquetteHolonomy4D (transMove hNf σ₀ W U) (blockSite4D (Nf := Nf) X ξ, pq)) =
      s (closedNearLoop (Nf := Nf) σ₀ U X ξ pq *
          W (X, pq.1.1) *
          farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2 *
          (W (X, pq.1.1))⁻¹) := by
  have hp := plaquetteHolonomy4D_transMove_exitFst hNf σ₀ W U X ξ pq ha hb
  rw [hp]
  have h0 : plaquetteHolonomy4D U (blockSite4D (Nf := Nf) X ξ, pq) =
      U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
        U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
          (Function.update ξ pq.1.1 false), pq.1.2) *
        (U (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ := by
    change U (blockSite4D (Nf := Nf) X ξ, pq.1.1) *
        U (shiftSite4D (blockSite4D (Nf := Nf) X ξ) pq.1.1, pq.1.2) *
        (U (shiftSite4D (blockSite4D (Nf := Nf) X ξ) pq.1.2, pq.1.1))⁻¹ *
        (U (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ = _
    rw [shiftSite4D_blockSite4D_true_lbrc hNf X ha, shiftSite4D_blockSite4D_false_lbrc X hb]
  rw [h0]
  unfold closedNearLoop farEdgeLoop
  dsimp only
  set u1 := U (blockSite4D (Nf := Nf) X ξ, pq.1.1)
  set u2 := U (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
    (Function.update ξ pq.1.1 false), pq.1.2)
  set u3 := U (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1)
  set u4 := U (blockSite4D (Nf := Nf) X ξ, pq.1.2)
  set f1 := farTrans σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false)
  set f3 := farTrans σ₀ U (X, pq.1.1)
    (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true)
  set w := W (X, pq.1.1)
  have hconj : ∀ C H : G, s (C⁻¹ * H * C) = s H := fun C H ↦ by
    rw [hs (C⁻¹ * H) C, mul_inv_cancel_left]
  rw [← hconj (u4 * u3 * f3⁻¹)
    (u1 * f1⁻¹ * (w * (f1 * u2 * f3⁻¹) * w⁻¹ * (f1 * u2 * f3⁻¹)⁻¹) * (u1 * f1⁻¹)⁻¹ *
      (u1 * u2 * u3⁻¹ * u4⁻¹))]
  congr 1
  group

private lemma blockSiteEquiv_symm_blockSite4D {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : Site4D Nc) (ω : Fin 4 → Bool) :
    (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) w ω) = (w, ω) :=
  (blockSiteEquiv hNf).symm_apply_apply (w, ω)

private lemma blockSite4D_inj {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {w₁ w₂ : Site4D Nc} {ω₁ ω₂ : Fin 4 → Bool}
    (h : blockSite4D (Nf := Nf) w₁ ω₁ = blockSite4D (Nf := Nf) w₂ ω₂) :
    (w₁, ω₁) = (w₂, ω₂) := by
  have h1 := congrArg (blockSiteEquiv hNf).symm h
  rwa [blockSiteEquiv_symm_blockSite4D hNf, blockSiteEquiv_symm_blockSite4D hNf] at h1

private lemma condStepHol_congr_off {G : Type*} [One G] {Nf : Fin 4 → ℕ}
    {U U' : Link4D Nf → G} {e₀ : Link4D Nf} (hU : ∀ e ≠ e₀, U e = U' e)
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) (hne : b = true → (y, ν) ≠ e₀) :
    condStepHol U y ν b = condStepHol U' y ν b := by
  cases b
  · rfl
  · change U (y, ν) = U' (y, ν)
    exact hU (y, ν) (hne rfl)

private lemma farTrans_congr_of_dir_false {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ}
    (σ₀ : Equiv.Perm (Fin 4)) {U U' : Link4D Nf → G} (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (b : Fin 4) (hb : η b = false) {y_far : Site4D Nf}
    (hU : ∀ e ≠ (y_far, b), U e = U' e) :
    farTrans σ₀ U ℓ η = farTrans σ₀ U' ℓ η := by
  unfold farTrans fwdTransPath
  dsimp only
  have hstep : ∀ (y : Site4D Nf) (i : Fin 4),
      condStepHol U y (σ₀ i) (η (σ₀ i)) = condStepHol U' y (σ₀ i) (η (σ₀ i)) := by
    intro y i
    refine condStepHol_congr_off hU y (σ₀ i) (η (σ₀ i)) fun ht ↦ ?_
    intro heq
    have hdir : σ₀ i = b := (Prod.ext_iff.mp heq).2
    rw [hdir, hb] at ht
    exact Bool.false_ne_true ht
  rw [hstep _ 0, hstep _ 1, hstep _ 2, hstep _ 3]

private lemma farTrans_update_true_congr_of_perm_zero {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (σ₀ : Equiv.Perm (Fin 4)) {U U' : Link4D Nf → G} (ℓ : Link4D Nc)
    (η : Fin 4 → Bool) (b : Fin 4) (hσ0 : σ₀ 0 = b)
    (hη_active : ∃ c : Fin 4, η c = true)
    (hU : ∀ e ≠ (blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η, b), U e = U' e) :
    farTrans σ₀ U ℓ (Function.update η b true) =
      farTrans σ₀ U' ℓ (Function.update η b true) := by
  obtain ⟨c, hc⟩ := hη_active
  unfold farTrans fwdTransPath
  dsimp only
  have h0 : condStepHol U (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ₀ 0)
        (Function.update η b true (σ₀ 0)) =
      condStepHol U' (dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2)) (σ₀ 0)
        (Function.update η b true (σ₀ 0)) := by
    refine condStepHol_congr_off hU _ _ _ fun _ heq ↦ ?_
    have hsite : dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) =
        blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) η := (Prod.ext_iff.mp heq).1
    have hzero : dblSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) =
        blockSite4D (Nf := Nf) (shiftSite4D ℓ.1 ℓ.2) (fun _ ↦ false) := by
      unfold blockSite4D
      have hfo : fineOffset (Nf := Nf) (fun _ ↦ false) = 0 := by
        funext μ; simp [fineOffset, boolStep]
      rw [hfo, add_zero]
    rw [hzero] at hsite
    have hinj := blockSite4D_inj hNf hsite
    have hfun : (fun _ : Fin 4 ↦ false) = η := (Prod.ext_iff.mp hinj).2
    have hfc := congrFun hfun c
    rw [hc] at hfc
    exact Bool.false_ne_true hfc
  have hrest : ∀ (y : Site4D Nf) (i : Fin 4), i ≠ 0 →
      condStepHol U y (σ₀ i) (Function.update η b true (σ₀ i)) =
        condStepHol U' y (σ₀ i) (Function.update η b true (σ₀ i)) := by
    intro y i hi
    refine condStepHol_congr_off hU y (σ₀ i) _ fun _ heq ↦ ?_
    have hdir : σ₀ i = b := (Prod.ext_iff.mp heq).2
    rw [← hσ0] at hdir
    exact hi (σ₀.injective hdir)
  rw [h0, hrest _ 1 (by decide), hrest _ 2 (by decide), hrest _ 3 (by decide)]

/-- **`CMCR2` (`closedNearLoop_indep_of_sideWallFarLink`).**
    Whenever `σ₀ 0 = pq.1.2` and `η = update ξ pq.1.1 false` has at least one active transverse
    bit (`ξ pq.1.2 = false`), `closedNearLoop σ₀ U X ξ pq` does not read
    `U (sideWallFarLink X ξ pq)`. -/
theorem closedNearLoop_indep_of_sideWallFarLink
    {G : Type*} [Group G] {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    {U U' : Link4D Nf → G} (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false) (hσ0 : σ₀ 0 = pq.1.2)
    (hη_active : ∃ c : Fin 4, Function.update ξ pq.1.1 false c = true)
    (hU : ∀ e ≠ sideWallFarLink (Nf := Nf) X ξ pq, U e = U' e) :
    closedNearLoop (Nf := Nf) σ₀ U X ξ pq = closedNearLoop (Nf := Nf) σ₀ U' X ξ pq := by
  have hne_ab : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hηb : Function.update ξ pq.1.1 false pq.1.2 = false := by
    rw [Function.update_of_ne hne_ab.symm, hb]
  have hf1 : farTrans σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) =
      farTrans σ₀ U' (X, pq.1.1) (Function.update ξ pq.1.1 false) :=
    farTrans_congr_of_dir_false σ₀ (X, pq.1.1) _ pq.1.2 hηb hU
  have hf3 : farTrans σ₀ U (X, pq.1.1)
        (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true) =
      farTrans σ₀ U' (X, pq.1.1)
        (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true) :=
    farTrans_update_true_congr_of_perm_zero hNf σ₀ (X, pq.1.1) _ pq.1.2 hσ0 hη_active hU
  have hu1 : U (blockSite4D (Nf := Nf) X ξ, pq.1.1) =
      U' (blockSite4D (Nf := Nf) X ξ, pq.1.1) :=
    hU _ fun heq ↦ hne_ab (Prod.ext_iff.mp heq).2
  have hu3 : U (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1) =
      U' (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1) :=
    hU _ fun heq ↦ hne_ab (Prod.ext_iff.mp heq).2
  have hu4 : U (blockSite4D (Nf := Nf) X ξ, pq.1.2) =
      U' (blockSite4D (Nf := Nf) X ξ, pq.1.2) := by
    refine hU _ fun heq ↦ ?_
    have hsite := blockSite4D_inj hNf (Prod.ext_iff.mp heq).1
    have hoff : ξ = Function.update ξ pq.1.1 false := (Prod.ext_iff.mp hsite).2
    have hbit := congrFun hoff pq.1.1
    rw [ha, Function.update_self] at hbit
    cases hbit
  unfold closedNearLoop
  dsimp only
  rw [hf3, hu3, hu4, hu1, hf1]

/-- **`CMCR2` (`adjointConjTangent`).**
    Adjoint action `Ad_g(Y) = g Y gᴴ ∈ rangeTangent L` on the carrier Lie algebra. -/
def adjointConjTangent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g : carrierRange L) (Y : rangeTangent L) :
    rangeTangent L :=
  ⟨g.1.1 * Y.1 * g.1.1ᴴ, lieTangent_ad_mem g.2 Y.2⟩

private lemma carrierRange_inv_val
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g : carrierRange L) :
    (g⁻¹).1.1 = g.1.1ᴴ := by
  have hmul : (g⁻¹).1.1 * g.1.1 = 1 := by
    change ((g⁻¹ * g : carrierRange L)).1.1 = 1
    rw [inv_mul_cancel]
    rfl
  have hu : g.1.1 * g.1.1ᴴ = 1 := unitary_mul_conjTranspose_self g.1
  calc (g⁻¹).1.1 = (g⁻¹).1.1 * (g.1.1 * g.1.1ᴴ) := by rw [hu, Matrix.mul_one]
    _ = ((g⁻¹).1.1 * g.1.1) * g.1.1ᴴ := by rw [Matrix.mul_assoc]
    _ = g.1.1ᴴ := by rw [hmul, Matrix.one_mul]

private lemma unitary_conj_pow {d : ℕ} {U A : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * Uᴴ = 1) (hUh : Uᴴ * U = 1) :
    ∀ n : ℕ, (Uᴴ * A * U) ^ n = Uᴴ * A ^ n * U
  | 0 => by simp [hUh]
  | n + 1 => by
      rw [pow_succ, unitary_conj_pow hU hUh n]
      calc (Uᴴ * A ^ n * U) * (Uᴴ * A * U)
          = Uᴴ * A ^ n * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * A ^ (n + 1) * U := by
            rw [hU, Matrix.mul_one, pow_succ]
            simp only [Matrix.mul_assoc]

private lemma conj_oneParam_adjointConjTangent_inv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (g : carrierRange L) (Y : rangeTangent L) (s : ℝ) :
    g * oneParam L (adjointConjTangent L g⁻¹ Y) s * g⁻¹ = oneParam L Y s := by
  let Z : rangeTangent L := adjointConjTangent L g⁻¹ Y
  have hinv : (g⁻¹).1.1 = g.1.1ᴴ := carrierRange_inv_val L g
  have hgh : g.1.1 * g.1.1ᴴ = 1 := unitary_mul_conjTranspose_self g.1
  have hhg : g.1.1ᴴ * g.1.1 = 1 := unitary_conjTranspose_mul_self g.1
  have hZ_val : s • Z.1 = g.1.1ᴴ * (s • Y.1) * g.1.1 := by
    change s • ((g⁻¹).1.1 * Y.1 * ((g⁻¹).1.1)ᴴ) = g.1.1ᴴ * (s • Y.1) * g.1.1
    rw [hinv, Matrix.conjTranspose_conjTranspose,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  let conjHom : Matrix (Fin L.repDim) (Fin L.repDim) ℂ →+
      Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    { toFun := fun M ↦ g.1.1 * M * g.1.1ᴴ
      map_zero' := by simp
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hc_hom : Continuous conjHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hsum1 := (matrix_exp_hasSum (g.1.1ᴴ * (s • Y.1) * g.1.1)).map conjHom hc_hom
  have hterm : (conjHom ∘ fun n : ℕ ↦
        ((Nat.factorial n : ℚ)⁻¹) • (g.1.1ᴴ * (s • Y.1) * g.1.1) ^ n) =
      fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹) • (s • Y.1) ^ n := by
    funext n
    change g.1.1 * (((Nat.factorial n : ℚ)⁻¹) • (g.1.1ᴴ * (s • Y.1) * g.1.1) ^ n) * g.1.1ᴴ = _
    rw [unitary_conj_pow hgh hhg n, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    congr 1
    calc g.1.1 * (g.1.1ᴴ * (s • Y.1) ^ n * g.1.1) * g.1.1ᴴ
        = (g.1.1 * g.1.1ᴴ) * (s • Y.1) ^ n * (g.1.1 * g.1.1ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = (s • Y.1) ^ n := by rw [hgh, Matrix.one_mul, Matrix.mul_one]
  rw [hterm] at hsum1
  have hexp_eq : g.1.1 * NormedSpace.exp (g.1.1ᴴ * (s • Y.1) * g.1.1) * g.1.1ᴴ =
      NormedSpace.exp (s • Y.1) :=
    hsum1.unique (matrix_exp_hasSum (s • Y.1))
  apply Subtype.ext
  apply Subtype.ext
  change g.1.1 * NormedSpace.exp (s • Z.1) * (g⁻¹).1.1 = NormedSpace.exp (s • Y.1)
  rw [hinv, hZ_val]
  exact hexp_eq

/-- **`CMCR2` (`farEdgeLoop_skewLinkFlow_eq`).**
    Under `skewLinkFlow` on `sideWallFarLink X ξ pq` with generator
    `U ↦ adjointConjTangent L (F_3 U)⁻¹ (Y U)`, the far transport `F_3` cancels identically and
    `farEdgeLoop` multiplies on the right by `oneParam L (Y U) s`. -/
theorem farEdgeLoop_skewLinkFlow_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (hb : ξ pq.1.2 = false) (hσ0 : σ₀ 0 = pq.1.2)
    (hη_active : ∃ c : Fin 4, Function.update ξ pq.1.1 false c = true)
    (Y : (Link4D Nf → carrierRange L) → rangeTangent L)
    (s : ℝ) (U : Link4D Nf → carrierRange L) :
    let a := pq.1.1
    let b := pq.1.2
    let η := Function.update ξ a false
    let F₃ : (Link4D Nf → carrierRange L) → carrierRange L :=
      fun U' ↦ farTrans σ₀ U' (X, a) (Function.update η b true)
    let Z : (Link4D Nf → carrierRange L) → rangeTangent L :=
      fun U' ↦ adjointConjTangent L (F₃ U')⁻¹ (Y U')
    farEdgeLoop σ₀ (skewLinkFlow L (sideWallFarLink (Nf := Nf) X ξ pq) Z s U) (X, a) η b =
      farEdgeLoop σ₀ U (X, a) η b * oneParam L (Y U) s := by
  intro a b η F₃ Z
  have hne_ab : a ≠ b := ne_of_lt pq.2
  have hηb : η b = false := by
    dsimp [η, a, b]; rw [Function.update_of_ne hne_ab.symm, hb]
  let e_far := sideWallFarLink (Nf := Nf) X ξ pq
  let U' := skewLinkFlow L e_far Z s U
  have hU_off : ∀ e ≠ e_far, U' e = U e := fun e he ↦ by
    change U e * (if e = e_far then oneParam L (Z U) s else 1) = U e
    rw [ite_eq_right he, mul_one]
  have hf1 : farTrans σ₀ U' (X, a) η = farTrans σ₀ U (X, a) η :=
    farTrans_congr_of_dir_false σ₀ (X, a) η b hηb hU_off
  have hf3 : F₃ U' = F₃ U :=
    farTrans_update_true_congr_of_perm_zero hNf σ₀ (X, a) η b hσ0 hη_active hU_off
  have hue : U' e_far = U e_far * oneParam L (Z U) s := by
    change U e_far * (if e_far = e_far then oneParam L (Z U) s else 1) = _
    simp
  unfold farEdgeLoop
  change farTrans σ₀ U' (X, a) η * U' e_far * (F₃ U')⁻¹ =
    (farTrans σ₀ U (X, a) η * U e_far * (F₃ U)⁻¹) * oneParam L (Y U) s
  rw [hf1, hf3, hue]
  calc farTrans σ₀ U (X, a) η * (U e_far * oneParam L (Z U) s) * (F₃ U)⁻¹
      = (farTrans σ₀ U (X, a) η * U e_far * (F₃ U)⁻¹) *
          (F₃ U * oneParam L (Z U) s * (F₃ U)⁻¹) := by group
    _ = (farTrans σ₀ U (X, a) η * U e_far * (F₃ U)⁻¹) * oneParam L (Y U) s := by
          dsimp [Z]
          rw [conj_oneParam_adjointConjTangent_inv L (F₃ U) (Y U) s]

/-- **`CMCR2` (`coarseOneLinkCurve`).**
    Coarse turn curve equal to `oneParam L X_gen τ` at `ℓ₀` and `1` elsewhere. -/
def coarseOneLinkCurve
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc : Fin 4 → ℕ}
    (ℓ₀ : Link4D Nc) (X_gen : rangeTangent L) (τ : ℝ) : Link4D Nc → carrierRange L :=
  Function.update (fun _ ↦ 1) ℓ₀ (oneParam L X_gen τ)

/-- **`CMCR2` (`sideWallPlaqTorque`).**
    Exact `τ = 0` first-order co-moving plaquette potential derivative `J₁(p)(U)` of
    `-β * matrixPlaq L (plaquetteHolonomy4D (transMove ...))` on a Class-1 side-wall plaquette:
    `β * trPair L (X_gen.1 * K̃_p.1.1 - K̃_p.1.1 * X_gen.1) g_loop`. -/
def sideWallPlaqTorque
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (β : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (X_gen : rangeTangent L)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (U : Link4D Nf → carrierRange L) : ℝ :=
  let K := (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1
  let g_loop := farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2
  β * trPair L (X_gen.1 * K - K * X_gen.1) g_loop

private def singleMat {d : ℕ} (j i : Fin d) (c : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r s ↦ if r = j ∧ s = i then c else 0

private lemma trace_singleMat_mul {d : ℕ} (j i : Fin d) (c : ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (singleMat j i c * M) = c * M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, singleMat, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs; simp [hs]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro r _ hr; refine Finset.sum_eq_zero fun s _ ↦ ?_; simp [hr]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma hasDerivAt_exp_entry_zero {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i j) (X i j) 0 := by
  have hre : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • X) i j).re) (X i j).re 0 := by
    have h0 := hasDerivAt_re_trace_mul_exp (singleMat j i 1) X 0
    have hfn : (fun t : ℝ ↦ (Matrix.trace (singleMat j i 1 * NormedSpace.exp (t • X))).re) =
        fun t : ℝ ↦ (NormedSpace.exp (t • X) i j).re := by
      funext t; rw [trace_singleMat_mul, one_mul]
    have hval : (Matrix.trace (X * singleMat j i 1 * NormedSpace.exp ((0 : ℝ) • X))).re =
        (X i j).re := by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
        Matrix.trace_mul_comm X (singleMat j i 1), trace_singleMat_mul, one_mul]
    rwa [hfn, hval] at h0
  have him : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • X) i j).im) (X i j).im 0 := by
    have h0 := hasDerivAt_re_trace_mul_exp (singleMat j i (-Complex.I)) X 0
    have him_eq : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z ↦ by simp
    have hfn : (fun t : ℝ ↦
          (Matrix.trace (singleMat j i (-Complex.I) * NormedSpace.exp (t • X))).re) =
        fun t : ℝ ↦ (NormedSpace.exp (t • X) i j).im := by
      funext t; rw [trace_singleMat_mul, him_eq]
    have hval :
        (Matrix.trace (X * singleMat j i (-Complex.I) * NormedSpace.exp ((0 : ℝ) • X))).re =
        (X i j).im := by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
        Matrix.trace_mul_comm X (singleMat j i (-Complex.I)), trace_singleMat_mul, him_eq]
    rwa [hfn, hval] at h0
  let ofRealLM : ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun r ↦ (r : ℂ)
      map_add' := fun a b ↦ by push_cast; rfl
      map_smul' := fun c a ↦ by simp [Complex.real_smul] }
  have hre_c : HasDerivAt (fun t : ℝ ↦ ((NormedSpace.exp (t • X) i j).re : ℂ))
      ((X i j).re : ℂ) 0 :=
    (LinearMap.toContinuousLinearMap ofRealLM).hasFDerivAt.comp_hasDerivAt 0 hre
  have him_c : HasDerivAt (fun t : ℝ ↦ ((NormedSpace.exp (t • X) i j).im : ℂ))
      ((X i j).im : ℂ) 0 :=
    (LinearMap.toContinuousLinearMap ofRealLM).hasFDerivAt.comp_hasDerivAt 0 him
  have hc : HasDerivAt
      (fun t : ℝ ↦ ((NormedSpace.exp (t • X) i j).re : ℂ) +
        ((NormedSpace.exp (t • X) i j).im : ℂ) * Complex.I)
      (((X i j).re : ℂ) + ((X i j).im : ℂ) * Complex.I) 0 :=
    hre_c.add (him_c.mul_const Complex.I)
  have hfn_c : (fun t : ℝ ↦ ((NormedSpace.exp (t • X) i j).re : ℂ) +
        ((NormedSpace.exp (t • X) i j).im : ℂ) * Complex.I) =
      fun t : ℝ ↦ NormedSpace.exp (t • X) i j :=
    funext fun _ ↦ Complex.re_add_im _
  have hval_c : ((X i j).re : ℂ) + ((X i j).im : ℂ) * Complex.I = X i j :=
    Complex.re_add_im _
  rwa [hfn_c, hval_c] at hc

private lemma hasDerivAt_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t₀ : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t₀ (0 : ℂ)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : HasDerivAt (fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t) (f' a + ∑ i ∈ s, f' i) t₀ :=
      h1.add h2
    simpa only [Finset.sum_insert ha] using hadd

private lemma hasDerivAt_matrix_mul_entry {d : ℕ}
    (A B : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (A' B' : Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (B' i j) 0) (i j : Fin d) :
    HasDerivAt (fun t : ℝ ↦ (A t * B t) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  have hs := hasDerivAt_finset_sum_complex Finset.univ
    (fun k t ↦ A t i k * B t k j)
    (fun k ↦ A' i k * B 0 k j + A 0 i k * B' k j) 0
    (fun k _ ↦ (hA i k).mul (hB k j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hs

/-- **`CMCR2` (`hasDerivAt_sideWallPlaq_transMove_zero`).**
    Differentiating `-β * matrixPlaq L (plaquetteHolonomy4D (transMove ...))` along
    `coarseOneLinkCurve L (X, pq.1.1) X_gen` at `τ = 0` gives `sideWallPlaqTorque`. -/
theorem hasDerivAt_sideWallPlaq_transMove_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (X_gen : rangeTangent L) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false)
    (U : Link4D Nf → carrierRange L) :
    HasDerivAt
      (fun τ : ℝ ↦ -β * matrixPlaq L
        (plaquetteHolonomy4D
          (transMove hNf σ₀ (coarseOneLinkCurve L (X, pq.1.1) X_gen τ) U)
          (blockSite4D (Nf := Nf) X ξ, pq)))
      (sideWallPlaqTorque L β σ₀ X_gen X ξ pq U) 0 := by
  have hcl : ∀ x y : carrierRange L, matrixPlaq L (x * y) = matrixPlaq L (y * x) := fun x y ↦ by
    change (Matrix.trace (x.1.1 * y.1.1)).re = (Matrix.trace (y.1.1 * x.1.1)).re
    rw [Matrix.trace_mul_comm]
  set K := closedNearLoop (Nf := Nf) σ₀ U X ξ pq
  set g_loop := farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2
  let Ep : ℝ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ := fun τ ↦ NormedSpace.exp (τ • X_gen.1)
  let Em : ℝ → Matrix (Fin L.repDim) (Fin L.repDim) ℂ := fun τ ↦ NormedSpace.exp (τ • (-X_gen.1))
  have hEp0 : Ep 0 = 1 := by simp [Ep]
  have hEm0 : Em 0 = 1 := by simp [Em]
  have hfn : (fun τ : ℝ ↦ -β * matrixPlaq L
        (plaquetteHolonomy4D
          (transMove hNf σ₀ (coarseOneLinkCurve L (X, pq.1.1) X_gen τ) U)
          (blockSite4D (Nf := Nf) X ξ, pq))) =
      fun τ : ℝ ↦ -β * (Matrix.trace (((K.1.1 * Ep τ) * g_loop.1.1) * Em τ)).re := by
    funext τ
    rw [classFn_plaquetteHolonomy4D_transMove_exitFst_closedLoop hNf hcl σ₀ _ U X ξ pq ha hb]
    have hw : coarseOneLinkCurve L (X, pq.1.1) X_gen τ (X, pq.1.1) = oneParam L X_gen τ := by
      simp [coarseOneLinkCurve]
    rw [hw]
    have hinv_exp : ((oneParam L X_gen τ)⁻¹).1.1 = Em τ := by
      rw [carrierRange_inv_val L (oneParam L X_gen τ)]
      change (NormedSpace.exp (τ • X_gen.1))ᴴ = NormedSpace.exp (τ • (-X_gen.1))
      rw [← Matrix.exp_conjTranspose, skew_real_smul τ X_gen.2.1, smul_neg]
    change -β * (Matrix.trace ((K * oneParam L X_gen τ * g_loop *
      (oneParam L X_gen τ)⁻¹).1.1)).re = _
    change -β * (Matrix.trace (((K.1.1 * Ep τ) * g_loop.1.1) *
      ((oneParam L X_gen τ)⁻¹).1.1)).re = _
    rw [hinv_exp]
  rw [hfn]
  have hd1 : ∀ i j, HasDerivAt (fun τ : ℝ ↦ (K.1.1 * Ep τ) i j) ((K.1.1 * X_gen.1) i j) 0 :=
    fun i j ↦ by
      have h0 := hasDerivAt_matrix_mul_entry (fun _ ↦ K.1.1) Ep 0 X_gen.1
        (fun a b ↦ hasDerivAt_const 0 _) (hasDerivAt_exp_entry_zero X_gen.1) i j
      simpa only [Matrix.zero_mul, zero_add] using h0
  have hd2 : ∀ i j, HasDerivAt (fun τ : ℝ ↦ ((K.1.1 * Ep τ) * g_loop.1.1) i j)
      ((K.1.1 * X_gen.1 * g_loop.1.1) i j) 0 := fun i j ↦ by
    have h0 := hasDerivAt_matrix_mul_entry (fun τ ↦ K.1.1 * Ep τ) (fun _ ↦ g_loop.1.1)
      (K.1.1 * X_gen.1) 0 hd1 (fun a b ↦ hasDerivAt_const 0 _) i j
    simpa only [Matrix.mul_zero, add_zero] using h0
  have hd3 : ∀ i j, HasDerivAt (fun τ : ℝ ↦ (((K.1.1 * Ep τ) * g_loop.1.1) * Em τ) i j)
      ((K.1.1 * X_gen.1 * g_loop.1.1 - K.1.1 * g_loop.1.1 * X_gen.1) i j) 0 := fun i j ↦ by
    have h0 := hasDerivAt_matrix_mul_entry (fun τ ↦ (K.1.1 * Ep τ) * g_loop.1.1) Em
      (K.1.1 * X_gen.1 * g_loop.1.1) (-X_gen.1) hd2 (hasDerivAt_exp_entry_zero (-X_gen.1)) i j
    rw [hEp0, hEm0, Matrix.mul_one, Matrix.mul_one, Matrix.mul_neg] at h0
    simpa only [sub_eq_add_neg] using h0
  have hd_tr_c : HasDerivAt
      (fun τ : ℝ ↦ Matrix.trace (((K.1.1 * Ep τ) * g_loop.1.1) * Em τ))
      (Matrix.trace (K.1.1 * X_gen.1 * g_loop.1.1 - K.1.1 * g_loop.1.1 * X_gen.1)) 0 := by
    have hs := hasDerivAt_finset_sum_complex Finset.univ
      (fun i τ ↦ (((K.1.1 * Ep τ) * g_loop.1.1) * Em τ) i i)
      (fun i ↦ (K.1.1 * X_gen.1 * g_loop.1.1 - K.1.1 * g_loop.1.1 * X_gen.1) i i) 0
      (fun i _ ↦ hd3 i i)
    simpa only [Matrix.trace, Matrix.diag_apply] using hs
  let reLM : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.re
      map_add' := Complex.add_re
      map_smul' := fun c z ↦ by simp }
  have hd_tr := ((LinearMap.toContinuousLinearMap reLM).hasFDerivAt.comp_hasDerivAt 0
    hd_tr_c).const_mul (-β)
  refine hd_tr.congr_deriv ?_
  change -β * (Matrix.trace (K.1.1 * X_gen.1 * g_loop.1.1 - K.1.1 * g_loop.1.1 * X_gen.1)).re =
    β * (Matrix.trace ((X_gen.1 * K.1.1 - K.1.1 * X_gen.1) * g_loop.1.1)).re
  have htr_cyc : Matrix.trace (K.1.1 * g_loop.1.1 * X_gen.1) =
      Matrix.trace (X_gen.1 * K.1.1 * g_loop.1.1) := by
    rw [Matrix.trace_mul_comm (K.1.1 * g_loop.1.1) X_gen.1, Matrix.mul_assoc]
  rw [Matrix.trace_sub, htr_cyc, Matrix.sub_mul, Matrix.trace_sub,
    Complex.sub_re, Complex.sub_re]
  ring

/-- **`CMCR2` (`covSideWallGenerator`).**
    Gauge-covariant closed-loop Lie-algebra generator `Z_cov(U)` on `sideWallFarLink`:
    projects `[X_gen, K̃_p(U)]` onto `rangeTangent L` with minus sign (skew-Hermitian positivity)
    and conjugates by `(F_3 U)⁻¹`. -/
def covSideWallGenerator
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (σ₀ : Equiv.Perm (Fin 4)) (X_gen : rangeTangent L)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (U : Link4D Nf → carrierRange L) : rangeTangent L :=
  let a := pq.1.1
  let b := pq.1.2
  let η := Function.update ξ a false
  let K := (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1
  let C_p := X_gen.1 * K - K * X_gen.1
  let Y : rangeTangent L :=
    - ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p • canonicalLieBasis L i
  let F₃ := farTrans σ₀ U (X, a) (Function.update η b true)
  adjointConjTangent L F₃⁻¹ Y

/-- **`CMCR2` (`covSideWallGenerator_indep_of_sideWallFarLink`).**
    When `σ₀ 0 = pq.1.2` and `η` has an active transverse bit, `covSideWallGenerator` is
    continuous and independent of `U (sideWallFarLink X ξ pq)`. -/
theorem covSideWallGenerator_indep_of_sideWallFarLink
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (σ₀ : Equiv.Perm (Fin 4))
    (X_gen : rangeTangent L) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false) (hσ0 : σ₀ 0 = pq.1.2)
    (hη_active : ∃ c : Fin 4, Function.update ξ pq.1.1 false c = true) :
    Continuous (covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq) ∧
      ∀ U U' : Link4D Nf → carrierRange L,
        (∀ e ≠ sideWallFarLink (Nf := Nf) X ξ pq, U e = U' e) →
          covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq U =
            covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq U' := by
  have hc_step : ∀ (y : Site4D Nf) (ν : Fin 4) (fl : Bool),
      Continuous fun U : Link4D Nf → carrierRange L ↦ condStepHol U y ν fl := by
    intro y ν fl; cases fl
    · exact continuous_const
    · exact continuous_apply (y, ν)
  have hc_ft : ∀ (ℓ : Link4D Nc) (ζ : Fin 4 → Bool),
      Continuous fun U : Link4D Nf → carrierRange L ↦ farTrans σ₀ U ℓ ζ := by
    intro ℓ ζ
    unfold farTrans fwdTransPath
    exact (((hc_step _ _ _).mul (hc_step _ _ _)).mul (hc_step _ _ _)).mul (hc_step _ _ _)
  have hc_K : Continuous fun U : Link4D Nf → carrierRange L ↦
      (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 := by
    refine (continuous_subtype_val.comp continuous_subtype_val).comp ?_
    unfold closedNearLoop
    exact ((((hc_ft _ _).mul (continuous_apply _).inv).mul (continuous_apply _).inv).mul
      (continuous_apply _)).mul (hc_ft _ _).inv
  have hc_Cp : Continuous fun U : Link4D Nf → carrierRange L ↦
      X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 -
        (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 * X_gen.1 :=
    (continuous_const.mul hc_K).sub (hc_K.mul continuous_const)
  have hc_fi : ∀ A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      Continuous fun B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ ↦ frobInner A B := by
    intro A
    unfold frobInner
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  have hc_Y : Continuous fun U : Link4D Nf → carrierRange L ↦
      (- ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1
          (X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 -
            (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 * X_gen.1) •
          canonicalLieBasis L i : rangeTangent L) := by
    refine (continuous_finsetSum _ fun i _ ↦ ?_).neg
    exact ((hc_fi (canonicalLieBasis L i).1).comp hc_Cp).smul continuous_const
  have hc_F3 : Continuous fun U : Link4D Nf → carrierRange L ↦
      (farTrans σ₀ U (X, pq.1.1)
        (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true))⁻¹ :=
    (hc_ft _ _).inv
  have hc_Z : Continuous (covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq) := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun U : Link4D Nf → carrierRange L ↦
      ((farTrans σ₀ U (X, pq.1.1)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true))⁻¹).1.1 *
        (- ∑ i : Fin (lieDim L),
          frobInner (canonicalLieBasis L i).1
            (X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 -
              (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 * X_gen.1) •
            canonicalLieBasis L i : rangeTangent L).1 *
        ((farTrans σ₀ U (X, pq.1.1)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true))⁻¹).1.1ᴴ
    have hc_m : Continuous fun U : Link4D Nf → carrierRange L ↦
        ((farTrans σ₀ U (X, pq.1.1)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true))⁻¹).1.1 :=
      (continuous_subtype_val.comp continuous_subtype_val).comp hc_F3
    have hc_mh : Continuous fun U : Link4D Nf → carrierRange L ↦
        (((farTrans σ₀ U (X, pq.1.1)
          (Function.update (Function.update ξ pq.1.1 false) pq.1.2 true))⁻¹).1.1)ᴴ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hc_m))
    exact (hc_m.mul (continuous_subtype_val.comp hc_Y)).mul hc_mh
  refine ⟨hc_Z, fun U U' hU ↦ ?_⟩
  have hK := closedNearLoop_indep_of_sideWallFarLink hNf σ₀ X ξ pq ha hb hσ0 hη_active hU
  have hF3 := farTrans_update_true_congr_of_perm_zero hNf σ₀ (X, pq.1.1)
    (Function.update ξ pq.1.1 false) pq.1.2 hσ0 hη_active hU
  unfold covSideWallGenerator
  dsimp only
  rw [hK, hF3]

/-- **`CMCR2` (`hasDerivAt_sideWallPlaqTorque_covSkewFlow`).**
    Exact `s = 0` directional derivative of `sideWallPlaqTorque` along `skewLinkFlow` driven by
    `covSideWallGenerator`. -/
theorem hasDerivAt_sideWallPlaqTorque_covSkewFlow
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (X_gen : rangeTangent L) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false) (hσ0 : σ₀ 0 = pq.1.2)
    (hη_active : ∃ c : Fin 4, Function.update ξ pq.1.1 false c = true)
    (U : Link4D Nf → carrierRange L) :
    let K := (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1
    let C_p := X_gen.1 * K - K * X_gen.1
    let Y : rangeTangent L :=
      - ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p • canonicalLieBasis L i
    let g_loop := farEdgeLoop σ₀ U (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2
    HasDerivAt
      (fun s : ℝ ↦ sideWallPlaqTorque L β σ₀ X_gen X ξ pq
        (skewLinkFlow L (sideWallFarLink (Nf := Nf) X ξ pq)
          (covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq) s U))
      (β * trPair L (Y.1 * C_p) g_loop) 0 := by
  intro K C_p Y g_loop
  let e_far := sideWallFarLink (Nf := Nf) X ξ pq
  let Z := covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq
  let Y_fn : (Link4D Nf → carrierRange L) → rangeTangent L := fun U' ↦
    - ∑ i : Fin (lieDim L),
      frobInner (canonicalLieBasis L i).1
        (X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U' X ξ pq).1.1 -
          (closedNearLoop (Nf := Nf) σ₀ U' X ξ pq).1.1 * X_gen.1) •
        canonicalLieBasis L i
  have hfn : (fun s : ℝ ↦ sideWallPlaqTorque L β σ₀ X_gen X ξ pq (skewLinkFlow L e_far Z s U)) =
      fun s : ℝ ↦ β * trPair L C_p (g_loop * oneParam L Y s) := by
    funext s
    have hU_off : ∀ e ≠ e_far, skewLinkFlow L e_far Z s U e = U e := fun e he ↦ by
      change U e * (if e = e_far then oneParam L (Z U) s else 1) = U e
      rw [ite_eq_right he, mul_one]
    have hK_eq : closedNearLoop (Nf := Nf) σ₀ (skewLinkFlow L e_far Z s U) X ξ pq =
        closedNearLoop (Nf := Nf) σ₀ U X ξ pq :=
      closedNearLoop_indep_of_sideWallFarLink hNf σ₀ X ξ pq ha hb hσ0 hη_active hU_off
    have hg_eq : farEdgeLoop σ₀ (skewLinkFlow L e_far Z s U) (X, pq.1.1)
          (Function.update ξ pq.1.1 false) pq.1.2 =
        g_loop * oneParam L Y s :=
      farEdgeLoop_skewLinkFlow_eq L hNf σ₀ X ξ pq hb hσ0 hη_active Y_fn s U
    unfold sideWallPlaqTorque
    dsimp only
    rw [hK_eq, hg_eq]
  rw [hfn]
  have hd := (hasDerivAt_trPair L C_p g_loop Y 0).const_mul β
  rwa [oneParam_zero L Y, mul_one] at hd

/-- **`CMCR2` (`covSideWallTorqueDeriv_trivialFarLoop_nonneg`).**
    At `g_loop = 1`, the covariant directional derivative of `sideWallPlaqTorque` equals
    `β * ∑_i frobInner (e_i).1 [X_gen, K̃_p] ^ 2 ≥ 0` for `β ≥ 0`. -/
theorem covSideWallTorqueDeriv_trivialFarLoop_nonneg
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (σ₀ : Equiv.Perm (Fin 4))
    (X_gen : rangeTangent L) (X : Site4D Nc) (ξ : Fin 4 → Bool)
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (U : Link4D Nf → carrierRange L) :
    let K := (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1
    let C_p := X_gen.1 * K - K * X_gen.1
    let Y : rangeTangent L :=
      - ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p • canonicalLieBasis L i
    β * trPair L (Y.1 * C_p) 1 =
      β * ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p ^ 2 ∧
    0 ≤ β * trPair L (Y.1 * C_p) 1 := by
  intro K C_p Y
  have hY_skew : Y.1ᴴ = -Y.1 := Y.2.1
  have htr : trPair L (Y.1 * C_p) 1 = -frobInner Y.1 C_p := by
    unfold trPair frobInner
    have h1 : (1 : carrierRange L).1.1 = 1 := rfl
    rw [h1, Matrix.mul_one, hY_skew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]
  have hY_val : Y.1 =
      - ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p •
        (canonicalLieBasis L i).1 := by
    dsimp [Y]
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul]
  have hfi : -frobInner Y.1 C_p =
      ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p ^ 2 := by
    have hsc : ∀ i : Fin (lieDim L),
        (frobInner (canonicalLieBasis L i).1 C_p • (canonicalLieBasis L i).1)ᴴ =
          frobInner (canonicalLieBasis L i).1 C_p • ((canonicalLieBasis L i).1)ᴴ := fun i ↦ by
      ext a b; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hY_val]
    change -(Matrix.trace ((- ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1 C_p • (canonicalLieBasis L i).1)ᴴ * C_p)).re =
      ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1 C_p ^ 2
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg,
      Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsc i, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    change frobInner (canonicalLieBasis L i).1 C_p *
      frobInner (canonicalLieBasis L i).1 C_p = _
    ring
  rw [htr, hfi]
  exact ⟨rfl, mul_nonneg hβ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)⟩

/-- **`CMCR2` (`abelian_commutator_sideWallTorque_eq_zero_foil`).**
    Foil 2A (`U(1)` / commuting-turn foil): whenever `X_gen.1` commutes with `K̃_p(U).1.1`,
    both `sideWallPlaqTorque` and `covSideWallGenerator` vanish identically. -/
theorem abelian_commutator_sideWallTorque_eq_zero_foil
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ}
    (β : ℝ) (σ₀ : Equiv.Perm (Fin 4)) (X_gen : rangeTangent L)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (U : Link4D Nf → carrierRange L)
    (hcomm : X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 =
      (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 * X_gen.1) :
    sideWallPlaqTorque L β σ₀ X_gen X ξ pq U = 0 ∧
      covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq U = 0 := by
  have hsub : X_gen.1 * (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 -
      (closedNearLoop (Nf := Nf) σ₀ U X ξ pq).1.1 * X_gen.1 = 0 :=
    sub_eq_zero.mpr hcomm
  refine ⟨?_, ?_⟩
  · unfold sideWallPlaqTorque trPair
    dsimp only
    rw [hsub, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, mul_zero]
  · apply Subtype.ext
    unfold covSideWallGenerator adjointConjTangent
    dsimp only
    rw [hsub]
    have hfi0 : ∀ A : Matrix (Fin L.repDim) (Fin L.repDim) ℂ, frobInner A 0 = 0 := fun A ↦ by
      unfold frobInner; simp
    simp only [hfi0, zero_smul, Finset.sum_const_zero, neg_zero, ZeroMemClass.coe_zero,
      Matrix.mul_zero, Matrix.zero_mul]

/-- **`CMCR2` (`simpleLie_exists_config_pos_covSideWallTorqueDeriv`).**
    On **every** compact connected simple Lie group `(G, L)`, for every `β > 0`, every nonzero
    `X_gen ∈ rangeTangent L`, and every Class-1 side-wall plaquette (`ξ a = true`, `ξ b = false`,
    `σ₀ 0 = b`, active wire `η`), there exists an explicit fine configuration `U` on which
    `farEdgeLoop = 1` and the `Z_cov`-directional derivative of `sideWallPlaqTorque` is strictly
    positive (`> 0`). -/
theorem simpleLie_exists_config_pos_covSideWallTorqueDeriv
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {β : ℝ} (hβ : 0 < β) (σ₀ : Equiv.Perm (Fin 4))
    (X_gen : rangeTangent L) (hX_ne : X_gen.1 ≠ 0)
    (X : Site4D Nc) (ξ : Fin 4 → Bool) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (ha : ξ pq.1.1 = true) (hb : ξ pq.1.2 = false) (hσ0 : σ₀ 0 = pq.1.2)
    (hη_active : ∃ c : Fin 4, Function.update ξ pq.1.1 false c = true) :
    ∃ (U : Link4D Nf → carrierRange L) (dJ : ℝ),
      HasDerivAt
        (fun s : ℝ ↦ sideWallPlaqTorque L β σ₀ X_gen X ξ pq
          (skewLinkFlow L (sideWallFarLink (Nf := Nf) X ξ pq)
            (covSideWallGenerator L (Nf := Nf) σ₀ X_gen X ξ pq) s U))
        dJ 0 ∧
      0 < dJ := by
  obtain ⟨_, j, hj_ne⟩ := simpleLie_exists_noncommuting_basis_generator L X_gen.2 hX_ne
  let e_j : rangeTangent L := canonicalLieBasis L j
  have hB_ne : X_gen.1 * e_j.1 - e_j.1 * X_gen.1 ≠ 0 := fun h0 ↦
    hj_ne (by
      have h1 : e_j.1 * X_gen.1 - X_gen.1 * e_j.1 = -(X_gen.1 * e_j.1 - e_j.1 * X_gen.1) := by abel
      rw [h1, h0, neg_zero])
  have hB_mem : X_gen.1 * e_j.1 - e_j.1 * X_gen.1 ∈ rangeTangent L :=
    lieTangent_commutator_mem X_gen.2 e_j.2
  have hex_i : ∃ i : Fin (lieDim L),
      frobInner (canonicalLieBasis L i).1 (X_gen.1 * e_j.1 - e_j.1 * X_gen.1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsp := span_canonicalLieBasis L ⟨X_gen.1 * e_j.1 - e_j.1 * X_gen.1, hB_mem⟩
    change X_gen.1 * e_j.1 - e_j.1 * X_gen.1 =
      ∑ i : Fin (lieDim L),
        frobInner (canonicalLieBasis L i).1 (X_gen.1 * e_j.1 - e_j.1 * X_gen.1) •
          (canonicalLieBasis L i).1 at hsp
    simp only [hall, zero_smul, Finset.sum_const_zero] at hsp
    exact hB_ne hsp
  obtain ⟨i₀, hi₀⟩ := hex_i
  let A₀ : Matrix (Fin L.repDim) (Fin L.repDim) ℂ :=
    (canonicalLieBasis L i₀).1ᴴ * X_gen.1 - X_gen.1 * (canonicalLieBasis L i₀).1ᴴ
  have htr_A₀ : ∀ E : Matrix (Fin L.repDim) (Fin L.repDim) ℂ,
      frobInner (canonicalLieBasis L i₀).1 (X_gen.1 * E - E * X_gen.1) =
        (Matrix.trace (A₀ * E)).re := fun E ↦ by
    unfold frobInner
    dsimp only [A₀]
    have h1 : (canonicalLieBasis L i₀).1ᴴ * (X_gen.1 * E) =
        ((canonicalLieBasis L i₀).1ᴴ * X_gen.1) * E :=
      (Matrix.mul_assoc _ _ _).symm
    have h2 : Matrix.trace ((canonicalLieBasis L i₀).1ᴴ * (E * X_gen.1)) =
        Matrix.trace ((X_gen.1 * (canonicalLieBasis L i₀).1ᴴ) * E) := by
      rw [← Matrix.mul_assoc,
        Matrix.trace_mul_comm ((canonicalLieBasis L i₀).1ᴴ * E) X_gen.1,
        ← Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2, Matrix.sub_mul, Matrix.trace_sub]
  let g_ε : ℝ → ℝ := fun ε ↦
    frobInner (canonicalLieBasis L i₀).1
      (X_gen.1 * NormedSpace.exp (ε • e_j.1) - NormedSpace.exp (ε • e_j.1) * X_gen.1)
  have hgd : HasDerivAt g_ε
      (frobInner (canonicalLieBasis L i₀).1 (X_gen.1 * e_j.1 - e_j.1 * e_j.1 * 0 -
        e_j.1 * X_gen.1 + e_j.1 * e_j.1 * 0)) 0 := by
    have h0 := hasDerivAt_re_trace_mul_exp A₀ e_j.1 0
    have hfn : (fun t : ℝ ↦ (Matrix.trace (A₀ * NormedSpace.exp (t • e_j.1))).re) = g_ε :=
      funext fun ε ↦ (htr_A₀ (NormedSpace.exp (ε • e_j.1))).symm
    have hval : (Matrix.trace (e_j.1 * A₀ * NormedSpace.exp ((0 : ℝ) • e_j.1))).re =
        frobInner (canonicalLieBasis L i₀).1
          (X_gen.1 * e_j.1 - e_j.1 * e_j.1 * 0 - e_j.1 * X_gen.1 + e_j.1 * e_j.1 * 0) := by
      simp only [Matrix.mul_zero, sub_zero, add_zero]
      rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
        Matrix.trace_mul_comm e_j.1 A₀, ← htr_A₀ e_j.1]
    rwa [hfn, hval] at h0
  simp only [Matrix.mul_zero, sub_zero, add_zero] at hgd
  have hex_ε : ∃ ε : ℝ, g_ε ε ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hfn0 : g_ε = fun _ ↦ 0 := funext hall0
    rw [hfn0] at hgd
    exact hi₀ (hgd.unique (hasDerivAt_const 0 0))
  obtain ⟨ε₀, hε₀⟩ := hex_ε
  let e_u1 : Link4D Nf := (blockSite4D (Nf := Nf) X ξ, pq.1.1)
  let U₀ : Link4D Nf → carrierRange L := Function.update (fun _ ↦ 1) e_u1 (oneParam L e_j ε₀)
  have hne_ab : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
  have hft_one : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
      farTrans σ₀ U₀ (z, pq.1.1) ζ = 1 := by
    intro z ζ
    unfold farTrans fwdTransPath
    dsimp only
    let z0 := dblSite4D (Nf := Nf) (shiftSite4D z pq.1.1)
    let y1 := condStepSite z0 (σ₀ 0) (ζ (σ₀ 0))
    let y2 := condStepSite y1 (σ₀ 1) (ζ (σ₀ 1))
    let y3 := condStepSite y2 (σ₀ 2) (ζ (σ₀ 2))
    have hbit_false : ∀ (m : Fin 4) (y : Site4D Nf),
        (∀ i : Fin 4, i < m → ((blockSiteEquiv hNf).symm y).2 (σ₀ i) = ζ (σ₀ i)) →
        (∀ i : Fin 4, m ≤ i → ((blockSiteEquiv hNf).symm y).2 (σ₀ i) = false) →
        condStepHol U₀ y (σ₀ m) (ζ (σ₀ m)) = 1 := by
      intro m y _ hge
      cases hfl : ζ (σ₀ m)
      · rfl
      · change U₀ (y, σ₀ m) = 1
        have hne : (y, σ₀ m) ≠ e_u1 := by
          intro heq
          have hdir : σ₀ m = pq.1.1 := (Prod.ext_iff.mp heq).2
          have hsite : y = blockSite4D (Nf := Nf) X ξ := (Prod.ext_iff.mp heq).1
          have hm_false := hge m le_rfl
          rw [hsite, blockSiteEquiv_symm_blockSite4D hNf X ξ] at hm_false
          dsimp only at hm_false
          rw [hdir, ha] at hm_false
          cases hm_false
        simp [U₀, hne]
    have hz0_symm : (blockSiteEquiv hNf).symm z0 = (shiftSite4D z pq.1.1, fun _ ↦ false) := by
      have hz0_eq : z0 = blockSite4D (Nf := Nf) (shiftSite4D z pq.1.1) (fun _ ↦ false) := by
        unfold z0 blockSite4D
        have hfo : fineOffset (Nf := Nf) (fun _ ↦ false) = 0 := by
          funext μ; simp [fineOffset, boolStep]
        rw [hfo, add_zero]
      rw [hz0_eq, blockSiteEquiv_symm_blockSite4D hNf]
    have hstep_symm : ∀ (w : Site4D Nc) (ω : Fin 4 → Bool) (ν : Fin 4) (fl : Bool),
        ω ν = false →
        condStepSite (blockSite4D (Nf := Nf) w ω) ν fl =
          blockSite4D (Nf := Nf) w (Function.update ω ν fl) := by
      intro w ω ν fl hων
      cases fl
      · have hupd : Function.update ω ν false = ω := Function.update_eq_self_iff.mpr hων.symm
        rw [hupd]
        rfl
      · exact shiftSite4D_blockSite4D_false_lbrc w hων
    let ω0 : Fin 4 → Bool := fun _ ↦ false
    let ω1 : Fin 4 → Bool := Function.update ω0 (σ₀ 0) (ζ (σ₀ 0))
    let ω2 : Fin 4 → Bool := Function.update ω1 (σ₀ 1) (ζ (σ₀ 1))
    let ω3 : Fin 4 → Bool := Function.update ω2 (σ₀ 2) (ζ (σ₀ 2))
    have hy0 : z0 = blockSite4D (Nf := Nf) (shiftSite4D z pq.1.1) ω0 := by
      apply (blockSiteEquiv hNf).symm.injective
      rw [hz0_symm, blockSiteEquiv_symm_blockSite4D hNf]
    have hω1_1 : ω1 (σ₀ 1) = false := by
      dsimp [ω1, ω0]
      rw [Function.update_of_ne (fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (σ₀.injective h))]
    have hy1 : y1 = blockSite4D (Nf := Nf) (shiftSite4D z pq.1.1) ω1 := by
      dsimp [y1]; rw [hy0]; exact hstep_symm _ ω0 (σ₀ 0) (ζ (σ₀ 0)) rfl
    have hω2_2 : ω2 (σ₀ 2) = false := by
      dsimp [ω2, ω1, ω0]
      rw [Function.update_of_ne (fun h ↦ (by decide : (2 : Fin 4) ≠ 1) (σ₀.injective h)),
        Function.update_of_ne (fun h ↦ (by decide : (2 : Fin 4) ≠ 0) (σ₀.injective h))]
    have hy2 : y2 = blockSite4D (Nf := Nf) (shiftSite4D z pq.1.1) ω2 := by
      dsimp [y2]; rw [hy1]; exact hstep_symm _ ω1 (σ₀ 1) (ζ (σ₀ 1)) hω1_1
    have hω3_3 : ω3 (σ₀ 3) = false := by
      dsimp [ω3, ω2, ω1, ω0]
      rw [Function.update_of_ne (fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (σ₀.injective h)),
        Function.update_of_ne (fun h ↦ (by decide : (3 : Fin 4) ≠ 1) (σ₀.injective h)),
        Function.update_of_ne (fun h ↦ (by decide : (3 : Fin 4) ≠ 0) (σ₀.injective h))]
    have hy3 : y3 = blockSite4D (Nf := Nf) (shiftSite4D z pq.1.1) ω3 := by
      dsimp [y3]; rw [hy2]; exact hstep_symm _ ω2 (σ₀ 2) (ζ (σ₀ 2)) hω2_2
    have hc0 : condStepHol U₀ z0 (σ₀ 0) (ζ (σ₀ 0)) = 1 :=
      hbit_false 0 z0 (fun i hi ↦ absurd hi (Nat.not_lt_zero _)) (fun i _ ↦ by rw [hz0_symm])
    have hc1 : condStepHol U₀ y1 (σ₀ 1) (ζ (σ₀ 1)) = 1 := by
      refine hbit_false 1 y1 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hi0 : i = 0 := by fin_cases i <;> first | rfl | contradiction
        subst hi0; rw [hy1, blockSiteEquiv_symm_blockSite4D hNf]; simp [ω1]
      · rw [hy1, blockSiteEquiv_symm_blockSite4D hNf]
        dsimp [ω1, ω0]
        rw [Function.update_of_ne
          (fun h ↦ (by omega : (i : ℕ) ≠ 0) (congrArg Fin.val (σ₀.injective h)))]
    have hc2 : condStepHol U₀ y2 (σ₀ 2) (ζ (σ₀ 2)) = 1 := by
      refine hbit_false 2 y2 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [hy2, blockSiteEquiv_symm_blockSite4D hNf]
        fin_cases i
        · dsimp [ω2, ω1]
          rw [Function.update_of_ne (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (σ₀.injective h)),
            Function.update_self]
        · dsimp [ω2]; rw [Function.update_self]
        · contradiction
        · contradiction
      · rw [hy2, blockSiteEquiv_symm_blockSite4D hNf]
        dsimp [ω2, ω1, ω0]
        rw [Function.update_of_ne
            (fun h ↦ (by omega : (i : ℕ) ≠ 1) (congrArg Fin.val (σ₀.injective h))),
          Function.update_of_ne
            (fun h ↦ (by omega : (i : ℕ) ≠ 0) (congrArg Fin.val (σ₀.injective h)))]
    have hc3 : condStepHol U₀ y3 (σ₀ 3) (ζ (σ₀ 3)) = 1 := by
      refine hbit_false 3 y3 (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [hy3, blockSiteEquiv_symm_blockSite4D hNf]
        fin_cases i
        · dsimp [ω3, ω2, ω1]
          rw [Function.update_of_ne (fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (σ₀.injective h)),
            Function.update_of_ne (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (σ₀.injective h)),
            Function.update_self]
        · dsimp [ω3, ω2]
          rw [Function.update_of_ne (fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (σ₀.injective h)),
            Function.update_self]
        · dsimp [ω3]; rw [Function.update_self]
        · contradiction
      · have hi3 : i = 3 := by fin_cases i <;> first | rfl | omega
        subst hi3; rw [hy3, blockSiteEquiv_symm_blockSite4D hNf]; exact hω3_3
    change condStepHol U₀ z0 (σ₀ 0) (ζ (σ₀ 0)) *
        condStepHol U₀ y1 (σ₀ 1) (ζ (σ₀ 1)) *
        condStepHol U₀ y2 (σ₀ 2) (ζ (σ₀ 2)) *
        condStepHol U₀ y3 (σ₀ 3) (ζ (σ₀ 3)) = 1
    rw [hc0, hc1, hc2, hc3]; group
  have hg_one : farEdgeLoop σ₀ U₀ (X, pq.1.1) (Function.update ξ pq.1.1 false) pq.1.2 = 1 := by
    unfold farEdgeLoop
    rw [hft_one, hft_one]
    have hue : U₀ (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
        (Function.update ξ pq.1.1 false), pq.1.2) = 1 := by
      have hne : (blockSite4D (Nf := Nf) (shiftSite4D X pq.1.1)
          (Function.update ξ pq.1.1 false), pq.1.2) ≠ e_u1 :=
        fun h ↦ hne_ab (Prod.ext_iff.mp h).2.symm
      simp [U₀, hne]
    rw [hue]; group
  have hK_val : closedNearLoop (Nf := Nf) σ₀ U₀ X ξ pq = oneParam L e_j ε₀ := by
    unfold closedNearLoop
    dsimp only
    rw [hft_one, hft_one]
    have hu1 : U₀ e_u1 = oneParam L e_j ε₀ := by simp [U₀]
    have hu3 : U₀ (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1) = 1 := by
      have hne : (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true), pq.1.1) ≠ e_u1 := by
        intro h
        have hs := blockSite4D_inj hNf (Prod.ext_iff.mp h).1
        have hf := congrFun (Prod.ext_iff.mp hs).2 pq.1.2
        dsimp only at hf
        rw [Function.update_self, hb] at hf
        cases hf
      simp [U₀, hne]
    have hu4 : U₀ (blockSite4D (Nf := Nf) X ξ, pq.1.2) = 1 := by
      have hne : (blockSite4D (Nf := Nf) X ξ, pq.1.2) ≠ e_u1 :=
        fun h ↦ hne_ab (Prod.ext_iff.mp h).2.symm
      simp [U₀, hne]
    change (1 : carrierRange L) * (U₀ (blockSite4D (Nf := Nf) X (Function.update ξ pq.1.2 true),
        pq.1.1))⁻¹ * (U₀ (blockSite4D (Nf := Nf) X ξ, pq.1.2))⁻¹ * U₀ e_u1 *
        (1 : carrierRange L)⁻¹ =
      oneParam L e_j ε₀
    rw [hu3, hu4, hu1]; group
  have hdJ := hasDerivAt_sideWallPlaqTorque_covSkewFlow L hNf β σ₀ X_gen X ξ pq ha hb hσ0
    hη_active U₀
  dsimp only at hdJ
  rw [hg_one] at hdJ
  obtain ⟨heq_sum, _⟩ := covSideWallTorqueDeriv_trivialFarLoop_nonneg L hβ.le σ₀ X_gen X ξ pq U₀
  refine ⟨U₀, _, hdJ, ?_⟩
  rw [heq_sum, hK_val]
  have hterm_pos : 0 < frobInner (canonicalLieBasis L i₀).1
      (X_gen.1 * (oneParam L e_j ε₀).1.1 - (oneParam L e_j ε₀).1.1 * X_gen.1) ^ 2 :=
    sq_pos_of_ne_zero hε₀
  have hsum_pos : 0 < ∑ i : Fin (lieDim L), frobInner (canonicalLieBasis L i).1
      (X_gen.1 * (oneParam L e_j ε₀).1.1 - (oneParam L e_j ε₀).1.1 * X_gen.1) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun i : Fin (lieDim L) ↦
          frobInner (canonicalLieBasis L i).1
            (X_gen.1 * (oneParam L e_j ε₀).1.1 - (oneParam L e_j ε₀).1.1 * X_gen.1) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  exact mul_pos hβ hsum_pos

/-! ## Section 3 (`CMCR3`): Welded Co-Moving Second-Variation Bound & Two-Wall Softening -/

/-- **`CMCR3` (`coMoving_softFibreMean_jointDerivative_cramerRao_le`).**
    Welds Root 995's `hasDerivAt_softFibreMean_jointDerivative_lift` (`LLH6`) with `CMCR1`'s
    `skewLinkFlow_softFibreMean_cramerRao` on `ymExpect4D`: at parameter `t`, the co-moving
    free-energy second variation `D₂ = E_{κ t}[J₂ t] - Var_{κ t}(J t)` satisfies
    `D₂ * E_{κ t}[S_Z^2] ≤ E_{κ t}[J₂ t] * E_{κ t}[S_Z^2] - E_{κ t}[D_Z (J t)]^2`. -/
theorem coMoving_softFibreMean_jointDerivative_cramerRao_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) {κ : ℝ → (Link4D N → carrierRange L) → ℝ}
    (hκ : ∀ τ, Continuous (κ τ)) (hκpos : ∀ τ U, 0 < κ τ U)
    {T : ℝ → (Link4D N → carrierRange L) → (Link4D N → carrierRange L)}
    (hTc : ∀ k, Continuous (T k))
    (hTmp : ∀ k, MeasurePreserving (T k)
      (linkHaar4D (carrierRange L) N) (linkHaar4D (carrierRange L) N))
    (hT0 : ∀ U, T 0 U = U)
    {J J₂ : ℝ → (Link4D N → carrierRange L) → ℝ}
    (hJ : ∀ τ, Continuous (J τ)) (hJ₂ : ∀ τ, Continuous (J₂ τ)) {C0 C1 C2 : ℝ}
    (hC0 : ∀ τ U, |wilsonPotential (matrixPlaq L) β κ τ U| ≤ C0)
    (hC1 : ∀ τ U, |J τ U| ≤ C1) (hC2 : ∀ τ U, |J₂ τ U| ≤ C2) (t : ℝ)
    (hd : ∀ k U, HasDerivAt
      (fun h : ℝ ↦ movedAlong (wilsonPotential (matrixPlaq L) β κ) T t h U)
      (movedAlong J T t k U) k)
    (hd2 : ∀ k U, HasDerivAt (fun h : ℝ ↦ movedAlong J T t h U) (movedAlong J₂ T t k U) k)
    (e₀ : Link4D N) {Z : (Link4D N → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z)
    (hZ : ∀ U U' : Link4D N → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    {S dw₀ dJ₀ : (Link4D N → carrierRange L) → ℝ}
    (hS : Continuous S) (hdw_c : Continuous dw₀) (hdJ_c : Continuous dJ₀)
    (hdw : ∀ U, HasDerivAt
      (fun r : ℝ ↦ wilsonBoltzmann4D (matrixPlaq L) β (skewLinkFlow L e₀ Z r U) *
        κ t (skewLinkFlow L e₀ Z r U)) (dw₀ U) 0)
    (hdJ : ∀ U, HasDerivAt (fun r : ℝ ↦ J t (skewLinkFlow L e₀ Z r U)) (dJ₀ U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D (matrixPlaq L) β U * κ t U * S U) :
    ∃ D₂ : ℝ,
      HasDerivAt (fun τ : ℝ ↦ softFibreMean (carrierRange L) (matrixPlaq L) β (κ τ) (J τ))
        D₂ t ∧
      D₂ * softFibreMean (carrierRange L) (matrixPlaq L) β (κ t) (fun U ↦ S U ^ 2) ≤
        softFibreMean (carrierRange L) (matrixPlaq L) β (κ t) (J₂ t) *
          softFibreMean (carrierRange L) (matrixPlaq L) β (κ t) (fun U ↦ S U ^ 2) -
        softFibreMean (carrierRange L) (matrixPlaq L) β (κ t) dJ₀ ^ 2 := by
  have hs := continuous_matrixPlaq L
  have hlift := hasDerivAt_softFibreMean_jointDerivative_lift hs β hκ hκpos hTc hTmp hT0
    hJ hJ₂ hC0 hC1 hC2 t hd hd2
  have hcr := skewLinkFlow_softFibreMean_cramerRao L β e₀ hZc hZ (hκ t) (hκpos t) (hJ t) hS
    hdw_c hdJ_c hdw hdJ hscore
  refine ⟨_, hlift, ?_⟩
  linarith [hcr]

/-- **`CMCR3` (`stapled_integratedSlice_secondDifference_le_mean_sub_skewCramerRao_of_transMove`).**
    Welds Root 1025's finite-turn second-difference inequality (`CMV4`, keeping `- (1 / 5) * Var`)
    with `skewLinkFlow_softFibreMean_cramerRao` on `ymExpect4D` and `stapledBlockKer`: along any
    off-`e₀` configuration-adapted skew-Haar probe `Z` (such as `covSideWallGenerator`, whose
    directional derivative does not cancel at conjugation-invariant coarse fields), the finite-turn
    integrated-slice second difference subtracts
    `(E[dpp]^2 + E[dpm]^2) / (5 * E[S^2])`. -/
theorem stapled_integratedSlice_secondDifference_le_mean_sub_skewCramerRao_of_transMove
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (σ₀ : Equiv.Perm (Fin 4))
    (W V : Link4D Nc → carrierRange L)
    (hp1 : ∀ U, |transFirstDiff (carrierRangeRep L) hNf a β σ₀ W V U| ≤ 1)
    (hm1 : ∀ U, |transFirstDiff (carrierRangeRep L) hNf a β σ₀ W⁻¹ V U| ≤ 1)
    (e₀ : Link4D Nf) {Z : (Link4D Nf → carrierRange L) → rangeTangent L}
    (hZc : Continuous Z)
    (hZ : ∀ U U' : Link4D Nf → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
    {S dw₀ dpp dpm : (Link4D Nf → carrierRange L) → ℝ}
    (hS : Continuous S) (hdw_c : Continuous dw₀)
    (hdpp_c : Continuous dpp) (hdpm_c : Continuous dpm)
    (hdw : ∀ U, HasDerivAt
      (fun r : ℝ ↦ wilsonBoltzmann4D (matrixPlaq L) β (skewLinkFlow L e₀ Z r U) *
        stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
          (skewLinkFlow L e₀ Z r U) V) (dw₀ U) 0)
    (hdpp : ∀ U, HasDerivAt
      (fun r : ℝ ↦ transFirstDiff (carrierRangeRep L) hNf a β σ₀ W V
        (skewLinkFlow L e₀ Z r U)) (dpp U) 0)
    (hdpm : ∀ U, HasDerivAt
      (fun r : ℝ ↦ transFirstDiff (carrierRangeRep L) hNf a β σ₀ W⁻¹ V
        (skewLinkFlow L e₀ Z r U)) (dpm U) 0)
    (hscore : ∀ U, dw₀ U = wilsonBoltzmann4D (matrixPlaq L) β U *
      stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V * S U)
    (hSpos : 0 < softFibreMean (carrierRange L) (matrixPlaq L) β
      (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
      (fun U ↦ S U ^ 2)) :
    -Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
          (fun U ↦
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U (V * W))) +
        -Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
          (fun U ↦
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U (V * W⁻¹))) -
        2 * -Real.log (ymExpect4D (carrierRange L) (matrixPlaq L) β Nf
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)) ≤
      softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (transFirstDiff (carrierRangeRep L) hNf a β σ₀ W V) +
        softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (transFirstDiff (carrierRangeRep L) hNf a β σ₀ W⁻¹ V) -
        (softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            dpp ^ 2 +
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            dpm ^ 2) /
          (5 * softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            (fun U ↦ S U ^ 2)) := by
  have hchar : charPlaq (carrierRange L) (carrierRangeRep L) = matrixPlaq L :=
    funext fun _ ↦ rfl
  have hs := continuous_matrixPlaq L
  have hκc := continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V
  have hκpos : ∀ U : Link4D Nf → carrierRange L,
      0 < stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V :=
    fun U ↦ stapledBlockKer_pos (carrierRange L) hs a U V
  have hcmv := stapled_integratedSlice_secondDifference_le_mean_sub_var_of_transMove
    (carrierRange L) (carrierRangeRep L) hNf a β σ₀ W V hp1 hm1
  rw [hchar] at hcmv
  have hcrp := skewLinkFlow_softFibreMean_cramerRao L β e₀ hZc hZ hκc hκpos
    (continuous_transFirstDiff (carrierRangeRep L) hNf a β σ₀ W V) hS hdw_c hdpp_c hdw hdpp hscore
  have hcrm := skewLinkFlow_softFibreMean_cramerRao L β e₀ hZc hZ hκc hκpos
    (continuous_transFirstDiff (carrierRangeRep L) hNf a β σ₀ W⁻¹ V) hS hdw_c hdpm_c hdw hdpm
    hscore
  have h5S : 0 < 5 * softFibreMean (carrierRange L) (matrixPlaq L) β
      (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
      (fun U ↦ S U ^ 2) := by linarith
  have hdiv :
      (softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          dpp ^ 2 +
        softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          dpm ^ 2) /
        (5 * softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ S U ^ 2)) ≤
      (softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (transFirstDiff (carrierRangeRep L) hNf a β σ₀ W V) +
        softFibreVar (carrierRange L) (matrixPlaq L) β
          (fun U ↦ stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (transFirstDiff (carrierRangeRep L) hNf a β σ₀ W⁻¹ V)) / 5 := by
    rw [div_le_div_iff₀ h5S (by norm_num : (0 : ℝ) < 5)]
    linarith
  linarith

/-- **`CMCR3` (`twoWall_roughMisalignment_or_smoothParamagnetic_softening`).**
    Two-wall integrated-slice softening dichotomy on `ymExpect4D` and `stapledBlockKer` at every
    positive continuous fine weight `ω`:
    - **Wall 1 (Rough Misalignment):** at every coarse configuration `V`, if the fibre mean of
      `stapledLinkDeficit` at `ℓ₀` is at least `η₀`, `sliceLinkHessianTrace` drops to at most
      `k * a - (k / d) * a * η₀`, and its `coarseSliceExpect` over `V` is unconditionally at most
      `2 * d * k * a^2 / (k + 2 * d * a) < k * a` (for `a > 0`);
    - **Wall 2 (Smooth Co-Moving Paramagnetic Drop):** at every coarse configuration `V` (including
      aligned configurations where `stapledLinkDeficit < η₀`), along any `linkHaar4D`-preserving
      co-moving lift `T` and any off-`e₀` gauge-covariant skew-Haar probe `Z`, the directional
      second variation `D₂` is bounded above by `E[J₂] - E[D_Z J₁]^2 / E[S_Z^2]` (in cleared
      form). -/
theorem twoWall_roughMisalignment_or_smoothParamagnetic_softening
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {a : ℝ} (ha : 0 < a) (β η₀ : ℝ)
    {ω : (Link4D Nf → carrierRange L) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (ℓ₀ : Link4D Nc) (V : Link4D Nc → carrierRange L) :
    (coarseSliceExpect L (Nf := Nf) (Nc := Nc) a β ω
        (fun V' ↦ sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀ V') ≤
      (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) ∧
      (2 * (L.repDim : ℝ) * (lieDim L : ℝ) * a ^ 2) /
        ((lieDim L : ℝ) + 2 * (L.repDim : ℝ) * a) < (lieDim L : ℝ) * a) ∧
    ((η₀ ≤ softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) →
        sliceLinkHessianTrace L (Nf := Nf) (Nc := Nc) a β ω ℓ₀ V ≤
          (lieDim L : ℝ) * a - ((lieDim L : ℝ) / (L.repDim : ℝ)) * a * η₀) ∧
      (softFibreMean (carrierRange L) (matrixPlaq L) β
          (fun U ↦ ω U *
            stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
          (fun U ↦ stapledLinkDeficit L U ℓ₀ (V ℓ₀)) < η₀ →
        ∀ (e₀ : Link4D Nf) (Z : (Link4D Nf → carrierRange L) → rangeTangent L)
          (_hZc : Continuous Z)
          (_hZ : ∀ U U' : Link4D Nf → carrierRange L, (∀ e ≠ e₀, U e = U' e) → Z U = Z U')
          (p S dw₀ dp₀ : (Link4D Nf → carrierRange L) → ℝ)
          (_hp : Continuous p) (_hS : Continuous S)
          (_hdw_c : Continuous dw₀) (_hdp_c : Continuous dp₀)
          (_hdw : ∀ U, HasDerivAt
            (fun r : ℝ ↦ wilsonBoltzmann4D (matrixPlaq L) β (skewLinkFlow L e₀ Z r U) *
              (ω (skewLinkFlow L e₀ Z r U) *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a
                  (skewLinkFlow L e₀ Z r U) V)) (dw₀ U) 0)
          (_hdp : ∀ U, HasDerivAt (fun r : ℝ ↦ p (skewLinkFlow L e₀ Z r U)) (dp₀ U) 0)
          (_hscore : ∀ U, dw₀ U = wilsonBoltzmann4D (matrixPlaq L) β U *
            (ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) *
              S U),
          softFibreMean (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
            dp₀ ^ 2 ≤
          softFibreVar (carrierRange L) (matrixPlaq L) β
            (fun U ↦ ω U *
              stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V) p *
            softFibreMean (carrierRange L) (matrixPlaq L) β
              (fun U ↦ ω U *
                stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V)
              (fun U ↦ S U ^ 2))) := by
  have hexp := expected_sliceLinkHessianTrace_softening_le L ha β hω hωpos ℓ₀
  refine ⟨⟨hexp.1, hexp.2.1⟩, ⟨fun hrough ↦ ?_, fun _ e₀ Z hZc hZ p S dw₀ dp₀ hp hS hdw_c hdp_c
      hdw hdp hscore ↦ ?_⟩⟩
  · have htr := sliceLinkHessianTrace_le_sub_deficit L a β hω hωpos ℓ₀ V
    have hk_pos : 0 < (lieDim L : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L))
    have hd_pos : 0 < (L.repDim : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) L.hrepDim)
    have hcoef_nn : 0 ≤ ((lieDim L : ℝ) / (L.repDim : ℝ)) * a := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrough hcoef_nn
    linarith
  · have hs := continuous_matrixPlaq L
    have hκc : Continuous fun U : Link4D Nf → carrierRange L ↦
        ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V :=
      hω.mul (continuous_stapledBlockKer_left (carrierRange L) (Nf := Nf) (Nc := Nc) hs a V)
    have hκpos : ∀ U : Link4D Nf → carrierRange L,
        0 < ω U * stapledBlockKer (carrierRange L) (Nf := Nf) (Nc := Nc) (matrixPlaq L) a U V :=
      fun U ↦ mul_pos (hωpos U) (stapledBlockKer_pos (carrierRange L) hs a U V)
    exact skewLinkFlow_softFibreMean_cramerRao L β e₀ hZc hZ hκc hκpos hp hS hdw_c hdp_c
      hdw hdp hscore

end

end Aperanton.CoMovingFirstOrderTorqueAndCramerRaoParamagneticDrop4D
