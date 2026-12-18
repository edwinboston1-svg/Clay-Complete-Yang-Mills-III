/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D
import Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D

/-!
# The gap from the one-sided forms of the step at a depth, and the fall of their loss

Namespace `Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D`.

For every compact connected simple Lie group, cold boxes at unbounded couplings, the divergence
of the last cold couplings and the mass gap of the time-slice datum along them follow from the
one-sided forms of the step of the comparison, asked AFTER ANY FURTHER COMMON KERNELS onto
coarser boxes of any shape, at any colder coupling and with the constant loss `131 / 6300`. The
energies and the means of the hypotheses are those of the coarser boxes.

* `pushWeight_mul_pos`: a kernel `≥ 0` keeps a pushed weight positive under a positive
  continuous factor.
* `integral_mul_log_le_integral_pushWeight_mul_log`: for a continuous weight `C ≥ 0`, a
  continuous `ρ > 0` and a continuous kernel `R ≥ 0` of unit integral with `pushWeight R C > 0`,
  `∫ C log ρ ≤ ∫ (pushWeight R C) log (pushWeight R (C ρ) / pushWeight R C)`: the mean of the
  logarithm of the ratio of two weights does not fall when both weights are pushed by one
  kernel (`integral_mul_log_le` at every coarser configuration, then `integral_pushWeight`).
* `log_mean_loss_le_of_further_common_kernels`: THE FALL OF THE LOSS WITH THE DEPTH. The loss
  `2 log ⟨ρ_h⟩ - ⟨log ρ_f⟩` of the one-sided form of the step
  (`comparison_step_le_of_log_mean_of_common_kernel`) at the kernels `compKer Q_h R_h`,
  `compKer Q_f R_f` is at most its loss at `Q_h`, `Q_f`, for continuous kernels `R_h`, `R_f` of
  unit integral with `R_f ≥ 0`: the mean of `ρ_h` is the same at every depth and the mean of
  `log ρ_f` does not fall. At every depth the loss is at least the difference of the two
  comparisons, so the losses along a tower of common kernels fall and stay above that
  difference.
* `simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`: cold boxes at unbounded
  couplings, the gap `(13 / 80) / (M a_UV)` along the last cold couplings and their divergence,
  from `2 log ⟨ρ_h⟩ - ⟨log ρ_f⟩ ≤ 131 / 6300` after further common kernels onto coarser boxes
  of any shape (`Q_f ≥ 0`, `ρ_f > 0` continuous; no sign of `K_h`, `K_f`, `Q_h`, `ρ_h`).
* `simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`: the same from two
  bounds between the weights of the coarser boxes, `P_h ≤ exp (κ_h + ε_h E_h) C_h` and
  `exp (κ_f - ε_f E_f) C_f ≤ P_f`, with
  `2 κ_h - κ_f + 2 log ⟨exp (ε_h E_h)⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`, the two means taken with the
  coarse weights `C_h`, `C_f` of the side `N` at the colder coupling on the coarser boxes.
* `exp_le_one_add_add_sq_mul_exp_abs`, `log_mean_exp_centred_le`: THE CENTRED EXPONENTIAL MEAN
  IS OF THE SECOND ORDER. For a weight `C ≥ 0`, a function `E` with the mean `m` under `C` and
  `|E - m| ≤ c`: `log ⟨exp (ε (E - m))⟩ ≤ ε² exp (|ε| c) ⟨(E - m)²⟩`.
* `comparison_step_le_of_relative_bounds_and_centred_exp_moment`,
  `comparison_step_le_of_relative_bounds_and_centred_variance`: the step with the energy of the
  half box read from its mean, `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`. The mean of `E_h` goes
  into the constant `κ_h`, and what the half box adds to the loss beyond `2 κ_h` is
  `2 log ⟨exp (ε_h (E_h - m_h))⟩ ≤ 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩`.
* `simple_gap_along_lastCold_and_tendsto_of_centred_relative_bounds_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_centred_variance_at_a_depth`: cold boxes at
  unbounded couplings, the gap along the last cold couplings and their divergence from the
  centred bounds, with the budget
  `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`.
* `comparison_step_le_of_doubly_centred_relative_bounds`,
  `comparison_step_le_of_doubly_centred_relative_bounds_and_variance`,
  `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_relative_bounds_at_a_depth`,
  `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_variance_at_a_depth`: BOTH BOXES READ
  FROM THEIR MEANS. With the lower bound written `exp (κ_f - ε_f (E_f - m_f)) C_f ≤ P_f`, `m_f`
  the mean of `E_f` under `C_f`, no term of the budget carries `ε_f`: it is
  `2 κ_h - κ_f + 2 log ⟨exp (ε_h (E_h - m_h))⟩`, at most
  `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩`. The first-order part of the loss is
  then `2 κ_h - κ_f` alone; it is the difference of the means of the two logarithms when the
  two bounds are equalities, and it carries any gap between the two constants otherwise.
-/

set_option autoImplicit false

namespace Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D

open Filter MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.UnboundedCold Aperanton.SwapDefectEnlargement
open Aperanton.OptimalFourDimSymBoxContraction4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D
open Aperanton.ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D
open Aperanton.IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D
open Aperanton.GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Section 1. The mean of the logarithm of a ratio under a further kernel -/

section Fall

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- A kernel `≥ 0` keeps a pushed weight positive under a positive continuous factor: if
    `pushWeight R C V > 0` for a continuous `C ≥ 0`, then `pushWeight R (C ρ) V > 0` for every
    continuous `ρ > 0`. -/
theorem pushWeight_mul_pos {R : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hR : Continuous (Function.uncurry R)) (hR0 : ∀ U V, 0 ≤ R U V)
    {C ρ : (Link4D Nf → G) → ℝ} (hC : Continuous C) (hC0 : ∀ U, 0 ≤ C U)
    (hρ : Continuous ρ) (hρ0 : ∀ U, 0 < ρ U) {V : Link4D Nc → G}
    (hpos : 0 < pushWeight R C V) :
    0 < pushWeight R (fun U ↦ C U * ρ U) V := by
  obtain ⟨U₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hρ.continuousOn
  have hmin' : ∀ U, ρ U₀ ≤ ρ U := fun U ↦ isMinOn_iff.mp hmin U (Set.mem_univ U)
  have hRV : Continuous fun U : Link4D Nf → G ↦ R U V :=
    hR.comp (continuous_id.prodMk continuous_const)
  have hi1 : Integrable (fun U : Link4D Nf → G ↦ R U V * (C U * ρ U₀)) (linkHaar4D G Nf) :=
    (hRV.mul (hC.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun U : Link4D Nf → G ↦ R U V * (C U * ρ U)) (linkHaar4D G Nf) :=
    (hRV.mul (hC.mul hρ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : pushWeight R C V * ρ U₀ =
      ∫ U, R U V * (C U * ρ U₀) ∂(linkHaar4D G Nf) := by
    unfold pushWeight
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    change R U V * C U * ρ U₀ = R U V * (C U * ρ U₀)
    ring
  calc (0 : ℝ) < pushWeight R C V * ρ U₀ := mul_pos hpos (hρ0 U₀)
    _ = ∫ U, R U V * (C U * ρ U₀) ∂(linkHaar4D G Nf) := heq
    _ ≤ ∫ U, R U V * (C U * ρ U) ∂(linkHaar4D G Nf) :=
        integral_mono hi1 hi2 fun U ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmin' U) (hC0 U)) (hR0 U V)

/-- **The mean of the logarithm of the ratio of two weights does not fall under a further
    kernel.** For a continuous weight `C ≥ 0`, a continuous `ρ > 0` and a continuous kernel
    `R ≥ 0` of unit integral with `pushWeight R C > 0` at every coarser configuration:

    `∫ C log ρ ≤ ∫ (pushWeight R C) log (pushWeight R (C ρ) / pushWeight R C)`.

    The left side is the mean of the logarithm of the ratio of the weights `C ρ` and `C`; the
    right side is the same mean for the two pushed weights. -/
theorem integral_mul_log_le_integral_pushWeight_mul_log
    {R : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hR : Continuous (Function.uncurry R))
    (hRn : ∀ U, ∫ V, R U V ∂(linkHaar4D G Nc) = 1) (hR0 : ∀ U V, 0 ≤ R U V)
    {C ρ : (Link4D Nf → G) → ℝ} (hC : Continuous C) (hC0 : ∀ U, 0 ≤ C U)
    (hρ : Continuous ρ) (hρ0 : ∀ U, 0 < ρ U) (hpos : ∀ V, 0 < pushWeight R C V) :
    ∫ U, C U * Real.log (ρ U) ∂(linkHaar4D G Nf) ≤
      ∫ V, pushWeight R C V *
        Real.log (pushWeight R (fun U ↦ C U * ρ U) V / pushWeight R C V)
          ∂(linkHaar4D G Nc) := by
  have hlogρ : Continuous fun U ↦ Real.log (ρ U) := hρ.log fun U ↦ (hρ0 U).ne'
  have hF : Continuous fun U ↦ C U * Real.log (ρ U) := hC.mul hlogρ
  have hposI : ∀ V, 0 < pushWeight R (fun U ↦ C U * ρ U) V := fun V ↦
    pushWeight_mul_pos hR hR0 hC hC0 hρ hρ0 (hpos V)
  have hcC : Continuous (pushWeight R C) := continuous_pushWeight hR hC
  have hcI : Continuous (pushWeight R fun U ↦ C U * ρ U) :=
    continuous_pushWeight hR (hC.mul hρ)
  have hcL : Continuous (pushWeight R fun U ↦ C U * Real.log (ρ U)) :=
    continuous_pushWeight hR hF
  have hcR : Continuous fun V ↦ pushWeight R C V *
      Real.log (pushWeight R (fun U ↦ C U * ρ U) V / pushWeight R C V) :=
    hcC.mul ((hcI.div hcC fun V ↦ (hpos V).ne').log fun V ↦
      (div_pos (hposI V) (hpos V)).ne')
  have hpt : ∀ V, pushWeight R (fun U ↦ C U * Real.log (ρ U)) V ≤ pushWeight R C V *
      Real.log (pushWeight R (fun U ↦ C U * ρ U) V / pushWeight R C V) := by
    intro V
    have hRV : Continuous fun U : Link4D Nf → G ↦ R U V :=
      hR.comp (continuous_id.prodMk continuous_const)
    have hL1 : pushWeight R (fun U ↦ C U * Real.log (ρ U)) V =
        ∫ U, R U V * C U * Real.log (ρ U) ∂(linkHaar4D G Nf) := by
      unfold pushWeight
      exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (mul_assoc _ _ _).symm)
    have hI1 : pushWeight R (fun U ↦ C U * ρ U) V =
        ∫ U, R U V * C U * ρ U ∂(linkHaar4D G Nf) := by
      unfold pushWeight
      exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (mul_assoc _ _ _).symm)
    have hC1 : pushWeight R C V = ∫ U, R U V * C U ∂(linkHaar4D G Nf) := rfl
    have hm : 0 < ∫ U, R U V * C U ∂(linkHaar4D G Nf) := hpos V
    have hI : 0 < ∫ U, R U V * C U * ρ U ∂(linkHaar4D G Nf) := by
      rw [← hI1]
      exact hposI V
    have h := integral_mul_log_le (linkHaar4D G Nf) (W := fun U ↦ R U V * C U) (ρ := ρ)
      (fun U ↦ mul_nonneg (hR0 U V) (hC0 U)) hρ0 hm hI
      (((hRV.mul hC).mul hlogρ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [hL1, hI1, hC1]
    exact h
  calc ∫ U, C U * Real.log (ρ U) ∂(linkHaar4D G Nf)
      = ∫ V, pushWeight R (fun U ↦ C U * Real.log (ρ U)) V ∂(linkHaar4D G Nc) :=
        (integral_pushWeight hR hRn hF).symm
    _ ≤ ∫ V, pushWeight R C V *
          Real.log (pushWeight R (fun U ↦ C U * ρ U) V / pushWeight R C V)
            ∂(linkHaar4D G Nc) :=
        integral_mono
          (hcL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hpt

end Fall

/-! ## Section 2. The fall of the loss of the one-sided form with the depth -/

/-- **The fall of the loss of the one-sided form with the depth.** Let `K_h`, `K_f` be the
    block kernels of the step from the two boxes of the side `2N` to those of the side `N`,
    `Q_h`, `Q_f` further common kernels onto coarser boxes (`Q_f ≥ 0`), and `ρ_h`, `ρ_f` the
    ratios of the pushed weights to the coarse weights there (`ρ_f > 0` continuous), as in
    `comparison_step_le_of_log_mean_of_common_kernel`. Let `R_h`, `R_f` be continuous kernels
    of unit integral onto still coarser boxes, `R_f ≥ 0`, with ratios `ρ_h'`, `ρ_f'` at the
    kernels `compKer Q_h R_h`, `compKer Q_f R_f`, the coarse weight of `compKer Q_f R_f` being
    positive. Then the loss `2 log ⟨ρ_h'⟩ - ⟨log ρ_f'⟩` at the deeper kernels is at most the
    loss `2 log ⟨ρ_h⟩ - ⟨log ρ_f⟩` at `Q_h`, `Q_f`. -/
theorem log_mean_loss_le_of_further_common_kernels {s : G → ℝ} (hs : Continuous s)
    (y y' : ℝ) (N : ℕ) [NeZero N]
    {Mh Mf Mh' Mf' : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    [∀ μ, NeZero (Mh' μ)] [∀ μ, NeZero (Mf' μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh)) (hKf : Continuous (Function.uncurry Kf))
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh)) (hQf : Continuous (Function.uncurry Qf))
    (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Rh : (Link4D Mh → G) → (Link4D Mh' → G) → ℝ}
    {Rf : (Link4D Mf → G) → (Link4D Mf' → G) → ℝ}
    (hRh : Continuous (Function.uncurry Rh))
    (hRhn : ∀ V, ∫ V', Rh V V' ∂(linkHaar4D G Mh') = 1)
    (hRf : Continuous (Function.uncurry Rf))
    (hRfn : ∀ V, ∫ V', Rf V V' ∂(linkHaar4D G Mf') = 1) (hRf0 : ∀ V V', 0 ≤ Rf V V')
    {ρh : (Link4D Mh → G) → ℝ} {ρf : (Link4D Mf → G) → ℝ}
    (hρfc : Continuous ρf) (hρf0 : ∀ V, 0 < ρf V)
    (hρh : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V =
      coarseBoltzmann4D G Qh s y V * ρh V)
    (hρf : ∀ V, pushWeight Qf (coarseBoltzmann4D G Kf s y') V =
      coarseBoltzmann4D G Qf s y V * ρf V)
    {ρh' : (Link4D Mh' → G) → ℝ} {ρf' : (Link4D Mf' → G) → ℝ}
    (hρh' : ∀ V', pushWeight (compKer Qh Rh) (coarseBoltzmann4D G Kh s y') V' =
      coarseBoltzmann4D G (compKer Qh Rh) s y V' * ρh' V')
    (hρf' : ∀ V', pushWeight (compKer Qf Rf) (coarseBoltzmann4D G Kf s y') V' =
      coarseBoltzmann4D G (compKer Qf Rf) s y V' * ρf' V')
    (hposf : ∀ V', 0 < coarseBoltzmann4D G (compKer Qf Rf) s y V') :
    2 * Real.log ((∫ V', coarseBoltzmann4D G (compKer Qh Rh) s y V' * ρh' V'
            ∂(linkHaar4D G Mh')) / wilsonPartition4D G s y (boxHalf4D N)) -
        (∫ V', coarseBoltzmann4D G (compKer Qf Rf) s y V' * Real.log (ρf' V')
            ∂(linkHaar4D G Mf')) / wilsonPartition4D G s y (boxFull4D N) ≤
      2 * Real.log ((∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y (boxHalf4D N)) -
        (∫ V, coarseBoltzmann4D G Qf s y V * Real.log (ρf V) ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N) := by
  have hPh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hPf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hCf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  -- the half box: the mean of the ratio is the same at every depth
  have hh : ∫ V', coarseBoltzmann4D G (compKer Qh Rh) s y V' * ρh' V' ∂(linkHaar4D G Mh') =
      ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) := by
    calc ∫ V', coarseBoltzmann4D G (compKer Qh Rh) s y V' * ρh' V' ∂(linkHaar4D G Mh')
        = ∫ V', pushWeight Rh (pushWeight Qh (coarseBoltzmann4D G Kh s y')) V'
            ∂(linkHaar4D G Mh') :=
          integral_congr_ae (Filter.Eventually.of_forall fun V' ↦
            (hρh' V').symm.trans (pushWeight_compKer hQh hRh hPh V'))
      _ = ∫ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ∂(linkHaar4D G Mh) :=
          integral_pushWeight hRh hRhn (continuous_pushWeight hQh hPh)
      _ = ∫ V, coarseBoltzmann4D G Qh s y V * ρh V ∂(linkHaar4D G Mh) :=
          integral_congr_ae (Filter.Eventually.of_forall fun V ↦ hρh V)
  -- the full box: the mean of the logarithm of the ratio does not fall
  have hfun : (fun V ↦ coarseBoltzmann4D G Qf s y V * ρf V) =
      pushWeight Qf (coarseBoltzmann4D G Kf s y') := funext fun V ↦ (hρf V).symm
  have hCf' : ∀ V', coarseBoltzmann4D G (compKer Qf Rf) s y V' =
      pushWeight Rf (coarseBoltzmann4D G Qf s y) V' := fun V' ↦
    coarseBoltzmann4D_compKer hQf hRf hs y V'
  have hposR : ∀ V', 0 < pushWeight Rf (coarseBoltzmann4D G Qf s y) V' := fun V' ↦ by
    rw [← hCf' V']
    exact hposf V'
  have hfall := integral_mul_log_le_integral_pushWeight_mul_log hRf hRfn hRf0 hCf
    (coarseBoltzmann4D_nonneg hQf0 s y) hρfc hρf0 hposR
  have hratio : ∀ V', pushWeight Rf (fun V ↦ coarseBoltzmann4D G Qf s y V * ρf V) V' /
      pushWeight Rf (coarseBoltzmann4D G Qf s y) V' = ρf' V' := by
    intro V'
    rw [hfun, ← pushWeight_compKer hQf hRf hPf V', hρf' V', ← hCf' V']
    exact mul_div_cancel_left₀ _ (hposf V').ne'
  have hfunR : (fun V' ↦ pushWeight Rf (coarseBoltzmann4D G Qf s y) V' *
      Real.log (pushWeight Rf (fun V ↦ coarseBoltzmann4D G Qf s y V * ρf V) V' /
        pushWeight Rf (coarseBoltzmann4D G Qf s y) V')) =
      fun V' ↦ coarseBoltzmann4D G (compKer Qf Rf) s y V' * Real.log (ρf' V') :=
    funext fun V' ↦ by rw [hratio V', hCf' V']
  have hf : ∫ V, coarseBoltzmann4D G Qf s y V * Real.log (ρf V) ∂(linkHaar4D G Mf) ≤
      ∫ V', coarseBoltzmann4D G (compKer Qf Rf) s y V' * Real.log (ρf' V')
        ∂(linkHaar4D G Mf') := by
    rw [← hfunR]
    exact hfall
  have hZ : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hdiv := div_le_div_of_nonneg_right hf hZ.le
  rw [hh]
  linarith

/-! ## Section 3. Every compact connected simple Lie group -/

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the one-sided form of the step after further common kernels.** Let `(G, L)`
    be a compact connected simple Lie group, `s` its plaquette function, `M > 0` a base side,
    `a_UV > 0` a spacing and `Δ > 0` a shift. Suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, continuous block kernels `K_h`, `K_f` of unit integral from the two
    boxes of the side `2 N` to those of the side `N`, continuous further kernels `Q_h`, `Q_f`
    of unit integral onto coarser boxes of any shape with `Q_f ≥ 0`, and ratios `ρ_h`, `ρ_f`
    (`ρ_f > 0` continuous) of the pushed weights at `β_f` to the coarse weights `C_h`, `C_f` of
    the side `N` at `β_c` on the coarser boxes, with

    `2 log ⟨ρ_h⟩ - ⟨log ρ_f⟩ ≤ 131 / 6300`,

    the two means taken with `C_h` and with `C_f`. Then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base
    has the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (ρh : (Link4D Mh → G) → ℝ) (ρf : (Link4D Mf → G) → ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous ρf ∧ (∀ V, 0 < ρf V) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V =
            coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * ρh V) ∧
          (∀ V, pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V =
            coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * ρf V) ∧
          2 * Real.log ((∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * ρh V
                  ∂(linkHaar4D G Mh)) /
                wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N)) -
              (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Real.log (ρf V)
                  ∂(linkHaar4D G Mf)) /
                wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, ρh, ρf, hKh, hKhn, hKf, hKfn, hQh,
      hQhn, hQf, hQfn, hQf0, hρfc, hρf0, hρh, hρf, hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_log_mean_of_common_kernel hs h1 hy' N hKh hKhn hKf hKfn
      hQh hQhn hQf hQfn hQf0 hρfc hρf0 hρh hρf
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from two bounds between the weights of the coarser boxes.** With the group, the
    base side, the spacing and the shift as before: suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, block kernels `K_h`, `K_f` and further kernels `Q_h`, `Q_f` as in
    `simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`, and continuous energies
    `E_h`, `E_f` of the coarser boxes with

    `P_h ≤ exp (κ_h + ε_h E_h) C_h`,   `exp (κ_f - ε_f E_f) C_f ≤ P_f`

    at every configuration of the coarser boxes (`P` the pushed weights at `β_f`, `C` the
    coarse weights of the side `N` at `β_c`), and

    `2 κ_h - κ_f + 2 log ⟨exp (ε_h E_h)⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`,

    the two means taken with `C_h` and with `C_f`. Then cold boxes exist at unbounded
    couplings, the datum of the time-slice fields along the last cold couplings of the base
    has the mass gap `(13 / 80) / (M a_UV)`, and the last cold couplings tend to infinity. -/
theorem simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ) (κh κf εh εf : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * Eh V) * coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * Ef V) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf +
              2 * Real.log ((∫ V, Real.exp (εh * Eh V) *
                    coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V ∂(linkHaar4D G Mh)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N)) +
              εf * ((∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
                    ∂(linkHaar4D G Mf)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N)) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, hKh, hKhn,
      hKf, hKfn, hQh, hQhn, hQf, hQfn, hQf0, hEhc, hEfc, hup, hlo, hloss⟩ :=
      hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_relative_bounds_and_exp_moment hs h1 hy' N hKh hKhn hKf
      hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-! ## Section 4. The centred form: the exponential mean is of the second order -/

/-- For every real `x`: `exp x ≤ 1 + x + x² exp |x|`. -/
theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have he1 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  by_cases hx : |x| ≤ 1
  · have h2 : Real.exp x - 1 - x ≤ x ^ 2 :=
      (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ Real.exp |x| - 1)]
  · have hx1 : 1 < |x| := not_le.mp hx
    have hexp : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have hneg : -|x| ≤ x := neg_abs_le x
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h1 : 0 ≤ (|x| - 1) * ((|x| + 1) * Real.exp |x| - 1) := by
      refine mul_nonneg (by linarith) ?_
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ |x| + 1)
        (by linarith : (0 : ℝ) ≤ Real.exp |x| - 1)]
    rw [hsq]
    nlinarith [h1]

/-- For positive `Z`, `I` with `I ≤ Z + a V`: `log (I / Z) ≤ a (V / Z)`. -/
theorem log_div_le_of_le_add {I Z V a : ℝ} (hZ : 0 < Z) (hI : 0 < I) (h : I ≤ Z + a * V) :
    Real.log (I / Z) ≤ a * (V / Z) := by
  have h1 : Real.log (I / Z) ≤ I / Z - 1 := Real.log_le_sub_one_of_pos (div_pos hI hZ)
  have h2 : I / Z ≤ (Z + a * V) / Z := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hZ.le)
  have h3 : (Z + a * V) / Z = 1 + a * (V / Z) := by
    rw [add_div, div_self hZ.ne', mul_div_assoc]
  linarith

/-- **The logarithm of a centred exponential mean is of the second order.** For a weight
    `C ≥ 0` of positive integral, a function `E` whose mean under `C` is `m` and with
    `|E - m| ≤ c`, and every real `ε`:

    `log ⟨exp (ε (E - m))⟩ ≤ ε² exp (|ε| c) ⟨(E - m)²⟩`,

    the two means taken with `C`. -/
theorem log_mean_exp_centred_le {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    {C E : Ξ → ℝ} (hC : ∀ x, 0 ≤ C x) (hCi : Integrable C μ) {ε m c : ℝ}
    (hc : ∀ x, |E x - m| ≤ c)
    (hCE : Integrable (fun x ↦ (E x - m) * C x) μ)
    (hCE2 : Integrable (fun x ↦ (E x - m) ^ 2 * C x) μ)
    (hexp : Integrable (fun x ↦ Real.exp (ε * (E x - m)) * C x) μ)
    (hZ : 0 < ∫ x, C x ∂μ) (hm : ∫ x, (E x - m) * C x ∂μ = 0) :
    Real.log ((∫ x, Real.exp (ε * (E x - m)) * C x ∂μ) / ∫ x, C x ∂μ) ≤
      ε ^ 2 * Real.exp (|ε| * c) * ((∫ x, (E x - m) ^ 2 * C x ∂μ) / ∫ x, C x ∂μ) := by
  have habs : ∀ x, |ε * (E x - m)| ≤ |ε| * c := by
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg ε)
  have hpt : ∀ x, Real.exp (ε * (E x - m)) * C x ≤
      C x + ε * ((E x - m) * C x) +
        ε ^ 2 * Real.exp (|ε| * c) * ((E x - m) ^ 2 * C x) := by
    intro x
    have h1 := exp_le_one_add_add_sq_mul_exp_abs (ε * (E x - m))
    have h2 : Real.exp |ε * (E x - m)| ≤ Real.exp (|ε| * c) :=
      Real.exp_le_exp.mpr (habs x)
    have h3 : (ε * (E x - m)) ^ 2 * Real.exp |ε * (E x - m)| ≤
        (ε * (E x - m)) ^ 2 * Real.exp (|ε| * c) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h4 : Real.exp (ε * (E x - m)) ≤
        1 + ε * (E x - m) + (ε * (E x - m)) ^ 2 * Real.exp (|ε| * c) := by linarith
    calc Real.exp (ε * (E x - m)) * C x
        ≤ (1 + ε * (E x - m) + (ε * (E x - m)) ^ 2 * Real.exp (|ε| * c)) * C x :=
          mul_le_mul_of_nonneg_right h4 (hC x)
      _ = C x + ε * ((E x - m) * C x) +
            ε ^ 2 * Real.exp (|ε| * c) * ((E x - m) ^ 2 * C x) := by ring
  have hL1 : Integrable (fun x ↦ ε * ((E x - m) * C x)) μ := hCE.const_mul ε
  have hL2 : Integrable (fun x ↦ C x + ε * ((E x - m) * C x)) μ := hCi.add hL1
  have hL3 : Integrable
      (fun x ↦ ε ^ 2 * Real.exp (|ε| * c) * ((E x - m) ^ 2 * C x)) μ := hCE2.const_mul _
  have hsum : Integrable (fun x ↦ C x + ε * ((E x - m) * C x) +
      ε ^ 2 * Real.exp (|ε| * c) * ((E x - m) ^ 2 * C x)) μ := hL2.add hL3
  have hupper : ∫ x, Real.exp (ε * (E x - m)) * C x ∂μ ≤
      (∫ x, C x ∂μ) + ε ^ 2 * Real.exp (|ε| * c) * ∫ x, (E x - m) ^ 2 * C x ∂μ := by
    have h := integral_mono hexp hsum hpt
    rw [integral_add hL2 hL3, integral_add hCi hL1, integral_const_mul, integral_const_mul,
      hm, mul_zero, add_zero] at h
    exact h
  have hlower : Real.exp (-(|ε| * c)) * ∫ x, C x ∂μ ≤
      ∫ x, Real.exp (ε * (E x - m)) * C x ∂μ := by
    have hpt2 : ∀ x, Real.exp (-(|ε| * c)) * C x ≤ Real.exp (ε * (E x - m)) * C x := by
      intro x
      have h1 : -(|ε| * c) ≤ ε * (E x - m) := by
        linarith [neg_abs_le (ε * (E x - m)), habs x]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hC x)
    have h := integral_mono (hCi.const_mul (Real.exp (-(|ε| * c)))) hexp hpt2
    rwa [integral_const_mul] at h
  have hIpos : 0 < ∫ x, Real.exp (ε * (E x - m)) * C x ∂μ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ) hlower
  exact log_div_le_of_le_add hZ hIpos hupper

/-- **The step of the comparison from relative bounds of the two coarse weights, with the
    energy of the half box read from a centre.** The step of
    `comparison_step_le_of_relative_bounds_and_exp_moment` with `E_h - m_h` in the place of
    `E_h`, for any real `m_h`: if `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h` and
    `exp (κ_f - ε_f E_f) C_f ≤ P_f`, the comparison of the side `2N` at `y'` is at most the
    comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 log ⟨exp (ε_h (E_h - m_h))⟩ + ε_f ⟨E_f⟩`. With `m_h` the mean of `E_h`
    under `C_h`, the constant `κ_h` is the constant of the uncentred bound plus `ε_h ⟨E_h⟩`. -/
theorem comparison_step_le_of_relative_bounds_and_centred_exp_moment {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh : ℝ}
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y (boxHalf4D N)) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) :=
  comparison_step_le_of_relative_bounds_and_exp_moment hs hy hy' N hKh hKhn hKf hKfn hQh hQhn
    hQf hQfn hQf0 (show Continuous (fun V ↦ Eh V - mh) from hEhc.sub continuous_const) hEfc
    hup hlo

/-- **The step of the comparison with a variance in the place of the exponential mean.** With
    the kernels of `comparison_step_le_of_relative_bounds_and_centred_exp_moment` and
    `Q_h ≥ 0`, let `m_h` be the mean of `E_h` under the coarse weight `C_h` of the half box and
    let `|E_h - m_h| ≤ c_h`. If `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h` and
    `exp (κ_f - ε_f E_f) C_f ≤ P_f`, then the comparison of the side `2N` at `y'` is at most
    the comparison of the side `N` at `y` plus

    `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩ + ε_f ⟨E_f⟩`:

    the mean of `E_h` has gone into the constant, and the term that carries `ε_h` is `ε_h²`
    times a variance. -/
theorem comparison_step_le_of_relative_bounds_and_centred_variance {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh ch : ℝ}
    (hmh : mh = (∫ V, coarseBoltzmann4D G Qh s y V * Eh V ∂(linkHaar4D G Mh)) /
      wilsonPartition4D G s y (boxHalf4D N))
    (hch : ∀ V, |Eh V - mh| ≤ ch)
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * Ef V) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * (εh ^ 2 * Real.exp (|εh| * ch) *
          ((∫ V, (Eh V - mh) ^ 2 * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y (boxHalf4D N))) +
        εf * ((∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G s y (boxFull4D N))) := by
  have hCQh : Continuous (coarseBoltzmann4D G Qh s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQh hs y
  have h1h : ∫ V, coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) =
      wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_soft_block_eq G hQh hQhn hs y
  have hZpos : 0 < wilsonPartition4D G s y (boxHalf4D N) :=
    wilsonPartition4D_pos G hs y (boxHalf4D N)
  have hcen : Continuous (fun V ↦ Eh V - mh) := hEhc.sub continuous_const
  have hCi : Integrable (coarseBoltzmann4D G Qh s y) (linkHaar4D G Mh) :=
    hCQh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEC : Integrable (fun V ↦ coarseBoltzmann4D G Qh s y V * Eh V) (linkHaar4D G Mh) :=
    (hCQh.mul hEhc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc1 : Continuous (fun V ↦ (Eh V - mh) * coarseBoltzmann4D G Qh s y V) :=
    hcen.mul hCQh
  have hc2 : Continuous (fun V ↦ (Eh V - mh) ^ 2 * coarseBoltzmann4D G Qh s y V) :=
    (hcen.pow 2).mul hCQh
  have hc3 : Continuous
      (fun V ↦ Real.exp (εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V) :=
    (Real.continuous_exp.comp (continuous_const.mul hcen)).mul hCQh
  have hmean0 : ∫ V, (Eh V - mh) * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh) = 0 := by
    have heq : (fun V ↦ (Eh V - mh) * coarseBoltzmann4D G Qh s y V) =
        fun V ↦ coarseBoltzmann4D G Qh s y V * Eh V -
          mh * coarseBoltzmann4D G Qh s y V := by
      funext V
      ring
    have hsub := integral_sub hEC (hCi.const_mul mh)
    rw [integral_const_mul, h1h] at hsub
    have hmZ : mh * wilsonPartition4D G s y (boxHalf4D N) =
        ∫ V, coarseBoltzmann4D G Qh s y V * Eh V ∂(linkHaar4D G Mh) := by
      rw [hmh]
      exact div_mul_cancel₀ _ hZpos.ne'
    rw [heq, hsub]
    linarith
  have hlog := log_mean_exp_centred_le (linkHaar4D G Mh)
    (C := coarseBoltzmann4D G Qh s y) (E := Eh) (ε := εh) (m := mh) (c := ch)
    (fun V ↦ coarseBoltzmann4D_nonneg hQh0 s y V) hCi hch
    (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by rw [h1h]; exact hZpos) hmean0
  rw [h1h] at hlog
  have hstep := comparison_step_le_of_relative_bounds_and_centred_exp_moment hs hy hy' N hKh
    hKhn hKf hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hup hlo
  linarith

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the two bounds between the weights of the coarser boxes, in the centred
    form.** The statement of `simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`
    with the energy of the half box read from a centre `m_h`:

    `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`,   `exp (κ_f - ε_f E_f) C_f ≤ P_f`,

    `2 κ_h - κ_f + 2 log ⟨exp (ε_h (E_h - m_h))⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`.

    With `m_h = ⟨E_h⟩` the constant `κ_h` is the constant of the uncentred bound plus
    `ε_h ⟨E_h⟩`. -/
theorem simple_gap_along_lastCold_and_tendsto_of_centred_relative_bounds_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ) (κh κf εh εf mh : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * Ef V) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf +
              2 * Real.log ((∫ V, Real.exp (εh * (Eh V - mh)) *
                    coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V ∂(linkHaar4D G Mh)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N)) +
              εf * ((∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
                    ∂(linkHaar4D G Mf)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N)) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  refine simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth L M ha hΔ ?_
  intro β_f N _ hN hβ
  obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, hKh,
    hKhn, hKf, hKfn, hQh, hQhn, hQf, hQfn, hQf0, hEhc, hEfc, hup, hlo, hloss⟩ :=
    hstep β_f N hN hβ
  exact ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, fun V ↦ Eh V - mh, Ef, κh, κf, εh,
    εf, hKh, hKhn, hKf, hKfn, hQh, hQhn, hQf, hQfn, hQf0, hEhc.sub continuous_const, hEfc,
    hup, hlo, hloss⟩

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the two bounds between the weights of the coarser boxes, with a variance.**
    With the group, the base side, the spacing and the shift as before: suppose that for every
    coupling `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder
    coupling `β_c` of `[0, β_f - Δ]`, block kernels `K_h`, `K_f` and further kernels
    `Q_h ≥ 0`, `Q_f ≥ 0` as before, continuous energies `E_h`, `E_f` of the coarser boxes, the
    mean `m_h` of `E_h` under `C_h` and a bound `|E_h - m_h| ≤ c_h`, with

    `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`,   `exp (κ_f - ε_f E_f) C_f ≤ P_f`,

    `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩ + ε_f ⟨E_f⟩ ≤ 131 / 6300`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. The half box enters the budget through its constant and
    through `ε_h²` times the variance of its energy. -/
theorem simple_gap_along_lastCold_and_tendsto_of_centred_variance_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf εh εf mh ch : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          (∀ U V, 0 ≤ Qh U V) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          mh = (∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * Eh V
              ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N) ∧
          (∀ V, |Eh V - mh| ≤ ch) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * Ef V) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf +
              2 * (εh ^ 2 * Real.exp (|εh| * ch) *
                ((∫ V, (Eh V - mh) ^ 2 *
                      coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V
                    ∂(linkHaar4D G Mh)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N))) +
              εf * ((∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
                    ∂(linkHaar4D G Mf)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N)) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, ch,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hmh, hch, hup, hlo,
      hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_relative_bounds_and_centred_variance hs h1 hy' N hKh hKhn
      hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh hch hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-! ## Section 5. Both boxes read from their means -/

/-- **The step of the comparison with both energies read from a centre: the term of the full
    box is zero.** With the kernels of
    `comparison_step_le_of_relative_bounds_and_centred_exp_moment`, let `m_f` be the mean of
    `E_f` under the coarse weight `C_f` of the full box, and `m_h` any real number. If
    `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h` and `exp (κ_f - ε_f (E_f - m_f)) C_f ≤ P_f`, then
    the comparison of the side `2N` at `y'` is at most the comparison of the side `N` at `y`
    plus

    `2 κ_h - κ_f + 2 log ⟨exp (ε_h (E_h - m_h))⟩`:

    the mean of the lower bound of `log ρ_f` under `C_f` is `κ_f`, and no term carries `ε_f`. -/
theorem comparison_step_le_of_doubly_centred_relative_bounds {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh mf : ℝ}
    (hmf : mf = (∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
      wilsonPartition4D G s y (boxFull4D N))
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * (Ef V - mf)) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * Real.log ((∫ V, Real.exp (εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V
              ∂(linkHaar4D G Mh)) / wilsonPartition4D G s y (boxHalf4D N))) := by
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hZpos : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hCi : Integrable (coarseBoltzmann4D G Qf s y) (linkHaar4D G Mf) :=
    hCQf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEC : Integrable (fun V ↦ coarseBoltzmann4D G Qf s y V * Ef V) (linkHaar4D G Mf) :=
    (hCQf.mul hEfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean0 : ∫ V, coarseBoltzmann4D G Qf s y V * (Ef V - mf) ∂(linkHaar4D G Mf) = 0 := by
    have heq : (fun V ↦ coarseBoltzmann4D G Qf s y V * (Ef V - mf)) =
        fun V ↦ coarseBoltzmann4D G Qf s y V * Ef V -
          mf * coarseBoltzmann4D G Qf s y V := by
      funext V
      ring
    have hsub := integral_sub hEC (hCi.const_mul mf)
    rw [integral_const_mul, h1f] at hsub
    have hmZ : mf * wilsonPartition4D G s y (boxFull4D N) =
        ∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf) := by
      rw [hmf]
      exact div_mul_cancel₀ _ hZpos.ne'
    rw [heq, hsub]
    linarith
  have hstep := comparison_step_le_of_relative_bounds_and_centred_exp_moment hs hy hy' N hKh
    hKhn hKf hKfn hQh hQhn hQf hQfn hQf0 hEhc
    (show Continuous (fun V ↦ Ef V - mf) from hEfc.sub continuous_const) (mh := mh) hup hlo
  simp only [hmean0, zero_div, mul_zero, add_zero] at hstep
  exact hstep

/-- **The same with a variance on the half box.** With `Q_h ≥ 0`, `m_h` the mean of `E_h`
    under `C_h`, `|E_h - m_h| ≤ c_h`, and `m_f` the mean of `E_f` under `C_f`: the comparison
    of the side `2N` at `y'` is at most the comparison of the side `N` at `y` plus
    `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩`. -/
theorem comparison_step_le_of_doubly_centred_relative_bounds_and_variance {s : G → ℝ}
    (hs : Continuous s) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Mh Mf : Fin 4 → ℕ} [∀ μ, NeZero (Mh μ)] [∀ μ, NeZero (Mf μ)]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    {Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ}
    {Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ}
    (hQh : Continuous (Function.uncurry Qh))
    (hQhn : ∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) (hQh0 : ∀ U V, 0 ≤ Qh U V)
    (hQf : Continuous (Function.uncurry Qf))
    (hQfn : ∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) (hQf0 : ∀ U V, 0 ≤ Qf U V)
    {Eh : (Link4D Mh → G) → ℝ} {Ef : (Link4D Mf → G) → ℝ} (hEhc : Continuous Eh)
    (hEfc : Continuous Ef) {κh κf εh εf mh mf ch : ℝ}
    (hmh : mh = (∫ V, coarseBoltzmann4D G Qh s y V * Eh V ∂(linkHaar4D G Mh)) /
      wilsonPartition4D G s y (boxHalf4D N))
    (hch : ∀ V, |Eh V - mh| ≤ ch)
    (hmf : mf = (∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf)) /
      wilsonPartition4D G s y (boxFull4D N))
    (hup : ∀ V, pushWeight Qh (coarseBoltzmann4D G Kh s y') V ≤
      Real.exp (κh + εh * (Eh V - mh)) * coarseBoltzmann4D G Qh s y V)
    (hlo : ∀ V, Real.exp (κf - εf * (Ef V - mf)) * coarseBoltzmann4D G Qf s y V ≤
      pushWeight Qf (coarseBoltzmann4D G Kf s y') V) :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (2 * κh - κf +
        2 * (εh ^ 2 * Real.exp (|εh| * ch) *
          ((∫ V, (Eh V - mh) ^ 2 * coarseBoltzmann4D G Qh s y V ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G s y (boxHalf4D N)))) := by
  have hCQf : Continuous (coarseBoltzmann4D G Qf s y) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hQf hs y
  have h1f : ∫ V, coarseBoltzmann4D G Qf s y V ∂(linkHaar4D G Mf) =
      wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_soft_block_eq G hQf hQfn hs y
  have hZpos : 0 < wilsonPartition4D G s y (boxFull4D N) :=
    wilsonPartition4D_pos G hs y (boxFull4D N)
  have hCi : Integrable (coarseBoltzmann4D G Qf s y) (linkHaar4D G Mf) :=
    hCQf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEC : Integrable (fun V ↦ coarseBoltzmann4D G Qf s y V * Ef V) (linkHaar4D G Mf) :=
    (hCQf.mul hEfc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean0 : ∫ V, coarseBoltzmann4D G Qf s y V * (Ef V - mf) ∂(linkHaar4D G Mf) = 0 := by
    have heq : (fun V ↦ coarseBoltzmann4D G Qf s y V * (Ef V - mf)) =
        fun V ↦ coarseBoltzmann4D G Qf s y V * Ef V -
          mf * coarseBoltzmann4D G Qf s y V := by
      funext V
      ring
    have hsub := integral_sub hEC (hCi.const_mul mf)
    rw [integral_const_mul, h1f] at hsub
    have hmZ : mf * wilsonPartition4D G s y (boxFull4D N) =
        ∫ V, coarseBoltzmann4D G Qf s y V * Ef V ∂(linkHaar4D G Mf) := by
      rw [hmf]
      exact div_mul_cancel₀ _ hZpos.ne'
    rw [heq, hsub]
    linarith
  have hstep := comparison_step_le_of_relative_bounds_and_centred_variance hs hy hy' N hKh
    hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc
    (show Continuous (fun V ↦ Ef V - mf) from hEfc.sub continuous_const) hmh hch hup hlo
  simp only [hmean0, zero_div, mul_zero, add_zero] at hstep
  exact hstep

/-- **The gap along the last cold couplings, their divergence and cold boxes at unbounded
    couplings from the two bounds with both boxes read from their means.** With the group, the
    base side, the spacing and the shift as before: suppose that for every coupling
    `β_f ≥ dobrushinColdCeiling d` and every side `N ≥ 32 · 13728` there are a colder coupling
    `β_c` of `[0, β_f - Δ]`, block kernels and further kernels as in
    `simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`, continuous energies
    `E_h`, `E_f` of the coarser boxes, a real `m_h` and the mean `m_f` of `E_f` under `C_f`, with

    `P_h ≤ exp (κ_h + ε_h (E_h - m_h)) C_h`,   `exp (κ_f - ε_f (E_f - m_f)) C_f ≤ P_f`,

    `2 κ_h - κ_f + 2 log ⟨exp (ε_h (E_h - m_h))⟩ ≤ 131 / 6300`.

    Then cold boxes exist at unbounded couplings, the datum of the time-slice fields along the
    last cold couplings of the base has the mass gap `(13 / 80) / (M a_UV)`, and the last cold
    couplings tend to infinity. No term of the budget carries `ε_f`. -/
theorem simple_gap_along_lastCold_and_tendsto_of_doubly_centred_relative_bounds_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf εh εf mh mf : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          mf = (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
              ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * (Ef V - mf)) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf +
              2 * Real.log ((∫ V, Real.exp (εh * (Eh V - mh)) *
                    coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V ∂(linkHaar4D G Mh)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N)) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, mf,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQf, hQfn, hQf0, hEhc, hEfc, hmf, hup, hlo, hloss⟩ :=
      hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_doubly_centred_relative_bounds hs h1 hy' N hKh hKhn hKf
      hKfn hQh hQhn hQf hQfn hQf0 hEhc hEfc hmf hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

/-- **The same with a variance on the half box.** With `Q_h ≥ 0`, the means `m_h`, `m_f` of the
    two energies under `C_h`, `C_f` and a bound `|E_h - m_h| ≤ c_h`, the budget is

    `2 κ_h - κ_f + 2 ε_h² exp (|ε_h| c_h) ⟨(E_h - m_h)²⟩ ≤ 131 / 6300`:

    two constants and one variance. -/
theorem simple_gap_along_lastCold_and_tendsto_of_doubly_centred_variance_at_a_depth
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M]
    {a_UV : ℝ} (ha : 0 < a_UV) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstep : ∀ (β_f : ℝ) (N : ℕ) [NeZero N], 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        ∃ (Mh Mf : Fin 4 → ℕ) (_ : ∀ μ, NeZero (Mh μ)) (_ : ∀ μ, NeZero (Mf μ))
          (Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ)
          (Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ)
          (Qh : (Link4D (boxHalf4D N) → G) → (Link4D Mh → G) → ℝ)
          (Qf : (Link4D (boxFull4D N) → G) → (Link4D Mf → G) → ℝ)
          (Eh : (Link4D Mh → G) → ℝ) (Ef : (Link4D Mf → G) → ℝ)
          (κh κf εh εf mh mf ch : ℝ),
          Continuous (Function.uncurry Kh) ∧
          (∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1) ∧
          Continuous (Function.uncurry Kf) ∧
          (∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1) ∧
          Continuous (Function.uncurry Qh) ∧
          (∀ U, ∫ V, Qh U V ∂(linkHaar4D G Mh) = 1) ∧
          (∀ U V, 0 ≤ Qh U V) ∧
          Continuous (Function.uncurry Qf) ∧
          (∀ U, ∫ V, Qf U V ∂(linkHaar4D G Mf) = 1) ∧
          (∀ U V, 0 ≤ Qf U V) ∧ Continuous Eh ∧ Continuous Ef ∧
          mh = (∫ V, coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V * Eh V
              ∂(linkHaar4D G Mh)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N) ∧
          (∀ V, |Eh V - mh| ≤ ch) ∧
          mf = (∫ V, coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V * Ef V
              ∂(linkHaar4D G Mf)) /
            wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxFull4D N) ∧
          (∀ V, pushWeight Qh (coarseBoltzmann4D G Kh L.carrier.wilsonPlaq β_f) V ≤
            Real.exp (κh + εh * (Eh V - mh)) *
              coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V) ∧
          (∀ V, Real.exp (κf - εf * (Ef V - mf)) *
              coarseBoltzmann4D G Qf L.carrier.wilsonPlaq β_c V ≤
            pushWeight Qf (coarseBoltzmann4D G Kf L.carrier.wilsonPlaq β_f) V) ∧
          2 * κh - κf +
              2 * (εh ^ 2 * Real.exp (|εh| * ch) *
                ((∫ V, (Eh V - mh) ^ 2 *
                      coarseBoltzmann4D G Qh L.carrier.wilsonPlaq β_c V
                    ∂(linkHaar4D G Mh)) /
                  wilsonPartition4D G L.carrier.wilsonPlaq β_c (boxHalf4D N))) ≤
            131 / 6300) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ∧
      Aperanton.W4Bridge.OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M) M ha).datum.toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      Tendsto (lastColdScheduleOf G L M) atTop atTop := by
  have hcoarse : ∀ (β_f : ℝ) (N : ℕ), 32 * 13728 ≤ N →
      dobrushinColdCeiling L.repDim ≤ β_f →
      ∃ β_c : ℝ, 0 ≤ β_c ∧ β_c ≤ β_f - Δ ∧
        swapDefect4D G L.carrier.wilsonPlaq β_f (2 * N) ≤
          swapDefect4D G L.carrier.wilsonPlaq β_c N + 131 / 6300 := by
    intro β_f N hN hβ
    have : NeZero N := ⟨by omega⟩
    obtain ⟨β_c, h1, h2, Mh, Mf, iMh, iMf, Kh, Kf, Qh, Qf, Eh, Ef, κh, κf, εh, εf, mh, mf, ch,
      hKh, hKhn, hKf, hKfn, hQh, hQhn, hQh0, hQf, hQfn, hQf0, hEhc, hEfc, hmh, hch, hmf, hup,
      hlo, hloss⟩ := hstep β_f N hN hβ
    refine ⟨β_c, h1, h2, ?_⟩
    have hplaq : L.carrier.wilsonPlaq = charPlaq G L.carrier.rep := rfl
    have hs : Continuous L.carrier.wilsonPlaq := by
      rw [hplaq]
      exact continuous_charPlaq G L.carrier.rep
    have hy' : 0 ≤ β_f := by linarith
    have h := comparison_step_le_of_doubly_centred_relative_bounds_and_variance hs h1 hy' N
      hKh hKhn hKf hKfn hQh hQhn hQh0 hQf hQfn hQf0 hEhc hEfc hmh hch hmf hup hlo
    linarith
  have hunb := simple_unboundedCold_of_coarse_step_below L (b := 2) (by norm_num) hΔ hcoarse
  exact ⟨hunb, general_slice_gap_along_lastCold L M ha,
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hunb⟩

end

end Aperanton.GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D
