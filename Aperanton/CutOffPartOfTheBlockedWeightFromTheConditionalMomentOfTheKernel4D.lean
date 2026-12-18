/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D

/-!
# The cut-off part of the blocked weight from the conditional moment of the kernel

Namespace `Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D`.

The coarse weight of a block kernel `K` is the integral of `K U V` against Wilson's weight of the
fine lattice. The integral of a function `F` of the coarse configurations against the coarse
weight is therefore the integral, against Wilson's weight of the fine lattice, of the
conditional mean `∫ K U V F V dV`. For an energy `E` of the coarse configurations this turns the
exponential moment under the coarse weight into a statement about the kernel and a statement
about the fine lattice: if `∫ K U V exp (θ E V) dV ≤ g U` at every fine configuration `U`, and
the integral of `g` against Wilson's weight of the fine lattice is at most `M` times its total,
the exponential cut-off of `E` at the level `t` keeps the part `1 - M exp (-(θ t))` of the total
under the coarse weight.

* `integral_mul_coarseBoltzmann4D`:
  `∫ F V * coarseBoltzmann4D G K s β V dV = ∫ w_β U * (∫ K U V * F V dV) dU`.
* `coarse_expCut_part`: the part the exponential cut-off of a coarse energy keeps under the
  coarse weight, from the conditional moment of the kernel and the moment of the fine lattice.
* `comparison_step_le_of_coarse_expCut`: the step of the comparison with the cut-off part of
  the half box in place: the bound of the two decorations is asked only where the coarse energy
  of the half box is below its level and the cut-off of the full box does not vanish.
-/

set_option autoImplicit false

namespace Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.HotOrbitAndSoftBlock4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.ComparisonStepAfterACommonBlockKernel4D
open Aperanton.ComparisonStepFromThePolymerRemainderOfABlockKernel4D
open Aperanton.ComparisonStepWithCutOffsOfTheCoarseConfigurations4D
open Aperanton.EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D

noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
/-- **The integral of a function of the coarse configurations against the coarse weight** is
    the integral, against Wilson's weight of the fine lattice, of its conditional mean under
    the kernel. -/
theorem integral_mul_coarseBoltzmann4D {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ}
    (hK : Continuous (Function.uncurry K)) {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {F : (Link4D Nc → G) → ℝ} (hF : Continuous F) :
    ∫ V, F V * coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) =
      ∫ U, wilsonBoltzmann4D s β U * ∫ V, K U V * F V ∂(linkHaar4D G Nc)
        ∂(linkHaar4D G Nf) := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D Nf → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hjoint : Continuous (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      F V * (K U V * wilsonBoltzmann4D s β U)) :=
    (hF.comp continuous_snd).mul (hK.mul (hcW.comp continuous_fst))
  have hInt : Integrable (Function.uncurry fun (U : Link4D Nf → G) (V : Link4D Nc → G) ↦
      F V * (K U V * wilsonBoltzmann4D s β U)) ((linkHaar4D G Nf).prod (linkHaar4D G Nc)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ V, F V * coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc)
      = ∫ V, ∫ U, F V * (K U V * wilsonBoltzmann4D s β U) ∂(linkHaar4D G Nf)
          ∂(linkHaar4D G Nc) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change F V * coarseBoltzmann4D G K s β V =
          ∫ U, F V * (K U V * wilsonBoltzmann4D s β U) ∂(linkHaar4D G Nf)
        unfold coarseBoltzmann4D
        rw [integral_const_mul]
    _ = ∫ U, ∫ V, F V * (K U V * wilsonBoltzmann4D s β U) ∂(linkHaar4D G Nc)
          ∂(linkHaar4D G Nf) := (integral_integral_swap hInt).symm
    _ = ∫ U, wilsonBoltzmann4D s β U * ∫ V, K U V * F V ∂(linkHaar4D G Nc)
          ∂(linkHaar4D G Nf) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
        change ∫ V, F V * (K U V * wilsonBoltzmann4D s β U) ∂(linkHaar4D G Nc) =
          wilsonBoltzmann4D s β U * ∫ V, K U V * F V ∂(linkHaar4D G Nc)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
        change F V * (K U V * wilsonBoltzmann4D s β U) =
          wilsonBoltzmann4D s β U * (K U V * F V)
        ring

/-- **The part the exponential cut-off of a coarse energy keeps under the coarse weight.** Let
    `K ≥ 0` be a continuous block kernel of unit integral, `E` a continuous energy of the coarse
    configurations and `g` a continuous function of the fine configurations with
    `∫ K U V exp (θ E V) dV ≤ g U` at every `U`. If the integral of `g` against Wilson's weight
    of the fine lattice is at most `M` times its total `Z`, then
    `(1 - M exp (-(θ t))) Z ≤ ∫ max 0 (1 - exp (θ (E V - t))) * coarseBoltzmann4D G K s β V dV`. -/
theorem coarse_expCut_part {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {K : (Link4D Nf → G) → (Link4D Nc → G) → ℝ} (hK : Continuous (Function.uncurry K))
    (hKn : ∀ U, ∫ V, K U V ∂(linkHaar4D G Nc) = 1) (hK0 : ∀ U V, 0 ≤ K U V)
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {E : (Link4D Nc → G) → ℝ} (hE : Continuous E)
    {g : (Link4D Nf → G) → ℝ} (hg : Continuous g) {θ t M : ℝ}
    (hker : ∀ U, ∫ V, K U V * Real.exp (θ * E V) ∂(linkHaar4D G Nc) ≤ g U)
    (hfine : ∫ U, g U * wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf) ≤
      M * wilsonPartition4D G s β Nf) :
    (1 - M * Real.exp (-(θ * t))) * wilsonPartition4D G s β Nf ≤
      ∫ V, expCut θ t (E V) * coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) := by
  have hcW : Continuous (wilsonBoltzmann4D s β : (Link4D Nf → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs β
  have hcC : Continuous (coarseBoltzmann4D G K s β) :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hK hs β
  have hcX : Continuous fun V : Link4D Nc → G ↦ Real.exp (θ * E V) :=
    Real.continuous_exp.comp (continuous_const.mul hE)
  have hZ : ∫ V, coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) = wilsonPartition4D G s β Nf :=
    wilsonPartition4D_soft_block_eq G hK hKn hs β
  have hi1 : Integrable (fun V : Link4D Nc → G ↦ coarseBoltzmann4D G K s β V)
      (linkHaar4D G Nc) :=
    hcC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link4D Nc → G ↦
      Real.exp (θ * E V) * coarseBoltzmann4D G K s β V) (linkHaar4D G Nc) :=
    (hcX.mul hcC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun V : Link4D Nc → G ↦
      expCut θ t (E V) * coarseBoltzmann4D G K s β V) (linkHaar4D G Nc) :=
    (((continuous_expCut θ t).comp hE).mul hcC).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun U : Link4D Nf → G ↦ wilsonBoltzmann4D s β U * g U)
      (linkHaar4D G Nf) :=
    (hcW.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmom : ∫ V, Real.exp (θ * E V) * coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) ≤
      M * ∫ V, coarseBoltzmann4D G K s β V ∂(linkHaar4D G Nc) := by
    rw [hZ, integral_mul_coarseBoltzmann4D hK hs β hcX]
    have h1 : ∫ U, wilsonBoltzmann4D s β U * ∫ V, K U V * Real.exp (θ * E V)
        ∂(linkHaar4D G Nc) ∂(linkHaar4D G Nf) ≤
        ∫ U, wilsonBoltzmann4D s β U * g U ∂(linkHaar4D G Nf) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun U ↦ ?_) hi4
        (Filter.Eventually.of_forall fun U ↦ ?_)
      · exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le
          (integral_nonneg fun V ↦ mul_nonneg (hK0 U V) (Real.exp_pos _).le)
      · exact mul_le_mul_of_nonneg_left (hker U) (wilsonBoltzmann4D_pos s β U).le
    have h2 : ∫ U, wilsonBoltzmann4D s β U * g U ∂(linkHaar4D G Nf) =
        ∫ U, g U * wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf) :=
      integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_comm _ _)
    rw [h2] at h1
    exact h1.trans hfine
  have h := one_sub_mul_integral_le_integral_expCut (linkHaar4D G Nc)
    (P := fun V : Link4D Nc → G ↦ coarseBoltzmann4D G K s β V) (E := E) (θ := θ) (t := t)
    (fun V ↦ coarseBoltzmann4D_nonneg hK0 s β V) hi1 hi2 hi3 hmom
  rw [hZ] at h
  exact h

/-- **The step of the comparison with the cut-off part of the half box in place.** Let
    `K_h, K_f ≥ 0` be continuous block kernels of unit integral from the two boxes of the side
    `2N` to those of the side `N`. Let `E_h` be a continuous energy of the configurations of the
    half box of the side `N` with `∫ K_h U V exp (θ_h E_h V) dV ≤ g U`, `θ_h > 0`, and let the
    integral of `g` against Wilson's weight at `y'` on the half box of the side `2N` be at most
    `M_h` times its total, with `M_h exp (-(θ_h t_h)) < 1`. Let `χ_f` be a continuous cut-off
    of the full box of the side `N` with values in `[0, 1]` that keeps the part `1 - ε_f` of the
    total at `y`. If `decoration_h V ^ 2 ≤ exp c * decoration_f V'` wherever `E_h V < t_h` and
    `χ_f V' ≠ 0`, then the comparison of the side `2N` at `y'` is at most the comparison of the
    side `N` at `y` plus `c + 2 log (1 - M_h exp (-(θ_h t_h)))⁻¹ - log (1 - ε_f)`. -/
theorem comparison_step_le_of_coarse_expCut {s : G → ℝ} (hs : Continuous s) {y y' : ℝ}
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (N : ℕ) [NeZero N]
    {Kh : (Link4D (boxHalf4D (2 * N)) → G) → (Link4D (boxHalf4D N) → G) → ℝ}
    {Kf : (Link4D (boxFull4D (2 * N)) → G) → (Link4D (boxFull4D N) → G) → ℝ}
    (hKh : Continuous (Function.uncurry Kh))
    (hKhn : ∀ U, ∫ V, Kh U V ∂(linkHaar4D G (boxHalf4D N)) = 1)
    (hKf : Continuous (Function.uncurry Kf))
    (hKfn : ∀ U, ∫ V, Kf U V ∂(linkHaar4D G (boxFull4D N)) = 1)
    (hKh0 : ∀ U V, 0 ≤ Kh U V) (hKf0 : ∀ U V, 0 ≤ Kf U V)
    {Eh : (Link4D (boxHalf4D N) → G) → ℝ} (hEhc : Continuous Eh)
    {g : (Link4D (boxHalf4D (2 * N)) → G) → ℝ} (hg : Continuous g) {θh th Mh : ℝ}
    (hθh : 0 < θh)
    (hker : ∀ U, ∫ V, Kh U V * Real.exp (θh * Eh V) ∂(linkHaar4D G (boxHalf4D N)) ≤ g U)
    (hfine : ∫ U, g U * wilsonBoltzmann4D s y' U ∂(linkHaar4D G (boxHalf4D (2 * N))) ≤
      Mh * wilsonPartition4D G s y' (boxHalf4D (2 * N)))
    (hMh : Mh * Real.exp (-(θh * th)) < 1)
    {χf : (Link4D (boxFull4D N) → G) → ℝ} (hχfc : Continuous χf) (hχf0 : ∀ V, 0 ≤ χf V)
    (hχf1 : ∀ V, χf V ≤ 1) {εf c : ℝ} (hεf : εf < 1)
    (hbadf : (1 - εf) * wilsonPartition4D G s y (boxFull4D N) ≤
      ∫ V, χf V * wilsonBoltzmann4D s y V ∂(linkHaar4D G (boxFull4D N)))
    (hP : ∀ V V', Eh V < th → χf V' ≠ 0 →
      decoration G Kh s y' y V ^ 2 ≤ Real.exp c * decoration G Kf s y' y V') :
    swapDefect4D G s y' (2 * N) ≤ swapDefect4D G s y N +
      (c + 2 * Real.log (1 - Mh * Real.exp (-(θh * th)))⁻¹ - Real.log (1 - εf)) := by
  have hcWh : Continuous (wilsonBoltzmann4D s y : (Link4D (boxHalf4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hcWf : Continuous (wilsonBoltzmann4D s y : (Link4D (boxFull4D N) → G) → ℝ) :=
    continuous_wilsonBoltzmann4D G hs y
  have hCh : Continuous (coarseBoltzmann4D G Kh s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKh hs y'
  have hCf : Continuous (coarseBoltzmann4D G Kf s y') :=
    CovariantSoftBlockStep4D.continuous_coarseBoltzmann4D G hKf hs y'
  have hχh : Continuous fun V : Link4D (boxHalf4D N) → G ↦ expCut θh th (Eh V) :=
    (continuous_expCut θh th).comp hEhc
  have hpos : 0 < 1 - Mh * Real.exp (-(θh * th)) := by linarith
  have hIh : ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V
      ∂(linkHaar4D G (boxHalf4D N)) = wilsonPartition4D G s y' (boxHalf4D (2 * N)) :=
    integral_wilson_mul_decoration hKh hKhn hs y' y
  have hIf : ∫ V, wilsonBoltzmann4D s y V * decoration G Kf s y' y V
      ∂(linkHaar4D G (boxFull4D N)) = wilsonPartition4D G s y' (boxFull4D (2 * N)) :=
    integral_wilson_mul_decoration hKf hKfn hs y' y
  have hρf0 : ∀ V, 0 ≤ decoration G Kf s y' y V := by
    intro V
    unfold decoration
    exact div_nonneg (coarseBoltzmann4D_nonneg hKf0 s y' V) (wilsonBoltzmann4D_pos s y V).le
  have eh : (fun V : Link4D (boxHalf4D N) → G ↦ expCut θh th (Eh V) *
      (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) =
      fun V ↦ expCut θh th (Eh V) * coarseBoltzmann4D G Kh s y' V := by
    funext V
    rw [wilson_mul_decoration G Kh s y' y V]
  have ef : (fun V : Link4D (boxFull4D N) → G ↦ χf V *
      (wilsonBoltzmann4D s y V * decoration G Kf s y' y V)) =
      fun V ↦ χf V * coarseBoltzmann4D G Kf s y' V := by
    funext V
    rw [wilson_mul_decoration G Kf s y' y V]
  have hi1 : Integrable (fun V : Link4D (boxHalf4D N) → G ↦
      expCut θh th (Eh V) * wilsonBoltzmann4D s y V) (linkHaar4D G (boxHalf4D N)) :=
    (hχh.mul hcWh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun V : Link4D (boxHalf4D N) → G ↦ expCut θh th (Eh V) *
      (wilsonBoltzmann4D s y V * decoration G Kh s y' y V)) (linkHaar4D G (boxHalf4D N)) := by
    rw [eh]
    exact (hχh.mul hCh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun V : Link4D (boxFull4D N) → G ↦ χf V * wilsonBoltzmann4D s y V)
      (linkHaar4D G (boxFull4D N)) :=
    (hχfc.mul hcWf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun V : Link4D (boxFull4D N) → G ↦ χf V *
      (wilsonBoltzmann4D s y V * decoration G Kf s y' y V)) (linkHaar4D G (boxFull4D N)) := by
    rw [ef]
    exact (hχfc.mul hCf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpart := coarse_expCut_part hKh hKhn hKh0 hs y' hEhc hg (t := th) hker hfine
  have hbadh : ∫ V, wilsonBoltzmann4D s y V * decoration G Kh s y' y V
      ∂(linkHaar4D G (boxHalf4D N)) ≤
      (1 - Mh * Real.exp (-(θh * th)))⁻¹ * ∫ V, expCut θh th (Eh V) *
        (wilsonBoltzmann4D s y V * decoration G Kh s y' y V) ∂(linkHaar4D G (boxHalf4D N)) := by
    rw [hIh, eh, inv_mul_eq_div, le_div_iff₀ hpos,
      mul_comm (wilsonPartition4D G s y' (boxHalf4D (2 * N)))]
    exact hpart
  exact comparison_step_le_of_cutoffs hs hy hy' N (linkHaar4D G (boxHalf4D N))
    (linkHaar4D G (boxFull4D N))
    (fun V ↦ (wilsonBoltzmann4D_pos s y V).le) (fun V ↦ (wilsonBoltzmann4D_pos s y V).le)
    hρf0
    (fun V ↦ expCut_nonneg θh th (Eh V)) (fun V ↦ expCut_le_one θh th (Eh V))
    hχf0 hχf1 rfl rfl hIh hIf hi1 hi2 hi3 hi4 (inv_pos.mpr hpos) hεf hbadh hbadf
    (fun V V' hV hV' ↦ hP V V' (lt_of_expCut_ne_zero hθh hV) hV')

end

end Aperanton.CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D
