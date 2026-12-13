/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
import Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D

/-!
# `SU(2)` Link-Haar Right-Lie Integration by Parts, Spin-`1/2` Casimir `-3` Identity, and
All-`(β, N)` Witten–Stein Cramér–Rao Weld (`SU2HaarLieIBPCasimirAndWittenStein4D`)

Staked prior to authoring in `STDLIB/build/aperanton/gate2_agy_20261206/STAKES.md` §13
(`2026-12-06 22:26 EST`, `HEAD = 3541d2f682`).

**`(UNB)` is NOT PROVED. `(A)` is NOT PROVED. `hoffB` is NOT PROVED.**
This module discharges the measure-theoretic right-Lie integration-by-parts hypothesis
`hstein` of `WittenSteinCramerRaoAndBondMoveWobbleBridge4D` (`WSWB1a`, `WSWB1b`) unconditionally on
`linkHaar4D G N` and `linkHaar4D SU2Group N` for all couplings `β : ℝ` and all 4D torus sizes
`N`,
proves the exact spin-`1/2` fundamental Casimir `-3` identity validated in `PoC-10` (`poc10.out`),
and welds `HWS1` + `WSWB1b` + `SPCP4` on `linkHaar4D SU2Group N`. It does not bound the resulting
Cramér–Rao quotient numerically across arbitrary `(β, L)` by itself.

## Attribution (`W = 0`)

- Right-invariance of Haar product measures on compact groups, Leibniz differentiation under
  compact Haar integrals, `SU(2)` Pauli matrix exponential calculus, and Cauchy–Schwarz /
  Cramér–Rao stiffness reductions carry classical credit `W = 0`.
- Zero `sorry`, zero custom `axiom`, zero `native_decide`, no auto-implicit binders, and zero
  linter suppressions.

## What this file proves

1. **`HWS1` (`linkRightMul`, `measurePreserving_linkRightMul_linkHaar4D`,
   `linkHaar4D_oneParam_right_ibp`):**
   - For every compact group `G`, every `N : Fin 4 → ℕ` (`[∀ μ, NeZero (N μ)]`), every link
     `e : Link4D N`, and every `g : G`, `linkRightMul e g` (`Function.update U e (U e * g)`)
     preserves `linkHaar4D G N`.
   - Along any continuous curve `γ : ℝ → G` (`γ 0 = 1`), differentiating the constant integral
     `∫ U, (w₀ * f * W) (linkRightMul e (γ s) U) ∂(linkHaar4D G N)` at `s = 0` proves the
     exact
     `linkHaar4D G N` Schwinger–Dyson / Witten–Stein integration-by-parts identity.
2. **`HWS2` (`su2PauliMat`, `su2PauliRot`, `su2SpinHalfTrace`, `su2SpinHalfLie1`,
   `su2SpinHalfTrace_mul_pauliRot_and_derivs`, `su2SpinHalfTrace_casimir_eq_neg_three`,
   `probHaar_su2SpinHalf_grad_sq_eq_three_sq`):**
   - Defines the three Pauli right-rotation subgroups `su2PauliRot (a : Fin 3) (s : ℝ) : SU2Group`
     (`exp(i s σ_a)`), proves the exact trigonometric formula and first/second right-Lie
     derivatives of `su2SpinHalfTrace M u = (Matrix.trace (M * u.1.1)).re`, and proves the exact
     spin-`1/2` Casimir `-3` identity `∑ a : Fin 3, R_a² L_M u = -3 * L_M u` (vs `-1 * L_M u` for
     single-axis Cartan `U(1)` `a = 2`), plus `E_Haar[∑_a (R_a L_M)²] = 3 * E_Haar[L_M²]`
     (`100%`
     free-link Cramér–Rao saturation).
3. **`HWS3` (`su2PlaqLieDerivAt`, `su2WilsonScore`, `hasDerivAt_wilsonBoltzmann4D_pauliRot`,
   `su2_wilsonBoltzmann4D_witten_stein_ibp`, `su2_pinned_twist_witten_stein_cramer_rao_le`):**
   - Proves the exact closed-form continuous right-Lie derivative of `wilsonBoltzmann4D` on
     `Link4D N → SU2Group` for all `(β, N, e, a)` (without restricting `N`), discharges `hstein`
     unconditionally for `wilsonBoltzmann4D`, and welds `HWS1b` + `WSWB1b` + `SPCP4` into a single
     all-`(β, β_pin, N)` theorem bounding the `ymExpect4D` pinned center-twist deficit.
-/

set_option autoImplicit false

namespace Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.PeriodicCirclePinByPinTwistBridge4D
open Aperanton.PinnedBoundaryHolonomyReflectionPositivity4D
open Aperanton.SU2PinnedCharacterPositivityAndCasimirStiffness4D
open Aperanton.WittenSteinCramerRaoAndBondMoveWobbleBridge4D

noncomputable section

/-! ## Section 1 (`HWS1`): Compact-Group `linkHaar4D` Right-Translation & One-Parameter IBP -/

private lemma hws_cont_slice {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) (x : X) :
    Continuous (F x) :=
  hF.comp (continuous_const.prodMk continuous_id)

/-- Single-link right multiplication `U ↦ Function.update U e (U e * g)` on `Link4D N → G`. -/
def linkRightMul {G : Type*} [Mul G] {N : Fin 4 → ℕ}
    (e : Link4D N) (g : G) (U : Link4D N → G) : Link4D N → G :=
  Function.update U e (U e * g)

lemma linkRightMul_one {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (e : Link4D N) (U : Link4D N → G) :
    linkRightMul e (1 : G) U = U := by
  unfold linkRightMul
  rw [mul_one, Function.update_eq_self]

lemma continuous_linkRightMul_joint
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (e : Link4D N) :
    Continuous (fun p : G × (Link4D N → G) ↦ linkRightMul e p.1 p.2) := by
  refine continuous_pi fun e' ↦ ?_
  by_cases h : e' = e
  · subst h
    have hpt : (fun p : G × (Link4D N → G) ↦ linkRightMul e' p.1 p.2 e') =
        fun p ↦ p.2 e' * p.1 := by
      funext p
      simp [linkRightMul]
    rw [hpt]
    exact ((continuous_apply e').comp continuous_snd).mul continuous_fst
  · have hpt : (fun p : G × (Link4D N → G) ↦ linkRightMul e p.1 p.2 e') =
        fun p ↦ p.2 e' := by
      funext p
      simp [linkRightMul, h]
    rw [hpt]
    exact (continuous_apply e').comp continuous_snd

lemma continuous_linkRightMul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} (e : Link4D N) (g : G) :
    Continuous (linkRightMul e g : (Link4D N → G) → (Link4D N → G)) :=
  (continuous_linkRightMul_joint G e).comp (continuous_const.prodMk continuous_id)

/-- **`HWS1a` (`measurePreserving_linkRightMul_linkHaar4D`):**
    For every compact group `G`, every 4D box `N`, every link `e : Link4D N`, and every `g : G`,
    right-multiplying link `e` by `g` preserves `linkHaar4D G N`. -/
theorem measurePreserving_linkRightMul_linkHaar4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e : Link4D N) (g : G) :
    MeasurePreserving (linkRightMul e g) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (linkRightMul e g : (Link4D N → G) → (Link4D N → G)) :=
    (continuous_linkRightMul G e g).measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (linkRightMul e g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e' : Link4D N ↦
        if e' = e then (fun u : G ↦ 1 * u * g) ⁻¹' (s e') else s e') := by
    ext U
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, linkRightMul]
    refine ⟨fun h e' ↦ ?_, fun h e' ↦ ?_⟩
    · by_cases he : e' = e
      · subst he
        simpa [one_mul] using h e'
      · simpa [he, Function.update_of_ne he] using h e'
    · by_cases he : e' = e
      · subst he
        simpa [one_mul] using h e'
      · simpa [he, Function.update_of_ne he] using h e'
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e' _ ↦ ?_
  by_cases he : e' = e
  · subst he
    simp only [↓reduceIte]
    have hmp_e := measurePreserving_bilateral_mul G (1 : G) g
    exact hmp_e.measure_preimage (hs e').nullMeasurableSet
  · simp [he]

/-- **`HWS1b` (`linkHaar4D_oneParam_right_ibp`):**
    Exact `linkHaar4D G N` one-parameter right-translation Schwinger–Dyson / Witten–Stein
    integration-by-parts theorem along any continuous curve `γ : ℝ → G` (`γ 0 = 1`). -/
theorem linkHaar4D_oneParam_right_ibp
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (e : Link4D N) (γ : ℝ → G) (hγ_cont : Continuous γ) (hγ0 : γ 0 = 1)
    (w₀ f W : (Link4D N → G) → ℝ)
    (dw₀ df dW : ℝ → (Link4D N → G) → ℝ)
    (hw₀_c : Continuous w₀) (hf_c : Continuous f) (hW_c : Continuous W)
    (hdw₀_c : Continuous (Function.uncurry dw₀))
    (hdf_c : Continuous (Function.uncurry df))
    (hdW_c : Continuous (Function.uncurry dW))
    (hdw₀ : ∀ (s : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ w₀ (linkRightMul e (γ τ) U)) (dw₀ s U) s)
    (hdf : ∀ (s : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ f (linkRightMul e (γ τ) U)) (df s U) s)
    (hdW : ∀ (s : ℝ) (U : Link4D N → G),
      HasDerivAt (fun τ ↦ W (linkRightMul e (γ τ) U)) (dW s U) s) :
    (∫ U : Link4D N → G,
        (dw₀ 0 U * f U * W U + w₀ U * df 0 U * W U + w₀ U * f U * dW 0 U)
        ∂(linkHaar4D G N) = 0) ∧
    (∀ (score_w : (Link4D N → G) → ℝ),
      (∀ U, dw₀ 0 U = w₀ U * score_w U) →
      (∫ U : Link4D N → G,
          w₀ U * (f U * (-score_w U * W U - dW 0 U)) ∂(linkHaar4D G N)) =
        ∫ U : Link4D N → G, w₀ U * (df 0 U * W U) ∂(linkHaar4D G N)) := by
  have : IsProbabilityMeasure (linkHaar4D G N) := linkHaar4D_isProbabilityMeasure G N
  let rot : ℝ × (Link4D N → G) → (Link4D N → G) :=
    fun p ↦ linkRightMul e (γ p.1) p.2
  have hrot_c : Continuous rot :=
    (continuous_linkRightMul_joint G e).comp ((hγ_cont.comp continuous_fst).prodMk continuous_snd)
  let F : ℝ → (Link4D N → G) → ℝ := fun s U ↦
    w₀ (linkRightMul e (γ s) U) * f (linkRightMul e (γ s) U) * W (linkRightMul e (γ s) U)
  let F' : ℝ → (Link4D N → G) → ℝ := fun s U ↦
    dw₀ s U * f (linkRightMul e (γ s) U) * W (linkRightMul e (γ s) U) +
      w₀ (linkRightMul e (γ s) U) * df s U * W (linkRightMul e (γ s) U) +
      w₀ (linkRightMul e (γ s) U) * f (linkRightMul e (γ s) U) * dW s U
  have hF_uc : Continuous (Function.uncurry F) :=
    ((hw₀_c.comp hrot_c).mul (hf_c.comp hrot_c)).mul (hW_c.comp hrot_c)
  have hF'_uc : Continuous (Function.uncurry F') :=
    (((hdw₀_c.mul (hf_c.comp hrot_c)).mul (hW_c.comp hrot_c)).add
      (((hw₀_c.comp hrot_c).mul hdf_c).mul (hW_c.comp hrot_c))).add
      (((hw₀_c.comp hrot_c).mul (hf_c.comp hrot_c)).mul hdW_c)
  obtain ⟨B_der, hB_der⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod isCompact_univ).exists_bound_of_continuousOn
      hF'_uc.continuousOn
  have hPhi_const : ∀ s : ℝ,
      (∫ U : Link4D N → G, F s U ∂(linkHaar4D G N)) =
        ∫ V : Link4D N → G, w₀ V * f V * W V ∂(linkHaar4D G N) := fun s ↦ by
    have hmp := measurePreserving_linkRightMul_linkHaar4D G e (γ s)
    let gV : (Link4D N → G) → ℝ := fun V ↦ w₀ V * f V * W V
    have hg_c : Continuous gV := (hw₀_c.mul hf_c).mul hW_c
    have hmap : (∫ V : Link4D N → G, gV V
        ∂(Measure.map (linkRightMul e (γ s)) (linkHaar4D G N))) =
        ∫ U : Link4D N → G, gV (linkRightMul e (γ s) U) ∂(linkHaar4D G N) :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hg_c.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have hderiv_zero : HasDerivAt
      (fun s : ℝ ↦ ∫ U : Link4D N → G, F s U ∂(linkHaar4D G N)) 0 0 := by
    have h1 : HasDerivAt
        (fun _ : ℝ ↦ ∫ V : Link4D N → G, w₀ V * f V * W V ∂(linkHaar4D G N)) 0 0 :=
      hasDerivAt_const 0 _
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hPhi_const)
  have hderiv_int : HasDerivAt
      (fun s : ℝ ↦ ∫ U : Link4D N → G, F s U ∂(linkHaar4D G N))
      (∫ U : Link4D N → G, F' 0 U ∂(linkHaar4D G N)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F')
      (Metric.ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun s ↦ (hws_cont_slice hF_uc s).aestronglyMeasurable)
      (integrable_continuous_linkHaar4D G (hws_cont_slice hF_uc 0))
      (hws_cont_slice hF'_uc 0).aestronglyMeasurable
      (Eventually.of_forall fun U s hs ↦
        hB_der (s, U) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ U⟩)
      (integrable_continuous_linkHaar4D G (continuous_const (y := B_der)))
      (Eventually.of_forall fun U s _hs ↦ by
        have h1 := ((hdw₀ s U).mul (hdf s U)).mul (hdW s U)
        exact h1.congr_deriv (by dsimp only [F', Pi.mul_apply]; ring))).2
  have hF'0_eq : (∫ U : Link4D N → G, F' 0 U ∂(linkHaar4D G N)) =
      ∫ U : Link4D N → G,
        (dw₀ 0 U * f U * W U + w₀ U * df 0 U * W U + w₀ U * f U * dW 0 U)
        ∂(linkHaar4D G N) := by
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only [F']
    rw [hγ0, linkRightMul_one]
  have hzero : ∫ U : Link4D N → G,
      (dw₀ 0 U * f U * W U + w₀ U * df 0 U * W U + w₀ U * f U * dW 0 U)
      ∂(linkHaar4D G N) = 0 := by
    rw [← hF'0_eq]
    exact hderiv_int.unique hderiv_zero
  refine ⟨hzero, fun score_w hsc ↦ ?_⟩
  have hscore_c : Continuous (fun U ↦ w₀ U * score_w U) := by
    have heq : (fun U ↦ w₀ U * score_w U) = dw₀ 0 := funext fun U ↦ (hsc U).symm
    rw [heq]
    exact hws_cont_slice hdw₀_c 0
  have hint_lhs : Integrable
      (fun U ↦ w₀ U * (f U * (-score_w U * W U - dW 0 U))) (linkHaar4D G N) := by
    have hpt : (fun U ↦ w₀ U * (f U * (-score_w U * W U - dW 0 U))) =
        fun U ↦ -((w₀ U * score_w U) * f U * W U + w₀ U * f U * dW 0 U) := by
      funext U; ring
    rw [hpt]
    exact (((integrable_continuous_linkHaar4D G ((hscore_c.mul hf_c).mul hW_c)).add
      (integrable_continuous_linkHaar4D G
        ((hw₀_c.mul hf_c).mul (hws_cont_slice hdW_c 0))))).neg
  have hint_rhs : Integrable (fun U ↦ w₀ U * (df 0 U * W U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hw₀_c.mul ((hws_cont_slice hdf_c 0).mul hW_c))
  have hsub : (∫ U : Link4D N → G,
        w₀ U * (df 0 U * W U) ∂(linkHaar4D G N)) -
      (∫ U : Link4D N → G,
        w₀ U * (f U * (-score_w U * W U - dW 0 U)) ∂(linkHaar4D G N)) = 0 := by
    rw [← integral_sub hint_rhs hint_lhs]
    refine Eq.trans ?_ hzero
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    dsimp only []
    rw [hsc U]
    ring
  linarith

/-! ## Section 2 (`HWS2`): Pauli Subgroups & Spin-`1/2` Fundamental Casimir `-3` Identity -/

/-- Unit coordinate vectors `(1,0,0), (0,1,0), (0,0,1)` for the three Pauli generators. -/
def su2PauliVec : Fin 3 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

lemma su2PauliVec_unit (a : Fin 3) :
    (su2PauliVec a).1 ^ 2 + (su2PauliVec a).2.1 ^ 2 + (su2PauliVec a).2.2 ^ 2 = 1 := by
  fin_cases a <;> simp [su2PauliVec]

/-- The three `2 × 2` Hermitian Pauli matrices `σ₁, σ₂, σ₃`. -/
def su2PauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2PauliDot (su2PauliVec a).1 (su2PauliVec a).2.1 (su2PauliVec a).2.2

/-- The three one-parameter `SU2Group` subgroups `exp(i s σ_a)` (`a : Fin 3`). -/
def su2PauliRot (a : Fin 3) (s : ℝ) : SU2Group :=
  su2AxisGroup (su2PauliVec_unit a) s

lemma su2PauliRot_zero (a : Fin 3) : su2PauliRot a 0 = 1 :=
  (su2AxisGroup_endpoints_and_inv (su2PauliVec_unit a) 0).1

lemma su2PauliRot_inv (a : Fin 3) (s : ℝ) : (su2PauliRot a s)⁻¹ = su2PauliRot a (-s) :=
  (su2AxisGroup_endpoints_and_inv (su2PauliVec_unit a) s).2.2

lemma su2PauliRot_mat (a : Fin 3) (s : ℝ) :
    (su2PauliRot a s).1.1 =
      (Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin s : ℂ) • (Complex.I • su2PauliMat a) := by
  change su2AxisExp (su2PauliVec a).1 (su2PauliVec a).2.1 (su2PauliVec a).2.2 s = _
  unfold su2AxisExp su2PauliMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_smul, mul_comm Complex.I]

lemma continuous_su2PauliRot (a : Fin 3) : Continuous (su2PauliRot a) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  unfold su2AxisExp
  exact ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).add
    ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).smul
      continuous_const)

/-- General real spin-`1/2` linear functional `L_M(u) = Re Tr(M * u)` on `SU2Group`. -/
def su2SpinHalfTrace (M : Matrix (Fin 2) (Fin 2) ℂ) (u : SU2Group) : ℝ :=
  (Matrix.trace (M * u.1.1)).re

/-- First right-Pauli directional derivative `R_a L_M(u) = Re Tr((M * u) * (i σ_a))`. -/
def su2SpinHalfLie1 (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) (u : SU2Group) : ℝ :=
  (Matrix.trace ((M * u.1.1) * (Complex.I • su2PauliMat a))).re

lemma continuous_su2SpinHalfTrace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (su2SpinHalfTrace M) :=
  Complex.continuous_re.comp (Continuous.matrix_trace
    (continuous_const.matrix_mul (continuous_subtype_val.comp continuous_subtype_val)))

lemma continuous_su2SpinHalfLie1 (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) :
    Continuous (su2SpinHalfLie1 M a) :=
  Complex.continuous_re.comp (Continuous.matrix_trace
    ((continuous_const.matrix_mul
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_mul continuous_const))

/-- **`HWS2a` (`su2SpinHalfTrace_mul_pauliRot_and_derivs`):**
    Exact trigonometric expansion and first/second right-Lie derivatives of `su2SpinHalfTrace M`
    along each Pauli subgroup `su2PauliRot a`:
    1. `L_M(u * exp(i s σ_a)) = cos s * L_M(u) + sin s * R_a L_M(u)`;
    2. First derivative at `s`: `-sin s * L_M(u) + cos s * R_a L_M(u)` (`= R_a L_M(u)` at `s = 0`);
    3. First derivative of `R_a L_M` at `s = 0` (`= R_a² L_M(u)`): `-L_M(u)` for every
       `a : Fin 3`. -/
theorem su2SpinHalfTrace_mul_pauliRot_and_derivs
    (M : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 3) (u : SU2Group) :
    (∀ s : ℝ, su2SpinHalfTrace M (u * su2PauliRot a s) =
      Real.cos s * su2SpinHalfTrace M u + Real.sin s * su2SpinHalfLie1 M a u) ∧
    (∀ s : ℝ, HasDerivAt (fun τ ↦ su2SpinHalfTrace M (u * su2PauliRot a τ))
      (-Real.sin s * su2SpinHalfTrace M u + Real.cos s * su2SpinHalfLie1 M a u) s) ∧
    (∀ s : ℝ, su2SpinHalfLie1 M a (u * su2PauliRot a s) =
      -Real.sin s * su2SpinHalfTrace M u + Real.cos s * su2SpinHalfLie1 M a u) ∧
    (∀ s : ℝ, HasDerivAt (fun τ ↦ su2SpinHalfLie1 M a (u * su2PauliRot a τ))
      (-Real.cos s * su2SpinHalfTrace M u - Real.sin s * su2SpinHalfLie1 M a u) s) := by
  have hsmul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) • z).re = r * z.re :=
    fun r z ↦ by simp [smul_eq_mul]
  have hPa_sq : (Complex.I • su2PauliMat a) * (Complex.I • su2PauliMat a) =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hP2 : su2PauliMat a ^ 2 = 1 :=
      (su2AxisTwist_at_pi_eq_neg_one_and_periodic (su2PauliVec_unit a)).1
    rw [sq] at hP2
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hP2, neg_one_smul]
  have htrig : ∀ s : ℝ, su2SpinHalfTrace M (u * su2PauliRot a s) =
      Real.cos s * su2SpinHalfTrace M u + Real.sin s * su2SpinHalfLie1 M a u := fun s ↦ by
    unfold su2SpinHalfTrace su2SpinHalfLie1
    change (Matrix.trace (M * (u.1.1 * (su2PauliRot a s).1.1))).re = _
    rw [su2PauliRot_mat, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      hsmul_re, hsmul_re]
  have hd1 : ∀ s : ℝ, HasDerivAt (fun τ ↦ su2SpinHalfTrace M (u * su2PauliRot a τ))
      (-Real.sin s * su2SpinHalfTrace M u + Real.cos s * su2SpinHalfLie1 M a u) s := fun s ↦ by
    have h := (((Real.hasDerivAt_cos s).mul_const (su2SpinHalfTrace M u)).add
      ((Real.hasDerivAt_sin s).mul_const (su2SpinHalfLie1 M a u)))
    exact h.congr_of_eventuallyEq (Eventually.of_forall htrig)
  have hlie1_trig : ∀ s : ℝ, su2SpinHalfLie1 M a (u * su2PauliRot a s) =
      -Real.sin s * su2SpinHalfTrace M u + Real.cos s * su2SpinHalfLie1 M a u := fun s ↦ by
    unfold su2SpinHalfLie1 su2SpinHalfTrace
    change (Matrix.trace ((M * (u.1.1 * (su2PauliRot a s).1.1)) *
      (Complex.I • su2PauliMat a))).re = _
    have hmat : (M * (u.1.1 * (su2PauliRot a s).1.1)) * (Complex.I • su2PauliMat a) =
        (Real.cos s : ℂ) • ((M * u.1.1) * (Complex.I • su2PauliMat a)) -
          (Real.sin s : ℂ) • (M * u.1.1) := by
      rw [su2PauliRot_mat]
      set P : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • su2PauliMat a
      have h1 : (M * (u.1.1 * ((Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Real.sin s : ℂ) • P))) * P =
          (Real.cos s : ℂ) • ((M * u.1.1) * P) +
            (Real.sin s : ℂ) • ((M * u.1.1) * (P * P)) := by
        ext i j
        simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring
      rw [h1, hPa_sq, Matrix.mul_neg, Matrix.mul_one, smul_neg, sub_eq_add_neg]
    rw [hmat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re,
      hsmul_re, hsmul_re]
    ring
  have hd2 : ∀ s : ℝ, HasDerivAt (fun τ ↦ su2SpinHalfLie1 M a (u * su2PauliRot a τ))
      (-Real.cos s * su2SpinHalfTrace M u - Real.sin s * su2SpinHalfLie1 M a u) s := fun s ↦ by
    have h0 : HasDerivAt
        (fun τ ↦ -Real.sin τ * su2SpinHalfTrace M u + Real.cos τ * su2SpinHalfLie1 M a u)
        (-Real.cos s * su2SpinHalfTrace M u - Real.sin s * su2SpinHalfLie1 M a u) s := by
      have h1 := (((Real.hasDerivAt_sin s).neg).mul_const (su2SpinHalfTrace M u)).add
        ((Real.hasDerivAt_cos s).mul_const (su2SpinHalfLie1 M a u))
      exact h1.congr_deriv (by ring)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall hlie1_trig)
  exact ⟨htrig, hd1, hlie1_trig, hd2⟩

/-- **`HWS2b` (`su2SpinHalfTrace_casimir_eq_neg_three` — `PoC-10` Casimir `-3` Identity):**
    1. Across all three `SU(2)` Pauli generators `a : Fin 3`, the sum of second right-Lie
       derivatives of `su2SpinHalfTrace M` at `s = 0` equals `-3 * su2SpinHalfTrace M u`;
    2. Along the single Cartan `U(1)` generator `a = 2`, the second right-Lie derivative at
       `s = 0` equals `-1 * su2SpinHalfTrace M u` (the two non-abelian transverse generators
       `a = 0, 1` contribute `-2 * su2SpinHalfTrace M u`). -/
theorem su2SpinHalfTrace_casimir_eq_neg_three
    (M : Matrix (Fin 2) (Fin 2) ℂ) (u : SU2Group) :
    (∑ a : Fin 3,
      deriv (fun s ↦ su2SpinHalfLie1 M a (u * su2PauliRot a s)) 0) =
        -3 * su2SpinHalfTrace M u ∧
    deriv (fun s ↦ su2SpinHalfLie1 M 2 (u * su2PauliRot 2 s)) 0 =
      -1 * su2SpinHalfTrace M u := by
  have h_each : ∀ a : Fin 3,
      deriv (fun s ↦ su2SpinHalfLie1 M a (u * su2PauliRot a s)) 0 =
        -su2SpinHalfTrace M u := fun a ↦ by
    have hd := ((su2SpinHalfTrace_mul_pauliRot_and_derivs M a u).2.2.2 0).deriv
    rw [Real.cos_zero, Real.sin_zero] at hd
    linarith
  refine ⟨?_, ?_⟩
  · simp_rw [h_each]
    rw [Fin.sum_univ_three]
    ring
  · rw [h_each 2]; ring

/-- **`HWS2c` (`probHaar_su2SpinHalf_grad_sq_eq_three_sq`):**
    Exact `100%` free-link (`β = 0`) Cramér–Rao saturation on `probHaar SU2Group`:
    1. For each `a : Fin 3`, `∫ u, (R_a L_M u)² ∂probHaar = ∫ u, (L_M u)² ∂probHaar`;
    2. Summing over `a : Fin 3`:
       `∫ u, ∑_a (R_a L_M u)² ∂probHaar = 3 * ∫ u, (L_M u)² ∂probHaar`. -/
theorem probHaar_su2SpinHalf_grad_sq_eq_three_sq
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ a : Fin 3,
      (∫ u : SU2Group, (su2SpinHalfLie1 M a u) ^ 2 ∂(probHaar SU2Group)) =
        ∫ u : SU2Group, (su2SpinHalfTrace M u) ^ 2 ∂(probHaar SU2Group)) ∧
    (∫ u : SU2Group, (∑ a : Fin 3, (su2SpinHalfLie1 M a u) ^ 2) ∂(probHaar SU2Group)) =
      3 * ∫ u : SU2Group, (su2SpinHalfTrace M u) ^ 2 ∂(probHaar SU2Group) := by
  -- Lift to `cube4 1` (`Link4D (cube4 1)`) at link `e₀ = (0, 0)` and apply `HWS1b` at `w₀ = 1`!
  let N1 : Fin 4 → ℕ := fun _ ↦ 1
  let e₀ : Link4D N1 := (0, 0)
  have hproj_mp : MeasurePreserving (fun U : Link4D N1 → SU2Group ↦ U e₀)
      (linkHaar4D SU2Group N1) (probHaar SU2Group) :=
    measurePreserving_eval_link4D SU2Group N1 e₀
  have h_each : ∀ a : Fin 3,
      (∫ u : SU2Group, (su2SpinHalfLie1 M a u) ^ 2 ∂(probHaar SU2Group)) =
        ∫ u : SU2Group, (su2SpinHalfTrace M u) ^ 2 ∂(probHaar SU2Group) := fun a ↦ by
    let fU : (Link4D N1 → SU2Group) → ℝ := fun U ↦ su2SpinHalfTrace M (U e₀)
    let WU : (Link4D N1 → SU2Group) → ℝ := fun U ↦ su2SpinHalfLie1 M a (U e₀)
    let dfU : ℝ → (Link4D N1 → SU2Group) → ℝ := fun s U ↦
      -Real.sin s * fU U + Real.cos s * WU U
    let dWU : ℝ → (Link4D N1 → SU2Group) → ℝ := fun s U ↦
      -Real.cos s * fU U - Real.sin s * WU U
    have hfU_c : Continuous fU := (continuous_su2SpinHalfTrace M).comp (continuous_apply e₀)
    have hWU_c : Continuous WU := (continuous_su2SpinHalfLie1 M a).comp (continuous_apply e₀)
    have hdfU_c : Continuous (Function.uncurry dfU) :=
      (((Real.continuous_sin.neg).comp continuous_fst).mul (hfU_c.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul (hWU_c.comp continuous_snd))
    have hdWU_c : Continuous (Function.uncurry dWU) :=
      (((Real.continuous_cos.neg).comp continuous_fst).mul (hfU_c.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul (hWU_c.comp continuous_snd))
    have hibp := (linkHaar4D_oneParam_right_ibp SU2Group (N := N1) e₀ (su2PauliRot a)
      (continuous_su2PauliRot a) (su2PauliRot_zero a)
      (fun _ ↦ (1 : ℝ)) fU WU (fun _ _ ↦ (0 : ℝ)) dfU dWU
      continuous_const hfU_c hWU_c continuous_const hdfU_c hdWU_c
      (fun s _ ↦ hasDerivAt_const s (1 : ℝ))
      (fun s U ↦ by
        have hd := (su2SpinHalfTrace_mul_pauliRot_and_derivs M a (U e₀)).2.1 s
        simpa [fU, WU, dfU, linkRightMul] using hd)
      (fun s U ↦ by
        have hd := (su2SpinHalfTrace_mul_pauliRot_and_derivs M a (U e₀)).2.2.2 s
        simpa [fU, WU, dWU, linkRightMul] using hd)).2
      (fun _ ↦ 0) (fun _ ↦ by ring)
    have hlhs : (∫ U : Link4D N1 → SU2Group,
        (1 : ℝ) * (fU U * (-(0 : ℝ) * WU U - dWU 0 U)) ∂(linkHaar4D SU2Group N1)) =
        ∫ u : SU2Group, (su2SpinHalfTrace M u) ^ 2 ∂(probHaar SU2Group) := by
      have hmap : (∫ u : SU2Group, (su2SpinHalfTrace M u) ^ 2
          ∂(Measure.map (fun U : Link4D N1 → SU2Group ↦ U e₀) (linkHaar4D SU2Group N1))) =
          ∫ U : Link4D N1 → SU2Group, (su2SpinHalfTrace M (U e₀)) ^ 2
            ∂(linkHaar4D SU2Group N1) :=
        integral_map hproj_mp.measurable.aemeasurable
          (by rw [hproj_mp.map_eq]
              exact ((continuous_su2SpinHalfTrace M).pow 2).aestronglyMeasurable)
      rw [hproj_mp.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only [fU, WU, dWU]
      rw [Real.cos_zero, Real.sin_zero]
      ring
    have hrhs : (∫ U : Link4D N1 → SU2Group,
        (1 : ℝ) * (dfU 0 U * WU U) ∂(linkHaar4D SU2Group N1)) =
        ∫ u : SU2Group, (su2SpinHalfLie1 M a u) ^ 2 ∂(probHaar SU2Group) := by
      have hmap : (∫ u : SU2Group, (su2SpinHalfLie1 M a u) ^ 2
          ∂(Measure.map (fun U : Link4D N1 → SU2Group ↦ U e₀) (linkHaar4D SU2Group N1))) =
          ∫ U : Link4D N1 → SU2Group, (su2SpinHalfLie1 M a (U e₀)) ^ 2
            ∂(linkHaar4D SU2Group N1) :=
        integral_map hproj_mp.measurable.aemeasurable
          (by rw [hproj_mp.map_eq]
              exact ((continuous_su2SpinHalfLie1 M a).pow 2).aestronglyMeasurable)
      rw [hproj_mp.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
      dsimp only [fU, WU, dfU]
      rw [Real.cos_zero, Real.sin_zero]
      ring
    linarith [hibp, hlhs, hrhs]
  refine ⟨h_each, ?_⟩
  have : IsProbabilityMeasure (probHaar SU2Group) := inferInstance
  rw [integral_finsetSum Finset.univ (f := fun a u ↦ (su2SpinHalfLie1 M a u) ^ 2) fun a _ ↦
    ((continuous_su2SpinHalfLie1 M a).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp_rw [h_each]
  rw [Fin.sum_univ_three]
  ring

/-! ## Section 3 (`HWS3`): Closed-Form 4D `SU(2)` Wilson Action Lie Score & `SPCP4` Weld -/

private def HasMat2DerivAt (X : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (X' : Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) : Prop :=
  ∀ i j : Fin 2,
    HasDerivAt (fun τ ↦ (X τ i j).re) (X' i j).re s ∧
    HasDerivAt (fun τ ↦ (X τ i j).im) (X' i j).im s

private lemma hasMat2DerivAt_two_smul
    {α β : ℝ → ℝ} {α' β' : ℝ} {s : ℝ}
    (hα : HasDerivAt α α' s) (hβ : HasDerivAt β β' s)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    HasMat2DerivAt (fun τ ↦ (α τ : ℂ) • A + (β τ : ℂ) • B)
      ((α' : ℂ) • A + (β' : ℂ) • B) s := by
  intro i j
  have hre : (fun τ ↦ (((α τ : ℂ) • A + (β τ : ℂ) • B) i j).re) =
      fun τ ↦ α τ * (A i j).re + β τ * (B i j).re := by
    funext τ; simp
  have him : (fun τ ↦ (((α τ : ℂ) • A + (β τ : ℂ) • B) i j).im) =
      fun τ ↦ α τ * (A i j).im + β τ * (B i j).im := by
    funext τ; simp
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact ((hα.mul_const (A i j).re).add (hβ.mul_const (B i j).re)).congr_deriv
      (by simp)
  · rw [him]
    exact ((hα.mul_const (A i j).im).add (hβ.mul_const (B i j).im)).congr_deriv
      (by simp)

private lemma hasMat2DerivAt_mul
    {X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {X' Y' : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ}
    (hX : HasMat2DerivAt X X' s) (hY : HasMat2DerivAt Y Y' s) :
    HasMat2DerivAt (fun τ ↦ X τ * Y τ) (X' * Y s + X s * Y') s := by
  intro i j
  have hterm : ∀ k : Fin 2,
      HasDerivAt (fun τ ↦ (X τ i k * Y τ k j).re)
        ((X' i k * Y s k j).re + (X s i k * Y' k j).re) s ∧
      HasDerivAt (fun τ ↦ (X τ i k * Y τ k j).im)
        ((X' i k * Y s k j).im + (X s i k * Y' k j).im) s := fun k ↦ by
    obtain ⟨hXr, hXi⟩ := hX i k
    obtain ⟨hYr, hYi⟩ := hY k j
    refine ⟨?_, ?_⟩
    · have hpt : (fun τ ↦ (X τ i k * Y τ k j).re) =
          fun τ ↦ (X τ i k).re * (Y τ k j).re - (X τ i k).im * (Y τ k j).im := by
        funext τ; simp [Complex.mul_re]
      rw [hpt]
      exact ((hXr.mul hYr).sub (hXi.mul hYi)).congr_deriv (by simp [Complex.mul_re]; ring)
    · have hpt : (fun τ ↦ (X τ i k * Y τ k j).im) =
          fun τ ↦ (X τ i k).re * (Y τ k j).im + (X τ i k).im * (Y τ k j).re := by
        funext τ; simp [Complex.mul_im]
      rw [hpt]
      exact ((hXr.mul hYi).add (hXi.mul hYr)).congr_deriv (by simp [Complex.mul_im]; ring)
  refine ⟨?_, ?_⟩
  · have hpt : (fun τ ↦ ((X τ * Y τ) i j).re) =
        fun τ ↦ (X τ i 0 * Y τ 0 j).re + (X τ i 1 * Y τ 1 j).re := by
      funext τ; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hpt]
    exact ((hterm 0).1.add (hterm 1).1).congr_deriv
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · have hpt : (fun τ ↦ ((X τ * Y τ) i j).im) =
        fun τ ↦ (X τ i 0 * Y τ 0 j).im + (X τ i 1 * Y τ 1 j).im := by
      funext τ; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hpt]
    exact ((hterm 0).2.add (hterm 1).2).congr_deriv
      (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

private lemma hasMat2DerivAt_re_trace
    {X : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {X' : Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ}
    (hX : HasMat2DerivAt X X' s) :
    HasDerivAt (fun τ ↦ (Matrix.trace (X τ)).re) (Matrix.trace X').re s := by
  have hpt : (fun τ ↦ (Matrix.trace (X τ)).re) =
      fun τ ↦ (X τ 0 0).re + (X τ 1 1).re := by
    funext τ; simp [Matrix.trace, Fin.sum_univ_two]
  rw [hpt]
  exact ((hX 0 0).1.add (hX 1 1).1).congr_deriv (by simp [Matrix.trace, Fin.sum_univ_two])

/-- Derivative matrix of a positive link factor `(linkRightMul e (su2PauliRot a s) U e').1.1`. -/
def su2LinkPosDerivMat {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if e' = e then
    ((-Real.sin s : ℝ) : ℂ) • (U e').1.1 +
      (Real.cos s : ℂ) • ((U e').1.1 * (Complex.I • su2PauliMat a))
  else 0

/-- Derivative matrix of an inverted link factor
    `((linkRightMul e (su2PauliRot a s) U e')⁻¹).1.1`. -/
def su2LinkInvDerivMat {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if e' = e then
    ((-Real.sin s : ℝ) : ℂ) • ((U e')⁻¹).1.1 -
      (Real.cos s : ℂ) • ((Complex.I • su2PauliMat a) * ((U e')⁻¹).1.1)
  else 0

/-- Closed-form right-Lie derivative of `charPlaq SU2Group su2FundRep (plaquetteHolonomy4D ... p)`
    at arbitrary rotation angle `s : ℝ` along `(e, a)` (valid for all
    `[∀ μ, NeZero (N μ)]`). -/
def su2PlaqLieDerivAt {N : Fin 4 → ℕ}
    (e : Link4D N) (a : Fin 3) (p : Plaquette4D N) (s : ℝ) (U : Link4D N → SU2Group) : ℝ :=
  let V := linkRightMul e (su2PauliRot a s) U
  let e₁ : Link4D N := (p.1, p.2.1.1)
  let e₂ : Link4D N := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  let e₃ : Link4D N := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  let e₄ : Link4D N := (p.1, p.2.1.2)
  let A₁ := (V e₁).1.1
  let A₂ := (V e₂).1.1
  let A₃ := ((V e₃)⁻¹).1.1
  let A₄ := ((V e₄)⁻¹).1.1
  let A₁' := su2LinkPosDerivMat e e₁ a s U
  let A₂' := su2LinkPosDerivMat e e₂ a s U
  let A₃' := su2LinkInvDerivMat e e₃ a s U
  let A₄' := su2LinkInvDerivMat e e₄ a s U
  (Matrix.trace
    (((A₁' * A₂ + A₁ * A₂') * A₃ + (A₁ * A₂) * A₃') * A₄ +
      ((A₁ * A₂) * A₃) * A₄')).re

/-- Closed-form right-Lie derivative of `β * wilsonAction4D s₀` at angle `s : ℝ`. -/
def su2WilsonActionLieDerivAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) : ℝ :=
  β * ∑ p : Plaquette4D N, su2PlaqLieDerivAt e a p s U

/-- Closed-form `s = 0` right-Lie Wilson action score `R_{e,a} (β * wilsonAction4D s₀) U`. -/
def su2WilsonScore {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e : Link4D N) (a : Fin 3) (U : Link4D N → SU2Group) : ℝ :=
  su2WilsonActionLieDerivAt β e a 0 U

private lemma continuous_su2LinkPosDerivMat {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) :
    Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦ su2LinkPosDerivMat e e' a q.1 q.2) := by
  unfold su2LinkPosDerivMat
  split_ifs
  · have hUe : Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦ (q.2 e').1.1) :=
      (continuous_subtype_val.comp continuous_subtype_val).comp
        ((continuous_apply e').comp continuous_snd)
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.neg.comp continuous_fst)).smul
      hUe).add
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).smul
        (hUe.matrix_mul continuous_const))
  · exact continuous_const

private lemma continuous_su2LinkInvDerivMat {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) :
    Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦ su2LinkInvDerivMat e e' a q.1 q.2) := by
  unfold su2LinkInvDerivMat
  split_ifs
  · have hUe_inv : Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦ ((q.2 e')⁻¹).1.1) :=
      (continuous_subtype_val.comp continuous_subtype_val).comp
        (((continuous_apply e').comp continuous_snd).inv)
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.neg.comp continuous_fst)).smul
      hUe_inv).sub
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).smul
        (continuous_const.matrix_mul hUe_inv))
  · exact continuous_const

lemma continuous_su2WilsonActionLieDerivAt {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e : Link4D N) (a : Fin 3) :
    Continuous (Function.uncurry (su2WilsonActionLieDerivAt (N := N) β e a)) := by
  refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
  change Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦ su2PlaqLieDerivAt e a p q.1 q.2)
  unfold su2PlaqLieDerivAt
  have hV : Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦
      linkRightMul e (su2PauliRot a q.1) q.2) :=
    (continuous_linkRightMul_joint SU2Group e).comp
      (((continuous_su2PauliRot a).comp continuous_fst).prodMk continuous_snd)
  have hpos : ∀ e' : Link4D N, Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦
      ((linkRightMul e (su2PauliRot a q.1) q.2) e').1.1) := fun e' ↦
    (continuous_subtype_val.comp continuous_subtype_val).comp ((continuous_apply e').comp hV)
  have hinv : ∀ e' : Link4D N, Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦
      (((linkRightMul e (su2PauliRot a q.1) q.2) e')⁻¹).1.1) := fun e' ↦
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (((continuous_apply e').comp hV).inv)
  set e₁ : Link4D N := (p.1, p.2.1.1)
  set e₂ : Link4D N := (shiftSite4D p.1 p.2.1.1, p.2.1.2)
  set e₃ : Link4D N := (shiftSite4D p.1 p.2.1.2, p.2.1.1)
  set e₄ : Link4D N := (p.1, p.2.1.2)
  have hA1 := hpos e₁
  have hA2 := hpos e₂
  have hA3 := hinv e₃
  have hA4 := hinv e₄
  have hA1' := continuous_su2LinkPosDerivMat e e₁ a
  have hA2' := continuous_su2LinkPosDerivMat e e₂ a
  have hA3' := continuous_su2LinkInvDerivMat e e₃ a
  have hA4' := continuous_su2LinkInvDerivMat e e₄ a
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    ((((((hA1'.matrix_mul hA2).add (hA1.matrix_mul hA2')).matrix_mul hA3).add
      ((hA1.matrix_mul hA2).matrix_mul hA3')).matrix_mul hA4).add
      (((hA1.matrix_mul hA2).matrix_mul hA3).matrix_mul hA4')))

private lemma hasMat2DerivAt_linkPos {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) :
    HasMat2DerivAt (fun τ ↦ ((linkRightMul e (su2PauliRot a τ) U) e').1.1)
      (su2LinkPosDerivMat e e' a s U) s := by
  unfold su2LinkPosDerivMat
  by_cases h : e' = e
  · subst h
    simp only [↓reduceIte]
    have hpt : (fun τ : ℝ ↦ ((linkRightMul e' (su2PauliRot a τ) U) e').1.1) =
        fun τ ↦ (Real.cos τ : ℂ) • (U e').1.1 +
          (Real.sin τ : ℂ) • ((U e').1.1 * (Complex.I • su2PauliMat a)) := by
      funext τ
      simp only [linkRightMul, Function.update_self]
      change (U e').1.1 * (su2PauliRot a τ).1.1 = _
      rw [su2PauliRot_mat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    rw [hpt]
    exact hasMat2DerivAt_two_smul (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s) _ _
  · simp only [h, ↓reduceIte]
    have hpt : (fun τ : ℝ ↦ ((linkRightMul e (su2PauliRot a τ) U) e').1.1) =
        fun _ ↦ (1 : ℂ) • (U e').1.1 + (0 : ℂ) • (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext τ
      simp [linkRightMul, Function.update_of_ne h]
    rw [hpt]
    have hd := hasMat2DerivAt_two_smul (hasDerivAt_const s (1 : ℝ))
      (hasDerivAt_const s (0 : ℝ)) (U e').1.1 0
    simpa using hd

private lemma hasMat2DerivAt_linkInv {N : Fin 4 → ℕ}
    (e e' : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) :
    HasMat2DerivAt (fun τ ↦ (((linkRightMul e (su2PauliRot a τ) U) e')⁻¹).1.1)
      (su2LinkInvDerivMat e e' a s U) s := by
  unfold su2LinkInvDerivMat
  by_cases h : e' = e
  · subst h
    simp only [↓reduceIte]
    have hpt : (fun τ : ℝ ↦ (((linkRightMul e' (su2PauliRot a τ) U) e')⁻¹).1.1) =
        fun τ ↦ (Real.cos τ : ℂ) • ((U e')⁻¹).1.1 +
          ((-Real.sin τ : ℝ) : ℂ) • ((Complex.I • su2PauliMat a) * ((U e')⁻¹).1.1) := by
      funext τ
      have hupd : (linkRightMul e' (su2PauliRot a τ) U) e' = U e' * su2PauliRot a τ := by
        simp [linkRightMul]
      rw [hupd, _root_.mul_inv_rev, su2PauliRot_inv]
      change (su2PauliRot a (-τ)).1.1 * ((U e')⁻¹).1.1 = _
      rw [su2PauliRot_mat, Real.cos_neg, Real.sin_neg, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [hpt, sub_eq_add_neg, ← smul_neg]
    have hd := hasMat2DerivAt_two_smul (Real.hasDerivAt_cos s)
      (Real.hasDerivAt_sin s).neg ((U e')⁻¹).1.1
      ((Complex.I • su2PauliMat a) * ((U e')⁻¹).1.1)
    convert hd using 1
    ext i j
    simp
  · simp only [h, ↓reduceIte]
    have hpt : (fun τ : ℝ ↦ (((linkRightMul e (su2PauliRot a τ) U) e')⁻¹).1.1) =
        fun _ ↦ (1 : ℂ) • ((U e')⁻¹).1.1 +
          (0 : ℂ) • (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext τ
      simp [linkRightMul, Function.update_of_ne h]
    rw [hpt]
    have hd := hasMat2DerivAt_two_smul (hasDerivAt_const s (1 : ℝ))
      (hasDerivAt_const s (0 : ℝ)) ((U e')⁻¹).1.1 0
    simpa using hd

/-- **`HWS3a` (`hasDerivAt_wilsonBoltzmann4D_pauliRot`):**
    Exact right-Lie derivative of `wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β` along
    `linkRightMul e (su2PauliRot a s)` for every `β : ℝ`, `N`, `e : Link4D N`, `a : Fin 3`,
    `s : ℝ`, and `U : Link4D N → SU2Group`. -/
theorem hasDerivAt_wilsonBoltzmann4D_pauliRot {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (e : Link4D N) (a : Fin 3) (s : ℝ) (U : Link4D N → SU2Group) :
    let s₀ := charPlaq SU2Group su2FundRep
    HasDerivAt (fun τ ↦ wilsonBoltzmann4D s₀ β (linkRightMul e (su2PauliRot a τ) U))
      (wilsonBoltzmann4D s₀ β (linkRightMul e (su2PauliRot a s) U) *
        su2WilsonActionLieDerivAt β e a s U) s := by
  intro s₀
  have hplaq : ∀ p : Plaquette4D N,
      HasDerivAt (fun τ ↦ s₀ (plaquetteHolonomy4D (linkRightMul e (su2PauliRot a τ) U) p))
        (su2PlaqLieDerivAt e a p s U) s := fun p ↦ by
    have hm1 := hasMat2DerivAt_linkPos e (p.1, p.2.1.1) a s U
    have hm2 := hasMat2DerivAt_linkPos e (shiftSite4D p.1 p.2.1.1, p.2.1.2) a s U
    have hm3 := hasMat2DerivAt_linkInv e (shiftSite4D p.1 p.2.1.2, p.2.1.1) a s U
    have hm4 := hasMat2DerivAt_linkInv e (p.1, p.2.1.2) a s U
    have hm := hasMat2DerivAt_mul (hasMat2DerivAt_mul (hasMat2DerivAt_mul hm1 hm2) hm3) hm4
    exact hasMat2DerivAt_re_trace hm
  have hsum : HasDerivAt
      (fun τ ↦ β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D N)),
        s₀ (plaquetteHolonomy4D (linkRightMul e (su2PauliRot a τ) U) p))
      (su2WilsonActionLieDerivAt β e a s U) s :=
    (HasDerivAt.fun_sum fun p _ ↦ hplaq p).const_mul β
  exact hsum.exp

/-- Multi-link `SU(2)` Witten–Stein score operator on `Link4D N → SU2Group`:
    `S_β(W)(U) = ∑_{e, a} (-su2WilsonScore β e a U * W e a U - dW e a 0 U)`. -/
def su2WilsonSteinScore {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β : ℝ) (W : Link4D N → Fin 3 → (Link4D N → SU2Group) → ℝ)
    (dW : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (U : Link4D N → SU2Group) : ℝ :=
  ∑ e : Link4D N, ∑ a : Fin 3, (-su2WilsonScore β e a U * W e a U - dW e a 0 U)

/-- **`HWS3b` (`su2_wilsonBoltzmann4D_witten_stein_ibp`):**
    **Unconditional All-`(β, N)` 4D `SU(2)` Link-Haar Witten–Stein Integration by Parts:**
    Discharges `hstein` of `WSWB1a`/`WSWB1b` unconditionally on `linkHaar4D SU2Group N` under
    `wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β` for every `β : ℝ` and every `N`. -/
theorem su2_wilsonBoltzmann4D_witten_stein_ibp
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (β : ℝ)
    (f : (Link4D N → SU2Group) → ℝ)
    (df : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (W : Link4D N → Fin 3 → (Link4D N → SU2Group) → ℝ)
    (dW : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (hf_c : Continuous f)
    (hdf_c : ∀ e a, Continuous (Function.uncurry (df e a)))
    (hW_c : ∀ e a, Continuous (W e a))
    (hdW_c : ∀ e a, Continuous (Function.uncurry (dW e a)))
    (hdf : ∀ e a s U,
      HasDerivAt (fun τ ↦ f (linkRightMul e (su2PauliRot a τ) U)) (df e a s U) s)
    (hdW : ∀ e a s U,
      HasDerivAt (fun τ ↦ W e a (linkRightMul e (su2PauliRot a τ) U)) (dW e a s U) s) :
    let s₀ := charPlaq SU2Group su2FundRep
    (∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D s₀ β U * (f U * su2WilsonSteinScore β W dW U)
        ∂(linkHaar4D SU2Group N)) =
      ∫ U : Link4D N → SU2Group,
        wilsonBoltzmann4D s₀ β U * (∑ e : Link4D N, ∑ a : Fin 3, df e a 0 U * W e a U)
        ∂(linkHaar4D SU2Group N) := by
  intro s₀
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hw₀_c : Continuous (wilsonBoltzmann4D s₀ β : (Link4D N → SU2Group) → ℝ) :=
    continuous_wilsonBoltzmann4D SU2Group hs₀ β
  have hsingle : ∀ (e : Link4D N) (a : Fin 3),
      (∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D s₀ β U *
            (f U * (-su2WilsonScore β e a U * W e a U - dW e a 0 U))
          ∂(linkHaar4D SU2Group N)) =
        ∫ U : Link4D N → SU2Group,
          wilsonBoltzmann4D s₀ β U * (df e a 0 U * W e a U)
          ∂(linkHaar4D SU2Group N) := fun e a ↦ by
    let dw₀ : ℝ → (Link4D N → SU2Group) → ℝ := fun s U ↦
      wilsonBoltzmann4D s₀ β (linkRightMul e (su2PauliRot a s) U) *
        su2WilsonActionLieDerivAt β e a s U
    have hrot_c : Continuous (fun q : ℝ × (Link4D N → SU2Group) ↦
        linkRightMul e (su2PauliRot a q.1) q.2) :=
      (continuous_linkRightMul_joint SU2Group e).comp
        (((continuous_su2PauliRot a).comp continuous_fst).prodMk continuous_snd)
    have hdw₀_c : Continuous (Function.uncurry dw₀) :=
      (hw₀_c.comp hrot_c).mul (continuous_su2WilsonActionLieDerivAt β e a)
    exact (linkHaar4D_oneParam_right_ibp SU2Group e (su2PauliRot a)
      (continuous_su2PauliRot a) (su2PauliRot_zero a)
      (wilsonBoltzmann4D s₀ β) f (W e a) dw₀ (df e a) (dW e a)
      hw₀_c hf_c (hW_c e a) hdw₀_c (hdf_c e a) (hdW_c e a)
      (fun s U ↦ hasDerivAt_wilsonBoltzmann4D_pauliRot β e a s U)
      (hdf e a) (hdW e a)).2
      (su2WilsonScore β e a)
      (fun U ↦ by
        dsimp only [dw₀, su2WilsonScore]
        rw [su2PauliRot_zero, linkRightMul_one])
  have hsc_c : ∀ e a, Continuous (su2WilsonScore (N := N) β e a) := fun e a ↦
    hws_cont_slice (continuous_su2WilsonActionLieDerivAt β e a) 0
  have hint_L : ∀ (e : Link4D N) (a : Fin 3), Integrable
      (fun U ↦ wilsonBoltzmann4D s₀ β U *
        (f U * (-su2WilsonScore β e a U * W e a U - dW e a 0 U)))
      (linkHaar4D SU2Group N) := fun e a ↦
    integrable_continuous_linkHaar4D SU2Group
      (hw₀_c.mul (hf_c.mul ((((hsc_c e a).neg).mul (hW_c e a)).sub
        (hws_cont_slice (hdW_c e a) 0))))
  have hint_R : ∀ (e : Link4D N) (a : Fin 3), Integrable
      (fun U ↦ wilsonBoltzmann4D s₀ β U * (df e a 0 U * W e a U))
      (linkHaar4D SU2Group N) := fun e a ↦
    integrable_continuous_linkHaar4D SU2Group
      (hw₀_c.mul ((hws_cont_slice (hdf_c e a) 0).mul (hW_c e a)))
  have hpt_L : (fun U ↦ wilsonBoltzmann4D s₀ β U * (f U * su2WilsonSteinScore β W dW U)) =
      fun U ↦ ∑ e : Link4D N, ∑ a : Fin 3,
        wilsonBoltzmann4D s₀ β U *
          (f U * (-su2WilsonScore β e a U * W e a U - dW e a 0 U)) := by
    funext U
    unfold su2WilsonSteinScore
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
  have hpt_R : (fun U ↦ wilsonBoltzmann4D s₀ β U *
        (∑ e : Link4D N, ∑ a : Fin 3, df e a 0 U * W e a U)) =
      fun U ↦ ∑ e : Link4D N, ∑ a : Fin 3,
        wilsonBoltzmann4D s₀ β U * (df e a 0 U * W e a U) := by
    funext U
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
  rw [hpt_L, hpt_R,
    integral_finsetSum Finset.univ (fun e _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ hint_L e a),
    integral_finsetSum Finset.univ (fun e _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ hint_R e a)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun a _ ↦ hint_L e a),
    integral_finsetSum Finset.univ (fun a _ ↦ hint_R e a)]
  exact Finset.sum_congr rfl fun a _ ↦ hsingle e a

/-- **`HWS3c` (`su2_pinned_twist_witten_stein_cramer_rao_le`):**
    **All-`(β, β_pin, N)` `linkHaar4D SU2Group N` Pinned Center-Twist Witten–Stein Cramér–Rao
    Bound:** welds `HWS1b` + `WSWB1b` + `SPCP4` (`su2_ymExpect4D_pinned_twist_le_two_stiffness`)
    into one theorem on `linkHaar4D SU2Group N`. Its hypotheses are the regularity of the test
    field, the sign of `N₁`, the positivity of the denominator, and the stiffness written as
    `E[-g] - E[d₁²]`. -/
theorem su2_pinned_twist_witten_stein_cramer_rao_le
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n) (h2n : 2 ≤ n)
    (hN1 : 2 ≤ N 1) (β β_pin : ℝ) {n₁ n₂ n₃ : ℝ}
    (hunit : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1)
    (g d₁ : (Link4D N → SU2Group) → ℝ)
    (dd₁ : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (W : Link4D N → Fin 3 → (Link4D N → SU2Group) → ℝ)
    (dW : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (dw_pin : Link4D N → Fin 3 → ℝ → (Link4D N → SU2Group) → ℝ)
    (score_pin : Link4D N → Fin 3 → (Link4D N → SU2Group) → ℝ)
    (hd₁_c : Continuous d₁)
    (hdd₁_c : ∀ e a, Continuous (Function.uncurry (dd₁ e a)))
    (hW_c : ∀ e a, Continuous (W e a))
    (hdW_c : ∀ e a, Continuous (Function.uncurry (dW e a)))
    (hdw_c : ∀ e a, Continuous (Function.uncurry (dw_pin e a)))
    (hscore_c : ∀ e a, Continuous (score_pin e a))
    (hdw : ∀ e a s U, HasDerivAt
      (fun τ ↦ (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β
          (linkRightMul e (su2PauliRot a τ) U)) *
        (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1
            (reflLinkConfig0 (linkRightMul e (su2PauliRot a τ) U)) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1
            (linkRightMul e (su2PauliRot a τ) U)))
      (dw_pin e a s U) s)
    (hscore : ∀ e a U, dw_pin e a 0 U =
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)) * score_pin e a U)
    (hdd₁ : ∀ e a s U,
      HasDerivAt (fun τ ↦ d₁ (linkRightMul e (su2PauliRot a τ) U)) (dd₁ e a s U) s)
    (hdW : ∀ e a s U,
      HasDerivAt (fun τ ↦ W e a (linkRightMul e (su2PauliRot a τ) U)) (dW e a s U) s)
    (hN_nn : ∀ U, 0 ≤ ∑ e : Link4D N, ∑ a : Fin 3, dd₁ e a 0 U * W e a U)
    (hS_pos : 0 < ∫ U : Link4D N → SU2Group,
      (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
        (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
          posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)) *
        (∑ e : Link4D N, ∑ a : Fin 3, (-score_pin e a U * W e a U - dW e a 0 U)) ^ 2
      ∂(linkHaar4D SU2Group N))
    (hstiff_eq : su2PinnedStiffness4D β β_pin N hunit =
      (∫ U : Link4D N → SU2Group,
        (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)) * (-g U)
        ∂(linkHaar4D SU2Group N)) /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1 -
      (∫ U : Link4D N → SU2Group,
        (wilsonBoltzmann4D (charPlaq SU2Group su2FundRep) β U *
          (posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 (reflLinkConfig0 U) *
            posHalfPinWeight (charPlaq SU2Group su2FundRep) β_pin 1 U)) * (d₁ U) ^ 2
        ∂(linkHaar4D SU2Group N)) /
        pinnedHolonomyZ4D SU2Group (charPlaq SU2Group su2FundRep) β β_pin N 1) :
    let s₀ := charPlaq SU2Group su2FundRep
    let pinObs (x : SU2Group) : (Link4D N → SU2Group) → ℝ := fun U ↦
      posHalfPinWeight s₀ β_pin x (reflLinkConfig0 U) * posHalfPinWeight s₀ β_pin 1 U
    let w_pin : (Link4D N → SU2Group) → ℝ := fun U ↦
      wilsonBoltzmann4D s₀ β U * pinObs 1 U
    let Z_pin := ∫ U : Link4D N → SU2Group, w_pin U ∂(linkHaar4D SU2Group N)
    let N₁ : (Link4D N → SU2Group) → ℝ := fun U ↦
      ∑ e : Link4D N, ∑ a : Fin 3, dd₁ e a 0 U * W e a U
    let S₁ : (Link4D N → SU2Group) → ℝ := fun U ↦
      ∑ e : Link4D N, ∑ a : Fin 3, (-score_pin e a U * W e a U - dW e a 0 U)
    1 - ymExpect4D SU2Group s₀ β N (pinObs su2NegOne) /
          ymExpect4D SU2Group s₀ β N (pinObs 1) ≤
      2 * ((∫ U, w_pin U * (-g U) ∂(linkHaar4D SU2Group N)) / Z_pin -
        ((∫ U, w_pin U * N₁ U ∂(linkHaar4D SU2Group N)) / Z_pin) ^ 2 /
          ((∫ U, w_pin U * (S₁ U) ^ 2 ∂(linkHaar4D SU2Group N)) / Z_pin)) := by
  intro s₀ pinObs w_pin Z_pin N₁ S₁
  have hs₀ : Continuous s₀ := continuous_charPlaq SU2Group su2FundRep
  have hrefl_c : Continuous (reflLinkConfig0 (N := N) (G := SU2Group)) := by
    refine continuous_pi fun e ↦ ?_
    unfold reflLinkConfig0
    split_ifs
    · exact (continuous_apply (reflLinkPerm0 e)).inv
    · exact continuous_apply (reflLinkPerm0 e)
  have hpos1_c : Continuous (posHalfPinWeight (N := N) s₀ β_pin (1 : SU2Group)) := by
    unfold posHalfPinWeight
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact continuous_finsetSum _ fun x _ ↦
      hs₀.comp (continuous_const.mul (continuous_apply (x, 1)))
  have hw_c : Continuous w_pin :=
    (continuous_wilsonBoltzmann4D SU2Group hs₀ β).mul ((hpos1_c.comp hrefl_c).mul hpos1_c)
  have hS1_c : Continuous S₁ :=
    continuous_finsetSum _ fun e _ ↦ continuous_finsetSum _ fun a _ ↦
      ((((hscore_c e a).neg).mul (hW_c e a)).sub (hws_cont_slice (hdW_c e a) 0))
  have hw_nn : ∀ U, 0 ≤ w_pin U := fun U ↦ by
    dsimp only [w_pin, pinObs]
    unfold wilsonBoltzmann4D posHalfPinWeight
    positivity
  have hZ_eq : Z_pin = pinnedHolonomyZ4D SU2Group s₀ β β_pin N 1 := rfl
  have hZ_pos : 0 < Z_pin := by
    rw [hZ_eq]
    exact pinnedHolonomyZ4D_pos SU2Group hs₀ β β_pin 1
  have hstein_pin : (∫ U, w_pin U * (d₁ U * S₁ U) ∂(linkHaar4D SU2Group N)) =
      ∫ U, w_pin U * N₁ U ∂(linkHaar4D SU2Group N) := by
    have hsingle : ∀ (e : Link4D N) (a : Fin 3),
        (∫ U, w_pin U * (d₁ U * (-score_pin e a U * W e a U - dW e a 0 U))
            ∂(linkHaar4D SU2Group N)) =
          ∫ U, w_pin U * (dd₁ e a 0 U * W e a U) ∂(linkHaar4D SU2Group N) := fun e a ↦
      (linkHaar4D_oneParam_right_ibp SU2Group e (su2PauliRot a)
        (continuous_su2PauliRot a) (su2PauliRot_zero a)
        w_pin d₁ (W e a) (dw_pin e a) (dd₁ e a) (dW e a)
        hw_c hd₁_c (hW_c e a) (hdw_c e a) (hdd₁_c e a) (hdW_c e a)
        (hdw e a) (hdd₁ e a) (hdW e a)).2 (score_pin e a) (hscore e a)
    have hiL : ∀ e a, Integrable
        (fun U ↦ w_pin U * (d₁ U * (-score_pin e a U * W e a U - dW e a 0 U)))
        (linkHaar4D SU2Group N) := fun e a ↦
      integrable_continuous_linkHaar4D SU2Group
        (hw_c.mul (hd₁_c.mul ((((hscore_c e a).neg).mul (hW_c e a)).sub
          (hws_cont_slice (hdW_c e a) 0))))
    have hiR : ∀ e a, Integrable (fun U ↦ w_pin U * (dd₁ e a 0 U * W e a U))
        (linkHaar4D SU2Group N) := fun e a ↦
      integrable_continuous_linkHaar4D SU2Group
        (hw_c.mul ((hws_cont_slice (hdd₁_c e a) 0).mul (hW_c e a)))
    have hptL : (fun U ↦ w_pin U * (d₁ U * S₁ U)) =
        fun U ↦ ∑ e : Link4D N, ∑ a : Fin 3,
          w_pin U * (d₁ U * (-score_pin e a U * W e a U - dW e a 0 U)) := by
      funext U
      dsimp only [S₁]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
    have hptR : (fun U ↦ w_pin U * N₁ U) =
        fun U ↦ ∑ e : Link4D N, ∑ a : Fin 3, w_pin U * (dd₁ e a 0 U * W e a U) := by
      funext U
      dsimp only [N₁]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.mul_sum]
    rw [hptL, hptR,
      integral_finsetSum Finset.univ (fun e _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ hiL e a),
      integral_finsetSum Finset.univ (fun e _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ hiR e a)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun a _ ↦ hiL e a),
      integral_finsetSum Finset.univ (fun a _ ↦ hiR e a)]
    exact Finset.sum_congr rfl fun a _ ↦ hsingle e a
  have hcr := (witten_stein_canonical_grad_cramer_rao_bound
    (linkHaar4D SU2Group N) w_pin g d₁ S₁ N₁ (su2PinnedStiffness4D β β_pin N hunit)
    hw_nn hN_nn hZ_pos hS_pos
    (by rw [hstiff_eq, ← hZ_eq])
    (integrable_continuous_linkHaar4D SU2Group (hw_c.mul (hd₁_c.pow 2)))
    (integrable_continuous_linkHaar4D SU2Group (hw_c.mul (hS1_c.pow 2)))
    (integrable_continuous_linkHaar4D SU2Group (hw_c.mul (hd₁_c.mul hS1_c)))
    hstein_pin).2
  have hspcp4 := (su2_ymExpect4D_pinned_twist_le_two_stiffness hN0 h2n hN1 β β_pin hunit).1
  linarith

end

end Aperanton.SU2HaarLieIBPCasimirAndWittenStein4D
