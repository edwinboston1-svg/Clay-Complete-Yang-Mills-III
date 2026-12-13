/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D

/-!
# The swap defect from the conditioned fibre at the reference field
(`Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D`, `SCF1` to `SCF4`)

The operator's plan for S2 of 2026-12-10, Stage 2 on the branch chosen by the desk gate of Stage 0
(`gate2_agy_20261206/micro/s2_desk_gate_4d.c`): the pyramid. The gate reads, at the coarse field
`V = 1`: the conditioned fibre's correlations fall by a factor of six to twelve per coarse
spacing at every coupling, for SU(2) and for U(1); the covariance of the kernel ratios vanishes
within the noise where the fine theory is at strong coupling, at a kernel sharpness of order one.
This module writes the two things Stage 2 has to bound as quantities OF THE CONDITIONED FIBRE AT
THE REFERENCE FIELD, the quantities the gate measures.

## What it binds

`Measure.zsite`, `Measure.cond`; `stepStapledWeight`, `stepFibreMean`, `linkKerRatio`,
`ladderUpperWeight` (root 1042); `stapledLinkKer` with `integral_stapledLinkKer` (the link
kernel is a probability density in its coarse variable); `oneLinkTerm`, `KernelRatioMeanBound`
(root 1044); `seamDefect` (root 1043); `le_lastColdOf_of_conditioned_le` (root 1045).

## What it proves

1. **`SCF1` (`zsite_stepStapledWeight_eq`, `cond_stepStapledWeight_self_eq`).** THE ONE-LINK
   CONDITIONAL IS A LOCAL FIBRE MEAN: for one block step over any continuous positive fine
   weight, the coarse weight with the link `ℓ` integrated is the coarse weight times the fibre
   mean of `1 / κ_ℓ(·, V ℓ)`, so the one-link conditional density of the coarse weight at the
   field itself is `1 / E_V[1 / κ_ℓ(·, V ℓ)]`.
2. **`SCF2` (`oneLinkTerm_succ_eq_neg_sum_log_fibreMean`).** The one-link term of the ladder of
   depth `r + 1` at a reference field is minus the sum over the coarse links of the logarithm
   of the fibre mean, under the law of the level `1` given the reference field, of
   `1 / κ_ℓ`.
3. **`SCF3` (`KernelRatioCovBound`, `kernelRatioMeanBound_of_covBound`,
   `sum_log_one_add_mul_le`).** FROM a bound `ε ℓ ℓ'` of the fibre covariance of the kernel
   ratios of the bottom rung, for `|s| ≤ b`: root 1044's bound of the fibre means with
   `ρ = 1 + exp (4 |aSeq 0| b) ε`, and the total of `log ρ` is at most
   `exp (4 |aSeq 0| b)` times the total of `ε`.
4. **`SCF4` (`conditionedFibreDefect`, `abs_swapDefect4D_sub_conditionedFibreDefect_le`,
   `le_lastColdOf_of_conditionedFibreDefect_le`).** THE CROSSING STATEMENT OF STAGE 2 IN THE
   GATE'S QUANTITIES. With
   `conditionedFibreDefect = 2 log W_half(V_h) - log W_full(V_f)
      + 2 Σ_{ℓ half} log E_{V_h}[1/κ_ℓ] - Σ_{ℓ full} log E_{V_f}[1/κ_ℓ]`:
   the swap defect at the side `2 ^ (r + 1) * L_c` is within
   `exp (4 |aSeq 0| b) (2 Σ ε_half + Σ ε_full)` of it; and FROM
   `conditionedFibreDefect ≤ p` at one `β₀ ≥ 0` with
   `p + exp (4 |aSeq 0| b) (2 Σ ε_half + Σ ε_full) ≤ 1 / 80`:
   `β₀ ≤ lastColdOf G L (2 ^ (r + 1) * L_c)`, the input of root 958.

## Its strength

Items 1 and 2 are identities with no hypothesis beyond continuity and positivity. Items 3 and 4
hold FROM the covariance bound of the kernel ratios (item 4 also from the bound `p`); neither
bound is proved here. The count read from root 961 stays seven.

## The domain of the theorems

Items 1 to 3: every compact second countable Hausdorff group, every continuous plaquette
function, every pair of boxes with nonzero sides, every sharpness, every continuous positive
fine weight, every depth. Item 4: every compact connected simple Lie group with its carrier,
every base side, every depth `r + 1`, every `0 ≤ β₀`, every pair of reference fields.

## The control

The one-link conditional at the field claimed to be the fibre mean of `1 / κ_ℓ` itself (the
inverse left out), rejected at the claim.
-/

set_option autoImplicit false

namespace Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.MixedSecondDifferenceOfTheIntegratedSliceIsAFibreCovariance4D
open Aperanton.IteratedLadderMixedSecondDiffAndDobrushin4D
open Aperanton.CoarseTimeSeamDefectComparison4D
open Aperanton.CoarseMarginalChainRuleAndTotalMixedDependence4D
open Aperanton.SeamDefectBoundGivesOneColdBoxAtTheEntrance4D

noncomputable section

/-! ## Section 1 (`SCF1`). The one-link conditional is a local fibre mean -/

/-- **`SCF1` (`zsite_stepStapledWeight_eq`).** THE COARSE WEIGHT WITH ONE LINK INTEGRATED: for one
    block step over a continuous positive fine weight, it is the coarse weight times the fibre
    mean of `1 / κ_ℓ(·, V ℓ)`. The link kernel is a probability density in its coarse variable,
    so integrating the link `ℓ` out of the block kernel leaves `1 / κ_ℓ(U, V ℓ)`. -/
theorem zsite_stepStapledWeight_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) :
    Aperanton.Measure.zsite (probHaar G) (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω) ℓ V =
      stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V *
        stepFibreMean G s a ω V (fun U ↦ (stapledLinkKer G s a U ℓ (V ℓ))⁻¹) := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  unfold stepFibreMean
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne']
  unfold Aperanton.Measure.zsite stepStapledWeight
  have hjoint : Continuous fun p : G × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 (Function.update V ℓ p.1) * ω p.2 :=
    ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
      (continuous_snd.prodMk
        ((continuous_const (y := V)).update ℓ continuous_fst))).mul (hω.comp continuous_snd)
  have hint : Integrable (fun p : G × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 (Function.update V ℓ p.1) * ω p.2)
      ((probHaar G).prod (linkHaar4D G Nf)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  have hpt : ∀ g : G,
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U (Function.update V ℓ g) * ω U =
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * ω U *
          (stapledLinkKer G s a U ℓ (V ℓ))⁻¹ * stapledLinkKer G s a U ℓ g := by
    intro g
    have hne : stapledLinkKer G s a U ℓ (V ℓ) ≠ 0 := (stapledLinkKer_pos G hs a U ℓ (V ℓ)).ne'
    rw [stapledBlockKer_update G hs a U V ℓ g]
    unfold linkKerRatio
    field_simp
  simp only [hpt]
  rw [integral_const_mul, integral_stapledLinkKer G hs a U ℓ, mul_one]

/-- **`SCF1` (`cond_stepStapledWeight_self_eq`).** THE ONE-LINK CONDITIONAL AT THE FIELD ITSELF is
    the inverse of the fibre mean of `1 / κ_ℓ(·, V ℓ)`. -/
theorem cond_stepStapledWeight_self_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)]
    [∀ μ, NeZero (Nc μ)] {s : G → ℝ} (hs : Continuous s) (a : ℝ)
    {ω : (Link4D Nf → G) → ℝ} (hω : Continuous ω) (hωpos : ∀ U, 0 < ω U)
    (V : Link4D Nc → G) (ℓ : Link4D Nc) :
    Aperanton.Measure.cond (probHaar G) (stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω) ℓ V
        (V ℓ) =
      (stepFibreMean G s a ω V (fun U ↦ (stapledLinkKer G s a U ℓ (V ℓ))⁻¹))⁻¹ := by
  have hW : 0 < stepStapledWeight G (Nf := Nf) (Nc := Nc) s a ω V :=
    stepStapledWeight_pos G hs a hω hωpos V
  unfold Aperanton.Measure.cond
  rw [Function.update_eq_self, zsite_stepStapledWeight_eq G hs a hω hωpos V ℓ,
    div_mul_eq_div_div, div_self hW.ne', one_div]

/-! ## Section 2 (`SCF2`). The one-link term of the ladder through the fibre -/

/-- **`SCF2` (`oneLinkTerm_succ_eq_neg_sum_log_fibreMean`).** The one-link term of the ladder of
    depth `r + 1` at a reference field `V₀` is minus the sum over the coarse links of the
    logarithm of the fibre mean, under the law of the level `1` given `V₀`, of `1 / κ_ℓ`. -/
theorem oneLinkTerm_succ_eq_neg_sum_log_fibreMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (V₀ : Link4D Nc → G) :
    oneLinkTerm G s aSeq β₀ Nc (r + 1) V₀ =
      -∑ ℓ : Link4D Nc,
        Real.log (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V₀
          (fun U ↦ (stapledLinkKer G s (aSeq 0) U ℓ (V₀ ℓ))⁻¹)) := by
  unfold oneLinkTerm
  rw [iterStapledBoltzmann4D_succ_eq_stepStapledWeight G s aSeq β₀ Nc r,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [cond_stepStapledWeight_self_eq G hs (aSeq 0)
      (continuous_ladderUpperWeight G hs aSeq β₀ Nc r)
      (fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U) V₀ ℓ, Real.log_inv]

/-! ## Section 3 (`SCF3`). From the fibre covariance of the kernel ratios -/

/-- **`SCF3` (`KernelRatioCovBound`).** A bound `ε ℓ ℓ'` of the fibre covariance of the kernel
    ratios of the bottom rung of the ladder of depth `r + 1`:
    `E_V[r r'] - E_V[r] E_V[r'] ≤ ε ℓ ℓ'` at every coarsest field, every pair of distinct coarse
    links and every pair of values. -/
def KernelRatioCovBound (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) (ε : Link4D Nc → Link4D Nc → ℝ) : Prop :=
  ∀ ℓ ℓ' : Link4D Nc, ℓ ≠ ℓ' → ∀ (V : Link4D Nc → G) (g h : G),
    stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
        (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U *
          linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) -
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) ≤ ε ℓ ℓ'

/-- **`SCF3` (`kernelRatioMeanBound_of_covBound`).** FROM the covariance bound, for `|s| ≤ b` and
    `0 ≤ ε`: root 1044's bound of the fibre means with `ρ = 1 + exp (4 |aSeq 0| b) ε`. -/
theorem kernelRatioMeanBound_of_covBound (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) {b : ℝ}
    (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β₀ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) {ε : Link4D Nc → Link4D Nc → ℝ} (hε : ∀ ℓ ℓ', 0 ≤ ε ℓ ℓ')
    (hcov : KernelRatioCovBound G s aSeq β₀ Nc r ε) :
    KernelRatioMeanBound G s aSeq β₀ Nc r
      (fun ℓ ℓ' ↦ 1 + Real.exp (4 * (|aSeq 0| * b)) * ε ℓ ℓ') := by
  intro ℓ ℓ' hne V g h
  have hω := continuous_ladderUpperWeight G hs aSeq β₀ Nc r
  have hωpos : ∀ U, 0 < ladderUpperWeight G s aSeq β₀ Nc r U :=
    fun U ↦ ladderUpperWeight_pos G hs aSeq β₀ Nc r U
  have h1 := stepFibreMean_ge_of_ge G hs (aSeq 0) hω hωpos V
    (continuous_linkKerRatio G hs (aSeq 0) ℓ (V ℓ) g)
    (fun U ↦ linkKerRatio_ge G hs hb (aSeq 0) ℓ (V ℓ) g U)
  have h2 := stepFibreMean_ge_of_ge G hs (aSeq 0) hω hωpos V
    (continuous_linkKerRatio G hs (aSeq 0) ℓ' (V ℓ') h)
    (fun U ↦ linkKerRatio_ge G hs hb (aSeq 0) ℓ' (V ℓ') h U)
  have hc := hcov ℓ ℓ' hne V g h
  have he : 0 < Real.exp (-(2 * (|aSeq 0| * b))) := Real.exp_pos _
  have hprod : Real.exp (-(2 * (|aSeq 0| * b))) * Real.exp (-(2 * (|aSeq 0| * b))) ≤
      stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U) :=
    mul_le_mul h1 h2 he.le (he.le.trans h1)
  have hexp : Real.exp (4 * (|aSeq 0| * b)) *
      (Real.exp (-(2 * (|aSeq 0| * b))) * Real.exp (-(2 * (|aSeq 0| * b)))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : 4 * (|aSeq 0| * b) + (-(2 * (|aSeq 0| * b)) + -(2 * (|aSeq 0| * b))) = 0 := by
      ring
    rw [h0, Real.exp_zero]
  have h1le : 1 ≤ Real.exp (4 * (|aSeq 0| * b)) *
      (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ (V ℓ) g U) *
        stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ Nc r) V
          (fun U ↦ linkKerRatio G s (aSeq 0) ℓ' (V ℓ') h U)) := by
    rw [← hexp]
    exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
  have hεm := mul_le_mul_of_nonneg_left h1le (hε ℓ ℓ')
  nlinarith [hc, hεm]

/-- **`SCF3` (`sum_log_one_add_mul_le`).** The total of `log (1 + c ε)` over the ordered pairs of
    distinct links is at most `c` times the total of `ε`, for `0 ≤ c` and `0 ≤ ε`. -/
theorem sum_log_one_add_mul_le {S : Type*} [Fintype S] [DecidableEq S] (c : ℝ) (hc : 0 ≤ c)
    (ε : S → S → ℝ) (hε : ∀ s t, 0 ≤ ε s t) :
    ∑ s : S, ∑ t ∈ Finset.univ.erase s, Real.log (1 + c * ε s t) ≤
      c * ∑ s : S, ∑ t ∈ Finset.univ.erase s, ε s t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hpos : 0 < 1 + c * ε s t := by
    have := mul_nonneg hc (hε s t)
    linarith
  have h := Real.log_le_sub_one_of_pos hpos
  linarith

/-! ## Section 4 (`SCF4`). The crossing statement in the gate's quantities -/

/-- **`SCF4` (`conditionedFibreDefect`).** THE DEFECT OF THE CONDITIONED FIBRE AT TWO REFERENCE
    FIELDS: twice the logarithm of the half box's ladder weight at `V_h` minus the logarithm of
    the full box's at `V_f`, plus twice the sum over the coarse links of the half box of the
    logarithm of the fibre mean of `1 / κ_ℓ` at `V_h`, minus the same sum of the full box at
    `V_f`. Every term is the ladder's weight at a reference field or a local mean under the law
    of the level `1` given the reference field. -/
def conditionedFibreDefect (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) : ℝ :=
  seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f +
    2 * ∑ ℓ : Link4D (boxHalf4D L_c),
      Real.log (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxHalf4D L_c) r)
        V_h (fun U ↦ (stapledLinkKer G s (aSeq 0) U ℓ (V_h ℓ))⁻¹)) -
    ∑ ℓ : Link4D (boxFull4D L_c),
      Real.log (stepFibreMean G s (aSeq 0) (ladderUpperWeight G s aSeq β₀ (boxFull4D L_c) r)
        V_f (fun U ↦ (stapledLinkKer G s (aSeq 0) U ℓ (V_f ℓ))⁻¹))

/-- **`SCF4` (`conditionedFibreDefect_eq`).** It is root 1045's conditioned expression
    `seamDefect - 2 oneLinkTerm_half + oneLinkTerm_full`. -/
theorem conditionedFibreDefect_eq (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ)
    (β₀ : ℝ) (L_c : ℕ) [NeZero L_c] (r : ℕ) (V_h : Link4D (boxHalf4D L_c) → G)
    (V_f : Link4D (boxFull4D L_c) → G) :
    conditionedFibreDefect G s aSeq β₀ L_c r V_h V_f =
      seamDefect G s aSeq β₀ L_c (r + 1) V_h V_f -
        2 * oneLinkTerm G s aSeq β₀ (boxHalf4D L_c) (r + 1) V_h +
        oneLinkTerm G s aSeq β₀ (boxFull4D L_c) (r + 1) V_f := by
  rw [oneLinkTerm_succ_eq_neg_sum_log_fibreMean G hs aSeq β₀ (boxHalf4D L_c) r V_h,
    oneLinkTerm_succ_eq_neg_sum_log_fibreMean G hs aSeq β₀ (boxFull4D L_c) r V_f]
  unfold conditionedFibreDefect
  ring

/-- **`SCF4` (`abs_swapDefect4D_sub_conditionedFibreDefect_le`).** THE SWAP DEFECT IS THE DEFECT OF
    THE CONDITIONED FIBRE UP TO THE TOTAL COVARIANCE OF THE KERNEL RATIOS: for `|s| ≤ b`,
    `0 ≤ β₀`, FROM the covariance bounds on the two boxes,
    `|swapDefect4D (2 ^ (r + 1) * L_c) - conditionedFibreDefect| ≤
      exp (4 |aSeq 0| b) (2 Σ ε_half + Σ ε_full)`. -/
theorem abs_swapDefect4D_sub_conditionedFibreDefect_le (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {s : G → ℝ}
    (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {εh : Link4D (boxHalf4D L_c) → Link4D (boxHalf4D L_c) → ℝ} (hεh : ∀ ℓ ℓ', 0 ≤ εh ℓ ℓ')
    (hcovh : KernelRatioCovBound G s aSeq β₀ (boxHalf4D L_c) r εh)
    {εf : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hεf : ∀ ℓ ℓ', 0 ≤ εf ℓ ℓ')
    (hcovf : KernelRatioCovBound G s aSeq β₀ (boxFull4D L_c) r εf)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) :
    |swapDefect4D G s β₀ (2 ^ (r + 1) * L_c) -
        conditionedFibreDefect G s aSeq β₀ L_c r V_h V_f| ≤
      Real.exp (4 * (|aSeq 0| * b)) *
        (2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εh ℓ ℓ') +
          ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εf ℓ ℓ') := by
  have hc : 0 ≤ Real.exp (4 * (|aSeq 0| * b)) := (Real.exp_pos _).le
  have hρh : ∀ ℓ ℓ' : Link4D (boxHalf4D L_c),
      1 ≤ 1 + Real.exp (4 * (|aSeq 0| * b)) * εh ℓ ℓ' :=
    fun ℓ ℓ' ↦ by linarith [mul_nonneg hc (hεh ℓ ℓ')]
  have hρf : ∀ ℓ ℓ' : Link4D (boxFull4D L_c),
      1 ≤ 1 + Real.exp (4 * (|aSeq 0| * b)) * εf ℓ ℓ' :=
    fun ℓ ℓ' ↦ by linarith [mul_nonneg hc (hεf ℓ ℓ')]
  have h := abs_swapDefect4D_sub_conditioned_le G hs aSeq hβ₀ L_c r hρh
    (kernelRatioMeanBound_of_covBound G hs hb aSeq β₀ (boxHalf4D L_c) r hεh hcovh) hρf
    (kernelRatioMeanBound_of_covBound G hs hb aSeq β₀ (boxFull4D L_c) r hεf hcovf) V_h V_f
  have hh := sum_log_one_add_mul_le (Real.exp (4 * (|aSeq 0| * b))) hc εh hεh
  have hf := sum_log_one_add_mul_le (Real.exp (4 * (|aSeq 0| * b))) hc εf hεf
  rw [conditionedFibreDefect_eq G hs aSeq β₀ L_c r V_h V_f]
  refine h.trans ?_
  have he : Real.exp (4 * (|aSeq 0| * b)) *
        (2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εh ℓ ℓ') +
          ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εf ℓ ℓ') =
      2 * (Real.exp (4 * (|aSeq 0| * b)) *
          ∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εh ℓ ℓ') +
        Real.exp (4 * (|aSeq 0| * b)) *
          ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εf ℓ ℓ' := by ring
  rw [he]
  linarith

/-- **`SCF4` (`le_lastColdOf_of_conditionedFibreDefect_le`).** THE CROSSING STATEMENT OF STAGE 2:
    FROM the covariance bounds of the kernel ratios on the two boxes, a bound `p` of the defect
    of the conditioned fibre at one coupling `β₀ ≥ 0` and
    `p + exp (4 |aSeq 0| b) (2 Σ ε_half + Σ ε_full) ≤ 1 / 80`: the last cold coupling of the side
    `2 ^ (r + 1) * L_c` is at least `β₀`. -/
theorem le_lastColdOf_of_conditionedFibreDefect_le {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G) {bs : ℝ}
    (hb : ∀ g, |L.carrier.wilsonPlaq g| ≤ bs) (aSeq : ℕ → ℝ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (L_c : ℕ) [NeZero L_c] (r : ℕ)
    {εh : Link4D (boxHalf4D L_c) → Link4D (boxHalf4D L_c) → ℝ} (hεh : ∀ ℓ ℓ', 0 ≤ εh ℓ ℓ')
    (hcovh : KernelRatioCovBound G L.carrier.wilsonPlaq aSeq β₀ (boxHalf4D L_c) r εh)
    {εf : Link4D (boxFull4D L_c) → Link4D (boxFull4D L_c) → ℝ} (hεf : ∀ ℓ ℓ', 0 ≤ εf ℓ ℓ')
    (hcovf : KernelRatioCovBound G L.carrier.wilsonPlaq aSeq β₀ (boxFull4D L_c) r εf)
    (V_h : Link4D (boxHalf4D L_c) → G) (V_f : Link4D (boxFull4D L_c) → G) {p : ℝ}
    (hp : conditionedFibreDefect G L.carrier.wilsonPlaq aSeq β₀ L_c r V_h V_f ≤ p)
    (hsmall : p + Real.exp (4 * (|aSeq 0| * bs)) *
        (2 * (∑ ℓ : Link4D (boxHalf4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εh ℓ ℓ') +
          ∑ ℓ : Link4D (boxFull4D L_c), ∑ ℓ' ∈ Finset.univ.erase ℓ, εf ℓ ℓ') ≤ 1 / 80) :
    β₀ ≤ lastColdOf G L (2 ^ (r + 1) * L_c) := by
  have hN : 0 < 2 ^ (r + 1) * L_c :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero (NeZero.ne L_c))
  have h := (abs_le.mp (abs_swapDefect4D_sub_conditionedFibreDefect_le G
    L.carrier.continuous_wilsonPlaq hb aSeq hβ₀ L_c r hεh hcovh hεf hcovf V_h V_f)).2
  exact le_lastColdOf G L hN (by linarith)

end

end Aperanton.SwapDefectFromTheConditionedFibreAtTheReferenceField4D
