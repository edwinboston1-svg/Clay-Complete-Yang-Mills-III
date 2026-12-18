/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.CompactSimpleGaugeData4D

/-!
# The integral of `exp (-R)` under an involution that keeps the measure: the even part, the
# logarithm of the hyperbolic cosine of the odd part, and the bound to the fourth power

Namespace `Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D`.

## What it proves
* `involutionEvenPart`, `involutionOddPart`, `involutionEvenOdd_symm_and_add`. For a map `ι`
  with `ι (ι x) = x` and a real function `R`: `R_e x = (R x + R (ι x)) / 2` and
  `R_o x = (R x - R (ι x)) / 2` satisfy `R_e (ι x) = R_e x`, `R_o (ι x) = -R_o x`,
  `R_e x + R_o x = R x` and `R_e x - R_o x = R (ι x)`.
* `evenOdd_logCosh_symmetrization`. If `ι` keeps the measure `μ` and `exp (-R)` is integrable,
  then `∫ exp (-R) ∂μ = ∫ exp (-R_e + log (cosh R_o)) ∂μ`.
* `evenOdd_logCosh_jensen_le`. For a probability measure `μ` kept by `ι`, with `exp (-R)`, `R_e`
  and `log (cosh R_o)` integrable: `0 < ∫ exp (-R) ∂μ` and
  `-log (∫ exp (-R) ∂μ) ≤ ∫ R_e ∂μ - ∫ log (cosh R_o) ∂μ ≤ ∫ R_e ∂μ`.
* `real_log_cosh_nonneg_and_le_half_sq`, `real_log_cosh_ge_half_sq_sub_twelfth_pow4`. For every
  real `t`: `0 ≤ log (cosh t) ≤ t ^ 2 / 2`, with `log (cosh t) = 0` exactly at `t = 0`;
  `t ^ 2 / 2 - t ^ 4 / 12 ≤ log (cosh t)` and `|t| - log 2 ≤ log (cosh t)`.
* `evenOdd_logCosh_twoLoop_cumulant_bound`. For a probability measure `μ` kept by `ι`, with
  `exp (-R)` and `R_e` integrable, `R_o` measurable and `R_o ^ 2`, `R_o ^ 4` integrable:
  `log (cosh R_o)` is integrable, `0 < ∫ exp (-R) ∂μ`, and
  `-log (∫ exp (-R) ∂μ) ≤ ∫ R_e ∂μ - (1 / 2) ∫ R_o ^ 2 ∂μ + (1 / 12) ∫ R_o ^ 4 ∂μ`.
* `evenOdd_logCosh_twoLoop_beta_expansion`. For `β > 0` and
  `R = (1 / √β) C₃ + (1 / β) C₄ + R_hi` with `C₃ (ι x) = -C₃ x`, `C₄ (ι x) = C₄ x`,
  `R_hi (ι x) = R_hi x`, with `exp (-R)`, `C₄`, `R_hi`, `C₃ ^ 2`, `C₃ ^ 4` integrable and `C₃`
  measurable: `0 < ∫ exp (-R) ∂μ` and
  `-log (∫ exp (-R) ∂μ) ≤ (1 / β) (∫ C₄ ∂μ - (1 / 2) ∫ C₃ ^ 2 ∂μ) + (1 / (12 β ^ 2)) ∫ C₃ ^ 4 ∂μ
  + ∫ R_hi ∂μ`.
* `gaussianDomainZ`, `gaussianDomainMeasure`,
  `isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure`. `gaussianDomainZ H S` is the
  integral of `exp (-(1 / 2) vᵀ H v)` over a set `S` of vectors, and `gaussianDomainMeasure H S`
  the measure on `S` of density `(gaussianDomainZ H S)⁻¹ exp (-(1 / 2) vᵀ H v)`. For a
  symmetric real matrix `H` with `c ‖v‖² ≤ vᵀ H v`, `c > 0`, and a measurable `S` with
  `-v ∈ S` for every `v ∈ S` and `0 < gaussianDomainZ H S`: the measure is a probability
  measure kept by `v ↦ -v`; `0 < gaussianDomainZ H Set.univ`; and
  `0 < gaussianDomainZ H (SmallCube I r)` for every `r > 0`.
* `gaussian_oneLoop_and_nonGaussian_effAction_upper_bound`. For two symmetric real matrices
  `H₀`, `H₁` with positive lower bounds of their forms, a measurable `S` with `-v ∈ S` for
  every `v ∈ S` and `0 < gaussianDomainZ H₁ S`, and a function `R` with
  `exp (-(1 / 2) φᵀ H₁ φ - R φ)` integrable on `S` and `R_e`, `log (cosh R_o)` (for `φ ↦ -φ`)
  integrable for `γ = gaussianDomainMeasure H₁ S`:
  `-log (multidimGaussZ H₁ / multidimGaussZ H₀) = (1 / 2) (log det H₁ - log det H₀)`,
  `0 < ∫ φ in S, exp (-(1 / 2) φᵀ H₁ φ - R φ)`, and
  `-log ((∫ φ in S, exp (-(1 / 2) φᵀ H₁ φ - R φ)) / multidimGaussZ H₀)` is at most
  `(1 / 2) (log det H₁ - log det H₀) - log (gaussianDomainZ H₁ S / multidimGaussZ H₁)
  + ∫ R_e ∂γ - ∫ log (cosh R_o) ∂γ`.
* `linkInv4D`, `measurePreserving_linkInv4D`. `linkInv4D U e = (U e)⁻¹`. For a compact Hausdorff
  second countable group and a torus `N`: `linkInv4D (linkInv4D U) = U`, and `linkInv4D` keeps
  the product Haar measure `linkHaar4D G N`.
* `all_sun_haar_evenOdd_logCosh_jensen_weld`. For `SUNGroup n`, `2 ≤ n`, a torus `N`, `β > 0`
  and continuous `C₃`, `C₄`, `R_hi` on the fields with `C₃ (linkInv4D U) = -C₃ U`,
  `C₄ (linkInv4D U) = C₄ U`, `R_hi (linkInv4D U) = R_hi U`, and
  `R = (1 / √β) C₃ + (1 / β) C₄ + R_hi`: the constant `c_R` of `sunFaithfulGaugeCarrier n hn`
  is positive, `0 < ∫ exp (-R)` for the product Haar measure, and `-log (∫ exp (-R))` is at
  most `∫ R_e - ∫ log (cosh R_o)` and at most
  `(1 / β) (∫ C₄ - (1 / 2) ∫ C₃ ^ 2) + (1 / (12 β ^ 2)) ∫ C₃ ^ 4 + ∫ R_hi`.

## From which hypotheses
No statement takes a hypothesis beyond the ones it names. The Gaussian statements rest on root
542 (`IntraBlockFibreWeld4D`: `multidimGaussZ`, `gaussian_multidim_integral_eq_det`), on root
405 (`quadFormMat`) and on root 547 (`IntraBlockHessianDecay4D`: `SmallCube`).

## Origin
A text of the working directory of 2026-11-24, folder
`STDLIB/build/aperanton/unb_builder_work/eolj`. It is repaired at nine proof steps and in its
list of opened namespaces, and one statement carries a linter option; every statement is as
found, and this header is set to the statements.
-/

set_option autoImplicit false

namespace Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.DressedBlockedTheory4D Aperanton.BalabanMultiscaleDescent4D
open Aperanton.IntraBlockHessianDecay4D

noncomputable section

/-! ## Section 1 (`EOLJ1`): Abstract `THEOREM EVEN-ODD-LOGCOSH-JENSEN` -/

/-- Even part `(R x + R (ι x)) / 2` of `R : E → ℝ` with respect to an involution `ι : E → E`. -/
def involutionEvenPart {E : Type*} (ι : E → E) (R : E → ℝ) (x : E) : ℝ :=
  (R x + R (ι x)) / 2

/-- Odd part `(R x - R (ι x)) / 2` of `R : E → ℝ` with respect to an involution `ι : E → E`. -/
def involutionOddPart {E : Type*} (ι : E → E) (R : E → ℝ) (x : E) : ℝ :=
  (R x - R (ι x)) / 2

/-- **`EOLJ1a` (`involutionEvenOdd_symm_and_add`):**
    Basic parity and reconstruction identities for `involutionEvenPart` and `involutionOddPart`
    under any involution `ι (ι x) = x`. -/
theorem involutionEvenOdd_symm_and_add {E : Type*} (ι : E → E) (hι : ∀ x : E, ι (ι x) = x)
    (R : E → ℝ) (x : E) :
    involutionEvenPart ι R (ι x) = involutionEvenPart ι R x ∧
    involutionOddPart ι R (ι x) = -involutionOddPart ι R x ∧
    involutionEvenPart ι R x + involutionOddPart ι R x = R x ∧
    involutionEvenPart ι R x - involutionOddPart ι R x = R (ι x) := by
  unfold involutionEvenPart involutionOddPart
  rw [hι x]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma exp_half_sum_eq_exp_neg_even_add_log_cosh {E : Type*} (ι : E → E) (R : E → ℝ)
    (x : E) :
    (1 / 2 : ℝ) * (Real.exp (-R x) + Real.exp (-R (ι x))) =
      Real.exp (-involutionEvenPart ι R x +
        Real.log (Real.cosh (involutionOddPart ι R x))) := by
  rw [Real.exp_add, Real.exp_log (Real.cosh_pos _), Real.cosh_eq]
  have h1 : Real.exp (-R x) =
      Real.exp (-involutionEvenPart ι R x) * Real.exp (-involutionOddPart ι R x) := by
    rw [← Real.exp_add]
    congr 1
    unfold involutionEvenPart involutionOddPart
    ring
  have h2 : Real.exp (-R (ι x)) =
      Real.exp (-involutionEvenPart ι R x) * Real.exp (involutionOddPart ι R x) := by
    rw [← Real.exp_add]
    congr 1
    unfold involutionEvenPart involutionOddPart
    ring
  rw [h1, h2]
  ring

/-- **`EOLJ1b` (`evenOdd_logCosh_symmetrization`):**
    Exact all-orders involution symmetrization identity: for any measure-preserving involution
    `ι` on `(E, μ)` and any `R` with `exp (-R)` integrable,
      `∫ x, exp (-R x) ∂μ = ∫ x, exp (-R_even x + log (cosh (R_odd x))) ∂μ`. -/
theorem evenOdd_logCosh_symmetrization {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {ι : E → E} (hmp : MeasurePreserving ι μ μ) (hι : ∀ x : E, ι (ι x) = x)
    {R : E → ℝ} (hexp : Integrable (fun x : E ↦ Real.exp (-R x)) μ) :
    (∫ x : E, Real.exp (-R x) ∂μ) =
      ∫ x : E, Real.exp (-involutionEvenPart ι R x +
        Real.log (Real.cosh (involutionOddPart ι R x))) ∂μ := by
  let eι : E ≃ᵐ E := {
    toEquiv := ⟨ι, ι, hι, hι⟩
    measurable_toFun := hmp.measurable
    measurable_invFun := hmp.measurable
  }
  have hmp_e : MeasurePreserving eι μ μ := hmp
  have hcomp : (∫ x : E, Real.exp (-R (ι x)) ∂μ) = ∫ x : E, Real.exp (-R x) ∂μ :=
    MeasurePreserving.integral_comp' (f := eι) hmp_e (fun x : E ↦ Real.exp (-R x))
  have hexp_ι : Integrable (fun x : E ↦ Real.exp (-R (ι x))) μ :=
    hmp.integrable_comp_of_integrable hexp
  calc (∫ x : E, Real.exp (-R x) ∂μ)
      = (1 / 2 : ℝ) * ((∫ x : E, Real.exp (-R x) ∂μ) +
          (∫ x : E, Real.exp (-R (ι x)) ∂μ)) := by
          rw [hcomp]
          ring
    _ = ∫ x : E, (1 / 2 : ℝ) * (Real.exp (-R x) + Real.exp (-R (ι x))) ∂μ := by
          rw [← integral_add hexp hexp_ι, ← integral_const_mul]
    _ = ∫ x : E, Real.exp (-involutionEvenPart ι R x +
          Real.log (Real.cosh (involutionOddPart ι R x))) ∂μ :=
          integral_congr_ae (Eventually.of_forall (exp_half_sum_eq_exp_neg_even_add_log_cosh ι R))

/-- **`EOLJ1c` (`evenOdd_logCosh_jensen_le` — `THEOREM EVEN-ODD-LOGCOSH-JENSEN`):**
    On any probability space `(E, μ)` with a measure-preserving involution `ι : E → E`,
    symmetrizing `exp(-R)` before applying Jensen's inequality for `exp` proves strict
    positivity `0 < ∫ exp(-R) ∂μ` and the exact all-orders effective-action upper bound
      `-log (∫ exp(-R) ∂μ) ≤ ∫ R_even ∂μ - ∫ log (cosh (R_odd)) ∂μ ≤ ∫ R_even ∂μ`. -/
theorem evenOdd_logCosh_jensen_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {ι : E → E} (hmp : MeasurePreserving ι μ μ)
    (hι : ∀ x : E, ι (ι x) = x) {R : E → ℝ}
    (hexp : Integrable (fun x : E ↦ Real.exp (-R x)) μ)
    (hRe : Integrable (involutionEvenPart ι R) μ)
    (hLc : Integrable (fun x : E ↦ Real.log (Real.cosh (involutionOddPart ι R x))) μ) :
    0 < (∫ x : E, Real.exp (-R x) ∂μ) ∧
    -Real.log (∫ x : E, Real.exp (-R x) ∂μ) ≤
      (∫ x : E, involutionEvenPart ι R x ∂μ) -
        (∫ x : E, Real.log (Real.cosh (involutionOddPart ι R x)) ∂μ) ∧
    (∫ x : E, involutionEvenPart ι R x ∂μ) -
        (∫ x : E, Real.log (Real.cosh (involutionOddPart ι R x)) ∂μ) ≤
      ∫ x : E, involutionEvenPart ι R x ∂μ := by
  let g : E → ℝ := fun x ↦
    -involutionEvenPart ι R x + Real.log (Real.cosh (involutionOddPart ι R x))
  have hg : Integrable g μ := hRe.neg.add hLc
  have hexp_ι : Integrable (fun x : E ↦ Real.exp (-R (ι x))) μ :=
    hmp.integrable_comp_of_integrable hexp
  have hexp_g : Integrable (fun x : E ↦ Real.exp (g x)) μ :=
    ((hexp.add hexp_ι).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall (exp_half_sum_eq_exp_neg_even_add_log_cosh ι R))
  set m : ℝ := ∫ x : E, g x ∂μ
  have hlin_int : Integrable (fun x : E ↦ g x - m + 1) μ :=
    (hg.sub (integrable_const m)).add (integrable_const (1 : ℝ))
  have hshift_int : Integrable (fun x : E ↦ Real.exp (-m) * Real.exp (g x)) μ :=
    hexp_g.const_mul (Real.exp (-m))
  have hpt : ∀ x : E, g x - m + 1 ≤ Real.exp (-m) * Real.exp (g x) := fun x ↦ by
    have h := Real.add_one_le_exp (g x - m)
    have heq : Real.exp (g x - m) = Real.exp (-m) * Real.exp (g x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hmono := integral_mono hlin_int hshift_int hpt
  have hlhs : (∫ x : E, (g x - m + 1) ∂μ) = 1 := by
    have h1 : (∫ x : E, (g x - m + 1) ∂μ) =
        (∫ x : E, (g x - m) ∂μ) + ∫ _x : E, (1 : ℝ) ∂μ :=
      integral_add (f := fun x ↦ g x - m) (g := fun _ ↦ (1 : ℝ))
        (hg.sub (integrable_const m)) (integrable_const (1 : ℝ))
    have h2 : (∫ x : E, (g x - m) ∂μ) = (∫ x : E, g x ∂μ) - ∫ _x : E, m ∂μ :=
      integral_sub (f := g) (g := fun _ ↦ m) hg (integrable_const m)
    rw [h1, h2, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    linarith
  rw [hlhs, integral_const_mul] at hmono
  have hexp_le_g : Real.exp m ≤ ∫ x : E, Real.exp (g x) ∂μ := by
    have hmul := mul_le_mul_of_nonneg_left hmono (Real.exp_pos m).le
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hsymm := evenOdd_logCosh_symmetrization hmp hι hexp
  have hexp_le : Real.exp m ≤ ∫ x : E, Real.exp (-R x) ∂μ := hsymm.symm ▸ hexp_le_g
  have hpos : 0 < ∫ x : E, Real.exp (-R x) ∂μ := lt_of_lt_of_le (Real.exp_pos m) hexp_le
  have hlog_le : m ≤ Real.log (∫ x : E, Real.exp (-R x) ∂μ) := by
    have h := Real.log_le_log (Real.exp_pos m) hexp_le
    rwa [Real.log_exp] at h
  have hm_eq : m = -(∫ x : E, involutionEvenPart ι R x ∂μ) +
      (∫ x : E, Real.log (Real.cosh (involutionOddPart ι R x)) ∂μ) := by
    change (∫ x : E, (-involutionEvenPart ι R x +
      Real.log (Real.cosh (involutionOddPart ι R x))) ∂μ) = _
    exact (integral_add (f := fun x ↦ -involutionEvenPart ι R x)
      (g := fun x ↦ Real.log (Real.cosh (involutionOddPart ι R x))) hRe.neg hLc).trans
      (by rw [integral_neg])
  have hlc_nn : 0 ≤ ∫ x : E, Real.log (Real.cosh (involutionOddPart ι R x)) ∂μ :=
    integral_nonneg fun x ↦ Real.log_nonneg (Real.one_le_cosh _)
  exact ⟨hpos, by linarith, by linarith⟩

/-! ## Section 2 (`EOLJ2`): Global `log cosh` Bounds & Exact 2-Loop Cumulant Recovery -/

private lemma sinh_nonneg_of_nonneg_eolj {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_le_mul_cosh_of_nonneg_eolj {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let k : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hdk : ∀ s : ℝ, HasDerivAt k (s * Real.sinh s) s := fun s ↦ by
    have h1 := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
    have h2 := Real.hasDerivAt_sinh s
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := k) (f' := fun s ↦ s * Real.sinh s) (a := 0) (b := t)
    (fun s _ ↦ hdk s) (Continuous.intervalIntegrable (by continuity) 0 t)
  have hk0 : k 0 = 0 := by simp [k]
  have hmono := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (Continuous.intervalIntegrable (by continuity) 0 t)
    (fun s hs ↦ mul_nonneg hs.1 (sinh_nonneg_of_nonneg_eolj hs.1))
  rw [intervalIntegral.integral_const, smul_zero] at hmono
  dsimp [k] at hftc hk0
  linarith

private lemma cosh_le_exp_half_sq_of_nonneg_eolj {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun s ↦ Real.cosh s * Real.exp (-(s ^ 2 / 2))
  have hdg : ∀ s : ℝ,
      HasDerivAt g ((Real.sinh s - s * Real.cosh s) * Real.exp (-(s ^ 2 / 2))) s := fun s ↦ by
    have hq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-s) s :=
      (((hasDerivAt_pow 2 s).div_const 2).neg).congr_deriv (by ring)
    exact ((Real.hasDerivAt_cosh s).mul hq.exp).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := fun s ↦ (Real.sinh s - s * Real.cosh s) * Real.exp (-(s ^ 2 / 2)))
    (a := 0) (b := u) (fun s _ ↦ hdg s) (Continuous.intervalIntegrable (by continuity) 0 u)
  have hg0 : g 0 = 1 := by simp [g]
  have hmono : (∫ s in (0 : ℝ)..u,
      (Real.sinh s - s * Real.cosh s) * Real.exp (-(s ^ 2 / 2))) ≤
      ∫ _s in (0 : ℝ)..u, (0 : ℝ) := intervalIntegral.integral_mono_on hu
    (Continuous.intervalIntegrable (by continuity) 0 u)
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sinh_le_mul_cosh_of_nonneg_eolj hs.1)) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const, smul_zero] at hmono
  have hgu : g u ≤ 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hgu (Real.exp_pos (u ^ 2 / 2)).le
  dsimp [g] at hmul
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul

/-- **`EOLJ2a` (`real_log_cosh_nonneg_and_le_half_sq`):**
    Global sharp upper bound and zero-locus characterization: for every `t : ℝ`,
      `0 ≤ Real.log (Real.cosh t) ≤ t ^ 2 / 2` and `Real.log (Real.cosh t) = 0 ↔ t = 0`. -/
theorem real_log_cosh_nonneg_and_le_half_sq (t : ℝ) :
    0 ≤ Real.log (Real.cosh t) ∧
    Real.log (Real.cosh t) ≤ t ^ 2 / 2 ∧
    (Real.log (Real.cosh t) = 0 ↔ t = 0) := by
  have hnn : 0 ≤ Real.log (Real.cosh t) := Real.log_nonneg (Real.one_le_cosh t)
  have hcosh_le : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    rcases le_total 0 t with ht | ht
    · exact cosh_le_exp_half_sq_of_nonneg_eolj ht
    · have h := cosh_le_exp_half_sq_of_nonneg_eolj (neg_nonneg.mpr ht)
      rwa [Real.cosh_neg, neg_sq] at h
  have hle : Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by
    have h := Real.log_le_log (Real.cosh_pos t) hcosh_le
    rwa [Real.log_exp] at h
  refine ⟨hnn, hle, ⟨fun h0 ↦ ?_, fun ht ↦ by rw [ht, Real.cosh_zero, Real.log_one]⟩⟩
  have hc1 : Real.cosh t = 1 := by
    rw [← Real.exp_log (Real.cosh_pos t), h0, Real.exp_zero]
  have hsq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 = 0 := by
    have hdiff : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 =
        2 * (Real.cosh t - 1) := by
      rw [Real.cosh_eq]
      have hpos : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      have hneg : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmid : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [sq (Real.exp (t / 2) - Real.exp (-(t / 2))), hpos, hneg, hmid]
    rw [hdiff, hc1]
    ring
  have heq_exp : Real.exp (t / 2) = Real.exp (-(t / 2)) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hhalf : t / 2 = -(t / 2) := Real.exp_injective heq_exp
  linarith

private lemma log_cosh_ge_half_sq_sub_twelfth_pow4_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t) := by
  have hd_tanh : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ ↦ Real.sinh x / Real.cosh x)
        (1 - (Real.sinh s / Real.cosh s) ^ 2) s := fun s ↦ by
    have hc := (Real.cosh_pos s).ne'
    have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
    refine h.congr_deriv ?_
    field_simp [hc]
  let p : ℝ → ℝ := fun s ↦ s ^ 3 / 3 - s + Real.sinh s / Real.cosh s
  have hdp : ∀ s : ℝ,
      HasDerivAt p (s ^ 2 - (Real.sinh s / Real.cosh s) ^ 2) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (s ^ 2) s :=
      ((hasDerivAt_pow 3 s).div_const 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    exact ((h1.sub h2).add (hd_tanh s)).congr_deriv (by ring)
  have hp_cont : Continuous (fun s : ℝ ↦ s ^ 2 - (Real.sinh s / Real.cosh s) ^ 2) :=
    (continuous_pow 2).sub
      ((Real.continuous_sinh.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne').pow 2)
  have hp_nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ p s := fun {s} hs ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := p) (f' := fun x ↦ x ^ 2 - (Real.sinh x / Real.cosh x) ^ 2) (a := 0) (b := s)
      (fun x _ ↦ hdp x) (hp_cont.intervalIntegrable 0 s)
    have hp0 : p 0 = 0 := by simp [p]
    have hmono := intervalIntegral.integral_mono_on hs
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (hp_cont.intervalIntegrable 0 s)
      (fun x hx ↦ by
        have htc_nn : 0 ≤ Real.sinh x / Real.cosh x :=
          div_nonneg (sinh_nonneg_of_nonneg_eolj hx.1) (Real.cosh_pos x).le
        have htc_le : Real.sinh x / Real.cosh x ≤ x :=
          (div_le_iff₀ (Real.cosh_pos x)).mpr (sinh_le_mul_cosh_of_nonneg_eolj hx.1)
        nlinarith)
    rw [intervalIntegral.integral_const, smul_zero] at hmono
    linarith
  let q : ℝ → ℝ := fun s ↦ Real.log (Real.cosh s) - s ^ 2 / 2 + s ^ 4 / 12
  have hdq : ∀ s : ℝ, HasDerivAt q (p s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.cosh x)) (Real.sinh s / Real.cosh s) s :=
      (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 12) (s ^ 3 / 3) s :=
      ((hasDerivAt_pow 4 s).div_const 12).congr_deriv (by ring)
    exact ((h1.sub h2).add h3).congr_deriv (by dsimp [p]; ring)
  have hpc : Continuous p :=
    ((continuous_pow 3).div_const 3 |>.sub continuous_id).add
      (Real.continuous_sinh.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne')
  have hftc_q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := q) (f' := p) (a := 0) (b := t) (fun s _ ↦ hdq s) (hpc.intervalIntegrable 0 t)
  have hq0 : q 0 = 0 := by simp [q]
  have hmono_q := intervalIntegral.integral_mono_on ht
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (hpc.intervalIntegrable 0 t)
    (fun s hs ↦ hp_nn hs.1)
  rw [intervalIntegral.integral_const, smul_zero] at hmono_q
  dsimp [q] at hftc_q hq0
  linarith

/-- **`EOLJ2b` (`real_log_cosh_ge_half_sq_sub_twelfth_pow4`):**
    Global sharp lower bounds on `Real.log (Real.cosh t)` for every `t : ℝ`:
      `t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t)` and
      `|t| - Real.log 2 ≤ Real.log (Real.cosh t)`. -/
theorem real_log_cosh_ge_half_sq_sub_twelfth_pow4 (t : ℝ) :
    t ^ 2 / 2 - t ^ 4 / 12 ≤ Real.log (Real.cosh t) ∧
    |t| - Real.log 2 ≤ Real.log (Real.cosh t) := by
  refine ⟨?_, ?_⟩
  · rcases le_total 0 t with ht | ht
    · exact log_cosh_ge_half_sq_sub_twelfth_pow4_nonneg ht
    · have h := log_cosh_ge_half_sq_sub_twelfth_pow4_nonneg (neg_nonneg.mpr ht)
      have h4 : (-t) ^ 4 = t ^ 4 := by ring
      rwa [Real.cosh_neg, neg_sq, h4] at h
  · have hc_abs : Real.cosh t = Real.cosh |t| := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, Real.cosh_neg]
    have hge : Real.exp |t| / 2 ≤ Real.cosh |t| := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-|t|)]
    have hlog := Real.log_le_log (div_pos (Real.exp_pos |t|) two_pos) hge
    rw [Real.log_div (Real.exp_pos |t|).ne' two_ne_zero, Real.log_exp] at hlog
    rwa [hc_abs]

/-- **`EOLJ2c` (`evenOdd_logCosh_twoLoop_cumulant_bound`):**
    Automatically proves integrability of `log (cosh R_odd)` from `L²` integrability of `R_odd`
    and proves the exact all-orders 2-loop cumulant effective-action upper bound
      `-log (∫ exp(-R) ∂μ) ≤ ∫ R_even ∂μ - (1 / 2) ∫ R_odd^2 ∂μ + (1 / 12) ∫ R_odd^4 ∂μ`. -/
theorem evenOdd_logCosh_twoLoop_cumulant_bound {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {ι : E → E} (hmp : MeasurePreserving ι μ μ)
    (hι : ∀ x : E, ι (ι x) = x) {R : E → ℝ}
    (hexp : Integrable (fun x : E ↦ Real.exp (-R x)) μ)
    (hRe : Integrable (involutionEvenPart ι R) μ)
    (hRo_meas : AEStronglyMeasurable (involutionOddPart ι R) μ)
    (hRo2 : Integrable (fun x : E ↦ (involutionOddPart ι R x) ^ 2) μ)
    (hRo4 : Integrable (fun x : E ↦ (involutionOddPart ι R x) ^ 4) μ) :
    Integrable (fun x : E ↦ Real.log (Real.cosh (involutionOddPart ι R x))) μ ∧
    0 < (∫ x : E, Real.exp (-R x) ∂μ) ∧
    -Real.log (∫ x : E, Real.exp (-R x) ∂μ) ≤
      (∫ x : E, involutionEvenPart ι R x ∂μ) -
        (1 / 2 : ℝ) * (∫ x : E, (involutionOddPart ι R x) ^ 2 ∂μ) +
        (1 / 12 : ℝ) * (∫ x : E, (involutionOddPart ι R x) ^ 4 ∂μ) := by
  have hcont_lc : Continuous (fun t : ℝ ↦ Real.log (Real.cosh t)) :=
    Real.continuous_cosh.log fun t ↦ (Real.cosh_pos t).ne'
  have hLc : Integrable (fun x : E ↦ Real.log (Real.cosh (involutionOddPart ι R x))) μ := by
    refine (hRo2.const_mul (1 / 2 : ℝ)).mono' (hcont_lc.comp_aestronglyMeasurable hRo_meas)
      (Eventually.of_forall fun x ↦ ?_)
    have hb := real_log_cosh_nonneg_and_le_half_sq (involutionOddPart ι R x)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    linarith [hb.2.1]
  obtain ⟨hpos, hjensen, _⟩ := evenOdd_logCosh_jensen_le hmp hι hexp hRe hLc
  have hlow_int : Integrable (fun x : E ↦
      (1 / 2 : ℝ) * (involutionOddPart ι R x) ^ 2 -
        (1 / 12 : ℝ) * (involutionOddPart ι R x) ^ 4) μ :=
    (hRo2.const_mul (1 / 2 : ℝ)).sub (hRo4.const_mul (1 / 12 : ℝ))
  have hmono := integral_mono hlow_int hLc fun x ↦ by
    linarith [(real_log_cosh_ge_half_sq_sub_twelfth_pow4 (involutionOddPart ι R x)).1]
  rw [integral_sub (hRo2.const_mul (1 / 2 : ℝ)) (hRo4.const_mul (1 / 12 : ℝ)),
    integral_const_mul, integral_const_mul] at hmono
  exact ⟨hLc, hpos, by linarith⟩

/-- **`EOLJ2d` (`evenOdd_logCosh_twoLoop_beta_expansion`):**
    For `R = β^(-1/2) C₃ + β^(-1) C₄ + R_hi` (`0 < β`, `C₃` odd, `C₄, R_hi` even under `ι`),
    recovers the exact 2-loop cumulant `(1 / β) * (∫ C₄ - (1 / 2) ∫ C₃^2)` plus the explicit
    non-perturbative `O(β⁻²)` safety term `(1 / (12 β²)) ∫ C₃⁴ + ∫ R_hi`. -/
theorem evenOdd_logCosh_twoLoop_beta_expansion {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {ι : E → E} (hmp : MeasurePreserving ι μ μ)
    (hι : ∀ x : E, ι (ι x) = x) {β : ℝ} (hβ : 0 < β)
    {C₃ C₄ R_hi : E → ℝ}
    (hC₃_odd : ∀ x : E, C₃ (ι x) = -C₃ x)
    (hC₄_even : ∀ x : E, C₄ (ι x) = C₄ x)
    (hRhi_even : ∀ x : E, R_hi (ι x) = R_hi x)
    (hexp : Integrable (fun x : E ↦
      Real.exp (-((1 / Real.sqrt β) * C₃ x + (1 / β) * C₄ x + R_hi x))) μ)
    (hC₄_int : Integrable C₄ μ) (hRhi_int : Integrable R_hi μ)
    (hC₃_meas : AEStronglyMeasurable C₃ μ)
    (hC₃_2 : Integrable (fun x : E ↦ (C₃ x) ^ 2) μ)
    (hC₃_4 : Integrable (fun x : E ↦ (C₃ x) ^ 4) μ) :
    0 < (∫ x : E, Real.exp (-((1 / Real.sqrt β) * C₃ x + (1 / β) * C₄ x + R_hi x)) ∂μ) ∧
    -Real.log (∫ x : E,
        Real.exp (-((1 / Real.sqrt β) * C₃ x + (1 / β) * C₄ x + R_hi x)) ∂μ) ≤
      (1 / β) * ((∫ x : E, C₄ x ∂μ) - (1 / 2 : ℝ) * (∫ x : E, (C₃ x) ^ 2 ∂μ)) +
        (1 / (12 * β ^ 2)) * (∫ x : E, (C₃ x) ^ 4 ∂μ) + (∫ x : E, R_hi x ∂μ) := by
  let R : E → ℝ := fun x ↦ (1 / Real.sqrt β) * C₃ x + (1 / β) * C₄ x + R_hi x
  have hRe_eq : involutionEvenPart ι R = fun x ↦ (1 / β) * C₄ x + R_hi x := by
    funext x
    unfold involutionEvenPart
    dsimp [R]
    rw [hC₃_odd x, hC₄_even x, hRhi_even x]
    ring
  have hRo_eq : involutionOddPart ι R = fun x ↦ (1 / Real.sqrt β) * C₃ x := by
    funext x
    unfold involutionOddPart
    dsimp [R]
    rw [hC₃_odd x, hC₄_even x, hRhi_even x]
    ring
  have hRe_int : Integrable (involutionEvenPart ι R) μ := by
    rw [hRe_eq]
    exact (hC₄_int.const_mul (1 / β)).add hRhi_int
  have hRo_meas : AEStronglyMeasurable (involutionOddPart ι R) μ := by
    rw [hRo_eq]
    exact hC₃_meas.const_mul (1 / Real.sqrt β)
  have hsq_rt : (1 / Real.sqrt β) ^ 2 = 1 / β := by
    rw [one_div, inv_pow, Real.sq_sqrt hβ.le, one_div]
  have hpow4_rt : (1 / Real.sqrt β) ^ 4 = 1 / β ^ 2 := by
    calc (1 / Real.sqrt β) ^ 4 = ((1 / Real.sqrt β) ^ 2) ^ 2 := by ring
      _ = (1 / β) ^ 2 := by rw [hsq_rt]
      _ = 1 / β ^ 2 := by ring
  have hRo2_eq : (fun x : E ↦ (involutionOddPart ι R x) ^ 2) =
      fun x ↦ (1 / β) * (C₃ x) ^ 2 := by
    funext x
    rw [hRo_eq]
    dsimp
    rw [mul_pow, hsq_rt]
  have hRo4_eq : (fun x : E ↦ (involutionOddPart ι R x) ^ 4) =
      fun x ↦ (1 / β ^ 2) * (C₃ x) ^ 4 := by
    funext x
    rw [hRo_eq]
    dsimp
    rw [mul_pow, hpow4_rt]
  have hRo2_int : Integrable (fun x : E ↦ (involutionOddPart ι R x) ^ 2) μ := by
    rw [hRo2_eq]
    exact hC₃_2.const_mul (1 / β)
  have hRo4_int : Integrable (fun x : E ↦ (involutionOddPart ι R x) ^ 4) μ := by
    rw [hRo4_eq]
    exact hC₃_4.const_mul (1 / β ^ 2)
  obtain ⟨_, hpos, hbound⟩ :=
    evenOdd_logCosh_twoLoop_cumulant_bound hmp hι hexp hRe_int hRo_meas hRo2_int hRo4_int
  refine ⟨hpos, ?_⟩
  rw [hRe_eq, hRo2_eq, hRo4_eq] at hbound
  rw [integral_add (hC₄_int.const_mul (1 / β)) hRhi_int, integral_const_mul, integral_const_mul,
    integral_const_mul] at hbound
  refine hbound.trans_eq ?_
  ring

/-! ## Section 3 (`EOLJ3`): Centered Multivariate Gaussian Measure & 1-Loop + Non-Gaussian Weld -/

private def negPiMeasEquiv_eolj (I : Type*) [Fintype I] : (I → ℝ) ≃ᵐ (I → ℝ) where
  toEquiv := Equiv.neg (I → ℝ)
  measurable_toFun := continuous_neg.measurable
  measurable_invFun := continuous_neg.measurable

private lemma measurePreserving_negPi_eolj (I : Type*) [Fintype I] :
    MeasurePreserving (negPiMeasEquiv_eolj I) volume volume := by
  have h := volume_preserving_pi (fun _ : I ↦ Measure.measurePreserving_neg (volume : Measure ℝ))
  have heq : (fun (v : I → ℝ) (i : I) ↦ -v i) =
      (negPiMeasEquiv_eolj I : (I → ℝ) → (I → ℝ)) := rfl
  rwa [heq] at h

private lemma quadFormMat_neg_eolj {I : Type*} [Fintype I] (H : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat H (-v) = quadFormMat H v := by
  unfold quadFormMat
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

private lemma continuous_quadFormMat_eolj {I : Type*} [Fintype I] (H : Matrix I I ℝ) :
    Continuous (fun v : I → ℝ ↦ quadFormMat H v) := by
  unfold quadFormMat
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

/-- Unnormalized centered Gaussian partition function on a measurable domain `S ⊆ (I → ℝ)`. -/
def gaussianDomainZ {I : Type*} [Fintype I] (H : Matrix I I ℝ) (S : Set (I → ℝ)) : ℝ :=
  ∫ v in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H v)

/-- Normalized centered Gaussian probability measure on `S ⊆ (I → ℝ)` with Hessian `H`. -/
def gaussianDomainMeasure {I : Type*} [Fintype I] (H : Matrix I I ℝ) (S : Set (I → ℝ)) :
    Measure (I → ℝ) :=
  (volume.restrict S).withDensity fun v ↦
    ENNReal.ofReal ((gaussianDomainZ H S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H v))

private lemma gaussianDomainZ_univ_eq_eolj {I : Type*} [Fintype I] (H : Matrix I I ℝ) :
    gaussianDomainZ H Set.univ = multidimGaussZ H := by
  unfold gaussianDomainZ multidimGaussZ
  rw [Measure.restrict_univ]

set_option linter.unusedDecidableInType false in
/-- **`EOLJ3a` (`isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure`):**
    For any real symmetric coercive Hessian `H : Matrix I I ℝ` and any measurable origin-symmetric
    domain `S ⊆ (I → ℝ)` with `0 < gaussianDomainZ H S`, proves that `gaussianDomainMeasure H S`
    is a probability measure preserved by the reflection involution `φ ↦ -φ`, together with
    unconditional positivity of `gaussianDomainZ H Set.univ` and `gaussianDomainZ H (SmallCube I r)`
    for every `r > 0`. -/
theorem isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure
    {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℝ) (hH : H.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H v)
    {S : Set (I → ℝ)} (hS_meas : MeasurableSet S)
    (hS_symm : ∀ v : I → ℝ, v ∈ S → -v ∈ S) (hZ : 0 < gaussianDomainZ H S) :
    IsProbabilityMeasure (gaussianDomainMeasure H S) ∧
    MeasurePreserving (Neg.neg : (I → ℝ) → (I → ℝ))
      (gaussianDomainMeasure H S) (gaussianDomainMeasure H S) ∧
    0 < gaussianDomainZ H Set.univ ∧
    (∀ r : ℝ, 0 < r → 0 < gaussianDomainZ H (SmallCube I r)) := by
  obtain ⟨hdet_pos, hint_w, hZ_eq⟩ := gaussian_multidim_integral_eq_det H hH hc hcoerc
  have hZ_univ_pos : 0 < gaussianDomainZ H Set.univ := by
    rw [gaussianDomainZ_univ_eq_eolj, hZ_eq]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) _)
      (Real.sqrt_pos.mpr hdet_pos)
  let dens : (I → ℝ) → ENNReal := fun v ↦
    ENNReal.ofReal ((gaussianDomainZ H S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H v))
  have hprob : IsProbabilityMeasure (gaussianDomainMeasure H S) := by
    refine ⟨?_⟩
    unfold gaussianDomainMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint_s : Integrable (fun v : I → ℝ ↦
        (gaussianDomainZ H S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H v))
        (volume.restrict S) :=
      (hint_w.integrableOn).const_mul (gaussianDomainZ H S)⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall fun v ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le)]
    rw [integral_const_mul]
    change ENNReal.ofReal ((gaussianDomainZ H S)⁻¹ * gaussianDomainZ H S) = 1
    rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  have hmp : MeasurePreserving (Neg.neg : (I → ℝ) → (I → ℝ))
      (gaussianDomainMeasure H S) (gaussianDomainMeasure H S) := by
    refine ⟨continuous_neg.measurable, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply continuous_neg.measurable hA]
    unfold gaussianDomainMeasure
    rw [withDensity_apply _ (hA.preimage continuous_neg.measurable), withDensity_apply _ hA,
      Measure.restrict_restrict (hA.preimage continuous_neg.measurable),
      Measure.restrict_restrict hA]
    have hpre_eq : (Neg.neg ⁻¹' A) ∩ S = (negPiMeasEquiv_eolj I) ⁻¹' (A ∩ S) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro ⟨hvA, hvS⟩
        exact ⟨hvA, hS_symm v hvS⟩
      · intro ⟨hvA, hvS⟩
        exact ⟨hvA, by simpa using hS_symm (-v) hvS⟩
    rw [hpre_eq, ← (measurePreserving_negPi_eolj I).setLIntegral_comp_preimage_emb
      (negPiMeasEquiv_eolj I).measurableEmbedding dens (A ∩ S)]
    refine setLIntegral_congr_fun ((hA.inter hS_meas).preimage (negPiMeasEquiv_eolj I).measurable)
      fun v _ ↦ ?_
    change ENNReal.ofReal ((gaussianDomainZ H S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H v)) =
      ENNReal.ofReal ((gaussianDomainZ H S)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat H (-v)))
    rw [quadFormMat_neg_eolj]
  have hcube_pos : ∀ r : ℝ, 0 < r → 0 < gaussianDomainZ H (SmallCube I r) := by
    intro r hr
    let M : ℝ := ∑ i : I, ∑ j : I, |H i j|
    have hM_bound : ∀ v ∈ SmallCube I r, quadFormMat H v ≤ M * r ^ 2 := by
      intro v hv
      unfold quadFormMat
      calc (∑ i : I, ∑ j : I, v i * H i j * v j)
          ≤ ∑ i : I, ∑ j : I, |H i j| * r ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : v i * H i j * v j ≤ |v i * H i j * v j| := le_abs_self _
            have h2 : |v i * H i j * v j| = |H i j| * (|v i| * |v j|) := by
              rw [abs_mul, abs_mul]
              ring
            have hvi : |v i| ≤ r := hv i
            have hvj : |v j| ≤ r := hv j
            have hprod : |v i| * |v j| ≤ r * r :=
              mul_le_mul hvi hvj (abs_nonneg _) hr.le
            calc v i * H i j * v j ≤ |H i j| * (|v i| * |v j|) := by linarith
              _ ≤ |H i j| * (r * r) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
              _ = |H i j| * r ^ 2 := by ring
        _ = M * r ^ 2 := by
            dsimp [M]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    have hcube_eq : SmallCube I r = Set.univ.pi (fun _ : I ↦ Set.Icc (-r) r) := by
      ext v
      simp only [SmallCube, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    have hvol_cube : volume (SmallCube I r) = ENNReal.ofReal ((2 * r) ^ Fintype.card I) := by
      rw [hcube_eq]
      change (Measure.pi fun _ : I ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : I ↦ Set.Icc (-r) r) = ENNReal.ofReal ((2 * r) ^ Fintype.card I)
      rw [Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        ← ENNReal.ofReal_pow (mul_nonneg two_pos.le hr.le)]
    have hfin_cube : volume (SmallCube I r) ≠ ⊤ := by
      rw [hvol_cube]
      exact ENNReal.ofReal_ne_top
    have hint_c : IntegrableOn (fun _ : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (M * r ^ 2)))
        (SmallCube I r) volume :=
      integrableOn_const hfin_cube
    have hle := setIntegral_mono_on hint_c hint_w.integrableOn
      (by
        rw [hcube_eq]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun v hv ↦ Real.exp_le_exp.mpr (by linarith [hM_bound v hv])
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_cube,
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg two_pos.le hr.le) _)] at hle
    exact lt_of_lt_of_le
      (mul_pos (pow_pos (mul_pos two_pos hr) _) (Real.exp_pos _)) hle
  exact ⟨hprob, hmp, hZ_univ_pos, hcube_pos⟩

/-- **`EOLJ3b` (`gaussian_oneLoop_and_nonGaussian_effAction_upper_bound`):**
    Combines `IntraBlockFibreWeld4D.gaussian_multidim_integral_eq_det` with
    `THEOREM EVEN-ODD-LOGCOSH-JENSEN` (`EOLJ1c`) on any measurable origin-symmetric domain
    `S ⊆ (I → ℝ)` with `0 < gaussianDomainZ H₁ S` (reducing at `S = Set.univ` to zero cutoff
    penalty since `gaussianDomainZ H₁ Set.univ / multidimGaussZ H₁ = 1`):
    1. `-Real.log (multidimGaussZ H₁ / multidimGaussZ H₀) = (1 / 2) * (log H₁.det - log H₀.det)`;
    2. `0 < ∫ φ in S, exp(-(1/2) φᵀ H₁ φ - R φ)`;
    3. `-Real.log ((∫ φ in S, exp(-(1/2) φᵀ H₁ φ - R φ)) / multidimGaussZ H₀) ≤`
       `(1 / 2) * (log H₁.det - log H₀.det) - log (Z_S(H₁) / Z(H₁)) + E_{H₁,S}[R_even] -`
       `E_{H₁,S}[log cosh R_odd]`. -/
theorem gaussian_oneLoop_and_nonGaussian_effAction_upper_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ H₁ : Matrix I I ℝ) (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hcoerc₀ : ∀ v : I → ℝ, c₀ * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H₀ v)
    (hcoerc₁ : ∀ v : I → ℝ, c₁ * (∑ i : I, (v i) ^ 2) ≤ quadFormMat H₁ v)
    {S : Set (I → ℝ)} (hS_meas : MeasurableSet S)
    (hS_symm : ∀ v : I → ℝ, v ∈ S → -v ∈ S) (hZ : 0 < gaussianDomainZ H₁ S)
    {R : (I → ℝ) → ℝ}
    (hexp : IntegrableOn (fun φ : I → ℝ ↦
      Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) S volume)
    (hRe : Integrable (involutionEvenPart Neg.neg R) (gaussianDomainMeasure H₁ S))
    (hLc : Integrable (fun φ : I → ℝ ↦
      Real.log (Real.cosh (involutionOddPart Neg.neg R φ))) (gaussianDomainMeasure H₁ S)) :
    -Real.log (multidimGaussZ H₁ / multidimGaussZ H₀) =
      (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) ∧
    0 < (∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) ∧
    -Real.log ((∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) /
        multidimGaussZ H₀) ≤
      (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) -
        Real.log (gaussianDomainZ H₁ S / multidimGaussZ H₁) +
        (∫ φ : I → ℝ, involutionEvenPart Neg.neg R φ ∂(gaussianDomainMeasure H₁ S)) -
        (∫ φ : I → ℝ, Real.log (Real.cosh (involutionOddPart Neg.neg R φ))
          ∂(gaussianDomainMeasure H₁ S)) := by
  obtain ⟨hdet₀, _, hZ₀_eq⟩ := gaussian_multidim_integral_eq_det H₀ hH₀ hc₀ hcoerc₀
  obtain ⟨hdet₁, _, hZ₁_eq⟩ := gaussian_multidim_integral_eq_det H₁ hH₁ hc₁ hcoerc₁
  have hpi_pos : 0 < (Real.sqrt (2 * Real.pi)) ^ (Fintype.card I) :=
    pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) _
  have hZ₀_pos : 0 < multidimGaussZ H₀ := by
    rw [hZ₀_eq]; exact div_pos hpi_pos (Real.sqrt_pos.mpr hdet₀)
  have hZ₁_pos : 0 < multidimGaussZ H₁ := by
    rw [hZ₁_eq]; exact div_pos hpi_pos (Real.sqrt_pos.mpr hdet₁)
  have h1loop : -Real.log (multidimGaussZ H₁ / multidimGaussZ H₀) =
      (1 / 2 : ℝ) * (Real.log H₁.det - Real.log H₀.det) := by
    have hrat : multidimGaussZ H₁ / multidimGaussZ H₀ =
        Real.sqrt H₀.det / Real.sqrt H₁.det := by
      rw [hZ₁_eq, hZ₀_eq, div_div_div_comm, div_self hpi_pos.ne', one_div_div]
    rw [hrat, Real.log_div (Real.sqrt_pos.mpr hdet₀).ne' (Real.sqrt_pos.mpr hdet₁).ne',
      Real.log_sqrt hdet₀.le, Real.log_sqrt hdet₁.le]
    ring
  obtain ⟨hprob, hmp, _, _⟩ :=
    isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure H₁ hH₁ hc₁ hcoerc₁ hS_meas
      hS_symm hZ
  have hdm : Measurable (fun v : I → ℝ ↦
      ENNReal.ofReal ((gaussianDomainZ H₁ S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ v))) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_quadFormMat_eolj H₁)))).measurable.ennreal_ofReal
  have hlt : ∀ᵐ v ∂(volume.restrict S),
      ENNReal.ofReal ((gaussianDomainZ H₁ S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ v)) <
        ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hpt_smul : ∀ φ : I → ℝ,
      (ENNReal.ofReal ((gaussianDomainZ H₁ S)⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ))).toReal • Real.exp (-R φ) =
        (gaussianDomainZ H₁ S)⁻¹ * Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ) := fun φ ↦ by
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZ.le) (Real.exp_pos _).le),
      smul_eq_mul, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have hexp_μ : Integrable (fun φ : I → ℝ ↦ Real.exp (-R φ)) (gaussianDomainMeasure H₁ S) := by
    unfold gaussianDomainMeasure
    refine (integrable_withDensity_iff_integrable_smul' hdm hlt).mpr ?_
    exact (hexp.const_mul (gaussianDomainZ H₁ S)⁻¹).congr
      (Eventually.of_forall fun φ ↦ (hpt_smul φ).symm)
  have hint_eq : (∫ φ : I → ℝ, Real.exp (-R φ) ∂(gaussianDomainMeasure H₁ S)) =
      (∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) / gaussianDomainZ H₁ S := by
    unfold gaussianDomainMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hdm hlt,
      integral_congr_ae (Eventually.of_forall hpt_smul), integral_const_mul, inv_mul_eq_div]
  have hneg_inv : ∀ φ : I → ℝ, -(-φ) = φ := neg_neg
  have : IsProbabilityMeasure (gaussianDomainMeasure H₁ S) := hprob
  obtain ⟨hpos_rat, hjensen, _⟩ := evenOdd_logCosh_jensen_le hmp hneg_inv hexp_μ hRe hLc
  rw [hint_eq] at hpos_rat hjensen
  have hZfull_pos : 0 < ∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ) := by
    have hmul := mul_pos hpos_rat hZ
    rwa [div_mul_cancel₀ _ hZ.ne'] at hmul
  have hsplit_rat : (∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) /
      multidimGaussZ H₀ =
      ((∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) / gaussianDomainZ H₁ S) *
        (gaussianDomainZ H₁ S / multidimGaussZ H₁) *
        (multidimGaussZ H₁ / multidimGaussZ H₀) := by
    field_simp [hZ.ne', hZ₁_pos.ne', hZ₀_pos.ne']
  have hlog_split :
      Real.log ((∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) /
          multidimGaussZ H₀) =
        Real.log ((∫ φ in S, Real.exp (-(1 / 2 : ℝ) * quadFormMat H₁ φ - R φ)) /
            gaussianDomainZ H₁ S) +
          Real.log (gaussianDomainZ H₁ S / multidimGaussZ H₁) +
          Real.log (multidimGaussZ H₁ / multidimGaussZ H₀) := by
    rw [hsplit_rat,
      Real.log_mul (mul_pos hpos_rat (div_pos hZ hZ₁_pos)).ne' (div_pos hZ₁_pos hZ₀_pos).ne',
      Real.log_mul hpos_rat.ne' (div_pos hZ hZ₁_pos).ne']
  exact ⟨h1loop, hZfull_pos, by linarith⟩

/-! ## Section 4 (`EOLJ4`): Compact Haar Inversion Involution & `linkHaar4D (SUNGroup n) N` Weld -/

/-- Entrywise group-inversion involution `U ↦ (fun e ↦ (U e)⁻¹)` on 4D link configurations. -/
def linkInv4D {G : Type*} [Inv G] {N : Fin 4 → ℕ} (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ (U e)⁻¹

/-- **`EOLJ4a` (`measurePreserving_linkInv4D`):**
    For every compact topological group `G` and every 4D torus `N`, `linkInv4D` is an involution
    preserving the 4D product Haar probability measure `linkHaar4D G N`. -/
theorem measurePreserving_linkInv4D {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    (∀ U : Link4D N → G, linkInv4D (linkInv4D U) = U) ∧
    MeasurePreserving (linkInv4D : (Link4D N → G) → (Link4D N → G))
      (linkHaar4D G N) (linkHaar4D G N) := by
  refine ⟨fun U ↦ funext fun e ↦ inv_inv (U e), ?_⟩
  have hcont : Continuous (linkInv4D : (Link4D N → G) → (Link4D N → G)) :=
    continuous_pi fun e ↦ (continuous_apply e).inv
  have hmeas : Measurable (linkInv4D : (Link4D N → G) → (Link4D N → G)) := hcont.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (linkInv4D : (Link4D N → G) → (Link4D N → G)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ (Inv.inv : G → G) ⁻¹' (s e)) := by
    ext U
    simp [linkInv4D]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e : MeasurePreserving (Inv.inv : G → G) (probHaar G) (probHaar G) :=
    ⟨measurable_inv, probHaar_inv G⟩
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

/-- **`EOLJ4b` (`all_sun_haar_evenOdd_logCosh_jensen_weld`):**
    Complete lattice-measure instantiation of `THEOREM EVEN-ODD-LOGCOSH-JENSEN` (`EOLJ1c`) and
    exact 2-loop cumulant recovery (`EOLJ2d`) on `linkHaar4D (SUNGroup n) N` (`2 ≤ n`, paired
    with `sunFaithfulGaugeCarrier n hn`) for every continuous `0 < β` rescaled `(C₃, C₄, R_hi)`
    triple. -/
theorem all_sun_haar_evenOdd_logCosh_jensen_weld
    (n : ℕ) (hn : 2 ≤ n) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {β : ℝ} (hβ : 0 < β)
    {C₃ C₄ R_hi : (Link4D N → SUNGroup n) → ℝ}
    (hC₃_cont : Continuous C₃) (hC₄_cont : Continuous C₄) (hRhi_cont : Continuous R_hi)
    (hC₃_odd : ∀ U, C₃ (linkInv4D U) = -C₃ U)
    (hC₄_even : ∀ U, C₄ (linkInv4D U) = C₄ U)
    (hRhi_even : ∀ U, R_hi (linkInv4D U) = R_hi U) :
    let R : (Link4D N → SUNGroup n) → ℝ :=
      fun U ↦ (1 / Real.sqrt β) * C₃ U + (1 / β) * C₄ U + R_hi U
    0 < (sunFaithfulGaugeCarrier n hn).c_R ∧
    0 < (∫ U, Real.exp (-R U) ∂(linkHaar4D (SUNGroup n) N)) ∧
    -Real.log (∫ U, Real.exp (-R U) ∂(linkHaar4D (SUNGroup n) N)) ≤
      (∫ U, involutionEvenPart linkInv4D R U ∂(linkHaar4D (SUNGroup n) N)) -
        (∫ U, Real.log (Real.cosh (involutionOddPart linkInv4D R U))
          ∂(linkHaar4D (SUNGroup n) N)) ∧
    -Real.log (∫ U, Real.exp (-R U) ∂(linkHaar4D (SUNGroup n) N)) ≤
      (1 / β) * ((∫ U, C₄ U ∂(linkHaar4D (SUNGroup n) N)) -
        (1 / 2 : ℝ) * (∫ U, (C₃ U) ^ 2 ∂(linkHaar4D (SUNGroup n) N))) +
        (1 / (12 * β ^ 2)) * (∫ U, (C₃ U) ^ 4 ∂(linkHaar4D (SUNGroup n) N)) +
        (∫ U, R_hi U ∂(linkHaar4D (SUNGroup n) N)) := by
  intro R
  obtain ⟨hinv, hmp⟩ := measurePreserving_linkInv4D (G := SUNGroup n) N
  have hcont_inv : Continuous (linkInv4D : (Link4D N → SUNGroup n) → (Link4D N → SUNGroup n)) :=
    continuous_pi fun e ↦ (continuous_apply e).inv
  have hR_cont : Continuous R :=
    ((continuous_const.mul hC₃_cont).add (continuous_const.mul hC₄_cont)).add hRhi_cont
  have hexp : Integrable (fun U ↦ Real.exp (-R U)) (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n) (Real.continuous_exp.comp hR_cont.neg)
  have hRe_int : Integrable (involutionEvenPart linkInv4D R) (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n)
      ((hR_cont.add (hR_cont.comp hcont_inv)).div_const 2)
  have hRo_cont : Continuous (involutionOddPart linkInv4D R) :=
    (hR_cont.sub (hR_cont.comp hcont_inv)).div_const 2
  have hLc_int : Integrable
      (fun U ↦ Real.log (Real.cosh (involutionOddPart linkInv4D R U)))
      (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n)
      ((Real.continuous_cosh.comp hRo_cont).log fun U ↦ (Real.cosh_pos _).ne')
  obtain ⟨hpos, hjensen, _⟩ := evenOdd_logCosh_jensen_le hmp hinv hexp hRe_int hLc_int
  have hC₄_int : Integrable C₄ (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n) hC₄_cont
  have hRhi_int : Integrable R_hi (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n) hRhi_cont
  have hC₃_2 : Integrable (fun U ↦ (C₃ U) ^ 2) (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n) (hC₃_cont.pow 2)
  have hC₃_4 : Integrable (fun U ↦ (C₃ U) ^ 4) (linkHaar4D (SUNGroup n) N) :=
    integrable_continuous_linkHaar4D (SUNGroup n) (hC₃_cont.pow 4)
  obtain ⟨_, h2loop⟩ := evenOdd_logCosh_twoLoop_beta_expansion hmp hinv hβ hC₃_odd hC₄_even
    hRhi_even hexp hC₄_int hRhi_int hC₃_cont.aestronglyMeasurable hC₃_2 hC₃_4
  exact ⟨(sunFaithfulGaugeCarrier n hn).hc_R_pos, hpos, hjensen, h2loop⟩

end

end Aperanton.EvenOddLogCoshJensenAndTwoLoopCumulantBound4D
