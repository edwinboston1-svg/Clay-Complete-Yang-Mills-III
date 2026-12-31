/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SubExpMGFFourLayerMasterWeld4D

/-!
# Positive Probe (`K1`–`K4`) for `Aperanton.SubExpMGFFourLayerMasterWeld4D`
-/

set_option autoImplicit false

namespace Aperanton.SubExpMGFFourLayerMasterWeld4DProbe

open Filter Topology MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.SubExpMGFFourLayerMasterWeld4D

noncomputable section

/-- `K1a`: Concrete `MGFW1a` & `MGFW1b` instantiation on `SU2Group` `linkHaar4D (cube4 2)`. -/
theorem probe_k1_su2_bobkov_ledoux
    (X : (Link4D (cube4 2) → SU2Group) → ℝ) (hX_meas : Measurable X)
    {B v : ℝ} (hB : 0 ≤ B) (hX_bdd : ∀ U, |X U| ≤ B) (hv : 0 < v)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      (∫ U, Real.exp (s * X U) ∂(linkHaar4D SU2Group (cube4 2))) -
        (∫ U, Real.exp ((s / 2) * X U) ∂(linkHaar4D SU2Group (cube4 2))) ^ 2 ≤
        (v / 4) * s ^ 2 * (∫ U, Real.exp (s * X U) ∂(linkHaar4D SU2Group (cube4 2))))
    (hn : ∀ s : ℝ, 0 ≤ s → s ≤ (Real.sqrt v)⁻¹ →
      (∫ U, Real.exp (-(s * X U)) ∂(linkHaar4D SU2Group (cube4 2))) -
        (∫ U, Real.exp (-((s / 2) * X U)) ∂(linkHaar4D SU2Group (cube4 2))) ^ 2 ≤
        (v / 4) * s ^ 2 * (∫ U, Real.exp (-(s * X U)) ∂(linkHaar4D SU2Group (cube4 2)))) :
    let mX := ∫ U, X U ∂(linkHaar4D SU2Group (cube4 2))
    ∫ U, Real.exp ((Real.sqrt v)⁻¹ * |X U - mX|) ∂(linkHaar4D SU2Group (cube4 2)) ≤
      2 * Real.exp 1 := by
  have : IsProbabilityMeasure (linkHaar4D SU2Group (cube4 2)) := by
    unfold linkHaar4D; infer_instance
  exact (bobkov_ledoux_poincare_subexp_mgf (linkHaar4D SU2Group (cube4 2)) X hX_meas hB hX_bdd
    hv hp hn).2.2

/-- `K1b`-`K3`: Direct typed references to `MGFW1a`/`1c`/`1d`, `MGFW2a`/`2b`/`2c`, and
    `MGFW3` bundles & theorems (`10` decls). -/
theorem probe_k1_k2_k3_refs : True := by
  have _ := @subexp_mgf_of_twoSided_subgaussian_mgf.{0}
  have _ := @faithful_layer2A_of_subexp_mgf_midpointTendsto_and_coarseAF.{0}
  have _ := @faithful_layer2A_of_stopCond_subexp_mgf_midpointTendsto_and_coarseAF.{0}
  have _ := @mcJointWeibull_shell_and_e0prime_of_annulus_mgf.{0}
  have _ := @subExpMGF_cover_to_quotient_schwinger_and_shell_growth.{0, 0}
  have _ := @layer3B_clayComplete_of_subExpMGF_cover_uv_ward_and_ope.{0, 0}
  let _ := @CoverSubExpMGFLayer2AHyp
  let _ := @Layer3BSubExpMGFWardOPEHyp
  have _ := @subExpMGF_fourLayer_clayComplete4D
  have _ := @subExpMGF_allSimple_clayStatements4D
  trivial

/-- `K4`: Zero-open-hypothesis `#395` Counterexample 2 Gaussian separation + `[W1-3]` `L ≥ 2`
    super-Gaussian exponent divergence at `c₀ = 1`. -/
theorem probe_k4_gaussian_and_w13_refutations :
    (∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧
      (∀ (R : ℕ), 1 ≤ R →
        ∫ x : ℝ, Real.exp (((max (1 : ℝ) 1)⁻¹ * (R : ℝ) ^ 4) *
          |((1 : ℝ) / (R : ℝ) ^ 4) * x|) ∂γ ≤ 2 * Real.exp (1 / 2)) ∧
      (∀ (C_sup C_lf κ : ℝ), 0 ≤ C_sup → 0 ≤ C_lf → 0 < κ →
        ¬ ∃ G : ℕ → Set ℝ,
          (∀ R : ℕ, 1 ≤ R → MeasurableSet (G R)) ∧
          (∀ R : ℕ, 1 ≤ R → ∀ x ∈ G R,
            |((1 : ℝ) / (R : ℝ) ^ 4) * x| ≤ C_sup / (R : ℝ) ^ 4) ∧
          (∀ R : ℕ, 1 ≤ R →
            (γ (G R)ᶜ).toReal ≤ C_lf * Real.exp (-(κ * (R : ℝ)))))) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (lam M : ℝ), 0 < lam →
      ∃ R : ℕ, 1 ≤ R ∧ M < lam * ((1 : ℝ) * (R : ℝ)) ^ (2 * L) - ((1 : ℝ) * (R : ℝ)) ^ 2 / 2) :=
  ⟨(gaussian_subExpMGF_vs_supNorm_goodEvent_refutation_4d (c₀ := 1) one_pos).1,
    (gaussian_subExpMGF_vs_supNorm_goodEvent_refutation_4d (c₀ := 1) one_pos).2.1⟩

end

end Aperanton.SubExpMGFFourLayerMasterWeld4DProbe
