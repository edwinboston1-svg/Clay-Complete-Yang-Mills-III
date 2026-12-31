/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

set_option autoImplicit false

namespace Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.WeibullJointMGFAndCrossoverLipschitz4D

/-- Forged probe 1 (lattice-measure control on `linkHaar4D SU2Group (cube4 2)`):
    omits `hG : MeasurableSet G` in `joint_weibull_mgf_product_moment_le`.
    Must fail with 1 error and `0 ?m`. -/
theorem forged1_omits_hG_on_linkHaar4D_su2
    (G : Set (Link4D (cube4 2) → SU2Group)) (hG_bad : True)
    {k R : ℕ} (L : Fin k → ℕ)
    (c : Fin k → ℝ) (hc : ∀ i : Fin k, 0 ≤ c i)
    {M_mgf : ℝ} (hM : 0 ≤ M_mgf)
    (X Y : Fin k → (Link4D (cube4 2) → SU2Group) → ℝ)
    (hX_meas : ∀ i : Fin k, Measurable (X i))
    (hY_nn : ∀ (i : Fin k) (U : Link4D (cube4 2) → SU2Group), U ∈ G → 0 ≤ Y i U)
    (hmaj : ∀ (i : Fin k) (U : Link4D (cube4 2) → SU2Group), U ∈ G →
      |X i U| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (Y i U) ^ (L i))
    (hexp_int : Integrable
      (fun U ↦ G.indicator (fun U ↦ Real.exp (∑ i : Fin k, Y i U)) U)
      (linkHaar4D SU2Group (cube4 2)))
    (hexp_le :
      ∫ U, G.indicator (fun U ↦ Real.exp (∑ i : Fin k, Y i U)) U
        ∂linkHaar4D SU2Group (cube4 2) ≤ M_mgf ^ k) :
    let K_prod : ℝ := ∏ i : Fin k, (c i * M_mgf * (L i : ℝ) ^ (L i)) * ((R : ℝ)⁻¹) ^ (4 * L i)
    (∫ U, G.indicator (fun U ↦ ∏ i : Fin k, |X i U|) U
        ∂linkHaar4D SU2Group (cube4 2) ≤ K_prod) ∧
    (∫ U, G.indicator (fun U ↦ ∏ i : Fin k, |X i U|) U
        ∂linkHaar4D SU2Group (cube4 2) ≤ K_prod * (Nat.factorial k : ℝ) ^ 2) :=
  joint_weibull_mgf_product_moment_le
    (Ω := Link4D (cube4 2) → SU2Group) (linkHaar4D SU2Group (cube4 2)) G hG_bad
    (k := k) (R := R) L c hc (M_mgf := M_mgf) hM X Y hX_meas hY_nn hmaj hexp_int hexp_le

end Aperanton.Probes.WeibullJointMGFAndCrossoverLipschitz4D
