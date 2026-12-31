/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BanachTubeTwoLoopScheduleFormB4D

/-!
# Forgery 1 (`BTTF`, `linkHaar4D SU2Group (cube4 2)` control):
Weakens `0 ≤ Y i ω` to `-1 ≤ Y i ω` in `casimirOffset_joint_weibull_product_moment_le`.
-/

set_option autoImplicit false

open Set MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.BanachTubeTwoLoopScheduleFormB4D

namespace Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D

theorem forged1_negative_Y_su2_linkHaar4D
    (G : Set (Link4D (cube4 2) → SU2Group)) (hG : MeasurableSet G)
    {k R : ℕ} (L : Fin k → ℕ)
    (c : Fin k → ℝ) (hc : ∀ i : Fin k, 0 ≤ c i)
    {M_mgf : ℝ} (hM : 0 ≤ M_mgf)
    (X Y : Fin k → (Link4D (cube4 2) → SU2Group) → ℝ)
    (hX_meas : ∀ i : Fin k, Measurable (X i))
    (hY_weak : ∀ (i : Fin k) (ω : Link4D (cube4 2) → SU2Group), ω ∈ G → -1 ≤ Y i ω)
    (hmaj : ∀ (i : Fin k) (ω : Link4D (cube4 2) → SU2Group), ω ∈ G →
      |X i ω| ≤ c i * ((R : ℝ)⁻¹) ^ (4 * L i) * (1 + Y i ω) ^ (L i))
    (hexp_int : Integrable
      (fun ω ↦ G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω)
      (linkHaar4D SU2Group (cube4 2)))
    (hexp_le :
      ∫ ω, G.indicator (fun ω ↦ Real.exp (∑ i : Fin k, Y i ω)) ω
        ∂(linkHaar4D SU2Group (cube4 2)) ≤ M_mgf ^ k) :
    ∫ ω, G.indicator (fun ω ↦ ∏ i : Fin k, |X i ω|) ω
        ∂(linkHaar4D SU2Group (cube4 2)) ≤
      ∏ i : Fin k, (c i * Real.exp 1 * M_mgf * (L i : ℝ) ^ (L i)) *
        ((R : ℝ)⁻¹) ^ (4 * L i) :=
  (casimirOffset_joint_weibull_product_moment_le (linkHaar4D SU2Group (cube4 2))
    G hG (k := k) (R := R) L c hc (M_mgf := M_mgf) hM X Y hX_meas hY_weak
    hmaj hexp_int hexp_le).1

end Aperanton.Probes.BanachTubeTwoLoopScheduleFormB4D
