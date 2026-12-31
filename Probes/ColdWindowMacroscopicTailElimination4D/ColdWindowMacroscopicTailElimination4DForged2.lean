/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ColdWindowMacroscopicTailElimination4D

/-!
# Forged control 2: `CWMT3` with `1 ≤ C_step` instead of `18 ≤ C_step`

`mesoConfCutoff_ir_mgf_eventually_le_two` asks `18 ≤ C_step` (`18 > 4 * log 2 / log (20 / 17) ≈
17.06`, `16 * (17 / 20) ^ 18 ≤ 12 / 13 < 1`) so that `(17 / 20) ^ (C_step * m)` crushes the
`R ^ 4 = O(16 ^ m)` Laplace parameter. Countermodel at `C_step = 1`, `C_base = 0`, `M₁ = 1`,
`K = id`, `R = 2 ^ m`: `16 ^ m * (17 / 20) ^ m = (68 / 5) ^ m → +∞` as `m → ∞`.
-/
set_option autoImplicit false

namespace Aperanton.ColdWindowMacroscopicTailElimination4DForged2

open Filter
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.NestedBallMartingaleMGFAndShellVariance4D
open Aperanton.ShellRiccatiPotentialAndExtensiveCollarTail4D
open Aperanton.ColdWindowMacroscopicTailElimination4D

noncomputable section

theorem forged2_ir_mgf_subcritical_step_slope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {ℓ_conf C_sh δ_uv C_cl : ℝ} (hℓ : 0 < ℓ_conf) (hC_sh : 0 < C_sh) (hδ_nn : 0 ≤ δ_uv)
    {C_step : ℕ} (hstep_bad : 1 ≤ C_step) (C_base : ℕ)
    {M₁ : ℕ} [NeZero M₁] {K : ℕ → ℕ} (hK : ∀ᶠ m : ℕ in atTop, m ≤ K m)
    {β_sc : ℕ → ℝ} (hdecay : ColdCollarCondExpectDecayHyp F M₁ K β_sc C_cl) :
    ∀ᶠ m : ℕ in atTop, ∀ (R : ℕ) (hR1 : 1 ≤ R),
      (R : ℝ) * twoLoopSpacing ℓ_conf M₁ m ≤ δ_uv / 16 →
      ∀ (V_top : (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ),
        (∀ U, V_top U ≤ 1 / 4) →
        ∀ {t : ℝ}, |t| * C_sh ≤ (R : ℝ) ^ 4 →
          ymExpect4D G F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
            (fun U ↦ Real.exp (t * (ballCondExpect G F.wilsonPlaq (β_sc m)
                (twoLoopTorusSide M₁ K m)
                (2 ^ dyadicStepsTo R hR1 (mesoConfCutoff C_step C_base M₁ m) * R) 0
                (plaqCubeCellField F.wilsonPlaq 0) U -
              fieldMean F.wilsonPlaq (β_sc m) (cube4 (twoLoopTorusSide M₁ K m))
                (plaqCubeCellField F.wilsonPlaq)) + V_top U)) ≤ 2 := by
  have h := mesoConfCutoff_ir_mgf_eventually_le_two F (ℓ_conf := ℓ_conf) (C_sh := C_sh)
    (δ_uv := δ_uv) (C_cl := C_cl) hℓ hC_sh hδ_nn (C_step := C_step)
  exact h hstep_bad C_base (M₁ := M₁) (K := K) hK (β_sc := β_sc) hdecay

end

end Aperanton.ColdWindowMacroscopicTailElimination4DForged2
