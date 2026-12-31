/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-!
# Probe for `Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D`

Exercises `SSDB1`–`SSDB4` on concrete `SU(2)` and `SU(3)` gauge groups, 3D spatial link slices,
and `swapDefect4D` descent chains (zero trivial-truth theorems).
-/

set_option autoImplicit false

namespace Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Probe

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.UnboundedCold
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D

/-- Probe 1: exercises `SSDB1` (`hoeffding_cumulant_le_sq_div_eight`,
    `sliceHaar3D_additive_link_subgaussian_mgf`, and `SU(3)` 4-plaquette link oscillation). -/
theorem probe_ssdb1_su3_slice_subgaussian_and_oscillation
    (N : ℕ) [NeZero N] (η : ℝ) :
    ((1 - (1 / 3 : ℝ)) * Real.exp (-(1 / 3 : ℝ) * η) +
      (1 / 3 : ℝ) * Real.exp ((1 - (1 / 3 : ℝ)) * η) ≤ Real.exp (η ^ 2 / 8)) ∧
    Fintype.card (Link3D (fun _ : Fin 3 ↦ N)) = 3 * N ^ 3 ∧
    Real.log (∫ U : Link3D (fun _ : Fin 3 ↦ N) → SU3Group,
        Real.exp (η * ((∑ ℓ : Link3D (fun _ : Fin 3 ↦ N),
            charPlaq SU3Group su3FundRep (U ℓ)) -
          ∫ W : Link3D (fun _ : Fin 3 ↦ N) → SU3Group,
            (∑ ℓ : Link3D (fun _ : Fin 3 ↦ N), charPlaq SU3Group su3FundRep (W ℓ))
            ∂sliceHaar3D SU3Group (fun _ : Fin 3 ↦ N)))
        ∂sliceHaar3D SU3Group (fun _ : Fin 3 ↦ N)) ≤
      η ^ 2 * ((27 : ℝ) * (N : ℝ) ^ 3) / 2 := by
  have hcum := (hoeffding_cumulant_le_sq_div_eight (p := 1 / 3) (by norm_num) (by norm_num) η).1
  have hchk := su2_su3_slice_subgaussian_and_bar45_descent_checks N
  exact ⟨hcum, hchk.1, hchk.2.2.2.1 η⟩

/-- Probe 2: exercises `SSDB2` (`Row 35` `131 / 6300` margin, `swapDefect4D` `16 *` contraction,
    and `SU(3)` `SingleStep13AryBar45Contract` to `UnboundedCold`). -/
theorem probe_ssdb2_su3_bar45_to_sixteen_cold80
    (r₀ M₀ : ℕ) (β b_stop m : ℝ)
    (hbase : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      b_stop M₀ ≤ 1 / 700)
    (hdesc : swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (13 ^ r₀ * M₀) ≤
      swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
        b_stop M₀ + m)
    (hm : m ≤ 131 / 6300) :
    ((131 / 6300 : ℝ) / (27 / 2800)) = 524 / 243 ∧
    swapDefect4D SU3Group su3IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
      β (16 * (13 ^ r₀ * M₀)) ≤ 1 / 80 := by
  refine ⟨bar45_budget_131_div_6300_and_widening_ratio.2.2.1, ?_⟩
  exact (direct_bar45_to_sixteen_cold80_of_base700_and_error
    su3IsCompactConnectedSimpleLieGroup.carrier 13 r₀ M₀ β b_stop m hbase hdesc hm).2

/-- Probe 3: exercises `SSDB4` sharpness countermodels (`1 / 45 < bar45FoilDefect` at
    `m = 131 / 6300 + 1 / 10000` and `exp 1 < (exp 2 + exp (-2)) / 2`). -/
theorem probe_ssdb4_sharpness_and_dobrushin_countermodel :
    1 / 45 < bar45FoilDefect 10 (131 / 6300 + 1 / 10000) 11 13 ∧
    ¬ UnboundedCold (bar45FoilDefect 10 (79 / 80 + 1 / 100)) ∧
    Real.exp 1 < (Real.exp 2 + Real.exp (-2)) / 2 := by
  have h := bar45_margin_sharpness_and_dobrushin_divergence_countermodel
  have h1 := (h.1 (β_floor := 0) (β_UV := 10) (ε := 1 / 10000)
    (by norm_num) (by norm_num) 13 1 1).2 11 (by norm_num)
  have h2 := h.2.1 (β_UV := 10) (ε := 1 / 100) (by norm_num)
  simpa only [pow_one, mul_one] using And.intro h1.2 (And.intro h2 h.2.2)

end Aperanton.SpatialSliceDobrushinSubGaussianAndBarOneFortyFifth4D.Probe
