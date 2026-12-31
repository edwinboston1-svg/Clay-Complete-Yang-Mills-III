/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CutSlabHeatBathCrossover4D

/-! # Negative Control `Forged2` for `Aperanton.CutSlabHeatBathCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.CutSlabHeatBathCrossover4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CutSlabHeatBathCrossover4D

/-- `Forged2`: Keeps the `≤` head and claims `2 * (1 - α) * gibbsVar ≤ heatBathDirichlet`
    from `heatBathDirichlet_ge_of_interdep`. -/
theorem forged_doubled_poincare_constant
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {W : (Link4D N → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (C : Link4D N → Link4D N → ℝ) (hC0 : ∀ s t, 0 ≤ C s t)
    (hCW : Measure.Interdep (probHaar G) W C)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hrow : ∀ s : Link4D N, ∑ t : Link4D N, C s t ≤ α)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    2 * (1 - α) * gibbsVar (probHaar G) W h ≤ heatBathDirichlet (probHaar G) W h :=
  heatBathDirichlet_ge_of_interdep (probHaar G) hW C hC0 hCW hα0 hα1 hrow hh

end Aperanton.CutSlabHeatBathCrossover4DForged2
