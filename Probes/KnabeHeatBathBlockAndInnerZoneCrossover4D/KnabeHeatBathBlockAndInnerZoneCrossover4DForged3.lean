/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-! # Negative Control `Forged3` for `Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged3

open MeasureTheory Finset
open Aperanton Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-- `Forged3`: Weakens `(hγ : 0 < γ)` to `(hγ_bad : 0 ≤ γ)` in
    `knabe_heatBath_poincare_of_operatorSq` (`γ = 0` kernel collapse). -/
theorem forged_knabe_nonneg_gamma
    {S : Type*} [inst1 : Fintype S] [inst2 : DecidableEq S] [inst3 : Nonempty S]
    {G : Type*} [inst4 : MeasurableSpace G] (μ : Measure G)
    [inst5 : IsProbabilityMeasure μ] [inst6 : Nonempty G]
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    {γ : ℝ} (hγ_bad : 0 ≤ γ)
    (hop : ∀ {g : (S → G) → ℝ} {Kg : ℝ}, Measure.Obs g Kg →
      γ * @heatBathDirichlet S inst1 inst2 G inst4 μ W g ≤
        @Measure.gibbs S inst1 G inst4 μ W
          (fun ω ↦ (∑ s : S, @gibbsFluctProj S inst2 G inst4 μ W s g ω) ^ 2))
    {h : (S → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ * @gibbsVar S inst1 G inst4 μ W h ≤ @heatBathDirichlet S inst1 inst2 G inst4 μ W h :=
  @knabe_heatBath_poincare_of_operatorSq S inst1 inst2 inst3 G inst4 μ inst5 inst6
    W m M hW γ hγ_bad hop h Kh hh

end Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged3
