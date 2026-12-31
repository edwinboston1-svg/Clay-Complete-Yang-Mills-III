/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

/-!
# Forged Control 2 for `Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D`

Countermodel: by `GSFD4b`, the tilted Gibbs density `p_η` attains exact equality `η * ∫ Φ p_η =
densityKL μ p_η 1 + log Z_η` with `densityKL > 0` whenever `Φ` is non-constant and `η ≠ 0`, so
`η * ∫ Φ p_η > log Z_η`. Forges dropping `densityKL μ p q` in `GSFD2a`. Must fail with 1 error,
0 warnings, and 0 `?m.`.
-/

set_option autoImplicit false

namespace Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged2

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D

theorem forged_drop_kl_in_donsker_varadhan
    (p q Φ : SU3Group → ℝ) (hp : Continuous p) (hp_nn : ∀ g, 0 ≤ p g)
    (hp_int : ∫ g, p g ∂(probHaar SU3Group) = 1)
    (hq : Continuous q) (hq_pos : ∀ g, 0 < q g)
    (hq_int : ∫ g, q g ∂(probHaar SU3Group) = 1)
    (hΦ : Continuous Φ) (η : ℝ) :
    η * (∫ g, Φ g * p g ∂(probHaar SU3Group)) ≤
      Real.log (∫ g, Real.exp (η * Φ g) * q g ∂(probHaar SU3Group)) := by
  let i1 : TopologicalSpace SU3Group := inferInstance
  let i2 : CompactSpace SU3Group := inferInstance
  let i3 : MeasurableSpace SU3Group := inferInstance
  let i4 : OpensMeasurableSpace SU3Group := inferInstance
  let i5 : IsFiniteMeasure (probHaar SU3Group) := inferInstance
  exact (@gibbs_nonneg_and_donsker_varadhan_density SU3Group i1 i2 i3 i4
    (probHaar SU3Group) i5 p q Φ hp hp_nn hp_int hq hq_pos hq_int hΦ η).2.2

end Aperanton.GramSliceFactorizationAndDonskerVaradhanRayleigh4D.Forged2
