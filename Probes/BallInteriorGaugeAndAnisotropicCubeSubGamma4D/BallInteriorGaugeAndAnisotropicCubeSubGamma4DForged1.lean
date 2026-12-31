/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

/-!
# Forged Control 1 for `Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D`

Weakens exterior vertex triviality `∀ x, ¬ ballInteriorVertexPred M R z x → g x = 1` to single-site
triviality `g z = 1` in `BIGS1` (`patchBallLinks_gaugeTransform_exterior_and_forest_eq`). Must fail
with `errors=1, warnings=0, mvars=0` at `hg_weak`.
-/

set_option autoImplicit false

namespace Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged1

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVCompositeOperatorLocalization4D
open Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4D

theorem forged1_exterior_invariance_with_origin_only_triviality
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M R : ℕ) [NeZero M] (z : Site4D (cube4 M))
    (g : Site4D (cube4 M) → G) (hg_weak : g z = 1)
    (U : Link4D (cube4 M) → G) (e : Link4D (cube4 M))
    (he : ¬ ballLinkPred M R z e) :
    gaugeTransform4D g U e = U e :=
  ((patchBallLinks_gaugeTransform_exterior_and_forest_eq G M R z).1
    (g := g) hg_weak).1 U e he

end Aperanton.BallInteriorGaugeAndAnisotropicCubeSubGamma4DForged1
