/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Control `Forged1` for `Aperanton.QuotientHasenfratzAndBridgeDischarge4D`

Bends the finite-kernel hypothesis `(π.ker : Set G_sc).Finite` in `coverLieEquiv` to
`hker_bad : (π.ker : Set G_sc).Countable`. Lean must refuse `hker_bad` with a single type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged1

open Set
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D

theorem forged1_coverLieEquiv_with_countable_ker_instead_of_finite
    (G_sc G : Type)
    [iGsc : Group G_sc] [tGsc : TopologicalSpace G_sc] [cGsc : CompactSpace G_sc]
    [iG : Group G] [tG : TopologicalSpace G] [tgG : IsTopologicalGroup G]
    [cG : CompactSpace G] [t2G : T2Space G] [scG : SecondCountableTopology G]
    [mG : MeasurableSpace G] [bG : BorelSpace G]
    (d_sc : ℕ) (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_bad : (π.ker : Set G_sc).Countable) :
    Nonempty (F_sc.lieAlg ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L)) :=
  ⟨@coverLieEquiv G_sc G iGsc tGsc cGsc iG tG tgG cG t2G scG mG bG
    d_sc F_sc L π hπ_cont hπ_surj hker_bad⟩

end Aperanton.QuotientHasenfratzAndBridgeDischarge4DForged1
