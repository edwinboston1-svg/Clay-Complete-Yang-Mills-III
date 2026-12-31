/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# Control `Forged2` for `Aperanton.CentralQuotientLocalEquiv4D`

The probe's `K5` with one bent piece: the homomorphism is supplied as injective where
`cover_pullback_rescaledCubeField_and_schwinger_eq` asks for it surjective (the partition function
of the pulled back action is the group's only when the image is the whole group).
Lean must refuse the argument `hπ_inj` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.CentralQuotientLocalEquiv4DForged2

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CentralQuotientLocalEquiv4D

theorem forged2_pullback_partition_along_an_injective_map
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (π : G_sc →* G) (hπ_cont : Continuous π) (hπ_inj : Function.Injective π)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (hs_cont : Continuous s) (Z β a : ℝ) :
    wilsonPartition4D G_sc (s ∘ π) β N = wilsonPartition4D G s β N := by
  obtain ⟨hZ, _⟩ := cover_pullback_rescaledCubeField_and_schwinger_eq π hπ_cont hπ_inj N s
    hs_cont Z β a
  exact hZ

end Aperanton.CentralQuotientLocalEquiv4DForged2
