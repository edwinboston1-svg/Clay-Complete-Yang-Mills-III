/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D

/-!
# Control `Forged3` for `Aperanton.CentralQuotientLocalEquiv4D`

The probe's `K1` with one bent piece: the faithfulness of the cover's own carrier `F_sc` is
offered as the faithfulness of the STRUCTURE's carrier `L_sc.carrier`, the statement that was
deleted from `exists_simplyConnected_universalCover_faithful_of_simple` on 2026-11-22 (the Wall-5
page, section 7.8). Lean must refuse the term `F_sc.faithful` with a type mismatch.
-/

set_option autoImplicit false

namespace Aperanton.CentralQuotientLocalEquiv4DForged3

open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.LatticeGaugeModel4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.CentralQuotientLocalEquiv4D

theorem forged3_the_structure_carrier_of_the_cover_is_faithful
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    ∃ (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc) (_ : SimplyConnectedSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc),
      Function.Injective L_sc.carrier.rep.ρ := by
  obtain ⟨G_sc, _, _, _, _, _, _, _, _, _, L_sc, _, F_sc, _⟩ :=
    exists_simplyConnected_universalCover_faithful_of_simple G L
  exact ⟨G_sc, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, L_sc, F_sc.faithful⟩

end Aperanton.CentralQuotientLocalEquiv4DForged3
