/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ExceptionalCompactLieGroups4D

/-!
# Known answers `K1`–`K7` for `Aperanton.ExceptionalCompactLieGroups4D`

Staked on the page
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`, section
2.3, before the module was landed.

1. `K1` (`k1_lie_dimensions`): the dimensions of the seven Lie algebras are
   `14, 52, 78, 78, 133, 133, 248`.
2. `K2` (`k2_carrier_dimensions`): the dimensions of the seven carriers are
   `7, 26, 27, 78, 56, 133, 248`.
3. `K3` (`k3_centre_orders`): the centres have `1, 1, 3, 1, 2, 1, 1` elements.
4. `K4` (`k4_kernel_orders`): the kernels of `e6Cover` and `e7Cover` have `3` and `2` elements.
5. `K5` (`k5_haar_pushforwards`): `e6Cover` and `e7Cover` map Haar measure to Haar measure.
6. `K6` (`k6_plaquette_bound_for_every_exceptional_family`): for every exceptional family there
   is a group with a record of that Lie dimension for which the single-plaquette bound under
   `wilsonProb4D` holds, read off `exceptional7_central_cover_and_plaquette_largeField`.
7. `K7` (`k7_exclusions`): `SO(2)` carries no record `IsCompactConnectedSimpleLieGroup`, and
   the classical family `.suSC 2` is not exceptional.

The controls `Forged1`–`Forged4` are the four staked on the same page.
-/

set_option autoImplicit false

namespace Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4D

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ExceptionalCompactLieGroups4D

/-- `K1`. The dimensions of the seven Lie algebras. -/
theorem k1_lie_dimensions :
    simpleLieDim g2IsCompactConnectedSimpleLieGroup = 14 ∧
    simpleLieDim f4IsCompactConnectedSimpleLieGroup = 52 ∧
    simpleLieDim e6ScIsCompactConnectedSimpleLieGroup = 78 ∧
    simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78 ∧
    simpleLieDim e7ScIsCompactConnectedSimpleLieGroup = 133 ∧
    simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133 ∧
    simpleLieDim e8IsCompactConnectedSimpleLieGroup = 248 :=
  ⟨simpleLieDim_g2_eq, simpleLieDim_f4_eq, simpleLieDim_e6Sc_eq, simpleLieDim_e6Ad_eq,
    simpleLieDim_e7Sc_eq, simpleLieDim_e7Ad_eq, simpleLieDim_e8_eq⟩

/-- `K2`. The dimensions of the seven carriers. -/
theorem k2_carrier_dimensions :
    g2IsCompactConnectedSimpleLieGroup.repDim = 7 ∧
    f4IsCompactConnectedSimpleLieGroup.repDim = 26 ∧
    e6ScIsCompactConnectedSimpleLieGroup.repDim = 27 ∧
    e6AdIsCompactConnectedSimpleLieGroup.repDim = 78 ∧
    e7ScIsCompactConnectedSimpleLieGroup.repDim = 56 ∧
    e7AdIsCompactConnectedSimpleLieGroup.repDim = 133 ∧
    e8IsCompactConnectedSimpleLieGroup.repDim = 248 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `K3`. The orders of the seven centres. -/
theorem k3_centre_orders :
    Nat.card (Subgroup.center G2CompactGroup) = 1 ∧
    Nat.card (Subgroup.center F4CompactGroup) = 1 ∧
    Nat.card (Subgroup.center E6ScCompactGroup) = 3 ∧
    Nat.card (Subgroup.center E6AdCompactGroup) = 1 ∧
    Nat.card (Subgroup.center E7ScCompactGroup) = 2 ∧
    Nat.card (Subgroup.center E7AdCompactGroup) = 1 ∧
    Nat.card (Subgroup.center E8CompactGroup) = 1 :=
  ⟨g2CompactGroup_center_card, f4CompactGroup_center_card, e6ScCompactGroup_center_card,
    e6AdIsCompactConnectedSimpleLieGroup.hCenter_card, e7ScCompactGroup_center_card,
    e7AdIsCompactConnectedSimpleLieGroup.hCenter_card, e8CompactGroup_center_card⟩

/-- `K4`. The orders of the two kernels. -/
theorem k4_kernel_orders : Nat.card e6Cover.ker = 3 ∧ Nat.card e7Cover.ker = 2 :=
  ⟨e6Cover_ker_card, e7Cover_ker_card⟩

/-- `K5`. The two maps carry Haar measure to Haar measure. -/
theorem k5_haar_pushforwards :
    Measure.map e6Cover (probHaar E6ScCompactGroup) = probHaar E6AdCompactGroup ∧
    Measure.map e7Cover (probHaar E7ScCompactGroup) = probHaar E7AdCompactGroup :=
  ⟨e6Cover_probHaar, e7Cover_probHaar⟩

/-- `K6`. The single-plaquette bound under the lattice measure, for every exceptional family. -/
theorem k6_plaquette_bound_for_every_exceptional_family
    (F : CompactSimpleGaugeFamily) (hF : IsExceptionalFamily F) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (L : IsCompactConnectedSimpleLieGroup G)
      (_ : FaithfulGaugeCarrier G L.repDim),
      simpleLieDim L = F.lieDim ∧
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G L.carrier.wilsonPlaq β N
              {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * F.lieDim) * Real.exp (-(β * δ)) := by
  obtain ⟨G, _, _, _, _, _, _, _, _, L, FC, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hdim, _, C_rate, hC, hplaq⟩ :=
    exceptional7_central_cover_and_plaquette_largeField F hF
  exact ⟨G, _, _, _, _, _, _, _, _, L, FC, hdim, C_rate, hC, hplaq⟩

/-- `K7`. `SO(2)` carries no record, and a classical family is not exceptional. -/
theorem k7_exclusions :
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
    ¬ IsExceptionalFamily (CompactSimpleGaugeFamily.suSC 2 (by decide)) := by
  refine ⟨so2_not_compactConnectedSimpleLieGroup, ?_⟩
  rintro (h | h | h | h | h | h | h) <;> cases h

#print axioms k1_lie_dimensions
#print axioms k2_carrier_dimensions
#print axioms k3_centre_orders
#print axioms k4_kernel_orders
#print axioms k5_haar_pushforwards
#print axioms k6_plaquette_bound_for_every_exceptional_family
#print axioms k7_exclusions

end Aperanton.Probes.Layer0.ExceptionalCompactLieGroups4D
