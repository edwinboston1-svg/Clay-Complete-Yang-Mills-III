/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Known answers `K1`–`K5` for `Aperanton.AdjointCompactSimpleGroup4D`

Staked on `DOCS/III-COMPACT-ADJOINT-EXCEPTIONAL-GROUPS-4D-PREREGISTRATION.md`, section 3
(2026-11-20), with the three adjustments of its section 6 (commit `ec11d13f9a`, before this file).

1. `K1`: the dimensions `14, 52, 78, 133, 248` of the four constructions and of `E_8`, and the
   exponents `8 * d` of the large-field bound.
2. `K2`: `killingRatio = 1` and `0 < afOneLoopStep13` on the four constructions.
3. `K3`: the LABELS of the four data (`pi1Order = 1, 1, 3, 2`, `centerOrder = 1`), which are
   numbers handed to the functor and say nothing of the topology of the groups; and what the
   module proves of the groups: the centre of each is trivial.
4. `K4`: the large-field bound of `wilsonProb4D` on the construction of dimension `52`, for
   `1 ≤ β` on an even box, with the exponent `416`.
5. `K5`: a normal subgroup of the first or of the fourth group is trivial or the whole group; the
   chain of the three subalgebras; no two elements of the abelian algebra have a nonzero bracket.
-/

set_option autoImplicit false

namespace Aperanton.AdjointCompactSimpleGroup4DProbe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.MonopoleFreeOpenCylinder4D Aperanton.VerticalCurvatureConstruct
open Aperanton.AdjointCompactSimpleGroup4D

/-- **K1:** the dimensions, and the exponents `8 * d`. -/
theorem k1_dimensions_and_exponents :
    simpleLieDim g2IsCompactConnectedSimpleLieGroup = 14 ∧
    simpleLieDim f4IsCompactConnectedSimpleLieGroup = 52 ∧
    simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78 ∧
    simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133 ∧
    simpleLieDim e8IsCompactConnectedSimpleLieGroup = 248 ∧
    8 * simpleLieDim g2IsCompactConnectedSimpleLieGroup = 112 ∧
    8 * simpleLieDim f4IsCompactConnectedSimpleLieGroup = 416 ∧
    8 * simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 624 ∧
    8 * simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 1064 ∧
    8 * simpleLieDim e8IsCompactConnectedSimpleLieGroup = 1984 := by
  have hg2 := g2_dim14_killingRatio_and_rate.1
  have hf4 := f4_dim52_killingRatio_and_rate.1
  have he6 := e6Ad_dim78_killingRatio_and_rate.1
  have he7 := e7Ad_dim133_killingRatio_and_rate.1
  have he8 : simpleLieDim e8IsCompactConnectedSimpleLieGroup = 248 := simpleLieDim_e8_eq
  exact ⟨hg2, hf4, he6, he7, he8, by omega, by omega, by omega, by omega, by omega⟩

/-- **K2:** `killingRatio = 1` and `0 < afOneLoopStep13` on the four constructions. -/
theorem k2_killingRatio_and_afOneLoopStep13_pos :
    killingRatio g2IsCompactConnectedSimpleLieGroup = 1 ∧
    killingRatio f4IsCompactConnectedSimpleLieGroup = 1 ∧
    killingRatio e6AdIsCompactConnectedSimpleLieGroup = 1 ∧
    killingRatio e7AdIsCompactConnectedSimpleLieGroup = 1 ∧
    0 < afOneLoopStep13 G2CompactGroup g2IsCompactConnectedSimpleLieGroup ∧
    0 < afOneLoopStep13 F4CompactGroup f4IsCompactConnectedSimpleLieGroup ∧
    0 < afOneLoopStep13 E6AdjointCompactGroup e6AdIsCompactConnectedSimpleLieGroup ∧
    0 < afOneLoopStep13 E7AdjointCompactGroup e7AdIsCompactConnectedSimpleLieGroup :=
  ⟨g2_dim14_killingRatio_and_rate.2.1,
   f4_dim52_killingRatio_and_rate.2.1,
   e6Ad_dim78_killingRatio_and_rate.2.1,
   e7Ad_dim133_killingRatio_and_rate.2.1,
   g2_dim14_killingRatio_and_rate.2.2.1,
   f4_dim52_killingRatio_and_rate.2.2.1,
   e6Ad_dim78_killingRatio_and_rate.2.2.1,
   e7Ad_dim133_killingRatio_and_rate.2.2.1⟩

/-- **K3:** the labels of the four data, and the trivial centres of the four groups. -/
theorem k3_labels_of_the_data_and_trivial_centres :
    g2IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 ∧
    f4IsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 1 ∧
    e6AdIsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 3 ∧
    e7AdIsCompactConnectedSimpleLieGroup.quotientDatum.pi1Order = 2 ∧
    g2IsCompactConnectedSimpleLieGroup.quotientDatum.centerOrder = 1 ∧
    f4IsCompactConnectedSimpleLieGroup.quotientDatum.centerOrder = 1 ∧
    e6AdIsCompactConnectedSimpleLieGroup.quotientDatum.centerOrder = 1 ∧
    e7AdIsCompactConnectedSimpleLieGroup.quotientDatum.centerOrder = 1 ∧
    Subgroup.center G2CompactGroup = ⊥ ∧
    Subgroup.center F4CompactGroup = ⊥ ∧
    Subgroup.center E6AdjointCompactGroup = ⊥ ∧
    Subgroup.center E7AdjointCompactGroup = ⊥ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    g2CompactGroup_center_eq_bot, f4CompactGroup_center_eq_bot,
    e6AdCompactGroup_center_eq_bot, e7AdCompactGroup_center_eq_bot⟩

/-- **K4:** the large-field bound of `wilsonProb4D` on the construction of dimension `52`. -/
theorem k4_f4_evenBox_wilsonProb4D_largeField :
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D F4CompactGroup f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ (52 : ℝ) -
              f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 416 * Real.exp (-(β * δ)) :=
  f4_dim52_killingRatio_and_rate.2.2.2

/-- **K5:** normal subgroups, the chain of subalgebras, and the refusal of the abelian algebra. -/
theorem k5_normal_subgroups_chain_and_abelian_refusal :
    (∀ N : Subgroup G2CompactGroup, N.Normal → N = ⊥ ∨ N = ⊤) ∧
    (∀ N : Subgroup E7AdjointCompactGroup, N.Normal → N = ⊥ ∨ N = ⊤) ∧
    f4Subalgebra ≤ e6Subalgebra ∧ e6Subalgebra ≤ e7Subalgebra ∧
    (∀ d : ℕ, ¬ ∃ x y : AbelianLieAlg d, ⁅x, y⁆ ≠ 0) :=
  ⟨g2CompactGroup_normal_dichotomy, e7AdCompactGroup_normal_dichotomy,
    f4Subalgebra_le_e6Subalgebra, e6Subalgebra_le_e7Subalgebra, abelian_lieAlgebra_refused⟩

end Aperanton.AdjointCompactSimpleGroup4DProbe
