/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.ClassicalSpAndSpinGroups4D

/-!
# Known-Answer Verification Probe (`K1`–`K5`) for `Aperanton.ClassicalSpAndSpinGroups4D`

Serves `DOCS/III-CLAY-PHASE0-GATE0-AND-CLASSICAL-SP-SPIN-GROUPS-4D-PREREGISTRATION.md` (§3,
`K1`–`K5`) and
`DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md` (§2):

1. `K1` (`k1_classical_center_orders`): Exact center orders `(2, 4, 2, 1, 1, 2)` across
   `(Spin(5), Spin(10), Ss(8), PSp(2), PSO(8), SU(4) / ℤ_2)`.
2. `K2` (`k2_spin10_chiral_weyl_vs_spin8_half_spinor`): `Spin4k2Group 2` (`Spin(10) ≤ U(16)`) is
   simultaneously subspace-irreducible and faithful on its `16`-dimensional chiral Weyl spinor
   `S_+`, whereas `Spin4kGroup 2` (`Spin(8)`) has order-`2` representation kernel on `S_+`.
3. `K3` (`k3_spin5_and_sp2_invariants`): `Spin(5)` (`SpinOddGroup 2`) and `Sp(2)` (`SpGroup 2`)
   both satisfy `lieDim = 10`, `|Z| = 2`, and `pi1Order = 1`.
4. `K4` (`k4_spin10_evenBox_plaquette_largeField`): Even-box 4D `wilsonProb4D` single-plaquette
   large-field bound on `Spin4k2Group 2` (`8 * (spinDodd 2).lieDim = 360`) for `1 ≤ β`.
5. `K5` (`k5_universal_cover_kernel_orders_and_refusals`): Universal-cover surjections with exact
   kernel orders `(1, 3, 2, 4, 2)` on `(Sp(3), SU(6) / ℤ_3, Ss(8), PSO(10), PSp(3))`, full
   `13`-family classical synthesis, abelian `SO(2)` refusal, and exceptional-tag exclusion.

## Attribution & Scope (`W = 0`, Law 51 Candor)

Classical compact Lie group invariants and spinor representations carry `W = 0`. None of `(UNB)`,
`hoffB`, `hv_floor`, `hrot`, `hUrsell4_lb`, or the 4D continuum Yang–Mills mass gap is proved here.
-/

set_option autoImplicit false

namespace Aperanton.ClassicalSpAndSpinGroups4DProbe

open MeasureTheory Aperanton Aperanton.LatticeGaugeModel4D Aperanton.AllCompactSimpleLieGroups
open Aperanton.ClayYangMillsDefs Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.ClassicalSpAndSpinGroups4D

/-- **K1 (`k1_classical_center_orders`):** Exact center orders `(2, 4, 2, 1, 1, 2)` across
`(Spin(5), Spin(10), Ss(8), PSp(2), PSO(8), SU(4) / ℤ_2)`. -/
theorem k1_classical_center_orders :
    Nat.card (Subgroup.center (SpinOddGroup 2)) = 2 ∧
    Nat.card (Subgroup.center (Spin4k2Group 2)) = 4 ∧
    Nat.card (Subgroup.center (SemiSpin4kGroup 2)) = 2 ∧
    Nat.card (Subgroup.center (PSpGroup 2)) = 1 ∧
    Nat.card (Subgroup.center (PSOGroup 8)) = 1 ∧
    Nat.card (Subgroup.center (SUNQuotientGroup 3 2)) = 2 :=
  ⟨(spinOddIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   spin4k2_center_card 2 (by decide),
   (semiSpin4kIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   (pspIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   (psoDevenIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   (sunQuotIsCompactConnectedSimpleLieGroup 3 2 (by decide) (by decide) (by decide)).hCenter_card⟩

/-- **K2 (`k2_spin10_chiral_weyl_vs_spin8_half_spinor`):** `Spin(10)` (`Spin4k2Group 2`) acts both
irreducibly and faithfully on `16`-dimensional chiral Weyl `S_+`, whereas `Spin(8)`
(`Spin4kGroup 2`) has a `2`-element central kernel in `semiSpin4kCover 2` (`S_+` unfaithful). -/
theorem k2_spin10_chiral_weyl_vs_spin8_half_spinor :
    IsSubspaceIrreducible (spin4k2WeylCarrier 2 (by decide)).rep ∧
    Function.Injective (spin4k2FaithfulGaugeCarrier 2 (by decide)).rep.ρ ∧
    Nat.card (semiSpin4kCover 2).ker = 2 ∧
    ¬ Function.Injective (spin4kHalfSpinPlusCarrier 2 (by decide)).rep.ρ := by
  refine ⟨(spin4k2WeylCarrier 2 (by decide)).subspace_irred,
    (spin4k2FaithfulGaugeCarrier 2 (by decide)).faithful,
    (semiSpin4kCover_ker_spec 2 (by decide)).2, ?_⟩
  intro hinj
  have hker_card := (semiSpin4kCover_ker_spec 2 (by decide)).2
  have hsub : Subsingleton (semiSpin4kCover 2).ker :=
    ⟨fun a b ↦ Subtype.ext <| hinj <| by
      have ha : a.1 ∈ spin4kPlusKer 2 :=
        (QuotientGroup.ker_mk' (spin4kPlusKer 2)) ▸ a.2
      have hb : b.1 ∈ spin4kPlusKer 2 :=
        (QuotientGroup.ker_mk' (spin4kPlusKer 2)) ▸ b.2
      have hd : spin4kPlusKer 2 = repKer (spin4kHalfSpinPlusCarrier 2 (by decide)).rep :=
        dite_eq_left (by decide)
      rw [hd] at ha hb
      have ha1 : (spin4kHalfSpinPlusCarrier 2 (by decide)).rep.ρ a.1 = 1 :=
        congrArg Subtype.val ha
      have hb1 : (spin4kHalfSpinPlusCarrier 2 (by decide)).rep.ρ b.1 = 1 :=
        congrArg Subtype.val hb
      exact ha1.trans hb1.symm⟩
  have hle1 : Nat.card (semiSpin4kCover 2).ker ≤ 1 := by
    have := hsub
    exact Nat.card_unique.le
  omega

/-- **K3 (`k3_spin5_and_sp2_invariants`):** `Spin(5)` (`SpinOddGroup 2`) and `Sp(2)` (`SpGroup 2`)
share root Lie dimension `10`, center order `2`, and fundamental-group order `1`.

Read at its proof (2026-11-22): the two conjuncts on `root.lieDim` and the two on `pi1Order` are
proved by `rfl`. They are reads of the datum chosen in the construction (a table entry and a label),
not facts about the groups. The two conjuncts that are facts about the groups are the orders of the
centres. -/
theorem k3_spin5_and_sp2_invariants :
    (spinOddIsCompactConnectedSimpleLieGroup 2 (by decide)).quotientDatum.root.lieDim = 10 ∧
    (spIsCompactConnectedSimpleLieGroup 2 (by decide)).quotientDatum.root.lieDim = 10 ∧
    Nat.card (Subgroup.center (SpinOddGroup 2)) = 2 ∧
    Nat.card (Subgroup.center (SpGroup 2)) = 2 ∧
    (spinOddIsCompactConnectedSimpleLieGroup 2 (by decide)).quotientDatum.pi1Order = 1 ∧
    (spIsCompactConnectedSimpleLieGroup 2 (by decide)).quotientDatum.pi1Order = 1 :=
  ⟨rfl, rfl,
   (spinOddIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   (spIsCompactConnectedSimpleLieGroup 2 (by decide)).hCenter_card,
   rfl, rfl⟩

/-- **K4 (`k4_spin10_evenBox_plaquette_largeField`):** Concrete `Spin(10)` (`Spin4k2Group 2`,
`8 * 45 = 360`) four-even torus `wilsonProb4D` single-plaquette large-field bound for `1 ≤ β`.

Read at its proof (2026-11-22): `8 * lieDim = 360` is arithmetic on the table of families (`rfl`).
The exponent of the bound is `8 * simpleLieDim`, the rank of the tangent space of the matrix range,
and no theorem here says that this rank is `45`: the number `360` and the exponent of the bound are
not tied to each other by this known answer. -/
theorem k4_spin10_evenBox_plaquette_largeField :
    8 * (CompactSimpleGaugeFamily.spinDodd 2 (by decide)).lieDim = 360 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D (Spin4k2Group 2)
            (spin4k2IsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq β N
            {U | δ ≤ ((spin4k2IsCompactConnectedSimpleLieGroup 2 (by decide)).repDim : ℝ) -
              (spin4k2IsCompactConnectedSimpleLieGroup 2 (by decide)).carrier.wilsonPlaq
                (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ (8 * simpleLieDim (spin4k2IsCompactConnectedSimpleLieGroup 2 (by decide))) *
            Real.exp (-(β * δ)) :=
  ⟨rfl, spin4k2_plaquette_largeField_sharp_evenBox 2 (by decide)⟩

/-- **K5 (`k5_universal_cover_kernel_orders_and_refusals`):** Universal-cover kernel orders
`(1, 3, 2, 4, 2)` on `(Sp(3), SU(6) / ℤ_3, Ss(8), PSO(10), PSp(3))`, full `13`-family classical
realization, abelian `SO(2)` refusal, and exceptional-tag exclusion.

Read at its proof (2026-11-22): the five `pi1Order` conjuncts and the two `isClassicalFamily`
conjuncts are reads of the table of families (`rfl`). The facts about groups are the refusal of
`SO(2)` and, inside the last conjunct, `Nat.card π.ker = F.pi1Order` for the covers constructed in
the module. In that conjunct `L_sc.quotientDatum.pi1Order = 1` is a label: no instance
`SimplyConnectedSpace` is proved for any of the covers. -/
theorem k5_universal_cover_kernel_orders_and_refusals :
    (CompactSimpleGaugeFamily.sp 3 (by decide)).pi1Order = 1 ∧
    (CompactSimpleGaugeFamily.suQuot 5 3 (by decide) (by decide) (by decide)).pi1Order = 3 ∧
    (CompactSimpleGaugeFamily.ssDeven 2 (by decide)).pi1Order = 2 ∧
    (CompactSimpleGaugeFamily.psoDodd 2 (by decide)).pi1Order = 4 ∧
    (CompactSimpleGaugeFamily.psp 3 (by decide)).pi1Order = 2 ∧
    IsEmpty (IsCompactConnectedSimpleLieGroup (SONGroup 2)) ∧
    isClassicalFamily CompactSimpleGaugeFamily.g2 = false ∧
    isClassicalFamily CompactSimpleGaugeFamily.e8 = false ∧
    (∀ (F : CompactSimpleGaugeFamily), isClassicalFamily F = true →
      ∃ (G_F : Type) (_ : Group G_F) (_ : TopologicalSpace G_F) (_ : IsTopologicalGroup G_F)
        (_ : CompactSpace G_F) (_ : T2Space G_F) (_ : SecondCountableTopology G_F)
        (_ : MeasurableSpace G_F) (_ : BorelSpace G_F)
        (L_F : IsCompactConnectedSimpleLieGroup G_F)
        (_ : FaithfulGaugeCarrier G_F F.faithfulRepDim)
        (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
        (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
        (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
        (L_sc : IsCompactConnectedSimpleLieGroup G_sc) (d_sc : ℕ)
        (_ : FaithfulGaugeCarrier G_sc d_sc)
        (π : G_sc →* G_F),
        L_F.quotientDatum = F.toCentralQuotientDatum ∧
        L_sc.quotientDatum.root = F.rootType ∧
        L_sc.quotientDatum.pi1Order = 1 ∧
        Continuous π ∧
        Function.Surjective π ∧
        π.ker ≤ Subgroup.center G_sc ∧
        Nat.card π.ker = F.pi1Order ∧
        Measure.map π (probHaar G_sc) = probHaar G_F) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   so2_not_compactConnectedSimpleLieGroup, rfl, rfl,
   classical13_universal_cover_and_faithful_complete⟩

end Aperanton.ClassicalSpAndSpinGroups4DProbe
