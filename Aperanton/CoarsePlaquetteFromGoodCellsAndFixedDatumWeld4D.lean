/-
  Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
  A coarse plaquette whose cell and whose two forward neighbour cells are not bad has a deficit
  at most `64 δ_f + 24 δ_w`; so a region whose 2-collar holds no bad cell meets the two
  hypotheses of the joint conditional weight of root 926 (small coarse plaquettes, flat ring).
-/
import Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

/-!
# The coarse plaquette of a block with good cells, and the fixed datum of the joint weight

WHAT IT BINDS. The fine and the coarse field of one block step: the plaquette holonomies of
both, the corner paths `longTwoStep` of the coarse links, the plaquettes `cellPlaqFinset` of a
cell, root 852's bad cell event `cellBadStepEvent`; and, through root 926, the density
`stapledBlockKer * wilsonBoltzmann4D` of the block step at a fixed coarse field in the
one-rung conditional mean `stepSetCondExpect` over the non-tree fine links of a region.

WHAT THE MODULE PROVES.

* (`CPG0`) `deficit_conj_eq`, `deficit_conj_inv_eq`: the deficit is unchanged by a conjugation.
  `orientedPlaqHol4D_cell_deficit_le`: in a cell whose 96 plaquettes have a deficit at most
  `δ_f`, the oriented plaquette of every pair of distinct directions at every site of the
  block has a deficit at most `δ_f`.
* (`CPG1`) `cornerLoop22_deficit_le`, THE 2-BY-2 CORNER LOOP: in such a cell the loop of the four
  corner paths at the block origin, in the plane of two distinct directions, has a deficit at
  most `16 δ_f`.
* (`CPG2`) `coarsePlaquette_deficit_le_of_cell`: if moreover the four coarse links of a coarse
  plaquette are within `δ_w` of their corner paths, the coarse plaquette has a deficit at most
  `64 δ_f + 24 δ_w`. `simple_coarsePlaquette_deficit_le_of_goodCells`: so for a compact
  connected simple Lie group, when the cell of the plaquette and its two forward neighbour
  cells are not in `cellBadStepEvent`; in the contrapositive form
  `exists_badCell_of_coarsePlaquette_deficit_gt`: A COARSE PLAQUETTE OF DEFICIT ABOVE
  `64 δ_f + 24 δ_w` FORCES A BAD CELL among those three, at every fine configuration.
* (`CPG3`) `coarsePlaquettes_le_of_goodCells_collar`: if no cell of the 2-collar of a region is
  bad at `(δ_f, δ_w)`, the coarse plaquettes at the blocks of the region's 1-collar have a
  deficit at most `64 δ_f + 24 δ_w`.
* (`CPG4`) `simple_jointRough_stepSetCondExpect_prod_le_pow_of_goodCells`, THE WELD: at a pair
  of a coarse field and a fine configuration with no bad cell at `(δ_f', δ_w')` in the
  2-collar of the region, the one-rung conditional mean of the product of the rough functions
  of at least one group (groups pairwise disjoint, of at most `g` cells) is at most `p^k`,
  with `T = 64 δ_f' + 24 δ_w'` and `ε' = 284 δ_f' + 4 δ_w'` in the bound of root 926.

THE DOMAIN OF THE THEOREMS. (`CPG0`) to (`CPG2`), first statement: every group with a topology,
every continuous unitary representation, every pair of lattices `Nf = 2 Nc`, real `δ_f`,
`δ_w`. The rest: every compact connected simple Lie group with its matrix carrier, every
doubled 4D torus, every region; in (`CPG4`) the conditions of root 926 and `δ_f' ≥ 0`,
`δ_w' ≥ 0`.
-/

set_option autoImplicit false

namespace Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

open MeasureTheory Set Filter Topology Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SingleBlockStepChartConditionalLawAndZeroSharpnessBed4D
open Aperanton.ToronSmallPlaquetteCurvedStapledMidpointAndYmDipoleMGF4D
open Aperanton.CanonicalCoarseChartCoverAndPeierlsWireLargeFieldMGF4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.PyramidFinestSliceIntegratedWeight4D
open Aperanton.OneRungNonTreeSetMeanIsTreeGaugeRegionalMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D
open Aperanton.RegionalBlockStepDensityRatioAndConditionalWeight4D
open Aperanton.BadCellSetPeierlsBoundAtReferencePatch4D
open Aperanton.CanonicalReferencePatchCostAndFlatCollarPeierlsBound4D
open Aperanton.JointBadCellsConditionalWeightAtFlatRing4D

noncomputable section

/-! ## Section 0 (`CPG0`). Conjugation and the oriented plaquettes of a cell -/

/-- The deficit is unchanged by a conjugation. -/
theorem deficit_conj_eq {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h * u * h⁻¹) = (d : ℝ) - charPlaq G R u := by
  rw [charPlaq_conj G R h u]

/-- The deficit is unchanged by a conjugation with the inverse. -/
theorem deficit_conj_inv_eq {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    (d : ℝ) - charPlaq G R (h⁻¹ * u * h) = (d : ℝ) - charPlaq G R u := by
  have heq : h⁻¹ * u * h = h⁻¹ * u * (h⁻¹)⁻¹ := by group
  rw [heq, charPlaq_conj G R h⁻¹ u]

/-- **`CPG0` (`orientedPlaqHol4D_cell_deficit_le`).** In a cell whose plaquettes have a deficit at
    most `δ_f`, the oriented plaquette of two distinct directions at every site of the block has
    a deficit at most `δ_f`. -/
theorem orientedPlaqHol4D_cell_deficit_le
    {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (ξ : Fin 4 → Bool) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) -
      charPlaq G R (orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν) ≤ δ_f := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let q₀ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(μ, ν), hlt⟩)
    have hmem : q₀ ∈ cellPlaqFinset (Nf := Nf) z :=
      Finset.mem_image.mpr ⟨(ξ, ⟨(μ, ν), hlt⟩), Finset.mem_univ _, rfl⟩
    exact hU_cell q₀ hmem
  · let q₁ : Plaquette4D Nf := (blockSite4D (Nf := Nf) z ξ, ⟨(ν, μ), hgt⟩)
    have hinv : orientedPlaqHol4D U (blockSite4D (Nf := Nf) z ξ) μ ν =
        (plaquetteHolonomy4D U q₁)⁻¹ := by
      unfold orientedPlaqHol4D plaquetteHolonomy4D; dsimp only [q₁]; group
    rw [hinv, charPlaq_inv G R]
    exact hU_cell q₁ (Finset.mem_image.mpr ⟨(ξ, ⟨(ν, μ), hgt⟩), Finset.mem_univ _,
      rfl⟩)

private lemma shiftSite4D_blockSite4D_false_cpg {Nc Nf : Fin 4 → ℕ}
    (z : Site4D Nc) {ξ : Fin 4 → Bool} {ν : Fin 4} (hξ : ξ ν = false) :
    shiftSite4D (blockSite4D (Nf := Nf) z ξ) ν =
      blockSite4D (Nf := Nf) z (Function.update ξ ν true) := by
  funext ρ
  by_cases h : ρ = ν
  · subst h; simp [shiftSite4D, blockSite4D, fineOffset, boolStep, hξ]
  · simp [shiftSite4D, blockSite4D, fineOffset, h]

private lemma condStepSite_shift_shift_comm_cpg {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (μ ν : Fin 4) (b : Bool) :
    condStepSite (shiftSite4D (shiftSite4D y μ) μ) ν b =
      shiftSite4D (shiftSite4D (condStepSite y ν b) μ) μ := by
  cases b
  · rfl
  · dsimp only [condStepSite, Bool.cond_true]
    funext α
    by_cases hμ : α = μ <;> by_cases hν : α = ν
    · subst hμ; subst hν; simp [shiftSite4D]
    · subst hμ; simp [shiftSite4D, hν]
    · subst hν; simp [shiftSite4D, hμ]
    · simp [shiftSite4D, hμ, hν]

private lemma shift2_dblSite4D_cpg
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) (μ : Fin 4) :
    shiftSite4D (shiftSite4D (dblSite4D (Nf := Nf) z) μ) μ =
      dblSite4D (Nf := Nf) (shiftSite4D z μ) := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, dblSite4D, Function.update_self]
    set s : ℕ := (z ρ).val + 1
    have hval_add : (z ρ + 1).val = s % Nc ρ := by
      rcases eq_or_ne (Nc ρ) 1 with h1 | hne1
      · have hz0 : (z ρ + 1).val = 0 := by have := ZMod.val_lt (z ρ + 1); omega
        rw [hz0, h1, Nat.mod_one]
      · have hpos : 0 < Nc ρ := Nat.pos_of_ne_zero (NeZero.ne (Nc ρ))
        have : Fact (1 < Nc ρ) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one]
    rw [hval_add]
    have hdiv : s % Nc ρ + Nc ρ * (s / Nc ρ) = s := Nat.mod_add_div s (Nc ρ)
    have hmul : 2 * (s % Nc ρ) + Nf ρ * (s / Nc ρ) = 2 * (z ρ).val + 1 + 1 := by
      rw [hNf ρ]
      have h2 : 2 * (s % Nc ρ) + 2 * Nc ρ * (s / Nc ρ) =
          2 * (s % Nc ρ + Nc ρ * (s / Nc ρ)) := by ring
      rw [h2, hdiv]; dsimp [s]; ring
    have hcast := congrArg (fun k : ℕ ↦ (k : ZMod (Nf ρ))) hmul
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
    linear_combination -hcast
  · simp [shiftSite4D, dblSite4D, h]

/-! ## Section 1 (`CPG1`). The 2-by-2 corner loop of a cell -/

/-- **`CPG1` (`cornerLoop22_deficit_le`).** THE 2-BY-2 CORNER LOOP: in a cell whose plaquettes
    have a deficit at most `δ_f`, the loop of the four corner paths at the block origin in the
    plane of two distinct directions has a deficit at most `16 δ_f`. -/
theorem cornerLoop22_deficit_le {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {z : Site4D Nc} {δ_f : ℝ}
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) z,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) - charPlaq G R
      (longTwoStep U (dblSite4D (Nf := Nf) z) μ *
          longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D z μ)) ν *
          (longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D z ν)) μ)⁻¹ *
        (longTwoStep U (dblSite4D (Nf := Nf) z) ν)⁻¹) ≤ 16 * δ_f := by
  have hne_symm : ν ≠ μ := hne.symm
  let x0 := dblSite4D (Nf := Nf) z
  let x2μ := dblSite4D (Nf := Nf) (shiftSite4D z μ)
  let x2ν := dblSite4D (Nf := Nf) (shiftSite4D z ν)
  have hx2μ : shiftSite4D (shiftSite4D x0 μ) μ = x2μ := shift2_dblSite4D_cpg hNf z μ
  have hx2ν : shiftSite4D (shiftSite4D x0 ν) ν = x2ν := shift2_dblSite4D_cpg hNf z ν
  let L1 := longTwoStep U x0 μ
  let L2 := longTwoStep U x2μ ν
  let L3 := longTwoStep U x2ν μ
  let L4 := longTwoStep U x0 ν
  let xν := shiftSite4D x0 ν
  let M := longTwoStep U xν μ
  let ζ0 : Fin 4 → Bool := fun _ ↦ false
  have hx0 : x0 = blockSite4D (Nf := Nf) z ζ0 := (blockSite4D_zeroParity z).symm
  have hxμ : shiftSite4D x0 μ = blockSite4D (Nf := Nf) z (Function.update ζ0 μ true) := by
    rw [hx0]
    exact shiftSite4D_blockSite4D_false_cpg z rfl
  have hxν : xν = blockSite4D (Nf := Nf) z (Function.update ζ0 ν true) := by
    change shiftSite4D x0 ν = _
    rw [hx0]
    exact shiftSite4D_blockSite4D_false_cpg z rfl
  have hxνμ : shiftSite4D xν μ =
      blockSite4D (Nf := Nf) z (Function.update (Function.update ζ0 ν true) μ true) := by
    rw [hxν]
    refine shiftSite4D_blockSite4D_false_cpg z ?_
    simp only [ζ0, Function.update_of_ne hne]
  have hcomm2 : shiftSite4D (shiftSite4D xν μ) μ = shiftSite4D x2μ ν := by
    rw [← hx2μ]
    have h := condStepSite_shift_shift_comm_cpg x0 μ ν true
    dsimp only [condStepSite, Bool.cond_true] at h
    exact h.symm
  let Q1 := (U (x0, ν) * M * (U (x2μ, ν))⁻¹)⁻¹ * L1
  let Q2 := (U (xν, ν) * L3 * (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * M
  have hQ1 : (d : ℝ) - charPlaq G R Q1 ≤ 4 * δ_f := by
    have hl1 := lasso_two_step_wire_ratio_eq U x0 (μ := μ) (ν := ν) true
      (fun _ ↦ hne_symm)
    dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl1
    rw [hx2μ] at hl1
    simp only [↓reduceIte] at hl1
    change (d : ℝ) - charPlaq G R
      ((U (x0, ν) * longTwoStep U (shiftSite4D x0 ν) μ *
        (U (x2μ, ν))⁻¹)⁻¹ * longTwoStep U x0 μ) ≤ 4 * δ_f
    rw [hl1]
    have hm := deficit_mul_le R
      ((U (shiftSite4D x0 μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D x0 μ) μ ν *
        U (shiftSite4D x0 μ, μ))
      (L1⁻¹ * orientedPlaqHol4D U x0 μ ν * L1)
    rw [deficit_conj_inv_eq R, deficit_conj_inv_eq R] at hm
    have hp1 : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U (shiftSite4D x0 μ) μ ν) ≤
        δ_f := by
      rw [hxμ]
      exact orientedPlaqHol4D_cell_deficit_le R hU_cell _ hne
    have hp2 : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U x0 μ ν) ≤ δ_f := by
      rw [hx0]
      exact orientedPlaqHol4D_cell_deficit_le R hU_cell _ hne
    linarith
  have hQ2 : (d : ℝ) - charPlaq G R Q2 ≤ 4 * δ_f := by
    have hl2 := lasso_two_step_wire_ratio_eq U xν (μ := μ) (ν := ν) true
      (fun _ ↦ hne_symm)
    dsimp only [condStepSite, condStepHol, Bool.cond_true] at hl2
    rw [hx2ν, hcomm2] at hl2
    simp only [↓reduceIte] at hl2
    change (d : ℝ) - charPlaq G R
      ((U (xν, ν) * longTwoStep U x2ν μ *
        (U (shiftSite4D x2μ ν, ν))⁻¹)⁻¹ * longTwoStep U xν μ) ≤ 4 * δ_f
    rw [hl2]
    have hm := deficit_mul_le R
      ((U (shiftSite4D xν μ, μ))⁻¹ * orientedPlaqHol4D U (shiftSite4D xν μ) μ ν *
        U (shiftSite4D xν μ, μ))
      (M⁻¹ * orientedPlaqHol4D U xν μ ν * M)
    rw [deficit_conj_inv_eq R, deficit_conj_inv_eq R] at hm
    have hp1 : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U (shiftSite4D xν μ) μ ν) ≤
        δ_f := by
      rw [hxνμ]
      exact orientedPlaqHol4D_cell_deficit_le R hU_cell _ hne
    have hp2 : (d : ℝ) - charPlaq G R (orientedPlaqHol4D U xν μ ν) ≤ δ_f := by
      rw [hxν]
      exact orientedPlaqHol4D_cell_deficit_le R hU_cell _ hne
    linarith
  have hP_id : L1⁻¹ * (L1 * L2 * L3⁻¹ * L4⁻¹) * L1 =
      (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) * Q1 := by
    dsimp only [Q1, Q2, L2, L4, xν]
    unfold longTwoStep
    group
  change (d : ℝ) - charPlaq G R (L1 * L2 * L3⁻¹ * L4⁻¹) ≤ 16 * δ_f
  rw [← deficit_conj_inv_eq R L1 (L1 * L2 * L3⁻¹ * L4⁻¹), hP_id]
  have hm := deficit_mul_le R (U (x2μ, ν) * Q2 * (U (x2μ, ν))⁻¹) Q1
  rw [deficit_conj_eq R] at hm
  linarith

/-! ## Section 2 (`CPG2`). The coarse plaquette of a block with good cells -/

/-- **`CPG2` (`coarsePlaquette_deficit_le_of_cell`).** If the plaquettes of the cell of a coarse
    plaquette have a deficit at most `δ_f` and its four coarse links are within `δ_w` of their
    corner paths, the coarse plaquette has a deficit at most `64 δ_f + 24 δ_w`. -/
theorem coarsePlaquette_deficit_le_of_cell {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {U : Link4D Nf → G} {V : Link4D Nc → G} {δ_f δ_w : ℝ} (pc : Plaquette4D Nc)
    (hU_cell : ∀ q ∈ cellPlaqFinset (Nf := Nf) pc.1,
      (d : ℝ) - charPlaq G R (plaquetteHolonomy4D U q) ≤ δ_f)
    (hw1 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) pc.1) pc.2.1.1)⁻¹ * V (pc.1, pc.2.1.1)) ≤ δ_w)
    (hw2 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D pc.1 pc.2.1.1)) pc.2.1.2)⁻¹ *
        V (shiftSite4D pc.1 pc.2.1.1, pc.2.1.2)) ≤ δ_w)
    (hw3 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D pc.1 pc.2.1.2)) pc.2.1.1)⁻¹ *
        V (shiftSite4D pc.1 pc.2.1.2, pc.2.1.1)) ≤ δ_w)
    (hw4 : (d : ℝ) - charPlaq G R
      ((longTwoStep U (dblSite4D (Nf := Nf) pc.1) pc.2.1.2)⁻¹ * V (pc.1, pc.2.1.2)) ≤ δ_w) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D V pc) ≤ 64 * δ_f + 24 * δ_w := by
  let z := pc.1
  let μ := pc.2.1.1
  let ν := pc.2.1.2
  have hne : μ ≠ ν := ne_of_lt pc.2.2
  let L1 := longTwoStep U (dblSite4D (Nf := Nf) z) μ
  let L2 := longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D z μ)) ν
  let L3 := longTwoStep U (dblSite4D (Nf := Nf) (shiftSite4D z ν)) μ
  let L4 := longTwoStep U (dblSite4D (Nf := Nf) z) ν
  let P22 := L1 * L2 * L3⁻¹ * L4⁻¹
  have hP22_le : (d : ℝ) - charPlaq G R P22 ≤ 16 * δ_f :=
    cornerLoop22_deficit_le R hNf hU_cell hne
  let E1 := L1⁻¹ * V (z, μ)
  let E2 := L2⁻¹ * V (shiftSite4D z μ, ν)
  let E3 := L3⁻¹ * V (shiftSite4D z ν, μ)
  let E4 := L4⁻¹ * V (z, ν)
  have hE1 : (d : ℝ) - charPlaq G R E1 ≤ δ_w := hw1
  have hE2 : (d : ℝ) - charPlaq G R E2 ≤ δ_w := hw2
  have hE3 : (d : ℝ) - charPlaq G R E3 ≤ δ_w := hw3
  have hE4 : (d : ℝ) - charPlaq G R E4 ≤ δ_w := hw4
  have hV_id : plaquetteHolonomy4D V pc =
      ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)) *
        (P22 * (L4 * E4⁻¹ * L4⁻¹)) := by
    change V (z, μ) * V (shiftSite4D z μ, ν) *
        (V (shiftSite4D z ν, μ))⁻¹ * (V (z, ν))⁻¹ = _
    dsimp only [P22, E1, E2, E3, E4]
    group
  rw [hV_id]
  have hm_top := deficit_mul_le R
    ((L1 * E1 * L1⁻¹) * ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹))
    (P22 * (L4 * E4⁻¹ * L4⁻¹))
  have hm_l := deficit_mul_le R
    (L1 * E1 * L1⁻¹) ((L1 * L2) * (E2 * E3⁻¹) * (L1 * L2)⁻¹)
  have hm_r := deficit_mul_le R P22 (L4 * E4⁻¹ * L4⁻¹)
  rw [deficit_conj_eq R L1 E1,
    deficit_conj_eq R (L1 * L2) (E2 * E3⁻¹)] at hm_l
  rw [deficit_conj_eq R L4 E4⁻¹, charPlaq_inv G R E4] at hm_r
  have hm_23 := deficit_mul_le R E2 E3⁻¹
  rw [charPlaq_inv G R E3] at hm_23
  linarith

/-- **`CPG2` (`simple_coarsePlaquette_deficit_le_of_goodCells`).** For a compact connected simple
    Lie group: a coarse plaquette whose cell and whose two forward neighbour cells are not bad
    at `(δ_f, δ_w)` has a deficit at most `64 δ_f + 24 δ_w`. -/
theorem simple_coarsePlaquette_deficit_le_of_goodCells {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ}
    (V : Link4D Nc → G) (U : Link4D Nf → G) (pc : Plaquette4D Nc)
    (h1 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w pc.1)
    (h2 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.1))
    (h3 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.2)) :
    (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D V pc) ≤
      64 * δ_f + 24 * δ_w := by
  have hplaq : ∀ q ∈ cellPlaqFinset (Nf := Nf) pc.1,
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D U q) ≤ δ_f :=
    fun q hq ↦ by
      by_contra hcon
      exact h1 (Or.inl ⟨q, hq, (not_le.mp hcon).le⟩)
  have hwire : ∀ {y : Site4D Nc}, (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w y →
      ∀ ρ : Fin 4, (L.repDim : ℝ) - charPlaq G L.carrier.rep
        ((longTwoStep U (dblSite4D (Nf := Nf) y) ρ)⁻¹ * V (y, ρ)) ≤ δ_w :=
    fun {y} hy ρ ↦ by
      by_contra hcon
      exact hy (Or.inr ⟨ρ, (not_le.mp hcon).le⟩)
  exact coarsePlaquette_deficit_le_of_cell L.carrier.rep hNf pc hplaq
    (hwire h1 pc.2.1.1) (hwire h2 pc.2.1.2) (hwire h3 pc.2.1.1) (hwire h1 pc.2.1.2)

/-- **`CPG2` (`exists_badCell_of_coarsePlaquette_deficit_gt`).** A COARSE PLAQUETTE OF DEFICIT
    ABOVE `64 δ_f + 24 δ_w` FORCES A BAD CELL, at every fine configuration: its own cell or one
    of its two forward neighbour cells is bad at `(δ_f, δ_w)`. -/
theorem exists_badCell_of_coarsePlaquette_deficit_gt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ}
    (V : Link4D Nc → G) (U : Link4D Nf → G) (pc : Plaquette4D Nc)
    (hbig : 64 * δ_f + 24 * δ_w <
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D V pc)) :
    (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w pc.1 ∨
      (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.1) ∨
      (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.2) := by
  by_contra hcon
  have h1 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w pc.1 := fun h ↦ hcon (Or.inl h)
  have h2 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.1) :=
    fun h ↦ hcon (Or.inr (Or.inl h))
  have h3 : (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.2) :=
    fun h ↦ hcon (Or.inr (Or.inr h))
  have hle := simple_coarsePlaquette_deficit_le_of_goodCells L hNf V U pc h1 h2 h3
  linarith

/-! ## Section 3 (`CPG3`). The coarse plaquettes of a region whose 2-collar holds no bad cell -/

/-- **`CPG3` (`coarsePlaquettes_le_of_goodCells_collar`).** If no cell of the 2-collar of a region
    is bad at `(δ_f, δ_w)`, the coarse plaquettes at the blocks of the region's 1-collar have a
    deficit at most `64 δ_f + 24 δ_w`. -/
theorem coarsePlaquettes_le_of_goodCells_collar {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ}
    (Θ : Finset (Site4D Nc)) (V : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ y ∈ regCollarBlocks Nc 2 Θ, (V, U) ∉ cellBadStepEvent L hNf δ_f δ_w y)
    (p : Plaquette4D Nf) (hp : p ∈ regCollarPlaquettes hNf Θ) :
    (L.repDim : ℝ) - charPlaq G L.carrier.rep
      (plaquetteHolonomy4D V (fineBlock4D hNf p.1, p.2)) ≤ 64 * δ_f + 24 * δ_w := by
  have hp1 : fineBlock4D hNf p.1 ∈ regCollarBlocks Nc 1 Θ := (Finset.mem_filter.mp hp).2
  exact simple_coarsePlaquette_deficit_le_of_goodCells L hNf V U (fineBlock4D hNf p.1, p.2)
    (hgood _ (regCollarBlocks_mono Θ (by norm_num) hp1))
    (hgood _ (mem_regCollarBlocks_of_shift Θ (by norm_num) hp1 _))
    (hgood _ (mem_regCollarBlocks_of_shift Θ (by norm_num) hp1 _))

/-! ## Section 4 (`CPG4`). The weld: the joint weight on the good cells of the 2-collar -/

/-- **`CPG4` (`simple_jointRough_stepSetCondExpect_prod_le_pow_of_goodCells`).** THE WELD: at a
    pair of a coarse field and a fine configuration with no bad cell at `(δ_f', δ_w')` in the
    2-collar of the region, the one-rung conditional mean of the product of the rough functions
    of the groups is at most `p^k`, with `T = 64 δ_f' + 24 δ_w'` and `ε' = 284 δ_f' + 4 δ_w'`. -/
theorem simple_jointRough_stepSetCondExpect_prod_le_pow_of_goodCells {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Θ : Finset (Site4D Nc)) {ι : Type*} [Fintype ι]
    (Γ : ι → Finset (Site4D Nc)) (hΓ : ∀ i, Γ i ⊆ Θ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Γ i) (Γ j))
    {g : ℝ} (hg : ∀ i, ((Γ i).card : ℝ) ≤ g) (hcard : 1 ≤ Fintype.card ι)
    {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hMε : 4 * (L.repDim : ℝ) ^ 2 < ε * (M : ℝ) ^ 2)
    {θ τ : ℝ} (hθ : 0 < θ) (hθτ : θ * τ = 1)
    {δ_f' δ_w' : ℝ} (hδf' : 0 ≤ δ_f') (hδw' : 0 ≤ δ_w')
    (Vc : Link4D Nc → G) (U : Link4D Nf → G)
    (hgood : ∀ y ∈ regCollarBlocks Nc 2 Θ,
      (Vc, U) ∉ cellBadStepEvent L hNf δ_f' δ_w' y)
    (ρ : ι → (Link4D Nf → G) → ℝ) (hρ_m : ∀ i, Measurable (ρ i))
    (hρ0 : ∀ i U', 0 ≤ ρ i U') (hρ1 : ∀ i U', ρ i U' ≤ 1)
    (hρ_bad : ∀ i (U' : Link4D Nf → G),
      (∀ z ∈ Γ i, (Vc, U') ∉ cellBadStepEvent L hNf δ_f δ_w z) → ρ i U' = 0) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) L.carrier.wilsonPlaq a β
        (regNonTreeLinkSet hNf Θ) (fun U' ↦ ∏ i : ι, ρ i U') Vc U ≤
      (g * flatCollarPeierlsBound L.repDim a β θ τ ε (284 * δ_f' + 4 * δ_w')
          (64 * δ_f' + 24 * δ_w') (min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))) M
          (regActiveCoarseLinks Nc Θ).card (regCollarPlaquettes hNf Θ).card
          (Fintype.card (Subtype (regNonTreeLinkSet hNf Θ))) 0 *
        Real.exp (-(min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f))))) ^ Fintype.card ι :=
  simple_jointRough_stepSetCondExpect_prod_le_pow L hNf ha hβ Θ Γ hΓ hdisj hg hcard hδf hgap
    hM hMε hθ hθτ (by linarith) (by linarith) Vc U
    (coarsePlaquettes_le_of_goodCells_collar L hNf Θ Vc U hgood)
    (flatCollar_of_goodCells L hNf hδf' hδw' Θ Vc U fun y hy _ ↦ hgood y hy)
    ρ hρ_m hρ0 hρ1 hρ_bad

end

end Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D
