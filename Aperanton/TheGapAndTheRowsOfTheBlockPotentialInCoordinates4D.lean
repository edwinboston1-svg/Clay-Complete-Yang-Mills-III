/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D
/-!
# The gap and the rows of the block potential in coordinates

Namespace `Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field `V`, on a whole torus.
`coordPot L κ m a b V P A em w` is its potential at the configuration with the coordinates `w`:
`em j` is the cell of the coordinate `j` and its place in the exponential chart of this cell round
the reference `P`, the cells without a coordinate stay at `P`, and the cells of the set `A` count
the density of Haar measure of their chart. `termCells` are the cells that a term of the potential
reads, `MeanAtMost` bounds the mean energies of a term under its own weights, `termBound` is one
number for the second derivatives of all terms, and `hess` the table of the second derivatives.

## What it proves

1. `card_termCells_le`, `count_terms_le`: a term reads at most `810 L ^ 4` cells, and A CELL IS READ
   BY AT MOST `755` TERMS, whatever the side of the block and the size of the lattice are.
2. `sum_termPot`, `termPot_congr`, `contDiffAt_termPot`, `abs_second_derivative_term_le`: the
   potential is the sum of its terms, each reads its cells alone, is smooth, and has second
   derivatives of at most `termBound`.
3. `sum_sq_scatter`, `norm_scatter_le`: coordinates spread over the cells keep their squares.
4. `coordPot_gap`: THE GAP IN COORDINATES. In every direction that moves cells only near regular
   coarse sites the form of the second derivatives is at least `K / 4`, less a number of the group,
   times the square of the direction.
5. `coordPot_rows`: THE ROWS IN COORDINATES. The sum of the sizes of the second derivatives with one
   coordinate, each with the weight `exp (δ d)` for the distance `d`, is at most
   `755 * 810 L ^ 4 dim * termBound * exp (δ R)`, `R` the range of a term. Only the terms that read
   the cell of this coordinate are asked for their mean energy.

## The proof

The count of the terms that read a cell comes from the sums over the coarse sites, links and
plaquettes with the indicator of the cell as its number. The second derivative of the sum is the sum
of those of the terms; a term that does not read a cell has no entries with it.

## The row

These are the two properties, a gap and a fall, by which one ball of cells forgets what is beyond
it, for the potential of one block step over Wilson's weight with its normalisers.

## The constants at the values the hypotheses force

`K` of the order `κ L ^ (-14)` against `termBound` of the order `κ L ^ 4 log κ` at configurations
with small defects and `κ ^ 2 L ^ 8` at all others. AGAINST THE QUANTITY THEY STAND BESIDE: the rate
of the fall is the quotient of the gap and of the rows, a power of `1 / L`, in units of cells.

## The controls

No coordinate: both sides are zero. The forged claim takes the number of the terms that read a cell
to be one: a link is read by the plaquettes round it and by the coarse sites near it.

## The field it works towards

The gap and the fall of the potential of a ball of cells, which the exchange of outsides at every
level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2) (root 2935).

## The names it supplies

`StepTerm`; `cellsOf`; `termCells`; `frame_mem`; `link_mem`; `card_cellsOf_le`; `card_termCells_le`;
`one_le_cellSum`; `count_terms_le`; `termPot`; `sum_termPot`; `termPot_congr`; `two_le_infinity`;
`termPot_density_of_mem`; `termPot_density_of_notMem`; `contDiffAt_termPot`; `MeanAtMost`;
`termBound`; `abs_second_derivative_term_le`; `dim2`; `scatter`; `scatter_add`; `scatter_smul`;
`scatterLin`; `scatter_eq_zero`; `sq_entry`; `sum_sq_scatter`; `norm_scatter_le`;
`second_derivative_comp`; `coordPot`; `coordPot_eq_sum`; `contDiffAt_term`; `contDiffAt_coordPot`;
`coordPot_gap`; `termBound_nonneg`; `coordPot_rows`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every coarse
field and every reference; finitely many coordinates at different places; coordinates in the ball of
the radius `1 / 20`.
-/

set_option autoImplicit false

namespace Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D



noncomputable section

open MeasureTheory Filter Topology
open scoped Quaternion ContDiff
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (linkLaw coarseOf
  NearBlock cubeLinks blockWeight)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (card_cubeLinks_le_side)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  midBlock near_place)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm
  siteEnergy_congr siteNorm_congr linkLaw_congr)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.TwistedSecondDerivative4D (hess)
open Aperanton.TheSecondDerivativesOfAPotentialFromItsSecondDifferences4D
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac jacFormConst jacFormConst_nonneg)
open Aperanton.LieExpHaarJacobian4D (lieDimSubgroup)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
open Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
open Aperanton.ThePotentialOfOneBlockStepIsSmoothInTheExponentialCharts4D
open Aperanton.EveryTermOfTheBlockPotentialHasSecondDerivativesBoundedFromBothSides4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. The terms of the potential, and the cells that each of them reads -/

section Reads

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- THE TERMS of the potential of a block step: the plaquettes, the coarse sites, the coarse links,
the frames that are held, and the densities of the charts. -/
abbrev StepTerm (Nf Nc : Fin 4 → ℕ) : Type :=
  Plaquette4D Nf ⊕ Site4D Nc ⊕ Link4D Nc ⊕ Site4D Nf ⊕ StepCell Nf Nc

open Classical in
/-- The cells of a coarse site: its frames in its cube, and the links of the cube. -/
def cellsOf (L : ℕ) (y : Site4D Nc) : Finset (StepCell Nf Nc) :=
  (nearFine L y : Finset (Site4D Nf)).image (fun z ↦ (Sum.inr (y, z) : StepCell Nf Nc)) ∪
    (cubeLinks L y : Finset (Link4D Nf)).image fun e ↦ (Sum.inl e : StepCell Nf Nc)

open Classical in
/-- THE CELLS THAT A TERM READS. -/
def termCells (L : ℕ) : StepTerm Nf Nc → Finset (StepCell Nf Nc)
  | .inl p => {Sum.inl (p.1, p.2.1.1), Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2),
      Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1), Sum.inl (p.1, p.2.1.2)}
  | .inr (.inl y) => cellsOf L y
  | .inr (.inr (.inl ℓ)) => cellsOf L ℓ.1 ∪ cellsOf L (shiftSite4D ℓ.1 ℓ.2)
  | .inr (.inr (.inr (.inl x))) => {Sum.inr (coarseOf L x, x)}
  | .inr (.inr (.inr (.inr i))) => {i}

variable {L : ℕ}

omit [∀ μ, NeZero (Nc μ)] in
theorem frame_mem {y : Site4D Nc} {z : Site4D Nf} (hz : NearBlock L y z) :
    (Sum.inr (y, z) : StepCell Nf Nc) ∈ cellsOf L y := by
  classical
  unfold cellsOf
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, mem_nearFine.mpr hz, rfl⟩)

omit [∀ μ, NeZero (Nc μ)] in
theorem link_mem {y : Site4D Nc} {e : Link4D Nf} (he : e ∈ cubeLinks L y) :
    (Sum.inl e : StepCell Nf Nc) ∈ cellsOf L y := by
  classical
  unfold cellsOf
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

theorem card_cellsOf_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) : (cellsOf L y : Finset (StepCell Nf Nc)).card ≤ 405 * L ^ 4 := by
  classical
  have h1 : (nearFine L y : Finset (Site4D Nf)).card ≤ 81 * L ^ 4 := by
    exact_mod_cast card_nearFine_le (Nf := Nf) hL hNf y
  have h2 := card_cubeLinks_le_side hL hNf h4 y
  unfold cellsOf
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add (Finset.card_image_le.trans h1) (Finset.card_image_le.trans h2)).trans
    (le_of_eq (by ring))

/-- Every term reads at most `810 L ^ 4` cells. -/
theorem card_termCells_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (t : StepTerm Nf Nc) : (termCells L t).card ≤ 810 * L ^ 4 := by
  classical
  have L1 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL
  have h0 : ∀ k : ℕ, k ≤ 4 → k ≤ 810 * L ^ 4 := fun k hk ↦ hk.trans (by omega)
  rcases t with p | y | ℓ | x | i
  · exact h0 _ Finset.card_le_four
  · exact (card_cellsOf_le hL hNf h4 y).trans (Nat.mul_le_mul_right _ (by norm_num))
  · refine (Finset.card_union_le _ _).trans ?_
    exact (Nat.add_le_add (card_cellsOf_le hL hNf h4 _) (card_cellsOf_le hL hNf h4 _)).trans
      (le_of_eq (by ring))
  · exact h0 _ ((Finset.card_singleton _).le.trans (by norm_num))
  · exact h0 _ ((Finset.card_singleton _).le.trans (by norm_num))

omit [∀ μ, NeZero (Nc μ)] in
theorem one_le_cellSum {n : StepCell Nf Nc → ℝ} {i : StepCell Nf Nc} (hn : n i = 1)
    {y : Site4D Nc} (h : i ∈ cellsOf L y) : 1 ≤ cellSum L n y := by
  classical
  unfold cellsOf at h
  rw [← sq_siteNumber]
  rcases Finset.mem_union.mp h with h1 | h1
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
    have h2 := frame_le_siteNumber (n := n) (mem_nearFine.mp hz)
    rw [hn] at h2
    exact one_le_pow₀ h2
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
    have h2 := link_le_siteNumber (n := n) he
    rw [hn] at h2
    exact one_le_pow₀ h2

open Classical in
/-- **EVERY CELL IS READ BY AT MOST `755` TERMS**, whatever the side of the block and the size of
the lattice are. -/
theorem count_terms_le (i : StepCell Nf Nc) :
    (Finset.univ.filter fun t : StepTerm Nf Nc ↦ i ∈ termCells L t).card ≤ 755 := by
  obtain ⟨n, hn⟩ : ∃ n : StepCell Nf Nc → ℝ, n = Pi.single i 1 := ⟨_, rfl⟩
  have n1 : n i = 1 := by rw [hn, Pi.single_eq_same]
  have h0 : ∑ k, n k ^ 2 = 1 := by
    rw [hn]
    exact sum_sq_single i
  have hs := sum_cellSum_le (L := L) (n := n)
  rw [h0] at hs
  have p1 : ∑ p : Plaquette4D Nf, (if i ∈ termCells L (Sum.inl p : StepTerm Nf Nc) then
      (1 : ℝ) else 0) ≤ 24 := by
    refine (Finset.sum_le_sum fun p _ ↦ ?_).trans
      ((sum_plaqSum_le (n := n)).trans (by rw [h0, mul_one]))
    split_ifs with h
    · have k1 := sq_nonneg (n (Sum.inl (p.1, p.2.1.1)))
      have k2 := sq_nonneg (n (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2)))
      have k3 := sq_nonneg (n (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1)))
      have k4 := sq_nonneg (n (Sum.inl (p.1, p.2.1.2)))
      have h1 : i = Sum.inl (p.1, p.2.1.1) ∨ i = Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2) ∨
          i = Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1) ∨ i = Sum.inl (p.1, p.2.1.2) := by
        simpa only [termCells, Finset.mem_insert, Finset.mem_singleton] using h
      unfold plaqSum
      rcases h1 with h1 | h1 | h1 | h1
      all_goals
        have h2 := n1
        rw [h1] at h2
        have h3 := congrArg (fun u : ℝ ↦ u ^ 2) h2
        simp only [one_pow] at h3
        linarith only [k1, k2, k3, k4, h3]
    · exact plaqSum_nonneg p
  have p2 : ∑ y : Site4D Nc, (if i ∈ termCells L (Sum.inr (Sum.inl y) : StepTerm Nf Nc) then
      (1 : ℝ) else 0) ≤ 81 := by
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (hs.trans (by norm_num))
    split_ifs with h
    · exact one_le_cellSum n1 h
    · exact cellSum_nonneg y
  have p3 : ∑ ℓ : Link4D Nc, (if i ∈ termCells L (Sum.inr (Sum.inr (Sum.inl ℓ)) :
      StepTerm Nf Nc) then (1 : ℝ) else 0) ≤ 648 := by
    refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans
      ((le_of_eq (sum_two_ends fun y ↦ cellSum L n y)).trans (by linarith only [hs]))
    have k1 := cellSum_nonneg (L := L) (n := n) ℓ.1
    have k2 := cellSum_nonneg (L := L) (n := n) (shiftSite4D ℓ.1 ℓ.2)
    split_ifs with h
    · rcases Finset.mem_union.mp h with h1 | h1
      · linarith only [one_le_cellSum n1 h1, k2]
      · linarith only [one_le_cellSum n1 h1, k1]
    · exact add_nonneg k1 k2
  have p4 : ∑ x : Site4D Nf, (if i ∈ termCells L (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) :
      StepTerm Nf Nc) then (1 : ℝ) else 0) ≤ 1 := by
    rw [← Finset.natCast_card_filter]
    have h1 : (Finset.univ.filter fun x : Site4D Nf ↦
        i ∈ termCells L (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : StepTerm Nf Nc)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      have h2 := Finset.mem_singleton.mp (Finset.mem_filter.mp hu).2
      have h3 := Finset.mem_singleton.mp (Finset.mem_filter.mp hv).2
      exact congrArg Prod.snd (Sum.inr_injective (h2.symm.trans h3))
    exact_mod_cast h1
  have p5 : ∑ k : StepCell Nf Nc, (if i ∈ termCells L (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) :
      StepTerm Nf Nc) then (1 : ℝ) else 0) ≤ 1 := by
    rw [← Finset.natCast_card_filter]
    have h1 : (Finset.univ.filter fun k : StepCell Nf Nc ↦
        i ∈ termCells L (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))) : StepTerm Nf Nc)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      have h2 := Finset.mem_singleton.mp (Finset.mem_filter.mp hu).2
      have h3 := Finset.mem_singleton.mp (Finset.mem_filter.mp hv).2
      exact h2.symm.trans h3
    exact_mod_cast h1
  have key : ((Finset.univ.filter fun t : StepTerm Nf Nc ↦ i ∈ termCells L t).card : ℝ) ≤
      755 := by
    rw [Finset.natCast_card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    linarith only [p1, p2, p3, p4, p5]
  exact_mod_cast key

end Reads

/-! ## 2. The potential as the sum of its terms -/

section Terms

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

open Classical in
/-- THE TERMS OF THE POTENTIAL IN THE CHARTS round the configuration `P`; the cells of the set `A`
count the density of their chart. -/
def termPot (L : ℕ) (κ m a b : ℝ) (V : Link4D Nc → SU2Group) (P : StepCell Nf Nc → SU2Group)
    (A : Finset (StepCell Nf Nc)) : StepTerm Nf Nc → (StepCell Nf Nc → Tangent2) → ℝ
  | .inl p => fun z ↦
      κ * ‖quat (plaquetteHolonomy4D (fieldOf (chartPoint P z)) p) - 1‖ ^ 2
  | .inr (.inl y) => fun z ↦
      m * siteEnergy χ (cubeLinks L y) (fieldOf (chartPoint P z))
        (framesAt (framesOf (chartPoint P z)) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (fieldOf (chartPoint P z)))
  | .inr (.inr (.inl ℓ)) => fun z ↦
      -Real.log (linkLaw χ a L (blockWeight L) (fieldOf (chartPoint P z))
        (framesOf (chartPoint P z)) ℓ (V ℓ))
  | .inr (.inr (.inr (.inl x))) => fun z ↦
      b * ‖quat (framesOf (chartPoint P z) (coarseOf L x, x)) - 1‖ ^ 2
  | .inr (.inr (.inr (.inr i))) => fun z ↦
      if i ∈ A then negLogJac su2Subgroup isClosed_su2Subgroup (z i) else 0

variable {L : ℕ} {κ m a b : ℝ} {V : Link4D Nc → SU2Group} {P : StepCell Nf Nc → SU2Group}
  {A : Finset (StepCell Nf Nc)}

theorem sum_termPot (z : StepCell Nf Nc → Tangent2) :
    ∑ t, termPot L κ m a b V P A t z = stepPot L κ m a b V (chartPoint P z) +
      ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i) := by
  classical
  have h5 : ∑ i : StepCell Nf Nc, (if i ∈ A then
      negLogJac su2Subgroup isClosed_su2Subgroup (z i) else 0) =
        ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i) := Finset.sum_ite_mem_eq _ _
  rw [← h5, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  unfold stepPot stepPart
  simp only [termPot, Finset.mul_sum]
  ring

/-- **A TERM DEPENDS ONLY ON THE CELLS THAT IT READS.** -/
theorem termPot_congr (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (t : StepTerm Nf Nc) {z z' : StepCell Nf Nc → Tangent2} (h : ∀ i ∈ termCells L t, z i = z' i) :
    termPot L κ m a b V P A t z = termPot L κ m a b V P A t z' := by
  classical
  have hc : ∀ i ∈ termCells L t, chartPoint P z i = chartPoint P z' i := fun i hi ↦ by
    unfold chartPoint
    rw [h i hi]
  rcases t with p | y | ⟨y, ν⟩ | x | i
  · have e1 : fieldOf (chartPoint P z) (p.1, p.2.1.1) =
        fieldOf (chartPoint P z') (p.1, p.2.1.1) := hc (Sum.inl (p.1, p.2.1.1)) (by
          simp [termCells])
    have e2 : fieldOf (chartPoint P z) (shiftSite4D p.1 p.2.1.1, p.2.1.2) =
        fieldOf (chartPoint P z') (shiftSite4D p.1 p.2.1.1, p.2.1.2) :=
      hc (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (by simp [termCells])
    have e3 : fieldOf (chartPoint P z) (shiftSite4D p.1 p.2.1.2, p.2.1.1) =
        fieldOf (chartPoint P z') (shiftSite4D p.1 p.2.1.2, p.2.1.1) :=
      hc (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (by simp [termCells])
    have e4 : fieldOf (chartPoint P z) (p.1, p.2.1.2) =
        fieldOf (chartPoint P z') (p.1, p.2.1.2) := hc (Sum.inl (p.1, p.2.1.2)) (by
          simp [termCells])
    have e : plaquetteHolonomy4D (fieldOf (chartPoint P z)) p =
        plaquetteHolonomy4D (fieldOf (chartPoint P z')) p := by
      unfold plaquetteHolonomy4D
      simp only [e1, e2, e3, e4]
    change κ * ‖quat (plaquetteHolonomy4D (fieldOf (chartPoint P z)) p) - 1‖ ^ 2 =
      κ * ‖quat (plaquetteHolonomy4D (fieldOf (chartPoint P z')) p) - 1‖ ^ 2
    rw [e]
  · have hU : ∀ e ∈ cubeLinks L y,
        fieldOf (chartPoint P z) e = fieldOf (chartPoint P z') e := fun e he ↦
      hc (Sum.inl e) (link_mem he)
    have hq : ∀ e ∈ cubeLinks L y,
        framesAt (framesOf (chartPoint P z)) y e.1 = framesAt (framesOf (chartPoint P z')) y e.1 ∧
          framesAt (framesOf (chartPoint P z)) y (shiftSite4D e.1 e.2) =
            framesAt (framesOf (chartPoint P z')) y (shiftSite4D e.1 e.2) := fun e he ↦ by
      obtain ⟨k1, k2⟩ : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) :=
        (Finset.mem_filter.mp he).2
      exact ⟨hc (Sum.inr (y, e.1)) (frame_mem k1),
        hc (Sum.inr (y, shiftSite4D e.1 e.2)) (frame_mem k2)⟩
    change m * siteEnergy χ (cubeLinks L y) (fieldOf (chartPoint P z))
        (framesAt (framesOf (chartPoint P z)) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (fieldOf (chartPoint P z))) =
      m * siteEnergy χ (cubeLinks L y) (fieldOf (chartPoint P z'))
        (framesAt (framesOf (chartPoint P z')) y) +
          Real.log (siteNorm χ m (cubeLinks L y) (fieldOf (chartPoint P z')))
    rw [siteEnergy_congr hU hq, siteNorm_congr hU]
  · have place : ∀ w : Site4D Nf, (coarseOf L w : Site4D Nc) = y →
        ∃ b ∈ midBlock L, w = pt (cubeBase L y) b := fun w hw ↦ by
      rw [← hw]
      exact own_place hL hNf w
    have hr : ∀ w : Site4D Nf, (coarseOf L w : Site4D Nc) = y →
        framesOf (chartPoint P z) (y, w) = framesOf (chartPoint P z') (y, w) ∧
          framesOf (chartPoint P z) (shiftSite4D y ν, along w ν L) =
            framesOf (chartPoint P z') (shiftSite4D y ν, along w ν L) := fun w hw ↦ by
      obtain ⟨b, hb, rfl⟩ := place w hw
      have hb' := (own_room hb).1
      have k1 : NearBlock L y (pt (cubeBase L y) b : Site4D Nf) := near_place hL hNf y hb'
      have k2 : NearBlock L (shiftSite4D y ν) (along (pt (cubeBase L y) b : Site4D Nf) ν L) := by
        rw [line_end hNf y ν b]
        exact near_place hL hNf (shiftSite4D y ν) hb'
      exact ⟨hc (Sum.inr (y, pt (cubeBase L y) b)) (Finset.mem_union_left _ (frame_mem k1)),
        hc (Sum.inr (shiftSite4D y ν, along (pt (cubeBase L y) b) ν L))
          (Finset.mem_union_right _ (frame_mem k2))⟩
    have hU : ∀ w : Site4D Nf, (coarseOf L w : Site4D Nc) = y → ∀ i ∈ Finset.range L,
        fieldOf (chartPoint P z) (along w ν i, ν) =
          fieldOf (chartPoint P z') (along w ν i, ν) := fun w hw i hi ↦ by
      obtain ⟨b, hb, rfl⟩ := place w hw
      exact hc (Sum.inl (along (pt (cubeBase L y) b) ν i, ν)) (Finset.mem_union_left _
        (link_mem (line_links hL hNf h4 y ν hb (Finset.mem_range.mp hi))))
    change -Real.log (linkLaw χ a L (blockWeight L) (fieldOf (chartPoint P z))
        (framesOf (chartPoint P z)) (y, ν) (V (y, ν))) =
      -Real.log (linkLaw χ a L (blockWeight L) (fieldOf (chartPoint P z'))
        (framesOf (chartPoint P z')) (y, ν) (V (y, ν)))
    rw [linkLaw_congr (ℓ := (y, ν)) hr hU]
  · have e1 : framesOf (chartPoint P z) (coarseOf L x, x) =
        framesOf (chartPoint P z') (coarseOf L x, x) :=
      hc (Sum.inr (coarseOf L x, x)) (Finset.mem_singleton_self _)
    change b * ‖quat (framesOf (chartPoint P z) (coarseOf L x, x)) - 1‖ ^ 2 =
      b * ‖quat (framesOf (chartPoint P z') (coarseOf L x, x)) - 1‖ ^ 2
    rw [e1]
  · have e1 : z i = z' i := h i (Finset.mem_singleton_self _)
    change (if i ∈ A then negLogJac su2Subgroup isClosed_su2Subgroup (z i) else 0) =
      if i ∈ A then negLogJac su2Subgroup isClosed_su2Subgroup (z' i) else 0
    rw [e1]

theorem two_le_infinity : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact h

omit [∀ μ, NeZero (Nc μ)] in
/-- The term of the density of one cell. -/
theorem termPot_density_of_mem {i : StepCell Nf Nc} (hi : i ∈ A) :
    termPot L κ m a b V P A (.inr (.inr (.inr (.inr i)))) = fun z ↦
      negLogJac su2Subgroup isClosed_su2Subgroup (z i) := by
  classical
  funext z
  change (if i ∈ A then negLogJac su2Subgroup isClosed_su2Subgroup (z i) else 0) = _
  simp only [hi, ↓reduceIte]

omit [∀ μ, NeZero (Nc μ)] in
theorem termPot_density_of_notMem {i : StepCell Nf Nc} (hi : i ∉ A) :
    termPot L κ m a b V P A (.inr (.inr (.inr (.inr i)))) = fun _ ↦ 0 := by
  classical
  funext z
  change (if i ∈ A then negLogJac su2Subgroup isClosed_su2Subgroup (z i) else 0) = _
  simp only [hi, ↓reduceIte]

/-- Every term is smooth in the ball of the charts. -/
theorem contDiffAt_termPot (t : StepTerm Nf Nc) {z : StepCell Nf Nc → Tangent2}
    (hz : ∀ i, ‖z i‖ ≤ 1 / 20) : ContDiffAt ℝ 2 (termPot L κ m a b V P A t) z := by
  rcases t with p | y | ℓ | x | i
  · exact (contDiff_plaqTerm κ P p).contDiffAt.of_le two_le_infinity
  · exact (contDiff_siteTerm L m P y).contDiffAt.of_le two_le_infinity
  · exact (contDiff_linkTerm L a V P ℓ).contDiffAt.of_le two_le_infinity
  · exact (contDiff_ownTerm L b P x).contDiffAt.of_le two_le_infinity
  · by_cases hi : i ∈ A
    · rw [termPot_density_of_mem hi]
      exact ((contDiffAt_negLogJac ((hz i).trans (by norm_num))).comp z
        (contDiff_apply ℝ (fun _ : StepCell Nf Nc ↦ Tangent2) i).contDiffAt).of_le two_le_infinity
    · rw [termPot_density_of_notMem hi]
      exact contDiffAt_const

/-- THE MEAN ENERGY OF A TERM AT A CONFIGURATION IS AT MOST `B`: that of the frames of a coarse site
under their own weight, and that of the value of a coarse link under its own weight. The other
terms have no mean energy. -/
def MeanAtMost (L : ℕ) (m a : ℝ) (x : StepCell Nf Nc → SU2Group) (B : ℝ) :
    StepTerm Nf Nc → Prop
  | .inl _ => True
  | .inr (.inl y) => gibbsMean (siteHaar Nf)
      (fun q ↦ m * siteEnergy χ (cubeLinks L y) (fieldOf x) q)
        (fun q ↦ m * siteEnergy χ (cubeLinks L y) (fieldOf x) q) ≤ B
  | .inr (.inr (.inl ℓ)) => gibbsMean (probHaar SU2Group)
      (valueEnergy a L (blockWeight L) (fieldOf x) (framesOf x) ℓ)
        (valueEnergy a L (blockWeight L) (fieldOf x) (framesOf x) ℓ) ≤ B
  | .inr (.inr (.inr _)) => True

/-- ONE NUMBER FOR THE SECOND DERIVATIVES OF ALL TERMS whose mean energies are at most `B`. -/
def termBound (L : ℕ) (κ m a b B : ℝ) : ℝ :=
  9 / 4 * (448 * κ + 324 * L ^ 4 * m * (64 + 17 * B) + a * (16 + 16 * B) * (9 * L ^ 2) + 7 * b) +
    jacFormConst su2Subgroup isClosed_su2Subgroup

/-- **EVERY TERM HAS A SECOND DERIVATIVE OF AT MOST ONE NUMBER**, which holds the mean energy of the
term and powers of the side of the block. -/
theorem abs_second_derivative_term_le (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ)
    (h4 : ∀ μ, 4 ≤ Nc μ) (hκ : 0 ≤ κ) (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) {B : ℝ} (hB0 : 0 ≤ B)
    (t : StepTerm Nf Nc) {z : StepCell Nf Nc → Tangent2} (hz : ∀ i, ‖z i‖ ≤ 1 / 20)
    (hB : MeanAtMost L m a (chartPoint P z) B t) (v : StepCell Nf Nc → Tangent2) :
    |fderiv ℝ (fderiv ℝ (termPot L κ m a b V P A t)) z v v| ≤
      termBound L κ m a b B * ∑ i, ‖v i‖ ^ 2 := by
  have S0 : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have m0 : 0 ≤ m := zero_le_one.trans hm
  have J0 := jacFormConst_nonneg su2Subgroup isClosed_su2Subgroup
  have q1 : 0 ≤ 448 * κ := by positivity
  have q2 : 0 ≤ 324 * (L : ℝ) ^ 4 * m * (64 + 17 * B) := by positivity
  have q3 : 0 ≤ a * (16 + 16 * B) * (9 * (L : ℝ) ^ 2) := by positivity
  have q4 : 0 ≤ 7 * b := by positivity
  have hc := contDiffAt_termPot (κ := κ) (m := m) (a := a) (b := b) (V := V) (P := P) (A := A)
    (L := L) t hz
  rcases t with p | y | ⟨y, ν⟩ | x | i
  · refine (abs_second_derivative_le (boundedSecond_plaq hκ p _) hz hc v).trans
      (mul_le_mul_of_nonneg_right ?_ S0)
    unfold termBound
    linarith only [q1, q2, q3, q4, J0]
  · refine (abs_second_derivative_le (boundedSecond_site L hm y hB) hz hc v).trans
      (mul_le_mul_of_nonneg_right ?_ S0)
    have h1 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 324 * L ^ 4 := by
      have h2 := card_cubeLinks_le_side hL hNf h4 y
      have h3 : ((cubeLinks L y : Finset (Link4D Nf)).card : ℝ) ≤ 4 * (3 * L) ^ 4 := by
        exact_mod_cast h2
      exact h3.trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 m0)
      (by positivity : 0 ≤ 64 + 17 * B)
    unfold termBound
    linarith only [h2, q1, q3, q4, J0]
  · refine (abs_second_derivative_le (boundedSecond_link hL hNf h4 ha V y ν hB) hz hc v).trans
      (mul_le_mul_of_nonneg_right ?_ S0)
    unfold termBound
    linarith only [q1, q2, q3, q4, J0]
  · refine (abs_second_derivative_le (boundedSecond_own hb L x _) hz hc v).trans
      (mul_le_mul_of_nonneg_right ?_ S0)
    unfold termBound
    linarith only [q1, q2, q3, q4, J0]
  · have h1 : ‖v i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : jacFormConst su2Subgroup isClosed_su2Subgroup ≤ termBound L κ m a b B := by
      unfold termBound
      linarith only [q1, q2, q3, q4]
    have h3 := mul_le_mul h2 h1 (sq_nonneg _) (J0.trans h2)
    by_cases hi : i ∈ A
    · rw [termPot_density_of_mem hi]
      exact (abs_second_derivative_density_le (hz i) v).trans h3
    · rw [termPot_density_of_notMem hi] at hc ⊢
      have h5 : |fderiv ℝ (fderiv ℝ fun _ : StepCell Nf Nc → Tangent2 ↦ (0 : ℝ)) z v v| ≤ 0 := by
        refine abs_le.mpr ⟨le_second_derivative hc ?_, second_derivative_le hc ?_⟩
        · exact Eventually.of_forall fun t ↦ by norm_num
        · exact Eventually.of_forall fun t ↦ by norm_num
      exact h5.trans (mul_nonneg (J0.trans h2) S0)

end Terms

/-! ## 3. Coordinates spread over the cells -/

section Coordinates

variable {Nf Nc : Fin 4 → ℕ} {ι : Type*} [Fintype ι]

/-- The number of the coordinates of one cell. -/
abbrev dim2 : ℕ := lieDimSubgroup su2Subgroup isClosed_su2Subgroup

open Classical in
/-- THE COORDINATES SPREAD OVER THE CELLS: `em j` is the cell of the coordinate `j` and its place in
the chart of this cell; the places without a coordinate are zero. -/
def scatter (em : ι → StepCell Nf Nc × Fin dim2) (w : ι → ℝ) (i : StepCell Nf Nc) : Tangent2 :=
  WithLp.toLp 2 fun k ↦ ∑ j, if em j = (i, k) then w j else 0

variable (em : ι → StepCell Nf Nc × Fin dim2)

theorem scatter_add (w w' : ι → ℝ) : scatter em (w + w') = scatter em w + scatter em w' := by
  classical
  funext i
  refine PiLp.ext fun k ↦ ?_
  change (∑ j, if em j = (i, k) then w j + w' j else 0) =
    (∑ j, if em j = (i, k) then w j else 0) + ∑ j, if em j = (i, k) then w' j else 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : em j = (i, k)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, add_zero]

theorem scatter_smul (c : ℝ) (w : ι → ℝ) : scatter em (c • w) = c • scatter em w := by
  classical
  funext i
  refine PiLp.ext fun k ↦ ?_
  change (∑ j, if em j = (i, k) then c * w j else 0) =
    c * ∑ j, if em j = (i, k) then w j else 0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : em j = (i, k)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, mul_zero]

/-- The spread as a linear map. -/
def scatterLin : (ι → ℝ) →ₗ[ℝ] (StepCell Nf Nc → Tangent2) where
  toFun := scatter em
  map_add' := scatter_add em
  map_smul' := scatter_smul em

variable {em}

/-- A cell without a moving coordinate does not move. -/
theorem scatter_eq_zero {w : ι → ℝ} {i : StepCell Nf Nc} (h : ∀ j, (em j).1 = i → w j = 0) :
    scatter em w i = 0 := by
  classical
  refine PiLp.ext fun k ↦ ?_
  change (∑ j, if em j = (i, k) then w j else 0) = 0
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h1 : em j = (i, k)
  · simp only [h1, ↓reduceIte]
    exact h j (congrArg Prod.fst h1)
  · simp only [h1, ↓reduceIte]

open Classical in
/-- At most one coordinate sits at a place, so the square of the entry is the sum of squares. -/
theorem sq_entry (hem : Function.Injective em) (w : ι → ℝ) (p : StepCell Nf Nc × Fin dim2) :
    (∑ j, if em j = p then w j else 0) ^ 2 = ∑ j, if em j = p then w j ^ 2 else 0 := by
  by_cases h : ∃ j, em j = p
  · obtain ⟨j, hj⟩ := h
    have h2 : ∀ j', (em j' = p) ↔ j' = j := fun j' ↦
      ⟨fun e ↦ hem (e.trans hj.symm), fun e ↦ by rw [e, hj]⟩
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have h2 : ∀ j, ¬ em j = p := fun j hj ↦ h ⟨j, hj⟩
    simp only [h2, ↓reduceIte, Finset.sum_const_zero]
    norm_num

theorem sum_sq_scatter [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (hem : Function.Injective em)
    (w : ι → ℝ) : ∑ i, ‖scatter em w i‖ ^ 2 = ∑ j, w j ^ 2 := by
  classical
  have h1 : ∀ i, ‖scatter em w i‖ ^ 2 =
      ∑ k, ∑ j, if em j = (i, k) then w j ^ 2 else 0 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ sq_entry hem w (i, k)
  have h2 := Fintype.sum_prod_type
    (f := fun p : StepCell Nf Nc × Fin dim2 ↦ ∑ j, if em j = p then w j ^ 2 else 0)
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Coordinates in a small box give points in the ball of the charts. -/
theorem norm_scatter_le (hem : Function.Injective em) {w : ι → ℝ} {ρ : ℝ}
    (hw : ∀ j, |w j| ≤ ρ) (hρ : (dim2 : ℝ) * ρ ^ 2 ≤ (1 / 20) ^ 2) (i : StepCell Nf Nc) :
    ‖scatter em w i‖ ≤ 1 / 20 := by
  classical
  refine le_of_sq_le_sq (le_trans ?_ hρ) (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq]
  have h1 : ∀ k : Fin dim2, (scatter em w i k) ^ 2 ≤ ρ ^ 2 := fun k ↦ by
    change (∑ j, if em j = (i, k) then w j else 0) ^ 2 ≤ ρ ^ 2
    by_cases h : ∃ j, em j = (i, k)
    · obtain ⟨j, hj⟩ := h
      have h2 : ∀ j', (em j' = (i, k)) ↔ j' = j := fun j' ↦
        ⟨fun e ↦ hem (e.trans hj.symm), fun e ↦ by rw [e, hj]⟩
      simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact sq_le_sq' (by linarith only [(abs_le.mp (hw j)).1]) (abs_le.mp (hw j)).2
    · have h2 : ∀ j, ¬ em j = (i, k) := fun j hj ↦ h ⟨j, hj⟩
      simp only [h2, ↓reduceIte, Finset.sum_const_zero]
      rw [zero_pow two_ne_zero]
      exact sq_nonneg ρ
  refine (Finset.sum_le_sum fun k _ ↦ h1 k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The second derivative along a line of a function read through a linear map. -/
theorem second_derivative_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {W : F → ℝ} {z : E}
    (hW : ContDiffAt ℝ 2 W (T z)) (w : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ W (T x)) z w w = fderiv ℝ (fderiv ℝ W) (T z) (T w) (T w) := by
  have hc : ContDiffAt ℝ 2 (fun x ↦ W (T x)) z := hW.comp z T.contDiff.contDiffAt
  refine tendsto_nhds_unique (tendsto_second_difference hc w)
    ((tendsto_second_difference hW (T w)).congr fun t ↦ ?_)
  rw [map_add, map_sub, map_smul]

end Coordinates

/-! ## 4. The potential in coordinates: its gap and the rows of its second derivatives -/

section Rows

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {ι : Type*} [Fintype ι]

/-- THE POTENTIAL OF A BLOCK STEP IN COORDINATES: the potential in the charts round `P`, with the
densities of the charts of the cells of the set `A`. -/
def coordPot (L : ℕ) (κ m a b : ℝ) (V : Link4D Nc → SU2Group) (P : StepCell Nf Nc → SU2Group)
    (A : Finset (StepCell Nf Nc)) (em : ι → StepCell Nf Nc × Fin dim2) (w : ι → ℝ) : ℝ :=
  stepPot L κ m a b V (chartPoint P (scatter em w)) +
    ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (scatter em w i)

variable {L : ℕ} {κ m a b K θ θ' η : ℝ} {V : Link4D Nc → SU2Group}
  {P : StepCell Nf Nc → SU2Group} {A : Finset (StepCell Nf Nc)}
  {em : ι → StepCell Nf Nc × Fin dim2} {w : ι → ℝ}

theorem coordPot_eq_sum : coordPot L κ m a b V P A em =
    fun w ↦ ∑ t : StepTerm Nf Nc, termPot L κ m a b V P A t (scatter em w) :=
  funext fun w ↦ (sum_termPot (scatter em w)).symm

theorem contDiffAt_term (t : StepTerm Nf Nc) (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) :
    ContDiffAt ℝ 2 (fun w ↦ termPot L κ m a b V P A t (scatter em w)) w :=
  ContDiffAt.comp w (contDiffAt_termPot t hw)
    (LinearMap.toContinuousLinearMap (scatterLin em)).contDiff.contDiffAt

theorem contDiffAt_coordPot (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) :
    ContDiffAt ℝ 2 (coordPot L κ m a b V P A em) w := by
  rw [coordPot_eq_sum]
  exact ContDiffAt.sum fun t _ ↦ contDiffAt_term t hw

variable [DecidableEq ι]

/-- **THE GAP IN COORDINATES.** In every direction `u` that moves cells only near regular coarse
sites the form of the second derivatives of the potential is at least the quarter of `K`, less a
number of the group, times the square of the direction. -/
theorem coordPot_gap (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : Sharp L κ m a b K θ θ') (hem : Function.Injective em)
    (hnear : ∀ j y x, (em j).1 = Sum.inr (y, x) → NearBlock L y x)
    (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) {u : ι → ℝ}
    (hreg : ∀ y, (Moves L (scatter em u) y ∨ ∃ ν, Moves L (scatter em u) (shiftSite4D y ν)) →
      RegularSite L m a V (fieldOf (chartPoint P (scatter em w)))
        (framesOf (chartPoint P (scatter em w))) η y)
    (η0 : 0 < η) (hη : 416 * L * η ≤ 1)
    (hK : 35640000000 * η * (m * L ^ 8 + a * L ^ 2 + b + κ) ≤ K / 9) :
    (K / 4 - jacFormConst su2Subgroup isClosed_su2Subgroup) * ∑ j, u j ^ 2 ≤
      ∑ i, ∑ j, hess (coordPot L κ m a b V P A em) w i j * (u i * u j) := by
  refine gap_of_second_differences (contDiffAt_coordPot hw) ?_
  have h1 := eventually_gap (v := scatter em u) hL hNf h4 h hw
    (fun y x hx ↦ scatter_eq_zero fun j hj ↦ absurd (hnear j y x hj) hx) hreg η0 hη hK A
  rw [sum_sq_scatter hem] at h1
  filter_upwards [h1] with t ht
  have e1 : ∀ c : ℝ, (fun i ↦ scatter em w i + c • (t • scatter em u i)) =
      scatter em (w + c • t • u) := fun c ↦ by
    rw [scatter_add, scatter_smul, scatter_smul]
    rfl
  have e2 : ∀ s, stepPot L κ m a b V
      (chartPoint P fun i ↦ scatter em w i + dir3 s • (t • scatter em u i)) +
        ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup
          (scatter em w i + dir3 s • (t • scatter em u i)) =
      coordPot L κ m a b V P A em (w + dir3 s • t • u) := fun s ↦ by
    unfold coordPot
    rw [← e1 (dir3 s)]
  simp only [e2, second] at ht
  rw [add_dir3_zero, add_dir3_one, add_dir3_two] at ht
  linarith only [ht]

omit [Fintype ι] [DecidableEq ι] in
theorem termBound_nonneg (hκ : 0 ≤ κ) (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) {B : ℝ}
    (hB0 : 0 ≤ B) : 0 ≤ termBound L κ m a b B := by
  have m0 : 0 ≤ m := zero_le_one.trans hm
  have J0 := jacFormConst_nonneg su2Subgroup isClosed_su2Subgroup
  have h : 0 ≤ 448 * κ + 324 * (L : ℝ) ^ 4 * m * (64 + 17 * B) +
      a * (16 + 16 * B) * (9 * (L : ℝ) ^ 2) + 7 * b := by positivity
  unfold termBound
  linarith only [h, J0]

/-- **THE ROWS OF THE SECOND DERIVATIVES IN COORDINATES.** The sizes of the second derivatives of
the potential with one coordinate `i`, with the weight `exp (δ d)` for a coordinate at the distance
`d` from it, have a sum of at most the number of the terms that read a cell, times the number of the
coordinates that a term reads, times the bound of a term and `exp (δ R)`, `R` a bound of the
distance of two cells that one term reads. Only the terms that read the cell of `i` are asked for a
bound `B` of their mean energy. -/
theorem coordPot_rows (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hκ : 0 ≤ κ) (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) {B : ℝ} (hB0 : 0 ≤ B)
    (hem : Function.Injective em) (hw : ∀ i, ‖scatter em w i‖ ≤ 1 / 20) {X : Type*}
    [PseudoMetricSpace X] {x : ι → X} {δ R : ℝ} (hδ : 0 ≤ δ) (i : ι)
    (hB : ∀ t : StepTerm Nf Nc, (em i).1 ∈ termCells L t →
      MeanAtMost L m a (chartPoint P (scatter em w)) B t)
    (hR : ∀ (t : StepTerm Nf Nc) (j j' : ι), (em j).1 ∈ termCells L t →
      (em j').1 ∈ termCells L t → dist (x j) (x j') ≤ R) :
    ∑ j, |hess (coordPot L κ m a b V P A em) w i j| * Real.exp (δ * dist (x i) (x j)) ≤
      (755 : ℕ) * ((810 * L ^ 4 * dim2 : ℕ) *
        (termBound L κ m a b B * Real.exp (δ * R))) := by
  classical
  rw [coordPot_eq_sum]
  refine rows_of_sum_le (s := Finset.univ)
    (F := fun (t : StepTerm Nf Nc) w ↦ termPot L κ m a b V P A t (scatter em w))
    (rd := fun t ↦ Finset.univ.filter fun j ↦ (em j).1 ∈ termCells L t)
    (fun t _ ↦ contDiffAt_term t hw) (fun t _ j hj y c ↦ ?_) ?_ (fun t _ _ ↦ ?_)
    (termBound_nonneg hκ hm ha hb hB0) hδ (fun t _ hi j _ ↦ ?_) fun t _ hi j hj ↦
      hR t i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  · refine termPot_congr hL hNf h4 t fun k hk ↦ ?_
    have h1 : scatter em (Pi.single j (1 : ℝ)) k = 0 := scatter_eq_zero fun j' hj' ↦ by
      refine Pi.single_eq_of_ne (fun e ↦ hj ?_) _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← e, hj']
      exact hk
    rw [scatter_add, scatter_smul]
    change scatter em y k + c • scatter em (Pi.single j (1 : ℝ)) k = scatter em y k
    rw [h1, smul_zero, add_zero]
  · refine (Finset.card_le_card fun t ht ↦ ?_).trans (count_terms_le (L := L) (em i).1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2⟩
  · refine (Finset.card_le_card_of_injOn em (t := termCells L t ×ˢ Finset.univ)
      (fun j hj ↦ ?_) hem.injOn).trans ?_
    · exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2, Finset.mem_univ _⟩)
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (card_termCells_le hL hNf h4 t)
  · refine abs_hess_le (contDiffAt_term t hw) fun u _ ↦ ?_
    have h1 : fderiv ℝ (fderiv ℝ fun w ↦ termPot L κ m a b V P A t (scatter em w)) w u u =
        fderiv ℝ (fderiv ℝ (termPot L κ m a b V P A t)) (scatter em w) (scatter em u)
          (scatter em u) :=
      second_derivative_comp (LinearMap.toContinuousLinearMap (scatterLin em))
        (contDiffAt_termPot t hw) u
    rw [h1, ← sum_sq_scatter hem u]
    exact abs_second_derivative_term_le hL hNf h4 hκ hm ha hb hB0 t hw
      (hB t (Finset.mem_filter.mp hi).2) _

end Rows

end

end Aperanton.TheGapAndTheRowsOfTheBlockPotentialInCoordinates4D
