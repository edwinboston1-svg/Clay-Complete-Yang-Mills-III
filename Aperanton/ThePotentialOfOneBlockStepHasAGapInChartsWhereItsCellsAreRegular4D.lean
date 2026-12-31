/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D
import Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D
import Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
import Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
/-!
# The potential of one block step has a gap in charts where its cells are regular

Namespace `Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D`.

## What it binds

One block step of the side `L` in SU(2) with frames, over a held coarse field `V`, on a whole torus.
`stepPot L κ m a b V` is its potential as a function of all fine links and all frames: Wilson's
energy with the sharpness `κ`, the energies of the frames with the sharpness `m` and the logarithms
of their normalisers, minus the logarithms of the laws of the coarse links with the sharpness `a`,
and the pull `b` on the frame of every fine site in its own block. `RegularSite` says of a coarse
site that its plaquettes, framed links, lines and held frames have defects of at most `η`, and that
the means of the energies of its frames and its lines under their own weights are as small.
`chartPoint P z` is the configuration with the coordinates `z` in the exponential charts round `P`,
and `Sharp` lists the inequalities by which the sharpnesses pay for the gain `K` of every cell.

## What it proves

1. `own_link`, `own_plaq`, `sitePlaqs_links`: every link and every plaquette lies in the cube of its
   own block, and a plaquette of a cube has its four links there.
2. `sum_cellSum_le`, `sum_sq_lineNumber_le`, `sum_plaqSum_le`: the numbers of the cells, summed over
   the coarse sites, the coarse links and the plaquettes, with the factors `81`, `64 L ^ 2`, `24`.
3. `exists_stepTriple`: three configurations whose cells move only near regular sites are a triple
   of the block step, with the defect `2 η` where they move.
4. `second_cells_ge`: THE POTENTIAL IS CONVEX IN ALL CELLS THAT MOVE NEAR REGULAR SITES: its second
   difference is at least `K / 9` times the sum of the squares of the numbers of the cells.
5. `second_chart_ge`, `second_chart_density_ge`, `eventually_gap`: THE GAP IN THE CHARTS, `K / 4`
   times the square of the direction, less a number of the group for the densities of Haar measure.

## The proof

The lower bound of the whole step has a loss with a defect for each site, link and plaquette. The
loss counts only where cells move, and there all defects are at most `2 η`; the counts of 2 turn it
into `η` times the sum of the squares of the numbers, which the gain pays.

## The row

The bound of the whole step has its defects as separate numbers. Here one condition on the coarse
sites near the moving cells takes their place, and nothing is asked of the configuration elsewhere.

## The constants at the values the hypotheses force

`416 L η ≤ 1` and `35640000000 η (m L ^ 8 + a L ^ 2 + b + κ) ≤ K / 9`. AGAINST THE QUANTITY IT
STANDS BESIDE: for `m = κ / L ^ 2` and `a = κ` the gain `K` is of the order `κ L ^ (-14)`, so `η` is
a power of `1 / L`, and the coupling is free above a power of `L`.

## The controls

A direction that is zero: both sides are zero. The forged claim leaves the pull on the held frames
out: a turn of one fine site moves its cells and keeps the potential.

## The field it works towards

The gap of the potential of a ball of cells at every outside, which the exchange of outsides at
every level asks (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`own_place`; `own_near`; `plaq_links`; `sitePlaqs_links`; `own_room`; `own_link`; `own_plaq`;
`cellSum`; `siteNumber`; `lineNumber`; `plaqSum`; `cellSum_nonneg`; `siteNumber_nonneg`;
`sq_siteNumber`; `lineNumber_nonneg`; `frame_le_siteNumber`; `link_le_siteNumber`; `exists_moved`;
`cellSum_le_all`; `sum_cubes_le`; `le_sum_cubes`; `sum_cellSum_le`; `sum_sq_lineNumber_le`;
`link_le_plaq`; `plaqSum_nonneg`; `sum_plaqSum_le`; `RegularSite`; `dist_quat_le_two`;
`dev_le_of_mid`; `meanEnergy_nonneg`; `mid_line`; `exists_stepTriple`; `stepLoss_le`;
`wilsonLoss_le`; `sum_cellGain_ge`; `stepPot`; `Sharp`; `second_cells_ge`; `chartPoint`; `Moves`;
`second_chart_ge`; `second_chart_density_ge`; `eventually_gap`.

## The domain of the statements

Every torus with `Nf = L Nc`, `L > 0` and at least four coarse sites along every axis; every coarse
field; coordinates in the ball of the radius `1 / 20`; directions that move no frame that no coarse
site reads.
-/

set_option autoImplicit false

namespace Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D



noncomputable section

open MeasureTheory
open scoped Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D (framedLine
  coarseOf NearBlock cubeLinks blockWeight card_cubeLinks_le)
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D (framedLink)
open Aperanton.ChanceOfARoughCoarsePlaquetteOfAStepWithRandomFramesAtEveryOutside4D
  (continuous_quat)
open Aperanton.AnyFramesOfABlockStepAgainstTheCombPathsAndTheSpreadOfItsLines4D (block_places)
open Aperanton.LinkFieldsOnABox4D (Pt sites links up mem_sites mem_links up_mem_sites up_of_ne)
open Aperanton.TheCubeOfACoarseSiteOfABlockStepReadAsABoxWithItsFramesAndItsLines4D (cubeBase
  cubeBox midBlock mem_midBlock before pt_before mem_cubeLinks near_place shift_place)
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D (siteEnergy siteNorm)
open Aperanton.TheEnergyInsideAWindowOfABlockStepIsSmallExceptWithASmallChanceAtEveryOutside4D
  (StepCell fieldOf framesOf)
open Aperanton.SecondDifferencesOfTheJacobianTermOfTheExponentialChartAndItsDilationDefect4D
  (negLogJac jacFormConst jacFormConst_nonneg)
open Aperanton.SecondDifferencesOnSU2AndGibbsInequalityWithAShift4D
open Aperanton.TheCellsOfABlockStepArePaidByTheirFramedLinksLinesAndOwnFramesOverThreeFields4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersInSecondDifferences4D
open Aperanton.TheFramesOfACoarseSiteAndTheLawOfACoarseLinkAreConvexUpToTheirDefects4D
open Aperanton.TheFramesAndTheLinkLawOfABlockStepWithTheirNormalisersFromAbove4D
open Aperanton.OneBlockStepWithItsNormalisersIsConvexInAllLinksAndFramesUpToItsDefects4D
open Aperanton.TheExponentialChartOfSU2InUnitQuaternionsOverThreePointsOfALine4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## 1. A site, a link and a plaquette in the cube of their own block -/

section Geometry

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}

/-- Every fine site is a place of the middle block of the cube of its own block. -/
theorem own_place (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (z : Site4D Nf) :
    ∃ b ∈ midBlock L, z = pt (cubeBase L (coarseOf L z : Site4D Nc)) b := by
  classical
  have h2 : z ∈ Finset.univ.filter fun z' : Site4D Nf ↦
      (coarseOf L z' : Site4D Nc) = pt (before (coarseOf L z : Site4D Nc)) (fun _ ↦ 1) := by
    rw [pt_before]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [block_places hL hNf] at h2
  obtain ⟨b, hb, h3⟩ := Finset.mem_image.mp h2
  exact ⟨b, hb, h3.symm⟩

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem own_near (z : Site4D Nf) : NearBlock L (coarseOf L z : Site4D Nc) z :=
  ⟨fun _ ↦ 1, fun μ ↦ by
    change (coarseOf L z : Site4D Nc) μ + 1 = (coarseOf L z : Site4D Nc) μ +
      ((1 : ℕ) : ZMod (Nc μ))
    rw [Nat.cast_one]⟩

/-- The four links of a plaquette with its first corner at a place of the cube with room for it. -/
theorem plaq_links (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (y : Site4D Nc) {i κ : Fin 4} (hi : i ≠ κ) {a : Pt} (h1 : a ∈ sites (cubeBox L))
    (h2 : a i + 1 < 3 * L) (h3 : a κ + 1 < 3 * L) :
    ((pt (cubeBase L y) a, i) : Link4D Nf) ∈ cubeLinks L y ∧
      ((shiftSite4D (pt (cubeBase L y) a) i, κ) : Link4D Nf) ∈ cubeLinks L y ∧
        ((shiftSite4D (pt (cubeBase L y) a) κ, i) : Link4D Nf) ∈ cubeLinks L y ∧
          ((pt (cubeBase L y) a, κ) : Link4D Nf) ∈ cubeLinks L y := by
  have u1 : a ∈ links (cubeBox L) i := mem_links.mpr ⟨h1, h2⟩
  have u2 : a ∈ links (cubeBox L) κ := mem_links.mpr ⟨h1, h3⟩
  have s1 : up a i ∈ sites (cubeBox L) := up_mem_sites u1
  have s2 : up a κ ∈ sites (cubeBox L) := up_mem_sites u2
  refine ⟨(mem_cubeLinks hL hNf h4 y h1).mpr u1, ?_, ?_, (mem_cubeLinks hL hNf h4 y h1).mpr u2⟩
  · rw [shift_place]
    refine (mem_cubeLinks hL hNf h4 y s1).mpr (mem_links.mpr ⟨s1, ?_⟩)
    rw [up_of_ne _ hi.symm]
    exact h3
  · rw [shift_place]
    refine (mem_cubeLinks hL hNf h4 y s2).mpr (mem_links.mpr ⟨s2, ?_⟩)
    rw [up_of_ne _ hi]
    exact h2

/-- A plaquette of a cube has its four links in the cube. -/
theorem sitePlaqs_links (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {y : Site4D Nc} {p : Plaquette4D Nf} (hp : p ∈ sitePlaqs L y) :
    ((p.1, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y ∧
      ((shiftSite4D p.1 p.2.1.1, p.2.1.2) : Link4D Nf) ∈ cubeLinks L y ∧
        ((shiftSite4D p.1 p.2.1.2, p.2.1.1) : Link4D Nf) ∈ cubeLinks L y ∧
          ((p.1, p.2.1.2) : Link4D Nf) ∈ cubeLinks L y := by
  classical
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨a, ha, h3⟩ := exists_link_place hL hNf h4 h1
  have h5 : p.1 = pt (cubeBase L y) a := congrArg Prod.fst h3
  have h6 := mem_links.mp ha
  rw [h5] at h2
  have h7 := mem_links.mp ((mem_cubeLinks hL hNf h4 y h6.1).mp h2)
  rw [h5]
  exact plaq_links hL hNf h4 y (ne_of_lt p.2.2) h6.1 h6.2 h7.2

theorem own_room {b : Pt} (hb : b ∈ midBlock L) :
    b ∈ sites (cubeBox L) ∧ ∀ μ, b μ + 1 < 3 * L := by
  have h2 := mem_midBlock.mp hb
  refine ⟨mem_sites.mpr fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h3 := h2 μ
    change b μ < 3 * L
    omega
  · have h3 := h2 μ
    omega

/-- A link lies in the cube of the block of its first end. -/
theorem own_link (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (e : Link4D Nf) : e ∈ cubeLinks L (coarseOf L e.1 : Site4D Nc) := by
  obtain ⟨b, hb, h1⟩ := own_place (Nc := Nc) hL hNf e.1
  obtain ⟨h2, h3⟩ := own_room hb
  have h5 : ((pt (cubeBase L (coarseOf L e.1 : Site4D Nc)) b, e.2) : Link4D Nf) ∈
      cubeLinks L (coarseOf L e.1 : Site4D Nc) :=
    (mem_cubeLinks hL hNf h4 _ h2).mpr (mem_links.mpr ⟨h2, h3 e.2⟩)
  rw [← h1] at h5
  exact h5

/-- A plaquette lies in the cube of the block of its first corner. -/
theorem own_plaq (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (p : Plaquette4D Nf) : p ∈ sitePlaqs L (coarseOf L p.1 : Site4D Nc) := by
  classical
  obtain ⟨b, hb, h1⟩ := own_place (Nc := Nc) hL hNf p.1
  obtain ⟨h2, h3⟩ := own_room hb
  have h5 := plaq_links hL hNf h4 (coarseOf L p.1 : Site4D Nc) (ne_of_lt p.2.2) h2 (h3 p.2.1.1)
    (h3 p.2.1.2)
  rw [← h1] at h5
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5.1, h5.2.2.2⟩

end Geometry

/-! ## 2. The numbers of the cells, and their sums -/

section Numbers

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
variable (L : ℕ) (n : StepCell Nf Nc → ℝ)

/-- The sum of the squares of the numbers of the cells that a coarse site reads: its frames in its
cube and the links of the cube. -/
def cellSum (y : Site4D Nc) : ℝ :=
  ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 + ∑ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2

/-- One number for all cells of a coarse site. -/
def siteNumber (y : Site4D Nc) : ℝ := √(cellSum L n y)

/-- One number for all lines of a coarse link. -/
def lineNumber (ℓ : Link4D Nc) : ℝ :=
  (L + 1) * siteNumber L n ℓ.1 + siteNumber L n (shiftSite4D ℓ.1 ℓ.2)

/-- The sum of the squares of the numbers of the four links of a plaquette. -/
def plaqSum (p : Plaquette4D Nf) : ℝ :=
  n (Sum.inl (p.1, p.2.1.1)) ^ 2 + n (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ^ 2 +
    (n (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ^ 2 + n (Sum.inl (p.1, p.2.1.2)) ^ 2)

variable {L n}

omit [∀ μ, NeZero (Nc μ)] in
theorem cellSum_nonneg (y : Site4D Nc) : 0 ≤ cellSum L n y :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [∀ μ, NeZero (Nc μ)] in
theorem siteNumber_nonneg (y : Site4D Nc) : 0 ≤ siteNumber L n y := Real.sqrt_nonneg _

omit [∀ μ, NeZero (Nc μ)] in
theorem sq_siteNumber (y : Site4D Nc) : siteNumber L n y ^ 2 = cellSum L n y :=
  Real.sq_sqrt (cellSum_nonneg y)

omit [∀ μ, NeZero (Nc μ)] in
theorem lineNumber_nonneg (ℓ : Link4D Nc) : 0 ≤ lineNumber L n ℓ :=
  add_nonneg (mul_nonneg (by positivity) (siteNumber_nonneg _)) (siteNumber_nonneg _)

omit [∀ μ, NeZero (Nc μ)] in
theorem frame_le_siteNumber {y : Site4D Nc} {z : Site4D Nf} (hz : NearBlock L y z) :
    n (Sum.inr (y, z)) ≤ siteNumber L n y := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : n (Sum.inr (y, z)) ^ 2 ≤ ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 :=
    Finset.single_le_sum (f := fun z ↦ n (Sum.inr (y, z)) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_nearFine.mpr hz)
  have h2 : 0 ≤ ∑ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold cellSum
  linarith only [h1, h2]

omit [∀ μ, NeZero (Nc μ)] in
theorem link_le_siteNumber {y : Site4D Nc} {e : Link4D Nf} (he : e ∈ cubeLinks L y) :
    n (Sum.inl e) ≤ siteNumber L n y := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : n (Sum.inl e) ^ 2 ≤ ∑ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2 :=
    Finset.single_le_sum (f := fun e ↦ n (Sum.inl e) ^ 2) (fun _ _ ↦ sq_nonneg _) he
  have h2 : 0 ≤ ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold cellSum
  linarith only [h1, h2]

omit [∀ μ, NeZero (Nc μ)] in
/-- If the cells of a coarse site have a number, some frame or some link in its cube has one. -/
theorem exists_moved {y : Site4D Nc} (h : cellSum L n y ≠ 0) :
    (∃ z, NearBlock L y z ∧ n (Sum.inr (y, z)) ≠ 0) ∨ ∃ e ∈ cubeLinks L y, n (Sum.inl e) ≠ 0 := by
  by_contra h1
  rw [not_or] at h1
  obtain ⟨h2, h3⟩ := h1
  have h4 : ∀ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 = 0 := fun z hz ↦ by
    by_contra h5
    exact h2 ⟨z, mem_nearFine.mp hz, fun h6 ↦ h5 (by rw [h6, zero_pow two_ne_zero])⟩
  have h5 : ∀ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2 = 0 := fun e he ↦ by
    by_contra h6
    exact h3 ⟨e, he, fun h7 ↦ h6 (by rw [h7, zero_pow two_ne_zero])⟩
  refine h ?_
  unfold cellSum
  rw [Finset.sum_eq_zero h4, Finset.sum_eq_zero h5, add_zero]

/-- The number of one coarse site is at most the root of the sum over all cells. -/
theorem cellSum_le_all (y : Site4D Nc) : cellSum L n y ≤ ∑ i, n i ^ 2 := by
  have h1 : ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 ≤
      ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ sq_nonneg _).trans ?_
    exact Finset.single_le_sum (f := fun y : Site4D Nc ↦ ∑ z, n (Sum.inr (y, z)) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ y)
  have h2 : ∑ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2 ≤ ∑ e : Link4D Nf, n (Sum.inl e) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [Fintype.sum_sum_type]
  unfold cellSum
  linarith only [h1, h2]

/-- Every link lies in at most `81` cubes. -/
theorem sum_cubes_le {f : Link4D Nf → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, f e ≤ 81 * ∑ e, f e := by
  have h1 : ∀ y : Site4D Nc, ∑ e ∈ cubeLinks L y, f e =
      ∑ e, if e ∈ cubeLinks L y then f e else 0 := fun y ↦ (Finset.sum_ite_mem_eq _ _).symm
  rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf e)
  exact_mod_cast card_cubeLinks_le (Nc := Nc) L e

/-- Every link lies in some cube. -/
theorem le_sum_cubes (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {f : Link4D Nf → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ∑ e, f e ≤ ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, f e := by
  have h1 : ∀ y : Site4D Nc, ∑ e ∈ cubeLinks L y, f e =
      ∑ e, if e ∈ cubeLinks L y then f e else 0 := fun y ↦ (Finset.sum_ite_mem_eq _ _).symm
  rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_comm]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h2 : (if e ∈ cubeLinks L (coarseOf L e.1 : Site4D Nc) then f e else 0) ≤
      ∑ y : Site4D Nc, if e ∈ cubeLinks L y then f e else 0 :=
    Finset.single_le_sum (f := fun y : Site4D Nc ↦ if e ∈ cubeLinks L y then f e else 0)
      (fun y _ ↦ by
        change 0 ≤ if e ∈ cubeLinks L y then f e else 0
        split_ifs
        · exact hf e
        · exact le_rfl) (Finset.mem_univ _)
  have h3 := own_link (Nc := Nc) hL hNf h4 e
  simp only [h3, ↓reduceIte] at h2
  exact h2

theorem sum_cellSum_le : ∑ y : Site4D Nc, cellSum L n y ≤ 81 * ∑ i, n i ^ 2 := by
  have h1 : ∑ y : Site4D Nc, ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 ≤
      ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have h2 : ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, n (Sum.inl e) ^ 2 ≤
      81 * ∑ e : Link4D Nf, n (Sum.inl e) ^ 2 :=
    sum_cubes_le (f := fun e ↦ n (Sum.inl e) ^ 2) fun _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold cellSum
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  linarith only [h1, h2, h3]

theorem sum_sq_lineNumber_le (hL : 0 < L) :
    ∑ ℓ : Link4D Nc, lineNumber L n ℓ ^ 2 ≤ 64 * (L : ℝ) ^ 2 * ∑ y : Site4D Nc, cellSum L n y := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : ∀ ℓ : Link4D Nc, lineNumber L n ℓ ^ 2 ≤
      8 * (L : ℝ) ^ 2 * (cellSum L n ℓ.1 + cellSum L n (shiftSite4D ℓ.1 ℓ.2)) := fun ℓ ↦ by
    rw [← sq_siteNumber, ← sq_siteNumber]
    unfold lineNumber
    obtain ⟨u, hu⟩ : ∃ u, u = siteNumber L n ℓ.1 := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = siteNumber L n (shiftSite4D ℓ.1 ℓ.2) := ⟨_, rfl⟩
    rw [← hu, ← hv]
    have k1 : 0 ≤ ((L : ℝ) - 1) * (3 * L + 1) * u ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg u)
    have k2 : 0 ≤ (((L : ℝ) + 1) * u - v) ^ 2 := sq_nonneg _
    have k3 : 0 ≤ ((L : ℝ) - 1) * (L + 1) * v ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg v)
    have k4 : 0 ≤ v ^ 2 := sq_nonneg v
    linarith only [k1, k2, k3, k4]
  refine (Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, sum_two_ends]
  ring

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
/-- The number of a link of a plaquette is at most the root of the sum over the four. -/
theorem link_le_plaq (p : Plaquette4D Nf) : n (Sum.inl (p.1, p.2.1.1)) ≤ √(plaqSum n p) ∧
    n (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ≤ √(plaqSum n p) ∧
      n (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ≤ √(plaqSum n p) ∧
        n (Sum.inl (p.1, p.2.1.2)) ≤ √(plaqSum n p) := by
  have k1 := sq_nonneg (n (Sum.inl (p.1, p.2.1.1)))
  have k2 := sq_nonneg (n (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2)))
  have k3 := sq_nonneg (n (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1)))
  have k4 := sq_nonneg (n (Sum.inl (p.1, p.2.1.2)))
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_,
    Real.le_sqrt_of_sq_le ?_⟩ <;> unfold plaqSum <;> linarith only [k1, k2, k3, k4]

omit [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem plaqSum_nonneg (p : Plaquette4D Nf) : 0 ≤ plaqSum n p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem sum_plaqSum_le : ∑ p : Plaquette4D Nf, plaqSum n p ≤ 24 * ∑ i, n i ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ e : Link4D Nf, n (Sum.inl e) ^ 2 := ⟨_, rfl⟩
  have h1 : ∀ μ : Fin 4, ∑ x : Site4D Nf, n (Sum.inl (x, μ)) ^ 2 ≤ S := fun μ ↦ by
    rw [hS, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ ↦ Finset.single_le_sum
      (f := fun μ ↦ n (Sum.inl (x, μ)) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ μ)
  have h2 : ∀ i κ : Fin 4, ∑ x : Site4D Nf, n (Sum.inl (shiftSite4D x i, κ)) ^ 2 ≤ S :=
    fun i κ ↦ (le_of_eq (sum_next (fun x : Site4D Nf ↦ n (Sum.inl (x, κ)) ^ 2) i)).trans (h1 κ)
  have h3 : ∀ q : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      ∑ x : Site4D Nf, plaqSum n (x, q) ≤ 4 * S := fun q ↦ by
    simp only [plaqSum, Finset.sum_add_distrib]
    linarith only [h1 q.1.1, h2 q.1.1 q.1.2, h2 q.1.2 q.1.1, h1 q.1.2]
  have h4 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have h5 : 0 ≤ ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_le_sum fun q _ ↦ h3 q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, h4, nsmul_eq_mul, Fintype.sum_sum_type, ← hS]
  push_cast
  linarith only [h5]

end Numbers

/-! ## 3. Regular coarse sites, and the numbers of three configurations -/

section Regular

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **A REGULAR COARSE SITE.** Every defect that a coarse site, its four coarse links and the frames
that are held in its block have is at most `η`: the distances from the unit of the plaquettes and of
the framed links of its cube, the root of the mean energy of its frames under their own weight, the
distances of the lines from the value of the coarse link with their means under the law of the link,
and the distances of the held frames from the unit. -/
structure RegularSite (L : ℕ) (m a : ℝ) (V : Link4D Nc → SU2Group) (U : Link4D Nf → SU2Group)
    (r : Site4D Nc × Site4D Nf → SU2Group) (η : ℝ) (y : Site4D Nc) : Prop where
  plaqs : ∀ p ∈ sitePlaqs L y, ‖quat (plaquetteHolonomy4D U p) - 1‖ ≤ η
  framed : ∀ e ∈ cubeLinks L y, ‖quat (framedLink U (framesAt r y) e) - 1‖ ≤ η
  mean : gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ (cubeLinks L y) U q)
    (siteEnergy χ (cubeLinks L y) U) ≤ η ^ 2
  value : ∀ ν, ∀ b ∈ midBlock L,
    ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) - quat (V (y, ν))‖ ≤ η
  lineMean : ∀ ν, ∀ b ∈ midBlock L, gibbsMean (probHaar SU2Group)
    (valueEnergy a L (blockWeight L) U r (y, ν))
      (fun u ↦ ‖quat (framedLine L U r (y, ν) (pt (cubeBase L y) b)) - quat u‖) ≤ η
  own : ∀ z, (coarseOf L z : Site4D Nc) = y → ‖quat (r (y, z)) - 1‖ ≤ η

theorem dist_quat_le_two (g h : SU2Group) : ‖quat g - quat h‖ ≤ 2 := by
  have h1 := norm_sub_le (quat g) (quat h)
  rw [norm_quat, norm_quat] at h1
  linarith only [h1]

/-- A triple moves the distance from the unit by at most its number. -/
theorem dev_le_of_mid {g : Fin 3 → SU2Group} {e η : ℝ} (hg : Mid g e) (h : ‖quat (g 1) - 1‖ ≤ η) :
    ‖quat (g 2) - 1‖ ≤ η + e := by
  have h1 : quat (g 2) - 1 = quat (g 1) - 1 + (quat (g 2) - quat (g 1)) := by abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add h hg.snd)

theorem meanEnergy_nonneg (m : ℝ) (D : Finset (Link4D Nf)) (U : Link4D Nf → SU2Group) :
    0 ≤ gibbsMean (siteHaar Nf) (fun q ↦ m * siteEnergy χ D U q) (siteEnergy χ D U) := by
  have h1 : Continuous fun q : Site4D Nf → SU2Group ↦ m * siteEnergy χ D U q :=
    continuous_const.mul (continuous_siteEnergy D U)
  have h2 := gibbsMean_mono (ν := siteHaar Nf) h1 (continuous_const (y := (0 : ℝ)))
    (continuous_siteEnergy D U) fun q ↦ by
      rw [siteEnergy_eq_sum]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rwa [gibbsMean_const h1] at h2

variable {L : ℕ} {m a : ℝ} {V : Link4D Nc → SU2Group} {x : Fin 3 → StepCell Nf Nc → SU2Group}
  {n : StepCell Nf Nc → ℝ} {η : ℝ}

/-- The lines of a coarse link of three configurations are triples with the number of the link. -/
theorem mid_line (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hx : ∀ i, Mid (fun s ↦ x s i) (n i)) (y : Site4D Nc) (ν : Fin 4) {b : Pt}
    (hb : b ∈ midBlock L) : Mid (fun s ↦ framedLine L (fieldOf (x s)) (framesOf (x s)) (y, ν)
      (pt (cubeBase L y) b)) (lineNumber L n (y, ν)) := by
  have hb' := (own_room hb).1
  have h1 : Mid (fun s ↦ framesOf (x s) (y, pt (cubeBase L y) b)) (siteNumber L n y) :=
    mid_mono (hx (Sum.inr (y, pt (cubeBase L y) b)))
      (frame_le_siteNumber (near_place hL hNf y hb'))
  have h2 : Mid (fun s ↦ axisHol (fieldOf (x s)) (pt (cubeBase L y) b) ν L)
      (L * siteNumber L n y) := mid_axisHol L fun j hj ↦ mid_mono
        (hx (Sum.inl (along (pt (cubeBase L y) b) ν j, ν)))
          (link_le_siteNumber (line_links hL hNf h4 y ν hb hj))
  have h3 : Mid (fun s ↦ framesOf (x s) (shiftSite4D y ν, along (pt (cubeBase L y) b) ν L))
      (siteNumber L n (shiftSite4D y ν)) :=
    mid_mono (hx (Sum.inr (shiftSite4D y ν, along (pt (cubeBase L y) b) ν L)))
      (frame_le_siteNumber (by
        rw [line_end hNf y ν b]
        exact near_place hL hNf (shiftSite4D y ν) hb'))
  refine mid_mono (mid_mul (mid_mul (mid_inv h1) h2) h3) (le_of_eq ?_)
  unfold lineNumber
  ring

/-- **THREE CONFIGURATIONS WHOSE CELLS MOVE ONLY NEAR REGULAR SITES.** Every cell is a triple with
its own number `n i`. If each coarse site that has a moving cell in its cube, or before one that
has, is regular with the small number `η`, then all numbers of the block step are: twice `η` at the
coarse sites that move and `η` at the coarse links and held frames that move. -/
theorem exists_stepTriple (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (hn : ∀ i, 0 ≤ n i) (hx : ∀ i, Mid (fun s ↦ x s i) (n i))
    (hreg : ∀ y, (cellSum L n y ≠ 0 ∨ ∃ ν, cellSum L n (shiftSite4D y ν) ≠ 0) →
      RegularSite L m a V (fieldOf (x 1)) (framesOf (x 1)) η y)
    (h4τ : ∀ y, 4 * siteNumber L n y ≤ η) (hη : 416 * L * η ≤ 1) :
    ∃ (ηs : Site4D Nc → ℝ) (ηl : Link4D Nc → ℝ) (ηo : Site4D Nf → ℝ),
      StepTriple L m a V (fun s ↦ fieldOf (x s)) (fun s ↦ framesOf (x s)) (siteNumber L n) ηs
        (lineNumber L n) ηl (fun z ↦ n (Sum.inr (coarseOf L z, z))) ηo ∧
      (∀ y, cellSum L n y ≠ 0 → ηs y = 2 * η) ∧ (∀ ℓ, lineNumber L n ℓ ≠ 0 → ηl ℓ = η) ∧
        ∀ z, n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ≠ 0 → ηo z = η := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Site4D Nc → ℝ, ∀ y, E y = gibbsMean (siteHaar Nf)
      (fun q ↦ m * siteEnergy χ (cubeLinks L y) (fieldOf (x 1)) q)
        (siteEnergy χ (cubeLinks L y) (fieldOf (x 1))) := ⟨_, fun _ ↦ rfl⟩
  have E0 : ∀ y, 0 ≤ E y := fun y ↦ by
    rw [hE]
    exact meanEnergy_nonneg m _ _
  have η0 : 0 ≤ η := by
    have h1 := h4τ fun _ ↦ 0
    have h2 := siteNumber_nonneg (L := L) (n := n) fun _ ↦ 0
    linarith only [h1, h2]
  -- a line that moves has a site that moves
  have hl : ∀ y ν, lineNumber L n (y, ν) ≠ 0 →
      cellSum L n y ≠ 0 ∨ ∃ ν, cellSum L n (shiftSite4D y ν) ≠ 0 := fun y ν h ↦ by
    by_contra h1
    have h2 : cellSum L n y = 0 := by
      by_contra h3
      exact h1 (Or.inl h3)
    have h3 : cellSum L n (shiftSite4D y ν) = 0 := by
      by_contra h5
      exact h1 (Or.inr ⟨ν, h5⟩)
    refine h ?_
    unfold lineNumber siteNumber
    rw [h2, h3, Real.sqrt_zero, mul_zero, add_zero]
  have big : ∀ y, 2 ≤ 2 + E y := fun y ↦ by linarith only [E0 y]
  refine ⟨fun y ↦ if cellSum L n y = 0 then 2 + E y else 2 * η,
    fun ℓ ↦ if lineNumber L n ℓ = 0 then 2 else η,
    fun z ↦ if n (Sum.inr ((coarseOf L z : Site4D Nc), z)) = 0 then 2 else η, ?_,
    fun y hy ↦ by simp only [hy, ↓reduceIte], fun ℓ hℓ ↦ by simp only [hℓ, ↓reduceIte],
    fun z hz ↦ by simp only [hz, ↓reduceIte]⟩
  refine
    { cs0 := siteNumber_nonneg
      ηs0 := fun y ↦ ?_
      cl0 := lineNumber_nonneg
      links := fun y e he ↦ mid_mono (hx (Sum.inl e)) (link_le_siteNumber he)
      frames := fun y z hz ↦ mid_mono (hx (Sum.inr (y, z))) (frame_le_siteNumber hz)
      plaqs := fun y p hp ↦ ?_
      framed := fun y e he ↦ ?_
      mean := fun y ↦ ?_
      lines := fun y ν b hb ↦ mid_line hL hNf h4 hx y ν hb
      value := fun y ν b hb ↦ ?_
      lineMean := fun y ν b hb ↦ ?_
      still := fun y ν ↦ ?_
      own := fun z ↦ hx (Sum.inr (coarseOf L z, z))
      ownNear := fun z ↦ ?_ }
  · by_cases hy : cellSum L n y = 0
    · simp only [hy, ↓reduceIte]
      linarith only [E0 y]
    · simp only [hy, ↓reduceIte]
      linarith only [η0]
  · by_cases hy : cellSum L n y = 0
    · simp only [hy, ↓reduceIte]
      exact (dev_le_two _).trans (big y)
    · simp only [hy, ↓reduceIte]
      obtain ⟨p1, p2, p3, p4⟩ := sitePlaqs_links hL hNf h4 hp
      have h1 : Mid (fun s ↦ plaquetteHolonomy4D (fieldOf (x s)) p) (4 * siteNumber L n y) :=
        mid_plaquette (mid_mono (hx (Sum.inl (p.1, p.2.1.1))) (link_le_siteNumber p1))
          (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2))) (link_le_siteNumber p2))
          (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1))) (link_le_siteNumber p3))
          (mid_mono (hx (Sum.inl (p.1, p.2.1.2))) (link_le_siteNumber p4))
      have h2 := dev_le_of_mid h1 ((hreg y (Or.inl hy)).plaqs p hp)
      linarith only [h2, h4τ y]
  · by_cases hy : cellSum L n y = 0
    · simp only [hy, ↓reduceIte]
      exact (dev_le_two _).trans (big y)
    · simp only [hy, ↓reduceIte]
      linarith only [(hreg y (Or.inl hy)).framed e he, η0]
  · by_cases hy : cellSum L n y = 0
    · simp only [hy, ↓reduceIte]
      rw [← hE]
      nlinarith only [E0 y, sq_nonneg (E y)]
    · simp only [hy, ↓reduceIte]
      have h1 := (hreg y (Or.inl hy)).mean
      linarith only [h1, sq_nonneg η]
  · by_cases hy : lineNumber L n (y, ν) = 0
    · simp only [hy, ↓reduceIte]
      exact dist_quat_le_two _ _
    · simp only [hy, ↓reduceIte]
      exact (hreg y (hl y ν hy)).value ν b hb
  · by_cases hy : lineNumber L n (y, ν) = 0
    · simp only [hy, ↓reduceIte]
      have h1 : Continuous (valueEnergy a L (blockWeight L) (fieldOf (x 1)) (framesOf (x 1))
          ((y, ν) : Link4D Nc)) := continuous_valueEnergy _ _ _ _ _ _
      have h2 := gibbsMean_mono (ν := probHaar SU2Group) h1
        (f := fun u ↦ ‖quat (framedLine L (fieldOf (x 1)) (framesOf (x 1)) (y, ν)
          (pt (cubeBase L y) b)) - quat u‖) (f' := fun _ ↦ 2)
        (continuous_const.sub continuous_quat).norm continuous_const
        fun u ↦ dist_quat_le_two _ u
      rwa [gibbsMean_const h1] at h2
    · simp only [hy, ↓reduceIte]
      exact (hreg y (hl y ν hy)).lineMean ν b hb
  · by_cases hy : lineNumber L n (y, ν) = 0
    · exact Or.inl hy
    · refine Or.inr ⟨2 * η, by linarith only [η0], by linarith only [hη], fun e he ↦ ?_⟩
      obtain ⟨h1, h2⟩ : NearBlock L y e.1 ∧ NearBlock L y (shiftSite4D e.1 e.2) :=
        (Finset.mem_filter.mp he).2
      have h3 : Mid (fun s ↦ framedLink (fieldOf (x s)) (framesAt (framesOf (x s)) y) e)
          (3 * siteNumber L n y) := mid_framedLink
        (mid_mono (hx (Sum.inl e)) (link_le_siteNumber he))
        (mid_mono (hx (Sum.inr (y, e.1))) (frame_le_siteNumber h1))
        (mid_mono (hx (Sum.inr (y, shiftSite4D e.1 e.2))) (frame_le_siteNumber h2))
      have h5 := dev_le_of_mid h3 ((hreg y (hl y ν hy)).framed e he)
      linarith only [h5, h4τ y, siteNumber_nonneg (L := L) (n := n) y]
  · by_cases hz : n (Sum.inr ((coarseOf L z : Site4D Nc), z)) = 0
    · simp only [hz, ↓reduceIte]
      exact dev_le_two _
    · simp only [hz, ↓reduceIte]
      refine (hreg (coarseOf L z) (Or.inl fun h1 ↦ hz ?_)).own z rfl
      have h2 := frame_le_siteNumber (n := n) (own_near (Nc := Nc) (L := L) z)
      unfold siteNumber at h2
      rw [h1, Real.sqrt_zero] at h2
      exact le_antisymm h2 (hn _)

end Regular

/-! ## 4. The cost of the defects against the gain of all cells -/

section Whole

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {L : ℕ}
  {n : StepCell Nf Nc → ℝ} {η τ : ℝ}

/-- **THE COST OF THE DEFECTS OF THREE CONFIGURATIONS THAT MOVE ONLY NEAR REGULAR SITES** is at most
`η` times the sum of the squares of the numbers of all cells, times the sharpnesses with powers of
the side of the block. -/
theorem stepLoss_le (hL : 0 < L) {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (η0 : 0 ≤ η) (hη : 4 * η ≤ 1) (hs : ∀ y : Site4D Nc, cellSum L n y ≤ η)
    (hl : ∀ ℓ : Link4D Nc, lineNumber L n ℓ ^ 2 ≤ η) {ηs : Site4D Nc → ℝ} {ηl : Link4D Nc → ℝ}
    {ηo : Site4D Nf → ℝ} (h1 : ∀ y, cellSum L n y ≠ 0 → ηs y = 2 * η)
    (h2 : ∀ ℓ, lineNumber L n ℓ ≠ 0 → ηl ℓ = η)
    (h3 : ∀ z, n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ≠ 0 → ηo z = η) :
    stepLoss L m a b (siteNumber L n) ηs (lineNumber L n) ηl
      (fun z ↦ n (Sum.inr (coarseOf L z, z))) ηo ≤
        η * (∑ i, n i ^ 2) * (35640000000 * (m * L ^ 8 + a * L ^ 2 + b)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, n i ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  -- the coarse sites
  have k1 : ∑ y : Site4D Nc, 110000000 * (L : ℝ) ^ 8 *
      ((ηs y + ηs y ^ 2 + siteNumber L n y ^ 2) * siteNumber L n y ^ 2) ≤
        110000000 * (L : ℝ) ^ 8 * (4 * η * (81 * S)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h5 : ∀ y : Site4D Nc, (ηs y + ηs y ^ 2 + siteNumber L n y ^ 2) * siteNumber L n y ^ 2 ≤
        4 * η * cellSum L n y := fun y ↦ by
      rw [sq_siteNumber]
      by_cases hy : cellSum L n y = 0
      · rw [hy, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (cellSum_nonneg y)
        rw [h1 y hy]
        have h6 := mul_le_mul_of_nonneg_left hη η0
        linarith only [h6, hs y]
    refine (Finset.sum_le_sum fun y _ ↦ h5 y).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hS]
    exact sum_cellSum_le
  -- the coarse links
  have k2 : ∑ ℓ : Link4D Nc, 16 * (ηl ℓ + lineNumber L n ℓ ^ 2) * lineNumber L n ℓ ^ 2 ≤
      32 * η * (64 * (L : ℝ) ^ 2 * (81 * S)) := by
    have h5 : ∀ ℓ : Link4D Nc, 16 * (ηl ℓ + lineNumber L n ℓ ^ 2) * lineNumber L n ℓ ^ 2 ≤
        32 * η * lineNumber L n ℓ ^ 2 := fun ℓ ↦ by
      by_cases hy : lineNumber L n ℓ = 0
      · rw [hy, zero_pow two_ne_zero, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [h2 ℓ hy]
        linarith only [hl ℓ]
    refine (Finset.sum_le_sum fun ℓ _ ↦ h5 ℓ).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_sq_lineNumber_le hL).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hS]
    exact sum_cellSum_le
  -- the frames that are held
  have k3 : ∑ z : Site4D Nf, ηo z * n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ^ 2 ≤ η * S := by
    have h5 : ∀ z : Site4D Nf, ηo z * n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ^ 2 =
        η * n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ^ 2 := fun z ↦ by
      by_cases hz : n (Sum.inr ((coarseOf L z : Site4D Nc), z)) = 0
      · rw [hz, zero_pow two_ne_zero, mul_zero, mul_zero]
      · rw [h3 z hz]
    rw [Finset.sum_congr rfl fun z _ ↦ h5 z, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ η0
    have h6 : ∑ z : Site4D Nf, n (Sum.inr ((coarseOf L z : Site4D Nc), z)) ^ 2 ≤
        ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ ↦ Finset.single_le_sum
        (f := fun y : Site4D Nc ↦ n (Sum.inr (y, z)) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (coarseOf L z))
    have h7 : 0 ≤ ∑ e : Link4D Nf, n (Sum.inl e) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hS, Fintype.sum_sum_type]
    linarith only [h6, h7]
  rw [← hS]
  unfold stepLoss
  have p1 := mul_le_mul_of_nonneg_left k1 hm
  have p2 := mul_le_mul_of_nonneg_left k2 ha
  have p3 := mul_le_mul_of_nonneg_left k3 (mul_nonneg two_pos.le hb)
  have q2 : 0 ≤ a * (L : ℝ) ^ 2 * (η * S) := by positivity
  have q3 : 0 ≤ b * (η * S) := by positivity
  linarith only [p1, p2, p3, q2, q3]

/-- **THE COST OF THE PLAQUETTES** of three configurations that move only near regular sites. -/
theorem wilsonLoss_le {κ : ℝ} (hκ : 0 ≤ κ) (η0 : 0 ≤ η) {ηp : Plaquette4D Nf → ℝ}
    (h1 : ∀ p, plaqSum n p ≠ 0 → ηp p = η) :
    2 * κ * ∑ p, ηp p * (4 * √(plaqSum n p)) ^ 2 ≤ η * (∑ i, n i ^ 2) * (768 * κ) := by
  have h2 : ∀ p : Plaquette4D Nf, ηp p * (4 * √(plaqSum n p)) ^ 2 = 16 * η * plaqSum n p :=
    fun p ↦ by
      rw [mul_pow, Real.sq_sqrt (plaqSum_nonneg p)]
      by_cases hp : plaqSum n p = 0
      · rw [hp]
        ring
      · rw [h1 p hp]
        ring
  rw [Finset.sum_congr rfl fun p _ ↦ h2 p, ← Finset.mul_sum]
  have h3 := mul_le_mul_of_nonneg_left (sum_plaqSum_le (n := n))
    (by positivity : 0 ≤ 2 * κ * (16 * η))
  linarith only [h3]

/-- **ALL CELLS GAIN**: if the two ends of every cell are apart by a part of its number, and the
frames that no coarse site reads do not move, the sum of the squares of the changes of all cells is
at least that part of the sum of the squares of the numbers. -/
theorem sum_cellGain_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    {x : Fin 3 → StepCell Nf Nc → SU2Group}
    (hg : ∀ i, 2 / 9 * n i ^ 2 ≤ ends (fun s ↦ x s i) ^ 2)
    (h0 : ∀ y z, ¬ NearBlock L y z → n (Sum.inr (y, z)) = 0) :
    2 / 9 * ∑ i, n i ^ 2 ≤ ∑ y : Site4D Nc,
      cellGain L (fun s ↦ fieldOf (x s)) (fun s ↦ framesOf (x s)) y := by
  unfold cellGain
  rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
  have h1 : 2 / 9 * ∑ e : Link4D Nf, n (Sum.inl e) ^ 2 ≤
      ∑ y : Site4D Nc, ∑ e ∈ cubeLinks L y, ends (fun s ↦ fieldOf (x s) e) ^ 2 := by
    refine le_trans ?_ (le_sum_cubes (Nc := Nc) hL hNf h4
      (f := fun e ↦ ends (fun s ↦ fieldOf (x s) e) ^ 2) fun _ ↦ sq_nonneg _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ hg (Sum.inl e)
  have h2 : 2 / 9 * ∑ p : Site4D Nc × Site4D Nf, n (Sum.inr p) ^ 2 ≤
      ∑ y : Site4D Nc, ∑ z ∈ nearFine L y, ends (fun s ↦ framesOf (x s) (y, z)) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have h3 : ∑ z ∈ nearFine L y, n (Sum.inr (y, z)) ^ 2 = ∑ z, n (Sum.inr (y, z)) ^ 2 :=
      Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ by
        rw [h0 y z fun h5 ↦ hz (mem_nearFine.mpr h5), zero_pow two_ne_zero]
    rw [← h3, Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ ↦ hg (Sum.inr (y, z))
  linarith only [h1, h2]

end Whole

/-! ## 5. The whole potential of one block step -/

section Potential

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]

/-- **THE POTENTIAL OF ONE BLOCK STEP OVER WILSON'S ENERGY** of the fine field at the sharpness `κ`,
with the coarse field `V` held: a function of all fine links and of all frames. -/
def stepPot (L : ℕ) (κ m a b : ℝ) (V : Link4D Nc → SU2Group) (x : StepCell Nf Nc → SU2Group) : ℝ :=
  κ * ∑ p, ‖quat (plaquetteHolonomy4D (fieldOf x) p) - 1‖ ^ 2 +
    stepPart L m a b V (fieldOf x) (framesOf x)

/-- **THE SHARPNESSES THAT PAY FOR THE GAIN `K` OF EVERY CELL.** The plaquettes pay the part `θ` of
the frames, the frames pay the part `θ'` of the lines, and the three pay `K`. -/
structure Sharp (L : ℕ) (κ m a b K θ θ' : ℝ) : Prop where
  κ0 : 0 ≤ κ
  m0 : 0 ≤ m
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  K0 : 0 ≤ K
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1
  θ0' : 0 ≤ θ'
  θ1' : θ' ≤ 1
  plaqs : θ * (m * (46656 * L ^ 6)) * 81 ≤ κ / 4
  frames : θ' * (a * (2601 * L ^ 2)) * 8 ≤ θ * m / 4
  gain : K * (3125000000000 * L ^ 6) ≤ θ * m / 4
  gain' : K * (3125000000000 * L ^ 6) ≤ 3 / 8 * (θ' * a)
  gain'' : K * (3125000000000 * L ^ 6) ≤ b / 2

variable {L : ℕ} {κ m a b K θ θ' η : ℝ} {V : Link4D Nc → SU2Group} {n : StepCell Nf Nc → ℝ}

/-- **THE POTENTIAL OF ONE BLOCK STEP IS CONVEX IN ALL CELLS THAT MOVE NEAR REGULAR SITES.** For
three configurations of which every cell is a triple with its own number, whose moving cells lie
near regular coarse sites only, the second difference of the whole potential is at least `K / 9`
times the sum of the squares of the numbers. -/
theorem second_cells_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : Sharp L κ m a b K θ θ') {x : Fin 3 → StepCell Nf Nc → SU2Group} (hn : ∀ i, 0 ≤ n i)
    (hx : ∀ i, Mid (fun s ↦ x s i) (n i))
    (hg : ∀ i, 2 / 9 * n i ^ 2 ≤ ends (fun s ↦ x s i) ^ 2)
    (h0 : ∀ y z, ¬ NearBlock L y z → n (Sum.inr (y, z)) = 0)
    (hreg : ∀ y, (cellSum L n y ≠ 0 ∨ ∃ ν, cellSum L n (shiftSite4D y ν) ≠ 0) →
      RegularSite L m a V (fieldOf (x 1)) (framesOf (x 1)) η y)
    (hτ : 4 * L * √(∑ i, n i ^ 2) ≤ η) (hη : 416 * L * η ≤ 1)
    (hK : 35640000000 * η * (m * L ^ 8 + a * L ^ 2 + b + κ) ≤ K / 9) :
    K / 9 * ∑ i, n i ^ 2 ≤ second fun s ↦ stepPot L κ m a b V (x s) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, n i ^ 2 := ⟨_, rfl⟩
  obtain ⟨τ, hτe⟩ : ∃ τ, τ = √(∑ i, n i ^ 2) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have τ0 : 0 ≤ τ := by
    rw [hτe]
    exact Real.sqrt_nonneg _
  have hSτ : S = τ ^ 2 := by
    rw [hτe, ← hS, Real.sq_sqrt S0]
  rw [← hτe] at hτ
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLτ : τ ≤ L * τ := le_mul_of_one_le_left τ0 L1
  have η0 : 0 ≤ η := by linarith only [hτ, hLτ, τ0]
  have hη1 : 416 * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right L1 η0
    linarith only [h1, hη]
  have hsq : η ^ 2 ≤ η := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hη1, η0] : η ≤ 1) η0
    linarith only [h1]
  have hs : ∀ y : Site4D Nc, siteNumber L n y ≤ τ := fun y ↦ by
    rw [hτe]
    exact Real.sqrt_le_sqrt (cellSum_le_all y)
  have hc : ∀ y : Site4D Nc, cellSum L n y ≤ η := fun y ↦ by
    have h1 := cellSum_le_all (L := L) (n := n) y
    rw [← hS, hSτ] at h1
    have h2 := pow_le_pow_left₀ τ0 (by linarith only [hτ, hLτ, τ0] : τ ≤ η) 2
    linarith only [h1, h2, hsq]
  have hl : ∀ ℓ : Link4D Nc, lineNumber L n ℓ ^ 2 ≤ η := fun ℓ ↦ by
    have h1 : lineNumber L n ℓ ≤ η := by
      unfold lineNumber
      have h2 := mul_le_mul_of_nonneg_left (hs ℓ.1) (by linarith only [L1] : 0 ≤ (L : ℝ) + 1)
      linarith only [h2, hs (shiftSite4D ℓ.1 ℓ.2), hτ, hLτ, τ0]
    exact (pow_le_pow_left₀ (lineNumber_nonneg ℓ) h1 2).trans hsq
  obtain ⟨ηs, ηl, ηo, T, e1, e2, e3⟩ := exists_stepTriple hL hNf h4 hn hx hreg
    (fun y ↦ by linarith only [hs y, hτ, hLτ]) hη
  -- the plaquettes
  have hp : ∀ p, Mid (fun s ↦ plaquetteHolonomy4D (fieldOf (x s)) p) (4 * √(plaqSum n p)) :=
    fun p ↦ by
      obtain ⟨p1, p2, p3, p4⟩ := link_le_plaq (n := n) p
      exact mid_plaquette (mid_mono (hx (Sum.inl (p.1, p.2.1.1))) p1)
        (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.1, p.2.1.2))) p2)
        (mid_mono (hx (Sum.inl (shiftSite4D p.1 p.2.1.2, p.2.1.1))) p3)
        (mid_mono (hx (Sum.inl (p.1, p.2.1.2))) p4)
  obtain ⟨ηp, hηp⟩ : ∃ ηp : Plaquette4D Nf → ℝ,
      ∀ p, ηp p = if plaqSum n p = 0 then 2 else η := ⟨_, fun _ ↦ rfl⟩
  have hd : ∀ p, ‖quat (plaquetteHolonomy4D (fieldOf (x 1)) p) - 1‖ ≤ ηp p := fun p ↦ by
    rw [hηp]
    by_cases h1 : plaqSum n p = 0
    · simp only [h1, ↓reduceIte]
      exact dev_le_two _
    · simp only [h1, ↓reduceIte]
      have h2 := own_plaq (Nc := Nc) hL hNf h4 p
      refine (hreg (coarseOf L p.1) (Or.inl fun h3 ↦ h1 ?_)).plaqs p h2
      obtain ⟨p1, p2, p3, p4⟩ := sitePlaqs_links hL hNf h4 h2
      have h5 : ∀ e ∈ cubeLinks L (coarseOf L p.1 : Site4D Nc), n (Sum.inl e) = 0 := fun e he ↦ by
        have h6 := link_le_siteNumber (n := n) he
        unfold siteNumber at h6
        rw [h3, Real.sqrt_zero] at h6
        exact le_antisymm h6 (hn _)
      unfold plaqSum
      rw [h5 _ p1, h5 _ p2, h5 _ p3, h5 _ p4]
      ring
  have w := second_wilson_ge (U := fun s ↦ fieldOf (x s)) h.κ0 hp hd
  have q := second_step_cells_ge hL hNf h4 T h.m0 h.a0 h.b0 h.κ0 h.θ0 h.θ1 h.θ0' h.θ1' h.plaqs
    h.frames h.K0 h.gain h.gain' h.gain''
    (Ψ := fun U ↦ κ * ∑ p, ‖quat (plaquetteHolonomy4D U p) - 1‖ ^ 2) w
  have l1 := stepLoss_le (n := n) hL h.m0 h.a0 h.b0 η0 (by linarith only [hη1, η0]) hc hl e1 e2 e3
  have l2 := wilsonLoss_le (n := n) (ηp := ηp) h.κ0 η0 fun p hp ↦ by
    rw [hηp]
    simp only [hp, ↓reduceIte]
  have g1 := mul_le_mul_of_nonneg_left (sum_cellGain_ge hL hNf h4 hg h0) h.K0
  have g2 := mul_le_mul_of_nonneg_right hK S0
  have g3 : 0 ≤ κ * (η * S) := mul_nonneg h.κ0 (mul_nonneg η0 S0)
  rw [← hS] at l1 l2 g1 ⊢
  unfold stepPot
  refine le_trans ?_ q
  linarith only [l1, l2, g1, g2, g3]

end Potential

/-! ## 6. The potential in the exponential charts -/

section Charts

variable {Nf Nc : Fin 4 → ℕ}

/-- The point of the product with the coordinates `z` in the exponential charts round `P`. -/
def chartPoint (P : StepCell Nf Nc → SU2Group) (z : StepCell Nf Nc → Tangent2) :
    StepCell Nf Nc → SU2Group := fun i ↦ chartE (z i) * P i

variable [∀ μ, NeZero (Nf μ)]

/-- A direction moves a cell that the coarse site `y` reads: a frame of `y` in its cube, or a link
of the cube. -/
def Moves (L : ℕ) (v : StepCell Nf Nc → Tangent2) (y : Site4D Nc) : Prop :=
  (∃ z, NearBlock L y z ∧ v (Sum.inr (y, z)) ≠ 0) ∨ ∃ e ∈ cubeLinks L y, v (Sum.inl e) ≠ 0

variable [∀ μ, NeZero (Nc μ)] {L : ℕ} {κ m a b K θ θ' η : ℝ} {V : Link4D Nc → SU2Group}
  {P : StepCell Nf Nc → SU2Group} {z v : StepCell Nf Nc → Tangent2}

/-- **THE POTENTIAL IN THE CHARTS HAS A GAP ON THE DIRECTIONS THAT MOVE CELLS ONLY NEAR REGULAR
SITES.** -/
theorem second_chart_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : Sharp L κ m a b K θ θ') (hz : ∀ i, ‖z i‖ ≤ 1 / 20) (hv : ∀ i, ‖v i‖ ≤ 1 / 20)
    (h0 : ∀ y w, ¬ NearBlock L y w → v (Sum.inr (y, w)) = 0)
    (hreg : ∀ y, (Moves L v y ∨ ∃ ν, Moves L v (shiftSite4D y ν)) → RegularSite L m a V
      (fieldOf (chartPoint P z)) (framesOf (chartPoint P z)) η y)
    (hτ : 6 * L * √(∑ i, ‖v i‖ ^ 2) ≤ η) (hη : 416 * L * η ≤ 1)
    (hK : 35640000000 * η * (m * L ^ 8 + a * L ^ 2 + b + κ) ≤ K / 9) :
    K / 4 * ∑ i, ‖v i‖ ^ 2 ≤
      second fun s ↦ stepPot L κ m a b V (chartPoint P fun i ↦ z i + dir3 s • v i) := by
  have hp : ∀ i, ‖z i + v i‖ ≤ 1 / 10 := fun i ↦
    (norm_add_le _ _).trans (by linarith only [hz i, hv i])
  have hm : ∀ i, ‖z i - v i‖ ≤ 1 / 10 := fun i ↦
    (norm_sub_le _ _).trans (by linarith only [hz i, hv i])
  have hz' : ∀ i, ‖z i‖ ≤ 1 / 10 := fun i ↦ (hz i).trans (by norm_num)
  have e1 : (chartPoint P fun i ↦ z i + dir3 1 • v i) = chartPoint P z := by
    funext i
    change chartE (z i + dir3 1 • v i) * P i = chartE (z i) * P i
    rw [add_dir3_one]
  have hmove : ∀ y : Site4D Nc, cellSum L (fun i ↦ 3 / 2 * ‖v i‖) y ≠ 0 → Moves L v y :=
    fun y hy ↦ by
      rcases exists_moved hy with ⟨w, hw, h1⟩ | ⟨e, he, h1⟩
      · exact Or.inl ⟨w, hw, fun h2 ↦ h1 (by rw [h2, norm_zero, mul_zero])⟩
      · exact Or.inr ⟨e, he, fun h2 ↦ h1 (by rw [h2, norm_zero, mul_zero])⟩
  have hsum : ∑ i, (3 / 2 * ‖v i‖) ^ 2 = (3 / 2) ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_pow _ _ _
  have key := second_cells_ge (V := V) (η := η) hL hNf h4 h
    (x := fun s ↦ chartPoint P fun i ↦ z i + dir3 s • v i) (n := fun i ↦ 3 / 2 * ‖v i‖)
    (fun i ↦ by positivity)
    (fun i ↦ mid_mul_const (mid_chartE (hz' i) (hp i) (hm i)) (P i))
    (fun i ↦ by
      have h1 := sq_ends_chartE_ge (hp i) (hm i)
      have h2 : ends (fun s ↦ chartPoint P (fun i ↦ z i + dir3 s • v i) i) =
          ends fun s ↦ chartE (z i + dir3 s • v i) :=
        ends_mul_const (fun s ↦ chartE (z i + dir3 s • v i)) (P i)
      rw [h2]
      linarith only [h1])
    (fun y w hw ↦ by rw [h0 y w hw, norm_zero, mul_zero])
    (fun y hy ↦ by
      rw [e1]
      refine hreg y ?_
      rcases hy with h1 | ⟨ν, h1⟩
      · exact Or.inl (hmove y h1)
      · exact Or.inr ⟨ν, hmove _ h1⟩)
    (by
      rw [hsum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      linarith only [hτ]) hη hK
  rw [hsum] at key
  linarith only [key]

/-- The same with the densities of Haar measure in the charts of any set of cells. -/
theorem second_chart_density_ge (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : Sharp L κ m a b K θ θ') (hz : ∀ i, ‖z i‖ ≤ 1 / 20) (hv : ∀ i, ‖v i‖ ≤ 1 / 20)
    (h0 : ∀ y w, ¬ NearBlock L y w → v (Sum.inr (y, w)) = 0)
    (hreg : ∀ y, (Moves L v y ∨ ∃ ν, Moves L v (shiftSite4D y ν)) → RegularSite L m a V
      (fieldOf (chartPoint P z)) (framesOf (chartPoint P z)) η y)
    (hτ : 6 * L * √(∑ i, ‖v i‖ ^ 2) ≤ η) (hη : 416 * L * η ≤ 1)
    (hK : 35640000000 * η * (m * L ^ 8 + a * L ^ 2 + b + κ) ≤ K / 9)
    (A : Finset (StepCell Nf Nc)) :
    (K / 4 - jacFormConst su2Subgroup isClosed_su2Subgroup) * ∑ i, ‖v i‖ ^ 2 ≤
      second fun s ↦ stepPot L κ m a b V (chartPoint P fun i ↦ z i + dir3 s • v i) +
        ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i + dir3 s • v i) := by
  have h1 := second_chart_ge hL hNf h4 h hz hv h0 hreg hτ hη hK
  have h2 : -(jacFormConst su2Subgroup isClosed_su2Subgroup * ∑ i, ‖v i‖ ^ 2) ≤
      second fun s ↦ ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup
        (z i + dir3 s • v i) := by
    rw [second_sum A fun s i ↦ negLogJac su2Subgroup isClosed_su2Subgroup (z i + dir3 s • v i)]
    have h3 : ∀ i ∈ A, -(jacFormConst su2Subgroup isClosed_su2Subgroup * ‖v i‖ ^ 2) ≤
        second fun s ↦ negLogJac su2Subgroup isClosed_su2Subgroup (z i + dir3 s • v i) :=
      fun i _ ↦ (abs_le.mp (abs_second_negLogJac_le
        ((norm_add_le _ _).trans (by linarith only [hz i, hv i]))
          ((norm_sub_le _ _).trans (by linarith only [hz i, hv i])))).1
    refine le_trans ?_ (Finset.sum_le_sum h3)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_
      (jacFormConst_nonneg su2Subgroup isClosed_su2Subgroup))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [second_add (fun s ↦ stepPot L κ m a b V (chartPoint P fun i ↦ z i + dir3 s • v i))
    fun s ↦ ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i + dir3 s • v i)]
  linarith only [h1, h2]

open Filter Topology in
/-- **THE GAP OF ONE BLOCK STEP IN THE CHARTS**, in the form that the second derivative along a line
takes: for every direction `v` whose moving cells lie near regular sites, and every small `t`. -/
theorem eventually_gap (hL : 0 < L) (hNf : ∀ μ, Nf μ = L * Nc μ) (h4 : ∀ μ, 4 ≤ Nc μ)
    (h : Sharp L κ m a b K θ θ') (hz : ∀ i, ‖z i‖ ≤ 1 / 20)
    (h0 : ∀ y w, ¬ NearBlock L y w → v (Sum.inr (y, w)) = 0)
    (hreg : ∀ y, (Moves L v y ∨ ∃ ν, Moves L v (shiftSite4D y ν)) → RegularSite L m a V
      (fieldOf (chartPoint P z)) (framesOf (chartPoint P z)) η y)
    (η0 : 0 < η) (hη : 416 * L * η ≤ 1)
    (hK : 35640000000 * η * (m * L ^ 8 + a * L ^ 2 + b + κ) ≤ K / 9)
    (A : Finset (StepCell Nf Nc)) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (K / 4 - jacFormConst su2Subgroup isClosed_su2Subgroup) * (∑ i, ‖v i‖ ^ 2) * t ^ 2 ≤
      second fun s ↦ stepPot L κ m a b V (chartPoint P fun i ↦ z i + dir3 s • (t • v i)) +
        ∑ i ∈ A, negLogJac su2Subgroup isClosed_su2Subgroup (z i + dir3 s • (t • v i)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = √(∑ i, ‖v i‖ ^ 2) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by
    rw [hW]
    exact Real.sqrt_nonneg _
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : 0 < 6 * (L : ℝ) * (W + 1) := by positivity
  filter_upwards [Ioc_mem_nhdsGT (div_pos η0 hpos)] with t ht
  obtain ⟨t0, ht⟩ := ht
  have h1 : t * (6 * (L : ℝ) * (W + 1)) ≤ η := (le_div_iff₀ hpos).mp ht
  have hsum : ∑ i, ‖t • v i‖ ^ 2 = t ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg t0.le, mul_pow]
  have hroot : √(∑ i, ‖t • v i‖ ^ 2) = t * W := by
    rw [hsum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq t0.le, ← hW]
  have h2 : 0 ≤ t * (L : ℝ) := by positivity
  have h3 : 6 * (L : ℝ) * (t * W) ≤ η := by linarith only [h1, h2]
  have h5 : t * W ≤ L * (t * W) := le_mul_of_one_le_left (by positivity) L1
  have h6 : η ≤ L * η := le_mul_of_one_le_left η0.le L1
  have hv : ∀ i, ‖t • v i‖ ≤ 1 / 20 := fun i ↦ by
    have h7 : ‖t • v i‖ ≤ √(∑ i, ‖t • v i‖ ^ 2) := Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun i ↦ ‖t • v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
    rw [hroot] at h7
    linarith only [h7, h3, h5, h6, hη]
  have hmove : ∀ y : Site4D Nc, Moves L (fun i ↦ t • v i) y → Moves L v y := fun y hy ↦ by
    rcases hy with ⟨w, hw, h7⟩ | ⟨e, he, h7⟩
    · refine Or.inl ⟨w, hw, fun h8 ↦ h7 ?_⟩
      change t • v (Sum.inr (y, w)) = 0
      rw [h8, smul_zero]
    · refine Or.inr ⟨e, he, fun h8 ↦ h7 ?_⟩
      change t • v (Sum.inl e) = 0
      rw [h8, smul_zero]
  have key := second_chart_density_ge (v := fun i ↦ t • v i) hL hNf h4 h hz hv
    (fun y w hw ↦ by rw [h0 y w hw, smul_zero])
    (fun y hy ↦ hreg y (by
      rcases hy with h7 | ⟨ν, h7⟩
      · exact Or.inl (hmove y h7)
      · exact Or.inr ⟨ν, hmove _ h7⟩))
    (by
      rw [hroot]
      exact h3) hη hK A
  rw [hsum] at key
  linarith only [key]

end Charts

end

end Aperanton.ThePotentialOfOneBlockStepHasAGapInChartsWhereItsCellsAreRegular4D
