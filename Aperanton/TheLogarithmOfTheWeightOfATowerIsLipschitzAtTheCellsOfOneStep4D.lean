/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
import Aperanton.ATowerOfMatrixFieldsInExponentialChartsRoundReferenceValues4D
/-!
# The logarithm of the weight of a tower is Lipschitz at the cells of one step

Namespace `Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D`.

## What it binds

The density of `T` block steps with random frames over Wilson's weight, as a product of factors
(root 3002): for every coarse site the weight of its frames divided by its integral over the frames,
for every coarse link its law round the mean of the framed lines, and the plaquettes of the finest
lattice. `ChangeSize s e` is a size `e` of changes of group elements that does not grow in products
and inverses and bounds the change of the class function `s`; for matrices it is a multiple of the
distance (`matrixSize`). `weightSlope T β m a j` is `648 m j + 16 a j + a (j + 1)`, and `24 |β|`
more at the last step.

## What it proves

1. ONE STEP (`sum_frames_le`, `sum_lines_le`, `sum_plaquettes_le`): the changes of all factors of a
   step, for a change of `D` fine links and of the frames at `Z` fine sites, added up. A fine link
   lies in at most `81` cubes; the lines that pass a fine link are `L` for each axis and carry the
   weight `1 / L ^ 4`.
2. THE TOWER (`sum_abs_logFactor_sub_le`): two fields of all cells that agree off a set `Y` of cells
   of the step `j`, with values that differ at most by the size `ε`: the changes of the logarithms
   of all factors add up to at most the number of the cells of `Y` times `weightSlope T β m a j`
   times `ε`. Wilson's coupling enters at the last step alone, the coarsest field nowhere.
3. THE CHARTS (`logLipschitz_ballCharts`): the logarithm of the weight has the constant `ballSlope`
   in the exponential charts of every ball, whatever is known.
4. THE EFFECTIVE WEIGHT SPLITS (`effWeight_exchange_of_rare_and_curved`): the mixed difference of
   its logarithm falls exponentially with the distance of the two changes, for matrix fields, from
   two properties of the law over one coarsest field in one ball (`RareAndCurved`): the chance of a
   rough ball over every clean outside, and a twisted gap of its effective potential.

## The use

Root 3098 asks for three properties of a law in a ball. One of them, the constant of the logarithm
of the weight, holds for every tower with an explicit number and is no longer asked.

## The proof

The change of a product of group elements is at most the sum of the changes. Every factor reads few
links and frames, and the normings are integrals of the same exponentials, so their logarithms move
at most by the largest change of the exponent. The sums over the factors are exchanged with the sums
over the changed links and sites.

## The row

Root 3002 has the factors and what they read, root 3098 the charts and the exchange.

## The constants at the values the hypotheses force

With a coupling `κ`, `m`, `a` and `β` of the size `κ` times powers of the side and of the logarithm
of `κ`, the constant of a ball is a power of `κ` times the number of its cells. It enters
`BallNumbers` as a factor of the loss of the finer levels, which falls exponentially with the radius
of a ball.

## The controls

A change at no cell changes nothing. The forged claim leaves the frames out of the slope: for
`a = 0` and `β = 0` a change of one frame moves the weight of the frames.

## The names it supplies

`ChangeSize`; `ChangeSize.nonneg`; `ChangeSize.line`; `lineSize`; `ChangeSize.framed`;
`ChangeSize.pull`; `ChangeSize.energy`; `plaqSize`; `ChangeSize.plaquette`;
`abs_log_integral_exp_sub_le`; `ChangeSize.logLink`; `ChangeSize.logFrames`; `zero_le_ite`;
`sum_ite_mem_le`; `shift_injective`; `sum_links_at_le`; `sum_frames_le`; `sum_blockWeight_mul`;
`sum_lines_le`; `sum_plaquettes_le`; `linksIn`; `sitesIn`; `mem_linksIn`; `mem_sitesIn`;
`linksIn_eq_empty`; `sitesIn_eq_empty`; `card_in_le`; `size_links`; `size_frames`; `coarseCount`;
`sum_coarse_le`; `sum_logFrames_le`; `sum_logLinks_le`; `sum_logPlaquettes_le`; `weightSlope`;
`sum_range_le_single`; `sum_abs_logFactor_sub_le`; `matrixSize`; `changeSize_matrixSize`;
`abs_trace_sub_le`; `norm_toLp_sub_le`; `chartSlope`; `chartSlope_nonneg`; `matrixSize_expAt_le`;
`matrixSize_cellChart_le`; `ballSlope`; `weightSlope_nonneg`; `ballSlope_mono`;
`card_siteBall_le`; `logLipschitz_ballCharts`; `RareAndCurved`; `lawInBalls_of_rareAndCurved`;
`effWeight_exchange_of_rare_and_curved`.

## The domain of the statements

Items 1 and 2: every compact group with a countable base and every continuous function `s` with a
size of changes, every torus of four dimensions, all sides of the blocks, `m, a ≥ 0`, every `β`.
Items 3 and 4: every closed subgroup of the unitary matrices. The chance of a rough ball and the
twisted gap are hypotheses of item 4.
-/

set_option autoImplicit false

namespace Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LieExpHaarJacobian4D
open Aperanton.SimpleLieMatrixReduction4D (frobNorm frobNorm_zero frobNorm_add_le
  frobNorm_conjTranspose frobNorm_unitary_mul_left frobNorm_unitary_mul_right)
open Aperanton.StapledKernelSecondOrderTermForAUnitaryCarrier4D (abs_re_trace_mul_le_frobNorm)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D (along along_one along_injective)
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero, lineHol_succ → axisHol_succ
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.ACoarsePlaquetteIsPaidByTheNoiseOfItsSidesAndTheFramesOfItsCorners4D
  (sum_blockWeight_eq_one)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells (mem_ball)
open Aperanton.FourFunctionsOfInterpolatedPoints4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (Beside)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.OneCellForTheFramesOfASite4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D
open Aperanton.EffectiveWeightOfATowerInAnyGauge4D
open Aperanton.CleanBallInCharts4D
open Aperanton.FinerWeightInTheMiddleOfABall4D
open Aperanton.SecondInputFromTheFinestLevelDown4D
open Aperanton.EffectiveWeightOfATowerFromBowls4D
open Aperanton.ExponentialChartsOfCells4D
open Aperanton.TowerInExponentialCharts4D

noncomputable section
/-! ## 1. The size of a change, and the factors of one step -/

section Sizes

/-- A SIZE FOR CHANGES of the elements of a group, for which the function `s` has the constant one:
it does not grow in products and inverses. For a group of unitary matrices it is a multiple of the
distance of two matrices. -/
structure ChangeSize {G : Type*} [Group G] (s : G → ℝ) (e : G → G → ℝ) : Prop where
  self : ∀ u, e u u = 0
  mul : ∀ u u' v v', e (u * v) (u' * v') ≤ e u u' + e v v'
  inv : ∀ u u', e u⁻¹ u'⁻¹ ≤ e u u'
  lip : ∀ u u', |s u - s u'| ≤ e u u'

variable {G : Type*} [Group G] {s : G → ℝ} {e : G → G → ℝ} {Nf Nc : Fin 4 → ℕ}

theorem ChangeSize.nonneg (h : ChangeSize s e) (u u' : G) : 0 ≤ e u u' :=
  (abs_nonneg _).trans (h.lip u u')

theorem ChangeSize.line (h : ChangeSize s e) (U U' : Link4D Nf → G) (z : Site4D Nf) (ν : Fin 4)
    (n : ℕ) : e (axisHol U z ν n) (axisHol U' z ν n) ≤
      ∑ i ∈ Finset.range n, e (U (along z ν i, ν)) (U' (along z ν i, ν)) := by
  induction n with
  | zero => rw [axisHol_zero, axisHol_zero, h.self, Finset.sum_range_zero]
  | succ n ih =>
    rw [axisHol_succ, axisHol_succ, Finset.sum_range_succ]
    exact (h.mul _ _ _ _).trans (add_le_add ih le_rfl)

/-- The size of the change of one line of a coarse link: of the frames at its two ends and of its
fine links. -/
def lineSize (e : G → G → ℝ) (L : ℕ) (U U' : Link4D Nf → G) (r r' : Site4D Nc × Site4D Nf → G)
    (ℓ : Link4D Nc) (z : Site4D Nf) : ℝ :=
  e (r (ℓ.1, z)) (r' (ℓ.1, z)) +
    ∑ i ∈ Finset.range L, e (U (along z ℓ.2 i, ℓ.2)) (U' (along z ℓ.2 i, ℓ.2)) +
      e (r (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L)) (r' (shiftSite4D ℓ.1 ℓ.2, along z ℓ.2 L))

theorem ChangeSize.framed (h : ChangeSize s e) (L : ℕ) (U U' : Link4D Nf → G)
    (r r' : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (z : Site4D Nf) :
    e (framedLine L U r ℓ z) (framedLine L U' r' ℓ z) ≤ lineSize e L U U' r r' ℓ z :=
  (h.mul _ _ _ _).trans (add_le_add
    ((h.mul _ _ _ _).trans (add_le_add (h.inv _ _) (h.line U U' z ℓ.2 L))) le_rfl)

theorem ChangeSize.pull [∀ μ, NeZero (Nf μ)] (h : ChangeSize s e)
    {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) (L : ℕ) (U U' : Link4D Nf → G)
    (r r' : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v v' : G) :
    |linePull s L w U r ℓ v - linePull s L w U' r' ℓ v'| ≤
      ∑ z, w ℓ z * (lineSize e L U U' r r' ℓ z + e v v') := by
  unfold linePull
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw ℓ z)]
  exact mul_le_mul_of_nonneg_left ((h.lip _ _).trans ((h.mul _ _ _ _).trans
    (add_le_add (h.framed L U U' r r' ℓ z) (h.inv _ _)))) (hw ℓ z)

theorem ChangeSize.energy (h : ChangeSize s e) (D : Finset (Link4D Nf)) (U U' : Link4D Nf → G)
    (q q' : Site4D Nf → G) : |siteEnergy s D U q - siteEnergy s D U' q'| ≤
      ∑ ℓ ∈ D, (e (q ℓ.1) (q' ℓ.1) + e (U ℓ) (U' ℓ) +
        e (q (shiftSite4D ℓ.1 ℓ.2)) (q' (shiftSite4D ℓ.1 ℓ.2))) := by
  unfold siteEnergy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact (h.lip _ _).trans ((h.mul _ _ _ _).trans (add_le_add
    ((h.mul _ _ _ _).trans (add_le_add (h.inv _ _) le_rfl)) le_rfl))

/-- The size of the change of the four links of a plaquette. -/
def plaqSize (e : G → G → ℝ) (U U' : Link4D Nf → G) (p : Plaquette4D Nf) : ℝ :=
  e (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1)) +
    e (U (shiftSite4D p.1 p.2.1.1, p.2.1.2)) (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
    e (U (shiftSite4D p.1 p.2.1.2, p.2.1.1)) (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)) +
    e (U (p.1, p.2.1.2)) (U' (p.1, p.2.1.2))

theorem ChangeSize.plaquette (h : ChangeSize s e) (U U' : Link4D Nf → G) (p : Plaquette4D Nf) :
    |s (plaquetteHolonomy4D U p) - s (plaquetteHolonomy4D U' p)| ≤ plaqSize e U U' p :=
  (h.lip _ _).trans ((h.mul _ _ _ _).trans (add_le_add ((h.mul _ _ _ _).trans (add_le_add
    (h.mul _ _ _ _) (h.inv _ _))) (h.inv _ _)))

/-- The logarithms of the integrals of two exponentials differ at most by the largest difference of
the exponents. -/
theorem abs_log_integral_exp_sub_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] [NeZero ν]
    {f g : Y → ℝ} (hf : Continuous fun y ↦ Real.exp (f y))
    (hg : Continuous fun y ↦ Real.exp (g y)) {b : ℝ} (h : ∀ y, |f y - g y| ≤ b) :
    |Real.log (∫ y, Real.exp (f y) ∂ν) - Real.log (∫ y, Real.exp (g y) ∂ν)| ≤ b := by
  have h1 : 0 < ∫ y, Real.exp (f y) ∂ν := integral_pos_cont hf fun y ↦ Real.exp_pos _
  have h2 : 0 < ∫ y, Real.exp (g y) ∂ν := integral_pos_cont hg fun y ↦ Real.exp_pos _
  have h3 : ∫ y, Real.exp (f y) ∂ν ≤ Real.exp b * ∫ y, Real.exp (g y) ∂ν :=
    integral_le_exp_mul hf hg fun y ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h y)).2])
  have h4 : ∫ y, Real.exp (g y) ∂ν ≤ Real.exp b * ∫ y, Real.exp (f y) ∂ν :=
    integral_le_exp_mul hg hf fun y ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h y)).1])
  have h5 := Real.log_le_log h1 h3
  have h6 := Real.log_le_log h2 h4
  rw [Real.log_mul (Real.exp_pos b).ne' h2.ne', Real.log_exp] at h5
  rw [Real.log_mul (Real.exp_pos b).ne' h1.ne', Real.log_exp] at h6
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ μ, NeZero (Nf μ)]

/-- THE LOGARITHM OF THE LAW OF A COARSE LINK, changed at the fine links, the frames and the value
of the link. -/
theorem ChangeSize.logLink (h : ChangeSize s e) (hs : Continuous s) {a : ℝ} (ha : 0 ≤ a)
    {w : Link4D Nc → Site4D Nf → ℝ} (hw : ∀ ℓ z, 0 ≤ w ℓ z) (L : ℕ) (U U' : Link4D Nf → G)
    (r r' : Site4D Nc × Site4D Nf → G) (ℓ : Link4D Nc) (v v' : G) :
    |Real.log (linkLaw s a L w U r ℓ v) - Real.log (linkLaw s a L w U' r' ℓ v')| ≤
      a * ∑ z, w ℓ z * (2 * lineSize e L U U' r r' ℓ z + e v v') := by
  have h1 : ∀ (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G) (v : G),
      Real.log (linkLaw s a L w U r ℓ v) = a * linePull s L w U r ℓ v -
        Real.log (∫ u, Real.exp (a * linePull s L w U r ℓ u) ∂probHaar G) := fun U r v ↦ by
    unfold linkLaw
    rw [Real.log_div (Real.exp_pos _).ne' (linkNorm_pos hs a L w U r ℓ).ne', Real.log_exp]
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ z, w ℓ z * (lineSize e L U U' r r' ℓ z + e v v') := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ z, w ℓ z * lineSize e L U U' r r' ℓ z := ⟨_, rfl⟩
  have h2 : |a * linePull s L w U r ℓ v - a * linePull s L w U' r' ℓ v'| ≤ a * S₁ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, hS₁]
    exact mul_le_mul_of_nonneg_left (h.pull hw L U U' r r' ℓ v v') ha
  have h3 : |Real.log (∫ u, Real.exp (a * linePull s L w U r ℓ u) ∂probHaar G) -
      Real.log (∫ u, Real.exp (a * linePull s L w U' r' ℓ u) ∂probHaar G)| ≤ a * S₂ := by
    refine abs_log_integral_exp_sub_le (continuous_linkExp_right hs a L w U r ℓ)
      (continuous_linkExp_right hs a L w U' r' ℓ) fun u ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, hS₂]
    refine mul_le_mul_of_nonneg_left ((h.pull hw L U U' r r' ℓ u u).trans (le_of_eq ?_)) ha
    exact Finset.sum_congr rfl fun z _ ↦ by rw [h.self, add_zero]
  have h4 : ∑ z, w ℓ z * (2 * lineSize e L U U' r r' ℓ z + e v v') = S₁ + S₂ := by
    rw [hS₁, hS₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [h1, h1, h4, mul_add]
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [SecondCountableTopology G]

/-- THE LOGARITHM OF THE NORMED WEIGHT OF THE FRAMES of one coarse site, changed at the fine links
and the frames. -/
theorem ChangeSize.logFrames (h : ChangeSize s e) (hs : Continuous s) {m : ℝ} (hm : 0 ≤ m)
    (D : Finset (Link4D Nf)) (U U' : Link4D Nf → G) (q q' : Site4D Nf → G) :
    |Real.log (Real.exp (-(m * siteEnergy s D U q)) / siteNorm s m D U) -
      Real.log (Real.exp (-(m * siteEnergy s D U' q')) / siteNorm s m D U')| ≤
      m * ∑ ℓ ∈ D, (e (q ℓ.1) (q' ℓ.1) + 2 * e (U ℓ) (U' ℓ) +
        e (q (shiftSite4D ℓ.1 ℓ.2)) (q' (shiftSite4D ℓ.1 ℓ.2))) := by
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ ℓ ∈ D, (e (q ℓ.1) (q' ℓ.1) + e (U ℓ) (U' ℓ) +
    e (q (shiftSite4D ℓ.1 ℓ.2)) (q' (shiftSite4D ℓ.1 ℓ.2))) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ ℓ ∈ D, e (U ℓ) (U' ℓ) := ⟨_, rfl⟩
  have h2 : |m * siteEnergy s D U q - m * siteEnergy s D U' q'| ≤ m * S₁ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hm, hS₁]
    exact mul_le_mul_of_nonneg_left (h.energy D U U' q q') hm
  have hc : ∀ U : Link4D Nf → G, Continuous fun q : Site4D Nf → G ↦
      Real.exp (-(m * siteEnergy s D U q)) := fun U ↦
    (continuous_siteExp hs m D).comp (continuous_const.prodMk continuous_id)
  have h3 : |Real.log (siteNorm s m D U) - Real.log (siteNorm s m D U')| ≤ m * S₂ := by
    unfold siteNorm
    refine abs_log_integral_exp_sub_le (hc U) (hc U') fun q ↦ ?_
    rw [neg_sub_neg, abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg hm, hS₂]
    refine mul_le_mul_of_nonneg_left ((h.energy D U U' q q).trans (le_of_eq ?_)) hm
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h.self, h.self, zero_add, add_zero]
  have h4 : ∑ ℓ ∈ D, (e (q ℓ.1) (q' ℓ.1) + 2 * e (U ℓ) (U' ℓ) +
      e (q (shiftSite4D ℓ.1 ℓ.2)) (q' (shiftSite4D ℓ.1 ℓ.2))) = S₁ + S₂ := by
    rw [hS₁, hS₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [Real.log_div (Real.exp_pos _).ne' (siteNorm_pos hs m D U).ne',
    Real.log_div (Real.exp_pos _).ne' (siteNorm_pos hs m D U').ne', Real.log_exp, Real.log_exp, h4,
    mul_add]
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  obtain ⟨b1, b2⟩ := abs_le.1 h3
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Sizes

/-! ## 2. The changes of all factors of one step, for a change at few links and sites -/

section StepSums

variable {G : Type*} [Group G] {s : G → ℝ} {e : G → G → ℝ} {Nf Nc : Fin 4 → ℕ}
  [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {U U' : Link4D Nf → G}
  {r r' : Site4D Nc × Site4D Nf → G} {D : Finset (Link4D Nf)} {Z : Finset (Site4D Nf)} {ε : ℝ}

theorem zero_le_ite {ε : ℝ} (hε : 0 ≤ ε) (P : Prop) [Decidable P] : 0 ≤ if P then ε else 0 := by
  split_ifs
  · exact hε
  · exact le_rfl

/-- A number `ε` on the points that an injective map sends to a set. -/
theorem sum_ite_mem_le {α β : Type*} [Fintype α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (D : Finset β) (hε : 0 ≤ ε) :
    ∑ x, (if f x ∈ D then ε else 0) ≤ D.card * ε := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hε
  exact Finset.card_le_card_of_injOn f
    (fun x hx ↦ Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2) hf.injOn

omit [∀ μ, NeZero (Nf μ)] in
theorem shift_injective (ν : Fin 4) :
    Function.Injective fun z : Site4D Nf ↦ shiftSite4D z ν := by
  intro z z' h
  have h1 : along z ν 1 = along z' ν 1 := by
    rw [along_one, along_one]
    exact h
  exact along_injective ν 1 h1

/-- The number `ε` on the links that start, or end, at the sites of a set. -/
theorem sum_links_at_le (Z : Finset (Site4D Nf)) (hε : 0 ≤ ε) :
    ∑ ℓ : Link4D Nf, (if ℓ.1 ∈ Z then ε else 0) ≤ 4 * Z.card * ε ∧
      ∑ ℓ : Link4D Nf, (if shiftSite4D ℓ.1 ℓ.2 ∈ Z then ε else 0) ≤ 4 * Z.card * ε := by
  have h4 : ∑ _ν : Fin 4, (Z.card : ℝ) * ε = 4 * Z.card * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  constructor
  · rw [Fintype.sum_prod_type_right, ← h4]
    exact Finset.sum_le_sum fun ν _ ↦ sum_ite_mem_le (f := fun z : Site4D Nf ↦ z)
      Function.injective_id Z hε
  · rw [Fintype.sum_prod_type_right, ← h4]
    exact Finset.sum_le_sum fun ν _ ↦ sum_ite_mem_le (shift_injective ν) Z hε

omit [Group G] in
/-- THE FRAMES OF ALL COARSE SITES: every fine link lies in at most `81` cubes. -/
theorem sum_frames_le (L : ℕ) (hU : ∀ ℓ, e (U ℓ) (U' ℓ) ≤ if ℓ ∈ D then ε else 0)
    (hr : ∀ y z, e (r (y, z)) (r' (y, z)) ≤ if z ∈ Z then ε else 0) (hε : 0 ≤ ε) :
    ∑ y : Site4D Nc, ∑ ℓ ∈ (cubeLinks L y : Finset (Link4D Nf)),
      (e (r (y, ℓ.1)) (r' (y, ℓ.1)) + 2 * e (U ℓ) (U' ℓ) +
        e (r (y, shiftSite4D ℓ.1 ℓ.2)) (r' (y, shiftSite4D ℓ.1 ℓ.2))) ≤
      81 * ((2 * D.card + 8 * Z.card) * ε) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Link4D Nf → ℝ, g = fun ℓ ↦ (if ℓ.1 ∈ Z then ε else 0) +
      2 * (if ℓ ∈ D then ε else 0) + if shiftSite4D ℓ.1 ℓ.2 ∈ Z then ε else 0 := ⟨_, rfl⟩
  have hg0 : ∀ ℓ, 0 ≤ g ℓ := fun ℓ ↦ by
    rw [hg]
    have h1 := zero_le_ite hε (ℓ.1 ∈ Z)
    have h2 := zero_le_ite hε (ℓ ∈ D)
    have h3 := zero_le_ite hε (shiftSite4D ℓ.1 ℓ.2 ∈ Z)
    change 0 ≤ (if ℓ.1 ∈ Z then ε else 0) + 2 * (if ℓ ∈ D then ε else 0) +
      if shiftSite4D ℓ.1 ℓ.2 ∈ Z then ε else 0
    linarith
  have h1 : ∑ y : Site4D Nc, ∑ ℓ ∈ (cubeLinks L y : Finset (Link4D Nf)), g ℓ ≤ 81 * ∑ ℓ, g ℓ := by
    have h2 : ∀ y : Site4D Nc, ∑ ℓ ∈ (cubeLinks L y : Finset (Link4D Nf)), g ℓ =
        ∑ ℓ, if ℓ ∈ (cubeLinks L y : Finset (Link4D Nf)) then g ℓ else 0 := fun y ↦ by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun y _ ↦ h2 y, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_cubeLinks_le (Nc := Nc) L ℓ) (hg0 ℓ)
  have h3 : ∑ ℓ, g ℓ ≤ (2 * D.card + 8 * Z.card) * ε := by
    obtain ⟨k1, k2⟩ := sum_links_at_le Z hε
    have k3 := sum_ite_mem_le (f := fun ℓ : Link4D Nf ↦ ℓ) Function.injective_id D hε
    have k4 : ∑ ℓ, g ℓ = ∑ ℓ : Link4D Nf, (if ℓ.1 ∈ Z then ε else 0) +
        2 * ∑ ℓ : Link4D Nf, (if ℓ ∈ D then ε else 0) +
          ∑ ℓ : Link4D Nf, if shiftSite4D ℓ.1 ℓ.2 ∈ Z then ε else 0 := by
      rw [hg, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [k4]
    linarith
  refine (Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_).trans
    (h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
  rw [hg]
  exact add_le_add (add_le_add (hr y ℓ.1) (mul_le_mul_of_nonneg_left (hU ℓ) zero_le_two))
    (hr y (shiftSite4D ℓ.1 ℓ.2))

/-- The mean over the starts of a function of the axis and of the start. -/
theorem sum_blockWeight_mul (L : ℕ) (g : Fin 4 → Site4D Nf → ℝ) :
    ∑ ℓ : Link4D Nc, ∑ z, blockWeight L ℓ z * g ℓ.2 z =
      ((L : ℝ) ^ 4)⁻¹ * ∑ ν, ∑ z, g ν z := by
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change ∑ y : Site4D Nc, blockWeight L (y, ν) z * g ν z = _
  rw [← Finset.sum_mul, sum_blockWeight]

omit [Group G] in
/-- THE LINES OF ALL COARSE LINKS, with the weights of their starts. -/
theorem sum_lines_le {L : ℕ} (hL : 0 < L) (hU : ∀ ℓ, e (U ℓ) (U' ℓ) ≤ if ℓ ∈ D then ε else 0)
    (hr : ∀ y z, e (r (y, z)) (r' (y, z)) ≤ if z ∈ Z then ε else 0) (hε : 0 ≤ ε) :
    ∑ ℓ : Link4D Nc, ∑ z, blockWeight L ℓ z * lineSize e L U U' r r' ℓ z ≤
      (D.card + 8 * Z.card) * ε := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Fin 4 → Site4D Nf → ℝ, g = fun ν z ↦ (if z ∈ Z then ε else 0) +
      ∑ i ∈ Finset.range L, (if (along z ν i, ν) ∈ D then ε else 0) +
        if along z ν L ∈ Z then ε else 0 := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have h1 : ∑ ν, ∑ z, g ν z ≤ (L * D.card + 8 * Z.card) * ε := by
    have k1 : ∀ ν : Fin 4, ∑ z : Site4D Nf, (if z ∈ Z then ε else 0) ≤ Z.card * ε := fun _ ↦
      sum_ite_mem_le (f := fun z : Site4D Nf ↦ z) Function.injective_id Z hε
    have k2 : ∀ ν : Fin 4, ∑ z : Site4D Nf, (if along z ν L ∈ Z then ε else 0) ≤ Z.card * ε :=
      fun ν ↦ sum_ite_mem_le (along_injective ν L) Z hε
    have k3 : ∑ ν : Fin 4, ∑ z : Site4D Nf, ∑ i ∈ Finset.range L,
        (if (along z ν i, ν) ∈ D then ε else 0) ≤ L * (D.card * ε) := by
      have m1 : ∑ ν : Fin 4, ∑ z : Site4D Nf, ∑ i ∈ Finset.range L,
          (if (along z ν i, ν) ∈ D then ε else 0) = ∑ i ∈ Finset.range L,
            ∑ ℓ : Link4D Nf, if (along ℓ.1 ℓ.2 i, ℓ.2) ∈ D then ε else 0 := by
        rw [Finset.sum_congr rfl fun ν (_ : ν ∈ Finset.univ) ↦
          Finset.sum_comm (s := (Finset.univ : Finset (Site4D Nf))) (t := Finset.range L)
            (f := fun z i ↦ if (along z ν i, ν) ∈ D then ε else 0), Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Fintype.sum_prod_type_right
          (f := fun ℓ : Link4D Nf ↦ if (along ℓ.1 ℓ.2 i, ℓ.2) ∈ D then ε else 0)).symm
      rw [m1]
      refine (Finset.sum_le_sum fun i _ ↦ sum_ite_mem_le (β := Link4D Nf)
        (f := fun ℓ : Link4D Nf ↦ (along ℓ.1 ℓ.2 i, ℓ.2)) ?_ D hε).trans (le_of_eq ?_)
      · rintro ⟨x, μ⟩ ⟨y, ν⟩ h
        have n1 : along x μ i = along y ν i := congrArg Prod.fst h
        have n2 : μ = ν := congrArg Prod.snd h
        subst n2
        rw [along_injective μ i n1]
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have k4 : ∑ ν, ∑ z, g ν z = ∑ ν : Fin 4, ∑ z : Site4D Nf, (if z ∈ Z then ε else 0) +
        ∑ ν : Fin 4, ∑ z : Site4D Nf, ∑ i ∈ Finset.range L,
          (if (along z ν i, ν) ∈ D then ε else 0) +
          ∑ ν : Fin 4, ∑ z : Site4D Nf, if along z ν L ∈ Z then ε else 0 := by
      rw [hg]
      simp only [Finset.sum_add_distrib]
    have k5 : ∑ _ν : Fin 4, (Z.card : ℝ) * ε = 4 * Z.card * ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have k6 := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) ↦ k1 ν
    have k7 := Finset.sum_le_sum fun ν (_ : ν ∈ (Finset.univ : Finset (Fin 4))) ↦ k2 ν
    rw [k5] at k6 k7
    rw [k4]
    linarith
  have h2 : ∑ ℓ : Link4D Nc, ∑ z, blockWeight L ℓ z * lineSize e L U U' r r' ℓ z ≤
      ∑ ℓ : Link4D Nc, ∑ z, blockWeight L ℓ z * g ℓ.2 z := by
    refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left ?_ (blockWeight_nonneg L ℓ z)
    rw [hg]
    exact add_le_add (add_le_add (hr ℓ.1 z) (Finset.sum_le_sum fun i _ ↦ hU _)) (hr _ _)
  refine h2.trans ?_
  rw [sum_blockWeight_mul]
  have hD0 : 0 ≤ (D.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hZ0 : 0 ≤ (Z.card : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hL2 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  rw [inv_mul_le_iff₀ hL4]
  refine h1.trans ?_
  have e1 := mul_le_mul_of_nonneg_right hL2 hD0
  have e2 := mul_le_mul_of_nonneg_right hL3 hZ0
  have e3 : (L * D.card + 8 * Z.card) * ε = (L : ℝ) * (D.card * ε) + 8 * (1 * (Z.card * ε)) := by
    ring
  have e4 : (L : ℝ) ^ 4 * ((D.card + 8 * Z.card) * ε) =
      (L : ℝ) ^ 4 * (D.card * ε) + 8 * ((L : ℝ) ^ 4 * (Z.card * ε)) := by ring
  rw [e3, e4]
  linarith

omit [∀ μ, NeZero (Nc μ)] [Group G] in
/-- THE PLAQUETTES: every link lies in few of them. -/
theorem sum_plaquettes_le (hU : ∀ ℓ, e (U ℓ) (U' ℓ) ≤ if ℓ ∈ D then ε else 0) (hε : 0 ≤ ε) :
    ∑ p : Plaquette4D Nf, plaqSize e U U' p ≤ 24 * (D.card * ε) := by
  classical
  have key : ∀ f : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → Site4D Nf → Link4D Nf,
      (∀ q, Function.Injective (f q)) →
        ∑ p : Plaquette4D Nf, e (U (f p.2 p.1)) (U' (f p.2 p.1)) ≤ 6 * (D.card * ε) := by
    intro f hf
    refine (Finset.sum_le_sum fun p _ ↦ hU (f p.2 p.1)).trans ?_
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum fun q _ ↦ sum_ite_mem_le (hf q) D hε).trans (le_of_eq ?_)
    have h6 : Fintype.card {pq : Fin 4 × Fin 4 // pq.1 < pq.2} = 6 := by decide
    rw [Finset.sum_const, Finset.card_univ, h6, nsmul_eq_mul]
    norm_num
  have k1 : ∑ p : Plaquette4D Nf, e (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1)) ≤ 6 * (D.card * ε) :=
    key (fun q x ↦ (x, q.1.1)) fun q x y h ↦ congrArg Prod.fst h
  have k2 : ∑ p : Plaquette4D Nf, e (U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
      (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) ≤ 6 * (D.card * ε) :=
    key (fun q x ↦ (shiftSite4D x q.1.1, q.1.2)) fun q x y h ↦
      shift_injective q.1.1 (congrArg Prod.fst h)
  have k3 : ∑ p : Plaquette4D Nf, e (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))
      (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)) ≤ 6 * (D.card * ε) :=
    key (fun q x ↦ (shiftSite4D x q.1.2, q.1.1)) fun q x y h ↦
      shift_injective q.1.2 (congrArg Prod.fst h)
  have k4 : ∑ p : Plaquette4D Nf, e (U (p.1, p.2.1.2)) (U' (p.1, p.2.1.2)) ≤ 6 * (D.card * ε) :=
    key (fun q x ↦ (x, q.1.2)) fun q x y h ↦ congrArg Prod.fst h
  have k5 : ∑ p : Plaquette4D Nf, plaqSize e U U' p =
      ∑ p : Plaquette4D Nf, e (U (p.1, p.2.1.1)) (U' (p.1, p.2.1.1)) +
      ∑ p : Plaquette4D Nf, e (U (shiftSite4D p.1 p.2.1.1, p.2.1.2))
        (U' (shiftSite4D p.1 p.2.1.1, p.2.1.2)) +
      ∑ p : Plaquette4D Nf, e (U (shiftSite4D p.1 p.2.1.2, p.2.1.1))
        (U' (shiftSite4D p.1 p.2.1.2, p.2.1.1)) +
      ∑ p : Plaquette4D Nf, e (U (p.1, p.2.1.2)) (U' (p.1, p.2.1.2)) := by
    unfold plaqSize
    simp only [Finset.sum_add_distrib]
  rw [k5]
  linarith

end StepSums

/-! ## 3. The logarithm of the density of a tower, for a change at the cells of one step -/

section Tower

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)] {s : G → ℝ} {e : G → G → ℝ} {x x' : SiteCell N L T → Seat → G}
  {Y : Finset (SiteCell N L T)} {ε : ℝ} {j₀ : ℕ}

open scoped Classical in
/-- The links of the lattice `j + 1` whose cells are in `Y`. -/
def linksIn (Y : Finset (SiteCell N L T)) (j : ℕ) : Finset (Link4D (side N L (j + 1))) :=
  Finset.univ.filter fun ℓ ↦ ∃ h : j < T, (⟨j, h, Sum.inr ℓ⟩ : SiteCell N L T) ∈ Y

open scoped Classical in
/-- The sites of the lattice `j + 1` whose cells are in `Y`. -/
def sitesIn (Y : Finset (SiteCell N L T)) (j : ℕ) : Finset (Site4D (side N L (j + 1))) :=
  Finset.univ.filter fun z ↦ ∃ h : j < T, (⟨j, h, Sum.inl z⟩ : SiteCell N L T) ∈ Y

theorem mem_linksIn {j : ℕ} {ℓ : Link4D (side N L (j + 1))} :
    ℓ ∈ linksIn Y j ↔ ∃ h : j < T, (⟨j, h, Sum.inr ℓ⟩ : SiteCell N L T) ∈ Y := by
  simp [linksIn]

theorem mem_sitesIn {j : ℕ} {z : Site4D (side N L (j + 1))} :
    z ∈ sitesIn Y j ↔ ∃ h : j < T, (⟨j, h, Sum.inl z⟩ : SiteCell N L T) ∈ Y := by
  simp [sitesIn]

theorem linksIn_eq_empty (h : ∀ c ∈ Y, c.step = j₀) {j : ℕ} (hj : j ≠ j₀) : linksIn Y j = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hℓ ↦ by
    obtain ⟨_, h2⟩ := mem_linksIn.1 hℓ
    exact hj (h _ h2)

theorem sitesIn_eq_empty (h : ∀ c ∈ Y, c.step = j₀) {j : ℕ} (hj : j ≠ j₀) : sitesIn Y j = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hz ↦ by
    obtain ⟨_, h2⟩ := mem_sitesIn.1 hz
    exact hj (h _ h2)

/-- The links and the sites of one step whose cells are in `Y` are not more than the cells. -/
theorem card_in_le (j : ℕ) : (linksIn Y j).card + (sitesIn Y j).card ≤ Y.card := by
  classical
  by_cases hj : j < T
  · obtain ⟨f, hf⟩ : ∃ f : Site4D (side N L (j + 1)) ⊕ Link4D (side N L (j + 1)) →
        SiteCell N L T, f = fun k ↦ ⟨j, hj, k⟩ := ⟨_, rfl⟩
    have h1 : Function.Injective f := by
      intro k k' h
      rw [hf] at h
      have h2 : (⟨j, hj, k⟩ : SiteCell N L T) = ⟨j, hj, k'⟩ := h
      simpa using h2
    have h2 : ((sitesIn Y j).disjSum (linksIn Y j)).card ≤ Y.card := by
      refine Finset.card_le_card_of_injOn f (fun k hk ↦ ?_) h1.injOn
      rw [hf]
      rcases Finset.mem_disjSum.1 (Finset.mem_coe.1 hk) with ⟨z, hz, rfl⟩ | ⟨ℓ, hℓ, rfl⟩
      · obtain ⟨_, h3⟩ := mem_sitesIn.1 hz
        exact h3
      · obtain ⟨_, h3⟩ := mem_linksIn.1 hℓ
        exact h3
    rw [Finset.card_disjSum] at h2
    omega
  · have h1 : linksIn Y j = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun _ hℓ ↦ by
      obtain ⟨h, _⟩ := mem_linksIn.1 hℓ
      exact hj h
    have h2 : sitesIn Y j = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun _ hz ↦ by
      obtain ⟨h, _⟩ := mem_sitesIn.1 hz
      exact hj h
    rw [h1, h2, Finset.card_empty, Finset.card_empty]
    exact Nat.zero_le _

/-- The links of the lattice `j + 1`, for two fields of all cells that agree off `Y`, with values
that differ at most by the size `ε`. -/
theorem size_links (he : ChangeSize s e) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) (V : Link4D (side N L 0) → G) (j : ℕ)
    (ℓ : Link4D (side N L (j + 1))) :
    e (links V (spread x) (j + 1) ℓ) (links V (spread x') (j + 1) ℓ) ≤
      if ℓ ∈ linksIn Y j then ε else 0 := by
  by_cases h : j < T
  · have h1 : ∀ w : SiteCell N L T → Seat → G,
        links V (spread w) (j + 1) ℓ = w ⟨j, h, Sum.inr ℓ⟩ fun _ ↦ 1 := fun w ↦ dite_eq_left h
    rw [h1, h1]
    by_cases h2 : (⟨j, h, Sum.inr ℓ⟩ : SiteCell N L T) ∈ Y
    · rw [ite_eq_left (mem_linksIn.2 ⟨h, h2⟩)]
      exact hx _ _
    · rw [hY _ h2, he.self]
      exact zero_le_ite hε _
  · have h1 : ∀ w : SiteCell N L T → Seat → G, links V (spread w) (j + 1) ℓ = 1 := fun w ↦
      dite_eq_right h
    rw [h1, h1, he.self]
    exact zero_le_ite hε _

/-- The frames of the step `j` for two such fields. -/
theorem size_frames (he : ChangeSize s e) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) (j : ℕ) (y : Site4D (side N L j))
    (z : Site4D (side N L (j + 1))) :
    e (frames (spread x) j (y, z)) (frames (spread x') j (y, z)) ≤
      if z ∈ sitesIn Y j then ε else 0 := by
  by_cases h : j < T ∧ Beside (L j) y z
  · have h1 : ∀ w : SiteCell N L T → Seat → G, frames (spread w) j (y, z) =
        w ⟨j, h.1, Sum.inl z⟩ (seat (⟨j, h.1, Sum.inl ⟨(y, z), h.2⟩⟩ : Cell N L T)) := fun w ↦
      dite_eq_left h
    rw [h1, h1]
    by_cases h2 : (⟨j, h.1, Sum.inl z⟩ : SiteCell N L T) ∈ Y
    · rw [ite_eq_left (mem_sitesIn.2 ⟨h.1, h2⟩)]
      exact hx _ _
    · rw [hY _ h2, he.self]
      exact zero_le_ite hε _
  · have h1 : ∀ w : SiteCell N L T → Seat → G, frames (spread w) j (y, z) = 1 := fun w ↦
      dite_eq_right h
    rw [h1, h1, he.self]
    exact zero_le_ite hε _

/-- The number of the links of the coarse lattice of a step whose cells are in `Y`. -/
def coarseCount (Y : Finset (SiteCell N L T)) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (linksIn Y j).card

theorem sum_coarse_le (he : ChangeSize s e) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) (V : Link4D (side N L 0) → G) (j : ℕ) :
    ∑ ℓ, e (links V (spread x) j ℓ) (links V (spread x') j ℓ) ≤ coarseCount Y j * ε := by
  cases j with
  | zero =>
    have h1 : ∀ ℓ, e (links V (spread x) 0 ℓ) (links V (spread x') 0 ℓ) = 0 := fun ℓ ↦ he.self _
    rw [Finset.sum_congr rfl fun ℓ _ ↦ h1 ℓ, Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hε
  | succ j =>
    classical
    refine (Finset.sum_le_sum fun ℓ _ ↦ size_links he hY hx hε V j ℓ).trans ?_
    exact sum_ite_mem_le (f := fun ℓ : Link4D (side N L (j + 1)) ↦ ℓ) Function.injective_id _ hε

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]

/-- The changes of the factors of the frames of one step. -/
theorem sum_logFrames_le (he : ChangeSize s e) (hs : Continuous s) (β : ℝ) {m : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (a : ℕ → ℝ) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) (V : Link4D (side N L 0) → G) (j : Fin T) :
    ∑ y : Site4D (side N L j), |logFactor s β m a V (Sum.inl ⟨j, y⟩) x -
      logFactor s β m a V (Sum.inl ⟨j, y⟩) x'| ≤
      m j * (81 * ((2 * (linksIn Y j).card + 8 * (sitesIn Y j).card) * ε)) := by
  classical
  refine (Finset.sum_le_sum fun (y : Site4D (side N L j)) _ ↦ he.logFrames hs (hm j)
    (cubeLinks (L j) y)
    (links V (spread x) (j + 1)) (links V (spread x') (j + 1))
    (fun z ↦ frames (spread x) j (y, z)) fun z ↦ frames (spread x') j (y, z)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_frames_le (L j) (fun ℓ ↦ size_links he hY hx hε V j ℓ)
    (fun y z ↦ size_frames he hY hx hε j y z) hε) (hm j)

omit [SecondCountableTopology G] in
/-- The changes of the factors of the coarse links of one step. -/
theorem sum_logLinks_le (he : ChangeSize s e) (hs : Continuous s) (β : ℝ) (m : ℕ → ℝ)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) (V : Link4D (side N L 0) → G) (j : Fin T) :
    ∑ ℓ : Link4D (side N L j), |logFactor s β m a V (Sum.inr (Sum.inl ⟨j, ℓ⟩)) x -
      logFactor s β m a V (Sum.inr (Sum.inl ⟨j, ℓ⟩)) x'| ≤
      a j * (2 * (((linksIn Y j).card + 8 * (sitesIn Y j).card) * ε) + coarseCount Y j * ε) := by
  classical
  have hL : 0 < L j := Nat.pos_of_ne_zero (NeZero.ne _)
  refine (Finset.sum_le_sum fun (ℓ : Link4D (side N L j)) _ ↦ he.logLink hs (ha j)
    (blockWeight_nonneg (L j)) (L j)
    (links V (spread x) (j + 1)) (links V (spread x') (j + 1)) (frames (spread x) j)
    (frames (spread x') j) ℓ (links V (spread x) j ℓ) (links V (spread x') j ℓ)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ha j)
  have h1 : ∀ ℓ : Link4D (side N L j), ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z *
      (2 * lineSize e (L j) (links V (spread x) (j + 1)) (links V (spread x') (j + 1))
        (frames (spread x) j) (frames (spread x') j) ℓ z +
          e (links V (spread x) j ℓ) (links V (spread x') j ℓ)) =
      2 * ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z *
        lineSize e (L j) (links V (spread x) (j + 1)) (links V (spread x') (j + 1))
          (frames (spread x) j) (frames (spread x') j) ℓ z +
        e (links V (spread x) j ℓ) (links V (spread x') j ℓ) := fun ℓ ↦ by
    have h2 := sum_blockWeight_eq_one (Nf := side N L (j + 1)) hL
      (side_succ N L j) ℓ
    rw [Finset.mul_sum]
    have h3 : e (links V (spread x) j ℓ) (links V (spread x') j ℓ) =
        ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z *
          e (links V (spread x) j ℓ) (links V (spread x') j ℓ) := by
      rw [← Finset.sum_mul, h2, one_mul]
    conv_rhs => rw [h3]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  rw [Finset.sum_congr rfl fun ℓ _ ↦ h1 ℓ, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_lines_le hL
    (fun ℓ ↦ size_links he hY hx hε V j ℓ) (fun y z ↦ size_frames he hY hx hε j y z) hε)
      zero_le_two) (sum_coarse_le he hY hx hε V j)

omit [SecondCountableTopology G] in
/-- The changes of the plaquettes of the finest lattice. -/
theorem sum_logPlaquettes_le (he : ChangeSize s e) (β : ℝ) (m a : ℕ → ℝ)
    (hY : ∀ c, c ∉ Y → x c = x' c) (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε)
    (V : Link4D (side N L 0) → G) {t : ℕ} (hT : T = t + 1) :
    ∑ p : Plaquette4D (side N L T), |logFactor s β m a V (Sum.inr (Sum.inr p)) x -
      logFactor s β m a V (Sum.inr (Sum.inr p)) x'| ≤
      |β| * (24 * ((linksIn Y t).card * ε)) := by
  classical
  subst hT
  have h1 : ∀ (w : SiteCell N L (t + 1) → Seat → G) (p : Plaquette4D (side N L (t + 1))),
      logFactor s β m a V (Sum.inr (Sum.inr p)) w =
        β * s (plaquetteHolonomy4D (links V (spread w) (t + 1)) p) := fun w p ↦ Real.log_exp _
  have h2 : ∀ p : Plaquette4D (side N L (t + 1)), |logFactor s β m a V (Sum.inr (Sum.inr p)) x -
      logFactor s β m a V (Sum.inr (Sum.inr p)) x'| ≤
      |β| * plaqSize e (links V (spread x) (t + 1)) (links V (spread x') (t + 1)) p := fun p ↦ by
    rw [h1, h1, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (he.plaquette _ _ p) (abs_nonneg β)
  refine (Finset.sum_le_sum fun p _ ↦ h2 p).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_plaquettes_le (fun ℓ ↦ size_links he hY hx hε V t ℓ) hε)
    (abs_nonneg β)

/-- THE SLOPE of the logarithm of the density at one cell of the step `j`. It reads the numbers of
the step and the one of the next step; Wilson's coupling enters at the last step alone. -/
def weightSlope (T : ℕ) (β : ℝ) (m a : ℕ → ℝ) (j : ℕ) : ℝ :=
  648 * m j + 16 * a j + a (j + 1) + if j + 1 = T then 24 * |β| else 0

theorem sum_range_le_single {f : ℕ → ℝ} {k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, f i ≤ if i = k then B else 0) (n : ℕ) : ∑ i ∈ Finset.range n, f i ≤ B := by
  refine (Finset.sum_le_sum fun i _ ↦ h i).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact hB

/-- **THE LOGARITHM OF THE DENSITY OF A TOWER, CHANGED AT CELLS OF ONE STEP.** If two fields of all
cells agree off a set `Y` of cells of the step `j₀`, and each value of a cell changes at most by the
size `ε`, the changes of the logarithms of all factors add up to at most the number of the cells of
`Y` times the slope of the step times `ε`. -/
theorem sum_abs_logFactor_sub_le (he : ChangeSize s e) (hs : Continuous s) (β : ℝ) {m a : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j) (V : Link4D (side N L 0) → G)
    (hstep : ∀ c ∈ Y, c.step = j₀) (hY : ∀ c, c ∉ Y → x c = x' c)
    (hx : ∀ c o, e (x c o) (x' c o) ≤ ε) (hε : 0 ≤ ε) :
    ∑ i, |logFactor s β m a V i x - logFactor s β m a V i x'| ≤
      Y.card * weightSlope T β m a j₀ * ε := by
  rcases Y.eq_empty_or_nonempty with hY0 | ⟨c, hc⟩
  · have h1 : x = x' := funext fun c ↦ hY c (by rw [hY0]; exact Finset.notMem_empty c)
    rw [h1, hY0, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    simp only [sub_self, abs_zero, Finset.sum_const_zero, le_refl]
  obtain ⟨t, ht⟩ : ∃ t, T = t + 1 := ⟨T - 1, by have := c.lt; omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun j ↦ ((linksIn Y j).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → ℝ, ζ = fun j ↦ ((sitesIn Y j).card : ℝ) := ⟨_, rfl⟩
  have hd0 : ∀ j, j ≠ j₀ → d j = 0 := fun j hj ↦ by
    rw [hd]
    change ((linksIn Y j).card : ℝ) = 0
    rw [linksIn_eq_empty hstep hj, Finset.card_empty, Nat.cast_zero]
  have hζ0 : ∀ j, j ≠ j₀ → ζ j = 0 := fun j hj ↦ by
    rw [hζ]
    change ((sitesIn Y j).card : ℝ) = 0
    rw [sitesIn_eq_empty hstep hj, Finset.card_empty, Nat.cast_zero]
  have hdn : ∀ j, 0 ≤ d j := fun j ↦ by
    rw [hd]
    exact Nat.cast_nonneg _
  have hζn : ∀ j, 0 ≤ ζ j := fun j ↦ by
    rw [hζ]
    exact Nat.cast_nonneg _
  have hsum : d j₀ + ζ j₀ ≤ Y.card := by
    rw [hd, hζ]
    change ((linksIn Y j₀).card : ℝ) + ((sitesIn Y j₀).card : ℝ) ≤ Y.card
    exact_mod_cast card_in_le (Y := Y) j₀
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = if j₀ + 1 = T then 24 * |β| else 0 := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact zero_le_ite (by positivity) _
  -- the frames and the coarse links of all steps
  have k1 : ∑ i : Σ j : Fin T, Site4D (side N L j), |logFactor s β m a V (Sum.inl i) x -
      logFactor s β m a V (Sum.inl i) x'| ≤ m j₀ * (81 * ((2 * d j₀ + 8 * ζ j₀) * ε)) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_le_sum fun j _ ↦ sum_logFrames_le he hs β hm a hY hx hε V j).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ m j *
      (81 * ((2 * ((linksIn Y j).card : ℝ) + 8 * ((sitesIn Y j).card : ℝ)) * ε))) T]
    refine sum_range_le_single (k := j₀) ?_ (fun j ↦ ?_) T
    · have := hm j₀
      have := hdn j₀
      have := hζn j₀
      positivity
    · by_cases hj : j = j₀
      · rw [ite_eq_left hj, hj, hd, hζ]
      · have h1 : ((linksIn Y j).card : ℝ) = 0 := by rw [← hd0 j hj, hd]
        have h2 : ((sitesIn Y j).card : ℝ) = 0 := by rw [← hζ0 j hj, hζ]
        rw [ite_eq_right hj, h1, h2]
        simp only [mul_zero, add_zero, zero_mul, le_refl]
  have k2 : ∑ i : Σ j : Fin T, Link4D (side N L j), |logFactor s β m a V (Sum.inr (Sum.inl i)) x -
      logFactor s β m a V (Sum.inr (Sum.inl i)) x'| ≤
      a j₀ * (2 * ((d j₀ + 8 * ζ j₀) * ε)) + a (j₀ + 1) * (d j₀ * ε) := by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_le_sum fun j _ ↦ sum_logLinks_le he hs β m ha hY hx hε V j).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ a j * (2 * ((((linksIn Y j).card : ℝ) +
      8 * ((sitesIn Y j).card : ℝ)) * ε) + (coarseCount Y j : ℝ) * ε)) T]
    simp only [mul_add (a _)]
    rw [Finset.sum_add_distrib]
    refine add_le_add (sum_range_le_single (k := j₀) ?_ (fun j ↦ ?_) T)
      (sum_range_le_single (k := j₀ + 1) ?_ (fun j ↦ ?_) T)
    · have := ha j₀
      have := hdn j₀
      have := hζn j₀
      positivity
    · by_cases hj : j = j₀
      · rw [ite_eq_left hj, hj, hd, hζ]
      · have h1 : ((linksIn Y j).card : ℝ) = 0 := by rw [← hd0 j hj, hd]
        have h2 : ((sitesIn Y j).card : ℝ) = 0 := by rw [← hζ0 j hj, hζ]
        rw [ite_eq_right hj, h1, h2]
        simp only [mul_zero, add_zero, zero_mul, le_refl]
    · have := ha (j₀ + 1)
      have := hdn j₀
      positivity
    · by_cases hj : j = j₀ + 1
      · rw [ite_eq_left hj, hj, hd]
        exact le_rfl
      · rw [ite_eq_right hj]
        have h1 : (coarseCount Y j : ℝ) = 0 := by
          cases j with
          | zero => exact Nat.cast_zero
          | succ i =>
            have h2 : i ≠ j₀ := fun h ↦ hj (by rw [h])
            change ((linksIn Y i).card : ℝ) = 0
            rw [← hd0 i h2, hd]
        rw [h1, zero_mul, mul_zero]
  have k3 := sum_logPlaquettes_le he β m a hY hx hε V ht
  have k4 : ∑ i, |logFactor s β m a V i x - logFactor s β m a V i x'| =
      ∑ i : Σ j : Fin T, Site4D (side N L j), |logFactor s β m a V (Sum.inl i) x -
        logFactor s β m a V (Sum.inl i) x'| +
      (∑ i : Σ j : Fin T, Link4D (side N L j), |logFactor s β m a V (Sum.inr (Sum.inl i)) x -
        logFactor s β m a V (Sum.inr (Sum.inl i)) x'| +
      ∑ p : Plaquette4D (side N L T), |logFactor s β m a V (Sum.inr (Sum.inr p)) x -
        logFactor s β m a V (Sum.inr (Sum.inr p)) x'|) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have k5 : |β| * (24 * (((linksIn Y t).card : ℝ) * ε)) ≤ b * (d j₀ * ε) := by
    by_cases h : t = j₀
    · have h1 : j₀ + 1 = T := by rw [ht, h]
      rw [hb, ite_eq_left h1, h, hd]
      exact le_of_eq (by ring)
    · have h1 : ((linksIn Y t).card : ℝ) = 0 := by rw [← hd0 t h, hd]
      rw [h1, zero_mul, mul_zero, mul_zero]
      exact mul_nonneg hb0 (mul_nonneg (hdn j₀) hε)
  rw [k4]
  -- the numbers
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (Y.card : ℝ) := ⟨_, rfl⟩
  rw [← hy] at hsum ⊢
  have n1 : d j₀ * ε ≤ y * ε := mul_le_mul_of_nonneg_right (by linarith [hζn j₀]) hε
  have n2 : (2 * d j₀ + 8 * ζ j₀) * ε ≤ 8 * (y * ε) := by
    have := mul_le_mul_of_nonneg_right (show 2 * d j₀ + 8 * ζ j₀ ≤ 8 * y by linarith [hdn j₀]) hε
    linarith
  have n3 : (d j₀ + 8 * ζ j₀) * ε ≤ 8 * (y * ε) := by
    have := mul_le_mul_of_nonneg_right (show d j₀ + 8 * ζ j₀ ≤ 8 * y by linarith [hdn j₀]) hε
    linarith
  have m1 : m j₀ * (81 * ((2 * d j₀ + 8 * ζ j₀) * ε)) ≤ m j₀ * (81 * (8 * (y * ε))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n2 (by norm_num)) (hm j₀)
  have m2 : a j₀ * (2 * ((d j₀ + 8 * ζ j₀) * ε)) ≤ a j₀ * (2 * (8 * (y * ε))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n3 zero_le_two) (ha j₀)
  have m3 : a (j₀ + 1) * (d j₀ * ε) ≤ a (j₀ + 1) * (y * ε) :=
    mul_le_mul_of_nonneg_left n1 (ha (j₀ + 1))
  have m4 : b * (d j₀ * ε) ≤ b * (y * ε) := mul_le_mul_of_nonneg_left n1 hb0
  have m5 : y * weightSlope T β m a j₀ * ε = m j₀ * (81 * (8 * (y * ε))) +
      a j₀ * (2 * (8 * (y * ε))) + a (j₀ + 1) * (y * ε) + b * (y * ε) := by
    unfold weightSlope
    rw [← hb]
    ring
  rw [m5]
  linarith

end Tower

/-! ## 4. Matrix fields in exponential charts -/

section Matrices

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}

/-- The distance of the matrices of two elements, times a number. -/
def matrixSize (k : ℝ) (u u' : H) : ℝ :=
  k * frobNorm ((u.1.1 : Matrix (Fin d) (Fin d) ℂ) - u'.1.1)

/-- A multiple of the distance of two matrices is a size for changes in a group of unitary
matrices. -/
theorem changeSize_matrixSize {s : H → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hs : ∀ u u' : H, |s u - s u'| ≤ matrixSize k u u') : ChangeSize s (matrixSize k) where
  self u := by
    unfold matrixSize
    rw [sub_self, frobNorm_zero, mul_zero]
  mul u u' v v' := by
    unfold matrixSize
    have h1 : ((u * v : H).1.1 : Matrix (Fin d) (Fin d) ℂ) - (u' * v' : H).1.1 =
        (u.1.1 - u'.1.1) * v.1.1 + u'.1.1 * (v.1.1 - v'.1.1) := by
      change u.1.1 * v.1.1 - u'.1.1 * v'.1.1 = _
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [← mul_add, h1]
    exact mul_le_mul_of_nonneg_left ((frobNorm_add_le _ _).trans (add_le_add
      (frobNorm_unitary_mul_right _ v.1).le (frobNorm_unitary_mul_left u'.1 _).le)) hk
  inv u u' := by
    unfold matrixSize
    have h1 : ((u⁻¹ : H).1.1 : Matrix (Fin d) (Fin d) ℂ) - (u'⁻¹ : H).1.1 =
        Matrix.conjTranspose (u.1.1 - u'.1.1) := (Matrix.conjTranspose_sub _ _).symm
    refine le_of_eq ?_
    rw [h1, frobNorm_conjTranspose]
  lip := hs

/-- WILSON'S CHARACTER: the real part of the trace has the norm of the unit matrix as constant. -/
theorem abs_trace_sub_le (u u' : H) :
    |(Matrix.trace (u.1.1 : Matrix (Fin d) (Fin d) ℂ)).re - (Matrix.trace u'.1.1).re| ≤
      matrixSize (frobNorm (1 : Matrix (Fin d) (Fin d) ℂ)) u u' := by
  have h1 : (Matrix.trace (u.1.1 : Matrix (Fin d) (Fin d) ℂ)).re - (Matrix.trace u'.1.1).re =
      (Matrix.trace ((1 : Matrix (Fin d) (Fin d) ℂ) * (u.1.1 - u'.1.1))).re := by
    rw [Matrix.one_mul, Matrix.trace_sub, Complex.sub_re]
  rw [h1]
  exact abs_re_trace_mul_le_frobNorm _ _

/-- Two points of `n` coordinates that differ at most by `δ` at each of them. -/
theorem norm_toLp_sub_le {n : ℕ} {z z' : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k, |z' k - z k| ≤ δ) :
    ‖(WithLp.toLp 2 z' : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 z‖ ≤ Real.sqrt n * δ := by
  have h1 : ‖(WithLp.toLp 2 z' : EuclideanSpace ℝ (Fin n)) - WithLp.toLp 2 z‖ ^ 2 ≤
      (Real.sqrt n * δ) ^ 2 := by
    have h2 : ∑ _k : Fin n, δ ^ 2 = (n : ℝ) * δ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq, ← h2]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change ‖z' k - z k‖ ^ 2 ≤ δ ^ 2
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
  exact (le_abs_self _).trans
    (abs_le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) hδ))

variable {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))}

variable (hc) in
/-- The constant of the exponential chart in the largest coordinate, for a class function with the
constant `k`: `k` times three halves of the root of the dimension of the group. -/
def chartSlope (k : ℝ) : ℝ := k * (3 / 2 * Real.sqrt (lieDimSubgroup H hc))

theorem chartSlope_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ chartSlope hc k :=
  mul_nonneg hk (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))

/-- THE EXPONENTIAL CHART HAS THIS CONSTANT on a box with a small side, round every element. -/
theorem matrixSize_expAt_le {k : ℝ} (hk : 0 ≤ k) {ρ : ℝ} (h : SmallSide H hc ρ)
    {z z' : Fin (lieDimSubgroup H hc) → ℝ} (hz : z ∈ box (fun _ ↦ -ρ) fun _ ↦ ρ)
    (hz' : z' ∈ box (fun _ ↦ -ρ) fun _ ↦ ρ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i, |z' i - z i| ≤ δ) (p : H) :
    matrixSize k (expAt H hc z' * p) (expAt H hc z * p) ≤ chartSlope hc k * δ := by
  have h10 : ∀ y : Fin (lieDimSubgroup H hc) → ℝ, y ∈ box (fun _ ↦ -ρ) (fun _ ↦ ρ) →
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc)))‖ ≤ 1 / 10 := fun y hy ↦
    (norm_lt_of_mem_box h hy).le.trans (haarChartRadius_le_tenth H hc)
  have h1 : frobNorm (((expAt H hc z').1.1 : Matrix (Fin d) (Fin d) ℂ) - (expAt H hc z).1.1) ≤
      3 / 2 * ‖(WithLp.toLp 2 z' : EuclideanSpace ℝ (Fin (lieDimSubgroup H hc))) -
        WithLp.toLp 2 z‖ := (expEucl_biLipschitz_tenth H hc (h10 z' hz') (h10 z hz)).2
  have h3 : frobNorm (((expAt H hc z' * p : H).1.1 : Matrix (Fin d) (Fin d) ℂ) -
      (expAt H hc z * p : H).1.1) =
        frobNorm (((expAt H hc z').1.1 : Matrix (Fin d) (Fin d) ℂ) - (expAt H hc z).1.1) := by
    have h4 : ((expAt H hc z' * p : H).1.1 : Matrix (Fin d) (Fin d) ℂ) -
        (expAt H hc z * p : H).1.1 = ((expAt H hc z').1.1 - (expAt H hc z).1.1) * p.1.1 := by
      change (expAt H hc z').1.1 * p.1.1 - (expAt H hc z).1.1 * p.1.1 = _
      rw [sub_mul]
    rw [h4]
    exact frobNorm_unitary_mul_right _ p.1
  unfold matrixSize chartSlope
  rw [h3, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) hk
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toLp_sub_le hδ hd) (by norm_num)

variable [CompactSpace H] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ}

/-- THE VALUE OF A CELL IN ITS CHART, at every seat of the cell. -/
theorem matrixSize_cellChart_le {k : ℝ} (hk : 0 ≤ k) (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (c : SiteCell N L T) (p : Seat → H)
    {z z' : CellCoord (lieDimSubgroup H hc) c → ℝ}
    (hz : z ∈ box (cellChart hρ hu c p).a (cellChart hρ hu c p).b)
    (hz' : z' ∈ box (cellChart hρ hu c p).a (cellChart hρ hu c p).b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i, |z' i - z i| ≤ δ) (o : Seat) :
    matrixSize k ((cellChart hρ hu c p).χ z' o) ((cellChart hρ hu c p).χ z o) ≤
      chartSlope hc k * δ := by
  obtain ⟨j, h, y | e⟩ := c
  · exact matrixSize_expAt_le hk (hρ j) (z := fun i ↦ z ⟨o, i⟩) (z' := fun i ↦ z' ⟨o, i⟩)
      (fun i ↦ hz ⟨o, i⟩) (fun i ↦ hz' ⟨o, i⟩) hδ (fun i ↦ hd ⟨o, i⟩) (p o)
  · exact matrixSize_expAt_le hk (hρ j) hz hz' hδ hd (p fun _ ↦ 1)

/-- THE CONSTANT OF THE LOGARITHM OF THE WEIGHT in the charts of a ball at the step `j`: the number
of the cells of a ball, the slope of the step at one cell, and the constant of the charts. -/
def ballSlope (T : ℕ) (β : ℝ) (m a : ℕ → ℝ) (R : ℕ → ℕ) (S₀ : ℕ) (k₀ : ℝ) (j : ℕ) : ℝ :=
  matesCount R S₀ 1 j * weightSlope T β m a j * k₀

theorem weightSlope_nonneg (T : ℕ) (β : ℝ) {m a : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j)
    (j : ℕ) : 0 ≤ weightSlope T β m a j := by
  unfold weightSlope
  have h1 := hm j
  have h2 := ha j
  have h3 := ha (j + 1)
  have h4 : 0 ≤ if j + 1 = T then 24 * |β| else 0 := zero_le_ite (by positivity) _
  positivity

theorem ballSlope_mono (T : ℕ) (β : ℝ) {m a : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j)
    (R : ℕ → ℕ) (S₀ : ℕ) {k₀ k₁ : ℝ} (h : k₀ ≤ k₁) (j : ℕ) :
    ballSlope T β m a R S₀ k₀ j ≤ ballSlope T β m a R S₀ k₁ j :=
  mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg _) (weightSlope_nonneg T β hm ha j))

/-- The cells of a ball of a tower are not more than those within one step of the marks. -/
theorem card_siteBall_le (R : ℕ → ℕ) (A B : Finset (Site4D (side N L 0))) {s₀ S₀ : ℕ}
    (hS₀ : s₀ ≤ S₀) [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] (c : SiteCell N L T) :
    ((siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c).card ≤
      matesCount R S₀ 1 c.step := by
  refine (Finset.card_le_card (t := (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).mates c)
    fun y hy ↦ ?_).trans (card_siteMates_le (r₀ := 1) rfl rfl c)
  obtain ⟨h1, h2⟩ := mem_ball.1 hy
  refine Cells.mem_mates.2 ⟨h1, ?_⟩
  rw [dist_comm]
  refine h2.trans ?_
  have h3 : (0 : ℝ) ≤ spacing L R c.step :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h4 : (s₀ : ℝ) ≤ S₀ := Nat.cast_le.2 hS₀
  have h5 : (0 : ℝ) ≤ S₀ := Nat.cast_nonneg S₀
  have h6 := mul_le_mul_of_nonneg_right h4 h3
  have h7 := mul_nonneg h5 h3
  change (s₀ : ℝ) * spacing L R c.step ≤
    18 * ((S₀ : ℝ) * spacing L R c.step + ((1 : ℕ) : ℝ) * spacing L R c.step) +
      3 * spacing L R c.step
  rw [Nat.cast_one, one_mul]
  linarith

variable {J : Set (SiteCell N L T)} {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}
  {R : ℕ → ℕ} {A B : Finset (Site4D (side N L 0))} {s₀ S₀ : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)]

/-- **THE LOGARITHM OF THE WEIGHT OF A TOWER HAS A CONSTANT IN THE CHARTS OF EVERY BALL**, whatever
is known and whatever the coarsest field is; `k₀` is any number that is not below the constant of
the charts. -/
theorem logLipschitz_ballCharts {s : H → ℝ} (hs : Continuous s) {k k₀ : ℝ} (hk : 0 ≤ k)
    (hk₀ : chartSlope hc k ≤ k₀) (hs1 : ∀ v v' : H, |s v - s v'| ≤ matrixSize k v v') (β : ℝ)
    {m a : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j) (hS₀ : s₀ ≤ S₀)
    (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (hp : Reference (siteTower R A B s₀ S₀) p)
    {c : SiteCell N L T}
    (hJ : ∀ j ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c, j ∈ J)
    (Q : Finset (SiteCell N L T)) (x : SiteCell N L T → Seat → H)
    (W : Link4D (side N L 0) → H) :
    LogLipschitz (X := fun _ : SiteCell N L T ↦ Seat → H) (ballCharts hρ hu hp hJ Q x)
      (logFactor s β m a W) (ballSlope T β m a R S₀ k₀ c.step) := by
  intro y z hz z' hz'
  have he : ChangeSize s (matrixSize k) := changeSize_matrixSize hk hs1
  have hδ : 0 ≤ ‖z' - z‖ := norm_nonneg _
  have hε : 0 ≤ chartSlope hc k * ‖z' - z‖ := mul_nonneg (chartSlope_nonneg hk) hδ
  have hw := weightSlope_nonneg T β hm ha c.step
  have hmem : ∀ i ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c \ Q,
      i.step = c.step := fun i hi ↦ (mem_ball.1 (Finset.mem_sdiff.1 hi).1).1
  have hoff : ∀ i, i ∉ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c \ Q →
      put (ballCharts hρ hu hp hJ Q x) y z' i = put (ballCharts hρ hu hp hJ Q x) y z i :=
    fun i hi ↦ (put_off _ y hi).trans (put_off _ y hi).symm
  have hval : ∀ i o, matrixSize k (put (ballCharts hρ hu hp hJ Q x) y z' i o)
      (put (ballCharts hρ hu hp hJ Q x) y z i o) ≤ chartSlope hc k * ‖z' - z‖ := by
    intro i o
    by_cases hi : i ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c \ Q
    · have h1 : ∀ w, put (ballCharts hρ hu hp hJ Q x) y w i =
          (cellChart hρ hu i (p i x)).χ fun q ↦ w ⟨⟨i, hi⟩, q⟩ := fun w ↦
        put_mem (ballCharts hρ hu hp hJ Q x) y ⟨i, hi⟩
      rw [h1, h1]
      exact matrixSize_cellChart_le hk hρ hu i (p i x) (fun q ↦ hz ⟨⟨i, hi⟩, q⟩)
        (fun q ↦ hz' ⟨⟨i, hi⟩, q⟩) hδ (fun q ↦ norm_le_pi_norm (z' - z) ⟨⟨i, hi⟩, q⟩) o
    · rw [hoff i hi, he.self]
      exact hε
  have key := sum_abs_logFactor_sub_le he hs β hm ha W hmem hoff hval hε
  have hcard : ((((siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c \ Q).card : ℕ) : ℝ) ≤
      matesCount R S₀ 1 c.step :=
    Nat.cast_le.2 ((Finset.card_le_card Finset.sdiff_subset).trans (card_siteBall_le R A B hS₀ c))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (key.trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (ballSlope_mono T β hm ha R S₀ hk₀ c.step) hδ)))
  have h2 : ballSlope T β m a R S₀ (chartSlope hc k) c.step * ‖z' - z‖ =
      (matesCount R S₀ 1 c.step : ℝ) * weightSlope T β m a c.step *
        (chartSlope hc k * ‖z' - z‖) := by
    unfold ballSlope
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hw) hε

end Matrices

/-! ## 5. The effective weight splits, from the chance of a rough ball and one gap -/

section Exchange

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}
  [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ} {C : Cells (SiteCell N L T)}
  {J : Set (SiteCell N L T)} {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}

/-- **WHAT IS ASKED OF THE LAW OVER ONE COARSEST FIELD `W` IN ONE BALL**, in the exponential charts
round the reference values `p`, at every good cell `c`.
* A ball is rarely rough: over every outside that is clean at the coarser cells next to the ball,
  the chance that a cell of the ball is not in its box is at most `q`.
* A ball is a bowl: whatever cells of the ball are known, the effective potential, that is, the
  potential of the charts less the logarithm of the weight integrated over the finer cells, has a
  twisted gap between the coordinates of `c` and those of the cells beyond the distance `t`. -/
structure RareAndCurved (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ c, Good C c → ∀ j ∈ C.ball c, j ∈ J) (s : H → ℝ) (β : ℝ)
    (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H) (t e : ℕ → ℝ) (q : ℕ → ℝ≥0∞) : Prop where
  rare : ∀ y, Good C y → RareHere (X := fun _ : SiteCell N L T ↦ Seat → H) C
    (cellLaw (turnDensity u)) (cleanCells hc ρ J p) (siteWeight s β m a W) y (q (C.lev y))
  gap : ∀ c (h : Good C c), ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : SiteCell N L T → Seat → H,
    (∀ i ∈ Q ∪ C.low c, x ∈ cleanCells hc ρ J p i) → Nonempty (TwistedGap
      (fun z ↦ chartPot (ballCharts hρ hu hp (hJ c h) Q x) z -
        finerLog (X := fun _ : SiteCell N L T ↦ Seat → H) (cellLaw (turnDensity u))
          (logFactor s β m a W) (C.fine c) (put (ballCharts hρ hu hp (hJ c h) Q x) x z))
      (lower (ballCharts hρ hu hp (hJ c h) Q x)) (upper (ballCharts hρ hu hp (hJ c h) Q x))
      (coreOf C c Q (CellCoord (lieDimSubgroup H hc)))
      (rimOf C c Q (CellCoord (lieDimSubgroup H hc)) (t (C.lev c))) (e (C.lev c)))

variable {R : ℕ → ℕ} {A B : Finset (Site4D (side N L 0))} {s₀ S₀ : ℕ}

/-- The constant of the logarithm of the weight is supplied by the tower itself. -/
theorem lawInBalls_of_rareAndCurved {s : H → ℝ} (hs : Continuous s) {k k₀ : ℝ} (hk : 0 ≤ k)
    (hk₀ : chartSlope hc k ≤ k₀) (hs1 : ∀ v v' : H, |s v - s v'| ≤ matrixSize k v v') {β : ℝ}
    {m a : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j) (hS₀ : s₀ ≤ S₀) {hρ : ∀ j, SmallSide H hc (ρ j)}
    {hu : ∀ j z, Continuous (u j z)} {hp : Reference (siteTower R A B s₀ S₀) p}
    {hJ : ∀ c, Good (siteTower R A B s₀ S₀) c →
      ∀ j ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c, j ∈ J}
    {W : Link4D (side N L 0) → H} {t e : ℕ → ℝ} {q : ℕ → ℝ≥0∞}
    (h : RareAndCurved hρ hu hp hJ s β m a W t e q) :
    LawInBalls hρ hu hp hJ s β m a W t (ballSlope T β m a R S₀ k₀) e q where
  rare := h.rare
  lip c hg Q _ _ x _ :=
    logLipschitz_ballCharts hs hk hk₀ hs1 β hm ha hS₀ hρ hu hp (hJ c hg) Q x W
  gap := h.gap

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, FROM THE CHANCE OF A
ROUGH BALL AND ONE GAP.** `T` block steps with random frames over Wilson's weight, with values in a
closed subgroup of the unitary matrices and a class function `s` whose constant in the distance of
matrices is `k`. Four coarsest fields agree off `A` and `B`, where they are one field `V₀₀`. For
every pair of coarsest fields that are `V₀₀` there and differ from each other only next to `B` let
there be common reference values for which, over each of the two fields, a ball is rarely rough and
its effective potential has a twisted gap. Then the mixed difference of the logarithm of the
effective weight falls exponentially with the distance of `A` and `B`, with a bound that does not
depend on the number of the steps. The constant of the logarithm of the weight in the charts of a
ball is the explicit number `ballSlope`. -/
theorem effWeight_exchange_of_rare_and_curved {s : H → ℝ} (hs : Continuous s)
    (hs' : ∀ g w, s (g * w * g⁻¹) = s w) {k k₀ : ℝ} (hk : 0 ≤ k) (hk₀ : chartSlope hc k ≤ k₀)
    (hs1 : ∀ v v' : H, |s v - s v'| ≤ matrixSize k v v') (β : ℝ) {m a : ℕ → ℝ}
    (hm : ∀ j, 0 ≤ m j) (ha : ∀ j, 0 ≤ a j) (ha₀ : 0 < a 0) (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (hψ : ∀ j z, TurnWeight (turnDensity u j z))
    (hLR : SiteFits L R) (hT : 0 < T) {c₀ : ℝ} (hc₀ : 0 < c₀) (hpath : ShortPaths s c₀)
    (hA : A.Nonempty) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → H}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {τ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {n : ℕ → ℕ} (hM : MiddleFits L R s₀ S₀ τ n)
    {p₀ q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0} {e E : ℕ → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3)
    (hN : BallNumbers (fun i ↦ (θ i : ℝ≥0∞)) p₀ (matesCount R S₀ 1) (innerCount L R S₀ τ) n
      (ballSlope T β m a R S₀ k₀) (fun i ↦ 2 * ρ i) e E)
    (hin : ∀ W W' : Link4D (side N L 0) → H, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H)
        (hp : Reference (siteTower R A B s₀ S₀) p)
        (hJ : ∀ c, Good (siteTower R A B s₀ S₀) c →
          ∀ j ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c, j ∈ J),
          RareAndCurved hρ hu hp hJ s β m a W (fun i ↦ (τ : ℝ) * spacing L R i) e q ∧
            RareAndCurved hρ hu hp hJ s β m a W' (fun i ↦ (τ : ℝ) * spacing L R i) e q) {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n₀ + 1) * siteStride L R S₀ + siteMargin L R S₀ <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c₀ * A.card) * siteBound R S₀ θ A.card n₀ := by
  refine effWeight_exchange_in_charts hs hs' β m a hρ hu hψ hLR hT ha₀ hc₀ hpath hA h1 h1' h2 h2'
    hs₀ hS₀ hM hθ1 hθ hq hN (fun W W' hW hW' ↦ ?_) hAB
  obtain ⟨J, p, hp, hJ, hl, hl'⟩ := hin W W' hW hW'
  exact ⟨J, p, hp, hJ, lawInBalls_of_rareAndCurved hs hk hk₀ hs1 hm ha hS₀ hl,
    lawInBalls_of_rareAndCurved hs hk hk₀ hs1 hm ha hS₀ hl'⟩

end Exchange

end

end Aperanton.LogarithmOfTheWeightOfATowerIsLipschitz4D
