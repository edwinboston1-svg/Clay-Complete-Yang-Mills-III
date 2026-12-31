/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ExchangeWithNumbersOfEachLevelAcrossACleanLayer4D
import Aperanton.TwoIntegralsGrowWhenTheirPointsAreInterpolatedInEveryCoordinate4D

/-!
# A clean ball in charts, and the second input of the exchange from four values of its potential

Namespace `Aperanton.CleanBallInCharts4D`.

## What it binds

The cells of many levels of root 2982, with the clean sets `cl` of the cells and two weights `w` and
`w'`. `cleanAt cl x j` is the set of the clean values at the cell `j` when the others are as in `x`.
A CHART of a cell (`CellChart`) writes its measure, on its clean set, as the image of a density
`exp (-v)` on a box with the coordinates `κ`. For the cells `Y` of a ball that are integrated
`put C x z` is the field with the values of the charts at `z` on `Y` and `x` elsewhere, and
`pot C F w x z` the EFFECTIVE POTENTIAL OF THE BALL: the potentials `v` of the charts, less the
logarithm of the weight `w` integrated over the finer cells `F` at this field.

## What it proves

1. THE INTEGRAL OVER A CLEAN BALL IN CHARTS (`lmarginal_eq_charts`, `ballMean_eq_charts`): the
   integral of a function of the value at one cell over the clean values of the ball, with the finer
   cells integrated over all their values, is the integral over a box with the density `exp (-pot)`.
2. THE FAR FIELD IS FORGOTTEN IN ONE BALL (`ballMean_div_le`): if the effective potentials for two
   fields outside satisfy `pot z₁ + pot' z₁' ≤ pot z + pot' z' + d` for the points between `z` and
   `z'` for parts that are one at the coordinates of the cell `c`, the means of a function of the
   value at `c` with values in `[0, 1]` differ by at most `exp d - 1`.
3. THE SECOND INPUT OF THE EXCHANGE (`forgetsHere_of_fourValues`, `forgetsAt_of_fourValues`): the
   inequality between four values for the ball of every free cell (`FourValuesHere`), with a number
   for each level, gives `ForgetsAt` of root 2982 with the same numbers.

## The use

The exchange across a clean layer asks two things in one ball at each level. The second one is here
an inequality between four values of one function of finitely many real coordinates. For a step of
the tower of block steps this function is the classical energy of the step in charts plus the
effective potential of the finer levels, and the inequality follows from a gap of the twisted form
of its second derivatives.

## The proof

The clean set of a cell of the ball reads the cell itself and coarser cells next to the ball, which
are held; so the clean values of the ball are a product, and the measures of the cells are carried
to one box. The integral over the finer cells comes first; it depends on the values on the ball and
its logarithm is a part of the potential. (2) is the theorem of root 3000 on some coordinates of a
box under two potentials.

## The row

Root 2982 holds the exchange with a number for each level, root 3000 the inequality of the four
functions.

## The constants at the values the hypotheses force

There is no constant: `exp d - 1` is the number of the level.

## The controls

For equal weights and equal fields outside and parts that are one at all coordinates the inequality
between four values holds with `d = 0`, and (2) says that the means are equal. The forged claim asks
the inequality of the levels with the numbers `p` and concludes with numbers that are zero.

## The names it supplies

`lintegral_prod_pi`; `pi_withDensity_eq`; `lintegral_curry`; `CellChart`; `Coord`; `lower`;
`upper`; `put`; `chartPot`; `lower_lt`; `put_mem`; `put_off`; `put_mem_set`;
`lmarginal_eq_charts`; `pot`; `ballMean_eq_charts`; `ballMean_div_le`; `cleanAt`;
`measurableSet_cleanAt`; `mem_low_of_reads`; `allClean_ball_iff`; `RareHere`; `ForgetsHere`;
`rareAt_iff`; `forgetsAt_iff`; `FourValuesHere`; `lmarginal_ne_top_of_weight`;
`forgetsHere_of_fourValues`; `forgetsAt_of_fourValues`.

## The domain of the statements

All cells of root 2982 with `Sits`, probability measures on the cells, weights that are measurable
and bounded, clean sets that read the cell and coarser cells within the range; charts with a finite
set of coordinates for each cell.
-/

set_option autoImplicit false

namespace Aperanton.CleanBallInCharts4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.FourFunctionsOfInterpolatedPoints4D

noncomputable section

/-! ## 1. Products of measures with densities, and coordinates of coordinates -/

section Products

/-- The integral of a product of functions of the single coordinates. -/
theorem lintegral_prod_pi {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]
    {m : ∀ j, Measure (E j)} [∀ j, SigmaFinite (m j)] {f : ∀ j, E j → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (x : ∀ j, E j) :
    ∫⁻ z, ∏ j, f j (z j) ∂Measure.pi m = ∏ j, ∫⁻ u, f j u ∂m j := by
  classical
  have hm : ∀ t : Finset J, Measurable fun y : ∀ j, E j ↦ ∏ j ∈ t, f j (y j) := fun t ↦
    Finset.measurable_fun_prod t fun j _ ↦ (hf j).comp (measurable_pi_apply j)
  have h : ∀ (s : Finset J) (x : ∀ j, E j),
      (∫⋯∫⁻_s, (fun y ↦ ∏ j ∈ s, f j (y j)) ∂m) x = ∏ j ∈ s, ∫⁻ u, f j u ∂m j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x
      simp
    | insert i s hi ih =>
      intro x
      have h1 : ∀ u, (∫⋯∫⁻_s, (fun y ↦ ∏ j ∈ insert i s, f j (y j)) ∂m) (update x i u) =
          (∏ j ∈ s, ∫⁻ u, f j u ∂m j) * f i u := by
        intro u
        rw [← ih (update x i u)]
        refine Eq.trans (lmarginal_congr_on m (g := fun y ↦ (∏ j ∈ s, f j (y j)) * f i (y i))
          fun y _ ↦ ?_) (lmarginal_mul_const_on m (g := fun y ↦ f i (y i)) (hm s) fun y hy ↦ ?_)
        · rw [Finset.prod_insert hi, mul_comm]
        · rw [hy i hi, update_self]
      rw [lmarginal_insert _ (hm _) hi, Finset.prod_insert hi, lintegral_congr h1,
        lintegral_const_mul _ (hf i), mul_comm]
  rw [lintegral_eq_lmarginal_univ x]
  exact h Finset.univ x

/-- A product of measures with densities has the product of the densities. -/
theorem pi_withDensity_eq {J : Type*} [Fintype J] {E : J → Type*} [∀ j, MeasurableSpace (E j)]
    {m : ∀ j, Measure (E j)} [∀ j, SigmaFinite (m j)] {f : ∀ j, E j → ℝ≥0∞}
    [∀ j, SigmaFinite ((m j).withDensity (f j))] (hf : ∀ j, Measurable (f j)) (x : ∀ j, E j) :
    Measure.pi (fun j ↦ (m j).withDensity (f j)) =
      (Measure.pi m).withDensity fun z ↦ ∏ j, f j (z j) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_prod_pi hf x]
  exact Finset.prod_congr rfl fun j _ ↦ (withDensity_apply _ (hs j)).symm

/-- An integral over the coordinates of all cells as one over all coordinates. -/
theorem lintegral_curry {J : Type*} {κ : J → Type*} [Fintype J] [∀ j, Fintype (κ j)]
    {m : (j : J) × κ j → Measure ℝ} [∀ p, SigmaFinite (m p)] {f : (∀ j, κ j → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ z, f z ∂Measure.pi (fun j ↦ Measure.pi fun k ↦ m ⟨j, k⟩) =
      ∫⁻ z : (j : J) × κ j → ℝ, f (fun j k ↦ z ⟨j, k⟩) ∂Measure.pi m := by
  have hu : Measurable fun (w : ∀ j, κ j → ℝ) (p : (j : J) × κ j) ↦ w p.1 p.2 := by
    refine Measurable.of_eval fun p ↦ ?_
    have h1 : Measurable fun w : ∀ j, κ j → ℝ ↦ w p.1 := measurable_pi_apply p.1
    exact (measurable_pi_apply p.2).comp h1
  have hc : Measurable fun (z : (j : J) × κ j → ℝ) (j : J) (k : κ j) ↦ z ⟨j, k⟩ := by
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
    exact measurable_pi_apply (⟨j, k⟩ : (j : J) × κ j)
  have h : Measure.pi m = (Measure.pi fun j ↦ Measure.pi fun k ↦ m ⟨j, k⟩).map
      fun w p ↦ w p.1 p.2 := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have h1 : (fun (w : ∀ j, κ j → ℝ) (p : (j : J) × κ j) ↦ w p.1 p.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j ↦ Set.univ.pi fun k ↦ s ⟨j, k⟩ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_univ_pi, Sigma.forall]
    rw [Measure.map_apply hu (MeasurableSet.univ_pi hs), h1, Measure.pi_pi, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun j _ ↦ Measure.pi_pi _ _
  rw [h]
  exact (lintegral_map (hf.comp hc) hu).symm

end Products

/-! ## 2. Charts of cells -/

section Charts

/-- A CHART OF A CELL: the measure `μ` on the set `K` is the image, under `χ`, of the measure
with the density `exp (-v)` on a box with the coordinates `κ`. -/
structure CellChart {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (K : Set Z) (κ : Type*)
    [Fintype κ] where
  /-- the lower ends of the sides of the box -/
  a : κ → ℝ
  /-- the upper ends of the sides of the box -/
  b : κ → ℝ
  /-- the chart -/
  χ : (κ → ℝ) → Z
  /-- the potential of the density -/
  v : (κ → ℝ) → ℝ
  lt : ∀ k, a k < b k
  measurable_χ : Measurable χ
  measurable_v : Measurable v
  maps : ∀ z ∈ box a b, χ z ∈ K
  eq : μ.restrict K = ((Measure.pi (sides a b)).withDensity
    fun z ↦ ENNReal.ofReal (Real.exp (-v z))).map χ

/-- The coordinates of the cells of `Y`; the cell `j` has the coordinates `κ j`. -/
abbrev Coord {δ : Type*} (Y : Finset δ) (κ : δ → Type*) := (j : Y) × κ j

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {κ : δ → Type*}
  [∀ i, Fintype (κ i)] {Y : Finset δ} {K : ∀ j : Y, Set (X j)}

/-- The lower ends of the sides, for all cells of `Y`. -/
def lower (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (p : Coord Y κ) : ℝ := (C p.1).a p.2

/-- The upper ends of the sides, for all cells of `Y`. -/
def upper (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (p : Coord Y κ) : ℝ := (C p.1).b p.2

/-- The field with the values of the charts at the cells of `Y`, and `x` at the others. -/
def put (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (x : ∀ i, X i) (z : Coord Y κ → ℝ) : ∀ i, X i :=
  updateFinset x Y fun j ↦ (C j).χ fun k ↦ z ⟨j, k⟩

/-- The potential of the densities of all charts. -/
def chartPot (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (z : Coord Y κ → ℝ) : ℝ :=
  ∑ j, (C j).v fun k ↦ z ⟨j, k⟩

omit [DecidableEq δ] [∀ i, IsProbabilityMeasure (μ i)] in
theorem lower_lt (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (p : Coord Y κ) :
    lower C p < upper C p :=
  (C p.1).lt p.2

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem put_mem (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (x : ∀ i, X i)
    {z : Coord Y κ → ℝ} (j : Y) :
    put C x z j = (C j).χ fun k ↦ z ⟨j, k⟩ := dite_eq_left j.2

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem put_off (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (x : ∀ i, X i)
    {z : Coord Y κ → ℝ} {i : δ}
    (hi : i ∉ Y) : put C x z i = x i := dite_eq_right hi

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem put_mem_set (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (x : ∀ i, X i) {z : Coord Y κ → ℝ}
    (hz : z ∈ box (lower C) (upper C)) (j : Y) : put C x z j ∈ K j := by
  rw [put_mem]
  exact (C j).maps _ fun k ↦ hz ⟨j, k⟩

/-- AN INTEGRAL OVER THE CELLS `Y`, of a function that vanishes where the value at one of them is
not in its set, in the charts of the cells. -/
theorem lmarginal_eq_charts (C : ∀ j : Y, CellChart (μ j) (K j) (κ j))
    (hK : ∀ j, MeasurableSet (K j)) {g : (∀ i, X i) → ℝ≥0∞} (hg : Measurable g) {x : ∀ i, X i}
    (h0 : ∀ u : ∀ j : Y, X j, (∃ j, u j ∉ K j) → g (updateFinset x Y u) = 0) :
    (∫⋯∫⁻_Y, g ∂μ) x = ∫⁻ z, ENNReal.ofReal (Real.exp (-chartPot C z)) * g (put C x z)
      ∂Measure.pi (sides (lower C) (upper C)) := by
  obtain ⟨ν, hν⟩ : ∃ ν : ∀ j : Y, Measure (κ j → ℝ), ν = fun j ↦
      (Measure.pi (sides (C j).a (C j).b)).withDensity
        fun z ↦ ENNReal.ofReal (Real.exp (-(C j).v z)) := ⟨_, rfl⟩
  have hνK : ∀ j : Y, (μ j).restrict (K j) = (ν j).map (C j).χ := fun j ↦ by
    rw [hν]
    exact (C j).eq
  have hsig : ∀ j : Y, SigmaFinite ((ν j).map (C j).χ) := fun j ↦ by
    rw [← hνK]
    infer_instance
  have hsig' : ∀ j : Y, SigmaFinite ((Measure.pi (sides (C j).a (C j).b)).withDensity
      fun z ↦ ENNReal.ofReal (Real.exp (-(C j).v z))) := fun j ↦ by
    have h1 : SigmaFinite (ν j) := (hsig j).of_map _ (C j).measurable_χ.aemeasurable
    rwa [hν] at h1
  have hρ : ∀ j : Y, Measurable fun z : κ j → ℝ ↦ ENNReal.ofReal (Real.exp (-(C j).v z)) := fun j ↦
    (Real.measurable_exp.comp (C j).measurable_v.neg).ennreal_ofReal
  have hχ : Measurable fun (z : ∀ j : Y, κ j → ℝ) (j : Y) ↦ (C j).χ (z j) := by
    refine Measurable.of_eval fun j ↦ ?_
    have h1 : Measurable fun z : ∀ j : Y, κ j → ℝ ↦ z j := measurable_pi_apply j
    exact (C j).measurable_χ.comp h1
  have hgu : Measurable fun u : ∀ j : Y, X j ↦ g (updateFinset x Y u) :=
    hg.comp measurable_updateFinset
  have hgz : Measurable fun z : ∀ j : Y, κ j → ℝ ↦ g (updateFinset x Y fun j ↦ (C j).χ (z j)) :=
    hgu.comp hχ
  have hP : Measurable fun z : ∀ j : Y, κ j → ℝ ↦
      ∏ j, ENNReal.ofReal (Real.exp (-(C j).v (z j))) :=
    Finset.measurable_fun_prod _ fun j _ ↦ (hρ j).comp (measurable_pi_apply j)
  have e1 : (∫⋯∫⁻_Y, g ∂μ) x =
      ∫⁻ u in Set.univ.pi K, g (updateFinset x Y u) ∂Measure.pi fun j : Y ↦ μ j := by
    change ∫⁻ u, g (updateFinset x Y u) ∂Measure.pi (fun j : Y ↦ μ j) = _
    rw [← lintegral_indicator (MeasurableSet.univ_pi hK)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.univ.pi K
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      refine h0 u ?_
      by_contra h
      exact hu fun j _ ↦ not_not.1 fun h' ↦ h ⟨j, h'⟩
  have e2 : (Measure.pi fun j : Y ↦ μ j).restrict (Set.univ.pi K) =
      (Measure.pi ν).map fun z j ↦ (C j).χ (z j) := by
    rw [Measure.pi_map_pi fun j ↦ (C j).measurable_χ.aemeasurable]
    refine (Measure.restrict_pi_pi _ _).trans ?_
    exact congrArg Measure.pi (funext hνK)
  have e3 : Measure.pi ν = (Measure.pi fun j : Y ↦ Measure.pi (sides (C j).a (C j).b)).withDensity
      fun z ↦ ∏ j, ENNReal.ofReal (Real.exp (-(C j).v (z j))) := by
    rw [hν]
    exact pi_withDensity_eq hρ fun _ _ ↦ 0
  have e4 : ∫⁻ z, (∏ j, ENNReal.ofReal (Real.exp (-(C j).v (z j)))) *
      g (updateFinset x Y fun j ↦ (C j).χ (z j))
        ∂Measure.pi (fun j : Y ↦ Measure.pi (sides (C j).a (C j).b)) =
      ∫⁻ z : Coord Y κ → ℝ, (∏ j, ENNReal.ofReal (Real.exp (-(C j).v fun k ↦ z ⟨j, k⟩))) *
        g (put C x z) ∂Measure.pi (sides (lower C) (upper C)) :=
    lintegral_curry (m := sides (lower C) (upper C)) (hP.mul hgz)
  rw [e1, e2, lintegral_map hgu hχ, e3, lintegral_withDensity_eq_lintegral_mul _ hP hgz]
  refine Eq.trans e4 (lintegral_congr fun z ↦ ?_)
  have e5 : Real.exp (-chartPot C z) = ∏ j, Real.exp (-(C j).v fun k ↦ z ⟨j, k⟩) := by
    unfold chartPot
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [e5, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le]

end Charts

/-! ## 3. One clean ball in charts -/

section Ball

variable {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {κ : δ → Type*}
  [∀ i, Fintype (κ i)] {Y F : Finset δ} {K : ∀ j : Y, Set (X j)} {cl : δ → Set (∀ i, X i)}
  {w w' : (∀ i, X i) → ℝ≥0∞} {x x' : ∀ i, X i}

/-- THE EFFECTIVE POTENTIAL OF A BALL IN CHARTS: the potential of the densities of the charts, less
the logarithm of the weight integrated over the finer cells `F`. -/
def pot (C : ∀ j : Y, CellChart (μ j) (K j) (κ j)) (F : Finset δ) (w : (∀ i, X i) → ℝ≥0∞)
    (x : ∀ i, X i) (z : Coord Y κ → ℝ) : ℝ :=
  chartPot C z - Real.log ((∫⋯∫⁻_F, w ∂μ) (put C x z)).toReal

/-- THE INTEGRAL OVER A CLEAN BALL IN CHARTS. The cells `Y` are integrated over their clean sets
`K` and the cells `F` over all values. It is the integral over a box with the density
`exp (-pot)`. -/
theorem ballMean_eq_charts (C : ∀ j : Y, CellChart (μ j) (K j) (κ j))
    (hK : ∀ j, MeasurableSet (K j)) (hYF : Disjoint Y F) (hcl : ∀ j, MeasurableSet (cl j))
    {B : Finset δ} {c : δ} (hc : c ∈ Y) (hw : Measurable w)
    (hB : ∀ y : ∀ i, X i, (∀ i, i ∉ Y → i ∉ F → y i = x i) →
      (y ∈ allClean cl B ↔ ∀ j : Y, y j ∈ K j))
    (h0 : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w ∂μ) (put C x z) ≠ 0)
    (h1 : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w ∂μ) (put C x z) ≠ ∞) {φ : X c → ℝ≥0∞}
    (hφ : Measurable φ) :
    ballMean μ cl (Y ∪ F) B c w φ x =
      ∫⁻ z, φ ((C ⟨c, hc⟩).χ fun k ↦ z ⟨⟨c, hc⟩, k⟩) *
        ENNReal.ofReal (Real.exp (-pot C F w x z)) ∂Measure.pi (sides (lower C) (upper C)) := by
  obtain ⟨h, hh⟩ : ∃ h : (∀ i, X i) → ℝ≥0∞,
      h = fun y ↦ flag (allClean cl B) y * (φ (y c) * w y) := ⟨_, rfl⟩
  have hhm : Measurable h := by
    rw [hh]
    exact (measurable_flag (measurableSet_allClean hcl B)).mul
      ((hφ.comp (measurable_pi_apply c)).mul hw)
  have e1 : ballMean μ cl (Y ∪ F) B c w φ x = (∫⋯∫⁻_Y, (∫⋯∫⁻_F, h ∂μ) ∂μ) x := by
    rw [← lmarginal_union μ h hhm hYF, hh]
    rfl
  -- off the clean sets the inner integral vanishes
  have h2 : ∀ u : ∀ j : Y, X j, (∃ j, u j ∉ K j) → (∫⋯∫⁻_F, h ∂μ) (updateFinset x Y u) = 0 := by
    rintro u ⟨j, hj⟩
    refine (lmarginal_congr_on μ (g := fun _ ↦ 0) fun y hy ↦ ?_).trans
      (lmarginal_const_prob μ F 0 _)
    have h3 : y ∉ allClean cl B := by
      rw [hB y fun i hi hi' ↦ (hy i hi').trans (updateFinset_off x u hi)]
      intro h4
      refine hj ?_
      have h5 := h4 j
      rwa [hy j (Finset.disjoint_left.1 hYF j.2), show updateFinset x Y u j = u j from
        dite_eq_left j.2] at h5
    rw [hh]
    change flag (allClean cl B) y * _ = 0
    rw [flag_of_notMem h3, zero_mul]
  -- on them it is the value of `φ` times the weight integrated over the finer cells
  have h3 : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, h ∂μ) (put C x z) =
      (∫⋯∫⁻_F, w ∂μ) (put C x z) * φ ((C ⟨c, hc⟩).χ fun k ↦ z ⟨⟨c, hc⟩, k⟩) := by
    intro z hz
    refine (lmarginal_congr_on μ (g := fun y ↦ w y * φ (y c)) fun y hy ↦ ?_).trans
      (lmarginal_mul_const_on μ (g := fun y ↦ φ (y c)) hw fun y hy ↦ ?_)
    · have h4 : y ∈ allClean cl B := by
        rw [hB y fun i hi hi' ↦ (hy i hi').trans (put_off C x hi)]
        intro j
        rw [hy j (Finset.disjoint_left.1 hYF j.2)]
        exact put_mem_set C x hz j
      rw [hh]
      change flag (allClean cl B) y * (φ (y c) * w y) = w y * φ (y c)
      rw [flag_of_mem h4, one_mul, mul_comm]
    · rw [hy c (Finset.disjoint_left.1 hYF hc)]
      exact congrArg φ (put_mem C x ⟨c, hc⟩)
  rw [e1, lmarginal_eq_charts C hK (hhm.lmarginal μ) h2]
  refine lintegral_congr_ae ((ae_mem_box _ _).mono fun z hz ↦ ?_)
  change ENNReal.ofReal (Real.exp (-chartPot C z)) * (∫⋯∫⁻_F, h ∂μ) (put C x z) =
    φ ((C ⟨c, hc⟩).χ fun k ↦ z ⟨⟨c, hc⟩, k⟩) * ENNReal.ofReal (Real.exp (-pot C F w x z))
  rw [h3 z hz]
  have h4 : 0 < ((∫⋯∫⁻_F, w ∂μ) (put C x z)).toReal := ENNReal.toReal_pos (h0 z hz) (h1 z hz)
  have h5 : ENNReal.ofReal (Real.exp (-pot C F w x z)) =
      ENNReal.ofReal (Real.exp (-chartPot C z)) * (∫⋯∫⁻_F, w ∂μ) (put C x z) := by
    have h6 : -pot C F w x z =
        -chartPot C z + Real.log ((∫⋯∫⁻_F, w ∂μ) (put C x z)).toReal := by
      unfold pot
      ring
    rw [h6, Real.exp_add, Real.exp_log h4, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (h1 z hz)]
  rw [h5]
  ring

/-- **THE FAR FIELD IS FORGOTTEN IN ONE BALL IF THE EFFECTIVE POTENTIALS SATISFY AN INEQUALITY
BETWEEN FOUR VALUES.** Two weights and two fields outside give two potentials on the same box. If
`pot z₁ + pot' z₁' ≤ pot z + pot' z' + d` for the points between `z` and `z'` for parts that are one
at the coordinates of `c`, the means of a function of the value at `c`, on the fields that are
clean on the ball, differ by at most `exp d - 1`. -/
theorem ballMean_div_le (C : ∀ j : Y, CellChart (μ j) (K j) (κ j))
    (hK : ∀ j, MeasurableSet (K j)) (hYF : Disjoint Y F) (hcl : ∀ j, MeasurableSet (cl j))
    {B : Finset δ} {c : δ} (hc : c ∈ Y) (hw : Measurable w) (hw' : Measurable w')
    (hB : ∀ y : ∀ i, X i, (∀ i, i ∉ Y → i ∉ F → y i = x i) →
      (y ∈ allClean cl B ↔ ∀ j : Y, y j ∈ K j))
    (hB' : ∀ y : ∀ i, X i, (∀ i, i ∉ Y → i ∉ F → y i = x' i) →
      (y ∈ allClean cl B ↔ ∀ j : Y, y j ∈ K j))
    (h0 : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w ∂μ) (put C x z) ≠ 0)
    (h1 : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w ∂μ) (put C x z) ≠ ∞)
    (h0' : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w' ∂μ) (put C x' z) ≠ 0)
    (h1' : ∀ z ∈ box (lower C) (upper C), (∫⋯∫⁻_F, w' ∂μ) (put C x' z) ≠ ∞)
    (hV : ContinuousOn (pot C F w x) (box (lower C) (upper C)))
    (hV' : ContinuousOn (pot C F w' x') (box (lower C) (upper C))) {η : Coord Y κ → ℝ}
    (hη : ∀ q, η q ∈ Set.Icc (0 : ℝ) 1) (hηc : ∀ k, η ⟨⟨c, hc⟩, k⟩ = 1) {d : ℝ} (hd : 0 ≤ d)
    (H : ∀ z ∈ box (lower C) (upper C), ∀ z' ∈ box (lower C) (upper C),
      pot C F w x (mix η z z') + pot C F w' x' (mix η z' z) ≤
        pot C F w x z + pot C F w' x' z' + d) {φ : X c → ℝ≥0∞} (hφ : Measurable φ)
    (hφ1 : ∀ u, φ u ≤ 1) :
    ballMean μ cl (Y ∪ F) B c w φ x / ballMean μ cl (Y ∪ F) B c w (fun _ ↦ 1) x ≤
      ballMean μ cl (Y ∪ F) B c w' φ x' / ballMean μ cl (Y ∪ F) B c w' (fun _ ↦ 1) x' +
        ENNReal.ofReal (Real.exp d - 1) := by
  classical
  rw [ballMean_eq_charts C hK hYF hcl hc hw hB h0 h1 hφ,
    ballMean_eq_charts C hK hYF hcl hc hw hB h0 h1 (φ := fun _ ↦ 1) measurable_const,
    ballMean_eq_charts C hK hYF hcl hc hw' hB' h0' h1' hφ,
    ballMean_eq_charts C hK hYF hcl hc hw' hB' h0' h1' (φ := fun _ ↦ 1) measurable_const]
  simp only [one_mul]
  have hm : Measurable fun z : Coord Y κ → ℝ ↦ φ ((C ⟨c, hc⟩).χ fun k ↦ z ⟨⟨c, hc⟩, k⟩) := by
    have h2 : Measurable fun (z : Coord Y κ → ℝ) (k : κ c) ↦ z ⟨⟨c, hc⟩, k⟩ := by
      refine Measurable.of_eval fun k ↦ ?_
      exact measurable_pi_apply _
    exact hφ.comp ((C ⟨c, hc⟩).measurable_χ.comp h2)
  refine mean_le_add (S := Finset.univ.filter fun q : Coord Y κ ↦ q.1 = ⟨c, hc⟩) (lower_lt C) hη
    (fun q hq ↦ ?_) hV hV' hd H hm (fun z ↦ hφ1 _) fun z z' hzz ↦ ?_
  · obtain ⟨j, k⟩ := q
    have h2 : j = ⟨c, hc⟩ := (Finset.mem_filter.1 hq).2
    subst h2
    exact hηc k
  · have h2 : (fun k ↦ z ⟨⟨c, hc⟩, k⟩) = fun k ↦ z' ⟨⟨c, hc⟩, k⟩ := funext fun k ↦
      hzz _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    change φ ((C ⟨c, hc⟩).χ fun k ↦ z ⟨⟨c, hc⟩, k⟩) = φ ((C ⟨c, hc⟩).χ fun k ↦ z' ⟨⟨c, hc⟩, k⟩)
    rw [h2]

end Ball

/-! ## 4. The second input of the exchange -/

section Input

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {μ : ∀ i, Measure (X i)}
  [∀ i, IsProbabilityMeasure (μ i)] {cl : δ → Set (∀ i, X i)} {w w' : (∀ i, X i) → ℝ≥0∞}

/-- The clean set of the cell `j`, as a set of values at `j`, with the others as in `x`. -/
def cleanAt (cl : δ → Set (∀ i, X i)) (x : ∀ i, X i) (j : δ) : Set (X j) :=
  {u | update x j u ∈ cl j}

omit [Fintype δ] [PseudoMetricSpace δ] in
theorem measurableSet_cleanAt (hcl : ∀ j, MeasurableSet (cl j)) (x : ∀ i, X i) (j : δ) :
    MeasurableSet (cleanAt cl x j) :=
  (measurable_update x) (hcl j)

omit [DecidableEq δ] [∀ i, MeasurableSpace (X i)] in
/-- The cells of the coarser levels that the clean set of a cell of the ball reads are next to the
centre of the ball. -/
theorem mem_low_of_reads (hC : C.Sits) {c j y : δ} (hj : j ∈ C.ball c) (hy : y ∈ C.reads j) :
    y = j ∨ y ∈ C.low c := by
  rcases mem_reads.1 hy with h | ⟨h1, h2⟩
  · exact Or.inl h
  · obtain ⟨h3, h4⟩ := mem_ball.1 hj
    rw [h3] at h1 h2
    refine Or.inr (mem_low.2 ⟨h1, ?_⟩)
    have h5 := (hC.facts (C.lev c)).2.2.2.1
    linarith [dist_triangle y j c]

omit [∀ i, MeasurableSpace (X i)] in
/-- Whether a field is clean on a ball, with the cells `Q` of the ball known and clean. -/
theorem allClean_ball_iff (hC : C.Sits) (hread : ∀ j, ReadOff (C.reads j) (cl j)) {c : δ}
    {Q : Finset δ} {x x' y : ∀ i, X i}
    (hx : ∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i)
    (hy : ∀ i, i ∉ C.ball c \ Q → i ∉ C.fine c → y i = x' i) :
    y ∈ allClean cl (C.ball c) ↔ ∀ j : ↥(C.ball c \ Q), y j ∈ cleanAt cl x j := by
  have hlow : ∀ i ∈ C.low c, y i = x' i := fun i hi ↦ by
    have h1 := (mem_low.1 hi).1
    refine hy i (fun h ↦ ?_) fun h ↦ ?_
    · have h2 := (mem_ball.1 (Finset.mem_sdiff.1 h).1).1
      omega
    · have h2 := (mem_fine.1 h).1
      omega
  constructor
  · intro h j
    obtain ⟨hj, -⟩ := Finset.mem_sdiff.1 j.2
    change update x j (y j) ∈ cl j
    refine hread j y _ (fun i hi ↦ ?_) (h j hj)
    rcases mem_low_of_reads hC hj hi with h1 | h1
    · subst h1
      rw [update_self]
    · have h2 : i ≠ j := by
        rintro rfl
        have h3 := (mem_low.1 h1).1
        have h4 := (mem_ball.1 hj).1
        omega
      rw [update_of_ne h2, hlow i h1]
      exact (hx i (Finset.mem_union_right _ h1)).1.symm
  · intro h j hj
    by_cases hjQ : j ∈ Q
    · refine hread j x' y (fun i hi ↦ ?_) (hx j (Finset.mem_union_left _ hjQ)).2.2
      rcases mem_low_of_reads hC hj hi with h1 | h1
      · subst h1
        refine (hy i (fun h2 ↦ (Finset.mem_sdiff.1 h2).2 hjQ) fun h2 ↦ ?_).symm
        have h3 := (mem_fine.1 h2).1
        have h4 := (mem_ball.1 hj).1
        omega
      · exact (hlow i h1).symm
    · have h0 : update x j (y j) ∈ cl j := h ⟨j, Finset.mem_sdiff.2 ⟨hj, hjQ⟩⟩
      refine hread j _ y (fun i hi ↦ ?_) h0
      rcases mem_low_of_reads hC hj hi with h1 | h1
      · subst h1
        rw [update_self]
      · have h2 : i ≠ j := by
          rintro rfl
          have h3 := (mem_low.1 h1).1
          have h4 := (mem_ball.1 hj).1
          omega
        rw [update_of_ne h2, hlow i h1]
        exact (hx i (Finset.mem_union_right _ h1)).1

/-- THE FIRST INPUT AT ONE CELL: the ball of `c` is not clean with a chance of at most `q`, for
every outside whose cells of coarser levels next to `c` are clean. -/
def RareHere (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w : (∀ i, X i) → ℝ≥0∞) (c : δ) (q : ℝ≥0∞) : Prop :=
  ∀ x ∈ allClean cl (C.low c), (∫⋯∫⁻_(C.zone c), (allClean cl (C.ball c))ᶜ.indicator w ∂μ) x ≤
    q * (∫⋯∫⁻_(C.zone c), w ∂μ) x

/-- THE SECOND INPUT AT ONE CELL: the ball of `c` forgets the far field up to `p`. -/
def ForgetsHere (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w w' : (∀ i, X i) → ℝ≥0∞) (c : δ) (p : ℝ≥0∞) : Prop :=
  ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x x' : ∀ i, X i,
    (∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i) →
      ∀ φ : X c → ℝ≥0∞, Measurable φ → (∀ u, φ u ≤ 1) →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≠ 0 →
        ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' ≠ 0 →
          ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w φ x /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w (fun _ ↦ 1) x ≤
            ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' φ x' /
              ballMean μ cl (C.ball c \ Q ∪ C.fine c) (C.ball c) c w' (fun _ ↦ 1) x' + p

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The two inputs with a number for each level are the inputs at the free cells. -/
theorem rareAt_iff {q : ℕ → ℝ≥0∞} :
    RareAt C μ cl w q ↔ ∀ c, C.Free c → RareHere C μ cl w c (q (C.lev c)) := Iff.rfl

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem forgetsAt_iff {p : ℕ → ℝ≥0∞} :
    ForgetsAt C μ cl w w' p ↔ ∀ c, C.Free c → ForgetsHere C μ cl w w' c (p (C.lev c)) := Iff.rfl

/-- THE INEQUALITY BETWEEN FOUR VALUES FOR THE BALL OF ONE CELL `c`. For some cells `Q` of the
ball known, and two fields outside that agree and are clean at the known cells and at the coarser
levels: the clean sets of the other cells of the ball have charts, and there are parts of the
coordinates, one at those of `c`, for which the two effective potentials satisfy the inequality
between four values with a number `d` with `exp d - 1` at most `p`. -/
def FourValuesHere (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (w w' : (∀ i, X i) → ℝ≥0∞) (κ : δ → Type*) [∀ i, Fintype (κ i)] (c : δ) (p : ℝ≥0∞) : Prop :=
  ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x x' : ∀ i, X i,
    (∀ i ∈ Q ∪ C.low c, x i = x' i ∧ x ∈ cl i ∧ x' ∈ cl i) →
      ∃ (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j))
        (η : Coord (C.ball c \ Q) κ → ℝ) (d : ℝ), (∀ q, η q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ q, (q.1 : δ) = c → η q = 1) ∧ 0 ≤ d ∧ ENNReal.ofReal (Real.exp d - 1) ≤ p ∧
        (∀ z ∈ box (lower Ch) (upper Ch), (∫⋯∫⁻_(C.fine c), w ∂μ) (put Ch x z) ≠ 0 ∧
          (∫⋯∫⁻_(C.fine c), w' ∂μ) (put Ch x' z) ≠ 0) ∧
        ContinuousOn (pot Ch (C.fine c) w x) (box (lower Ch) (upper Ch)) ∧
        ContinuousOn (pot Ch (C.fine c) w' x') (box (lower Ch) (upper Ch)) ∧
        ∀ z ∈ box (lower Ch) (upper Ch), ∀ z' ∈ box (lower Ch) (upper Ch),
          pot Ch (C.fine c) w x (mix η z z') + pot Ch (C.fine c) w' x' (mix η z' z) ≤
            pot Ch (C.fine c) w x z + pot Ch (C.fine c) w' x' z' + d

omit [Fintype δ] [PseudoMetricSpace δ] in
/-- A bounded weight integrated over some cells is finite. -/
theorem lmarginal_ne_top_of_weight (hw : Weight w) (F : Finset δ) (y : ∀ i, X i) :
    (∫⋯∫⁻_F, w ∂μ) y ≠ ∞ := by
  obtain ⟨B, hB, h⟩ := hw.bounded
  refine ne_top_of_le_ne_top hB ((lmarginal_mono_on μ (g := fun _ ↦ B) fun z _ ↦ h z).trans ?_)
  rw [lmarginal_const_prob]

/-- **THE SECOND INPUT AT ONE CELL FROM THE INEQUALITY BETWEEN FOUR VALUES.** -/
theorem forgetsHere_of_fourValues (hC : C.Sits) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    {κ : δ → Type*} [∀ i, Fintype (κ i)] {c : δ} {p : ℝ≥0∞}
    (h : FourValuesHere C μ cl w w' κ c p) : ForgetsHere C μ cl w w' c p := by
  intro Q hQ hcQ x x' hx φ hφ hφ1 _ _
  obtain ⟨Ch, η, d, hη, hηc, hd, hp, h0, hV, hV', H⟩ := h Q hQ hcQ x x' hx
  have hcY : c ∈ C.ball c \ Q := by
    refine Finset.mem_sdiff.2 ⟨mem_ball.2 ⟨rfl, ?_⟩, hcQ⟩
    have h1 := hC.facts (C.lev c)
    rw [dist_self]
    linarith [h1.1, h1.2.2.1]
  have hYF : Disjoint (C.ball c \ Q) (C.fine c) := Finset.disjoint_left.2 fun i hi hi' ↦ by
    have h1 := (mem_ball.1 (Finset.mem_sdiff.1 hi).1).1
    have h2 := (mem_fine.1 hi').1
    omega
  have hxx : ∀ i ∈ Q ∪ C.low c, x i = x i ∧ x ∈ cl i ∧ x ∈ cl i := fun i hi ↦
    ⟨rfl, (hx i hi).2.1, (hx i hi).2.1⟩
  exact (ballMean_div_le Ch (fun j ↦ measurableSet_cleanAt hcl x j) hYF hcl hcY hw.measurable
    hw'.measurable (fun y hy ↦ allClean_ball_iff hC hread hxx hy)
    (fun y hy ↦ allClean_ball_iff hC hread hx hy) (fun z hz ↦ (h0 z hz).1)
    (fun z _ ↦ lmarginal_ne_top_of_weight hw _ _) (fun z hz ↦ (h0 z hz).2)
    (fun z _ ↦ lmarginal_ne_top_of_weight hw' _ _) hV hV' hη (fun k ↦ hηc _ rfl) hd H hφ
    hφ1).trans (add_le_add le_rfl hp)

/-- **THE SECOND INPUT OF THE EXCHANGE FROM THE INEQUALITY BETWEEN FOUR VALUES** for the balls of
all free cells, with a number for each level. -/
theorem forgetsAt_of_fourValues (hC : C.Sits) (hcl : ∀ j, MeasurableSet (cl j))
    (hread : ∀ j, ReadOff (C.reads j) (cl j)) (hw : Weight w) (hw' : Weight w')
    {p : ℕ → ℝ≥0∞} {κ : δ → Type*} [∀ i, Fintype (κ i)]
    (h : ∀ c, C.Free c → FourValuesHere C μ cl w w' κ c (p (C.lev c))) :
    ForgetsAt C μ cl w w' p := forgetsAt_iff.2 fun c hc ↦
  forgetsHere_of_fourValues hC hcl hread hw hw' (h c hc)

end Input

end

end Aperanton.CleanBallInCharts4D
