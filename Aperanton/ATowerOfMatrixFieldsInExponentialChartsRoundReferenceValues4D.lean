/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheEffectiveWeightOfATowerSplitsAcrossACleanLayerFromTwoPropertiesInOneBall4D
import Aperanton.ExponentialChartsOfCellsWithValuesInACompactMatrixGroup4D
/-!
# A tower of matrix fields in exponential charts round reference values

Namespace `Aperanton.TowerInExponentialCharts4D`.

## What it binds

The tower of `T` block steps with random frames over Wilson's weight of root 3094, with values in a
closed subgroup `H` of the unitary matrices. `Reference` are values of the group for every seat of
every cell that are read off the cells of the coarser steps, for instance those of the least field
over the coarser one. `cellBox` is the box of a cell round its reference values, with the half side
`ρ j` at the step `j`; `cleanCells` are the fields whose value at a cell lies in its box. The frames
of a site have a weight `turnDensity u` for the turns of the site, in the place of a fixed gauge.
`LawInBalls` are the two properties of the law over ONE coarsest field in one ball, in these charts:
a ball is rarely rough, and it is a bowl.

## What it proves

1. THE CHARTS (`cellChart`, `cleanChart`): the measure of every cell on its box round the reference
   values is the image of the measure with an explicit density on a box of real coordinates, `m` for
   every seat of a site and `m` for a link, `m` the dimension of the group; the potential is
   continuous.
2. THE CLEAN SETS (`measurableSet_cleanCells`, `readOff_cleanCells`, `cleanAt_cleanCells`) are
   measurable, read the coarser cells next to the cell alone, and are the boxes when the other cells
   are fixed.
3. WEIGHTS FOR THE TURNS (`turnLog_weight`): every continuous positive function of the frames of a
   site gives one, with a continuous potential.
4. THE EFFECTIVE WEIGHT SPLITS (`effWeight_exchange_in_charts`): the mixed difference of its
   logarithm falls exponentially with the distance of the two changes, from the two properties of
   the laws over single coarsest fields, uniformly in the number of steps.

## The use

What stays to be shown for a given sequence of couplings is explicit: a bound for the chance of a
rough ball, a constant of the logarithm of the weight, and a gap of the second derivatives of one
effective potential under the least field, all in one ball of one step.

## The proof

The charts are products of the exponential charts of the group (root 3089), with the weight for the
turns in the potential. Root 3094 then gives the statement.

## The row

Root 3094 asks for some measures, clean sets and charts. Here they are given, for all groups of
matrices.

## The constants at the values the hypotheses force

The boxes have to lie in the ball of the exponential chart, `m ρ ^ 2 < r ^ 2`. The error of the bowl
and the constant `Λ` times `4 ρ` and the loss of the finer levels have to be below the cube of the
number `θ` of the step (`BallNumbers`).

## The controls

The set `J` of the cells that can be clean may leave out the cells where the coarsest field is
rough: there no field is clean and nothing is asked. The forged claim gives the boxes the side `ρ`.

## The names it supplies

`CellCoord`; `fintypeCellCoord`; `decEqCellCoord`; `cellBox`; `turnDensity`; `cellChart`;
`cellChart_side`; `continuousOn_cellChart_v`; `turnLog`; `turnLog_weight`; `Reference`;
`cleanCells`; `measurableSet_cleanCells`; `readOff_cleanCells`; `cleanAt_cleanCells`;
`cleanChart`; `ballCharts`; `LawInBalls`; `bowls_of_laws`; `effWeight_exchange_in_charts`.

## The domain of the statements

Every closed subgroup of the unitary matrices with a continuous class function `s` that has short
paths; for SU(2) with the real trace root 3086 supplies them. Every torus of four dimensions, every
number of steps. The two properties of the laws in one ball are hypotheses.
-/

set_option autoImplicit false

namespace Aperanton.TowerInExponentialCharts4D

open MeasureTheory
open scoped ENNReal NNReal
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.LieExpHaarJacobian4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (Weight ReadOff)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells (mem_ball mem_reads)
open Aperanton.FourFunctionsOfInterpolatedPoints4D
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

noncomputable section

/-! ## 1. The charts of the cells of a tower -/

section CellCharts

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}

/-- The coordinates of a cell: `m` for every seat of the cell of a site, `m` for a link. -/
def CellCoord (m : ℕ) : SiteCell N L T → Type
  | ⟨_, _, Sum.inl _⟩ => (_ : Seat) × Fin m
  | ⟨_, _, Sum.inr _⟩ => Fin m

instance fintypeCellCoord (m : ℕ) : ∀ c : SiteCell N L T, Fintype (CellCoord m c)
  | ⟨_, _, Sum.inl _⟩ => inferInstanceAs (Fintype ((_ : Seat) × Fin m))
  | ⟨_, _, Sum.inr _⟩ => inferInstanceAs (Fintype (Fin m))

instance decEqCellCoord (m : ℕ) : ∀ c : SiteCell N L T, DecidableEq (CellCoord m c)
  | ⟨_, _, Sum.inl _⟩ => inferInstanceAs (DecidableEq ((_ : Seat) × Fin m))
  | ⟨_, _, Sum.inr _⟩ => inferInstanceAs (DecidableEq (Fin m))

variable (hc) in
/-- The box of a cell round the reference values `p`: for a site the values with every seat in the
box round its reference, for a link one element on all seats in the box round the middle one. The
half side depends on the step. -/
def cellBox (ρ : ℕ → ℝ) : SiteCell N L T → (Seat → H) → Set (Seat → H)
  | ⟨j, _, Sum.inl _⟩, p => Set.univ.pi fun o ↦ expBoxAt H hc (ρ j) (p o)
  | ⟨j, _, Sum.inr _⟩, p => (fun (u : H) (_ : Seat) ↦ u) '' expBoxAt H hc (ρ j) (p fun _ ↦ 1)

/-- The weights for the turns of the sites with the logarithms `-u`. -/
def turnDensity (u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ) (j : ℕ)
    (z : Site4D (side N L (j + 1))) (t : Seat → H) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-u j z t))

variable [CompactSpace H] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ}

/-- **THE EXPONENTIAL CHART OF A CELL OF A TOWER** round the reference values `p`. For a site it is
the product of the charts of the seats, with the weight for the turns of the site in the potential;
for a link the chart of the group, with the element on all seats. -/
def cellChart (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z)) :
    ∀ (c : SiteCell N L T) (p : Seat → H),
      CellChart (cellLaw (turnDensity u) c) (cellBox hc ρ c p) (CellCoord (lieDimSubgroup H hc) c)
  | ⟨j, _, Sum.inl z⟩, p =>
    density (product fun o : Seat ↦ expChartAt (hρ j) (p o)) (hu j z).measurable
  | ⟨j, _, Sum.inr _⟩, p =>
    copy (image (expChartAt (hρ j) (p fun _ ↦ 1)) (measurableEmbedding_const (O := Seat)))
      (withDensity_one (μ := linkHaar H)).symm rfl

theorem cellChart_side (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (c : SiteCell N L T) (p : Seat → H) (k : CellCoord (lieDimSubgroup H hc) c) :
    (cellChart hρ hu c p).b k - (cellChart hρ hu c p).a k = 2 * ρ c.step := by
  obtain ⟨j, h, z | e⟩ := c
  · change ρ j - -ρ j = 2 * ρ j
    ring
  · change ρ j - -ρ j = 2 * ρ j
    ring

theorem continuousOn_cellChart_v (hρ : ∀ j, SmallSide H hc (ρ j))
    (hu : ∀ j z, Continuous (u j z)) (c : SiteCell N L T) (p : Seat → H) :
    ContinuousOn (cellChart hρ hu c p).v
      (box (cellChart hρ hu c p).a (cellChart hρ hu c p).b) := by
  obtain ⟨j, h, z | e⟩ := c
  · have h1 : Continuous fun (w : (_ : Seat) × Fin (lieDimSubgroup H hc) → ℝ) (o : Seat) ↦
        expAt H hc (fun k ↦ w ⟨o, k⟩) * p o := by
      refine continuous_pi fun o ↦ ((continuous_expAt H hc).comp (continuous_pi fun k ↦ ?_)).mul
        continuous_const
      exact continuous_apply (⟨o, k⟩ : (_ : Seat) × Fin (lieDimSubgroup H hc))
    have h2 : ContinuousOn (fun w : (_ : Seat) × Fin (lieDimSubgroup H hc) → ℝ ↦
        ∑ o : Seat, -Real.log (expDensity H hc fun k ↦ w ⟨o, k⟩))
          (box (fun _ ↦ -ρ j) fun _ ↦ ρ j) := by
      refine continuousOn_finsetSum _ fun o _ ↦ ?_
      have h3 : Continuous fun (w : (_ : Seat) × Fin (lieDimSubgroup H hc) → ℝ)
          (k : Fin (lieDimSubgroup H hc)) ↦ w ⟨o, k⟩ := continuous_pi fun k ↦
        continuous_apply (⟨o, k⟩ : (_ : Seat) × Fin (lieDimSubgroup H hc))
      exact (continuousOn_expChart_v (hρ j)).comp h3.continuousOn fun w hw k ↦ hw ⟨o, k⟩
    exact h2.add ((hu j z).comp h1).continuousOn
  · exact continuousOn_expChart_v (hρ j)

/-- The logarithm, with the sign of a potential, of the weight that a positive function `f` of the
seats gives for the turns of a site. -/
def turnLog (f : (Seat → H) → ℝ) (t : Seat → H) : ℝ :=
  -Real.log (f t / ∫ g, f (fun o ↦ g * t o) ∂probHaar H)

/-- Every continuous positive function of the seats gives a continuous potential of a weight for the
turns of a site. -/
theorem turnLog_weight {f : (Seat → H) → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 < f t) :
    Continuous (turnLog f) ∧ TurnWeight fun t ↦ ENNReal.ofReal (Real.exp (-turnLog f t)) := by
  have h1 : Continuous fun q : (Seat → H) × H ↦ f fun o ↦ q.2 * q.1 o :=
    hf.comp (continuous_pi fun o ↦
      continuous_snd.mul ((continuous_apply o).comp continuous_fst))
  have hI : Continuous fun t : Seat → H ↦ ∫ g, f (fun o ↦ g * t o) ∂probHaar H :=
    continuous_integral_cont (f := fun (t : Seat → H) (g : H) ↦ f fun o ↦ g * t o) h1
  have hp : ∀ t : Seat → H, 0 < ∫ g, f (fun o ↦ g * t o) ∂probHaar H := fun t ↦
    integral_pos_cont (h1.comp (continuous_const.prodMk continuous_id)) fun g ↦ h0 _
  refine ⟨((hf.div hI fun t ↦ (hp t).ne').log fun t ↦ (div_pos (h0 t) (hp t)).ne').neg, ?_⟩
  have h2 : (fun t : Seat → H ↦ ENNReal.ofReal (Real.exp (-turnLog f t))) = turnQuotient f :=
    funext fun t ↦ by
      unfold turnLog turnQuotient
      rw [neg_neg, Real.exp_log (div_pos (h0 t) (hp t))]
  rw [h2]
  exact turnWeight_quotient hf h0

end CellCharts

/-! ## 2. Clean sets round reference values -/

section Clean

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)}
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}
  [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {C : Cells (SiteCell N L T)} {ρ : ℕ → ℝ}
  {J : Set (SiteCell N L T)} {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}

/-- REFERENCE VALUES: an element of the group for every seat of every cell, read off the cells of
the steps before it that the clean set of the cell may read; for a tower, the values of the least
field over the coarser one. -/
structure Reference (C : Cells (SiteCell N L T))
    (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H) : Prop where
  meas : ∀ c o, Measurable fun x ↦ p c x o
  read : ∀ c, ∀ x x' : SiteCell N L T → Seat → H,
    (∀ i ∈ C.reads c, i ≠ c → x i = x' i) → p c x = p c x'

variable (hc) in
/-- THE CLEAN SETS: a field is clean at a cell of the set `J` if its value there lies in the box of
the cell round the reference values; at the other cells no field is clean. -/
def cleanCells (ρ : ℕ → ℝ) (J : Set (SiteCell N L T))
    (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H) (c : SiteCell N L T) :
    Set (SiteCell N L T → Seat → H) := {x | c ∈ J ∧ x c ∈ cellBox hc ρ c (p c x)}

theorem measurableSet_cleanCells [CompactSpace H] (hp : Reference C p) (c : SiteCell N L T) :
    MeasurableSet (cleanCells hc ρ J p c) := by
  by_cases hcJ : c ∈ J
  · have h1 : cleanCells hc ρ J p c = {x | x c ∈ cellBox hc ρ c (p c x)} := by
      ext x
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcJ, h⟩⟩
    have h0 : Measurable fun x : SiteCell N L T → Seat → H ↦ x c := measurable_pi_apply c
    have h2 : ∀ o : Seat, Measurable fun x : SiteCell N L T → Seat → H ↦ x c o := fun o ↦
      (measurable_pi_apply o).comp h0
    rw [h1]
    obtain ⟨j, h, z | e⟩ := c
    · have h3 : {x : SiteCell N L T → Seat → H | x ⟨j, h, Sum.inl z⟩ ∈
          cellBox hc ρ ⟨j, h, Sum.inl z⟩ (p ⟨j, h, Sum.inl z⟩ x)} =
          ⋂ o : Seat, {x | x ⟨j, h, Sum.inl z⟩ o ∈
            expBoxAt H hc (ρ j) (p ⟨j, h, Sum.inl z⟩ x o)} := by
        ext x
        rw [Set.mem_iInter]
        exact ⟨fun hx o ↦ hx o (Set.mem_univ o), fun hx o _ ↦ hx o⟩
      rw [h3]
      exact MeasurableSet.iInter fun o ↦ measurableSet_mem_expBoxAt (h2 o) (hp.meas _ o)
    · have h3 : {x : SiteCell N L T → Seat → H | x ⟨j, h, Sum.inr e⟩ ∈
          cellBox hc ρ ⟨j, h, Sum.inr e⟩ (p ⟨j, h, Sum.inr e⟩ x)} =
          (fun x : SiteCell N L T → Seat → H ↦ x ⟨j, h, Sum.inr e⟩) ⁻¹'
            Set.range (fun (w : H) (_ : Seat) ↦ w) ∩
              {x | x ⟨j, h, Sum.inr e⟩ (fun _ ↦ 1) ∈
                expBoxAt H hc (ρ j) (p ⟨j, h, Sum.inr e⟩ x fun _ ↦ 1)} := by
        ext x
        constructor
        · rintro ⟨w, hw, hx⟩
          refine ⟨⟨w, hx⟩, ?_⟩
          change x ⟨j, h, Sum.inr e⟩ (fun _ ↦ 1) ∈
            expBoxAt H hc (ρ j) (p ⟨j, h, Sum.inr e⟩ x fun _ ↦ 1)
          rw [← hx]
          exact hw
        · rintro ⟨⟨w, hw⟩, hx⟩
          have hw' : (fun _ : Seat ↦ w) = x ⟨j, h, Sum.inr e⟩ := hw
          refine ⟨w, ?_, hw'⟩
          have h4 : x ⟨j, h, Sum.inr e⟩ (fun _ ↦ 1) = w := (congrFun hw' fun _ ↦ 1).symm
          rw [← h4]
          exact hx
      rw [h3]
      exact (h0 (measurableEmbedding_const (O := Seat)).measurableSet_range).inter
        (measurableSet_mem_expBoxAt (h2 _) (hp.meas _ _))
  · have h1 : cleanCells hc ρ J p c = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hcJ hx.1
    rw [h1]
    exact MeasurableSet.empty

theorem readOff_cleanCells (hp : Reference C p) (c : SiteCell N L T) :
    ReadOff (X := fun _ : SiteCell N L T ↦ Seat → H) (C.reads c) (cleanCells hc ρ J p c) := by
  intro x x' h hx
  have h1 : x c = x' c := h c (mem_reads.2 (Or.inl rfl))
  have h2 : p c x = p c x' := hp.read c x x' fun i hi _ ↦ h i hi
  refine ⟨hx.1, ?_⟩
  rw [← h1, ← h2]
  exact hx.2

/-- The clean set of a cell, with the values at the other cells fixed, is its box round the
reference values. -/
theorem cleanAt_cleanCells (hp : Reference C p) {c : SiteCell N L T} (hcJ : c ∈ J)
    (x : SiteCell N L T → Seat → H) :
    cleanAt (X := fun _ : SiteCell N L T ↦ Seat → H) (cleanCells hc ρ J p) x c =
      cellBox hc ρ c (p c x) := by
  have h1 : ∀ w : Seat → H, p c (Function.update x c w) = p c x := fun w ↦
    hp.read c _ x fun i _ hi ↦ Function.update_of_ne hi w x
  ext w
  change (c ∈ J ∧ Function.update x c w c ∈ cellBox hc ρ c (p c (Function.update x c w))) ↔ _
  rw [Function.update_self, h1]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcJ, h⟩⟩

/-- The exponential chart of a cell on its clean set. -/
def cleanChart [CompactSpace H] {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ}
    (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z)) (hp : Reference C p)
    {c : SiteCell N L T} (hcJ : c ∈ J) (x : SiteCell N L T → Seat → H) :
    CellChart (cellLaw (turnDensity u) c)
      (cleanAt (X := fun _ : SiteCell N L T ↦ Seat → H) (cleanCells hc ρ J p) x c)
      (CellCoord (lieDimSubgroup H hc) c) :=
  copy (cellChart hρ hu c (p c x)) rfl (cleanAt_cleanCells hp hcJ x).symm

end Clean

/-! ## 3. The effective weight splits, from two properties of one law in one ball, in charts -/

section Exchange

variable {d : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ)} [CompactSpace H]
  {hc : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ))} {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}
  [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] {ρ : ℕ → ℝ}
  {u : (j : ℕ) → Site4D (side N L (j + 1)) → (Seat → H) → ℝ} {C : Cells (SiteCell N L T)}
  {J : Set (SiteCell N L T)} {p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H}

/-- The charts of the cells of a ball that are not known, for a field `x` outside. -/
def ballCharts (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) {c : SiteCell N L T} (hJ : ∀ j ∈ C.ball c, j ∈ J)
    (Q : Finset (SiteCell N L T)) (x : SiteCell N L T → Seat → H) (j : ↥(C.ball c \ Q)) :
    CellChart (cellLaw (turnDensity u) (j : SiteCell N L T))
      (cleanAt (X := fun _ : SiteCell N L T ↦ Seat → H) (cleanCells hc ρ J p) x j)
      (CellCoord (lieDimSubgroup H hc) (j : SiteCell N L T)) :=
  cleanChart hρ hu hp (hJ j (Finset.mem_sdiff.1 j.2).1) x

/-- **THE TWO PROPERTIES OF THE LAW OVER ONE COARSEST FIELD `W` IN ONE BALL, IN EXPONENTIAL
CHARTS** round the reference values `p`, at every good cell `c`.
* A ball is rarely rough: over every outside that is clean at the coarser cells next to the ball,
  the chance that a cell of the ball is not in its box is at most `q`.
* A ball is a bowl: whatever cells of the ball are known, the logarithm of the weight has the
  constant `Λ` in the charts, and the effective potential, that is, the potential of the charts less
  the logarithm of the weight integrated over the finer cells, has a twisted gap between the
  coordinates of `c` and those of the cells beyond the distance `t`. -/
structure LawInBalls (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hp : Reference C p) (hJ : ∀ c, Good C c → ∀ j ∈ C.ball c, j ∈ J) (s : H → ℝ) (β : ℝ)
    (m a : ℕ → ℝ) (W : Link4D (side N L 0) → H) (t Λ e : ℕ → ℝ) (q : ℕ → ℝ≥0∞) : Prop where
  rare : ∀ y, Good C y → RareHere (X := fun _ : SiteCell N L T ↦ Seat → H) C
    (cellLaw (turnDensity u)) (cleanCells hc ρ J p) (siteWeight s β m a W) y (q (C.lev y))
  lip : ∀ c (h : Good C c), ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : SiteCell N L T → Seat → H,
    (∀ i ∈ Q ∪ C.low c, x ∈ cleanCells hc ρ J p i) →
      LogLipschitz (X := fun _ : SiteCell N L T ↦ Seat → H) (ballCharts hρ hu hp (hJ c h) Q x)
        (logFactor s β m a W) (Λ (C.lev c))
  gap : ∀ c (h : Good C c), ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : SiteCell N L T → Seat → H,
    (∀ i ∈ Q ∪ C.low c, x ∈ cleanCells hc ρ J p i) → Nonempty (TwistedGap
      (fun z ↦ chartPot (ballCharts hρ hu hp (hJ c h) Q x) z -
        finerLog (X := fun _ : SiteCell N L T ↦ Seat → H) (cellLaw (turnDensity u))
          (logFactor s β m a W) (C.fine c) (put (ballCharts hρ hu hp (hJ c h) Q x) x z))
      (lower (ballCharts hρ hu hp (hJ c h) Q x)) (upper (ballCharts hρ hu hp (hJ c h) Q x))
      (coreOf C c Q (CellCoord (lieDimSubgroup H hc)))
      (rimOf C c Q (CellCoord (lieDimSubgroup H hc)) (t (C.lev c))) (e (C.lev c)))

/-- Two laws with these properties, in the same charts, have bowls in the sense of the induction
over the levels, with the side `2 ρ` of the boxes. -/
theorem bowls_of_laws {hρ : ∀ j, SmallSide H hc (ρ j)} {hu : ∀ j z, Continuous (u j z)}
    {hp : Reference C p} {hJ : ∀ c, Good C c → ∀ j ∈ C.ball c, j ∈ J} {s : H → ℝ} {β : ℝ}
    {m a : ℕ → ℝ} {W W' : Link4D (side N L 0) → H} {t Λ e : ℕ → ℝ} {q : ℕ → ℝ≥0∞}
    (hl : ∀ c, C.lev c = c.step) (h : LawInBalls hρ hu hp hJ s β m a W t Λ e q)
    (h' : LawInBalls hρ hu hp hJ s β m a W' t Λ e q) :
    Bowls (X := fun _ : SiteCell N L T ↦ Seat → H) C (cellLaw (turnDensity u))
      (cleanCells hc ρ J p) (logFactor s β m a W) (logFactor s β m a W')
      (CellCoord (lieDimSubgroup H hc)) t Λ (fun i ↦ 2 * ρ i) e := by
  intro c hg Q hQ hcQ x hx
  refine ⟨ballCharts hρ hu hp (hJ c hg) Q x, ⟨?_, ?_, h.lip c hg Q hQ hcQ x hx,
    h'.lip c hg Q hQ hcQ x hx, h.gap c hg Q hQ hcQ x hx⟩⟩
  · refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have h1 : Continuous fun (z : Coord (C.ball c \ Q) (CellCoord (lieDimSubgroup H hc)) → ℝ)
        (k : CellCoord (lieDimSubgroup H hc) (j : SiteCell N L T)) ↦ z ⟨j, k⟩ :=
      continuous_pi fun k ↦ continuous_apply _
    exact (continuousOn_cellChart_v hρ hu (j : SiteCell N L T) (p j x)).comp h1.continuousOn
      fun z hz k ↦ hz ⟨j, k⟩
  · rintro ⟨j, k⟩
    have h1 : C.lev j = C.lev c := (mem_ball.1 (Finset.mem_sdiff.1 j.2).1).1
    refine (cellChart_side hρ hu (j : SiteCell N L T) (p j x) k).le.trans (le_of_eq ?_)
    rw [← h1, hl]

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER, FOR MATRIX FIELDS,
FROM TWO PROPERTIES OF ONE LAW IN ONE BALL.** `T` block steps with random frames over Wilson's
weight, with values in a closed subgroup of the unitary matrices. The links and the frames of
every step have exponential coordinates round reference values that are read off the coarser
cells, in boxes with the half side `ρ`. Four coarsest fields agree off `A` and `B`, where they are
one field `V₀₀`. For every pair of coarsest fields that are `V₀₀` there and differ from each other
only next to `B` let there be common reference values for which the law over each of the two
fields has the two properties of `LawInBalls`. Then the mixed difference of the logarithm of the
effective weight falls exponentially with the distance of `A` and `B`, with a bound that does not
depend on the number of the steps. -/
theorem effWeight_exchange_in_charts {s : H → ℝ} (hs : Continuous s)
    (hs' : ∀ g w, s (g * w * g⁻¹) = s w) (β : ℝ) (m a : ℕ → ℝ)
    (hρ : ∀ j, SmallSide H hc (ρ j)) (hu : ∀ j z, Continuous (u j z))
    (hψ : ∀ j z, TurnWeight (turnDensity u j z)) {R : ℕ → ℕ} (hLR : SiteFits L R) (hT : 0 < T)
    (ha : 0 < a 0) {c₀ : ℝ} (hc₀ : 0 < c₀) (hpath : ShortPaths s c₀)
    {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty)
    {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → H}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {s₀ S₀ τ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {n : ℕ → ℕ} (hM : MiddleFits L R s₀ S₀ τ n)
    {p₀ q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0} {Λ e E : ℕ → ℝ} (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsCount L R i : ℝ≥0) * matesCount R S₀ 1 (i + 1) * θ (i + 1) ^ 2 ≤ θ i)
    (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3)
    (hN : BallNumbers (fun i ↦ (θ i : ℝ≥0∞)) p₀ (matesCount R S₀ 1) (innerCount L R S₀ τ) n Λ
      (fun i ↦ 2 * ρ i) e E)
    (hin : ∀ W W' : Link4D (side N L 0) → H, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∃ (J : Set (SiteCell N L T))
        (p : SiteCell N L T → (SiteCell N L T → Seat → H) → Seat → H)
        (hp : Reference (siteTower R A B s₀ S₀) p)
        (hJ : ∀ c, Good (siteTower R A B s₀ S₀) c →
          ∀ j ∈ (siteTower R A B s₀ S₀ : Cells (SiteCell N L T)).ball c, j ∈ J),
          LawInBalls hρ hu hp hJ s β m a W (fun i ↦ (τ : ℝ) * spacing L R i) Λ e q ∧
            LawInBalls hρ hu hp hJ s β m a W' (fun i ↦ (τ : ℝ) * spacing L R i) Λ e q) {n₀ : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n₀ + 1) * siteStride L R S₀ + siteMargin L R S₀ <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c₀ * A.card) * siteBound R S₀ θ A.card n₀ := by
  refine effWeight_exchange_of_bowls (κ := CellCoord (lieDimSubgroup H hc)) hs β m a hLR hT ha hc₀
    hpath hA h1 h1' h2 h2' hs₀ hS₀ hM hθ1 hθ hq hN (fun W W' hW hW' ↦ ?_) hAB
  obtain ⟨J, p, hp, hJ, hl, hl'⟩ := hin W W' hW hW'
  exact ⟨cellLaw (turnDensity u), cleanCells hc ρ J p, isProbabilityMeasure_cellLaw hψ,
    gives_cellLaw hs hs' β m a hψ, ⟨measurableSet_cleanCells hp, readOff_cleanCells hp, hl.rare,
      hl'.rare, bowls_of_laws (fun _ ↦ rfl) hl hl', bowls_of_laws (fun _ ↦ rfl) hl' hl⟩⟩

end Exchange

end

end Aperanton.TowerInExponentialCharts4D
