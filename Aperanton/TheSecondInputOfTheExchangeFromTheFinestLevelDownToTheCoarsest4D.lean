/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheWeightOfTheFinerCellsInTheMiddleOfABallForgetsTheFarField4D
import Aperanton.OneBallForgetsWhatIsBeyondItByATwistedSecondDerivative4D
/-!
# The second input of the exchange from the finest level down to the coarsest one

Namespace `Aperanton.SecondInputFromTheFinestLevelDown4D`.

## What it binds

The cells of many levels of root 2982 and two laws whose factors are exponentials and differ only
next to the set `B`. `TwistedGap U a b core rim e` says of a function `U` on a box that it is a
smooth part and a rest: the second derivatives of the smooth part have a gap with the weights
`cosh ((ρ i - ρ j) / 2)` of a profile `ρ` that falls from the coordinates `core` to the coordinates
`rim`, in the directions that vanish on the rim, and the rest has a table of mixed differences with
small rows. The ball of a cell is a BOWL (`Bowl`) in charts of its cells if its effective potential
has a twisted gap between the coordinates of the cell itself and those near the rim of the ball,
with a constant `Λ` for the logarithm of the weight in the charts. `Bowls` asks this at every GOOD
cell (`Good`): off `B`, and at the coarsest level also off `A`; it has numbers for each level.

## What it proves

1. THE INEQUALITY BETWEEN FOUR VALUES (`TwistedGap.four_values`) for a function with a twisted gap
   and a second function whose difference to it changes little while the rim is held.
2. FOR A BALL THAT IS A BOWL (`fourValuesHere_of_bowl`) the inequality between four values holds for
   its effective potentials under two outside fields, if both inputs of the exchange hold at the
   FINER levels.
3. THE SECOND INPUT AT ALL LEVELS (`forgetsHere_of_bowls`): if rough balls are rare at every outside
   and the balls are bowls, at all good cells, then the ball of every good cell forgets the far
   field.
4. THE EXCHANGE FROM RARE ROUGH BALLS AND BOWLS (`exchange_of_bowls`): the exchange across a clean
   layer through all levels, with the numbers of root 2982, where the second input is no hypothesis.

## The use

Of the two things that the exchange asks of a ball the second one compares two laws beyond the ball.
Here it is replaced by a property of ONE law in ONE ball: the convexity of its effective potential
in charts. For the tower of block steps this is the convexity of the classical energy of a step
under the least field, together with a small rest.

## The proof

Downward induction on the coarseness: the balls of the finest level have no finer cells. At a cell
`c` both inputs hold at the finer levels by induction; so the exchange on the finer cells around `c`
says that the two effective potentials differ by a function that changes by at most `4 Λ D E` while
the rim is held (root 3090). With the twisted gap of the first potential this is the inequality
between four values, and root 3085 gives the second input at `c`.

## The row

Root 3085 holds the second input from four values of two potentials, root 3084 four values from a
twisted gap, root 3090 the comparison of the two potentials from the inputs at finer levels.

## The constants at the values the hypotheses force

At each level `exp (e + 4 Λ D E) - 1 ≤ p ≤ θ ^ 3`: the error `e` of the gap, which falls
exponentially with the height of the profile, and the loss of the exchange on the finer cells times
the constant of the weight have to be below the cube of the number of the level.

## The controls

For one level only (no finer cells) `loss` is not used and (2) is the theorem of root 3084. The
forged claim leaves out both errors in the inequality between four values.

## The names it supplies

`TwistedGap`; `TwistedGap.four_values`; `Good`; `good_of_free`; `coreOf`; `rimOf`; `Bowl`;
`Bowls`; `continuousOn_finerLog`; `fourValuesHere_of_bowl`; `BallNumbers`; `forgetsHere_of_bowls`;
`exchange_of_bowls`.

## The domain of the statements

All cells of root 2982 with `Sits` and `r ≤ 21 S`, probability measures on the cells, factors that
are exponentials, measurable and linked, with a bounded product.
-/

set_option autoImplicit false

namespace Aperanton.SecondInputFromTheFinestLevelDown4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton.TwoLawsRevealedTogetherCellByCell4D
open Aperanton.RoughBallsCommonPartsAndWeightsThatSplit4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D.Cells
open Aperanton.ExchangeAcrossACleanLayerThroughAllLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D
open Aperanton.FourFunctionsOfInterpolatedPoints4D
open Aperanton.TwistedSecondDerivative4D
open Aperanton.CleanBallInCharts4D
open Aperanton.FinerCellsAroundABall4D
open Aperanton.FinerWeightInTheMiddleOfABall4D

noncomputable section

/-! ## 1. A gap of the twisted form, as one property of a function on a box -/

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A TWISTED GAP of a function `U` on a box, between the coordinates `core` and `rim`, with the
error `e`. The function is a smooth part `V` and a rest `G`. The profile `ρ` is at least `m` on the
core and at most `-m` on the rim; the second derivatives of `V`, with the weights
`cosh ((ρ i - ρ j) / 2)`, are at least `g` in the directions that vanish on the rim; the mixed
differences of `G` have a table `k` whose rows with the same weights are at most `g`. -/
structure TwistedGap (U : (ι → ℝ) → ℝ) (a b : ι → ℝ) (core rim : Finset ι) (e : ℝ) where
  /-- the profile -/
  ρ : ι → ℝ
  /-- the height of the profile -/
  m : ℝ
  /-- the gap -/
  g : ℝ
  /-- the bound of the second derivatives -/
  B : ℝ
  /-- the bound of the table -/
  B' : ℝ
  /-- the smooth part -/
  V : (ι → ℝ) → ℝ
  /-- the rest -/
  G : (ι → ℝ) → ℝ
  /-- the table of the rest -/
  k : ι → ι → ℝ
  pos : 0 < m
  core_le : ∀ i ∈ core, m ≤ ρ i
  rim_le : ∀ i ∈ rim, ρ i ≤ -m
  parts : ∀ z ∈ box a b, U z = V z + G z
  smooth : ∀ z ∈ box a b, ContDiffAt ℝ 2 V z
  gap : ∀ z ∈ box a b, ∀ w : ι → ℝ, (∀ i ∈ rim, w i = 0) → g * ∑ i, w i ^ 2 ≤
    ∑ i, ∑ j, hess V z i j * (Real.cosh ((ρ i - ρ j) / 2) * (w i * w j))
  hess_le : ∀ z ∈ box a b, ∑ i, ∑ j, |hess V z i j| *
    (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B
  table_nonneg : ∀ i j, 0 ≤ k i j
  table_symm : ∀ i j, k i j = k j i
  mixed : MixedLe G a b k
  rows : ∀ i, ∑ j, k i j * Real.cosh ((ρ i - ρ j) / 2) ≤ g
  table_le : ∑ i, ∑ j, k i j * (Real.exp |ρ i - ρ j| * ((b i - a i) * (b j - a j))) ≤ B'
  error_le : 2 * Real.exp (-m) * (B + B') ≤ e

/-- THE INEQUALITY BETWEEN FOUR VALUES from a twisted gap of `U`, for a second function `W` whose
difference to `U` changes by at most `τ` while the coordinates of the rim are held. -/
theorem TwistedGap.four_values {U W : (ι → ℝ) → ℝ} {a b : ι → ℝ} {core rim : Finset ι} {e τ : ℝ}
    (h : TwistedGap U a b core rim e)
    (hW : ∀ y ∈ box a b, ∀ y' ∈ box a b, (∀ i ∈ rim, y' i = y i) →
      W y' - U y' ≤ W y - U y + τ) {x y : ι → ℝ} (hx : x ∈ box a b) (hy : y ∈ box a b) :
    U (mix (cut core rim h.ρ) x y) + W (mix (cut core rim h.ρ) y x) ≤ U x + W y + (e + τ) := by
  have hc : ∀ i, cut core rim h.ρ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ cut_mem i
  have h1 := four_values_of_two (W := W) (τ := τ) h.pos h.core_le h.rim_le h.smooth h.gap
    h.hess_le h.table_nonneg h.table_symm h.mixed h.rows h.table_le (fun y hy y' hy' hr ↦ by
      rw [← h.parts y hy, ← h.parts y' hy']
      exact hW y hy y' hy' hr) hx hy
  have h2 := h.parts _ (mix_mem hc hx hy)
  have h3 := h.parts x hx
  have h4 := h.error_le
  linarith

end Gap

/-! ## 2. The ball of one cell as a bowl -/

section Bowls

variable {δ : Type*} [Fintype δ] [DecidableEq δ] [PseudoMetricSpace δ] {X : δ → Type*}
  [∀ i, MeasurableSpace (X i)] {C : Cells δ} {μ : ∀ i, Measure (X i)}
  {cl : δ → Set (∀ i, X i)} {c : δ} {A : Type*} [Fintype A] {ψ ψ' : A → (∀ i, X i) → ℝ}
  {rd : A → Finset δ} {κ : δ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {Q : Finset δ} {x x' : ∀ i, X i}

/-- THE CELLS WHERE THE TWO PROPERTIES ARE ASKED: off `B`, and at the coarsest level also off `A`,
because there nothing is known of the given field next to `A`. -/
def Good (C : Cells δ) (c : δ) : Prop := Off C c ∧ (C.lev c = 0 → C.wide 0 < C.tow c)

omit [Fintype δ] [DecidableEq δ] in
theorem good_of_free (hC : C.Sits) (hc : C.Free c) : Good C c := ⟨off_of_free hC hc.1, hc.2⟩

/-- The coordinates of the cell `c` itself. -/
def coreOf (C : Cells δ) (c : δ) (Q : Finset δ) (κ : δ → Type*) [∀ i, Fintype (κ i)] :
    Finset (Coord (C.ball c \ Q) κ) := Finset.univ.filter fun j ↦ (j.1 : δ) = c

/-- The coordinates of the cells of the ball beyond the distance `s` of `c`. -/
def rimOf (C : Cells δ) (c : δ) (Q : Finset δ) (κ : δ → Type*) [∀ i, Fintype (κ i)] (s : ℝ) :
    Finset (Coord (C.ball c \ Q) κ) := Finset.univ.filter fun j ↦ s < dist (j.1 : δ) c

/-- THE BALL OF `c` IS A BOWL in the charts `Ch` of its cells, for the law with the logarithms `ψ`
and the outside field `x`: the potential of the charts, less the logarithm of the weight
integrated over the finer cells, has a twisted gap between the coordinates of `c` and those of the
rim. The logarithms of the weights of both laws have the constant `Λ` in the charts, whatever the
other cells are, and the sides of the box are at most `D`. -/
structure Bowl (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i)) (ψ ψ' : A → (∀ i, X i) → ℝ)
    (c : δ) (s Λ D e : ℝ)
    (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j)) : Prop where
  cont : ContinuousOn (chartPot Ch) (box (lower Ch) (upper Ch))
  side : ∀ k, upper Ch k - lower Ch k ≤ D
  lip : LogLipschitz Ch ψ Λ
  lip' : LogLipschitz Ch ψ' Λ
  gap : Nonempty (TwistedGap
    (fun z ↦ chartPot Ch z - finerLog μ ψ (C.fine c) (put Ch x z)) (lower Ch) (upper Ch)
    (coreOf C c Q κ) (rimOf C c Q κ s) e)

/-- THE BALLS OF ALL GOOD CELLS ARE BOWLS, whatever cells of the ball are known and for every
outside field that is clean at the known cells and at the coarser cells next to the ball, with
numbers for each level. -/
def Bowls (C : Cells δ) (μ : ∀ i, Measure (X i)) (cl : δ → Set (∀ i, X i))
    (ψ ψ' : A → (∀ i, X i) → ℝ) (κ : δ → Type*) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (t Λ D e : ℕ → ℝ) : Prop :=
  ∀ c, Good C c → ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : ∀ i, X i, (∀ i ∈ Q ∪ C.low c, x ∈ cl i) →
    ∃ Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j),
      Bowl μ cl ψ ψ' c (t (C.lev c)) (Λ (C.lev c)) (D (C.lev c)) (e (C.lev c)) Ch

variable [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, DecidableEq (κ i)] in
/-- The logarithm of the integrated weight is continuous in the charts. -/
theorem continuousOn_finerLog (hw : Weight fun y : ∀ i, X i ↦ ∏ a, expo ψ a y)
    (Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlip : LogLipschitz Ch ψ Λ) (y : ∀ i, X i) :
    ContinuousOn (fun z ↦ finerLog μ ψ (C.fine c) (put Ch y z)) (box (lower Ch) (upper Ch)) := by
  have h : LipschitzOnWith Λ.toNNReal (fun z ↦ finerLog μ ψ (C.fine c) (put Ch y z))
      (box (lower Ch) (upper Ch)) := LipschitzOnWith.of_dist_le_mul fun z hz z' hz' ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal Λ hΛ]
    exact abs_finerLog_sub_le hw Ch hlip y hz' hz
  exact h.continuousOn

variable {T : ℕ} {t : ℕ → ℝ} {θ p q : ℕ → ℝ≥0∞} {K N J n : ℕ → ℕ}

/-- **THE INEQUALITY BETWEEN FOUR VALUES FOR A BALL THAT IS A BOWL**, from the two inputs at the
FINER levels: the second potential differs from the first one by a function that changes little
while the rim is held. -/
theorem fourValuesHere_of_bowl (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T)
    (hc : Off C c) (hP : LogPair C cl ψ ψ' rd) (hN : Numbers C t θ K N J n)
    (hp : ∀ i, p i ≤ θ i ^ 3) (hq : ∀ i, q i ≤ θ i ^ 3) (hF : Finer C μ cl ψ ψ' p q (C.lev c))
    {Λ D e E : ℝ} (hΛ : 0 < Λ) (hD0 : 0 < D) (he : 0 ≤ e) (hE : 0 ≤ E)
    (hJ : loss θ N J n (C.lev c) ≤ ENNReal.ofReal E)
    (hb : ∀ Q ⊆ C.ball c, c ∉ Q → ∀ x : ∀ i, X i, (∀ i ∈ Q ∪ C.low c, x ∈ cl i) →
      ∃ Ch : ∀ j : ↥(C.ball c \ Q), CellChart (μ j) (cleanAt cl x j) (κ j),
        Bowl μ cl ψ ψ' c (t (C.lev c)) Λ D e Ch) {p₀ : ℝ≥0∞}
    (hp₀ : ENNReal.ofReal (Real.exp (e + 4 * (Λ * D) * E) - 1) ≤ p₀) :
    FourValuesHere C μ cl (fun z ↦ ∏ a, expo ψ a z) (fun z ↦ ∏ a, expo ψ' a z) κ c p₀ := by
  intro Q hQ hcQ x x' hx
  obtain ⟨Ch, hB⟩ := hb Q hQ hcQ x fun i hi ↦ (hx i hi).2.1
  obtain ⟨g⟩ := hB.gap
  have hw := hP.pair.weight
  have hw' := hP.pair.weight'
  have hτ : 0 ≤ 4 * (Λ * D) * E :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_pos hΛ hD0).le) hE
  have h1 : ∀ y ∈ box (lower Ch) (upper Ch), ∀ y' ∈ box (lower Ch) (upper Ch),
      (∀ i ∈ rimOf C c Q κ (t (C.lev c)), y' i = y i) →
        (chartPot Ch y' - finerLog μ ψ' (C.fine c) (put Ch x' y')) -
            (chartPot Ch y' - finerLog μ ψ (C.fine c) (put Ch x y')) ≤
          (chartPot Ch y - finerLog μ ψ' (C.fine c) (put Ch x' y)) -
            (chartPot Ch y - finerLog μ ψ (C.fine c) (put Ch x y)) + 4 * (Λ * D) * E := by
    intro y hy y' hy' hr
    have h2 := (abs_le.1 (mixed_le hC hS hT hc hP hN hp hq hF hx Ch hΛ hD0 hB.side hB.lip hE hJ
      hy hy' fun k hk ↦ hr k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩))).2
    linarith
  exact ⟨Ch, cut (coreOf C c Q κ) (rimOf C c Q κ (t (C.lev c))) g.ρ, e + 4 * (Λ * D) * E,
    fun k ↦ cut_mem k, fun k hk ↦ cut_core (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩),
    add_nonneg he hτ, hp₀,
    fun z _ ↦ ⟨finer_ne_zero hw.measurable _ _, finer_ne_zero hw'.measurable _ _⟩,
    hB.cont.sub (continuousOn_finerLog hw Ch hΛ.le hB.lip x),
    hB.cont.sub (continuousOn_finerLog hw' Ch hΛ.le hB.lip' x'),
    fun z hz z' hz' ↦ g.four_values
      (W := fun z ↦ chartPot Ch z - finerLog μ ψ' (C.fine c) (put Ch x' z)) h1 hz hz'⟩

/-- THE NUMBERS OF THE SECOND INPUT. `Λ` is the constant of the logarithm of the weight in the
charts of a ball, `D` the largest side of its box, `e` the error of the twisted gap and `E` the
loss of the exchange on the finer cells; `p` bounds what one ball loses. -/
structure BallNumbers (θ p : ℕ → ℝ≥0∞) (N J n : ℕ → ℕ) (Λ D e E : ℕ → ℝ) : Prop where
  lip_pos : ∀ i, 0 < Λ i
  side_pos : ∀ i, 0 < D i
  error_nonneg : ∀ i, 0 ≤ e i
  loss_nonneg : ∀ i, 0 ≤ E i
  loss_le : ∀ i, loss θ N J n i ≤ ENNReal.ofReal (E i)
  exp_le : ∀ i, ENNReal.ofReal (Real.exp (e i + 4 * (Λ i * D i) * E i) - 1) ≤ p i
  le_cube : ∀ i, p i ≤ θ i ^ 3

variable {Λ D e E : ℕ → ℝ}

/-- **THE SECOND INPUT OF THE EXCHANGE AT ALL LEVELS, FROM THE FINEST LEVEL DOWN TO THE COARSEST.**
Let the first input hold at all good cells: a ball is rarely rough, for every outside. Let the
balls of the good cells be bowls in charts, for both laws. Then the ball of every good cell forgets
the far field, with the numbers `p` of the levels. -/
theorem forgetsHere_of_bowls (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T)
    (hP : LogPair C cl ψ ψ' rd) (hN : Numbers C t θ K N J n)
    (hB : BallNumbers θ p N J n Λ D e E) (hq : ∀ i, q i ≤ θ i ^ 3)
    (hr : ∀ y, Good C y → RareHere C μ cl (fun z ↦ ∏ a, expo ψ a z) y (q (C.lev y)))
    (hr' : ∀ y, Good C y → RareHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) y (q (C.lev y)))
    (hb : Bowls C μ cl ψ ψ' κ t Λ D e) (hb' : Bowls C μ cl ψ' ψ κ t Λ D e) (c : δ)
    (hc : Good C c) :
    ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ a z) (fun z ↦ ∏ a, expo ψ' a z) c (p (C.lev c)) ∧
      ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) (fun z ↦ ∏ a, expo ψ a z) c
        (p (C.lev c)) := by
  have key : ∀ (d : ℕ) (c : δ), T - C.lev c = d → Good C c →
      ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ a z) (fun z ↦ ∏ a, expo ψ' a z) c (p (C.lev c)) ∧
        ForgetsHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) (fun z ↦ ∏ a, expo ψ a z) c
          (p (C.lev c)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro c hd hc
      have h1 : ∀ y, C.lev c < C.lev y → T - C.lev y < d := fun y hl ↦ by
        have h2 := hT y
        omega
      have h2 : ∀ y, Off C y → C.lev c < C.lev y → Good C y := fun y hy hl ↦
        ⟨hy, fun h0 ↦ absurd h0 (by omega)⟩
      have hF : Finer C μ cl ψ ψ' p q (C.lev c) :=
        ⟨fun y hy hl ↦ hr y (h2 y hy hl), fun y hy hl ↦ hr' y (h2 y hy hl),
          fun y hy hl ↦ (ih _ (h1 y hl) y rfl (h2 y hy hl)).1,
          fun y hy hl ↦ (ih _ (h1 y hl) y rfl (h2 y hy hl)).2⟩
      have hF' : Finer C μ cl ψ' ψ p q (C.lev c) :=
        ⟨hF.rare', hF.rare, hF.forgets', hF.forgets⟩
      have hm := hP.pair.clean_meas
      have hd' := hP.pair.clean_read
      exact ⟨forgetsHere_of_fourValues hC hm hd' hP.pair.weight hP.pair.weight'
          (fourValuesHere_of_bowl hC hS hT hc.1 hP hN hB.le_cube hq hF (hB.lip_pos _)
            (hB.side_pos _) (hB.error_nonneg _) (hB.loss_nonneg _) (hB.loss_le _) (hb c hc)
            (hB.exp_le _)),
        forgetsHere_of_fourValues hC hm hd' hP.pair.weight' hP.pair.weight
          (fourValuesHere_of_bowl hC hS hT hc.1 hP.symm hN hB.le_cube hq hF' (hB.lip_pos _)
            (hB.side_pos _) (hB.error_nonneg _) (hB.loss_nonneg _) (hB.loss_le _) (hb' c hc)
            (hB.exp_le _))⟩
  exact key _ c rfl hc

/-- **THE EXCHANGE ACROSS A CLEAN LAYER FROM RARE ROUGH BALLS AND BOWLS.** Two laws of the cells of
many levels with factors that differ only next to `B`. If a ball is rarely rough, for every
outside, and if the balls are bowls in charts, both at all good cells and with the numbers of the
levels, then the means of a function that reads cells next to `A` differ in the two laws by at
most `J₀ (8 θ) (8 N θ) ^ n₀`, with the numbers of the coarsest level; `n₀ + 1` steps of this level
fit between `A` and `B`. That a ball forgets the far field is no hypothesis. -/
theorem exchange_of_bowls (hC : C.Sits) (hS : C.r ≤ 21 * C.S) (hT : ∀ y, C.lev y ≤ T)
    (hP : LogPair C cl ψ ψ' rd) (hN : Numbers C t θ K N J n)
    (hB : BallNumbers θ p N J n Λ D e E) (hq : ∀ i, q i ≤ θ i ^ 3)
    (hr : ∀ y, Good C y → RareHere C μ cl (fun z ↦ ∏ a, expo ψ a z) y (q (C.lev y)))
    (hr' : ∀ y, Good C y → RareHere C μ cl (fun z ↦ ∏ a, expo ψ' a z) y (q (C.lev y)))
    (hb : Bowls C μ cl ψ ψ' κ t Λ D e) (hb' : Bowls C μ cl ψ' ψ κ t Λ D e) {J₀ n₀ : ℕ}
    (hJ₀ : (Finset.univ.filter fun m ↦ C.lev m = 0 ∧ C.tow m ≤ C.close).card ≤ J₀)
    (hAB : ∀ y, C.tow y ≤ C.close → (n₀ + 1) * C.reach 0 < C.far y)
    {f : (∀ i, X i) → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ y, f y ≤ 1) {rf : Finset δ}
    (hfr : ∀ y z : ∀ i, X i, (∀ i ∈ rf, y i = z i) → f y = f z)
    (hrf : ∀ i ∈ rf, C.tow i ≤ C.wide 0) :
    ((∫⁻ y, f y * ∏ a, expo ψ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, expo ψ a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, expo ψ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, expo ψ' a y ∂Measure.pi μ) +
        J₀ * (8 * θ 0 * (8 * N 0 * θ 0) ^ n₀)) ∧
    ((∫⁻ y, f y * ∏ a, expo ψ' a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, expo ψ' a y ∂Measure.pi μ) ≤
      (∫⁻ y, f y * ∏ a, expo ψ a y ∂Measure.pi μ) / (∫⁻ y, ∏ a, expo ψ a y ∂Measure.pi μ) +
        J₀ * (8 * θ 0 * (8 * N 0 * θ 0) ^ n₀)) := by
  obtain ⟨x₀⟩ : Nonempty (∀ i, X i) :=
    ⟨fun i ↦ (nonempty_of_isProbabilityMeasure (μ i)).some⟩
  have h0 : ∀ φ : A → (∀ i, X i) → ℝ, Measurable (fun y ↦ ∏ a, expo φ a y) →
      ∫⁻ y, ∏ a, expo φ a y ∂Measure.pi μ ≠ 0 := fun φ hφ ↦ by
    rw [lintegral_eq_lmarginal_univ x₀]
    exact finer_ne_zero hφ Finset.univ x₀
  have hoff : ∀ c, C.Free c → Good C c := fun c hc ↦ good_of_free hC hc
  have hk := forgetsHere_of_bowls hC hS hT hP hN hB hq hr hr' hb hb'
  exact exchange_levels_both hC hT hP.pair (rareAt_iff.2 fun c hc ↦ hr c (hoff c hc))
    (rareAt_iff.2 fun c hc ↦ hr' c (hoff c hc))
    (forgetsAt_iff.2 fun c hc ↦ (hk c (hoff c hc)).1)
    (forgetsAt_iff.2 fun c hc ↦ (hk c (hoff c hc)).2) hB.le_cube hq hN.le_one hN.kids hN.mates
    hN.step hJ₀ hAB hf hf1 hfr hrf (h0 ψ hP.pair.weight.measurable)
    (h0 ψ' hP.pair.weight'.measurable)

end Bowls

end

end Aperanton.SecondInputFromTheFinestLevelDown4D
