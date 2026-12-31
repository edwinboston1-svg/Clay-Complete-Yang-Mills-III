/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D
import Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStepOverWilsonsWeight4D

/-!
# The effective weight of a tower with a side for each step splits across a clean layer

Namespace `Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D`.

## What it binds

`T` block steps with random frames over Wilson's weight at the coupling `β`, the step `j` with the
side `L j`, the sharpnesses `m j` and `a j` and the radius `R j`, for a compact group `G` and a
continuous function `s` on it, as in root 3002. The effective weight `effWeight` of the coarsest
field `V` is the integral of the density of the tower over all finer links and all frames: the
weight that the steps leave to `V`.

## What it proves

1. THE DENSITIES OVER TWO COARSEST FIELDS DIFFER BY AN EXPLICIT EXPONENTIAL
   (`towerDensity_change`). The laws of the coarse links are normalised over their own values, so
   the normaliser is the same for both fields; Wilson's weight, all frames and all later steps are
   the same too. The exponent is the `gain`: the sharpness `a 0` times the sum over the changed
   links of the difference of their pulls. It reads the cells next to the changed links
   (`gain_congr`) and is at most `a 0 * (4 |A| ε)` for `ε`-close values (`abs_gain_le`).
2. THE QUOTIENT OF TWO EFFECTIVE WEIGHTS IS A MEAN OF THE TOWER (`effWeight_change`): the mean of
   the exponential of the gain under the law over the first field.
3. ONE SHORT STEP (`effWeight_step`): if the exponent is at most `η`, its exponential is an affine
   function of a function with values in `[0, 1]`, and an exchange of the means with the bound `E`
   gives `(exp (2 η) - 1) E` for the difference of the two logarithms.
4. A CHANGE OF ANY SIZE (`abs_mixed_log_effWeight_le`). In a group with short paths a change of the
   links next to `A` is a chain of short steps, and the bounds of the steps add up to
   `16 a 0 c |A| E`: linear in the sharpness, not exponential in it.
5. THE EXCHANGE OF THE EFFECTIVE WEIGHT (`effWeight_exchange`): with the two inputs of root 3002,
   each with the numbers of its own level, at the coarsest fields that agree off `A` and `B`, the
   mixed difference of the logarithm of the effective weight in a change next to `A` and a change
   next to `B` is at most `16 a 0 c |A|` times the bound `towerBound R S₀ θ |A| n` of root 3002, as
   soon as `A` and `B` are more than `n + 1` strides and one margin apart. The rate reads the first
   step alone.
6. SU(2) HAS SHORT PATHS (`su2_shortPaths`) for the real trace, with the constant `2 π`: the arcs of
   great circles of the unit quaternions.

## The use

The logarithm of the effective weight is minus the potential of the coarsest field. A mixed
difference of it is what a class of effective weights asks of far links, and it is bounded here
from the rarity of rough places and the forgetting in one ball, level by level, along a ladder of
any depth.

## The proof

The change of the density is an identity of the exponents. A bounded function is brought to the
interval from zero to one, the exchange of root 3002 is used for it, and the logarithm of a mean
that is at least `exp (- η)` has the constant `exp η`. The number of the short steps is chosen so
that every one has an exponent of at most `1 / 2`.

## The row

Root 3002 gives the exchange of the means of functions that read cells next to `A`. This module
gives from it the exchange of the effective weight itself, where the function is the exponential of
a gain of the size of the sharpness.

## The constants at the values the hypotheses force

`towerBound R S₀ θ k n = k J (8 θ 0) (8 N θ 0) ^ n` with the counts `J` and `N` of the first step.
With `θ 0 = 1 / κ` at the coupling `κ` of this step and `8 N ≤ κ ^ (1 / 2)` a stride brings the
factor `κ ^ (- 1 / 2)`, and the number in front is linear in the sharpness `a 0`: a few strides make
the bound a negative power of `κ`. For SU(2) `c = 2 π`.

## The controls

`V₁₀ = V₀₀` or `V₀₁ = V₀₀`: the mixed difference is zero. `T = 0` is excluded: there the coarsest
field is the finest one. The forged claim leaves out that `T` is positive: with no step the
effective weight is Wilson's weight of `V` itself, which has no gain, and the kernel refuses it.

## The field it works towards

The class of every level of a ladder of block steps: the decay of the mixed differences of the
effective potential between far links, at a rate that reads the level itself.

## The names it supplies

`Close`; `abs_linePull_sub_le`; `sum_blockWeight_le`; `stepGain`; `gain`; `linkLaw_change`;
`frameDensity_change`; `towerDensity_change`; `effWeight`; `effWeight_pos`; `effWeight_change`;
`linePull_window`; `gain_congr`; `gain_same`; `abs_gain_le`; `measurable_gain`;
`towerMean_affine`; `abs_log_sub_log_le`; `squash`; `squash_width_pos`; `squash_mem`;
`exp_eq_squash`; `abs_log_mean_sub_le`; `effWeight_step`; `ShortPaths`;
`abs_mixed_log_effWeight_le`; `effWeight_exchange`; `circ`; `sq_norm_parts`; `sq_norm_circ_sub`;
`norm_circ`; `norm_circ_sub_le`; `circ_parts`; `imag`; `exists_imag`; `exists_circ`;
`su2_shortPaths`.

## The domain of the statements

Every compact group with a countable base that has short paths for `s`, every continuous `s`, every
real `β`, all real numbers `m j`, all real numbers `a j` with `a 0 > 0`; every four sides `N μ ≥ 1`
with `N 0 ≥ 2`; every number `T ≥ 1` of steps; all sides `L j` and radii `R j` that satisfy `Fits`;
every sequence `θ i ≤ 1`.
-/

set_option autoImplicit false

namespace Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D

open MeasureTheory
open scoped ENNReal NNReal Quaternion
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CurlEquationOfTheWilsonChartFieldToSecondOrderWithACubicRemainder4D (quat quat_mul
  quat_one norm_quat)
open Aperanton.ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D (exists_quat_eq quat_inv)
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.TwoLawsRevealedTogetherCellByCell4D (ReadOff)
open Aperanton.MarksShellsAndTreesOfCellsOfManyLevels4D
open Aperanton.ExchangeWithNumbersOfEachLevel4D (RareAt ForgetsAt)
open Aperanton.LinksAndFramesOfATowerAsCells4D (blockOf Beside)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D

noncomputable section

/-! ## 1. Two values of one coarse link -/

section Link

variable {G : Type*} [Group G]

/-- Two elements of the group are `ε`-close for the function `s`: no product sees more than `ε` of
their difference. -/
def Close (s : G → ℝ) (ε : ℝ) (v v' : G) : Prop := ∀ g, |s (g * v'⁻¹) - s (g * v⁻¹)| ≤ ε

/-- The pull of the lines on a coarse link differs by at most `ε` for two `ε`-close values of the
link, if the weights of the lines add up to at most one. -/
theorem abs_linePull_sub_le {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] {s : G → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {v v' : G} (h : Close s ε v v') (L : ℕ) {w : Link4D Nc → Site4D Nf → ℝ}
    {ℓ : Link4D Nc} (hw : ∀ z, 0 ≤ w ℓ z) (hw1 : ∑ z, w ℓ z ≤ 1) (U : Link4D Nf → G)
    (r : Site4D Nc × Site4D Nf → G) :
    |linePull s L w U r ℓ v' - linePull s L w U r ℓ v| ≤ ε := by
  unfold linePull
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ z ∈ (Finset.univ : Finset (Site4D Nf)),
      |w ℓ z * s (framedLine L U r ℓ z * v'⁻¹) - w ℓ z * s (framedLine L U r ℓ z * v⁻¹)| ≤
        w ℓ z * ε := by
    intro z _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw z)]
    exact mul_le_mul_of_nonneg_left (h _) (hw z)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hw1 hε).trans_eq (one_mul ε)

/-- The weights of the lines of one coarse link of the tower add up to at most one. -/
theorem sum_blockWeight_le {N : Fin 4 → ℕ} {L : ℕ → ℕ} {j : ℕ} [∀ μ, NeZero (N μ)]
    [∀ i, NeZero (L i)] (ℓ : Link4D (side N L j)) :
    ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z ≤ 1 := by
  classical
  have hL : 0 < L j := Nat.pos_of_ne_zero (NeZero.ne _)
  have hL4 : (0 : ℝ) < (L j : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 hL) 4
  obtain ⟨S, hS⟩ : ∃ S : Finset (Site4D (side N L (j + 1))),
      S = Finset.univ.filter fun z ↦ (coarseOf (L j) z : Site4D (side N L j)) = ℓ.1 := ⟨_, rfl⟩
  have h1 : ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z =
      S.card * ((L j : ℝ) ^ 4)⁻¹ := by
    have h : ∑ z : Site4D (side N L (j + 1)), blockWeight (L j) ℓ z =
        ∑ _z ∈ S, ((L j : ℝ) ^ 4)⁻¹ := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      unfold blockWeight
      by_cases hz : (coarseOf (L j) z : Site4D (side N L j)) = ℓ.1
      · rw [ite_eq_left hz]
      · rw [ite_eq_right hz]
    rw [h, Finset.sum_const, nsmul_eq_mul]
  have hq : ∀ z ∈ S, ∀ μ, (z μ).val / L j = (ℓ.1 μ).val := by
    intro z hz μ
    rw [hS] at hz
    have h2 : (blockOf (L j) z : Site4D (side N L j)) = ℓ.1 := (Finset.mem_filter.1 hz).2
    rw [← val_blockOf z μ, h2]
  have h2 : S.card ≤ L j ^ 4 := by
    have h3 : S.card ≤ (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (L j)).card := by
      refine Finset.card_le_card_of_injOn (fun z μ ↦ (z μ).val % L j) (fun z _ ↦ ?_) ?_
      · exact Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun μ ↦
          Finset.mem_range.2 (Nat.mod_lt _ hL))
      · intro z hz z' hz' h
        funext μ
        have e : (z μ).val % L j = (z' μ).val % L j := congrFun h μ
        have e3 := Nat.div_add_mod (z μ).val (L j)
        have e4 := Nat.div_add_mod (z' μ).val (L j)
        rw [hq z (Finset.mem_coe.1 hz) μ, e] at e3
        rw [hq z' (Finset.mem_coe.1 hz') μ] at e4
        exact ZMod.val_injective _ (e3.symm.trans e4)
    rwa [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_range] at h3
  rw [h1]
  calc (S.card : ℝ) * ((L j : ℝ) ^ 4)⁻¹ ≤ (L j : ℝ) ^ 4 * ((L j : ℝ) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (inv_nonneg.2 hL4.le)
    _ = 1 := mul_inv_cancel₀ hL4.ne'

end Link

/-! ## 2. The density of the tower over two coarsest fields -/

section Gain

variable {G : Type*} [Group G]

/-- The change of the exponent of the laws of all coarse links of one step when the coarse field
goes from `V` to `V'`. -/
def stepGain {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] (s : G → ℝ) (a : ℝ)
    (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (V V' : Link4D Nc → G) : ℝ :=
  a * ∑ ℓ, (linePull s L w U r ℓ (V' ℓ) - linePull s L w U r ℓ (V ℓ))

/-- THE GAIN: the change of the exponent of the density of the tower when its coarsest field goes
from `V` to `V'`. It reads the links and frames of the first step. -/
def gain {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
    (s : G → ℝ) (a₀ : ℝ) (V V' : Link4D (side N L 0) → G) (x : Cell N L T → G) : ℝ :=
  stepGain s a₀ (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) V V'

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]

/-- Two values of one coarse link have laws with the same divisor. -/
theorem linkLaw_change {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] (s : G → ℝ) (a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (ℓ : Link4D Nc) (v v' : G) :
    linkLaw s a L w U r ℓ v' =
      Real.exp (a * (linePull s L w U r ℓ v' - linePull s L w U r ℓ v)) *
        linkLaw s a L w U r ℓ v := by
  have h : a * linePull s L w U r ℓ v' =
      a * (linePull s L w U r ℓ v' - linePull s L w U r ℓ v) + a * linePull s L w U r ℓ v := by
    ring
  unfold linkLaw
  rw [← mul_div_assoc, ← Real.exp_add, ← h]

theorem frameDensity_change {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) (r : Site4D Nc × Site4D Nf → G)
    (V V' : Link4D Nc → G) :
    frameDensity s B m a L w U r V' =
      Real.exp (stepGain s a L w U r V V') * frameDensity s B m a L w U r V := by
  have h : ∏ ℓ, linkLaw s a L w U r ℓ (V' ℓ) =
      Real.exp (stepGain s a L w U r V V') * ∏ ℓ, linkLaw s a L w U r ℓ (V ℓ) := by
    unfold stepGain
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦ linkLaw_change s a L w U r ℓ (V ℓ) (V' ℓ)
  unfold frameDensity
  rw [h]
  ring

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- **THE DENSITIES OVER TWO COARSEST FIELDS** differ by the exponential of the gain: Wilson's
weight and all later steps are the same for both. -/
theorem towerDensity_change (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    (V V' : Link4D (side N L 0) → G) (x : Cell N L T → G) :
    towerDensity s β m a V' x = Real.exp (gain s (a 0) V V' x) * towerDensity s β m a V x := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have key : ∀ W A A' R e : ℝ, A' = e * A → W * (A' * R) = e * (W * (A * R)) := by
    intro W A A' R e h
    rw [h]
    ring
  have h0 := frameDensity_change s (cubeLinks (L 0)) (m 0) (a 0) (L 0) (blockWeight (L 0))
    (links V x 1) (frames x 0) V V'
  unfold towerDensity
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  exact key _ _ _ _ _ h0

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD**: the integral of the density of the tower over
all finer links and all frames. -/
def effWeight (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (T : ℕ) (V : Link4D (side N L 0) → G) : ℝ :=
  ∫ x : Cell N L T → G, towerDensity s β m a V x ∂Measure.pi fun _ ↦ probHaar G

variable [SecondCountableTopology G]

theorem effWeight_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) : 0 < effWeight s β m a T V :=
  integral_towerDensity_pos hs β m a V

/-- The effective weights of two coarsest fields: their quotient is the mean of the exponential of
the gain. -/
theorem effWeight_change {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    (V V' : Link4D (side N L 0) → G) :
    effWeight s β m a T V' =
      towerMean s β m a V (fun x : Cell N L T → G ↦ Real.exp (gain s (a 0) V V' x)) *
        effWeight s β m a T V := by
  unfold effWeight towerMean
  rw [div_mul_cancel₀ _ (integral_towerDensity_pos (T := T) hs β m a V).ne']
  exact integral_congr_ae (ae_of_all _ fun x ↦ towerDensity_change s β m a hT V V' x)

end Gain

/-! ## 3. The gain reads the cells next to the changed links and is small -/

section Reading

variable {G : Type*} [Group G] {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)]
  [∀ i, NeZero (L i)] {A B : Finset (Site4D (side N L 0))} {V V' : Link4D (side N L 0) → G}

/-- The pull on a coarse link of the first step reads the cells in the window of its first site. -/
theorem linePull_window {s : G → ℝ} {x x' : Cell N L T → G} {ℓ : Link4D (side N L 0)}
    (h : ∀ c ∈ seenBy 0 ℓ.1, x c = x' c) (v : G) :
    linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ v =
      linePull s (L 0) (blockWeight (L 0)) (links V x' 1) (frames x' 0) ℓ v := by
  refine linePull_congr (fun z hz ↦ ⟨frames_congr h ?_,
    frames_congr h (window_along hz ℓ.2 le_rfl)⟩)
    (fun z hz i hi ↦ links_congr h (window_along hz ℓ.2 (Finset.mem_range.1 hi).le)) v
  have h2 : place N L (0 + 1) z ∈ window N L 0 (blockOf (L 0) z) := window_own z
  have h3 : (blockOf (L 0) z : Site4D (side N L 0)) = ℓ.1 := hz
  rw [h3] at h2
  exact h2

/-- If the two coarsest fields differ only at links that start in `A`, the gain reads cells next to
`A`. -/
theorem gain_congr {R : ℕ → ℕ} (hLR : Fits L R) (s : G → ℝ) (a₀ : ℝ) {s₀ S₀ : ℕ}
    (hV : ∀ ℓ, ℓ.1 ∉ A → V' ℓ = V ℓ)
    {x x' : Cell N L T → G} (h : ∀ c, (towerCells R A B s₀ S₀ : Cells (Cell N L T)).tow c ≤
      (towerCells R A B s₀ S₀ : Cells (Cell N L T)).wide 0 → x c = x' c) :
    gain s a₀ V V' x = gain s a₀ V V' x' := by
  unfold gain stepGain
  refine congrArg (fun r : ℝ ↦ a₀ * r) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  by_cases hℓ : ℓ.1 ∈ A
  · have h2 : place N L 0 ℓ.1 ∈ place N L 0 '' (A : Set (Site4D (side N L 0))) :=
      ⟨ℓ.1, Finset.mem_coe.2 hℓ, rfl⟩
    have h0 : ∀ c ∈ seenBy 0 ℓ.1, x c = x' c := fun c hc ↦ h c
      ((Metric.infDist_le_dist_of_mem h2).trans
        (dist_first_le hLR.pos hLR.ratio (Nat.cast_nonneg 1) hLR.range_cast (Nat.cast_nonneg S₀)
          (mem_seenBy.1 hc).2))
    rw [linePull_window h0, linePull_window h0]
  · rw [hV ℓ hℓ, sub_self, sub_self]

/-- The gain of a change next to `A` is the same for two choices of the coarsest field elsewhere. -/
theorem gain_same (s : G → ℝ) (a₀ : ℝ) {V₀ V₁ V₀' V₁' : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∈ A → V₀' ℓ = V₀ ℓ ∧ V₁' ℓ = V₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ A → V₁ ℓ = V₀ ℓ ∧ V₁' ℓ = V₀' ℓ) (x : Cell N L T → G) :
    gain s a₀ V₀' V₁' x = gain s a₀ V₀ V₁ x := by
  have hl : links V₀' x 1 = links V₀ x 1 := rfl
  unfold gain stepGain
  rw [hl]
  refine congrArg (fun r : ℝ ↦ a₀ * r) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  by_cases hℓ : ℓ.1 ∈ A
  · rw [(h1 ℓ hℓ).1, (h1 ℓ hℓ).2]
  · rw [(h2 ℓ hℓ).1, (h2 ℓ hℓ).2, sub_self, sub_self]

/-- **The size of the gain**: at most `ε` for each of the `4 |A|` links that start in `A`. -/
theorem abs_gain_le {s : G → ℝ} {a₀ ε : ℝ} (ha : 0 ≤ a₀) (hε : 0 ≤ ε)
    (hV : ∀ ℓ, ℓ.1 ∉ A → V' ℓ = V ℓ) (hc : ∀ ℓ, ℓ.1 ∈ A → Close s ε (V ℓ) (V' ℓ))
    (x : Cell N L T → G) : |gain s a₀ V V' x| ≤ a₀ * (4 * A.card * ε) := by
  classical
  unfold gain stepGain
  rw [abs_mul, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) ha
  have h1 : ∀ ℓ : Link4D (side N L 0),
      |linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ (V' ℓ) -
        linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ (V ℓ)| ≤
          if ℓ.1 ∈ A then ε else 0 := by
    intro ℓ
    by_cases hℓ : ℓ.1 ∈ A
    · rw [ite_eq_left hℓ]
      exact abs_linePull_sub_le hε (hc ℓ hℓ) (L 0) (blockWeight_nonneg (L 0) ℓ)
        (sum_blockWeight_le ℓ) _ _
    · rw [ite_eq_right hℓ, hV ℓ hℓ, sub_self, abs_zero]
  refine (Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ).trans (le_of_eq ?_)
  have h2 : ∑ ℓ : Link4D (side N L 0), (if ℓ.1 ∈ A then ε else 0) =
      ∑ y : Site4D (side N L 0), ∑ _ν : Fin 4, if y ∈ A then ε else 0 := Fintype.sum_prod_type _
  have h3 : ∀ y : Site4D (side N L 0), ∑ _ν : Fin 4, (if y ∈ A then ε else 0) =
      if y ∈ A then 4 * ε else 0 := by
    intro y
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy, ite_eq_left hy]
      norm_num
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  rw [h2, Finset.sum_congr rfl fun y _ ↦ h3 y, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  ring

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]

omit [CompactSpace G] in
theorem measurable_gain {s : G → ℝ} (hs : Continuous s) (a₀ : ℝ)
    (V V' : Link4D (side N L 0) → G) :
    Measurable fun x : Cell N L T → G ↦ gain s a₀ V V' x := by
  have h1 : ∀ (ℓ : Link4D (side N L 0)) (v : G), Measurable fun x : Cell N L T → G ↦
      linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ v := by
    intro ℓ v
    have h2 : Continuous fun x : Cell N L T → G ↦ ((links V x 1, frames x 0), v) :=
      ((continuous_links V 1).prodMk (continuous_frames 0)).prodMk continuous_const
    obtain ⟨Z, hZ⟩ : ∃ Z : ((Link4D (side N L 1) → G) ×
        (Site4D (side N L 0) × Site4D (side N L 1) → G)) × G → ℝ, Z = fun q ↦
          Real.exp (1 * linePull s (L 0) (blockWeight (L 0)) q.1.1 q.1.2 ℓ q.2) := ⟨_, rfl⟩
    have h3 : Continuous Z := by
      rw [hZ]
      exact continuous_linkExp hs 1 (L 0) (blockWeight (L 0)) ℓ
    have e : ∀ x : Cell N L T → G, Real.log (Z ((links V x 1, frames x 0), v)) =
        linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ v := fun x ↦ by
      have h4 : Z ((links V x 1, frames x 0), v) = Real.exp (1 *
          linePull s (L 0) (blockWeight (L 0)) (links V x 1) (frames x 0) ℓ v) :=
        congrFun hZ ((links V x 1, frames x 0), v)
      rw [h4, Real.log_exp, one_mul]
    have h5 : Measurable fun x : Cell N L T → G ↦ Real.log (Z ((links V x 1, frames x 0), v)) :=
      Real.measurable_log.comp (h3.comp h2).measurable
    rw [funext e] at h5
    exact h5
  unfold gain stepGain
  exact (Finset.measurable_fun_sum _ fun ℓ _ ↦ (h1 ℓ (V' ℓ)).sub (h1 ℓ (V ℓ))).const_mul a₀

end Reading

/-! ## 4. One short step of the coarsest field next to `A` -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ}
  {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- The mean under the law of the tower is linear. -/
theorem towerMean_affine {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V : Link4D (side N L 0) → G) {f : (Cell N L T → G) → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (c d : ℝ) :
    towerMean s β m a V (fun x ↦ c + d * f x) = c + d * towerMean s β m a V f := by
  have hD := continuous_towerDensity (T := T) hs β m a V
  have hp := towerDensity_pos (T := T) hs β m a V
  have hDi : Integrable (fun x : Cell N L T → G ↦ towerDensity s β m a V x)
      (Measure.pi fun _ ↦ probHaar G) := integrable_cont hD
  have hfi : Integrable (fun x : Cell N L T → G ↦ f x * towerDensity s β m a V x)
      (Measure.pi fun _ ↦ probHaar G) := by
    refine hDi.mono' (hf.mul hD.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (hp x).le)]
    exact mul_le_of_le_one_left (hp x).le (h1 x)
  have h2 : ∀ x : Cell N L T → G, (c + d * f x) * towerDensity s β m a V x =
      c * towerDensity s β m a V x + d * (f x * towerDensity s β m a V x) := fun x ↦ by ring
  have h3 : ∫ x : Cell N L T → G, (c + d * f x) * towerDensity s β m a V x
      ∂Measure.pi (fun _ ↦ probHaar G) =
        c * ∫ x : Cell N L T → G, towerDensity s β m a V x ∂Measure.pi (fun _ ↦ probHaar G) +
          d * ∫ x : Cell N L T → G, f x * towerDensity s β m a V x
            ∂Measure.pi (fun _ ↦ probHaar G) := by
    refine (integral_congr_ae (ae_of_all _ h2)).trans ?_
    rw [integral_add (hDi.const_mul c) (hfi.const_mul d), integral_const_mul, integral_const_mul]
  have h4 := (integral_towerDensity_pos (T := T) hs β m a V).ne'
  change (∫ x : Cell N L T → G, (c + d * f x) * towerDensity s β m a V x
    ∂Measure.pi (fun _ ↦ probHaar G)) / _ = c + d * (_ / _)
  rw [h3, add_div, mul_div_assoc, mul_div_assoc, div_self h4, mul_one]

theorem abs_log_sub_log_le {p q D b : ℝ} (hb : 0 < b) (hp : b ≤ p) (hq : b ≤ q)
    (h : |p - q| ≤ D) : |Real.log p - Real.log q| ≤ D / b := by
  have key : ∀ p q : ℝ, b ≤ p → b ≤ q → |p - q| ≤ D → Real.log p - Real.log q ≤ D / b := by
    intro p q hp hq h
    have hp0 := hb.trans_le hp
    have hq0 := hb.trans_le hq
    have h1 : p / q - 1 = (p - q) / q := by rw [sub_div, div_self hq0.ne']
    rw [← Real.log_div hp0.ne' hq0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)).trans ?_
    rw [h1]
    exact div_le_div₀ ((abs_nonneg _).trans h) ((le_abs_self _).trans h) hb hq
  have h1 := key p q hp hq h
  have h2 := key q p hq hp (by rwa [abs_sub_comm])
  exact abs_le.2 ⟨by linarith, h1⟩

/-- The exponential of a number between `-η` and `η`, brought to the interval from zero to one. -/
def squash (η r : ℝ) : ℝ := (Real.exp r - Real.exp (-η)) / (Real.exp η - Real.exp (-η))

theorem squash_width_pos {η : ℝ} (hη : 0 < η) : 0 < Real.exp η - Real.exp (-η) :=
  sub_pos.2 (Real.exp_lt_exp.2 (by linarith))

theorem squash_mem {η r : ℝ} (hη : 0 < η) (hr : |r| ≤ η) : 0 ≤ squash η r ∧ squash η r ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h3 := squash_width_pos hη
  refine ⟨div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h1)) h3.le, (div_le_one h3).2 ?_⟩
  linarith [Real.exp_le_exp.2 h2]

theorem exp_eq_squash {η : ℝ} (hη : 0 < η) (r : ℝ) :
    Real.exp r = Real.exp (-η) + (Real.exp η - Real.exp (-η)) * squash η r := by
  unfold squash
  rw [mul_div_cancel₀ _ (squash_width_pos hη).ne']
  ring

/-- Two means of the exponential of a small function, by the means of a function between zero and
one. -/
theorem abs_log_mean_sub_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (V V' : Link4D (side N L 0) → G) {h : (Cell N L T → G) → ℝ} (hm : Measurable h) {η E : ℝ}
    (hη : 0 < η) (hb : ∀ x, |h x| ≤ η)
    (hE : |towerMean s β m a V (fun x ↦ squash η (h x)) -
      towerMean s β m a V' (fun x ↦ squash η (h x))| ≤ E) :
    Real.exp (-η) ≤ towerMean s β m a V (fun x ↦ Real.exp (h x)) ∧
      |Real.log (towerMean s β m a V fun x ↦ Real.exp (h x)) -
        Real.log (towerMean s β m a V' fun x ↦ Real.exp (h x))| ≤
          (Real.exp (2 * η) - 1) * E := by
  have hD := squash_width_pos hη
  have hq : Measurable fun x ↦ squash η (h x) :=
    ((Real.measurable_exp.comp hm).sub_const _).div_const _
  have e : ∀ W : Link4D (side N L 0) → G, towerMean s β m a W (fun x ↦ Real.exp (h x)) =
      Real.exp (-η) + (Real.exp η - Real.exp (-η)) *
        towerMean s β m a W (fun x ↦ squash η (h x)) := by
    intro W
    rw [← towerMean_affine hs β m a W hq (fun x ↦ (squash_mem hη (hb x)).1)
      fun x ↦ (squash_mem hη (hb x)).2]
    exact congrArg (towerMean s β m a W) (funext fun x ↦ exp_eq_squash hη (h x))
  have hlow : ∀ W : Link4D (side N L 0) → G,
      Real.exp (-η) ≤ towerMean s β m a W (fun x ↦ Real.exp (h x)) := by
    intro W
    rw [e W]
    exact le_add_of_nonneg_right (mul_nonneg hD.le
      (towerMean_nonneg hs β m a W fun x ↦ (squash_mem hη (hb x)).1))
  refine ⟨hlow V, ?_⟩
  have h1 : |towerMean s β m a V (fun x ↦ Real.exp (h x)) -
      towerMean s β m a V' (fun x ↦ Real.exp (h x))| ≤ (Real.exp η - Real.exp (-η)) * E := by
    have h2 : towerMean s β m a V (fun x ↦ Real.exp (h x)) -
        towerMean s β m a V' (fun x ↦ Real.exp (h x)) = (Real.exp η - Real.exp (-η)) *
          (towerMean s β m a V (fun x ↦ squash η (h x)) -
            towerMean s β m a V' (fun x ↦ squash η (h x))) := by
      rw [e V, e V']
      ring
    rw [h2, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left hE hD.le
  refine (abs_log_sub_log_le (Real.exp_pos _) (hlow V) (hlow V') h1).trans (le_of_eq ?_)
  have h3 : Real.exp (2 * η) = Real.exp η * Real.exp η := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [div_eq_iff (Real.exp_pos _).ne', h3]
  linear_combination (-(Real.exp η * E)) * h4

/-- What the two inputs of the exchange give for functions that read cells next to `A`. -/
theorem effWeight_step {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) (hT : 0 < T)
    (ha : 0 < a 0) {R : ℕ → ℕ} (hLR : Fits L R) {A B : Finset (Site4D (side N L 0))}
    (hA : A.Nonempty)
    (hAB : ∀ y ∈ A, y ∉ B) {s₀ S₀ : ℕ} {ε E : ℝ} (hε : 0 < ε)
    {V₀ V₁ V₀' V₁' : Link4D (side N L 0) → G} (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁ ℓ = V₀ ℓ)
    (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁' ℓ = V₀' ℓ) (h0 : ∀ ℓ, ℓ.1 ∉ B → V₀' ℓ = V₀ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₁' ℓ = V₁ ℓ) (hc : ∀ ℓ, ℓ.1 ∈ A → Close s ε (V₀ ℓ) (V₁ ℓ))
    (hE : ∀ f : (Cell N L T → G) → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      (∀ x x' : Cell N L T → G, (∀ c, (towerCells R A B s₀ S₀ : Cells (Cell N L T)).tow c ≤
        (towerCells R A B s₀ S₀ : Cells (Cell N L T)).wide 0 → x c = x' c) → f x = f x') →
      |towerMean s β m a V₀ f - towerMean s β m a V₀' f| ≤ E) :
    |(Real.log (effWeight s β m a T V₁) - Real.log (effWeight s β m a T V₀)) -
      (Real.log (effWeight s β m a T V₁') - Real.log (effWeight s β m a T V₀'))| ≤
        (Real.exp (2 * (a 0 * (4 * A.card * ε))) - 1) * E := by
  obtain ⟨η, hη⟩ : ∃ η, η = a 0 * (4 * A.card * ε) := ⟨_, rfl⟩
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hA)
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hb : ∀ x : Cell N L T → G, |gain s (a 0) V₀ V₁ x| ≤ η := fun x ↦ by
    rw [hη]
    exact abs_gain_le ha.le hε.le h1 hc x
  have hm := measurable_gain (T := T) hs (a 0) V₀ V₁
  have hq : Measurable fun x : Cell N L T → G ↦ squash η (gain s (a 0) V₀ V₁ x) :=
    ((Real.measurable_exp.comp hm).sub_const _).div_const _
  have h3 := hE (fun x ↦ squash η (gain s (a 0) V₀ V₁ x)) hq
    (fun x ↦ (squash_mem hη0 (hb x)).1) (fun x ↦ (squash_mem hη0 (hb x)).2)
    fun x x' h ↦ congrArg (squash η) (gain_congr hLR s (a 0) h1 h)
  have k1 := abs_log_mean_sub_le hs β m a V₀ V₀' hm hη0 hb h3
  have k2 := (abs_log_mean_sub_le (E := E) hs β m a V₀' V₀ hm hη0 hb
    (by rw [abs_sub_comm]; exact h3)).1
  have hsame : ∀ x : Cell N L T → G, gain s (a 0) V₀' V₁' x = gain s (a 0) V₀ V₁ x :=
    gain_same s (a 0) (fun ℓ hℓ ↦ ⟨h0 ℓ (hAB _ hℓ), h2 ℓ (hAB _ hℓ)⟩) fun ℓ hℓ ↦ ⟨h1 ℓ hℓ, h1' ℓ hℓ⟩
  have e1 : Real.log (effWeight s β m a T V₁) - Real.log (effWeight s β m a T V₀) =
      Real.log (towerMean s β m a V₀ fun x : Cell N L T → G ↦
        Real.exp (gain s (a 0) V₀ V₁ x)) := by
    rw [effWeight_change hs β m a hT V₀ V₁, Real.log_mul ((Real.exp_pos _).trans_le k1.1).ne'
      (effWeight_pos hs β m a V₀).ne', add_sub_cancel_right]
  have e2 : Real.log (effWeight s β m a T V₁') - Real.log (effWeight s β m a T V₀') =
      Real.log (towerMean s β m a V₀' fun x : Cell N L T → G ↦
        Real.exp (gain s (a 0) V₀ V₁ x)) := by
    rw [effWeight_change hs β m a hT V₀' V₁']
    simp only [hsame]
    rw [Real.log_mul ((Real.exp_pos _).trans_le k2).ne' (effWeight_pos hs β m a V₀').ne',
      add_sub_cancel_right]
  rw [e1, e2, ← hη]
  exact k1.2

end Step

/-! ## 5. A long change next to `A` as a chain of short ones -/

section Chain

/-- **SHORT PATHS**: any two elements of the group are joined, for every number `K` of steps, by a
chain of `K` steps between elements that are `c / K`-close for the function `s`. -/
def ShortPaths {G : Type*} [Group G] (s : G → ℝ) (c : ℝ) : Prop :=
  ∀ (v v' : G) (K : ℕ), 0 < K → ∃ w : ℕ → G, w 0 = v ∧ w K = v' ∧
    ∀ i < K, Close s (c / K) (w i) (w (i + 1))

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ}
  {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- THE EXCHANGE OF THE EFFECTIVE WEIGHT, from the exchange of the means: `V₀₀`, `V₁₀`, `V₀₁`, `V₁₁`
are four coarsest fields that agree off `A` and `B`; the first index is the choice next to `A`, the
second one the choice next to `B`. If the means of every function that reads cells next to `A`
differ by at most `E` for two fields that differ only next to `B`, the mixed difference of the
logarithm of the effective weight is at most `16 a₀ c |A| E`. -/
theorem abs_mixed_log_effWeight_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    (hT : 0 < T) (ha : 0 < a 0) {c : ℝ} (hc : 0 < c) (hpath : ShortPaths s c)
    {R : ℕ → ℕ} (hLR : Fits L R) {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty)
    (hAB : ∀ y ∈ A, y ∉ B) {s₀ S₀ : ℕ}
    {E : ℝ} (hE0 : 0 ≤ E) {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ)
    (hE : ∀ W W' : Link4D (side N L 0) → G, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) → ∀ f : (Cell N L T → G) → ℝ, Measurable f →
        (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
        (∀ x x' : Cell N L T → G, (∀ c, (towerCells R A B s₀ S₀ : Cells (Cell N L T)).tow c ≤
          (towerCells R A B s₀ S₀ : Cells (Cell N L T)).wide 0 → x c = x' c) → f x = f x') →
        |towerMean s β m a W f - towerMean s β m a W' f| ≤ E) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c * A.card) * E := by
  classical
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 (Finset.card_pos.2 hA)
  obtain ⟨C, hC⟩ : ∃ C, C = a 0 * (4 * A.card * c) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * C⌉₊ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hKC : 2 * C ≤ K := by
    rw [hK]
    push_cast
    linarith [Nat.le_ceil (2 * C)]
  choose w w0 wK wc using fun ℓ : Link4D (side N L 0) ↦ hpath (V₀₀ ℓ) (V₁₀ ℓ) K hK0
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Link4D (side N L 0) → G,
      ∀ i ℓ, W i ℓ = if ℓ.1 ∈ A then w ℓ i else V₀₀ ℓ :=
    ⟨fun i ℓ ↦ if ℓ.1 ∈ A then w ℓ i else V₀₀ ℓ, fun _ _ ↦ rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W' : ℕ → Link4D (side N L 0) → G,
      ∀ i ℓ, W' i ℓ = if ℓ.1 ∈ A then w ℓ i else V₀₁ ℓ :=
    ⟨fun i ℓ ↦ if ℓ.1 ∈ A then w ℓ i else V₀₁ ℓ, fun _ _ ↦ rfl⟩
  have wA : ∀ i ℓ, ℓ.1 ∈ A → W i ℓ = w ℓ i := fun i ℓ h ↦ (hW i ℓ).trans (ite_eq_left h)
  have wO : ∀ i ℓ, ℓ.1 ∉ A → W i ℓ = V₀₀ ℓ := fun i ℓ h ↦ (hW i ℓ).trans (ite_eq_right h)
  have wA' : ∀ i ℓ, ℓ.1 ∈ A → W' i ℓ = w ℓ i := fun i ℓ h ↦ (hW' i ℓ).trans (ite_eq_left h)
  have wO' : ∀ i ℓ, ℓ.1 ∉ A → W' i ℓ = V₀₁ ℓ := fun i ℓ h ↦ (hW' i ℓ).trans (ite_eq_right h)
  have b0 : W 0 = V₀₀ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA 0 ℓ h, w0]
    · exact wO 0 ℓ h
  have bK : W K = V₁₀ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA K ℓ h, wK]
    · rw [wO K ℓ h, h1 ℓ h]
  have b0' : W' 0 = V₀₁ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA' 0 ℓ h, w0, h2 ℓ (hAB _ h)]
    · exact wO' 0 ℓ h
  have bK' : W' K = V₁₁ := by
    funext ℓ
    by_cases h : ℓ.1 ∈ A
    · rw [wA' K ℓ h, wK, h2' ℓ (hAB _ h)]
    · rw [wO' K ℓ h, h1' ℓ h]
  have sB : ∀ i ℓ, ℓ.1 ∉ B → W' i ℓ = W i ℓ := by
    intro i ℓ hB
    by_cases h : ℓ.1 ∈ A
    · rw [wA' i ℓ h, wA i ℓ h]
    · rw [wO' i ℓ h, wO i ℓ h, h2 ℓ hB]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ i, F i = Real.log (effWeight s β m a T (W i)) -
      Real.log (effWeight s β m a T (W' i)) := ⟨fun i ↦ Real.log (effWeight s β m a T (W i)) -
    Real.log (effWeight s β m a T (W' i)), fun _ ↦ rfl⟩
  have step : ∀ i ∈ Finset.range K, |F (i + 1) - F i| ≤ 4 * (C / K) * E := by
    intro i hi
    have k1 := effWeight_step (T := T) hs β m a hT ha hLR hA hAB (s₀ := s₀) (S₀ := S₀)
      (ε := c / K) (E := E) (V₀ := W i) (V₁ := W (i + 1)) (V₀' := W' i) (V₁' := W' (i + 1))
      (div_pos hc hKr) (fun ℓ h ↦ by rw [wO _ ℓ h, wO _ ℓ h])
      (fun ℓ h ↦ by rw [wO' _ ℓ h, wO' _ ℓ h]) (fun ℓ h ↦ sB i ℓ h) (fun ℓ h ↦ sB (i + 1) ℓ h)
      (fun ℓ h ↦ by
        rw [wA _ ℓ h, wA _ ℓ h]
        exact wc ℓ i (Finset.mem_range.1 hi))
      (hE (W i) (W' i) (fun ℓ h _ ↦ wO i ℓ h) fun ℓ h ↦ sB i ℓ h)
    have e1 : a 0 * (4 * A.card * (c / K)) = C / K := by
      rw [hC]
      ring
    rw [e1] at k1
    have e2 : F (i + 1) - F i = (Real.log (effWeight s β m a T (W (i + 1))) -
        Real.log (effWeight s β m a T (W i))) - (Real.log (effWeight s β m a T (W' (i + 1))) -
          Real.log (effWeight s β m a T (W' i))) := by
      rw [hF, hF]
      ring
    rw [e2]
    refine k1.trans (mul_le_mul_of_nonneg_right ?_ hE0)
    have e3 : 0 ≤ C / K := (div_pos hC0 hKr).le
    have e4 : 2 * (C / K) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one hKr).2 hKC
    have e5 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * (C / K))
      (abs_le.2 ⟨by linarith, e4⟩))).2
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (C / K))] at e5
    linarith
  have tot : |F K - F 0| ≤ 4 * C * E := by
    rw [← Finset.sum_range_sub F K]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e7 : (K : ℝ) * (C / K) = C := mul_div_cancel₀ C hKr.ne'
    linear_combination 4 * E * e7
  rw [hF, hF, b0, bK, b0', bK'] at tot
  have e6 : Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀) =
        -((Real.log (effWeight s β m a T V₁₀) - Real.log (effWeight s β m a T V₁₁)) -
          (Real.log (effWeight s β m a T V₀₀) - Real.log (effWeight s β m a T V₀₁))) := by ring
  rw [e6, abs_neg]
  refine tot.trans (le_of_eq ?_)
  rw [hC]
  ring

/-- **THE EFFECTIVE WEIGHT OF THE COARSEST FIELD SPLITS ACROSS A CLEAN LAYER.** `T` block steps
with random frames over Wilson's weight at the coupling `β`, the step `j` with the side `L j`, the
sharpnesses `m j` and `a j` and the radius `R j`; `effWeight` is the integral over all finer links
and all frames. Four coarsest fields agree off `A` and `B`, and off `A` and `B` they are one field
`V₀₀`. At every coarsest field that is `V₀₀` there, rough places are rare at every outside, and the
far field is forgotten in one ball, at every level `i`, with numbers of at most `θ i ^ 3`. Then the
mixed difference of the logarithm of the effective weight falls exponentially with the distance of
`A` and `B`, at a rate that reads the first step alone. -/
theorem effWeight_exchange {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) {R : ℕ → ℕ}
    (hLR : Fits L R) (hN : 2 ≤ N 0) (hT : 0 < T) (ha : 0 < a 0) {c : ℝ} (hc : 0 < c)
    (hpath : ShortPaths s c) {A B : Finset (Site4D (side N L 0))} (hA : A.Nonempty)
    {V₀₀ V₁₀ V₀₁ V₁₁ : Link4D (side N L 0) → G}
    (h1 : ∀ ℓ, ℓ.1 ∉ A → V₁₀ ℓ = V₀₀ ℓ) (h1' : ∀ ℓ, ℓ.1 ∉ A → V₁₁ ℓ = V₀₁ ℓ)
    (h2 : ∀ ℓ, ℓ.1 ∉ B → V₀₁ ℓ = V₀₀ ℓ) (h2' : ∀ ℓ, ℓ.1 ∉ B → V₁₁ ℓ = V₁₀ ℓ) {s₀ S₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (hS₀ : s₀ ≤ S₀) {cl : Cell N L T → Set (Cell N L T → G)}
    (hcm : ∀ c, MeasurableSet (cl c))
    (hcr : ∀ c, ReadOff (X := fun _ : Cell N L T ↦ G) ((towerCells R A B s₀ S₀).reads c) (cl c))
    {p q : ℕ → ℝ≥0∞} {θ : ℕ → ℝ≥0}
    (hr : ∀ W : Link4D (side N L 0) → G, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      RareAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G) cl
        (towerWeight s β m a W) q)
    (hf : ∀ W W' : Link4D (side N L 0) → G, (∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W ℓ = V₀₀ ℓ) →
      (∀ ℓ, ℓ.1 ∉ B → W' ℓ = W ℓ) →
        ForgetsAt (X := fun _ : Cell N L T ↦ G) (towerCells R A B s₀ S₀) (fun _ ↦ probHaar G) cl
          (towerWeight s β m a W) (towerWeight s β m a W') p)
    (hp : ∀ i, p i ≤ (θ i : ℝ≥0∞) ^ 3) (hq : ∀ i, q i ≤ (θ i : ℝ≥0∞) ^ 3) (hθ1 : ∀ i, θ i ≤ 1)
    (hθ : ∀ i, 16 * (kidsNumber L R (i / 3) : ℝ≥0) * matesNumber R S₀ 1 ((i + 1) / 3) *
      θ (i + 1) ^ 2 ≤ θ i) {n : ℕ}
    (hAB : ∀ b ∈ B, ∀ a' ∈ A, (n + 1) * stride L R S₀ + margin L R S₀ <
      dist (place N L 0 a') (place N L 0 b)) :
    |Real.log (effWeight s β m a T V₁₁) - Real.log (effWeight s β m a T V₁₀) -
      Real.log (effWeight s β m a T V₀₁) + Real.log (effWeight s β m a T V₀₀)| ≤
        16 * (a 0 * c * A.card) * towerBound R S₀ θ A.card n := by
  have hdis : ∀ y ∈ A, y ∉ B := by
    intro y hy hy'
    have h := hAB y hy' y hy
    rw [dist_self] at h
    have h3 : 0 ≤ (n + 1) * stride L R S₀ + margin L R S₀ := by
      unfold stride margin
      positivity
    exact absurd h (not_lt.2 h3)
  have hb : 0 ≤ towerBound R S₀ θ A.card n := by
    unfold towerBound
    positivity
  refine abs_mixed_log_effWeight_le hs β m a hT ha hc hpath hLR hA hdis (s₀ := s₀) (S₀ := S₀)
    hb h1 h1' h2 h2' fun W W' hW hW' f hfm hf0 hf1 hfr ↦ ?_
  have hW2 : ∀ ℓ, ℓ.1 ∉ A → ℓ.1 ∉ B → W' ℓ = V₀₀ ℓ := fun ℓ hℓ hℓ' ↦
    (hW' ℓ hℓ').trans (hW ℓ hℓ hℓ')
  have hWs : ∀ ℓ, ℓ.1 ∉ B → W ℓ = W' ℓ := fun ℓ hℓ ↦ (hW' ℓ hℓ).symm
  exact tower_exchange hs β m a hLR hN hT hA hWs hs₀ hS₀ hcm hcr (hr W hW) (hr W' hW2)
    (hf W W' hW hW') (hf W' W hW2 hWs) hp hq hθ1 hθ hAB hfm hf0 hf1 hfr

end Chain

/-! ## 6. Short paths in SU(2) -/

section Quaternions

/-- The point at the time `t` of the circle through the unit and the imaginary unit `n`. -/
def circ (n : ℍ) (t : ℝ) : ℍ := Real.cos t • (1 : ℍ) + Real.sin t • n

theorem sq_norm_parts (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem sq_norm_circ_sub {n : ℍ} (hn : ‖n‖ = 1) (h0 : n.re = 0) (t t' : ℝ) :
    ‖circ n t - circ n t'‖ ^ 2 = 2 - 2 * Real.cos (t - t') := by
  have h1 := sq_norm_parts n
  rw [hn, h0] at h1
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 := Real.sin_sq_add_cos_sq t'
  rw [sq_norm_parts, Real.cos_sub]
  unfold circ
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul,
    h0]
  linear_combination h2 + h3 - (Real.sin t - Real.sin t') ^ 2 * h1

theorem norm_circ {n : ℍ} (hn : ‖n‖ = 1) (h0 : n.re = 0) (t : ℝ) : ‖circ n t‖ = 1 := by
  have h1 := sq_norm_parts n
  rw [hn, h0] at h1
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 : ‖circ n t‖ ^ 2 = 1 := by
    rw [sq_norm_parts]
    unfold circ
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, smul_eq_mul,
      h0]
    linear_combination h2 - Real.sin t ^ 2 * h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

theorem norm_circ_sub_le {n : ℍ} (hn : ‖n‖ = 1) (h0 : n.re = 0) {t t' : ℝ} (h : t' ≤ t) :
    ‖circ n t - circ n t'‖ ≤ t - t' := by
  refine (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.2 h)).1 ?_
  rw [sq_norm_circ_sub hn h0]
  linarith [Real.one_sub_sq_div_two_le_cos (x := t - t')]

/-- The parts of a point of such a circle. -/
theorem circ_parts (n : ℍ) (t : ℝ) : (circ n t).re = Real.cos t + Real.sin t * n.re ∧
    (circ n t).imI = Real.sin t * n.imI ∧ (circ n t).imJ = Real.sin t * n.imJ ∧
      (circ n t).imK = Real.sin t * n.imK := by
  unfold circ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one]
  · simp only [Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imI_one, smul_eq_mul, mul_zero,
      zero_add]
  · simp only [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_one, smul_eq_mul, mul_zero,
      zero_add]
  · simp only [Quaternion.imK_add, Quaternion.imK_smul, Quaternion.imK_one, smul_eq_mul, mul_zero,
      zero_add]

/-- The imaginary quaternion with three given parts. -/
def imag (x y z : ℝ) : ℍ := ⟨0, x, y, z⟩

/-- Three numbers are the parts of a multiple of an imaginary quaternion of norm one. -/
theorem exists_imag {r x y z : ℝ} (h : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ n : ℍ, ‖n‖ = 1 ∧ n.re = 0 ∧ r * n.imI = x ∧ r * n.imJ = y ∧ r * n.imK = z := by
  have key : ∀ u v w : ℝ, u ^ 2 + v ^ 2 + w ^ 2 = 1 → ‖imag u v w‖ = 1 := by
    intro u v w h1
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq_norm_parts]
    change (0 : ℝ) ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 = 1
    linarith
  by_cases h0 : r = 0
  · rw [h0] at h
    have i1 : x = 0 := (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg y, sq_nonneg z]) (sq_nonneg _))
    have i2 : y = 0 := (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg x, sq_nonneg z]) (sq_nonneg _))
    have i3 : z = 0 := (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg _))
    exact ⟨imag 1 0 0, key 1 0 0 (by norm_num), rfl, by rw [h0, zero_mul, i1],
      by rw [h0, zero_mul, i2], by rw [h0, zero_mul, i3]⟩
  · refine ⟨imag (r⁻¹ * x) (r⁻¹ * y) (r⁻¹ * z), key _ _ _ ?_, rfl, mul_inv_cancel_left₀ h0 x,
      mul_inv_cancel_left₀ h0 y, mul_inv_cancel_left₀ h0 z⟩
    have h5 : r⁻¹ ^ 2 * r ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
    rw [h] at h5
    linear_combination h5

/-- Every unit quaternion lies on such a circle, at a time between zero and `π`. -/
theorem exists_circ {p : ℍ} (hp : ‖p‖ = 1) :
    ∃ (n : ℍ) (t : ℝ), ‖n‖ = 1 ∧ n.re = 0 ∧ 0 ≤ t ∧ t ≤ Real.pi ∧ circ n t = p := by
  have h1 := sq_norm_parts p
  rw [hp, one_pow] at h1
  have h2 : p.re ^ 2 ≤ 1 := by linarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK]
  have h3 : |p.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h2)
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have hr2 : √(1 - p.re ^ 2) ^ 2 = p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.2 h2)]
    linarith
  obtain ⟨n, hn, h0, i1, i2, i3⟩ := exists_imag hr2
  obtain ⟨c1, c2, c3, c4⟩ := circ_parts n (Real.arccos p.re)
  rw [Real.cos_arccos h4 h5, h0, mul_zero, add_zero] at c1
  rw [Real.sin_arccos, i1] at c2
  rw [Real.sin_arccos, i2] at c3
  rw [Real.sin_arccos, i3] at c4
  exact ⟨n, Real.arccos p.re, hn, h0, Real.arccos_nonneg _, Real.arccos_le_pi _,
    Quaternion.ext _ _ c1 c2 c3 c4⟩

/-- **SU(2) HAS SHORT PATHS** for the real trace, with the constant `2 π`: the arcs of its great
circles. -/
theorem su2_shortPaths : ShortPaths (charPlaq SU2Group su2FundRep) (2 * Real.pi) := by
  intro v v' K hK
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hv0 : quat v ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
  have hp : ‖(quat v)⁻¹ * quat v'‖ = 1 := by
    rw [norm_mul, norm_inv, norm_quat, norm_quat, inv_one, one_mul]
  obtain ⟨n, t, hn, h0, ht0, htp, hcirc⟩ := exists_circ hp
  have hq : ∀ i : ℕ, ‖quat v * circ n (i * (t / K))‖ = 1 := fun i ↦ by
    rw [norm_mul, norm_quat, norm_circ hn h0, one_mul]
  choose g hg using fun i ↦ exists_quat_eq (hq i)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → SU2Group, ∀ i, w i = if i = 0 then v else if i = K then v' else g i :=
    ⟨fun i ↦ if i = 0 then v else if i = K then v' else g i, fun _ ↦ rfl⟩
  have hwq : ∀ i, quat (w i) = quat v * circ n (i * (t / K)) := by
    intro i
    rw [hw]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, hi, Nat.cast_zero, zero_mul]
      unfold circ
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, mul_one]
    · rw [ite_eq_right hi]
      by_cases hi' : i = K
      · rw [ite_eq_left hi', hi', mul_div_cancel₀ t hKr.ne', hcirc, ← mul_assoc,
          mul_inv_cancel₀ hv0, one_mul]
      · rw [ite_eq_right hi']
        exact hg i
  refine ⟨w, by rw [hw]; exact ite_eq_left rfl, by
    rw [hw, ite_eq_right hK.ne']
    exact ite_eq_left rfl, fun i _ x ↦ ?_⟩
  have hre : ∀ y : SU2Group, charPlaq SU2Group su2FundRep y = 2 * (quat y).re := fun y ↦ by
    change charPlaq SU2Group su2FundRep y = 2 * (charPlaq SU2Group su2FundRep y / 2)
    ring
  have hstep : ‖quat (w (i + 1)) - quat (w i)‖ ≤ Real.pi / K := by
    rw [hwq, hwq, ← mul_sub, norm_mul, norm_quat, one_mul]
    have h3 : (i : ℝ) * (t / K) ≤ ((i + 1 : ℕ) : ℝ) * (t / K) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg ht0 hKr.le)
      push_cast
      linarith
    refine (norm_circ_sub_le hn h0 h3).trans ?_
    have h4 : ((i + 1 : ℕ) : ℝ) * (t / K) - i * (t / K) = t / K := by
      push_cast
      ring
    rw [h4]
    exact div_le_div_of_nonneg_right htp hKr.le
  have hinv : ‖quat (w (i + 1))⁻¹ - quat (w i)⁻¹‖ = ‖quat (w (i + 1)) - quat (w i)‖ := by
    have n1 : quat (w (i + 1)) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
    have n2 : quat (w i) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_quat]; exact one_ne_zero)
    rw [quat_inv, quat_inv, inv_sub_inv' n1 n2, norm_mul, norm_mul, norm_inv, norm_inv, norm_quat,
      norm_quat, inv_one, one_mul, mul_one, norm_sub_rev]
  have h5 : charPlaq SU2Group su2FundRep (x * (w (i + 1))⁻¹) -
      charPlaq SU2Group su2FundRep (x * (w i)⁻¹) =
        2 * (quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)).re := by
    rw [hre, hre, quat_mul, quat_mul, mul_sub, Quaternion.re_sub]
    ring
  have h6 : |(quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)).re| ≤ Real.pi / K := by
    refine (abs_le_of_sq_le_sq ?_ (norm_nonneg
      (quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)))).trans (le_of_eq_of_le ?_ hstep)
    · rw [sq_norm_parts]
      linarith [sq_nonneg (quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)).imI,
        sq_nonneg (quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)).imJ,
        sq_nonneg (quat x * (quat (w (i + 1))⁻¹ - quat (w i)⁻¹)).imK]
    · rw [norm_mul, norm_quat, one_mul, hinv]
  rw [h5, abs_mul, abs_of_pos (zero_lt_two' ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h6 zero_le_two

end Quaternions

end

end Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D
