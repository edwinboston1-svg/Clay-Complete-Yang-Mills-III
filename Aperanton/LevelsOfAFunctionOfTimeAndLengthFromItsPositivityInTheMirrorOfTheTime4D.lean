/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D
import Aperanton.OffDiagEuclideanForm4D

/-!
# The levels of a function of a time and a length from its positivity in the mirror of the time
(`Aperanton.LevelsOfAFunctionOfTimeAndLengthFromItsPositivityInTheMirrorOfTheTime4D`)

Root 2485 proves that a function of one separation that is a sum over levels in two mirrors, the
mirror of the time and that mirror turned by an eighth of the circle, depends on the distance
alone (`round_of_two_mirrors`). It takes the two sums over levels as hypotheses, the structure
`Levels`. Here a sum over levels is concluded from the positivity that a mirror gives, so that
the roundness follows from two positivities.

## What it proves

1. **The levels from the positivity** (`levels_of_mirrorPositive`). Let `S` be a real function of
   a time and a length that is positive in the mirror of the time (for all points `(t i, x i)` of
   positive time and all real `c i`, the sum of `c i * c j * S (t i + t j) (x j - x i)` is not
   negative), even in the length, continuous at every point of positive time, and bounded on the
   axis away from the time zero. Then there is an s-finite measure `ρ` on the plane of an energy
   and a momentum with `Levels S ρ`: the energy is not negative almost everywhere, `e^{-ε w₁}` is
   integrable for every `ε > 0`, and `S t x` is the integral of `e^{-w₁ t + i w₂ x}` for every
   `t > 0` and every `x`.
2. **The round function from two positivities** (`round_of_two_positivities`). If `S` and `S`
   turned by an eighth of the circle (`eighth S`) are both positive in the mirror of the time in
   that sense, `S` is unchanged by the quarter turn and even in the length, and
   `S t 0 ≤ C t^{-p}` for `0 < t ≤ 1` with `p < 8`, then `S t x` depends on `t² + x²` alone.
3. **A control** (`mirrorPositive_exp`). The function `e^{-t}` of the time alone is positive in
   the mirror of the time in that sense.

## From which hypotheses

Point 1 takes the four clauses of `MirrorPositive` and nothing else: no measure, no Hilbert space
and no operator is a hypothesis. Point 2 takes them for `S` and for `eighth S`, and the three
hypotheses of `round_of_two_mirrors` of root 2485 on `S` itself. Point 3 takes none.

## The constants at the values the hypotheses force

No constant enters. The bound `B` of the fourth clause is used only to bound the shift of the
time on the form; no statement names it.

## The controls

`mirrorPositive_exp` is an instance of the hypothesis. The fourth clause cannot be dropped: the
function `e^{t}` of the time alone satisfies the first three (its sum is a square), and no
measure with an energy that is not negative reads it, since the integral of `e^{-w₁ t}` does not
increase with `t`. The second clause is used for the symmetry of the form: the first clause is
stated for real `c i`, which sees only the even part.

## The field it works towards

The midpoint clause of the second premise at two points (the second conjunct of
`CoverAnnulusOrdersLayer2AHyp`, root 2371; `InvariantLimits` of root 2507 at two points). A limit
of the two-point functions of the rungs, summed over the two other directions against a test
function, is positive in the mirror of the time, which is exact at every rung, and in the mirror
of two exchanged directions, which root 2497 gives with a loss that fades; by this module it is
round with no hypothesis on levels.

## The row

Root 2485 takes `Levels` as a hypothesis, twice. Root 2515 (`Motion`, `OneMirror`) builds the
datum of a kernel with a motion in the time and a motion along the first axis, for functions of
the finite lists of labelled places, and asks the positivity over all pairs of words and the
growth of the chains of insertions at every order. Here the function is a function of ONE
separation, the positivity asked is its own, and the conclusion is `Levels`: no function of more
than two points and no bound on chains of insertions is a hypothesis. No statement of the library
concludes `Levels` (a search of every module for the name, 2026-12-24).

## The proofs

On the finite real combinations of points of positive time, with one more coordinate for the
vacuum, the kernel `S (t_a + t_b) (x_b - x_a)` is a symmetric form that is not negative; the shift
of the time is symmetric for it and bounded. This is a datum of root 72 (`OSData`). The moves in
the length preserve the form and commute with the shift, so they act by `osSymmOp`; they are
strongly continuous because `S` is continuous. Root 141 gives the laws of the translations of
space and time, root 152 the measure of the momenta of a vector, and root 161 its Euclidean form:
for the vector of a point `a` and `τ > 0`, `S (2 t_a + τ) y` is the integral of
`e^{-τ q₀} e^{-i q₁ y}` against the measure of the vector. The measure of the point shifted in
time by `s` is the measure of the point with the density `e^{-2 s q₀}` (the uniqueness of root
152), so ONE measure, the measure of the point at the time `1/2` with the density `e^{q₀}`, reads
`S` at every positive time.

## The names it supplies

`MirrorPositive`, `mirrorPositive_exp`, `Spot`, `spotKer`, `onward`, `aside`, `spotKer_comm`,
`spotKer_onward`, `spotKer_aside`, `onward_zero`, `onward_add`, `aside_zero`, `aside_add`,
`aside_onward`, `spotForm`, `spotForm_single`, `spotForm_mapDomain`, `spotForm_apply`,
`spotForm_mapDomain_right`, `spotForm_symm`, `spotForm_nonneg`, `spotForm_onward`,
`spotForm_aside`, `spotKer_abs_le`, `fullForm`, `fullForm_apply`, `onwardLin`, `onwardLin_fst`,
`onwardLin_snd`, `onwardLin_zero`, `onwardLin_add`, `onwardLin_vac`, `asideLin`, `asideLin_fst`,
`asideLin_snd`, `asideLin_zero`, `asideLin_add`, `asideLin_vac`, `asideLin_onwardLin`,
`fullForm_symm`, `fullForm_nonneg`, `fullForm_vac`, `fullForm_onward`, `fullForm_aside`,
`fullForm_onward_bdd`, `mirrorDatum`, `spotKer_onward_tendsto`, `mirrorDatum_cont`, `asideOp`,
`asideOp_embed`, `asideOp_zero`, `asideOp_add`, `norm_asideOp`, `asideOp_vacuum`,
`asideOp_commute_semigroup`, `asideOp_commute_realTime`, `lipschitz_asideOp`,
`spotKer_aside_tendsto`, `fullForm_aside_tendsto`, `asideOp_tendsto_zero`,
`continuous_asideOp_apply`, `mirror_spaceRep`, `mirrorLaws`, `spotVec`, `spotVec_inner`,
`spotVec_onward`, `spotVec_aside`, `stOp_spaceVec_mirror`, `minkowski_spaceVec_mirror`,
`spot_reads`, `expDens`, `measurable_expDens`, `expDens_lt_top`, `expDens_toReal`,
`ae_energy_nonneg`, `integrable_exp_energy`, `semigroup_twice`, `semigroup_realTime`,
`semigroup_stOp`, `momentum_onward`, `baseSpot`, `onward_small`, `levelMeasure`,
`sFinite_levelMeasure`, `levelMeasure_eq`, `level_integrand`, `levelMeasure_up`,
`levelMeasure_fin`, `levelMeasure_reads`, `levels_of_mirrorPositive`,
`round_of_two_positivities`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Aperanton.LevelsFromMirror4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.OSRealTime Aperanton.OffDiagOSDatum

noncomputable section

/-! ## The hypothesis -/

section Hypothesis

/-- **POSITIVE IN THE MIRROR OF THE TIME.** A real function `S` of a time and a length: the sum
over the pairs of a point of positive time and a mirrored point is not negative, `S` is even in
the length, continuous at every point of positive time, and bounded on the axis away from the
time zero. -/
structure MirrorPositive (S : ℝ → ℝ → ℝ) : Prop where
  /-- the sum over the pairs of a point and a mirrored point is not negative -/
  pos : ∀ (n : ℕ) (t x c : Fin n → ℝ), (∀ i, 0 < t i) →
    0 ≤ ∑ i, ∑ j, c i * c j * S (t i + t j) (x j - x i)
  /-- even in the length, at positive times -/
  even : ∀ t : ℝ, 0 < t → ∀ x : ℝ, S t (-x) = S t x
  /-- continuous at every point of positive time -/
  cont : ∀ t : ℝ, 0 < t → ∀ x : ℝ, ContinuousAt (fun p : ℝ × ℝ ↦ S p.1 p.2) (t, x)
  /-- bounded on the axis away from the time zero -/
  bdd : ∀ t₀ : ℝ, 0 < t₀ → ∃ B : ℝ, ∀ t : ℝ, t₀ ≤ t → S t 0 ≤ B

/-- **A CONTROL.** The function `e^{-t}` of the time alone is positive in the mirror of the
time. -/
theorem mirrorPositive_exp : MirrorPositive (fun t _ ↦ Real.exp (-t)) where
  pos := fun _ t _ c _ ↦ by
    have h : ∑ i, ∑ j, c i * c j * Real.exp (-(t i + t j)) =
        (∑ i, c i * Real.exp (-(t i))) * ∑ j, c j * Real.exp (-(t j)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_add, Real.exp_add]
      ring
    change 0 ≤ ∑ i, ∑ j, c i * c j * Real.exp (-(t i + t j))
    rw [h]
    exact mul_self_nonneg _
  even := fun _ _ _ ↦ rfl
  cont := fun _ _ _ ↦ by
    have h : Continuous fun p : ℝ × ℝ ↦ Real.exp (-p.1) :=
      Real.continuous_exp.comp continuous_fst.neg
    exact h.continuousAt
  bdd := fun t₀ ht₀ ↦ ⟨1, fun t ht ↦ by
    have h : -t ≤ 0 := by linarith
    exact Real.exp_le_one_iff.mpr h⟩

end Hypothesis

/-! ## The points of positive time and their kernel -/

section Spots

/-- A point of positive time: a time and a length. -/
abbrev Spot : Type := {a : ℝ × ℝ // 0 < a.1}

/-- The kernel of two points: the function at the sum of the times and the difference of the
lengths. -/
def spotKer (S : ℝ → ℝ → ℝ) (a b : Spot) : ℝ := S (a.1.1 + b.1.1) (b.1.2 - a.1.2)

/-- A point, later by `|t|`. -/
def onward (t : ℝ) (a : Spot) : Spot :=
  ⟨(a.1.1 + |t|, a.1.2), add_pos_of_pos_of_nonneg a.2 (abs_nonneg t)⟩

/-- A point, moved in the length by `y`. -/
def aside (y : ℝ) (a : Spot) : Spot := ⟨(a.1.1, a.1.2 + y), a.2⟩

theorem spotKer_comm {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a b : Spot) :
    spotKer S a b = spotKer S b a := by
  have h := hS.even (b.1.1 + a.1.1) (add_pos b.2 a.2) (a.1.2 - b.1.2)
  rw [neg_sub] at h
  have e : a.1.1 + b.1.1 = b.1.1 + a.1.1 := add_comm _ _
  change S (a.1.1 + b.1.1) (b.1.2 - a.1.2) = S (b.1.1 + a.1.1) (a.1.2 - b.1.2)
  rw [e]
  exact h

theorem spotKer_onward (S : ℝ → ℝ → ℝ) (t : ℝ) (a b : Spot) :
    spotKer S (onward t a) b = spotKer S a (onward t b) := by
  have e : a.1.1 + |t| + b.1.1 = a.1.1 + (b.1.1 + |t|) := by ring
  change S (a.1.1 + |t| + b.1.1) (b.1.2 - a.1.2) = S (a.1.1 + (b.1.1 + |t|)) (b.1.2 - a.1.2)
  rw [e]

theorem spotKer_aside (S : ℝ → ℝ → ℝ) (y : ℝ) (a b : Spot) :
    spotKer S (aside y a) (aside y b) = spotKer S a b := by
  have e : b.1.2 + y - (a.1.2 + y) = b.1.2 - a.1.2 := by ring
  change S (a.1.1 + b.1.1) (b.1.2 + y - (a.1.2 + y)) = S (a.1.1 + b.1.1) (b.1.2 - a.1.2)
  rw [e]

theorem onward_zero : onward 0 = id := by
  funext a
  refine Subtype.ext (Prod.ext ?_ rfl)
  change a.1.1 + |(0 : ℝ)| = a.1.1
  rw [abs_zero, add_zero]

theorem onward_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    onward (s + t) = onward s ∘ onward t := by
  funext a
  refine Subtype.ext (Prod.ext ?_ rfl)
  change a.1.1 + |s + t| = a.1.1 + |t| + |s|
  rw [abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (add_nonneg hs ht)]
  ring

theorem aside_zero : aside 0 = id := by
  funext a
  refine Subtype.ext (Prod.ext rfl ?_)
  change a.1.2 + 0 = a.1.2
  rw [add_zero]

theorem aside_add (y y' : ℝ) : aside (y + y') = aside y ∘ aside y' := by
  funext a
  refine Subtype.ext (Prod.ext rfl ?_)
  change a.1.2 + (y + y') = a.1.2 + y' + y
  ring

theorem aside_onward (y t : ℝ) : aside y ∘ onward t = onward t ∘ aside y :=
  funext fun _ ↦ rfl

end Spots

/-! ## The form on the finite combinations of points -/

section Form

/-- The form of the kernel on the finite real combinations of points. -/
def spotForm (S : ℝ → ℝ → ℝ) : (Spot →₀ ℝ) →ₗ[ℝ] (Spot →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a : Spot ↦
    Finsupp.linearCombination ℝ fun b : Spot ↦ spotKer S a b

theorem spotForm_single (S : ℝ → ℝ → ℝ) (a b : Spot) (r s : ℝ) :
    spotForm S (Finsupp.single a r) (Finsupp.single b s) = r * s * spotKer S a b := by
  unfold spotForm
  rw [Finsupp.linearCombination_single, LinearMap.smul_apply, Finsupp.linearCombination_single,
    smul_eq_mul, smul_eq_mul]
  ring

theorem spotForm_mapDomain (S : ℝ → ℝ → ℝ) (σ τ : Spot → Spot) (f g : Spot →₀ ℝ) :
    spotForm S (Finsupp.mapDomain σ f) (Finsupp.mapDomain τ g) =
      ∑ a ∈ f.support, ∑ b ∈ g.support, f a * g b * spotKer S (σ a) (τ b) := by
  unfold spotForm
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.smul_apply, Function.comp_apply, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_eq_mul, Function.comp_apply]
  ring

theorem spotForm_apply (S : ℝ → ℝ → ℝ) (f g : Spot →₀ ℝ) :
    spotForm S f g = ∑ a ∈ f.support, ∑ b ∈ g.support, f a * g b * spotKer S a b := by
  have h := spotForm_mapDomain S id id f g
  rw [Finsupp.mapDomain_id, Finsupp.mapDomain_id] at h
  exact h

theorem spotForm_mapDomain_right (S : ℝ → ℝ → ℝ) (τ : Spot → Spot) (f g : Spot →₀ ℝ) :
    spotForm S f (Finsupp.mapDomain τ g) =
      ∑ a ∈ f.support, ∑ b ∈ g.support, f a * g b * spotKer S a (τ b) := by
  have h := spotForm_mapDomain S id τ f g
  rw [Finsupp.mapDomain_id] at h
  exact h

theorem spotForm_symm {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (f g : Spot →₀ ℝ) :
    spotForm S f g = spotForm S g f := by
  rw [spotForm_apply S f g, spotForm_apply S g f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [spotKer_comm hS a b]
  ring

/-- The form is not negative: the first clause of the hypothesis, at the points of the support. -/
theorem spotForm_nonneg {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (f : Spot →₀ ℝ) :
    0 ≤ spotForm S f f := by
  rw [spotForm_apply]
  let e := f.support.equivFin
  have hpos := hS.pos f.support.card (fun p ↦ (e.symm p).1.1.1) (fun p ↦ (e.symm p).1.1.2)
    (fun p ↦ f (e.symm p).1) (fun p ↦ (e.symm p).1.2)
  have hin : ∀ a : Spot,
      ∑ q : Fin f.support.card, f a * f (e.symm q).1 * spotKer S a (e.symm q).1 =
        ∑ b ∈ f.support, f a * f b * spotKer S a b := by
    intro a
    rw [← Finset.sum_coe_sort f.support (fun b ↦ f a * f b * spotKer S a b)]
    exact Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
  have hre : ∑ p : Fin f.support.card, ∑ q : Fin f.support.card,
      f (e.symm p).1 * f (e.symm q).1 * spotKer S (e.symm p).1 (e.symm q).1 =
        ∑ a ∈ f.support, ∑ b ∈ f.support, f a * f b * spotKer S a b := by
    rw [← Finset.sum_coe_sort f.support
      (fun a ↦ ∑ b ∈ f.support, f a * f b * spotKer S a b)]
    refine Fintype.sum_equiv e.symm _ _ (fun p ↦ ?_)
    exact hin (e.symm p).1
  rw [← hre]
  exact hpos

theorem spotForm_onward {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (t : ℝ) (f g : Spot →₀ ℝ) :
    spotForm S (Finsupp.mapDomain (onward t) f) g =
      spotForm S f (Finsupp.mapDomain (onward t) g) := by
  rw [spotForm_symm hS (Finsupp.mapDomain (onward t) f) g, spotForm_mapDomain_right,
    spotForm_mapDomain_right, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [spotKer_comm hS b (onward t a), spotKer_onward]
  ring

theorem spotForm_aside (S : ℝ → ℝ → ℝ) (y : ℝ) (f g : Spot →₀ ℝ) :
    spotForm S (Finsupp.mapDomain (aside y) f) (Finsupp.mapDomain (aside y) g) =
      spotForm S f g := by
  rw [spotForm_mapDomain, spotForm_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [spotKer_aside]

/-- The kernel of two points is at most the mean of their two diagonal values. -/
theorem spotKer_abs_le {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a b : Spot) :
    |spotKer S a b| ≤ (spotKer S a a + spotKer S b b) / 2 := by
  have h1 := spotForm_nonneg hS (Finsupp.single a 1 + Finsupp.single b 1)
  have h2 := spotForm_nonneg hS (Finsupp.single a 1 - Finsupp.single b 1)
  have hc := spotKer_comm hS b a
  simp only [map_add, LinearMap.add_apply, spotForm_single] at h1
  simp only [map_sub, LinearMap.sub_apply, spotForm_single] at h2
  rw [abs_le]
  constructor <;> linarith

end Form

/-! ## The form with the vacuum, the shift of the time and the move in the length -/

section FullForm

/-- The form on a number, for the vacuum, and a finite combination of points. -/
def fullForm (S : ℝ → ℝ → ℝ) : (ℝ × (Spot →₀ ℝ)) →ₗ[ℝ] (ℝ × (Spot →₀ ℝ)) →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ (Spot →₀ ℝ))
      (LinearMap.fst ℝ ℝ (Spot →₀ ℝ)) +
    (spotForm S).compl₁₂ (LinearMap.snd ℝ ℝ (Spot →₀ ℝ)) (LinearMap.snd ℝ ℝ (Spot →₀ ℝ))

theorem fullForm_apply (S : ℝ → ℝ → ℝ) (x y : ℝ × (Spot →₀ ℝ)) :
    fullForm S x y = x.1 * y.1 + spotForm S x.2 y.2 := rfl

/-- The shift of the time on the combinations: the vacuum stays, every point goes onward. -/
def onwardLin (t : ℝ) : (ℝ × (Spot →₀ ℝ)) →ₗ[ℝ] (ℝ × (Spot →₀ ℝ)) :=
  LinearMap.prodMap LinearMap.id (Finsupp.lmapDomain ℝ ℝ (onward t))

theorem onwardLin_fst (t : ℝ) (x : ℝ × (Spot →₀ ℝ)) : (onwardLin t x).1 = x.1 := rfl

theorem onwardLin_snd (t : ℝ) (x : ℝ × (Spot →₀ ℝ)) :
    (onwardLin t x).2 = Finsupp.mapDomain (onward t) x.2 := rfl

theorem onwardLin_zero (x : ℝ × (Spot →₀ ℝ)) : onwardLin 0 x = x := by
  refine Prod.ext rfl ?_
  rw [onwardLin_snd, onward_zero, Finsupp.mapDomain_id]

theorem onwardLin_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ × (Spot →₀ ℝ)) :
    onwardLin (s + t) x = onwardLin s (onwardLin t x) := by
  refine Prod.ext rfl ?_
  rw [onwardLin_snd, onwardLin_snd, onwardLin_snd, onward_add hs ht, Finsupp.mapDomain_comp]

theorem onwardLin_vac (t : ℝ) : onwardLin t ((1 : ℝ), (0 : Spot →₀ ℝ)) = (1, 0) := by
  refine Prod.ext rfl ?_
  change Finsupp.mapDomain (onward t) (0 : Spot →₀ ℝ) = 0
  exact Finsupp.mapDomain_zero

/-- The move in the length on the combinations: the vacuum stays, every point goes aside. -/
def asideLin (y : ℝ) : (ℝ × (Spot →₀ ℝ)) →ₗ[ℝ] (ℝ × (Spot →₀ ℝ)) :=
  LinearMap.prodMap LinearMap.id (Finsupp.lmapDomain ℝ ℝ (aside y))

theorem asideLin_fst (y : ℝ) (x : ℝ × (Spot →₀ ℝ)) : (asideLin y x).1 = x.1 := rfl

theorem asideLin_snd (y : ℝ) (x : ℝ × (Spot →₀ ℝ)) :
    (asideLin y x).2 = Finsupp.mapDomain (aside y) x.2 := rfl

theorem asideLin_zero (x : ℝ × (Spot →₀ ℝ)) : asideLin 0 x = x := by
  refine Prod.ext rfl ?_
  rw [asideLin_snd, aside_zero, Finsupp.mapDomain_id]

theorem asideLin_add (y y' : ℝ) (x : ℝ × (Spot →₀ ℝ)) :
    asideLin (y + y') x = asideLin y (asideLin y' x) := by
  refine Prod.ext rfl ?_
  rw [asideLin_snd, asideLin_snd, asideLin_snd, aside_add, Finsupp.mapDomain_comp]

theorem asideLin_vac (y : ℝ) : asideLin y ((1 : ℝ), (0 : Spot →₀ ℝ)) = (1, 0) := by
  refine Prod.ext rfl ?_
  change Finsupp.mapDomain (aside y) (0 : Spot →₀ ℝ) = 0
  exact Finsupp.mapDomain_zero

theorem asideLin_onwardLin (y t : ℝ) (x : ℝ × (Spot →₀ ℝ)) :
    asideLin y (onwardLin t x) = onwardLin t (asideLin y x) := by
  refine Prod.ext rfl ?_
  rw [asideLin_snd, onwardLin_snd, onwardLin_snd, asideLin_snd, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp, aside_onward]

theorem fullForm_symm {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (x y : ℝ × (Spot →₀ ℝ)) :
    fullForm S x y = fullForm S y x := by
  rw [fullForm_apply, fullForm_apply, spotForm_symm hS x.2 y.2, mul_comm x.1 y.1]

theorem fullForm_nonneg {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (x : ℝ × (Spot →₀ ℝ)) :
    0 ≤ fullForm S x x := by
  rw [fullForm_apply]
  exact add_nonneg (mul_self_nonneg _) (spotForm_nonneg hS x.2)

theorem fullForm_vac (S : ℝ → ℝ → ℝ) :
    fullForm S ((1 : ℝ), (0 : Spot →₀ ℝ)) (1, 0) = 1 := by
  simp [fullForm_apply]

theorem fullForm_onward {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (t : ℝ)
    (x y : ℝ × (Spot →₀ ℝ)) :
    fullForm S (onwardLin t x) y = fullForm S x (onwardLin t y) := by
  rw [fullForm_apply, fullForm_apply, onwardLin_fst, onwardLin_fst, onwardLin_snd, onwardLin_snd,
    spotForm_onward hS t x.2 y.2]

theorem fullForm_aside (S : ℝ → ℝ → ℝ) (y : ℝ) (x x' : ℝ × (Spot →₀ ℝ)) :
    fullForm S (asideLin y x) (asideLin y x') = fullForm S x x' := by
  rw [fullForm_apply, fullForm_apply, asideLin_fst, asideLin_fst, asideLin_snd, asideLin_snd,
    spotForm_aside]

/-- The shift of the time is bounded for the form: the fourth clause of the hypothesis. -/
theorem fullForm_onward_bdd {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (x : ℝ × (Spot →₀ ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {t : ℝ}, 0 ≤ t → fullForm S (onwardLin t x) (onwardLin t x) ≤ M := by
  have hB : ∀ a : Spot, ∃ B : ℝ, ∀ t : ℝ, spotKer S (onward t a) (onward t a) ≤ B := fun a ↦ by
    obtain ⟨B, hB⟩ := hS.bdd (a.1.1 + a.1.1) (add_pos a.2 a.2)
    refine ⟨B, fun t ↦ ?_⟩
    have ht := abs_nonneg t
    have h := hB (a.1.1 + |t| + (a.1.1 + |t|)) (by linarith)
    change S (a.1.1 + |t| + (a.1.1 + |t|)) (a.1.2 - a.1.2) ≤ B
    rw [sub_self]
    exact h
  choose K hK using hB
  refine ⟨x.1 * x.1 + ∑ a ∈ x.2.support, ∑ b ∈ x.2.support,
    |x.2 a| * |x.2 b| * ((|K a| + |K b|) / 2), ?_, ?_⟩
  · exact add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity))
  · intro t _
    rw [fullForm_apply, onwardLin_fst, onwardLin_snd, spotForm_mapDomain]
    refine add_le_add le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_)
    have hk : |spotKer S (onward t a) (onward t b)| ≤ (|K a| + |K b|) / 2 := by
      have h1 := spotKer_abs_le hS (onward t a) (onward t b)
      have h2 := (hK a t).trans (le_abs_self (K a))
      have h3 := (hK b t).trans (le_abs_self (K b))
      linarith
    calc x.2 a * x.2 b * spotKer S (onward t a) (onward t b)
        ≤ |x.2 a * x.2 b * spotKer S (onward t a) (onward t b)| := le_abs_self _
      _ = |x.2 a| * |x.2 b| * |spotKer S (onward t a) (onward t b)| := by rw [abs_mul, abs_mul]
      _ ≤ |x.2 a| * |x.2 b| * ((|K a| + |K b|) / 2) :=
          mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) (abs_nonneg _))

end FullForm

/-! ## The datum, and its continuity at the time zero -/

section Datum

/-- **THE DATUM OF A FUNCTION THAT IS POSITIVE IN THE MIRROR OF THE TIME**: the form with the
vacuum, and the shift of the time. -/
def mirrorDatum {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) : OSData (ℝ × (Spot →₀ ℝ)) where
  S := fullForm S
  S_symm := fullForm_symm hS
  S_nonneg := fullForm_nonneg hS
  u0 := (1, 0)
  S_u0 := fullForm_vac S
  shift := onwardLin
  shift_zero := onwardLin_zero
  shift_add := fun hs ht x ↦ onwardLin_add hs ht x
  shift_u0 := fun _ ↦ onwardLin_vac _
  shift_symm := fun {t} _ x y ↦ fullForm_onward hS t x y
  shift_bdd := fullForm_onward_bdd hS

theorem spotKer_onward_tendsto {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a b : Spot) :
    Tendsto (fun ε : ℝ ↦ spotKer S a (onward ε b)) (𝓝[>] (0 : ℝ)) (𝓝 (spotKer S a b)) := by
  have hc := (hS.cont (a.1.1 + b.1.1) (add_pos a.2 b.2) (b.1.2 - a.1.2)).tendsto
  have h0 : Tendsto (fun ε : ℝ ↦ ((a.1.1 + (b.1.1 + |ε|), b.1.2 - a.1.2) : ℝ × ℝ)) (𝓝 0)
      (𝓝 (a.1.1 + (b.1.1 + |(0 : ℝ)|), b.1.2 - a.1.2)) :=
    (Continuous.prodMk (continuous_const.add (continuous_const.add continuous_abs))
      continuous_const).tendsto 0
  rw [abs_zero, add_zero] at h0
  change Tendsto (fun ε : ℝ ↦ S (a.1.1 + (b.1.1 + |ε|)) (b.1.2 - a.1.2)) (𝓝[>] (0 : ℝ))
    (𝓝 (S (a.1.1 + b.1.1) (b.1.2 - a.1.2)))
  exact hc.comp (h0.mono_left nhdsWithin_le_nhds)

/-- The datum is continuous at the time zero: the third clause of the hypothesis. -/
theorem mirrorDatum_cont {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (x : ℝ × (Spot →₀ ℝ)) :
    Tendsto (fun ε : ℝ ↦ (mirrorDatum hS).S x ((mirrorDatum hS).shift ε x)) (𝓝[>] (0 : ℝ))
      (𝓝 ((mirrorDatum hS).S x x)) := by
  change Tendsto (fun ε : ℝ ↦ fullForm S x (onwardLin ε x)) (𝓝[>] (0 : ℝ))
    (𝓝 (fullForm S x x))
  have hL : ∀ ε : ℝ, fullForm S x (onwardLin ε x) = x.1 * x.1 +
      ∑ a ∈ x.2.support, ∑ b ∈ x.2.support, x.2 a * x.2 b * spotKer S a (onward ε b) :=
    fun ε ↦ by
      rw [fullForm_apply, onwardLin_fst, onwardLin_snd, spotForm_mapDomain_right]
  refine Tendsto.congr (fun ε ↦ (hL ε).symm) ?_
  rw [fullForm_apply, spotForm_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_)
  exact (spotKer_onward_tendsto hS a b).const_mul (x.2 a * x.2 b)

end Datum

/-! ## The moves in the length on the Hilbert space of the datum -/

section Moves

/-- The operator of the move in the length by the first coordinate of `s`. -/
def asideOp {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ) :
    OSHilbert (mirrorDatum hS) →L[ℝ] OSHilbert (mirrorDatum hS) :=
  osSymmOp (mirrorDatum hS) (asideLin (s 0)) (fun x y ↦ fullForm_aside S (s 0) x y)

theorem asideOp_embed {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ)
    (x : ℝ × (Spot →₀ ℝ)) :
    asideOp hS s (osEmbed (mirrorDatum hS) x) = osEmbed (mirrorDatum hS) (asideLin (s 0) x) :=
  osSymmOp_embed _ _ _ x

theorem asideOp_zero {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) : asideOp hS 0 = 1 := by
  refine os_clm_ext (mirrorDatum hS) fun x ↦ ?_
  rw [asideOp_embed]
  change osEmbed (mirrorDatum hS) (asideLin 0 x) = osEmbed (mirrorDatum hS) x
  rw [asideLin_zero]

theorem asideOp_add {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s s' : Fin 3 → ℝ) :
    asideOp hS (s + s') = asideOp hS s * asideOp hS s' := by
  refine os_clm_ext (mirrorDatum hS) fun x ↦ ?_
  rw [asideOp_embed]
  change osEmbed (mirrorDatum hS) (asideLin (s 0 + s' 0) x) =
    asideOp hS s (asideOp hS s' (osEmbed (mirrorDatum hS) x))
  rw [asideOp_embed, asideOp_embed, asideLin_add]

theorem norm_asideOp {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ)
    (ψ : OSHilbert (mirrorDatum hS)) : ‖asideOp hS s ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

theorem asideOp_vacuum {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ) :
    asideOp hS s (osVacuum (mirrorDatum hS)) = osVacuum (mirrorDatum hS) :=
  osSymmOp_vacuum _ _ _ (asideLin_vac (s 0))

theorem asideOp_commute_semigroup {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    asideOp hS s * osSemigroup (mirrorDatum hS) t =
      osSemigroup (mirrorDatum hS) t * asideOp hS s :=
  osSymmOp_semigroup _ _ _ (fun {t} _ x ↦ asideLin_onwardLin (s 0) t x) ht

theorem asideOp_commute_realTime {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ)
    (t : ℝ) :
    Cx.map (asideOp hS s) * osRealTime (mirrorDatum hS) t =
      osRealTime (mirrorDatum hS) t * Cx.map (asideOp hS s) :=
  osSymmOp_commute_osRealTime _ _ _ (fun {t} _ x ↦ asideLin_onwardLin (s 0) t x) t

theorem lipschitz_asideOp {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ) :
    LipschitzWith 1 (asideOp hS s) := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub, norm_asideOp]

theorem spotKer_aside_tendsto {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a b : Spot) :
    Tendsto (fun y : ℝ ↦ spotKer S a (aside y b)) (𝓝 0) (𝓝 (spotKer S a b)) := by
  have hc := (hS.cont (a.1.1 + b.1.1) (add_pos a.2 b.2) (b.1.2 - a.1.2)).tendsto
  have h0 : Tendsto (fun y : ℝ ↦ ((a.1.1 + b.1.1, b.1.2 + y - a.1.2) : ℝ × ℝ)) (𝓝 0)
      (𝓝 (a.1.1 + b.1.1, b.1.2 + 0 - a.1.2)) :=
    (Continuous.prodMk continuous_const
      ((continuous_const.add continuous_id').sub continuous_const)).tendsto 0
  rw [add_zero] at h0
  change Tendsto (fun y : ℝ ↦ S (a.1.1 + b.1.1) (b.1.2 + y - a.1.2)) (𝓝 0)
    (𝓝 (S (a.1.1 + b.1.1) (b.1.2 - a.1.2)))
  exact hc.comp h0

theorem fullForm_aside_tendsto {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S)
    (x : ℝ × (Spot →₀ ℝ)) :
    Tendsto (fun y : ℝ ↦ fullForm S x (asideLin y x)) (𝓝 0) (𝓝 (fullForm S x x)) := by
  have hL : ∀ y : ℝ, fullForm S x (asideLin y x) = x.1 * x.1 +
      ∑ a ∈ x.2.support, ∑ b ∈ x.2.support, x.2 a * x.2 b * spotKer S a (aside y b) :=
    fun y ↦ by
      rw [fullForm_apply, asideLin_fst, asideLin_snd, spotForm_mapDomain_right]
  refine Tendsto.congr (fun y ↦ (hL y).symm) ?_
  rw [fullForm_apply, spotForm_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_)
  exact (spotKer_aside_tendsto hS a b).const_mul (x.2 a * x.2 b)

/-- The moves in the length are strongly continuous at zero. -/
theorem asideOp_tendsto_zero {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S)
    (ψ : OSHilbert (mirrorDatum hS)) :
    Tendsto (fun s : Fin 3 → ℝ ↦ asideOp hS s ψ) (𝓝 0) (𝓝 ψ) := by
  have heq : Equicontinuous
      (fun (s : Fin 3 → ℝ) (ψ : OSHilbert (mirrorDatum hS)) ↦ asideOp hS s ψ) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun s ↦ lipschitz_asideOp hS s)).equicontinuous
  have hclosed : IsClosed {ψ : OSHilbert (mirrorDatum hS) |
      Tendsto (fun s : Fin 3 → ℝ ↦ asideOp hS s ψ) (𝓝 0) (𝓝 ψ)} :=
    heq.isClosed_setOfPred_tendsto continuous_id
  refine UniformSpace.Completion.induction_on ψ hclosed (fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Tendsto (fun s : Fin 3 → ℝ ↦ asideOp hS s (osEmbed (mirrorDatum hS) x)) (𝓝 0)
    (𝓝 (osEmbed (mirrorDatum hS) x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_sq_tendsto_zero (fun s ↦ norm_nonneg _) ?_
  have h0 : Tendsto (fun s : Fin 3 → ℝ ↦ s 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).tendsto 0
  have hg : Tendsto
      (fun s : Fin 3 → ℝ ↦ 2 * (fullForm S x x - fullForm S x (asideLin (s 0) x)))
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto
        (fun s : Fin 3 → ℝ ↦ fullForm S x x - fullForm S x (asideLin (s 0) x)) (𝓝 0)
        (𝓝 (fullForm S x x - fullForm S x x)) :=
      tendsto_const_nhds.sub ((fullForm_aside_tendsto hS x).comp h0)
    have h2 := h1.const_mul 2
    rw [sub_self, mul_zero] at h2
    exact h2
  refine hg.congr fun s ↦ ?_
  rw [asideOp_embed, ← map_sub (osEmbed (mirrorDatum hS)), osEmbed_norm_sq]
  change 2 * (fullForm S x x - fullForm S x (asideLin (s 0) x)) =
    fullForm S (asideLin (s 0) x - x) (asideLin (s 0) x - x)
  have h1 := fullForm_aside S (s 0) x x
  have h2 := fullForm_symm hS (asideLin (s 0) x) x
  simp only [map_sub, LinearMap.sub_apply]
  linarith

/-- The moves in the length are strongly continuous. -/
theorem continuous_asideOp_apply {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S)
    (ψ : OSHilbert (mirrorDatum hS)) : Continuous fun s : Fin 3 → ℝ ↦ asideOp hS s ψ := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h0 := asideOp_tendsto_zero hS (asideOp hS s₀ ψ)
  have hsub : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    have hc : Continuous fun s : Fin 3 → ℝ ↦ s - s₀ := continuous_id.sub continuous_const
    have h : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) := hc.tendsto s₀
    rw [sub_self] at h
    exact h
  change Tendsto (fun s : Fin 3 → ℝ ↦ asideOp hS s ψ) (𝓝 s₀) (𝓝 (asideOp hS s₀ ψ))
  refine (h0.comp hsub).congr fun s ↦ ?_
  change asideOp hS (s - s₀) (asideOp hS s₀ ψ) = asideOp hS s ψ
  have h := asideOp_add hS (s - s₀) s₀
  rw [sub_add_cancel] at h
  rw [h]
  rfl

/-- The moves in the length, as one record. -/
theorem mirror_spaceRep {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) :
    OSSpaceRep (mirrorDatum hS) (asideOp hS) where
  zero := asideOp_zero hS
  add := asideOp_add hS
  norm := norm_asideOp hS
  vacuum := asideOp_vacuum hS
  cont := continuous_asideOp_apply hS
  comm := asideOp_commute_realTime hS

/-- The laws of the translations of the time and of the length on the datum. -/
theorem mirrorLaws {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) :
    OSSpaceTimeLaws (mirrorDatum hS) (osST (mirrorDatum hS) (asideOp hS)) :=
  osSpaceTimeLaws (mirrorDatum hS) (mirrorDatum_cont hS) (mirror_spaceRep hS)

end Moves

/-! ## The vector of a point, and what its measure reads -/

section Vectors

/-- The vector of a point, in the complexified space. -/
def spotVec {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a : Spot) : OSHilbertC (mirrorDatum hS) :=
  Cx.ofReal (osEmbed (mirrorDatum hS) (0, Finsupp.single a 1))

theorem spotVec_inner {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a b : Spot) :
    inner ℂ (spotVec hS a) (spotVec hS b) = ((spotKer S a b : ℝ) : ℂ) := by
  unfold spotVec
  rw [Cx.inner_ofReal, osEmbed_inner]
  change ((fullForm S ((0 : ℝ), Finsupp.single a (1 : ℝ)) (0, Finsupp.single b 1) : ℝ) : ℂ) = _
  rw [fullForm_apply]
  change (((0 : ℝ) * 0 + spotForm S (Finsupp.single a 1) (Finsupp.single b 1) : ℝ) : ℂ) = _
  rw [spotForm_single, zero_mul, zero_add, one_mul, one_mul]

theorem spotVec_onward {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a : Spot) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    Cx.map (osSemigroup (mirrorDatum hS) τ) (spotVec hS a) = spotVec hS (onward τ a) := by
  have e : onwardLin τ ((0 : ℝ), Finsupp.single a (1 : ℝ)) =
      (0, Finsupp.single (onward τ a) 1) := by
    refine Prod.ext rfl ?_
    change Finsupp.mapDomain (onward τ) (Finsupp.single a (1 : ℝ)) =
      Finsupp.single (onward τ a) 1
    exact Finsupp.mapDomain_single
  unfold spotVec
  rw [Cx.map_ofReal, osSemigroup_embed (mirrorDatum hS) hτ]
  change Cx.ofReal (osEmbed (mirrorDatum hS) (onwardLin τ (0, Finsupp.single a 1))) = _
  rw [e]

theorem spotVec_aside {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a : Spot) (s : Fin 3 → ℝ) :
    Cx.map (asideOp hS s) (spotVec hS a) = spotVec hS (aside (s 0) a) := by
  have e : asideLin (s 0) ((0 : ℝ), Finsupp.single a (1 : ℝ)) =
      (0, Finsupp.single (aside (s 0) a) 1) := by
    refine Prod.ext rfl ?_
    change Finsupp.mapDomain (aside (s 0)) (Finsupp.single a (1 : ℝ)) =
      Finsupp.single (aside (s 0) a) 1
    exact Finsupp.mapDomain_single
  unfold spotVec
  rw [Cx.map_ofReal, asideOp_embed, e]

/-- The translation by a vector of the space, as `stOp` reads it. -/
theorem stOp_spaceVec_mirror {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (s : Fin 3 → ℝ)
    (w : OSHilbertC (mirrorDatum hS)) :
    stOp (osST (mirrorDatum hS) (asideOp hS)) (spaceVec s) w = Cx.map (asideOp hS s) w := by
  have e : spacePart (spaceVec s) = s := funext fun _ ↦ rfl
  change osST (mirrorDatum hS) (asideOp hS) (-(spaceVec s 0)) (spacePart (spaceVec s)) w = _
  rw [e, spaceVec_time, neg_zero, osST_apply,
    osRealTime_zero (mirrorDatum hS) (mirrorDatum_cont hS)]
  rfl

theorem minkowski_spaceVec_mirror (q : Spacetime4) (y : ℝ) :
    minkowskiInner4 q (spaceVec ![y, 0, 0]) = -(q 1 * y) := by
  have h0 : spaceVec ![y, 0, 0] 0 = 0 := rfl
  have h1 : spaceVec ![y, 0, 0] 1 = y := rfl
  have h2 : spaceVec ![y, 0, 0] 2 = 0 := rfl
  have h3 : spaceVec ![y, 0, 0] 3 = 0 := rfl
  unfold minkowskiInner4
  rw [h0, h1, h2, h3]
  ring

/-- **WHAT THE MEASURE OF A POINT READS.** For the vector of a point `a` and `τ > 0`, the function
at the time `2 t_a + τ` and the length `y` is the integral of `e^{-τ q₀} e^{-i q₁ y}` against the
measure of the momenta of the vector. -/
theorem spot_reads {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a : Spot) {τ : ℝ} (hτ : 0 < τ)
    (y : ℝ) :
    ((S (a.1.1 + a.1.1 + τ) y : ℝ) : ℂ) =
      ∫ q : Spacetime4, ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(q 1 * y) : ℝ) : ℂ))
        ∂(momentumMeasure (mirrorLaws hS) (spotVec hS a)) := by
  have h := inner_semigroup_stOp_eq_integral (mirrorLaws hS)
    (fun w ↦ energyMeasure_zero_eq_zero (mirrorDatum hS) (mirrorDatum_cont hS) w)
    (spotVec hS a) hτ (spaceVec ![y, 0, 0])
  rw [stOp_spaceVec_mirror, spotVec_aside, spotVec_onward hS _ hτ.le, spotVec_inner] at h
  have hk : spotKer S a (onward τ (aside (![y, 0, 0] 0) a)) = S (a.1.1 + a.1.1 + τ) y := by
    have e1 : a.1.1 + (a.1.1 + τ) = a.1.1 + a.1.1 + τ := by ring
    have e2 : a.1.2 + y - a.1.2 = y := by ring
    change S (a.1.1 + (a.1.1 + |τ|)) (a.1.2 + y - a.1.2) = S (a.1.1 + a.1.1 + τ) y
    rw [abs_of_pos hτ, e1, e2]
  rw [hk] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change ((Real.exp (-(τ * q 0)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((minkowskiInner4 q (spaceVec ![y, 0, 0]) : ℝ) : ℂ)) = _
  rw [minkowski_spaceVec_mirror]

end Vectors

/-! ## The density of the energy, and the measure of a point shifted in time -/

section Density

/-- The density `e^{c q₀}` on the momenta. -/
def expDens (c : ℝ) (q : Spacetime4) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c * q 0))

theorem measurable_expDens (c : ℝ) : Measurable (expDens c) := by
  have h : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  exact (h.const_mul c).exp.ennreal_ofReal

theorem expDens_lt_top (c : ℝ) (q : Spacetime4) : expDens c q < ∞ := ENNReal.ofReal_lt_top

theorem expDens_toReal (c : ℝ) (q : Spacetime4) : (expDens c q).toReal = Real.exp (c * q 0) :=
  ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The energy is not negative, almost everywhere for the measure of every vector. -/
theorem ae_energy_nonneg {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S)
    (v : OSHilbertC (mirrorDatum hS)) :
    ∀ᵐ q ∂(momentumMeasure (mirrorLaws hS) v), 0 ≤ q 0 := by
  have h := momentumMeasure_nonneg (mirrorLaws hS) v
    (energyMeasure_zero_eq_zero (mirrorDatum hS) (mirrorDatum_cont hS) v)
  have e : {q : Spacetime4 | ¬ 0 ≤ q 0} = {q : Spacetime4 | q 0 < 0} := by
    ext q
    exact not_le
  rw [ae_iff, e]
  exact h

theorem integrable_exp_energy {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S)
    (v : OSHilbertC (mirrorDatum hS)) {c : ℝ} (hc : c ≤ 0) :
    Integrable (fun q : Spacetime4 ↦ Real.exp (c * q 0))
      (momentumMeasure (mirrorLaws hS) v) := by
  have h0 : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  have hm : Measurable fun q : Spacetime4 ↦ Real.exp (c * q 0) := (h0.const_mul c).exp
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_energy_nonneg hS v] with q hq
  have hle : c * q 0 ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.mpr hc) hq]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr hle

theorem semigroup_twice {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) {s : ℝ} (hs : 0 ≤ s)
    (w : OSHilbertC (mirrorDatum hS)) :
    Cx.map (osSemigroup (mirrorDatum hS) s) (Cx.map (osSemigroup (mirrorDatum hS) s) w) =
      Cx.map (osSemigroup (mirrorDatum hS) (2 * s)) w := by
  have h1 : osSemigroup (mirrorDatum hS) (2 * s) =
      osSemigroup (mirrorDatum hS) s * osSemigroup (mirrorDatum hS) s := by
    rw [two_mul]
    exact osSemigroup_add (mirrorDatum hS) hs hs
  rw [h1, Cx.map_mul]
  rfl

theorem semigroup_realTime {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) {s : ℝ} (hs : 0 < s)
    (t : ℝ) :
    osRealTime (mirrorDatum hS) t * Cx.map (osSemigroup (mirrorDatum hS) s) =
      Cx.map (osSemigroup (mirrorDatum hS) s) * osRealTime (mirrorDatum hS) t := by
  have hre : 0 ≤ ((s : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hs.le
  rw [← osEvolve_ofReal (mirrorDatum hS) hs, ← osEvolve_imag (mirrorDatum hS) t,
    ← osEvolve_add (mirrorDatum hS) (z := ⟨0, t⟩) (w := (s : ℂ)) le_rfl hre,
    ← osEvolve_add (mirrorDatum hS) (z := (s : ℂ)) (w := ⟨0, t⟩) hre le_rfl,
    add_comm (⟨0, t⟩ : ℂ) (s : ℂ)]

/-- The semigroup commutes with the translations of the time and of the length. -/
theorem semigroup_stOp {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) {s : ℝ} (hs : 0 < s)
    (x : Spacetime4) (w : OSHilbertC (mirrorDatum hS)) :
    stOp (osST (mirrorDatum hS) (asideOp hS)) x (Cx.map (osSemigroup (mirrorDatum hS) s) w) =
      Cx.map (osSemigroup (mirrorDatum hS) s)
        (stOp (osST (mirrorDatum hS) (asideOp hS)) x w) := by
  have c1 : Cx.map (asideOp hS (spacePart x)) * Cx.map (osSemigroup (mirrorDatum hS) s) =
      Cx.map (osSemigroup (mirrorDatum hS) s) * Cx.map (asideOp hS (spacePart x)) := by
    rw [← Cx.map_mul, ← Cx.map_mul, asideOp_commute_semigroup hS (spacePart x) hs.le]
  have c2 := semigroup_realTime hS hs (-(x 0))
  have e1 : Cx.map (asideOp hS (spacePart x)) (Cx.map (osSemigroup (mirrorDatum hS) s) w) =
      Cx.map (osSemigroup (mirrorDatum hS) s) (Cx.map (asideOp hS (spacePart x)) w) :=
    DFunLike.congr_fun c1 w
  have e2 : ∀ u : OSHilbertC (mirrorDatum hS),
      osRealTime (mirrorDatum hS) (-(x 0)) (Cx.map (osSemigroup (mirrorDatum hS) s) u) =
        Cx.map (osSemigroup (mirrorDatum hS) s) (osRealTime (mirrorDatum hS) (-(x 0)) u) :=
    fun u ↦ DFunLike.congr_fun c2 u
  change osRealTime (mirrorDatum hS) (-(x 0))
      (Cx.map (asideOp hS (spacePart x)) (Cx.map (osSemigroup (mirrorDatum hS) s) w)) =
    Cx.map (osSemigroup (mirrorDatum hS) s)
      (osRealTime (mirrorDatum hS) (-(x 0)) (Cx.map (asideOp hS (spacePart x)) w))
  rw [e1, e2]

/-- **THE MEASURE OF A POINT SHIFTED IN TIME** by `s > 0` is the measure of the point with the
density `e^{-2 s q₀}`. -/
theorem momentum_onward {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (a : Spot) {s : ℝ}
    (hs : 0 < s) :
    momentumMeasure (mirrorLaws hS) (spotVec hS (onward s a)) =
      (momentumMeasure (mirrorLaws hS) (spotVec hS a)).withDensity (expDens (-(2 * s))) := by
  have hfin : IsFiniteMeasure
      ((momentumMeasure (mirrorLaws hS) (spotVec hS a)).withDensity (expDens (-(2 * s)))) :=
    isFiniteMeasure_withDensity_ofReal
      (integrable_exp_energy hS (spotVec hS a) (by linarith : -(2 * s) ≤ 0)).hasFiniteIntegral
  refine momentumMeasure_unique (mirrorLaws hS) (spotVec hS (onward s a)) (fun x ↦ ?_)
  have hsa : IsSelfAdjoint (Cx.map (osSemigroup (mirrorDatum hS) s)) :=
    Cx.map_isSelfAdjoint (fun φ ψ ↦ osSemigroup_symm (mirrorDatum hS) hs.le φ ψ)
  have hsym : ∀ u w : OSHilbertC (mirrorDatum hS),
      inner ℂ (Cx.map (osSemigroup (mirrorDatum hS) s) u) w =
        inner ℂ u (Cx.map (osSemigroup (mirrorDatum hS) s) w) :=
    fun u w ↦ (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) u w
  rw [integral_withDensity_eq_integral_toReal_smul₀ (measurable_expDens _).aemeasurable
      (ae_of_all _ fun q ↦ expDens_lt_top _ q),
    ← spotVec_onward hS a hs.le, semigroup_stOp hS hs, hsym, semigroup_twice hS hs.le,
    inner_semigroup_stOp_eq_integral (mirrorLaws hS)
      (fun w ↦ energyMeasure_zero_eq_zero (mirrorDatum hS) (mirrorDatum_cont hS) w)
      (spotVec hS a) (by linarith : (0 : ℝ) < 2 * s) x]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  change ((Real.exp (-(2 * s * q 0)) : ℝ) : ℂ) * _ = (expDens (-(2 * s)) q).toReal • _
  rw [expDens_toReal, Complex.real_smul, neg_mul]

end Density

/-! ## The measure of the levels -/

section Levels

/-- The point at the time one half and the length zero. -/
def baseSpot : Spot := ⟨(1 / 2, 0), by norm_num⟩

theorem onward_small {t₀ : ℝ} (h : 0 < t₀) (h' : t₀ < 1 / 2) :
    onward (1 / 2 - t₀) (⟨(t₀, 0), h⟩ : Spot) = baseSpot := by
  have hp : 0 < 1 / 2 - t₀ := by linarith
  refine Subtype.ext (Prod.ext ?_ rfl)
  change t₀ + |1 / 2 - t₀| = 1 / 2
  rw [abs_of_pos hp]
  ring

/-- **THE MEASURE OF THE LEVELS**: the measure of the momenta of the point at the time one half,
with the density `e^{q₀}`, read in the energy and the reversed first momentum. -/
def levelMeasure {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) : Measure (ℝ × ℝ) :=
  ((momentumMeasure (mirrorLaws hS) (spotVec hS baseSpot)).withDensity (expDens 1)).map
    (fun q : Spacetime4 ↦ (q 0, -(q 1)))

theorem sFinite_levelMeasure {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) :
    SFinite (levelMeasure hS) := by
  unfold levelMeasure
  infer_instance

/-- The measure of the levels, read from the point at any time `t₀` under one half. -/
theorem levelMeasure_eq {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) {t₀ : ℝ} (h : 0 < t₀)
    (h' : t₀ < 1 / 2) :
    levelMeasure hS =
      (((momentumMeasure (mirrorLaws hS) (spotVec hS (⟨(t₀, 0), h⟩ : Spot))).withDensity
        (expDens (-(2 * (1 / 2 - t₀))))).withDensity (expDens 1)).map
        (fun q : Spacetime4 ↦ (q 0, -(q 1))) := by
  have hp : (0 : ℝ) < 1 / 2 - t₀ := by linarith
  unfold levelMeasure
  rw [← onward_small h h', momentum_onward hS _ hp]

theorem level_integrand (t t₀ x : ℝ) (q : Spacetime4) :
    (expDens (-(2 * (1 / 2 - t₀))) q).toReal • ((expDens 1 q).toReal •
        Complex.exp (-((q 0 * t : ℝ) : ℂ) + ((-(q 1) * x : ℝ) : ℂ) * Complex.I)) =
      ((Real.exp (-((t - 2 * t₀) * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(q 1 * x) : ℝ) : ℂ)) := by
  rw [expDens_toReal, expDens_toReal, Complex.real_smul, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem levelMeasure_up {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) :
    ∀ᵐ w ∂(levelMeasure hS), 0 ≤ w.1 := by
  have h0 : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Spacetime4 ↦ q 1 := measurable_pi_apply 1
  have hπ : Measurable fun q : Spacetime4 ↦ ((q 0, -(q 1)) : ℝ × ℝ) := h0.prodMk h1.neg
  unfold levelMeasure
  rw [ae_map_iff hπ.aemeasurable (measurableSet_le measurable_const measurable_fst)]
  exact (ae_energy_nonneg hS _).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem levelMeasure_fin {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun w : ℝ × ℝ ↦ Real.exp (-(ε * w.1))) (levelMeasure hS) := by
  obtain ⟨t₀, ht₀, ht₀', hε'⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 / 2 ∧ 2 * t₀ ≤ ε := by
    refine ⟨min (ε / 2) (1 / 4), lt_min (by linarith) (by norm_num), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · have hm := min_le_left (ε / 2) (1 / 4)
      linarith
  have h0 : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Spacetime4 ↦ q 1 := measurable_pi_apply 1
  have hπ : Measurable fun q : Spacetime4 ↦ ((q 0, -(q 1)) : ℝ × ℝ) := h0.prodMk h1.neg
  have hf : Measurable fun w : ℝ × ℝ ↦ w.1 := measurable_fst
  have hg : Measurable fun w : ℝ × ℝ ↦ Real.exp (-(ε * w.1)) := ((hf.const_mul ε).neg).exp
  rw [levelMeasure_eq hS ht₀ ht₀',
    integrable_map_measure hg.aestronglyMeasurable hπ.aemeasurable,
    integrable_withDensity_iff (measurable_expDens 1) (ae_of_all _ fun q ↦ expDens_lt_top 1 q),
    integrable_withDensity_iff (measurable_expDens _) (ae_of_all _ fun q ↦ expDens_lt_top _ q)]
  refine (integrable_exp_energy hS _ (by linarith : 2 * t₀ - ε ≤ 0)).congr
    (Eventually.of_forall fun q ↦ ?_)
  change Real.exp ((2 * t₀ - ε) * q 0) =
    Real.exp (-(ε * q 0)) * (expDens 1 q).toReal * (expDens (-(2 * (1 / 2 - t₀))) q).toReal
  rw [expDens_toReal, expDens_toReal, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem levelMeasure_reads {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) (t : ℝ) (ht : 0 < t)
    (x : ℝ) :
    (S t x : ℂ) = ∫ w, Complex.exp (-(w.1 * t : ℝ) + (w.2 * x : ℝ) * Complex.I)
      ∂(levelMeasure hS) := by
  obtain ⟨t₀, ht₀, ht₀', hτ⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 / 2 ∧ 0 < t - 2 * t₀ := by
    refine ⟨min (t / 4) (1 / 4), lt_min (by linarith) (by norm_num), ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    · have hm := min_le_left (t / 4) (1 / 4)
      linarith
  have h0 : Measurable fun q : Spacetime4 ↦ q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Spacetime4 ↦ q 1 := measurable_pi_apply 1
  have hπ : Measurable fun q : Spacetime4 ↦ ((q 0, -(q 1)) : ℝ × ℝ) := h0.prodMk h1.neg
  have c1 : Continuous fun w : ℝ × ℝ ↦ ((w.1 * t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)
  have c2 : Continuous fun w : ℝ × ℝ ↦ ((w.2 * x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)
  have hG : Continuous fun w : ℝ × ℝ ↦
      Complex.exp (-(w.1 * t : ℝ) + (w.2 * x : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp (c1.neg.add (c2.mul continuous_const))
  have key : ((S t x : ℝ) : ℂ) =
      ∫ q : Spacetime4, ((Real.exp (-((t - 2 * t₀) * q 0)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(q 1 * x) : ℝ) : ℂ))
        ∂(momentumMeasure (mirrorLaws hS) (spotVec hS (⟨(t₀, 0), ht₀⟩ : Spot))) := by
    have h := spot_reads hS (⟨(t₀, 0), ht₀⟩ : Spot) hτ x
    have e : S (t₀ + t₀ + (t - 2 * t₀)) x = S t x := by
      congr 1
      ring
    rw [← e]
    exact h
  rw [key, levelMeasure_eq hS ht₀ ht₀', integral_map hπ.aemeasurable hG.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (measurable_expDens 1).aemeasurable
      (ae_of_all _ fun q ↦ expDens_lt_top 1 q),
    integral_withDensity_eq_integral_toReal_smul₀ (measurable_expDens _).aemeasurable
      (ae_of_all _ fun q ↦ expDens_lt_top _ q)]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  exact (level_integrand t t₀ x q).symm

/-- **THE LEVELS FROM THE POSITIVITY IN THE MIRROR OF THE TIME.** A function of a time and a
length that is positive in the mirror of the time, even in the length, continuous at positive
times and bounded on the axis away from the time zero is a sum over levels: the hypothesis
`Levels` of root 2485 holds for it, with an s-finite measure. -/
theorem levels_of_mirrorPositive {S : ℝ → ℝ → ℝ} (hS : MirrorPositive S) :
    ∃ ρ : Measure (ℝ × ℝ), SFinite ρ ∧ SecondMirror4D.Levels S ρ :=
  ⟨levelMeasure hS, sFinite_levelMeasure hS,
    ⟨levelMeasure_up hS, levelMeasure_fin hS, levelMeasure_reads hS⟩⟩

/-- **THE ROUND FUNCTION FROM TWO POSITIVITIES.** If `S` and `S` turned by an eighth of the
circle are positive in the mirror of the time, `S` is unchanged by the quarter turn and even in
the length, and `S t 0 ≤ C t^{-p}` for `0 < t ≤ 1` with `p < 8`, then `S` depends on the distance
alone. -/
theorem round_of_two_positivities {S : ℝ → ℝ → ℝ} (h1 : MirrorPositive S)
    (h2 : MirrorPositive (SecondMirror4D.eighth S)) (turn : ∀ t x, S (-x) t = S t x)
    (even : ∀ t x, S t (-x) = S t x) {C p : ℝ} (hp : p < 8)
    (rise : ∀ t : ℝ, 0 < t → t ≤ 1 → S t 0 ≤ C * t ^ (-p)) {t x t' x' : ℝ}
    (h0 : 0 < t ^ 2 + x ^ 2) (h : t ^ 2 + x ^ 2 = t' ^ 2 + x' ^ 2) : S t x = S t' x' := by
  obtain ⟨ρ₁, hρ₁, hL₁⟩ := levels_of_mirrorPositive h1
  obtain ⟨ρ₂, hρ₂, hL₂⟩ := levels_of_mirrorPositive h2
  have := hρ₁
  have := hρ₂
  exact SecondMirror4D.round_of_two_mirrors hL₁ hL₂ turn even hp rise h0 h

end Levels

end

end Aperanton.LevelsFromMirror4D
