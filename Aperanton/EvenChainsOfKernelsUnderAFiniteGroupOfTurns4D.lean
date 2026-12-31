/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.SliceInsertionTrace4D

/-!
# An even chain of kernels under a finite group of turns

Namespace `Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D`.

## What it binds

PART ONE, any compact space `X` with a finite measure `μ`: a continuous symmetric kernel `k x y`, a
continuous density `D ≥ 0`, and a finite abelian group `A` that acts on `X` by maps `T a` which keep
`μ`, `D` and `k`. `pathK μ k D n x z` is the kernel of `n + 1` steps: the integral of
`k x y₁ * D y₁ * k y₁ y₂ * ... * D yₙ * k yₙ z` over the `n` points between.

PART TWO, a compact group `G` and the four-dimensional torus `cons4 L M` with the time side `L`:
`plaqPartition G N W` is the integral over all link fields, with the product Haar measure, of a
product of ONE WEIGHT `W p` FOR EACH PLAQUETTE `p`. The weights of Wilson, the weights with
central twists and weights that differ from plane to plane are cases of it. A weight that is
constant in time is given by two families of functions: `wt e` for the plaquette over the link `e`
of the slice, and `ws q` for the plaquette `q` of the slice. `turn c V` is the slice field `V`
times a field `c` of central elements.

## What it proves

1. `integral_cycle`: the integral over a closed chain of `n + 1` points, in which ONE step is
   turned by `T`, is `∫ D x * pathK n x (T x)`.
2. `gram_wedge`, `sum_sq_turned_le`: for the kernel `E x y = ∫ f x z * D z * f y z` with
   `E (T a x) (T a y) = E x y`, at every two points
   `∑ a, E x (T a y) ^ 2 ≤ ∑ a, E x (T a x) * E y (T a y)`.
3. `chain_double_le`: A CHAIN OF TWICE AN EVEN NUMBER OF STEPS. With `L = 2 * (m + 1)` steps,
   `Z₂` the closed chain of `2 * L` steps and `Z a` the closed chain of `L` steps turned by `T a`:
   `card A * Z₂ ≤ ∑ a, (Z a) ^ 2`.
4. `plaqPartition_slice`, `plaqPartition_eq_pathK`: the integral of the plaquette weights is such a
   chain; the points are the slice fields, a step integrates the time links out, and a field of
   central elements on the plaquettes that leave the time `0` is a turn.
5. `plaqPartition_double_le`: for plaquette weights that are constant in time, with `wt e` a
   continuous class function, `wt e u⁻¹ = wt e u`, and `ws q ≥ 0` continuous, for an even side `L`,
   and for every finite abelian group `A` of central turns `c a` of the slice links whose value at
   the link `(x, i)` depends on `x i` alone:
   `card A * plaqPartition (2 * L) ≤ ∑ a, (plaqPartition L turned by c a) ^ 2`.

## The proof

No eigenvalue, no character and no matrix is used. Item 2 is one square: with `u b = f (T b x)` and
`v b = f (T (-b) y)` the double integral of `D z * D z'` times the square of
`∑ b, (u b z * v b z' - v b z * u b z')` is not negative, and it is
`2 * card A * (∑ a, E x (T a x) * E y (T a y) - ∑ a, E x (T a y) ^ 2)`. For item 3 the chain of
`2 * L` steps is cut at two points; the kernel of `L` steps between them is of the form of item 2,
because `L` is even and the point in the middle carries the density `D ≥ 0`. So nothing is asked of
the signs of the coefficients of the weights in characters.

## The use

A side of a torus is halved; the price is a mean over the central turns of the planes that contain
this side. In the partition functions of the smaller torus with the turns, the parts of the
different windings stand apart.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.SliceInsertionTrace4D

namespace Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D

noncomputable section

/-! ## Part 1. The kernel of several steps -/

/-- A continuous function on a compact space is integrable for a finite measure. -/
lemma integrable_cont {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {F : Y → ℝ}
    (hF : Continuous F) : Integrable F ν :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

section Chain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The integral does not change under a map that keeps the measure. -/
lemma integral_turn {T : X → X} (hT : MeasurePreserving T μ μ) {F : X → ℝ}
    (hF : Continuous F) : ∫ y, F (T y) ∂μ = ∫ y, F y ∂μ := by
  have h := integral_map (μ := μ) (φ := T) hT.measurable.aemeasurable (f := F)
    hF.aestronglyMeasurable
  rw [hT.map_eq] at h
  exact h.symm

/-- The kernel of `n + 1` steps: `n + 1` kernels `k` and `n` densities `D` between them. -/
def pathK (k : X → X → ℝ) (D : X → ℝ) : ℕ → X → X → ℝ
  | 0 => k
  | n + 1 => fun x z ↦ ∫ y, k x y * D y * pathK k D n y z ∂μ

variable {k : X → X → ℝ} {D : X → ℝ}

lemma pathK_succ (n : ℕ) (x z : X) :
    pathK μ k D (n + 1) x z = ∫ y, k x y * D y * pathK μ k D n y z ∂μ := rfl

lemma continuous_pathK (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D) (n : ℕ) :
    Continuous fun p : X × X ↦ pathK μ k D n p.1 p.2 := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    change Continuous fun p : X × X ↦ ∫ y, k p.1 y * D y * pathK μ k D n y p.2 ∂μ
    refine continuous_integral_compact μ
      (fun (p : X × X) (y : X) ↦ k p.1 y * D y * pathK μ k D n y p.2) ?_
    exact ((hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hD.comp continuous_snd)).mul
      (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

/-- Two pieces of a path, joined at a point with its density. -/
lemma pathK_comp (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D) (i j : ℕ)
    (x z : X) :
    pathK μ k D (i + j + 1) x z =
      ∫ u, pathK μ k D i x u * D u * pathK μ k D j u z ∂μ := by
  induction i generalizing x with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ i ih =>
    have h1 : pathK μ k D (i + 1 + j + 1) x z =
        ∫ y, k x y * D y * pathK μ k D (i + j + 1) y z ∂μ := by
      rw [show i + 1 + j + 1 = (i + j + 1) + 1 by omega]
      rfl
    have hci := continuous_pathK μ hk hD i
    have hcj := continuous_pathK μ hk hD j
    have hint : Integrable (Function.uncurry fun (y u : X) ↦
        k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z)) (μ.prod μ) := by
      refine integrable_cont ?_
      exact ((hk.comp (continuous_const.prodMk continuous_fst)).mul (hD.comp continuous_fst)).mul
        ((hci.mul (hD.comp continuous_snd)).mul
          (hcj.comp (continuous_snd.prodMk continuous_const)))
    calc pathK μ k D (i + 1 + j + 1) x z
        = ∫ y, k x y * D y * pathK μ k D (i + j + 1) y z ∂μ := h1
      _ = ∫ y, ∫ u, k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z) ∂μ ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          change k x y * D y * pathK μ k D (i + j + 1) y z =
            ∫ u, k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z) ∂μ
          rw [ih y, integral_const_mul]
      _ = ∫ u, ∫ y, k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z) ∂μ ∂μ :=
          integral_integral_swap hint
      _ = ∫ u, pathK μ k D (i + 1) x u * D u * pathK μ k D j u z ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          change ∫ y, k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z) ∂μ =
            (∫ y, k x y * D y * pathK μ k D i y u ∂μ) * D u * pathK μ k D j u z
          rw [mul_assoc (∫ y, k x y * D y * pathK μ k D i y u ∂μ), ← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          change k x y * D y * (pathK μ k D i y u * D u * pathK μ k D j u z) =
            k x y * D y * pathK μ k D i y u * (D u * pathK μ k D j u z)
          ring

/-- For a symmetric step the kernel of several steps is symmetric. -/
lemma pathK_symm (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D)
    (hs : ∀ x y, k x y = k y x) (n : ℕ) (x z : X) :
    pathK μ k D n x z = pathK μ k D n z x := by
  induction n generalizing x z with
  | zero => exact hs x z
  | succ n ih =>
    have h := pathK_comp μ hk hD n 0 z x
    rw [Nat.add_zero] at h
    rw [h]
    change ∫ y, k x y * D y * pathK μ k D n y z ∂μ = ∫ u, pathK μ k D n z u * D u * k u x ∂μ
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change k x y * D y * pathK μ k D n y z = pathK μ k D n z y * D y * k y x
    rw [hs x y, ih y z]
    ring

/-- A map that keeps the measure, the density and the step keeps the kernel of several steps. -/
lemma pathK_turn (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D) {T : X → X}
    (hT : MeasurePreserving T μ μ) (hTk : ∀ x y, k (T x) (T y) = k x y)
    (hTD : ∀ x, D (T x) = D x) (n : ℕ) (x z : X) :
    pathK μ k D n (T x) (T z) = pathK μ k D n x z := by
  induction n generalizing x with
  | zero => exact hTk x z
  | succ n ih =>
    have hc : Continuous fun y ↦ k (T x) y * D y * pathK μ k D n y (T z) :=
      ((hk.comp (continuous_const.prodMk continuous_id)).mul hD).mul
        ((continuous_pathK μ hk hD n).comp (continuous_id.prodMk continuous_const))
    calc pathK μ k D (n + 1) (T x) (T z)
        = ∫ y, k (T x) y * D y * pathK μ k D n y (T z) ∂μ := rfl
      _ = ∫ y, k (T x) (T y) * D (T y) * pathK μ k D n (T y) (T z) ∂μ :=
          (integral_turn μ hT hc).symm
      _ = ∫ y, k x y * D y * pathK μ k D n y z ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          change k (T x) (T y) * D (T y) * pathK μ k D n (T y) (T z) =
            k x y * D y * pathK μ k D n y z
          rw [hTk, hTD, ih]
      _ = pathK μ k D (n + 1) x z := rfl

/-! ## Part 2. The integral over a closed chain -/

/-- One step and one density put before a kernel. -/
def stepBefore (k : X → X → ℝ) (D : X → ℝ) (c : X → X → ℝ) (x z : X) : ℝ :=
  ∫ y, k x y * D y * c y z ∂μ

lemma continuous_stepBefore (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D)
    {c : X → X → ℝ} (hc : Continuous fun p : X × X ↦ c p.1 p.2) :
    Continuous fun p : X × X ↦ stepBefore μ k D c p.1 p.2 := by
  refine continuous_integral_compact μ (fun (p : X × X) (y : X) ↦ k p.1 y * D y * c y p.2) ?_
  exact ((hk.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    (hD.comp continuous_snd)).mul
    (hc.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))

lemma iterate_stepBefore (T : X → X) (n : ℕ) (x z : X) :
    (stepBefore μ k D)^[n] (fun y w ↦ k y (T w)) x z = pathK μ k D n x (T z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫ y, k x y * D y * (stepBefore μ k D)^[n] (fun y w ↦ k y (T w)) y z ∂μ =
      ∫ y, k x y * D y * pathK μ k D n y (T z) ∂μ
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change k x y * D y * (stepBefore μ k D)^[n] (fun y w ↦ k y (T w)) y z =
      k x y * D y * pathK μ k D n y (T z)
    rw [ih y]

/-- The integral over a chain of `n + 1` points that is closed by a kernel `c`. -/
lemma integral_chain_fin (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D) (n : ℕ) :
    ∀ c : X → X → ℝ, (Continuous fun p : X × X ↦ c p.1 p.2) →
      ∫ S : Fin (n + 1) → X,
          (∏ i : Fin n, D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
            (D (S (Fin.last n)) * c (S (Fin.last n)) (S 0))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
        ∫ x, D x * (stepBefore μ k D)^[n] c x x ∂μ := by
  induction n with
  | zero =>
    intro c _
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) X)
        (Measure.pi fun _ : Fin 1 ↦ μ) μ := measurePreserving_funUnique μ (Fin 1)
    rw [← hmp.integral_comp' (fun x : X ↦ D x * (stepBefore μ k D)^[0] c x x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rfl
  | succ n ih =>
    intro c hc
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) (Fin.last (n + 1)))
        (Measure.pi fun _ : Fin (n + 2) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) (Fin.last (n + 1))
    let g : X × (Fin (n + 1) → X) → ℝ := fun q ↦
      (∏ i : Fin n, D (q.2 i.castSucc) * k (q.2 i.castSucc) (q.2 i.succ)) *
        (D (q.2 (Fin.last n)) * (k (q.2 (Fin.last n)) q.1 * D q.1 * c q.1 (q.2 0)))
    have hap : ∀ i : Fin (n + 1),
        Continuous fun q : X × (Fin (n + 1) → X) ↦ q.2 i :=
      fun i ↦ (continuous_apply i).comp continuous_snd
    have hg : Continuous g :=
      (continuous_finsetProd _ fun i _ ↦ (hD.comp (hap _)).mul
        (hk.comp ((hap _).prodMk (hap _)))).mul
        ((hD.comp (hap _)).mul (((hk.comp ((hap _).prodMk continuous_fst)).mul
          (hD.comp continuous_fst)).mul (hc.comp (continuous_fst.prodMk (hap _)))))
    have h1 : ∫ S : Fin (n + 2) → X,
          (∏ i : Fin (n + 1), D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
            (D (S (Fin.last (n + 1))) * c (S (Fin.last (n + 1))) (S 0))
          ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
        ∫ q, g q ∂(μ.prod (Measure.pi fun _ : Fin (n + 1) ↦ μ)) := by
      rw [← hmp.integral_comp' g]
      refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
      have he : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) (Fin.last (n + 1)) S =
          (S (Fin.last (n + 1)), fun j : Fin (n + 1) ↦ S j.castSucc) := by
        refine Prod.ext rfl (funext fun j ↦ ?_)
        change S ((Fin.last (n + 1)).succAbove j) = S j.castSucc
        rw [Fin.succAbove_last]
      change (∏ i : Fin (n + 1), D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
            (D (S (Fin.last (n + 1))) * c (S (Fin.last (n + 1))) (S 0)) =
        g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) (Fin.last (n + 1)) S)
      rw [he, Fin.prod_univ_castSucc]
      change _ = (∏ i : Fin n, D (S i.castSucc.castSucc) *
          k (S i.castSucc.castSucc) (S i.succ.castSucc)) *
        (D (S (Fin.last n).castSucc) * (k (S (Fin.last n).castSucc) (S (Fin.last (n + 1))) *
          D (S (Fin.last (n + 1))) * c (S (Fin.last (n + 1))) (S (0 : Fin (n + 1)).castSucc)))
      rw [Fin.succ_last, Fin.castSucc_zero]
      simp only [Fin.succ_castSucc]
      ring
    have h2 : ∫ q, g q ∂(μ.prod (Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
        ∫ S : Fin (n + 1) → X,
          (∏ i : Fin n, D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
            (D (S (Fin.last n)) * stepBefore μ k D c (S (Fin.last n)) (S 0))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
      rw [integral_prod_symm g (integrable_cont hg)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
      change ∫ y, (∏ i : Fin n, D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
          (D (S (Fin.last n)) * (k (S (Fin.last n)) y * D y * c y (S 0))) ∂μ = _
      rw [integral_const_mul, integral_const_mul]
      rfl
    rw [h1, h2, ih (stepBefore μ k D c) (continuous_stepBefore μ hk hD hc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change D x * (stepBefore μ k D)^[n] (stepBefore μ k D c) x x =
      D x * (stepBefore μ k D)^[n + 1] c x x
    rw [Function.iterate_succ_apply]

/-- The times of a circle of length `n + 1`, counted from the time `1`; the last one is `0`. -/
def fromOne (n : ℕ) : Fin (n + 1) ≃ ZMod (n + 1) :=
  Equiv.ofBijective (fun i : Fin (n + 1) ↦ ((i.val + 1 : ℕ) : ZMod (n + 1))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h ↦ ?_, by rw [ZMod.card, Fintype.card_fin]⟩
    have h' : ((i.val : ℕ) : ZMod (n + 1)) = ((j.val : ℕ) : ZMod (n + 1)) := by
      simp only [Nat.cast_add, Nat.cast_one] at h
      exact add_right_cancel h
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h'
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2)

lemma fromOne_apply (n : ℕ) (i : Fin (n + 1)) :
    fromOne n i = ((i.val + 1 : ℕ) : ZMod (n + 1)) := rfl

lemma fromOne_last (n : ℕ) : fromOne n (Fin.last n) = 0 := by
  rw [fromOne_apply, Fin.val_last]
  exact ZMod.natCast_self (n + 1)

lemma fromOne_castSucc_ne (n : ℕ) (i : Fin n) : fromOne n i.castSucc ≠ 0 := by
  rw [fromOne_apply]
  intro h
  have hd := (ZMod.natCast_eq_zero_iff (i.castSucc.val + 1) (n + 1)).mp h
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hi : i.castSucc.val < n := i.isLt
  omega

lemma fromOne_castSucc_add (n : ℕ) (i : Fin n) :
    fromOne n i.castSucc + 1 = fromOne n i.succ := by
  rw [fromOne_apply, fromOne_apply, Fin.val_succ]
  have hi : i.castSucc.val = i.val := rfl
  rw [hi]
  push_cast
  ring

lemma fromOne_last_add (n : ℕ) : fromOne n (Fin.last n) + 1 = fromOne n 0 := by
  rw [fromOne_last, fromOne_apply]
  simp

/-- **The integral over a closed chain in which the step that leaves the time `0` is turned.** -/
theorem integral_cycle (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D)
    {T : X → X} (hT : Continuous T) (n : ℕ) :
    ∫ S : ZMod (n + 1) → X, ∏ t : ZMod (n + 1),
        (D (S t) * k (S t) (if t = 0 then T (S (t + 1)) else S (t + 1)))
        ∂(Measure.pi fun _ : ZMod (n + 1) ↦ μ) =
      ∫ x, D x * pathK μ k D n x (T x) ∂μ := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) (fromOne n))
      (Measure.pi fun _ : Fin (n + 1) ↦ μ) (Measure.pi fun _ : ZMod (n + 1) ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : ZMod (n + 1) ↦ μ) (fromOne n)
  have hS : ∀ (S : Fin (n + 1) → X) (i : Fin (n + 1)),
      MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) (fromOne n) S (fromOne n i) = S i :=
    fun S i ↦ Equiv.piCongrLeft_apply_apply (fun _ : ZMod (n + 1) ↦ X) (fromOne n) S i
  have hc : Continuous fun p : X × X ↦ k p.1 (T p.2) :=
    hk.comp (continuous_fst.prodMk (hT.comp continuous_snd))
  have hchain := integral_chain_fin μ hk hD n (fun y w ↦ k y (T w)) hc
  have hright : ∫ x, D x * (stepBefore μ k D)^[n] (fun y w ↦ k y (T w)) x x ∂μ =
      ∫ x, D x * pathK μ k D n x (T x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (fun r : ℝ ↦ D x * r) (iterate_stepBefore μ T n x x))
  rw [← hright, ← hchain, ← hmp.integral_comp' (fun S : ZMod (n + 1) → X ↦
    ∏ t : ZMod (n + 1), (D (S t) * k (S t) (if t = 0 then T (S (t + 1)) else S (t + 1))))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  change ∏ t : ZMod (n + 1),
      (D (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) (fromOne n) S t) *
        k (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) (fromOne n) S t)
          (if t = 0 then T (MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X)
              (fromOne n) S (t + 1))
            else MeasurableEquiv.piCongrLeft (fun _ : ZMod (n + 1) ↦ X) (fromOne n) S (t + 1))) =
    (∏ i : Fin n, D (S i.castSucc) * k (S i.castSucc) (S i.succ)) *
      (D (S (Fin.last n)) * k (S (Fin.last n)) (T (S 0)))
  rw [← Equiv.prod_comp (fromOne n), Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ite_eq_right (fromOne_castSucc_ne n i), fromOne_castSucc_add, hS, hS]
  · rw [ite_eq_left (fromOne_last n), fromOne_last_add, hS, hS]

/-! ## Part 3. One square -/

/-- **One square.** For two finite families `u`, `v` of functions, with
`⟨p, q⟩ = ∫ p z * D z * q z`:
`0 ≤ ∑ b, ∑ c, (⟨u b, u c⟩ * ⟨v b, v c⟩ - ⟨u b, v c⟩ * ⟨v b, u c⟩)`. -/
theorem gram_wedge {ι : Type*} [Fintype ι] {u v : ι → X → ℝ} (hu : ∀ i, Continuous (u i))
    (hv : ∀ i, Continuous (v i)) (hD : Continuous D) (hD0 : ∀ x, 0 ≤ D x) :
    0 ≤ ∑ b, ∑ c, ((∫ z, u b z * D z * u c z ∂μ) * (∫ z, v b z * D z * v c z ∂μ) -
      (∫ z, u b z * D z * v c z ∂μ) * (∫ z, v b z * D z * u c z ∂μ)) := by
  have hone : ∀ {p q : X → ℝ}, Continuous p → Continuous q →
      Continuous fun z ↦ p z * D z * q z := fun hp hq ↦ (hp.mul hD).mul hq
  have htwo : ∀ {p q r s : X → ℝ}, Continuous p → Continuous q → Continuous r → Continuous s →
      Integrable (fun w : X × X ↦ (p w.1 * D w.1 * q w.1) * (r w.2 * D w.2 * s w.2))
        (μ.prod μ) := fun hp hq hr hs ↦
    integrable_cont (((hone hp hq).comp continuous_fst).mul ((hone hr hs).comp continuous_snd))
  have h0 : 0 ≤ ∫ w : X × X, D w.1 * D w.2 *
      (∑ b, (u b w.1 * v b w.2 - v b w.1 * u b w.2)) ^ 2 ∂(μ.prod μ) :=
    integral_nonneg fun w ↦ mul_nonneg (mul_nonneg (hD0 _) (hD0 _)) (sq_nonneg _)
  let F : ι → ι → X × X → ℝ := fun b c w ↦
    ((u b w.1 * D w.1 * u c w.1) * (v b w.2 * D w.2 * v c w.2) -
      (u b w.1 * D w.1 * v c w.1) * (v b w.2 * D w.2 * u c w.2)) +
    ((v b w.1 * D w.1 * v c w.1) * (u b w.2 * D w.2 * u c w.2) -
      (v b w.1 * D w.1 * u c w.1) * (u b w.2 * D w.2 * v c w.2))
  have hF : ∀ b c, Integrable (F b c) (μ.prod μ) := fun b c ↦
    ((htwo (hu b) (hu c) (hv b) (hv c)).sub (htwo (hu b) (hv c) (hv b) (hu c))).add
      ((htwo (hv b) (hv c) (hu b) (hu c)).sub (htwo (hv b) (hu c) (hu b) (hv c)))
  have h1 : ∀ w : X × X, D w.1 * D w.2 *
      (∑ b, (u b w.1 * v b w.2 - v b w.1 * u b w.2)) ^ 2 = ∑ b, ∑ c, F b c w := by
    intro w
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [F]
    ring
  have h2 : ∀ b c, ∫ w, F b c w ∂(μ.prod μ) =
      2 * ((∫ z, u b z * D z * u c z ∂μ) * (∫ z, v b z * D z * v c z ∂μ) -
        (∫ z, u b z * D z * v c z ∂μ) * (∫ z, v b z * D z * u c z ∂μ)) := by
    intro b c
    have i1 := htwo (hu b) (hu c) (hv b) (hv c)
    have i2 := htwo (hu b) (hv c) (hv b) (hu c)
    have i3 := htwo (hv b) (hv c) (hu b) (hu c)
    have i4 := htwo (hv b) (hu c) (hu b) (hv c)
    have j1 : ∫ w, F b c w ∂(μ.prod μ) =
        (∫ w : X × X, ((u b w.1 * D w.1 * u c w.1) * (v b w.2 * D w.2 * v c w.2) -
          (u b w.1 * D w.1 * v c w.1) * (v b w.2 * D w.2 * u c w.2)) ∂(μ.prod μ)) +
        ∫ w : X × X, ((v b w.1 * D w.1 * v c w.1) * (u b w.2 * D w.2 * u c w.2) -
          (v b w.1 * D w.1 * u c w.1) * (u b w.2 * D w.2 * v c w.2)) ∂(μ.prod μ) :=
      integral_add (i1.sub i2) (i3.sub i4)
    have k1 := integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ u b z * D z * u c z)
      (fun z ↦ v b z * D z * v c z)
    have k2 := integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ u b z * D z * v c z)
      (fun z ↦ v b z * D z * u c z)
    have k3 := integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ v b z * D z * v c z)
      (fun z ↦ u b z * D z * u c z)
    have k4 := integral_prod_mul (μ := μ) (ν := μ) (fun z ↦ v b z * D z * u c z)
      (fun z ↦ u b z * D z * v c z)
    rw [j1, integral_sub i1 i2, integral_sub i3 i4, k1, k2, k3, k4]
    ring
  have h3 : ∫ w : X × X, D w.1 * D w.2 *
      (∑ b, (u b w.1 * v b w.2 - v b w.1 * u b w.2)) ^ 2 ∂(μ.prod μ) =
      2 * ∑ b, ∑ c, ((∫ z, u b z * D z * u c z ∂μ) * (∫ z, v b z * D z * v c z ∂μ) -
        (∫ z, u b z * D z * v c z ∂μ) * (∫ z, v b z * D z * u c z ∂μ)) := by
    calc ∫ w : X × X, D w.1 * D w.2 *
          (∑ b, (u b w.1 * v b w.2 - v b w.1 * u b w.2)) ^ 2 ∂(μ.prod μ)
        = ∫ w, ∑ b, ∑ c, F b c w ∂(μ.prod μ) :=
          integral_congr_ae (Filter.Eventually.of_forall h1)
      _ = ∑ b, ∫ w, ∑ c, F b c w ∂(μ.prod μ) :=
          integral_finsetSum Finset.univ fun b _ ↦
            integrable_finsetSum Finset.univ fun c _ ↦ hF b c
      _ = ∑ b, ∑ c, ∫ w, F b c w ∂(μ.prod μ) :=
          Finset.sum_congr rfl fun b _ ↦ integral_finsetSum Finset.univ fun c _ ↦ hF b c
      _ = ∑ b, ∑ c, 2 * ((∫ z, u b z * D z * u c z ∂μ) * (∫ z, v b z * D z * v c z ∂μ) -
            (∫ z, u b z * D z * v c z ∂μ) * (∫ z, v b z * D z * u c z ∂μ)) :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ h2 b c
      _ = 2 * ∑ b, ∑ c, ((∫ z, u b z * D z * u c z ∂μ) * (∫ z, v b z * D z * v c z ∂μ) -
            (∫ z, u b z * D z * v c z ∂μ) * (∫ z, v b z * D z * u c z ∂μ)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h3] at h0
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)).mp h0

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- **At every two points: the squares between the points against the turned values at each
point.** `E x y = ∫ f x z * D z * f y z`, and the turns `T a` keep `E`. -/
theorem sum_sq_turned_le {E : X → X → ℝ} {f : X → X → ℝ} (hf : ∀ x, Continuous (f x))
    (hD : Continuous D) (hD0 : ∀ x, 0 ≤ D x)
    (hE : ∀ x y, E x y = ∫ z, f x z * D z * f y z ∂μ) {T : A → X → X}
    (hTadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hET : ∀ a x y, E (T a x) (T a y) = E x y) (x y : X) :
    ∑ a, E x (T a y) ^ 2 ≤ ∑ a, E x (T a x) * E y (T a y) := by
  have hsymm : ∀ p q, E p q = E q p := fun p q ↦ by
    rw [hE, hE]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change f p z * D z * f q z = f q z * D z * f p z
    ring
  have hw : 0 ≤ ∑ b : A, ∑ c : A, (E (T b x) (T c x) * E (T (-b) y) (T (-c) y) -
      E (T b x) (T (-c) y) * E (T (-b) y) (T c x)) := by
    refine (gram_wedge μ (u := fun b : A ↦ f (T b x)) (v := fun b : A ↦ f (T (-b) y))
      (fun b ↦ hf _) (fun b ↦ hf _) hD hD0).trans_eq ?_
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hE (T b x) (T c x), hE (T (-b) y) (T (-c) y), hE (T b x) (T (-c) y),
      hE (T (-b) y) (T c x)]
  have e1 : ∀ b c, E (T b x) (T c x) = E x (T (c - b) x) := fun b c ↦ by
    rw [← hET b x (T (c - b) x), ← hTadd, add_sub_cancel]
  have e2 : ∀ b c, E (T (-b) y) (T (-c) y) = E y (T (c - b) y) := fun b c ↦ by
    rw [hsymm, ← hET (-c) y (T (c - b) y), ← hTadd, show -c + (c - b) = -b by abel]
  have e3 : ∀ b c, E (T b x) (T (-c) y) = E x (T (-(b + c)) y) := fun b c ↦ by
    rw [← hET b x (T (-(b + c)) y), ← hTadd, show b + -(b + c) = -c by abel]
  have e4 : ∀ b c, E (T (-b) y) (T c x) = E x (T (-(b + c)) y) := fun b c ↦ by
    rw [hsymm, ← hET c x (T (-(b + c)) y), ← hTadd, show c + -(b + c) = -b by abel]
  simp_rw [e1, e2, e3, e4, Finset.sum_sub_distrib] at hw
  have s1 : ∀ b : A, ∑ c, E x (T (c - b) x) * E y (T (c - b) y) =
      ∑ a, E x (T a x) * E y (T a y) := fun b ↦
    Equiv.sum_comp (Equiv.subRight b) fun a ↦ E x (T a x) * E y (T a y)
  have s2 : ∀ b : A, ∑ c, E x (T (-(b + c)) y) * E x (T (-(b + c)) y) =
      ∑ a, E x (T a y) ^ 2 := fun b ↦ by
    rw [← Equiv.sum_comp ((Equiv.addLeft b).trans (Equiv.neg A)) fun a ↦ E x (T a y) ^ 2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change E x (T (-(b + c)) y) * E x (T (-(b + c)) y) = E x (T (-(b + c)) y) ^ 2
    ring
  simp_rw [s1, s2, Finset.sum_const, nsmul_eq_mul] at hw
  have hcard : (0 : ℝ) < (Finset.univ : Finset A).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
  have hw' : 0 ≤ ((Finset.univ : Finset A).card : ℝ) *
      (∑ a, E x (T a x) * E y (T a y) - ∑ a, E x (T a y) ^ 2) := by
    rw [mul_sub]
    exact hw
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hcard).mp hw')

/-! ## Part 4. A chain of twice an even number of steps -/

/-- **A chain of twice an even number of steps.** The closed chain of `4 * (m + 1)` steps, times
the order of the group of turns, is at most the sum over the turns of the squares of the closed
chains of `2 * (m + 1)` steps with the turn. -/
theorem chain_double_le (hk : Continuous fun p : X × X ↦ k p.1 p.2) (hD : Continuous D)
    (hD0 : ∀ x, 0 ≤ D x) (hs : ∀ x y, k x y = k y x) {T : A → X → X}
    (hTc : ∀ a, Continuous (T a)) (hTm : ∀ a, MeasurePreserving (T a) μ μ)
    (hTadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hTk : ∀ a x y, k (T a x) (T a y) = k x y) (hTD : ∀ a x, D (T a x) = D x) (m : ℕ) :
    (Fintype.card A : ℝ) *
        ∫ x, D x * pathK μ k D ((m + m + 1) + (m + m + 1) + 1) x x ∂μ ≤
      ∑ a, (∫ x, D x * pathK μ k D (m + m + 1) x (T a x) ∂μ) ^ 2 := by
  set E : X → X → ℝ := pathK μ k D (m + m + 1) with hEdef
  have hEc : Continuous fun p : X × X ↦ E p.1 p.2 := continuous_pathK μ hk hD _
  have hEs : ∀ x y, E x y = E y x := pathK_symm μ hk hD hs _
  have hET : ∀ a x y, E (T a x) (T a y) = E x y := fun a ↦
    pathK_turn μ hk hD (hTm a) (hTk a) (hTD a) _
  have hE : ∀ x y, E x y = ∫ z, pathK μ k D m x z * D z * pathK μ k D m y z ∂μ := by
    intro x y
    rw [hEdef, pathK_comp μ hk hD m m x y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change pathK μ k D m x z * D z * pathK μ k D m z y =
      pathK μ k D m x z * D z * pathK μ k D m y z
    rw [pathK_symm μ hk hD hs m z y]
  have hpt := sum_sq_turned_le μ (f := pathK μ k D m)
    (fun x ↦ (continuous_pathK μ hk hD m).comp (continuous_const.prodMk continuous_id))
    hD hD0 hE hTadd hET
  have hEt : ∀ a, Continuous fun p : X × X ↦ E p.1 (T a p.2) := fun a ↦
    hEc.comp (continuous_fst.prodMk ((hTc a).comp continuous_snd))
  have hEd : ∀ a, Continuous fun x : X ↦ E x (T a x) := fun a ↦
    hEc.comp (continuous_id.prodMk (hTc a))
  -- the long chain, cut at two points
  have hlong : ∀ a, ∫ x, D x * pathK μ k D ((m + m + 1) + (m + m + 1) + 1) x x ∂μ =
      ∫ q : X × X, D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 ∂(μ.prod μ) := by
    intro a
    have hcq : Continuous fun q : X × X ↦ D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 :=
      ((hD.comp continuous_fst).mul (hD.comp continuous_snd)).mul ((hEt a).pow 2)
    rw [integral_prod _ (integrable_cont hcq)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change D x * pathK μ k D ((m + m + 1) + (m + m + 1) + 1) x x =
      ∫ y, D x * D y * E x (T a y) ^ 2 ∂μ
    have hcy : Continuous fun y : X ↦ D y * E x y ^ 2 :=
      hD.mul ((hEc.comp (continuous_const.prodMk continuous_id)).pow 2)
    calc D x * pathK μ k D ((m + m + 1) + (m + m + 1) + 1) x x
        = D x * ∫ y, D y * E x y ^ 2 ∂μ := by
          rw [pathK_comp μ hk hD (m + m + 1) (m + m + 1) x x]
          refine congrArg (fun r : ℝ ↦ D x * r)
            (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
          change E x y * D y * E y x = D y * E x y ^ 2
          rw [hEs y x]
          ring
      _ = D x * ∫ y, D (T a y) * E x (T a y) ^ 2 ∂μ :=
          congrArg (fun r : ℝ ↦ D x * r) (integral_turn μ (hTm a) hcy).symm
      _ = ∫ y, D x * D y * E x (T a y) ^ 2 ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          change D x * (D (T a y) * E x (T a y) ^ 2) = D x * D y * E x (T a y) ^ 2
          rw [hTD]
          ring
  have hshort : ∀ a, (∫ x, D x * E x (T a x) ∂μ) ^ 2 =
      ∫ q : X × X, (D q.1 * E q.1 (T a q.1)) * (D q.2 * E q.2 (T a q.2)) ∂(μ.prod μ) := by
    intro a
    rw [integral_prod_mul (μ := μ) (ν := μ) (fun x ↦ D x * E x (T a x))
      (fun x ↦ D x * E x (T a x)), sq]
  have hc1 : ∀ a, Continuous fun q : X × X ↦ D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 := fun a ↦
    ((hD.comp continuous_fst).mul (hD.comp continuous_snd)).mul ((hEt a).pow 2)
  have hc2 : ∀ a, Continuous fun q : X × X ↦
      (D q.1 * E q.1 (T a q.1)) * (D q.2 * E q.2 (T a q.2)) := fun a ↦
    ((hD.mul (hEd a)).comp continuous_fst).mul ((hD.mul (hEd a)).comp continuous_snd)
  calc (Fintype.card A : ℝ) *
        ∫ x, D x * pathK μ k D ((m + m + 1) + (m + m + 1) + 1) x x ∂μ
      = ∑ a : A, ∫ q : X × X, D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 ∂(μ.prod μ) := by
        rw [Finset.sum_congr rfl fun a _ ↦ (hlong a).symm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
    _ = ∫ q : X × X, ∑ a : A, D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 ∂(μ.prod μ) :=
        (integral_finsetSum Finset.univ fun a _ ↦ integrable_cont (hc1 a)).symm
    _ ≤ ∫ q : X × X, ∑ a : A, (D q.1 * E q.1 (T a q.1)) * (D q.2 * E q.2 (T a q.2))
          ∂(μ.prod μ) := by
        refine integral_mono (integrable_cont (continuous_finsetSum _ fun a _ ↦ hc1 a))
          (integrable_cont (continuous_finsetSum _ fun a _ ↦ hc2 a)) fun q ↦ ?_
        change ∑ a : A, D q.1 * D q.2 * E q.1 (T a q.2) ^ 2 ≤
          ∑ a : A, (D q.1 * E q.1 (T a q.1)) * (D q.2 * E q.2 (T a q.2))
        have h := mul_le_mul_of_nonneg_left (hpt q.1 q.2) (mul_nonneg (hD0 q.1) (hD0 q.2))
        rw [Finset.mul_sum, Finset.mul_sum] at h
        refine h.trans (le_of_eq (Finset.sum_congr rfl fun a _ ↦ ?_))
        ring
    _ = ∑ a : A, ∫ q : X × X, (D q.1 * E q.1 (T a q.1)) * (D q.2 * E q.2 (T a q.2))
          ∂(μ.prod μ) :=
        integral_finsetSum Finset.univ fun a _ ↦ integrable_cont (hc2 a)
    _ = ∑ a : A, (∫ x, D x * E x (T a x) ∂μ) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ (hshort a).symm

end Chain

/-! ## Part 5. One weight for each plaquette, in the variables of the slices -/

section Lattice

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The integral over all link fields of a product of one weight for each plaquette. -/
def plaqPartition (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (W : Plaquette4D N → G → ℝ) : ℝ :=
  ∫ U : Link4D N → G, ∏ p : Plaquette4D N, W p (plaquetteHolonomy4D U p) ∂(linkHaar4D G N)

variable {G}
variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The weight of the plaquettes between the slices `V` and `V'` at the time links `τ`. -/
def stepWeight (wt : Link3D M → G → ℝ) (τ : Site3D M → G) (V V' : Link3D M → G) : ℝ :=
  ∏ e : Link3D M, wt e (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)

variable (G) in
/-- The step from one slice to the next: the time links are integrated out. -/
def stepKernel (wt : Link3D M → G → ℝ) (V V' : Link3D M → G) : ℝ :=
  ∫ τ : Site3D M → G, stepWeight wt τ V V' ∂(siteHaar3D G M)

/-- The weight of the plaquettes of one slice. -/
def layerWeight (ws : Plaquette3D M → G → ℝ) (V : Link3D M → G) : ℝ :=
  ∏ q : Plaquette3D M, ws q (plaquetteHolonomy3D V q)

/-- A slice field times a field of group elements on the links of the slice. -/
def turn (c V : Link3D M → G) : Link3D M → G := fun e ↦ c e * V e

lemma turn_apply (c V : Link3D M → G) (e : Link3D M) : turn c V e = c e * V e := rfl

lemma continuous_stepWeight {wt : Link3D M → G → ℝ} (hwt : ∀ e, Continuous (wt e)) :
    Continuous fun q : ((Link3D M → G) × (Link3D M → G)) × (Site3D M → G) ↦
      stepWeight wt q.2 q.1.1 q.1.2 := by
  refine continuous_finsetProd _ fun e _ ↦ (hwt e).comp ?_
  exact ((((continuous_apply e.1).comp continuous_snd).mul
    ((continuous_apply e).comp (continuous_snd.comp continuous_fst))).mul
    ((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_snd).inv).mul
    ((continuous_apply e).comp (continuous_fst.comp continuous_fst)).inv

lemma continuous_stepKernel {wt : Link3D M → G → ℝ} (hwt : ∀ e, Continuous (wt e)) :
    Continuous fun p : (Link3D M → G) × (Link3D M → G) ↦ stepKernel G wt p.1 p.2 :=
  continuous_integral_compact (siteHaar3D G M)
    (fun (p : (Link3D M → G) × (Link3D M → G)) (τ : Site3D M → G) ↦ stepWeight wt τ p.1 p.2)
    (continuous_stepWeight hwt)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma continuous_plaquetteHolonomy3D (q : Plaquette3D M) :
    Continuous fun V : Link3D M → G ↦ plaquetteHolonomy3D V q :=
  (((continuous_apply (q.1, q.2.1.1)).mul
    (continuous_apply (shiftSite3D q.1 q.2.1.1, q.2.1.2))).mul
    (continuous_apply (shiftSite3D q.1 q.2.1.2, q.2.1.1)).inv).mul
    (continuous_apply (q.1, q.2.1.2)).inv

lemma continuous_layerWeight {ws : Plaquette3D M → G → ℝ} (hws : ∀ q, Continuous (ws q)) :
    Continuous (layerWeight ws : (Link3D M → G) → ℝ) :=
  continuous_finsetProd _ fun q _ ↦ (hws q).comp (continuous_plaquetteHolonomy3D q)

lemma layerWeight_nonneg {ws : Plaquette3D M → G → ℝ} (h0 : ∀ q u, 0 ≤ ws q u)
    (V : Link3D M → G) : 0 ≤ layerWeight ws V :=
  Finset.prod_nonneg fun q _ ↦ h0 q _

lemma continuous_turn (c : Link3D M → G) : Continuous (turn c : (Link3D M → G) → Link3D M → G) :=
  continuous_pi fun e ↦ continuous_const.mul (continuous_apply e)

lemma measurePreserving_turn (c : Link3D M → G) :
    MeasurePreserving (turn c) (sliceHaar3D G M) (sliceHaar3D G M) := by
  have hf : ∀ e : Link3D M, MeasurePreserving (fun u : G ↦ c e * u) (probHaar G) (probHaar G) :=
    fun e ↦ ⟨measurable_const_mul (c e), probHaar_mul_left G (c e)⟩
  exact MeasureTheory.measurePreserving_pi (fun _ : Link3D M ↦ probHaar G)
    (fun _ : Link3D M ↦ probHaar G) hf

/-- The step is symmetric for class functions with `wt e u⁻¹ = wt e u`. -/
lemma stepKernel_symm {wt : Link3D M → G → ℝ} (hwt : ∀ e, Continuous (wt e))
    (hcl : ∀ e (a u : G), wt e (a * u * a⁻¹) = wt e u) (hinv : ∀ e (u : G), wt e u⁻¹ = wt e u)
    (V V' : Link3D M → G) : stepKernel G wt V V' = stepKernel G wt V' V := by
  have hc : Continuous fun τ : Site3D M → G ↦ stepWeight wt τ V' V :=
    (continuous_stepWeight hwt).comp
      ((continuous_const : Continuous fun _ : Site3D M → G ↦ (V', V)).prodMk continuous_id)
  unfold stepKernel
  rw [← integral_turn (siteHaar3D G M) (measurePreserving_siteHaar3D_inv G (M := M)) hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  change stepWeight wt τ V V' = stepWeight wt τ⁻¹ V' V
  unfold stepWeight
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Pi.inv_apply, Pi.inv_apply, ← hinv e (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹),
    ← hcl e (τ e.1)⁻¹ (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹)⁻¹]
  congr 1
  group

/-- A turn of both slices by central elements does not change the step. -/
lemma stepKernel_turn {wt : Link3D M → G → ℝ} {c : Link3D M → G}
    (hc : ∀ e, c e ∈ Subgroup.center G) (V V' : Link3D M → G) :
    stepKernel G wt (turn c V) (turn c V') = stepKernel G wt V V' := by
  unfold stepKernel stepWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hcomm : ∀ g : G, g * c e = c e * g := Subgroup.mem_center_iff.mp (hc e)
  rw [turn_apply, turn_apply]
  congr 1
  calc τ e.1 * (c e * V' e) * (τ (shiftSite3D e.1 e.2))⁻¹ * (c e * V e)⁻¹
      = (τ e.1 * c e) * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹ * (c e)⁻¹ := by group
    _ = c e * (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹) * (c e)⁻¹ := by
        rw [hcomm (τ e.1)]
        group
    _ = τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹ := by
        rw [← hcomm (τ e.1 * V' e * (τ (shiftSite3D e.1 e.2))⁻¹ * (V e)⁻¹), mul_inv_cancel_right]

/-- A turn by central elements whose value at the link `(x, i)` depends on `x i` alone does not
change the holonomies of the slice. -/
lemma plaquetteHolonomy3D_turn {c : Link3D M → G} (hc : ∀ e, c e ∈ Subgroup.center G)
    (hcl : ∀ (x : Site3D M) (i j : Fin 3), i ≠ j → c (shiftSite3D x j, i) = c (x, i))
    (V : Link3D M → G) (q : Plaquette3D M) :
    plaquetteHolonomy3D (turn c V) q = plaquetteHolonomy3D V q := by
  rcases q with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  have hne : i ≠ j := ne_of_lt hij
  have h1 : ∀ g : G, g * c (x, i) = c (x, i) * g := Subgroup.mem_center_iff.mp (hc _)
  have h2 : ∀ g : G, g * c (x, j) = c (x, j) * g := Subgroup.mem_center_iff.mp (hc _)
  simp only [plaquetteHolonomy3D, turn_apply]
  rw [hcl x j i hne.symm, hcl x i j hne]
  calc c (x, i) * V (x, i) * (c (x, j) * V (shiftSite3D x i, j)) *
        (c (x, i) * V (shiftSite3D x j, i))⁻¹ * (c (x, j) * V (x, j))⁻¹
      = c (x, i) * (V (x, i) * c (x, j)) * V (shiftSite3D x i, j) *
        (V (shiftSite3D x j, i))⁻¹ * (c (x, i))⁻¹ * (V (x, j))⁻¹ * (c (x, j))⁻¹ := by group
    _ = c (x, i) * c (x, j) * (V (x, i) * V (shiftSite3D x i, j) *
        (V (shiftSite3D x j, i))⁻¹) * (c (x, i))⁻¹ * (V (x, j))⁻¹ * (c (x, j))⁻¹ := by
        rw [h2 (V (x, i))]
        group
    _ = c (x, j) * (V (x, i) * V (shiftSite3D x i, j) *
        (V (shiftSite3D x j, i))⁻¹) * (V (x, j))⁻¹ * (c (x, j))⁻¹ := by
        rw [← h1 (c (x, j)), mul_assoc (c (x, j)) (c (x, i)),
          ← h1 (V (x, i) * V (shiftSite3D x i, j) * (V (shiftSite3D x j, i))⁻¹)]
        group
    _ = V (x, i) * V (shiftSite3D x i, j) * (V (shiftSite3D x j, i))⁻¹ * (V (x, j))⁻¹ := by
        rw [mul_assoc (c (x, j)), ← h2, mul_inv_cancel_right]

lemma layerWeight_turn {ws : Plaquette3D M → G → ℝ} {c : Link3D M → G}
    (hc : ∀ e, c e ∈ Subgroup.center G)
    (hcl : ∀ (x : Site3D M) (i j : Fin 3), i ≠ j → c (shiftSite3D x j, i) = c (x, i))
    (V : Link3D M → G) : layerWeight ws (turn c V) = layerWeight ws V := by
  unfold layerWeight
  exact Finset.prod_congr rfl fun q _ ↦ by rw [plaquetteHolonomy3D_turn hc hcl V q]

variable (G) in
/-- **The integral of the plaquette weights in the variables of the slices.** The weights are
constant in time, except that the plaquettes that leave the time `0` see the field `c` of central
elements. -/
theorem plaqPartition_slice (L : ℕ) [NeZero L] {W : Plaquette4D (cons4 L M) → G → ℝ}
    {wt : Link3D M → G → ℝ} {ws : Plaquette3D M → G → ℝ} {c : Link3D M → G}
    (hwt : ∀ e, Continuous (wt e)) (hws : ∀ q, Continuous (ws q))
    (hc : ∀ e, c e ∈ Subgroup.center G)
    (hWt : ∀ (t : ZMod L) (e : Link3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inl (t, e))) u = wt e ((if t = 0 then c e else 1) * u))
    (hWs : ∀ (t : ZMod L) (q : Plaquette3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inr (t, q))) u = ws q u) :
    plaqPartition G (cons4 L M) W =
      ∫ S : ZMod L → Link3D M → G, ∏ t : ZMod L, (layerWeight ws (S t) *
        stepKernel G wt (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
        ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := by
  have hpt : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G),
      ∏ p, W p (plaquetteHolonomy4D (sliceSplit G L M (T, S)) p) =
        ∏ t : ZMod L, (layerWeight ws (S t) *
          stepWeight wt (T t) (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1))) := by
    intro T S
    rw [← (plaqSplitEquiv L M).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type,
      Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
    congr 1
    · unfold layerWeight
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [hWs]
      congr 1
      rw [plaqSplitEquiv_inr]
      dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
      rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
        sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
    · unfold stepWeight
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
      rw [hWt]
      congr 1
      have hhol : plaquetteHolonomy4D (sliceSplit G L M (T, S))
            (plaqSplitEquiv L M (Sum.inl (t, (x, a)))) =
          T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by
        rw [plaqSplitEquiv_inl]
        dsimp only [plaquetteHolonomy4D]
        rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
          sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
      rw [hhol]
      by_cases ht : t = 0
      · rw [ite_eq_left ht, ite_eq_left ht, turn_apply]
        have hcomm : T t x * c (x, a) = c (x, a) * T t x :=
          Subgroup.mem_center_iff.mp (hc (x, a)) (T t x)
        calc c (x, a) * (T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹)
            = c (x, a) * T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ *
                (S t (x, a))⁻¹ := by group
          _ = T t x * (c (x, a) * S (t + 1) (x, a)) * (T t (shiftSite3D x a))⁻¹ *
                (S t (x, a))⁻¹ := by
              rw [← hcomm]
              group
      · rw [ite_eq_right ht, ite_eq_right ht, one_mul]
  have hnext : ∀ t : ZMod L, Continuous fun S : ZMod L → Link3D M → G ↦
      (if t = 0 then turn c (S (t + 1)) else S (t + 1)) := by
    intro t
    by_cases ht : t = 0
    · have h : (fun S : ZMod L → Link3D M → G ↦
          (if t = 0 then turn c (S (t + 1)) else S (t + 1))) = fun S ↦ turn c (S (t + 1)) :=
        funext fun S ↦ ite_eq_left ht
      rw [h]
      exact (continuous_turn c).comp (continuous_apply _)
    · have h : (fun S : ZMod L → Link3D M → G ↦
          (if t = 0 then turn c (S (t + 1)) else S (t + 1))) = fun S ↦ S (t + 1) :=
        funext fun S ↦ ite_eq_right ht
      rw [h]
      exact continuous_apply _
  have hcont : Continuous fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      ∏ t : ZMod L, (layerWeight ws (p.2 t) *
        stepWeight wt (p.1 t) (p.2 t) (if t = 0 then turn c (p.2 (t + 1)) else p.2 (t + 1))) := by
    refine continuous_finsetProd _ fun t _ ↦ ?_
    refine ((continuous_layerWeight hws).comp ((continuous_apply t).comp continuous_snd)).mul ?_
    exact (continuous_stepWeight hwt).comp ((((continuous_apply t).comp continuous_snd).prodMk
      ((hnext t).comp continuous_snd)).prodMk ((continuous_apply t).comp continuous_fst))
  calc plaqPartition G (cons4 L M) W
      = ∫ p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G),
          ∏ t : ZMod L, (layerWeight ws (p.2 t) *
            stepWeight wt (p.1 t) (p.2 t) (if t = 0 then turn c (p.2 (t + 1)) else p.2 (t + 1)))
          ∂((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
            (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) := by
        unfold plaqPartition
        rw [← (measurePreserving_sliceSplit G L M).integral_comp'
          (fun U ↦ ∏ p, W p (plaquetteHolonomy4D U p))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hpt p.1 p.2)
    _ = ∫ S : ZMod L → Link3D M → G, ∫ T : ZMod L → Site3D M → G,
          ∏ t : ZMod L, (layerWeight ws (S t) *
            stepWeight wt (T t) (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
          ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)
          ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) :=
        integral_prod_symm _ (integrable_cont hcont)
    _ = ∫ S : ZMod L → Link3D M → G, ∏ t : ZMod L, (layerWeight ws (S t) *
          stepKernel G wt (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
          ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
        change ∫ T : ZMod L → Site3D M → G, ∏ t : ZMod L, (layerWeight ws (S t) *
            stepWeight wt (T t) (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
            ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M) =
          ∏ t : ZMod L, (layerWeight ws (S t) *
            stepKernel G wt (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
        rw [integral_fintype_pi_prod (siteHaar3D G M)
          (fun (t : ZMod L) (τ : Site3D M → G) ↦ layerWeight ws (S t) *
            stepWeight wt τ (S t) (if t = 0 then turn c (S (t + 1)) else S (t + 1)))
          (fun t ↦ continuous_const.mul ((continuous_stepWeight hwt).comp
            ((continuous_const : Continuous fun _ : Site3D M → G ↦
              (S t, if t = 0 then turn c (S (t + 1)) else S (t + 1))).prodMk continuous_id)))]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [integral_const_mul]
        rfl

variable (G) in
/-- **The integral of the plaquette weights as a closed chain of steps with one turn.** -/
theorem plaqPartition_eq_pathK {L n : ℕ} [NeZero L] (hL : L = n + 1)
    {W : Plaquette4D (cons4 L M) → G → ℝ} {wt : Link3D M → G → ℝ} {ws : Plaquette3D M → G → ℝ}
    {c : Link3D M → G} (hwt : ∀ e, Continuous (wt e)) (hws : ∀ q, Continuous (ws q))
    (hc : ∀ e, c e ∈ Subgroup.center G)
    (hWt : ∀ (t : ZMod L) (e : Link3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inl (t, e))) u = wt e ((if t = 0 then c e else 1) * u))
    (hWs : ∀ (t : ZMod L) (q : Plaquette3D M) (u : G),
      W (plaqSplitEquiv L M (Sum.inr (t, q))) u = ws q u) :
    plaqPartition G (cons4 L M) W =
      ∫ V, layerWeight ws V *
        pathK (sliceHaar3D G M) (stepKernel G wt) (layerWeight ws) n V (turn c V)
        ∂(sliceHaar3D G M) := by
  subst hL
  rw [plaqPartition_slice G (n + 1) hwt hws hc hWt hWs]
  exact integral_cycle (sliceHaar3D G M) (continuous_stepKernel hwt) (continuous_layerWeight hws)
    (continuous_turn c) n

variable (G) in
/-- **An even side of a torus is doubled.** The weights are constant in time. The side `L` is
even; `L₂` is its double. `A` is a finite abelian group of central turns `c a` of the links of the
slice, the value of `c a` at the link `(x, i)` depends on `x i` alone, and `W a` are the weights on
the torus of the side `L` whose plaquettes that leave the time `0` see `c a`. -/
theorem plaqPartition_double_le {L L₂ m : ℕ} [NeZero L] [NeZero L₂] (hL : L = 2 * (m + 1))
    (hL₂ : L₂ = 2 * L) {A : Type*} [AddCommGroup A] [Fintype A]
    {wt : Link3D M → G → ℝ} {ws : Plaquette3D M → G → ℝ} {c : A → Link3D M → G}
    (hwt : ∀ e, Continuous (wt e)) (hws : ∀ q, Continuous (ws q)) (hws0 : ∀ q u, 0 ≤ ws q u)
    (hcls : ∀ e (a u : G), wt e (a * u * a⁻¹) = wt e u) (hinv : ∀ e (u : G), wt e u⁻¹ = wt e u)
    (hc : ∀ a e, c a e ∈ Subgroup.center G) (hadd : ∀ a b e, c (a + b) e = c a e * c b e)
    (hcl : ∀ a (x : Site3D M) (i j : Fin 3), i ≠ j → c a (shiftSite3D x j, i) = c a (x, i))
    {W₂ : Plaquette4D (cons4 L₂ M) → G → ℝ} {W : A → Plaquette4D (cons4 L M) → G → ℝ}
    (hW₂t : ∀ (t : ZMod L₂) (e : Link3D M) (u : G),
      W₂ (plaqSplitEquiv L₂ M (Sum.inl (t, e))) u = wt e u)
    (hW₂s : ∀ (t : ZMod L₂) (q : Plaquette3D M) (u : G),
      W₂ (plaqSplitEquiv L₂ M (Sum.inr (t, q))) u = ws q u)
    (hWt : ∀ a (t : ZMod L) (e : Link3D M) (u : G),
      W a (plaqSplitEquiv L M (Sum.inl (t, e))) u = wt e ((if t = 0 then c a e else 1) * u))
    (hWs : ∀ a (t : ZMod L) (q : Plaquette3D M) (u : G),
      W a (plaqSplitEquiv L M (Sum.inr (t, q))) u = ws q u) :
    (Fintype.card A : ℝ) * plaqPartition G (cons4 L₂ M) W₂ ≤
      ∑ a, plaqPartition G (cons4 L M) (W a) ^ 2 := by
  have hone : ∀ V : Link3D M → G, turn (fun _ ↦ (1 : G)) V = V := fun V ↦ by
    funext e
    rw [turn_apply, one_mul]
  have hlong := plaqPartition_eq_pathK G (L := L₂) (n := (m + m + 1) + (m + m + 1) + 1)
    (by omega) (c := fun _ ↦ (1 : G)) hwt hws (fun _ ↦ Subgroup.one_mem _)
    (fun t e u ↦ by rw [hW₂t]; simp) hW₂s
  simp_rw [hone] at hlong
  have hshort := fun a ↦ plaqPartition_eq_pathK G (L := L) (n := m + m + 1) (by omega)
    hwt hws (hc a) (hWt a) (hWs a)
  rw [hlong]
  simp_rw [hshort]
  exact chain_double_le (sliceHaar3D G M) (continuous_stepKernel hwt)
    (continuous_layerWeight hws) (layerWeight_nonneg hws0) (stepKernel_symm hwt hcls hinv)
    (T := fun a ↦ turn (c a)) (fun a ↦ continuous_turn (c a))
    (fun a ↦ measurePreserving_turn (c a))
    (fun a b V ↦ by funext e; rw [turn_apply, turn_apply, turn_apply, hadd, mul_assoc])
    (fun a ↦ stepKernel_turn (hc a)) (fun a ↦ layerWeight_turn (hc a) (hcl a)) m

end Lattice

end

end Aperanton.EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D
