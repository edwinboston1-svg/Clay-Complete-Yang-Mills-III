/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aperanton.TheEffectiveWeightOfATowerIsAnIntegralOverCellsWithAWeightForTheTurnsOfEverySite4D
/-!
# The finest field of a tower of block steps has Wilson's law

Namespace `Aperanton.FinestFieldOfATowerHasWilsonsLaw4D`.

## What it binds

The tower of `T` block steps with random frames over Wilson's weight of root 3002, for a compact
group `G`, a continuous function `s`, every coupling `β`, every sequence of sides `L` and of
sharpnesses `m`, `a`; its effective weight `effWeight` of root 3086; Wilson's partition function
`wilsonPartition4D` and the defect `swapDefect4D` of its logarithm between the tori
`(l, 2l, 2l, 2l)` and `(2l, 2l, 2l, 2l)`. `Var` are all variables of a tower: the links of the
coarsest lattice and the cells. `Drawn` is what one step draws over the links of the finer lattice:
the frames, and the links of the coarser lattice.

## What it proves

1. KERNELS ONE AFTER THE OTHER (`lintegral_kernels`): factors of which each has the integral one
   over some coordinates that no later factor reads integrate to one.
2. ONE STEP HAS THE INTEGRAL ONE (`lintegral_drawn`) over what it draws, for every fine field.
3. THE FINEST FIELD HAS WILSON'S LAW (`lintegral_finest`): with the coarsest field drawn from Haar's
   measure and the cells from the density of the tower over it, the integral of every function of
   the finest field is the one with Wilson's weight at the coupling `β` on the finest lattice.
4. THE PARTITION FUNCTION (`integral_effWeight`): the integral of the effective weight over the
   coarsest fields is Wilson's partition function of the finest lattice. So the effective weight,
   divided by it, is the density of the law of the coarsest field (`continuous_effWeight`: it is
   continuous).
5. THE DEFECT AT A SCHEDULED BOX (`swapDefect4D_eq_effWeight`): for the side
   `n L 0 L 1 ... L (T - 1)` it is twice the logarithm of the integral of the effective weight over
   the coarsest torus `(n, 2n, 2n, 2n)` less the one over `(2n, 2n, 2n, 2n)`.

## The use

The exchange across a clean layer is a statement on the effective weight of a tower. By items 3 and
4 this weight is the law of the coarsest field that Wilson's normalised law on the finest torus has,
with its periodic boundary and for every number of steps, and by item 5 the condition of a cold box
is a statement on the effective weights of two coarsest tori.

## The proof

A step reads the links of the finer lattice and draws the frames and the coarser links. Its density
is divided by the integral over the frames, and the law of a coarse link by its own one, so the
integral over what is drawn is one. The steps are integrated from the coarsest to the finest: what a
step draws is read by no later step and by no function of the finest field.

## The row

Root 3002 has the density of all links and frames over a coarsest field and divides by its integral.
Here this integral is given its meaning.

## The constants at the values the hypotheses force

There is no constant: the identities hold for all sides, sharpnesses and couplings.

## The controls

`T = 0`: the coarsest lattice is the finest one, the effective weight is Wilson's weight and the
identities are the definitions. `m = a = 0`: the frames and the coarser links are drawn from Haar's
measure alone. The forged claim has the partition function at twice the coupling.

## The names it supplies

`lintegral_read`; `lintegral_kernels`; `Var`; `Drawn`; `drawn`; `finest`; `isLink`;
`drawn_injective`; `finest_injective`; `allLinks`; `allFrames`; `withOnes`; `allLinks_eq`;
`allFrames_eq`; `allLinks_last`; `drawnSet`; `mem_drawnSet`; `inl_notMem`; `link_notMem`;
`frame_notMem`; `allLinks_congr`; `allFrames_congr`; `continuous_frameDensity_all`;
`lintegral_pairs`; `onesOff`; `lintegral_onesOff`; `lintegral_all`; `continuous_onesOff`;
`continuous_someFrames`; `lintegral_someFrames`; `continuous_withOnes`; `lintegral_drawn`;
`stepDensity`; `continuous_allLinks`; `continuous_allFrames`; `continuous_stepDensity`;
`stepDensity_nonneg`; `lmarginal_stepDensity`; `lintegral_steps`; `allDensity`; `allDensity_eq`;
`continuous_allDensity`; `continuous_towerDensity_all`; `continuous_effWeight`;
`lintegral_finest`; `integral_effWeight`; `wilsonPartition4D_congr`; `swapDefect4D_eq_effWeight`.

## The domain of the statements

Compact groups with a countable base, continuous functions `s`, tori of four dimensions with any
sides, any number of steps; `β` nonnegative in item 5, as in the definition of the defect.
-/

set_option autoImplicit false

namespace Aperanton.FinestFieldOfATowerHasWilsonsLaw4D

open MeasureTheory Function
open scoped ENNReal
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ARoughPlaquetteIsRareOverEveryCoarseFieldOfAStepWithRandomFrames4D
open Aperanton.LinksAndFramesOfATowerAsCells4D (Beside)
open Aperanton.TowerWithASideForEachStep4D
open Aperanton.ExchangeOnTheLawOfATowerWithASideForEachStep4D
open Aperanton.EffectiveWeightOfATowerWithASideForEachStep4D (effWeight effWeight_pos)
open Aperanton.TowerWithWeightsForTheTurnsOfItsSites4D (frameDensity_congr)

noncomputable section

/-! ## 1. Integrals over products: some coordinates, and kernels one after the other -/

section Products

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- THE VALUES AT DIFFERENT PLACES of a product of copies of one probability space: a function of
them has the integral that it has over the product of these places alone. -/
theorem lintegral_read {κ : Type*} [Fintype κ] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {e : κ → ι} (he : Injective e)
    {f : (κ → Y) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ι → Y, f (fun k ↦ x (e k)) ∂Measure.pi (fun _ ↦ ν) =
      ∫⁻ z, f z ∂Measure.pi fun _ : κ ↦ ν := by
  classical
  have hm : Measurable fun x : ι → Y ↦ f fun k ↦ x (e k) :=
    hf.comp (Measurable.of_eval fun k ↦ measurable_pi_apply (e k))
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ∫⁻ z, f z ∂Measure.pi fun _ : κ ↦ ν := ⟨_, rfl⟩
  have h1 : (∫⋯∫⁻_Finset.univ.image e, (fun x : ι → Y ↦ f fun k ↦ x (e k)) ∂fun _ ↦ ν) =
      ∫⋯∫⁻_Finset.univ.image e, (fun _ : ι → Y ↦ c) ∂fun _ ↦ ν := by
    funext x
    have h2 := lmarginal_image (μ := fun _ : ι ↦ ν) he Finset.univ hf x
    have h3 : (∫⋯∫⁻_Finset.univ.image e, (fun _ : ι → Y ↦ c) ∂fun _ ↦ ν) x = c := by
      unfold lmarginal
      rw [lintegral_const, measure_univ, mul_one]
    rw [h3, hc]
    refine h2.trans ?_
    rw [lmarginal_univ]
  rw [lintegral_eq_of_lmarginal_eq _ hm measurable_const h1, lintegral_const, measure_univ,
    mul_one, hc]

/-- KERNELS ONE AFTER THE OTHER. The factor `k j` has the integral one over the coordinates in
`S j`, and neither `Φ` nor the factors after `k j` read these coordinates. Then all factors
integrate to one, from the first to the last. -/
theorem lintegral_kernels {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {T : ℕ} {S : ℕ → Finset ι} {k : ℕ → (∀ i, X i) → ℝ≥0∞}
    {Φ : (∀ i, X i) → ℝ≥0∞} (hΦ : Measurable Φ) (hk : ∀ j, Measurable (k j))
    (h1 : ∀ j < T, ∀ x, (∫⋯∫⁻_S j, k j ∂μ) x = 1)
    (h2 : ∀ j < T, ∀ i < T, j < i → ∀ x x' : ∀ i, X i, (∀ o ∉ S j, x o = x' o) → k i x = k i x')
    (h3 : ∀ j < T, ∀ x x' : ∀ i, X i, (∀ o ∉ S j, x o = x' o) → Φ x = Φ x') :
    ∫⁻ x, Φ x * ∏ j ∈ Finset.range T, k j x ∂Measure.pi μ = ∫⁻ x, Φ x ∂Measure.pi μ := by
  have key : ∀ n ≤ T, ∫⁻ x, Φ x * ∏ j ∈ Finset.Ico 0 T, k j x ∂Measure.pi μ =
      ∫⁻ x, Φ x * ∏ j ∈ Finset.Ico n T, k j x ∂Measure.pi μ := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      have hn' : n < T := hn
      obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (∀ i, X i) → ℝ≥0∞, ∀ x,
          Ψ x = Φ x * ∏ j ∈ Finset.Ico (n + 1) T, k j x := ⟨_, fun _ ↦ rfl⟩
      have hΨm : Measurable Ψ := by
        have e : Ψ = fun x ↦ Φ x * ∏ j ∈ Finset.Ico (n + 1) T, k j x := funext hΨ
        rw [e]
        exact hΦ.mul (Finset.measurable_fun_prod _ fun j _ ↦ hk j)
      have h4 : ∀ x, Φ x * ∏ j ∈ Finset.Ico n T, k j x = Ψ x * k n x := fun x ↦ by
        rw [hΨ, Finset.prod_eq_prod_Ico_succ_bot hn', mul_assoc, mul_comm (k n x)]
      have h5 : ∀ x x' : ∀ i, X i, (∀ o ∉ S n, x o = x' o) → Ψ x = Ψ x' := fun x x' h ↦ by
        rw [hΨ, hΨ, h3 n hn' x x' h]
        refine congrArg (Φ x' * ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
        obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
        exact h2 n hn' j j2 j1 x x' h
      rw [ih hn'.le, lintegral_congr h4, ← lintegral_congr hΨ]
      refine lintegral_eq_of_lmarginal_eq (S n) (hΨm.mul (hk n)) hΨm (funext fun x ↦ ?_)
      have h6 : ∀ y, Ψ (updateFinset x (S n) y) = Ψ x := fun y ↦ h5 _ _ fun o ho ↦ by
        unfold updateFinset
        exact dite_eq_right ho
      have h7 : (∫⋯∫⁻_S n, (fun x ↦ Ψ x * k n x) ∂μ) x = Ψ x * (∫⋯∫⁻_S n, k n ∂μ) x := by
        unfold lmarginal
        simp only [h6]
        exact lintegral_const_mul _ ((hk n).comp measurable_updateFinset)
      have h8 : (∫⋯∫⁻_S n, Ψ ∂μ) x = Ψ x := by
        unfold lmarginal
        simp only [h6]
        rw [lintegral_const, measure_univ, mul_one]
      rw [h7, h8, h1 n hn', mul_one]
  have h := key T le_rfl
  simp only [Finset.Ico_self, Finset.prod_empty, mul_one] at h
  rw [← h, Finset.range_eq_Ico]

end Products

/-! ## 2. All variables of a tower, and what one step draws -/

section Variables

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ}

/-- ALL VARIABLES OF A TOWER: the links of the coarsest lattice and the cells. -/
abbrev Var (N : Fin 4 → ℕ) (L : ℕ → ℕ) (T : ℕ) : Type := Link4D (side N L 0) ⊕ Cell N L T

/-- WHAT THE STEP `j` DRAWS over the links of the depth `j + 1`: the frames of the coarse sites at
the fine sites beside them, and the links of the depth `j`. -/
abbrev Drawn (N : Fin 4 → ℕ) (L : ℕ → ℕ) (j : ℕ) : Type :=
  {p : Site4D (side N L j) × Site4D (side N L (j + 1)) // Beside (L j) p.1 p.2} ⊕
    Link4D (side N L j)

/-- The place of a drawn value among all variables. -/
def drawn : (j : ℕ) → j < T → Drawn N L j → Var N L T
  | 0, h, Sum.inl p => Sum.inr ⟨0, h, Sum.inl p⟩
  | 0, _, Sum.inr e => Sum.inl e
  | j + 1, h, Sum.inl p => Sum.inr ⟨j + 1, h, Sum.inl p⟩
  | j + 1, h, Sum.inr e => Sum.inr ⟨j, (Nat.lt_succ_self j).trans h, Sum.inr e⟩

/-- The place of a link of the finest lattice among all variables. -/
def finest : (T : ℕ) → Link4D (side N L T) → Var N L T
  | 0, e => Sum.inl e
  | T + 1, e => Sum.inr ⟨T, Nat.lt_succ_self T, Sum.inr e⟩

/-- A link is told from a frame. -/
def isLink (c : Cell N L T) : Bool := c.kind.isRight

theorem drawn_injective {j : ℕ} (h : j < T) : Injective (drawn (N := N) (L := L) j h) := by
  intro a b hab
  cases j with
  | zero =>
    rcases a with a | a <;> rcases b with b | b
    · have h1 : (⟨0, h, Sum.inl a⟩ : Cell N L T) = ⟨0, h, Sum.inl b⟩ := Sum.inr.inj hab
      cases h1
      rfl
    · exact absurd hab Sum.inr_ne_inl
    · exact absurd hab Sum.inl_ne_inr
    · have h1 : a = b := Sum.inl.inj hab
      rw [h1]
  | succ j =>
    have hj : j < T := (Nat.lt_succ_self j).trans h
    rcases a with a | a <;> rcases b with b | b
    · have h1 : (⟨j + 1, h, Sum.inl a⟩ : Cell N L T) = ⟨j + 1, h, Sum.inl b⟩ := Sum.inr.inj hab
      cases h1
      rfl
    · have h1 : (⟨j + 1, h, Sum.inl a⟩ : Cell N L T) = ⟨j, hj, Sum.inr b⟩ := Sum.inr.inj hab
      exact absurd (congrArg isLink h1) Bool.false_ne_true
    · have h1 : (⟨j, hj, Sum.inr a⟩ : Cell N L T) = ⟨j + 1, h, Sum.inl b⟩ := Sum.inr.inj hab
      exact absurd (congrArg isLink h1).symm Bool.false_ne_true
    · have h1 : (⟨j, hj, Sum.inr a⟩ : Cell N L T) = ⟨j, hj, Sum.inr b⟩ := Sum.inr.inj hab
      cases h1
      rfl

theorem finest_injective : Injective (finest (N := N) (L := L) T) := by
  intro a b hab
  cases T with
  | zero => exact Sum.inl.inj hab
  | succ T =>
    have h1 : (⟨T, Nat.lt_succ_self T, Sum.inr a⟩ : Cell N L (T + 1)) =
        ⟨T, Nat.lt_succ_self T, Sum.inr b⟩ := Sum.inr.inj hab
    cases h1
    rfl

variable {G : Type*}

/-- The links of the depth `j`, read off all variables. -/
def allLinks [One G] (z : Var N L T → G) (j : ℕ) : Link4D (side N L j) → G :=
  links (fun e ↦ z (Sum.inl e)) (fun c ↦ z (Sum.inr c)) j

/-- The frames of the step `j`, read off all variables. -/
def allFrames [One G] (z : Var N L T → G) (j : ℕ) :
    Site4D (side N L j) × Site4D (side N L (j + 1)) → G := frames (fun c ↦ z (Sum.inr c)) j

open scoped Classical in
/-- The frames that a step draws, with the unit at the pairs of sites that are not beside each
other. -/
def withOnes [One G] {j : ℕ} (v : Drawn N L j → G)
    (p : Site4D (side N L j) × Site4D (side N L (j + 1))) : G :=
  if hp : Beside (L j) p.1 p.2 then v (Sum.inl ⟨p, hp⟩) else 1

theorem allLinks_eq [One G] (z : Var N L T → G) {j : ℕ} (h : j < T) :
    allLinks z j = fun e ↦ z (drawn j h (Sum.inr e)) := by
  funext e
  cases j with
  | zero => rfl
  | succ j => exact dite_eq_left ((Nat.lt_succ_self j).trans h)

theorem allFrames_eq [One G] (z : Var N L T → G) {j : ℕ} (h : j < T) :
    allFrames z j = withOnes fun k ↦ z (drawn j h k) := by
  funext p
  unfold allFrames frames withOnes
  by_cases hp : Beside (L j) p.1 p.2
  · rw [dite_eq_left (show j < T ∧ Beside (L j) p.1 p.2 from ⟨h, hp⟩), dite_eq_left hp]
    cases j <;> rfl
  · rw [dite_eq_right fun h' : j < T ∧ Beside (L j) p.1 p.2 ↦ hp h'.2, dite_eq_right hp]

theorem allLinks_last [One G] (z : Var N L T → G) :
    allLinks z T = fun e ↦ z (finest T e) := by
  funext e
  cases T with
  | zero => rfl
  | succ T => exact dite_eq_left (Nat.lt_succ_self T)

variable [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- The variables that the step `j` draws. -/
def drawnSet (N : Fin 4 → ℕ) (L : ℕ → ℕ) (T : ℕ) [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]
    (j : ℕ) : Finset (Var N L T) := by
  classical
  exact if h : j < T then Finset.univ.image (drawn j h) else ∅

theorem mem_drawnSet {j : ℕ} (h : j < T) {o : Var N L T} :
    o ∈ drawnSet N L T j ↔ ∃ k, drawn j h k = o := by
  unfold drawnSet
  rw [dite_eq_left h, Finset.mem_image]
  exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩⟩

/-- A coarsest link is drawn by the first step alone. -/
theorem inl_notMem {j : ℕ} (h : j < T) (hj : 0 ≠ j) (e : Link4D (side N L 0)) :
    (Sum.inl e : Var N L T) ∉ drawnSet N L T j := by
  rw [mem_drawnSet h]
  rintro ⟨k, hk⟩
  cases j with
  | zero => exact hj rfl
  | succ j => rcases k with k | k <;> exact absurd hk Sum.inr_ne_inl

/-- A link of the depth `i + 1` is drawn by the step `i + 1` alone. -/
theorem link_notMem {i j : ℕ} (h : j < T) (hi : i < T) (hj : i + 1 ≠ j)
    (e : Link4D (side N L (i + 1))) :
    (Sum.inr ⟨i, hi, Sum.inr e⟩ : Var N L T) ∉ drawnSet N L T j := by
  rw [mem_drawnSet h]
  rintro ⟨k, hk⟩
  cases j with
  | zero =>
    rcases k with k | k
    · have h1 : (⟨0, h, Sum.inl k⟩ : Cell N L T) = ⟨i, hi, Sum.inr e⟩ := Sum.inr.inj hk
      exact absurd (congrArg isLink h1) Bool.false_ne_true
    · exact absurd hk Sum.inl_ne_inr
  | succ j =>
    rcases k with k | k
    · have h1 : (⟨j + 1, h, Sum.inl k⟩ : Cell N L T) = ⟨i, hi, Sum.inr e⟩ := Sum.inr.inj hk
      exact absurd (congrArg isLink h1) Bool.false_ne_true
    · have h1 : (⟨j, (Nat.lt_succ_self j).trans h, Sum.inr k⟩ : Cell N L T) =
          ⟨i, hi, Sum.inr e⟩ := Sum.inr.inj hk
      have h2 : j = i := congrArg Cell.step h1
      exact hj (congrArg (· + 1) h2.symm)

/-- A frame of the step `i` is drawn by this step alone. -/
theorem frame_notMem {i j : ℕ} (h : j < T) (hi : i < T) (hj : i ≠ j)
    (p : {p : Site4D (side N L i) × Site4D (side N L (i + 1)) // Beside (L i) p.1 p.2}) :
    (Sum.inr ⟨i, hi, Sum.inl p⟩ : Var N L T) ∉ drawnSet N L T j := by
  rw [mem_drawnSet h]
  rintro ⟨k, hk⟩
  cases j with
  | zero =>
    rcases k with k | k
    · have h1 : (⟨0, h, Sum.inl k⟩ : Cell N L T) = ⟨i, hi, Sum.inl p⟩ := Sum.inr.inj hk
      exact hj (congrArg Cell.step h1).symm
    · exact absurd hk Sum.inl_ne_inr
  | succ j =>
    rcases k with k | k
    · have h1 : (⟨j + 1, h, Sum.inl k⟩ : Cell N L T) = ⟨i, hi, Sum.inl p⟩ := Sum.inr.inj hk
      exact hj (congrArg Cell.step h1).symm
    · have h1 : (⟨j, (Nat.lt_succ_self j).trans h, Sum.inr k⟩ : Cell N L T) =
          ⟨i, hi, Sum.inl p⟩ := Sum.inr.inj hk
      exact absurd (congrArg isLink h1).symm Bool.false_ne_true

/-- The links of another depth do not read what the step `j` draws. -/
theorem allLinks_congr [One G] {i j : ℕ} (h : j < T) (hij : i ≠ j) {z z' : Var N L T → G}
    (hz : ∀ o ∉ drawnSet N L T j, z o = z' o) : allLinks z i = allLinks z' i := by
  funext e
  cases i with
  | zero => exact hz _ (inl_notMem h hij e)
  | succ i =>
    change (if hi : i < T then z (Sum.inr ⟨i, hi, Sum.inr e⟩) else 1) =
      if hi : i < T then z' (Sum.inr ⟨i, hi, Sum.inr e⟩) else 1
    by_cases hi : i < T
    · rw [dite_eq_left hi, dite_eq_left hi]
      exact hz _ (link_notMem h hi hij e)
    · rw [dite_eq_right hi, dite_eq_right hi]

/-- The frames of another step do not read what the step `j` draws. -/
theorem allFrames_congr [One G] {i j : ℕ} (h : j < T) (hij : i ≠ j) {z z' : Var N L T → G}
    (hz : ∀ o ∉ drawnSet N L T j, z o = z' o) : allFrames z i = allFrames z' i := by
  funext p
  unfold allFrames frames
  by_cases hp : i < T ∧ Beside (L i) p.1 p.2
  · rw [dite_eq_left hp, dite_eq_left hp]
    exact hz _ (frame_notMem h hp.1 hij ⟨p, hp.2⟩)
  · rw [dite_eq_right hp, dite_eq_right hp]

end Variables

/-! ## 3. One step over its fine links has the integral one -/

section Step

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- The joint density of a step is continuous in the fine field, the coarse field and the frames
together. -/
theorem continuous_frameDensity_all {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) :
    Continuous fun q : ((Link4D Nf → G) × (Link4D Nc → G)) × (Site4D Nc × Site4D Nf → G) ↦
      frameDensity s B m a L w q.1.1 q.2 q.1.2 := by
  have h2 : Continuous fun U : Link4D Nf → G ↦
      ∫ r', Real.exp (-(m * frameEnergy s B U r')) ∂frameHaar G Nf Nc :=
    continuous_integral_cont (f := fun (U : Link4D Nf → G) (r' : Site4D Nc × Site4D Nf → G) ↦
      Real.exp (-(m * frameEnergy s B U r'))) (continuous_frameExp hs B m)
  exact (continuous_frameWeight hs B m a L w).div
    (h2.comp (continuous_fst.comp continuous_fst)) fun q ↦ (frameNorm_pos hs B m q.1.1).ne'

omit [Group G] [IsTopologicalGroup G] in
/-- A nonnegative continuous function of two families of values whose integral over the first one
is `K`, with the integral one of `K` over the second one: the integral over both families. -/
theorem lintegral_pairs {ν : Measure G} [IsProbabilityMeasure ν] {I J : Type*} [Fintype I]
    [Fintype J] {F : (I → G) → (J → G) → ℝ}
    (hF : Continuous fun q : (I → G) × (J → G) ↦ F q.1 q.2) (h0 : ∀ r V, 0 ≤ F r V)
    {K : (J → G) → ℝ} (hK : ∀ V, ∫ r, F r V ∂(Measure.pi fun _ ↦ ν) = K V)
    (h1 : ∫ V, K V ∂(Measure.pi fun _ ↦ ν) = 1) :
    ∫⁻ z : I ⊕ J → G, ENNReal.ofReal (F (fun p ↦ z (Sum.inl p)) fun ℓ ↦ z (Sum.inr ℓ))
      ∂Measure.pi (fun _ ↦ ν) = 1 := by
  have h2 := (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ J ↦ ν)).lintegral_comp
    hF.measurable.ennreal_ofReal
  have hi := integrable_cont (ν := (Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν)) hF
  have h3 : ∫ q, F q.1 q.2 ∂((Measure.pi fun _ : I ↦ ν).prod (Measure.pi fun _ : J ↦ ν)) = 1 := by
    rw [integral_prod_symm _ hi]
    simp only [hK]
    exact h1
  refine h2.trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun q ↦ h0 q.1 q.2), h3,
    ENNReal.ofReal_one]

open scoped Classical in
/-- Values at the places with a property, and the unit at the others. -/
def onesOff [One G] {I J : Type*} (P : I → Prop) (v : {p // P p} ⊕ J → G) (p : I) : G :=
  if hp : P p then v (Sum.inl ⟨p, hp⟩) else 1

omit [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace G] in
/-- A function that reads the first family only at the places with a property has the same integral
over the values at these places. -/
theorem lintegral_onesOff {ν : Measure G} [IsProbabilityMeasure ν] {I J : Type*} [Fintype I]
    [Fintype J] {P : I → Prop} [Fintype {p // P p}] {F : (I → G) → (J → G) → ℝ≥0∞}
    (hm : Measurable fun v : {p // P p} ⊕ J → G ↦ F (onesOff P v) fun e ↦ v (Sum.inr e))
    (hF : ∀ r r' V, (∀ p, P p → r p = r' p) → F r V = F r' V) :
    ∫⁻ v : {p // P p} ⊕ J → G, F (onesOff P v) (fun e ↦ v (Sum.inr e)) ∂Measure.pi (fun _ ↦ ν) =
      ∫⁻ z : I ⊕ J → G, F (fun p ↦ z (Sum.inl p)) (fun ℓ ↦ z (Sum.inr ℓ))
        ∂Measure.pi fun _ ↦ ν := by
  have hinj : Injective (Sum.map Subtype.val id : {p // P p} ⊕ J → I ⊕ J) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩
  have h1 := lintegral_read (ν := ν) hinj hm
  refine h1.symm.trans (lintegral_congr fun z ↦ ?_)
  exact hF _ _ _ fun p hp ↦ dite_eq_left hp

section AnyTori

variable {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}

/-- ONE STEP BETWEEN ANY TWO TORI: the integral of its density over all frames and all coarse links
is one. -/
theorem lintegral_all (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ) (L : ℕ)
    (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G) :
    ∫⁻ z : (Site4D Nc × Site4D Nf) ⊕ Link4D Nc → G, ENNReal.ofReal (frameDensity s B m a L w U
      (fun p ↦ z (Sum.inl p)) fun ℓ ↦ z (Sum.inr ℓ)) ∂Measure.pi (fun _ ↦ probHaar G) = 1 := by
  have h1 : Continuous fun q : (Site4D Nc × Site4D Nf → G) × (Link4D Nc → G) ↦
      ((U, q.2), q.1) := (continuous_const.prodMk continuous_snd).prodMk continuous_fst
  have hc := (continuous_frameDensity_all hs B m a L w).comp h1
  exact lintegral_pairs (F := fun r V ↦ frameDensity s B m a L w U r V)
    (K := fun V ↦ frameKer s B m a L w U V) hc
    (fun r V ↦ (frameDensity_pos hs B m a L w U r V).le)
    (fun V ↦ integral_frameDensity s B m a L w U V) (integral_frameKer hs B m a L w U)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] in
theorem continuous_onesOff (P : Site4D Nc × Site4D Nf → Prop) :
    Continuous fun v : {p // P p} ⊕ Link4D Nc → G ↦ onesOff P v := by
  refine continuous_pi fun p ↦ ?_
  by_cases hp : P p
  · have h1 : (fun v : {p // P p} ⊕ Link4D Nc → G ↦ onesOff P v p) =
        fun v ↦ v (Sum.inl ⟨p, hp⟩) := funext fun v ↦ dite_eq_left hp
    rw [h1]
    exact continuous_apply _
  · have h1 : (fun v : {p // P p} ⊕ Link4D Nc → G ↦ onesOff P v p) = fun _ ↦ 1 :=
      funext fun v ↦ dite_eq_right hp
    rw [h1]
    exact continuous_const

theorem continuous_someFrames (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ)
    (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G)
    (P : Site4D Nc × Site4D Nf → Prop) :
    Continuous fun v : {p // P p} ⊕ Link4D Nc → G ↦
      frameDensity s B m a L w U (onesOff P v) fun e ↦ v (Sum.inr e) := by
  have h0 : Continuous fun (v : {p // P p} ⊕ Link4D Nc → G) (e : Link4D Nc) ↦ v (Sum.inr e) :=
    continuous_pi fun e ↦ continuous_apply (Sum.inr e)
  have h1 : Continuous fun v : {p // P p} ⊕ Link4D Nc → G ↦
      ((U, fun e ↦ v (Sum.inr e)), onesOff P v) :=
    (continuous_const.prodMk h0).prodMk (continuous_onesOff P)
  have h2 := (continuous_frameDensity_all hs B m a L w).comp h1
  exact h2

/-- The same over the frames at the pairs of sites that the density reads. -/
theorem lintegral_someFrames (hs : Continuous s) (B : Site4D Nc → Finset (Link4D Nf)) (m a : ℝ)
    (L : ℕ) (w : Link4D Nc → Site4D Nf → ℝ) (U : Link4D Nf → G)
    (P : Site4D Nc × Site4D Nf → Prop)
    (hP : ∀ (r r' : Site4D Nc × Site4D Nf → G), (∀ p, P p → r p = r' p) → ∀ V : Link4D Nc → G,
      frameDensity s B m a L w U r V = frameDensity s B m a L w U r' V) [Fintype {p // P p}] :
    ∫⁻ v : {p // P p} ⊕ Link4D Nc → G, ENNReal.ofReal (frameDensity s B m a L w U (onesOff P v)
      fun e ↦ v (Sum.inr e)) ∂Measure.pi (fun _ ↦ probHaar G) = 1 := by
  have h1 := lintegral_onesOff (ν := probHaar G) (P := P)
    (F := fun (r : Site4D Nc × Site4D Nf → G) (V : Link4D Nc → G) ↦
      ENNReal.ofReal (frameDensity s B m a L w U r V))
    (continuous_someFrames hs B m a L w U P).measurable.ennreal_ofReal
    fun r r' V h ↦ congrArg ENNReal.ofReal (hP r r' h V)
  exact h1.trans (lintegral_all hs B m a L w U)

end AnyTori

variable {N : Fin 4 → ℕ} {L : ℕ → ℕ} {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem continuous_withOnes {j : ℕ} : Continuous fun v : Drawn N L j → G ↦ withOnes v :=
  continuous_onesOff fun p : Site4D (side N L j) × Site4D (side N L (j + 1)) ↦
    Beside (L j) p.1 p.2

/-- **ONE STEP HAS THE INTEGRAL ONE** over what it draws, for every fine field. -/
theorem lintegral_drawn {s : G → ℝ} (hs : Continuous s) (m a : ℝ) (j : ℕ)
    (U : Link4D (side N L (j + 1)) → G) :
    ∫⁻ v : Drawn N L j → G, ENNReal.ofReal (frameDensity s (cubeLinks (L j)) m a (L j)
      (blockWeight (L j)) U (withOnes v) fun e ↦ v (Sum.inr e)) ∂Measure.pi (fun _ ↦ probHaar G) =
        1 :=
  lintegral_someFrames hs (cubeLinks (L j)) m a (L j) (blockWeight (L j)) U
    (fun p : Site4D (side N L j) × Site4D (side N L (j + 1)) ↦ Beside (L j) p.1 p.2)
    fun _ _ h V ↦ frameDensity_congr h V

/-- The density of the step `j`, read off all variables. -/
def stepDensity (s : G → ℝ) (m a : ℕ → ℝ) (z : Var N L T → G) (j : ℕ) : ℝ :=
  frameDensity s (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j)) (allLinks z (j + 1))
    (allFrames z j) (allLinks z j)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem continuous_allLinks (j : ℕ) : Continuous fun z : Var N L T → G ↦ allLinks z j := by
  cases j with
  | zero => exact continuous_pi fun e ↦ continuous_apply (Sum.inl e)
  | succ j =>
    refine continuous_pi fun e ↦ ?_
    by_cases h : j < T
    · have h1 : (fun z : Var N L T → G ↦ allLinks z (j + 1) e) =
          fun z ↦ z (Sum.inr ⟨j, h, Sum.inr e⟩) := funext fun z ↦ dite_eq_left h
      rw [h1]
      exact continuous_apply _
    · have h1 : (fun z : Var N L T → G ↦ allLinks z (j + 1) e) = fun _ ↦ 1 :=
        funext fun z ↦ dite_eq_right h
      rw [h1]
      exact continuous_const

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)] in
theorem continuous_allFrames (j : ℕ) : Continuous fun z : Var N L T → G ↦ allFrames z j :=
  (continuous_frames j).comp (continuous_pi fun c ↦ continuous_apply (Sum.inr c))

theorem continuous_stepDensity {s : G → ℝ} (hs : Continuous s) (m a : ℕ → ℝ) (j : ℕ) :
    Continuous fun z : Var N L T → G ↦ stepDensity s m a z j := by
  have h1 : Continuous fun z : Var N L T → G ↦
      ((allLinks z (j + 1), allLinks z j), allFrames z j) :=
    ((continuous_allLinks (j + 1)).prodMk (continuous_allLinks j)).prodMk (continuous_allFrames j)
  have h2 := (continuous_frameDensity_all hs (cubeLinks (L j)) (m j) (a j) (L j)
    (blockWeight (L j))).comp h1
  exact h2

theorem stepDensity_nonneg {s : G → ℝ} (hs : Continuous s) (m a : ℕ → ℝ) (z : Var N L T → G)
    (j : ℕ) : 0 ≤ stepDensity s m a z j :=
  (frameDensity_pos hs (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j)) _ _ _).le

/-- The density of a step over the variables that it draws, with all others held, has the integral
one. -/
theorem lmarginal_stepDensity {s : G → ℝ} (hs : Continuous s) (m a : ℕ → ℝ) {j : ℕ} (h : j < T)
    (z : Var N L T → G) :
    (∫⋯∫⁻_drawnSet N L T j, (fun z ↦ ENNReal.ofReal (stepDensity s m a z j))
      ∂fun _ ↦ probHaar G) z = 1 := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : (Drawn N L j → G) → ℝ≥0∞, ∀ v, F v = ENNReal.ofReal
      (frameDensity s (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j)) (allLinks z (j + 1))
        (withOnes v) fun e ↦ v (Sum.inr e)) := ⟨_, fun _ ↦ rfl⟩
  have hFm : Measurable F := by
    have h1 : F = fun v ↦ ENNReal.ofReal (frameDensity s (cubeLinks (L j)) (m j) (a j) (L j)
      (blockWeight (L j)) (allLinks z (j + 1)) (withOnes v) fun e ↦ v (Sum.inr e)) := funext hF
    rw [h1]
    exact (continuous_someFrames hs (cubeLinks (L j)) (m j) (a j) (L j) (blockWeight (L j)) _
      fun p : Site4D (side N L j) × Site4D (side N L (j + 1)) ↦
        Beside (L j) p.1 p.2).measurable.ennreal_ofReal
  have h2 : (∫⋯∫⁻_drawnSet N L T j, (fun z ↦ ENNReal.ofReal (stepDensity s m a z j))
      ∂fun _ ↦ probHaar G) z =
        (∫⋯∫⁻_drawnSet N L T j, (fun x ↦ F fun k ↦ x (drawn j h k)) ∂fun _ ↦ probHaar G) z := by
    refine lintegral_congr fun y ↦ ?_
    have h3 : allLinks (updateFinset z (drawnSet N L T j) y) (j + 1) = allLinks z (j + 1) :=
      allLinks_congr h (Nat.succ_ne_self j) fun o ho ↦ by
        unfold updateFinset
        exact dite_eq_right ho
    change ENNReal.ofReal (stepDensity s m a (updateFinset z (drawnSet N L T j) y) j) =
      F fun k ↦ updateFinset z (drawnSet N L T j) y (drawn j h k)
    rw [hF]
    unfold stepDensity
    rw [h3, allFrames_eq _ h, allLinks_eq _ h]
  have h4 : drawnSet N L T j = Finset.univ.image (drawn j h) := by
    ext o
    rw [mem_drawnSet h, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rw [h2, h4]
  refine (lmarginal_image (μ := fun _ : Var N L T ↦ probHaar G) (drawn_injective h) Finset.univ hFm
    z).trans ?_
  rw [lmarginal_univ]
  change ∫⁻ v, F v ∂Measure.pi (fun _ : Drawn N L j ↦ probHaar G) = 1
  rw [lintegral_congr hF]
  exact lintegral_drawn hs (m j) (a j) j _

end Step

/-! ## 4. The finest field of the tower has Wilson's law -/

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {N : Fin 4 → ℕ} {L : ℕ → ℕ}
  {T : ℕ} [∀ μ, NeZero (N μ)] [∀ i, NeZero (L i)]

/-- All steps together integrate to one, for every function of the finest field. -/
theorem lintegral_steps {s : G → ℝ} (hs : Continuous s) (m a : ℕ → ℝ)
    {Φ : (Link4D (side N L T) → G) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z : Var N L T → G, Φ (allLinks z T) * ∏ j ∈ Finset.range T,
      ENNReal.ofReal (stepDensity s m a z j) ∂Measure.pi (fun _ ↦ probHaar G) =
        ∫⁻ U, Φ U ∂linkHaar4D G (side N L T) := by
  have h := lintegral_kernels (μ := fun _ : Var N L T ↦ probHaar G) (T := T)
    (S := drawnSet N L T) (k := fun j z ↦ ENNReal.ofReal (stepDensity s m a z j))
    (Φ := fun z ↦ Φ (allLinks z T)) (hΦ.comp (continuous_allLinks T).measurable)
    (fun j ↦ (continuous_stepDensity hs m a j).measurable.ennreal_ofReal)
    (fun j hj z ↦ lmarginal_stepDensity hs m a hj z)
    (fun j hj i _ hji z z' hz ↦ by
      have h1 := allLinks_congr hj (show i + 1 ≠ j by omega) hz
      have h2 := allLinks_congr hj hji.ne' hz
      have h3 := allFrames_congr hj hji.ne' hz
      change ENNReal.ofReal (stepDensity s m a z i) = ENNReal.ofReal (stepDensity s m a z' i)
      unfold stepDensity
      rw [h1, h2, h3])
    fun j hj z z' hz ↦ congrArg Φ (allLinks_congr hj hj.ne' hz)
  refine h.trans ?_
  have h2 : ∀ z : Var N L T → G, Φ (allLinks z T) = Φ fun e ↦ z (finest T e) := fun z ↦
    congrArg Φ (allLinks_last z)
  rw [lintegral_congr h2]
  exact lintegral_read (ν := probHaar G) finest_injective hΦ

/-- The density of the tower, read off all variables. -/
def allDensity (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (z : Var N L T → G) : ℝ :=
  towerDensity s β m a (fun e ↦ z (Sum.inl e)) fun c ↦ z (Sum.inr c)

omit [SecondCountableTopology G] in
theorem allDensity_eq (s : G → ℝ) (β : ℝ) (m a : ℕ → ℝ) (z : Var N L T → G) :
    allDensity s β m a z = wilsonBoltzmann4D s β (allLinks z T) *
      ∏ j ∈ Finset.range T, stepDensity s m a z j := by
  rw [Finset.prod_range]
  rfl

theorem continuous_allDensity {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) :
    Continuous fun z : Var N L T → G ↦ allDensity s β m a z := by
  have h : (fun z : Var N L T → G ↦ allDensity s β m a z) = fun z ↦
      wilsonBoltzmann4D s β (allLinks z T) * ∏ j ∈ Finset.range T, stepDensity s m a z j :=
    funext fun z ↦ allDensity_eq s β m a z
  rw [h]
  exact ((continuous_wilsonBoltzmann4D G hs β).comp (continuous_allLinks T)).mul
    (continuous_finsetProd _ fun j _ ↦ continuous_stepDensity hs m a j)

/-- The density of the tower is continuous in the coarsest field and the cells together. -/
theorem continuous_towerDensity_all {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) :
    Continuous fun q : (Link4D (side N L 0) → G) × (Cell N L T → G) ↦
      towerDensity s β m a q.1 q.2 := by
  have h1 : Continuous fun q : (Link4D (side N L 0) → G) × (Cell N L T → G) ↦
      (Sum.elim q.1 q.2 : Var N L T → G) := by
    refine continuous_pi fun o ↦ ?_
    rcases o with e | c
    · exact (continuous_apply e).comp continuous_fst
    · exact (continuous_apply c).comp continuous_snd
  exact (continuous_allDensity hs β m a).comp h1

/-- The effective weight is continuous in the coarsest field. -/
theorem continuous_effWeight {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) :
    Continuous fun V : Link4D (side N L 0) → G ↦ effWeight s β m a T V :=
  continuous_integral_cont (f := fun (V : Link4D (side N L 0) → G) (x : Cell N L T → G) ↦
    towerDensity s β m a V x) (continuous_towerDensity_all hs β m a)

/-- **THE FINEST FIELD OF THE TOWER HAS WILSON'S LAW.** Draw the coarsest field with Haar's measure
and all cells with the density of the tower over it. For every function of the finest field the
integral is the one with Wilson's weight at the coupling `β` on the finest lattice, whatever the
sides, the sharpnesses and the number of the steps are. -/
theorem lintegral_finest {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ)
    {Φ : (Link4D (side N L T) → G) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ V, ∫⁻ x : Cell N L T → G, Φ (links V x T) * ENNReal.ofReal (towerDensity s β m a V x)
        ∂(Measure.pi fun _ ↦ probHaar G) ∂linkHaar4D G (side N L 0) =
      ∫⁻ U, Φ U * ENNReal.ofReal (wilsonBoltzmann4D s β U) ∂linkHaar4D G (side N L T) := by
  have hW : Measurable fun U : Link4D (side N L T) → G ↦
      ENNReal.ofReal (wilsonBoltzmann4D s β U) :=
    (continuous_wilsonBoltzmann4D G hs β).measurable.ennreal_ofReal
  have hF : Measurable fun q : (Link4D (side N L 0) → G) × (Cell N L T → G) ↦
      Φ (links q.1 q.2 T) * ENNReal.ofReal (towerDensity s β m a q.1 q.2) := by
    have h1 : Measurable fun q : (Link4D (side N L 0) → G) × (Cell N L T → G) ↦
        (Sum.elim q.1 q.2 : Var N L T → G) := by
      refine Measurable.of_eval fun o ↦ ?_
      rcases o with e | c
      · exact (measurable_pi_apply e).comp measurable_fst
      · exact (measurable_pi_apply c).comp measurable_snd
    exact ((hΦ.comp (continuous_allLinks T).measurable).comp h1).mul
      (continuous_towerDensity_all hs β m a).measurable.ennreal_ofReal
  have h1 := (measurePreserving_sumPiEquivProdPi
    (fun _ : Link4D (side N L 0) ⊕ Cell N L T ↦ probHaar G)).lintegral_comp hF
  have h2 : ∀ z : Var N L T → G, Φ (allLinks z T) * ENNReal.ofReal (allDensity s β m a z) =
      Φ (allLinks z T) * ENNReal.ofReal (wilsonBoltzmann4D s β (allLinks z T)) *
        ∏ j ∈ Finset.range T, ENNReal.ofReal (stepDensity s m a z j) := fun z ↦ by
    have h5 : 0 ≤ wilsonBoltzmann4D s β (allLinks z T) := (Real.exp_pos _).le
    have h6 : ∀ j ∈ Finset.range T, 0 ≤ stepDensity s m a z j := fun j _ ↦
      stepDensity_nonneg hs m a z j
    rw [allDensity_eq, ENNReal.ofReal_mul h5, ENNReal.ofReal_prod_of_nonneg h6, mul_assoc]
  have h3 := lintegral_steps (N := N) (L := L) (T := T) hs m a (hΦ.mul hW)
  have h4 : ∫⁻ z : Var N L T → G, Φ (allLinks z T) * ENNReal.ofReal (allDensity s β m a z)
      ∂Measure.pi (fun _ ↦ probHaar G) =
        ∫⁻ U, Φ U * ENNReal.ofReal (wilsonBoltzmann4D s β U) ∂linkHaar4D G (side N L T) :=
    (lintegral_congr h2).trans h3
  rw [← h4]
  exact (lintegral_prod _ hF.aemeasurable).symm.trans h1.symm

/-- **THE INTEGRAL OF THE EFFECTIVE WEIGHT OVER THE COARSEST FIELDS IS WILSON'S PARTITION FUNCTION
OF THE FINEST LATTICE.** So the effective weight, divided by it, is the density of the law of the
coarsest field. -/
theorem integral_effWeight {s : G → ℝ} (hs : Continuous s) (β : ℝ) (m a : ℕ → ℝ) :
    ∫ V, effWeight s β m a T V ∂linkHaar4D G (side N L 0) =
      wilsonPartition4D G s β (side N L T) := by
  have h := lintegral_finest (N := N) (L := L) (T := T) hs β m a
    (Φ := fun _ ↦ 1) measurable_const
  simp only [one_mul] at h
  have h1 : ∀ V : Link4D (side N L 0) → G,
      ∫⁻ x : Cell N L T → G, ENNReal.ofReal (towerDensity s β m a V x)
        ∂(Measure.pi fun _ ↦ probHaar G) = ENNReal.ofReal (effWeight s β m a T V) := fun V ↦
    (ofReal_integral_eq_lintegral_ofReal (integrable_cont (continuous_towerDensity hs β m a V))
      (ae_of_all _ fun x ↦ (towerDensity_pos hs β m a V x).le)).symm
  rw [lintegral_congr h1, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_cont (continuous_effWeight hs β m a))
      (ae_of_all _ fun V ↦ (effWeight_pos hs β m a V).le),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_cont (continuous_wilsonBoltzmann4D G hs β))
      (ae_of_all _ fun U ↦ (Real.exp_pos _).le)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun V ↦ (effWeight_pos hs β m a V).le)
    (integral_nonneg fun U ↦ (Real.exp_pos _).le)).1 h

omit [SecondCountableTopology G] in
/-- The partition function reads the sides of the torus alone. -/
theorem wilsonPartition4D_congr {s : G → ℝ} {β : ℝ} {M M' : Fin 4 → ℕ} [hM : ∀ μ, NeZero (M μ)]
    [hM' : ∀ μ, NeZero (M' μ)] (h : M = M') :
    wilsonPartition4D G s β M = wilsonPartition4D G s β M' := by
  subst h
  rfl

/-- **THE DEFECT OF THE FREE ENERGY AT A SCHEDULED BOX IS READ FROM THE EFFECTIVE WEIGHTS** of the
two coarsest tori `(n, 2n, 2n, 2n)` and `(2n, 2n, 2n, 2n)`, for the finest side
`n L₀ L₁ ... L_(T-1)`, whatever the sharpnesses of the steps are. -/
theorem swapDefect4D_eq_effWeight {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : 0 ≤ β)
    (m a : ℕ → ℝ) (n : ℕ) [NeZero n] :
    swapDefect4D G s β (n * scale L T) =
      2 * Real.log (∫ V, effWeight (N := boxHalf4D n) (L := L) s β m a T V
        ∂linkHaar4D G (side (boxHalf4D n) L 0)) -
      Real.log (∫ V, effWeight (N := boxFull4D n) (L := L) s β m a T V
        ∂linkHaar4D G (side (boxFull4D n) L 0)) := by
  have hn : 0 < n * scale L T :=
    Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.pos_of_ne_zero (NeZero.ne (scale L T)))
  have : NeZero (n * scale L T) := ⟨hn.ne'⟩
  have h1 : side (boxHalf4D n) L T = boxHalf4D (n * scale L T) := by
    funext μ
    unfold side
    fin_cases μ <;> simp [boxHalf4D, mul_assoc]
  have h2 : side (boxFull4D n) L T = boxFull4D (n * scale L T) := by
    funext μ
    unfold side
    fin_cases μ <;> simp [boxFull4D, mul_assoc]
  rw [integral_effWeight hs, integral_effWeight hs, wilsonPartition4D_congr h1,
    wilsonPartition4D_congr h2]
  unfold swapDefect4D
  rw [dite_eq_left hn, max_eq_left hβ]

end Law

end

end Aperanton.FinestFieldOfATowerHasWilsonsLaw4D
