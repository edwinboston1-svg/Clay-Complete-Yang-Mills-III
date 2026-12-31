/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GreenSumsOfCovariantDifferencesFromTheLargestValueAtEverySite4D
import Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
import Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D
import Aperanton.LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D

/-!
# The plaquettes of the least chain of framed block steps, at every level and at every depth

Namespace `Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D`.

## What it binds

A coarse torus with the sides `Nc` and the tori below it, `side L Nc n` with the sides `L ^ n Nc`
(`side`). A chain of depth `J` over a coarse field `V` of SU(2) is a field `W n` on the links of
each level, `W 0 = V`, with the lowest covariant modes `φ n` of the cubes of the level `n + 1` as
frames of the step from the level `n` (`Chained`). Its functional is

    total J W φ = Σ_p |W_J(∂p) - 1|² + Σ_(n < J) Σ_ℓ 2 (|M_n(ℓ)| - (M_n(ℓ), W_n(ℓ))) ,

Wilson's action of the finest field and the noises of all steps, `M_n` the framed average of the
level `n + 1` (`avg`). It is, divided by `a`, the exponent of `J` block steps whose averages are the
unit parts of `M` drawn with the weight `exp (2 a (M, W))`, above the law with the weight `exp (- a
Σ_p |P - 1|²)`, which is Wilson's law with the number `2 a` in front of the sum of `1 - Re P` over
the plaquettes. `LeastChain J V W φ` says that the chain has the least value of all chains over `V`.

## What it holds

1. A LEAST CHAIN EXISTS over every coarse field, for every depth (`exists_leastChain`).
2. EVERY STEP OF A LEAST CHAIN IS LEAST (`LeastChain.step`, `hasForce_below`) for the functional of
   its fine field that the levels below it make, and the force of this functional is known.
3. THE FORCE OF A LEVEL IN LAYERS (`exists_force_layers`): the force at the level `n + N` is at most
   a sum of `N + 1` functions. The one that is `t` levels old has at most `L ^ (-3 t)` times the
   largest value and `L ^ (-t)` times the square norm of what the step `t` levels above has added,
   the last one of the whole force of the level `n`.
4. THE INEQUALITIES OF ONE STEP (`ladder_of_leastChain`) for the largest plaquettes, the actions and
   the forces of all levels.
5. THE PLAQUETTES (`plaquettes_of_leastChain`): let `ε` be the root of the least value. If `L = 2 ^
   k ≥ 2` and `10⁸⁰ ε ≤ 1`, every plaquette of the level `n`, `1 ≤ n ≤ J`, is at a distance at most

       10⁶⁰ (1 + ε L) ε / L ^ (2 n)

   from the unit. No number depends on the depth `J`, on the level, on `L` or on the torus.

## From which hypotheses, and what supplies each

`L = 2 ^ k ≥ 2` and the smallness of the least value of the chain. For one step
`FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D` bounds the least value by a number times the
action of the coarse field (`exists_value_le`). For more steps the least value is the quantity in
which the statement is written.

## The names that this module holds

`side`; `neZero_side`; `Fields`; `Frames`; `under`; `total`; `Chained`; `LeastChain`;
`noises_le_total`; `coarse_le_total`; `total_nonneg`; `continuous_coarse`; `continuous_noises`;
`continuous_under`; `continuous_total`; `isCompact_chains`; `exists_framed`; `exists_extension`;
`exists_leastChain`; `below`; `rest`; `total_split`; `rest_congr`; `below_congr`; `LeastChain.step`;
`pushed`; `hasForce_below`; `re_pushed`; `most`; `norm2`; `le_most`; `most_le`; `most_nonneg`;
`norm2_nonneg`; `sq_norm2`; `norm2_le`; `sum_sq_le_norm2`; `le_norm2`; `norm2_mono`; `norm2_add_le`;
`norm2_lay_le`; `strength`; `strength_nonneg`; `strength_of_lt`; `strength_succ`; `norm_pull_sq`;
`noise_le_sq_pull`; `sq_pull_le`; `norm_avg_le`; `gain`; `gain_nonneg`; `strength_step`;
`noise_le_strength`; `noises_le_norm2`; `gain_le`; `norm_slope_le`; `norm2_strength_le`;
`nextLayers`; `born`; `born_nonneg`; `exists_force_layers`; `pow_le_side`; `top_le_of_layers`;
`ladder_of_leastChain`; `plaquettes_of_leastChain`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every number `J` of steps of one side `L = 2 ^ k ≥
2`, every coarse field of SU(2) whose least chain has a value at most `10 ^ (-160)`. The functional
is that of the finest level at Wilson's action; no fluctuation of the fields enters.

## The proof

The force that a level of a least chain gets from the levels below is, link by link, at most the
forces of the noises of the step above it, laid on the lines of the averages with the factor one,
plus what the step adds, a product of two small numbers with the factor `1 / L` in the square norm.
After `t` steps a layer has lost `L ^ (3 t)` in its largest value and `L ^ t` in its square norm. At
the finest level the plaquettes are read from the layers of the force, the layer of the age `t` at
the scale `L ^ t`, where both of its norms give `L ^ (-2 t)` times what it began with. The
plaquettes of the other levels follow by the averages. The sum over the levels is done in windows
whose length grows by one level at a time
(`LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D`).

## The constants at the values the hypotheses force

`10⁸⁰ ε ≤ 1` for every `J` and every `L`. AGAINST THE QUANTITY IT STANDS BESIDE: `W_0` is the
average of the field `n` levels below up to the noises, and one coarse plaquette of the size `ε` is
made of `L ^ (2 n)` plaquettes of that level, so `ε / L ^ (2 n)` is the least order of the largest
of them. The statement has this order as soon as `ε L ≤ 1`. The number `10⁶⁰` is not small: it is a
bound that is free of `J`, `L` and the torus, and no attempt at its best value is made.

## The row

For the stapled average the finest plaquettes fall below every fraction of the coarse ones (root
2958), and the rate of that average is `7 / 24` for each step, not `1 / 4`
(`TheFinestCurlOfAStapledChainIsNotOfTheOrderOfTheSquaredSpacing4D`). The framed average has the
order of the squared spacing at every level, uniformly in the depth.

## The controls

`V` constant one: the least value is zero and every plaquette of every level is one. The forged
claim puts `L ^ (3 n)` in the place of `L ^ (2 n)`: a coarse plaquette is made of `L ^ (2 n)`
plaquettes of the level `n`, so for a small field and a large `L` it fails. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
healing of the plaquettes of every level by the classical field of a chain of steps, for the second
hypothesis of the end theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane quat_cont)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D (coarse coarse_nonneg)
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D
open Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt

/-! ## Section 1. The levels of a chain of steps -/

/-- The sides of the torus `n` steps of side `L` below the coarse torus of sides `Nc`. -/
def side (L : ℕ) (Nc : Fin 4 → ℕ) : ℕ → Fin 4 → ℕ
  | 0 => Nc
  | n + 1 => fine L (side L Nc n)

instance neZero_side (L : ℕ) [NeZero L] (Nc : Fin 4 → ℕ) [h : ∀ i, NeZero (Nc i)] (n : ℕ) :
    ∀ i, NeZero (side L Nc n i) := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun i ↦ ⟨Nat.mul_ne_zero (NeZero.ne L) (ih i).out⟩

/-- A field on every level. -/
abbrev Fields (L : ℕ) (Nc : Fin 4 → ℕ) : Type := ∀ n, Link4D (side L Nc n) → G

/-- Functions on the cubes of every level. -/
abbrev Frames (L : ℕ) (Nc : Fin 4 → ℕ) : Type := ∀ n, Site4D (side L Nc n) → Bx (2 * L) → ℍ

variable {L : ℕ} {Nc : Fin 4 → ℕ}

/-- The field one step below the level `n`, on the fine torus of this step. -/
def under (W : Fields L Nc) (n : ℕ) : Link4D (fine L (side L Nc n)) → G := W (n + 1)

variable [∀ i, NeZero (Nc i)] [NeZero L]

/-- **THE FUNCTIONAL OF A CHAIN** of depth `J`: Wilson's action of the finest field, and the noises
    of all steps. -/
def total (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) : ℝ :=
  coarse (W J) + ∑ n ∈ range J, noises (W n) (under W n) (φ n)

/-- A chain of depth `J` over the coarse field `V`: a field on each level, the coarse one at the
    top, and for each step the lowest modes of the cubes as frames. -/
def Chained (J : ℕ) (V : Link4D Nc → G) (W : Fields L Nc) (φ : Frames L Nc) : Prop :=
  W 0 = V ∧ ∀ n < J, Framed (under W n) (φ n)

/-- **A LEAST CHAIN** of depth `J` over the coarse field `V`. -/
def LeastChain (J : ℕ) (V : Link4D Nc → G) (W : Fields L Nc) (φ : Frames L Nc) : Prop :=
  Chained J V W φ ∧ ∀ (W' : Fields L Nc) (φ' : Frames L Nc),
    Chained J V W' φ' → total J W φ ≤ total J W' φ'

theorem noises_le_total {J : ℕ} (W : Fields L Nc) (φ : Frames L Nc) {n : ℕ} (hn : n < J) :
    noises (W n) (under W n) (φ n) ≤ total J W φ :=
  (single_le_sum (f := fun n ↦ noises (W n) (under W n) (φ n))
    (fun _ _ ↦ noises_nonneg' _ _ _) (mem_range.mpr hn)).trans
      (le_add_of_nonneg_left (coarse_nonneg _))

theorem coarse_le_total (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) :
    coarse (W J) ≤ total J W φ :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ noises_nonneg' _ _ _)

theorem total_nonneg (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) : 0 ≤ total J W φ :=
  (coarse_nonneg _).trans (coarse_le_total J W φ)

/-! ## Section 2. A least chain exists -/

theorem continuous_coarse {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] :
    Continuous fun V : Link4D N → G ↦ coarse V := by
  have e : (fun V : Link4D N → G ↦ coarse V) =
      fun V ↦ ∑ p : Plane, ∑ x, ‖face V p.val.1 p.val.2 x‖ ^ 2 :=
    funext fun V ↦ (sum_faces V).symm
  have hu : ∀ (i : Fin 4) (x : Site4D N), Continuous fun V : Link4D N → G ↦ u V i x :=
    fun i x ↦ quat_cont.comp (continuous_apply (x, i))
  rw [e]
  refine continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun x _ ↦
    (Continuous.norm ?_).pow 2
  exact ((hu p.val.1 x).mul (hu p.val.2 (x + unitStep p.val.1))).sub
    ((hu p.val.2 x).mul (hu p.val.1 (x + unitStep p.val.2)))

omit [NeZero L] in
/-- The noises of a step are continuous along a continuous family of coarse fields, fine fields
    and frames. -/
theorem continuous_noises {X : Type*} [TopologicalSpace X] {f : X → Link4D Nc → G}
    {g : X → Link4D (fine L Nc) → G} {h : X → Site4D Nc → Bx (2 * L) → ℍ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun p ↦ noises (f p) (g p) (h p) := by
  have hφ : ∀ y z, Continuous fun p ↦ h p y z := fun y z ↦
    (continuous_apply z).comp ((continuous_apply y).comp hh)
  refine continuous_finsetSum _ fun y _ ↦ continuous_finsetSum _ fun ν _ ↦ ?_
  have h1 : Continuous fun p ↦ avg (g p) (h p) y ν :=
    continuous_finsetSum _ fun z _ ↦ ((hφ y z).star.mul
      (((continuous_line y ν z).comp hg).mul (hφ (y + unitStep ν) z))).const_smul (wt L z)
  have h2 : Continuous fun p ↦ quat (f p (y, ν)) :=
    quat_cont.comp ((continuous_apply (y, ν)).comp hf)
  exact continuous_const.mul (h1.norm.sub (h1.inner h2))

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem continuous_under (n : ℕ) : Continuous fun W : Fields L Nc ↦ under W n :=
  (continuous_apply (n + 1) : Continuous fun W : Fields L Nc ↦ W (n + 1))

theorem continuous_total (J : ℕ) :
    Continuous fun p : Fields L Nc × Frames L Nc ↦ total J p.1 p.2 := by
  have h1 : Continuous fun p : Fields L Nc × Frames L Nc ↦ coarse (p.1 J) :=
    continuous_coarse.comp ((continuous_apply J).comp continuous_fst)
  have h2 : ∀ n, Continuous fun p : Fields L Nc × Frames L Nc ↦
      noises (p.1 n) (under p.1 n) (p.2 n) := by
    intro n
    have k1 : Continuous fun p : Fields L Nc × Frames L Nc ↦ p.1 n :=
      (continuous_apply n).comp continuous_fst
    have k2 : Continuous fun p : Fields L Nc × Frames L Nc ↦ under p.1 n :=
      (continuous_under n).comp continuous_fst
    have k3 : Continuous fun p : Fields L Nc × Frames L Nc ↦ p.2 n :=
      (continuous_apply n).comp continuous_snd
    have k4 := continuous_noises (L := L) (Nc := side L Nc n) k1 k2 k3
    exact k4
  exact h1.add (continuous_finsetSum _ fun n _ ↦ h2 n)

omit [∀ i, NeZero (Nc i)] [NeZero L] in
/-- The chains over a coarse field with frames on all levels form a compact set. -/
theorem isCompact_chains (V : Link4D Nc → G) : IsCompact {p : Fields L Nc × Frames L Nc |
    p.1 0 = V ∧ ∀ n, Framed (under p.1 n) (p.2 n)} := by
  have hball : IsCompact (Set.pi (Set.univ : Set ℕ) fun n ↦
      Set.pi (Set.univ : Set (Site4D (side L Nc n))) fun _ ↦
        {ψ : Bx (2 * L) → ℍ | ∀ z, ‖ψ z‖ ≤ √(Fintype.card (Bx (2 * L)) : ℝ)}) :=
    isCompact_univ_pi fun n ↦ isCompact_univ_pi fun _ ↦ isCompact_bounded (Bx (2 * L)) _
  have h1 : IsClosed {p : Fields L Nc × Frames L Nc | p.1 0 = V} :=
    isClosed_eq ((continuous_apply 0).comp continuous_fst) continuous_const
  have h2 : IsClosed {p : Fields L Nc × Frames L Nc | ∀ n, Framed (under p.1 n) (p.2 n)} := by
    have e : {p : Fields L Nc × Frames L Nc | ∀ n, Framed (under p.1 n) (p.2 n)} =
        ⋂ n, (fun p : Fields L Nc × Frames L Nc ↦ (under p.1 n, p.2 n)) ⁻¹'
          {q | Framed q.1 q.2} := by
      ext p
      exact ⟨fun h ↦ Set.mem_iInter.mpr h, fun h ↦ Set.mem_iInter.mp h⟩
    rw [e]
    exact isClosed_iInter fun n ↦ isClosed_framed.preimage
      (((continuous_under n).comp continuous_fst).prodMk
        ((continuous_apply n).comp continuous_snd))
  refine ((isCompact_univ (X := Fields L Nc)).prod hball).of_isClosed_subset (h1.inter h2) ?_
  exact fun p hp ↦ ⟨Set.mem_univ _, fun n _ y _ z ↦ (hp.2 n y).norm_le_card z⟩

omit [∀ i, NeZero (Nc i)] in
/-- Every field has frames. -/
theorem exists_framed (U : Link4D (fine L Nc) → G) :
    ∃ φ : Site4D Nc → Bx (2 * L) → ℍ, Framed U φ := by
  have hL : 0 < 2 * L := Nat.mul_pos two_pos (NeZero.pos L)
  have : Nonempty (Bx (2 * L)) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  choose φ hφ using fun y : Site4D Nc ↦ exists_isLow (boxNet (2 * L)) (quats U y)
  exact ⟨φ, hφ⟩

/-- A chain of depth `J` goes on with frames on all levels, and its functional stays. -/
theorem exists_extension {J : ℕ} {V : Link4D Nc → G} {W : Fields L Nc} {φ : Frames L Nc}
    (h : Chained J V W φ) : ∃ (W' : Fields L Nc) (φ' : Frames L Nc),
      (W' 0 = V ∧ ∀ n, Framed (under W' n) (φ' n)) ∧ total J W' φ' = total J W φ := by
  obtain ⟨W', hW'⟩ : ∃ W' : Fields L Nc, ∀ n ≤ J, W' n = W n :=
    ⟨fun n ↦ if n ≤ J then W n else 1, fun n hn ↦ ite_eq_left hn⟩
  have h1 : ∀ n < J, under W' n = under W n := fun n hn ↦ hW' (n + 1) hn
  have key : ∀ n, ∃ ψ : Site4D (side L Nc n) → Bx (2 * L) → ℍ,
      Framed (under W' n) ψ ∧ (n < J → ψ = φ n) := by
    intro n
    by_cases hn : n < J
    · refine ⟨φ n, ?_, fun _ ↦ rfl⟩
      rw [h1 n hn]
      exact h.2 n hn
    · obtain ⟨ψ, hψ⟩ := exists_framed (under W' n)
      exact ⟨ψ, hψ, fun h' ↦ absurd h' hn⟩
  choose φ' hφ1 hφ2 using key
  refine ⟨W', φ', ⟨(hW' 0 (Nat.zero_le J)).trans h.1, hφ1⟩, ?_⟩
  unfold total
  rw [hW' J le_rfl]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  have hn' := mem_range.mp hn
  rw [hW' n hn'.le, h1 n hn', hφ2 n hn']

/-- **A LEAST CHAIN EXISTS** over every coarse field, for every side of the steps and every
    depth. -/
theorem exists_leastChain (J : ℕ) (V : Link4D Nc → G) :
    ∃ (W : Fields L Nc) (φ : Frames L Nc), LeastChain J V W φ := by
  have hne : {p : Fields L Nc × Frames L Nc |
      p.1 0 = V ∧ ∀ n, Framed (under p.1 n) (p.2 n)}.Nonempty := by
    obtain ⟨W, hW⟩ : ∃ W : Fields L Nc, W 0 = V :=
      ⟨Function.update (fun _ ↦ 1) 0 V, Function.update_self 0 _ _⟩
    choose φ hφ using fun n ↦ exists_framed (under W n)
    exact ⟨(W, φ), hW, hφ⟩
  obtain ⟨p, hp, hmin⟩ :=
    (isCompact_chains V).exists_isMinOn hne (continuous_total J).continuousOn
  refine ⟨p.1, p.2, ⟨hp.1, fun n _ ↦ hp.2 n⟩, fun W' φ' h ↦ ?_⟩
  obtain ⟨W'', φ'', h1, h2⟩ := exists_extension h
  rw [← h2]
  exact isMinOn_iff.mp hmin (W'', φ'') h1

/-! ## Section 3. Every step of a least chain is least -/

/-- What lies below the level `n + 1` of a chain of depth `J`, as a function of the field of this
    level: Wilson's action at the finest level, else the noises of the next step. -/
def below (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ)
    (U : Link4D (fine L (side L Nc n)) → G) : ℝ :=
  if n + 1 = J then act U else
    noises (Nc := side L Nc (n + 1)) U (under W (n + 1)) (φ (n + 1))

/-- The part of the functional of a chain that does not read the step from the level `n`. -/
def rest (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) : ℝ :=
  (if n + 1 = J then 0 else coarse (W J)) +
    ∑ m ∈ ((range J).erase n).erase (n + 1), noises (W m) (under W m) (φ m)

theorem total_split {J n : ℕ} (hn : n < J) (W : Fields L Nc) (φ : Frames L Nc) :
    total J W φ = below J W φ n (under W n) + noises (W n) (under W n) (φ n) +
      rest J W φ n := by
  have h1 : ∑ m ∈ range J, noises (W m) (under W m) (φ m) =
      noises (W n) (under W n) (φ n) +
        ∑ m ∈ (range J).erase n, noises (W m) (under W m) (φ m) :=
    (add_sum_erase (range J) (fun m ↦ noises (W m) (under W m) (φ m)) (mem_range.mpr hn)).symm
  unfold total below rest
  rw [h1]
  by_cases hJ : n + 1 = J
  · have h2 : n + 1 ∉ (range J).erase n := fun h ↦ by
      have := mem_range.mp (mem_of_mem_erase h)
      omega
    have h3 : act (under W n) = coarse (W J) := by
      subst hJ
      rfl
    rw [ite_eq_left hJ, ite_eq_left hJ, erase_eq_of_notMem h2, h3]
    ring
  · have h2 : n + 1 ∈ (range J).erase n :=
      mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
    have h3 : ∑ m ∈ (range J).erase n, noises (W m) (under W m) (φ m) =
        noises (W (n + 1)) (under W (n + 1)) (φ (n + 1)) +
          ∑ m ∈ ((range J).erase n).erase (n + 1), noises (W m) (under W m) (φ m) :=
      (add_sum_erase ((range J).erase n) (fun m ↦ noises (W m) (under W m) (φ m)) h2).symm
    have h4 : noises (Nc := side L Nc (n + 1)) (under W n) (under W (n + 1)) (φ (n + 1)) =
        noises (W (n + 1)) (under W (n + 1)) (φ (n + 1)) := rfl
    rw [ite_eq_right hJ, ite_eq_right hJ, h3, h4]
    ring

/-- The rest of the functional does not read the field of the level `n + 1` and the frames of the
    level `n`. -/
theorem rest_congr {J n : ℕ} {W W' : Fields L Nc} {φ φ' : Frames L Nc}
    (h1 : ∀ m, m ≠ n + 1 → W' m = W m) (h2 : ∀ m, m ≠ n → φ' m = φ m) :
    rest J W' φ' n = rest J W φ n := by
  have e1 : (if n + 1 = J then (0 : ℝ) else coarse (W' J)) =
      if n + 1 = J then (0 : ℝ) else coarse (W J) := by
    by_cases hJ : n + 1 = J
    · rw [ite_eq_left hJ, ite_eq_left hJ]
    · rw [ite_eq_right hJ, ite_eq_right hJ, h1 J (Ne.symm hJ)]
  have e2 : ∑ m ∈ ((range J).erase n).erase (n + 1), noises (W' m) (under W' m) (φ' m) =
      ∑ m ∈ ((range J).erase n).erase (n + 1), noises (W m) (under W m) (φ m) := by
    refine sum_congr rfl fun m hm ↦ ?_
    have h5 := mem_erase.mp hm
    have h6 := mem_erase.mp h5.2
    have h7 : under W' m = under W m := h1 (m + 1) (by omega)
    rw [h1 m h5.1, h7, h2 m h6.1]
  unfold rest
  rw [e1, e2]

/-- What lies below the level `n + 1` does not read the fields up to this level and the frames of
    the level `n`. -/
theorem below_congr {J n : ℕ} {W W' : Fields L Nc} {φ φ' : Frames L Nc}
    (h1 : ∀ m, m ≠ n + 1 → W' m = W m) (h2 : ∀ m, m ≠ n → φ' m = φ m) :
    below J W' φ' n = below J W φ n := by
  have h3 : under W' (n + 1) = under W (n + 1) := h1 (n + 1 + 1) (by omega)
  have h4 : φ' (n + 1) = φ (n + 1) := h2 (n + 1) (by omega)
  unfold below
  rw [h3, h4]

/-- **EVERY STEP OF A LEAST CHAIN IS LEAST** between the field above it and what lies below it. -/
theorem LeastChain.step {J : ℕ} {V : Link4D Nc → G} {W : Fields L Nc} {φ : Frames L Nc}
    (h : LeastChain J V W φ) {n : ℕ} (hn : n < J) :
    LeastFor (below J W φ n) (W n) (under W n) (φ n) := by
  refine ⟨h.1.2 n hn, fun U' φ' hF ↦ ?_⟩
  obtain ⟨W', hW1, a2⟩ : ∃ W' : Fields L Nc, W' (n + 1) = U' ∧ ∀ m, m ≠ n + 1 → W' m = W m :=
    ⟨Function.update W (n + 1) U', Function.update_self (n + 1) _ _,
      fun m hm ↦ Function.update_of_ne hm _ _⟩
  obtain ⟨ψ, a4, a5⟩ : ∃ ψ : Frames L Nc, ψ n = φ' ∧ ∀ m, m ≠ n → ψ m = φ m :=
    ⟨Function.update φ n φ', Function.update_self n _ _,
      fun m hm ↦ Function.update_of_ne hm _ _⟩
  have a1 : under W' n = U' := hW1
  have a3 : ∀ m, m ≠ n → under W' m = under W m := fun m hm ↦ a2 (m + 1) (by omega)
  have hc : Chained J V W' ψ := by
    refine ⟨(a2 0 (by omega)).trans h.1.1, fun m hm ↦ ?_⟩
    by_cases hmn : m = n
    · rw [hmn, a1, a4]
      exact hF
    · rw [a3 m hmn, a5 m hmn]
      exact h.1.2 m hm
  have h1 := h.2 W' ψ hc
  rw [total_split hn, total_split hn W' ψ] at h1
  have h2 : below J W' ψ n (under W' n) = below J W φ n U' := by
    rw [a1, below_congr a2 a5]
  have h3 : noises (W' n) (under W' n) (ψ n) = noises (W n) U' φ' := by
    rw [a1, a2 n (by omega), a4]
  rw [h2, h3, rest_congr a2 a5] at h1
  exact le_of_add_le_add_right h1

/-- Half the force of what lies below the level `n + 1`, at the links of this level. -/
def pushed (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) :
    Fin 4 → Site4D (fine L (side L Nc n)) → ℍ :=
  if n + 1 = J then force (under W n) else fun μ x ↦
    -(avg (Nc := side L Nc (n + 1)) (under W (n + 1)) (φ (n + 1)) x μ *
      star (u (under W n) μ x)).im

theorem hasForce_below (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) :
    HasForce (below J W φ n) (under W n) (pushed J W φ n) := by
  by_cases hJ : n + 1 = J
  · have e1 : below J W φ n = act := funext fun U ↦ ite_eq_left hJ
    have e2 : pushed J W φ n = force (under W n) := ite_eq_left hJ
    rw [e1, e2]
    exact hasForce_act _
  · have e1 : below J W φ n = fun U ↦ ∑ x, ∑ μ,
        noise (avg (Nc := side L Nc (n + 1)) (under W (n + 1)) (φ (n + 1)) x μ)
          (quat (U (x, μ))) := funext fun U ↦ ite_eq_right hJ
    have e2 : pushed J W φ n = fun μ x ↦
        -(avg (Nc := side L Nc (n + 1)) (under W (n + 1)) (φ (n + 1)) x μ *
          star (u (under W n) μ x)).im := ite_eq_right hJ
    rw [e1, e2]
    exact hasForce_noises
      (fun x μ ↦ avg (Nc := side L Nc (n + 1)) (under W (n + 1)) (φ (n + 1)) x μ) (under W n)

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem re_pushed (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) (ν : Fin 4)
    (x : Site4D (fine L (side L Nc n))) : (pushed J W φ n ν x).re = 0 := by
  unfold pushed
  split_ifs
  · exact Quaternion.re_im _
  · exact (Quaternion.re_neg _).trans (neg_eq_zero.mpr (Quaternion.re_im _))

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D (coarse coarse_nonneg)
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D
open Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt

/-! ## Section 4. The largest value and the square norm of a function on the links -/

section Norms

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {F F' : Fin 4 → Site4D N → ℝ} {c : ℝ}

/-- The largest value of a function on the links. -/
def most (F : Fin 4 → Site4D N → ℝ) : ℝ := ⨆ p : Fin 4 × Site4D N, F p.1 p.2

/-- The square norm of a function on the links. -/
def norm2 (F : Fin 4 → Site4D N → ℝ) : ℝ := √(∑ ν, ∑ x, F ν x ^ 2)

theorem le_most (F : Fin 4 → Site4D N → ℝ) (ν : Fin 4) (x : Site4D N) : F ν x ≤ most F :=
  le_ciSup (f := fun p : Fin 4 × Site4D N ↦ F p.1 p.2) (Set.finite_range _).bddAbove (ν, x)

omit [∀ i, NeZero (N i)] in
theorem most_le (h : ∀ ν x, F ν x ≤ c) : most F ≤ c := by
  have : Nonempty (Fin 4 × Site4D N) := ⟨(0, 0)⟩
  exact ciSup_le fun p ↦ h p.1 p.2

theorem most_nonneg (h : ∀ ν x, 0 ≤ F ν x) : 0 ≤ most F := (h 0 0).trans (le_most F 0 0)

theorem norm2_nonneg (F : Fin 4 → Site4D N → ℝ) : 0 ≤ norm2 F := Real.sqrt_nonneg _

theorem sq_norm2 (F : Fin 4 → Site4D N → ℝ) : norm2 F ^ 2 = ∑ ν, ∑ x, F ν x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm2_le (hc : 0 ≤ c) (h : ∑ ν, ∑ x, F ν x ^ 2 ≤ c ^ 2) : norm2 F ≤ c :=
  Real.sqrt_le_iff.mpr ⟨hc, h⟩

theorem sum_sq_le_norm2 (F : Fin 4 → Site4D N → ℝ) (ν : Fin 4) :
    ∑ x, F ν x ^ 2 ≤ norm2 F ^ 2 := by
  rw [sq_norm2]
  exact single_le_sum (f := fun ν ↦ ∑ x, F ν x ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)

theorem le_norm2 (F : Fin 4 → Site4D N → ℝ) (ν : Fin 4) (x : Site4D N) : F ν x ≤ norm2 F := by
  refine le_of_sq_le_sq ?_ (norm2_nonneg F)
  exact (single_le_sum (f := fun x ↦ F ν x ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ x)).trans
    (sum_sq_le_norm2 F ν)

theorem norm2_mono (h0 : ∀ ν x, 0 ≤ F ν x) (h : ∀ ν x, F ν x ≤ F' ν x) : norm2 F ≤ norm2 F' :=
  Real.sqrt_le_sqrt (sum_le_sum fun ν _ ↦ sum_le_sum fun x _ ↦
    pow_le_pow_left₀ (h0 ν x) (h ν x) 2)

theorem norm2_add_le (F F' : Fin 4 → Site4D N → ℝ) :
    norm2 (fun ν x ↦ F ν x + F' ν x) ≤ norm2 F + norm2 F' := by
  have h := sqrt_sum_sq_add_le (univ : Finset (Fin 4 × Site4D N)) (fun p ↦ F p.1 p.2)
    fun p ↦ F' p.1 p.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

end Norms

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]

/-- Laid on the lines a function loses the factor `1 / L` in the square norm. -/
theorem norm2_lay_le (h : Fin 4 → Site4D Nc → ℝ) :
    norm2 (fun ν x ↦ lay (L := L) ν (fun y _ ↦ h ν y) x) ≤ 1 / (L : ℝ) * norm2 h := by
  refine norm2_le (mul_nonneg (by positivity) (norm2_nonneg h)) ?_
  refine (sum_le_sum fun ν _ ↦ sum_lay_const_sq_le (L := L) ν (h ν)).trans (le_of_eq ?_)
  rw [← mul_sum, mul_pow, sq_norm2]
  ring

/-! ## Section 5. The strength of the force on each level -/

/-- **THE STRENGTH OF THE FORCE** at a link of the level `n`: of the noise of this link if there is
    a level below, of Wilson's action at the finest level. -/
def strength (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) (ν : Fin 4)
    (x : Site4D (side L Nc n)) : ℝ :=
  if n < J then ‖pull (avg (under W n) (φ n) x ν) (quat (W n (x, ν)))‖
  else ‖(2 : ℝ) • force (W n) ν x‖

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem strength_nonneg (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) (ν : Fin 4)
    (x : Site4D (side L Nc n)) : 0 ≤ strength J W φ n ν x := by
  unfold strength
  split_ifs <;> exact norm_nonneg _

variable {J : ℕ} {W : Fields L Nc} {φ : Frames L Nc} {n : ℕ}

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem strength_of_lt (hn : n < J) (ν : Fin 4) (x : Site4D (side L Nc n)) :
    strength J W φ n ν x = ‖pull (avg (under W n) (φ n) x ν) (quat (W n (x, ν)))‖ :=
  ite_eq_left hn

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem strength_succ (hn : n < J) (ν : Fin 4) (x : Site4D (fine L (side L Nc n))) :
    strength J W φ (n + 1) ν x = ‖(2 : ℝ) • pushed J W φ n ν x‖ := by
  by_cases hJ : n + 1 = J
  · have e2 : pushed J W φ n = force (under W n) := ite_eq_left hJ
    have e3 : strength J W φ (n + 1) ν x = ‖(2 : ℝ) • force (W (n + 1)) ν x‖ :=
      ite_eq_right (by omega)
    rw [e2, e3]
    rfl
  · have e2 : pushed J W φ n = fun μ x ↦
        -(avg (Nc := side L Nc (n + 1)) (under W (n + 1)) (φ (n + 1)) x μ *
          star (u (under W n) μ x)).im := ite_eq_right hJ
    have e3 : strength J W φ (n + 1) ν x =
        ‖pull (avg (under W (n + 1)) (φ (n + 1)) x ν) (quat (W (n + 1) (x, ν)))‖ :=
      ite_eq_left (by omega)
    rw [e2, e3, smul_neg, norm_neg]
    rfl

/-- The square of the force of a noise, exactly. -/
theorem norm_pull_sq (M : ℍ) {v : ℍ} (hv : ‖v‖ = 1) :
    ‖pull M v‖ ^ 2 = 2 * noise M v * (2 * ‖M‖ - noise M v / 2) := by
  have h1 := norm_sq_eq_re_add_im (M * star v)
  have h2 : (M * star v).re = inner ℝ M v := (Quaternion.inner_def M v).symm
  have h3 : ‖M * star v‖ = ‖M‖ := by rw [norm_mul, norm_star, hv, mul_one]
  rw [h2, h3] at h1
  have h4 : ‖pull M v‖ ^ 2 = 4 * ‖(M * star v).im‖ ^ 2 := by
    rw [pull, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    norm_num
  have h5 : ‖(M * star v).im‖ ^ 2 = ‖M‖ ^ 2 - inner ℝ M v ^ 2 := by linarith
  rw [h4, h5]
  unfold noise
  ring

/-- A small noise is at most the square of its force. -/
theorem noise_le_sq_pull {M v : ℍ} (hv : ‖v‖ = 1) (hM : 1 / 2 ≤ ‖M‖) (hψ : noise M v ≤ 1) :
    noise M v ≤ ‖pull M v‖ ^ 2 := by
  have h0 := noise_nonneg hv M
  rw [norm_pull_sq M hv]
  have h1 := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 ≤ 2 * ‖M‖ - noise M v / 2)
    (by linarith : 0 ≤ 2 * noise M v)
  linarith

theorem sq_pull_le {M v : ℍ} (hv : ‖v‖ = 1) (hM : ‖M‖ ≤ 16) :
    ‖pull M v‖ ^ 2 ≤ 64 * noise M v := by
  have h0 := noise_nonneg hv M
  rw [norm_pull_sq M hv]
  have h1 := mul_le_mul_of_nonneg_left (by linarith : 2 * ‖M‖ - noise M v / 2 ≤ 32)
    (by linarith : 0 ≤ 2 * noise M v)
  linarith

omit [∀ i, NeZero (Nc i)] in
/-- An average in frames is at most sixteen, without any smallness. -/
theorem norm_avg_le {U : Link4D (fine L Nc) → G} {ψ : Site4D Nc → Bx (2 * L) → ℍ}
    (hF : Framed U ψ) (y : Site4D Nc) (ν : Fin 4) : ‖avg U ψ y ν‖ ≤ 16 := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hs : ∀ y, sz (ψ y) = (4 * (L : ℝ) ^ 2) ^ 2 := by
    intro y
    refine ((hF y).1.trans (card_box (2 * L))).trans ?_
    push_cast
    ring
  have h4 : ∀ y, √(sz (ψ y)) = 4 * (L : ℝ) ^ 2 := fun y ↦ by
    rw [hs y, Real.sqrt_sq (by positivity)]
  have h1 := norm_wip_le wt_nonneg (wt_le hL) (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 4) (ψ y)
    fun z ↦ line U y ν z * ψ (y + unitStep ν) z
  rw [sz_line, h4, h4] at h1
  refine h1.trans (le_of_eq ?_)
  calc 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (4 * (L : ℝ) ^ 2)) =
        16 * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by ring
    _ = 16 := by rw [one_div_mul_cancel (pow_ne_zero 4 hL'), mul_one]

/-- What a step adds to the forces, in the square norm; nothing at the coarse level. -/
def gain (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) : ℕ → ℝ
  | 0 => 0
  | n + 1 => norm2 (added (W n) (under W n) (φ n) (pushed J W φ n))

theorem gain_nonneg (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) : 0 ≤ gain J W φ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact norm2_nonneg _

section Step

variable {k : ℕ} {V : Link4D Nc → G}

/-- **ONE LEVEL DOWN** the force is below the force one level up, laid on the lines of the averages
    with the factor one, plus what is added. -/
theorem strength_step (hk : L = 2 ^ k) (h : LeastChain J V W φ) (hn : n < J)
    (hU : Calm (under W n)) (ν : Fin 4) (x : Site4D (fine L (side L Nc n))) :
    strength J W φ (n + 1) ν x ≤ lay ν (fun y _ ↦ strength J W φ n ν y) x +
      added (W n) (under W n) (φ n) (pushed J W φ n) ν x := by
  have h1 := norm_two_force_le hk hU (h.1.2 n hn) (W n) (pushed J W φ n) ν x
  have e : (fun (y : Site4D (side L Nc n)) (_ : Bx (2 * L)) ↦ strength J W φ n ν y) =
      fun y _ ↦ ‖pull (avg (under W n) (φ n) y ν) (quat (W n (y, ν)))‖ :=
    funext fun y ↦ funext fun _ ↦ strength_of_lt hn ν y
  have e' : lay ν (fun (y : Site4D (side L Nc n)) (_ : Bx (2 * L)) ↦ strength J W φ n ν y) x =
      lay ν (fun y _ ↦ ‖pull (avg (under W n) (φ n) y ν) (quat (W n (y, ν)))‖) x :=
    congrArg (fun g ↦ lay ν g x) e
  have h2 : strength J W φ (n + 1) ν x = ‖(2 : ℝ) • pushed J W φ n ν x‖ := strength_succ hn ν x
  rw [h2, e']
  exact h1

/-- The noises of a step are at most the square of the force, if they are small. -/
theorem noise_le_strength (hk : L = 2 ^ k) (h : LeastChain J V W φ) (hs : total J W φ ≤ 1)
    (hn : n < J) (hU : Calm (under W n)) (y : Site4D (side L Nc n)) (ν : Fin 4) :
    noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν))) ≤ strength J W φ n ν y ^ 2 := by
  rw [strength_of_lt hn]
  refine noise_le_sq_pull (quat_unit _) (half_le_avg hk hU (h.1.2 n hn) y ν) ?_
  refine le_trans ?_ ((noises_le_total W φ hn).trans hs)
  exact (single_le_sum (f := fun ν ↦ noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν))))
    (fun _ _ ↦ noise_nonneg (quat_unit _) _) (mem_univ ν)).trans
      (single_le_sum (f := fun y ↦ ∑ ν, noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν))))
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ noise_nonneg (quat_unit _) _) (mem_univ y))

theorem noises_le_norm2 (hk : L = 2 ^ k) (h : LeastChain J V W φ) (hs : total J W φ ≤ 1)
    (hn : n < J) (hU : Calm (under W n)) :
    noises (W n) (under W n) (φ n) ≤ norm2 (strength J W φ n) ^ 2 := by
  rw [sq_norm2, sum_comm]
  exact sum_le_sum fun y _ ↦ sum_le_sum fun ν _ ↦ noise_le_strength hk h hs hn hU y ν

/-- **WHAT A STEP ADDS TO THE FORCES** in the square norm. -/
theorem gain_le (hk : L = 2 ^ k) (h : LeastChain J V W φ) (hs : total J W φ ≤ 1) (hn : n < J)
    (hc : calmness (under W n) ≤ 1 / 1000000000) :
    gain J W φ (n + 1) ≤ 15000000000000 / L *
      (calmness (under W n) + most (strength J W φ n)) * norm2 (strength J W φ n) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hU := calm_of_calmness hc
  have he0 := calmness_nonneg (under W n)
  have hu0 : 0 ≤ most (strength J W φ n) := most_nonneg (strength_nonneg J W φ n)
  have hη : ∀ y ν, √(noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν)))) +
      √(load (under W n) y ν) ≤ 5000 * (calmness (under W n) + most (strength J W φ n)) := by
    intro y ν
    have h1 : √(noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν)))) ≤
        most (strength J W φ n) := by
      refine (Real.sqrt_le_iff.mpr ⟨strength_nonneg J W φ n ν y, ?_⟩).trans (le_most _ ν y)
      exact noise_le_strength hk h hs hn hU y ν
    have h2 : √(load (under W n) y ν) ≤ 5000 * calmness (under W n) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, (load_le_calmness y ν).trans ?_⟩
      have := sq_nonneg (calmness (under W n))
      rw [mul_pow]
      linarith
    linarith
  have h3 := sqrt_added_le hk (hasForce_below J W φ n) (re_pushed J W φ n) (h.step hn) hU hη
  have h4 : √(noises (W n) (under W n) (φ n)) ≤ norm2 (strength J W φ n) :=
    Real.sqrt_le_iff.mpr ⟨norm2_nonneg _, noises_le_norm2 hk h hs hn hU⟩
  refine h3.trans ?_
  calc 3000000000 / (L : ℝ) * (5000 * (calmness (under W n) + most (strength J W φ n)) *
        √(noises (W n) (under W n) (φ n))) ≤ 3000000000 / (L : ℝ) *
          (5000 * (calmness (under W n) + most (strength J W φ n)) *
            norm2 (strength J W φ n)) := by gcongr
    _ = _ := by ring

/-- The gradients of the noises against the forces. -/
theorem norm_slope_le (hk : L = 2 ^ k) (h : LeastChain J V W φ) (hs : total J W φ ≤ 1)
    (hn : n < J) (hU : Calm (under W n)) (y : Site4D (side L Nc n)) (ν : Fin 4) :
    ‖slope (W n) (under W n) (φ n) y ν‖ ^ 2 ≤ 2 * strength J W φ n ν y ^ 2 := by
  have h1 := slope_sq_le (V := W n) hk hU (h.1.2 n hn) y ν
  have h2 := noise_le_strength hk h hs hn hU y ν
  linarith

theorem norm2_strength_le (h : LeastChain J V W φ) (hn : n < J) :
    norm2 (strength J W φ n) ≤ 8 * √(total J W φ) := by
  refine norm2_le (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (total_nonneg J W φ), sum_comm]
  have h1 : ∀ (y : Site4D (side L Nc n)) (ν : Fin 4), strength J W φ n ν y ^ 2 ≤
      64 * noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν))) := by
    intro y ν
    rw [strength_of_lt hn]
    exact sq_pull_le (quat_unit _) (norm_avg_le (h.1.2 n hn) y ν)
  calc ∑ y, ∑ ν, strength J W φ n ν y ^ 2 ≤ ∑ y, ∑ ν,
        64 * noise (avg (under W n) (φ n) y ν) (quat (W n (y, ν))) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun ν _ ↦ h1 y ν
    _ = 64 * noises (W n) (under W n) (φ n) := by
        simp only [← mul_sum]
        rfl
    _ ≤ 8 ^ 2 * total J W φ := by
        have := noises_le_total W φ hn
        linarith

end Step

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (mass_face_le_action)
open Aperanton.GreenSumsOfCovariantDifferencesFromTheLargestValueAtEverySite4D
  (face_le_of_layers)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D (coarse coarse_nonneg)
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D
open Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
open Aperanton.LargestPlaquettesOfAllLevelsOfAChainFromOneStepInequalities4D

local notation "G" => SU2Group

/-! ## Section 6. The force of a level in layers -/

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]

/-- The layers after one more step: what is added comes first, the others are laid on the lines. -/
def nextLayers (a : Fin 4 → Site4D (fine L Nc) → ℝ) (q : ℕ → Fin 4 → Site4D Nc → ℝ) :
    ℕ → Fin 4 → Site4D (fine L Nc) → ℝ
  | 0 => a
  | t + 1 => fun ν x ↦ lay ν (fun y _ ↦ q t ν y) x

/-- What the layers of the levels from `n` on begin with: the whole force of the level `n`, and
    what each step adds. -/
def born (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n : ℕ) : ℕ → ℝ
  | 0 => norm2 (strength J W φ n)
  | m + 1 => gain J W φ (n + (m + 1))

theorem born_nonneg (J : ℕ) (W : Fields L Nc) (φ : Frames L Nc) (n m : ℕ) :
    0 ≤ born J W φ n m := by
  cases m with
  | zero => exact norm2_nonneg _
  | succ m => exact gain_nonneg J W φ (n + (m + 1))

variable {k J : ℕ} {V : Link4D Nc → G} {W : Fields L Nc} {φ : Frames L Nc}

/-- **THE FORCE OF A LEVEL IN LAYERS.** The layer that began `t` steps higher up has values at most
    `1 / L ^ (3 t)` and a square norm at most `1 / L ^ t` times what it began with. -/
theorem exists_force_layers (hk : L = 2 ^ k) (h : LeastChain J V W φ) (n : ℕ) :
    ∀ N : ℕ, n + N ≤ J → (∀ m < N, Calm (under W (n + m))) →
      ∃ q : ℕ → Fin 4 → Site4D (side L Nc (n + N)) → ℝ, (∀ t ν x, 0 ≤ q t ν x) ∧
        (∀ ν x, strength J W φ (n + N) ν x ≤ ∑ t ∈ range (N + 1), q t ν x) ∧
        (∀ t ≤ N, ∀ ν x, q t ν x ≤ (1 / (L : ℝ) ^ 3) ^ t * born J W φ n (N - t)) ∧
        ∀ t ≤ N, norm2 (q t) ≤ (1 / (L : ℝ)) ^ t * born J W φ n (N - t) := by
  intro N
  induction N with
  | zero =>
    intro _ _
    refine ⟨fun _ ↦ strength J W φ n, fun _ ν x ↦ strength_nonneg J W φ n ν x, fun ν x ↦ ?_,
      fun t ht ν x ↦ ?_, fun t ht ↦ ?_⟩
    · have h0 : ∑ _t ∈ range (0 + 1), strength J W φ n ν x = strength J W φ n ν x := by
        rw [zero_add, sum_range_one]
      exact h0.ge
    · obtain rfl : t = 0 := Nat.le_zero.mp ht
      rw [pow_zero, one_mul]
      exact le_norm2 (strength J W φ n) ν x
    · obtain rfl : t = 0 := Nat.le_zero.mp ht
      rw [pow_zero, one_mul]
      exact le_rfl
  | succ N ih =>
    intro hN hc
    obtain ⟨q, q0, q1, q2, q3⟩ := ih (by omega) fun m hm ↦ hc m (by omega)
    have hn : n + N < J := by omega
    have hU := hc N (Nat.lt_succ_self N)
    set a : Fin 4 → Site4D (fine L (side L Nc (n + N))) → ℝ :=
      added (W (n + N)) (under W (n + N)) (φ (n + N)) (pushed J W φ (n + N)) with ha
    have ha0 : ∀ ν x, 0 ≤ a ν x := fun ν x ↦ added_nonneg _ _ _ _ ν x
    refine ⟨nextLayers a q, fun t ν x ↦ ?_, fun ν x ↦ ?_, fun t ht ν x ↦ ?_, fun t ht ↦ ?_⟩
    · cases t with
      | zero => exact ha0 ν x
      | succ t => exact lay_nonneg (fun y _ ↦ q0 t ν y) x
    · have h1 := strength_step hk h hn hU ν x
      have h2 : lay ν (fun y _ ↦ strength J W φ (n + N) ν y) x ≤
          ∑ t ∈ range (N + 1), lay ν (fun y _ ↦ q t ν y) x := by
        have e := lay_sum (L := L) (Nc := side L Nc (n + N)) (ν := ν) (range (N + 1))
          (fun t y (_ : Bx (2 * L)) ↦ q t ν y) x
        exact (lay_mono (L := L) (Nc := side L Nc (n + N)) (ν := ν)
          (g := fun y _ ↦ strength J W φ (n + N) ν y)
          (g' := fun y _ ↦ ∑ t ∈ range (N + 1), q t ν y) (fun y _ ↦ q1 ν y) x).trans (le_of_eq e)
      rw [sum_range_succ']
      exact h1.trans (add_le_add h2 le_rfl)
    · cases t with
      | zero =>
        rw [pow_zero, one_mul, Nat.sub_zero]
        exact le_norm2 a ν x
      | succ t =>
        have ht' : t ≤ N := Nat.le_of_succ_le_succ ht
        have h1 := lay_le (L := L) (ν := ν) (g := fun y _ ↦ q t ν y)
          (mul_nonneg (by positivity) (born_nonneg J W φ n (N - t))) (fun y _ ↦ q2 t ht' ν y) x
        have e : (1 / (L : ℝ) ^ 3) ^ (t + 1) = (1 / (L : ℝ) ^ 3) ^ t * (1 / (L : ℝ) ^ 3) :=
          pow_succ _ _
        rw [Nat.add_sub_add_right, e]
        refine h1.trans (le_of_eq ?_)
        ring
    · cases t with
      | zero =>
        rw [pow_zero, one_mul, Nat.sub_zero]
        exact le_rfl
      | succ t =>
        have ht' : t ≤ N := Nat.le_of_succ_le_succ ht
        have h1 := norm2_lay_le (L := L) (q t)
        have e : (1 / (L : ℝ)) ^ (t + 1) = (1 / (L : ℝ)) ^ t * (1 / (L : ℝ)) := pow_succ _ _
        rw [Nat.add_sub_add_right, e]
        refine h1.trans ((mul_le_mul_of_nonneg_left (q3 t ht') (by positivity)).trans
          (le_of_eq ?_))
        ring

/-- The sides grow by the factor `L` at every step. -/
theorem pow_le_side (n m : ℕ) (i : Fin 4) :
    L ^ m ≤ side L Nc (n + m) i := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne (side L Nc n i))
  | succ m ih =>
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left L ih

/-- **THE LARGEST FINEST PLAQUETTE FROM THE LAYERS OF THE FORCE** over the last `N + 1` steps of a
    least chain. -/
theorem top_le_of_layers (hk : L = 2 ^ k) {n N : ℕ} (h : LeastChain (n + (N + 1)) V W φ)
    (hs : 10000000 * √(total (n + (N + 1)) W φ) ≤ 1)
    (hc : ∀ m < N + 1, Calm (under W (n + m))) :
    (L : ℝ) ^ (2 * (N + 1)) * top (W (n + (N + 1))) ≤
      4100 * √(total (n + (N + 1)) W φ) + 22000 * (norm2 (strength (n + (N + 1)) W φ n) +
        ∑ m ∈ range (N + 1), (L : ℝ) ^ (2 * (m + 1)) *
          gain (n + (N + 1)) W φ (n + (m + 1))) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL0 : (L : ℝ) ≠ 0 := hL.ne'
  obtain ⟨q, q0, q1, q2, q3⟩ := exists_force_layers hk h n (N + 1) le_rfl hc
  set b : ℕ → ℝ := born (n + (N + 1)) W φ n with hb
  have hb0 : ∀ m, 0 ≤ b m := born_nonneg _ W φ n
  set ε : ℝ := √(total (n + (N + 1)) W φ) with hε
  have hS : √(coarse (W (n + (N + 1)))) ≤ ε := Real.sqrt_le_sqrt (coarse_le_total _ W φ)
  have hLk : (L : ℝ) = 2 ^ k := by rw [hk, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : ∀ t : ℕ, (2 : ℝ) ^ (k * t) = (L : ℝ) ^ t := fun t ↦ by rw [pow_mul, hLk]
  have hside : ∀ i, 2 ^ (k * (N + 1)) ≤ side L Nc (n + (N + 1)) i := fun i ↦ by
    rw [pow_mul, ← hk]
    exact pow_le_side n (N + 1) i
  have hforce : ∀ j x, ‖force (W (n + (N + 1))) j x‖ ≤ ∑ t ∈ range (N + 1 + 1), q t j x := by
    intro j x
    have h1 : strength (n + (N + 1)) W φ (n + (N + 1)) j x =
        ‖(2 : ℝ) • force (W (n + (N + 1))) j x‖ := ite_eq_right (lt_irrefl _)
    have h2 := q1 j x
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 := norm_nonneg (force (W (n + (N + 1))) j x)
    linarith
  have key : ∀ i j x, ‖face (W (n + (N + 1))) i j x‖ ≤ 4100 / 4 ^ (k * (N + 1)) *
      √(coarse (W (n + (N + 1)))) + 21 / 5 * ∑ t ∈ range (N + 1 + 1),
        (4 * 2 ^ (k * t) * ((1 / (L : ℝ) ^ 3) ^ t * b (N + 1 - t)) +
          5024 / 2 ^ (k * t) * ((1 / (L : ℝ)) ^ t * b (N + 1 - t))) := by
    refine face_le_of_layers (W (n + (N + 1))) hside (S := coarse (W (n + (N + 1))))
      (fun a b ↦ mass_face_le_action _ a b) ?_ (range (N + 1 + 1)) (h := q)
      (fun t _ j x ↦ q0 t j x) hforce (fun t ↦ k * t)
      (q := fun t ↦ (1 / (L : ℝ) ^ 3) ^ t * b (N + 1 - t))
      (m := fun t ↦ (1 / (L : ℝ)) ^ t * b (N + 1 - t))
      (fun t ht j x ↦ q2 t (Nat.lt_succ_iff.mp (mem_range.mp ht)) j x)
      (fun t _ ↦ mul_nonneg (by positivity) (hb0 _)) (fun t ht j ↦ ?_)
    · refine le_trans ?_ hs
      exact mul_le_mul_of_nonneg_left hS (by norm_num)
    · exact (sum_sq_le_norm2 (q t) j).trans (pow_le_pow_left₀ (norm2_nonneg _)
        (q3 t (Nat.lt_succ_iff.mp (mem_range.mp ht))) 2)
  -- the sum of the layers
  have hterm : ∀ t ∈ range (N + 1 + 1), (4 * 2 ^ (k * t) * ((1 / (L : ℝ) ^ 3) ^ t *
      b (N + 1 - t)) + 5024 / 2 ^ (k * t) * ((1 / (L : ℝ)) ^ t * b (N + 1 - t))) =
        5028 / (L : ℝ) ^ (2 * (N + 1)) * ((L : ℝ) ^ (2 * (N + 1 - t)) * b (N + 1 - t)) := by
    intro t ht
    have ht' : t ≤ N + 1 := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have e1 : (L : ℝ) ^ (2 * (N + 1)) = (L : ℝ) ^ (2 * (N + 1 - t)) * (L : ℝ) ^ (2 * t) := by
      rw [← pow_add]
      congr 1
      omega
    have e0 : (L : ℝ) * (1 / (L : ℝ) ^ 3) = 1 / (L : ℝ) ^ 2 := by
      rw [show (L : ℝ) ^ 3 = L * (L : ℝ) ^ 2 by ring, ← one_div_mul_one_div, ← mul_assoc,
        mul_one_div_cancel hL0, one_mul]
    have e2 : (L : ℝ) ^ t * (1 / (L : ℝ) ^ 3) ^ t = 1 / (L : ℝ) ^ (2 * t) := by
      rw [← mul_pow, e0, one_div_pow, ← pow_mul]
    have e3 : 1 / (L : ℝ) ^ t * (1 / (L : ℝ)) ^ t = 1 / (L : ℝ) ^ (2 * t) := by
      rw [one_div_pow, one_div_mul_one_div, ← pow_add, two_mul]
    have e4 : 1 / (L : ℝ) ^ (2 * (N + 1)) * (L : ℝ) ^ (2 * (N + 1 - t)) =
        1 / (L : ℝ) ^ (2 * t) := by
      rw [e1, ← one_div_mul_one_div, mul_right_comm, one_div_mul_cancel (pow_ne_zero _ hL0),
        one_mul]
    rw [hpow]
    calc 4 * (L : ℝ) ^ t * ((1 / (L : ℝ) ^ 3) ^ t * b (N + 1 - t)) +
          5024 / (L : ℝ) ^ t * ((1 / (L : ℝ)) ^ t * b (N + 1 - t)) =
          4 * ((L : ℝ) ^ t * (1 / (L : ℝ) ^ 3) ^ t) * b (N + 1 - t) +
            5024 * (1 / (L : ℝ) ^ t * (1 / (L : ℝ)) ^ t) * b (N + 1 - t) := by ring
      _ = 5028 * (1 / (L : ℝ) ^ (2 * (N + 1)) * (L : ℝ) ^ (2 * (N + 1 - t))) *
            b (N + 1 - t) := by
          rw [e2, e3, e4]
          ring
      _ = _ := by ring
  have hsum : ∑ t ∈ range (N + 1 + 1), (L : ℝ) ^ (2 * (N + 1 - t)) * b (N + 1 - t) =
      b 0 + ∑ m ∈ range (N + 1), (L : ℝ) ^ (2 * (m + 1)) * b (m + 1) := by
    rw [sum_flip fun s ↦ (L : ℝ) ^ (2 * s) * b s,
      sum_range_succ' (fun s ↦ (L : ℝ) ^ (2 * s) * b s) (N + 1), mul_zero, pow_zero, one_mul]
    exact add_comm _ _
  have h4 : (4 : ℝ) ^ (k * (N + 1)) = (L : ℝ) ^ (2 * (N + 1)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (k * (N + 1)), pow_mul, hpow,
      ← pow_mul, mul_comm (N + 1) 2]
  set P : ℝ := (L : ℝ) ^ (2 * (N + 1)) with hP
  have hP0 : 0 < P := by positivity
  set T : ℝ := b 0 + ∑ m ∈ range (N + 1), (L : ℝ) ^ (2 * (m + 1)) * b (m + 1) with hT
  have hT0 : 0 ≤ T :=
    add_nonneg (hb0 0) (sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hb0 _))
  have htop : top (W (n + (N + 1))) ≤ 4100 / P * ε + 21 / 5 * (5028 / P * T) := by
    refine top_le fun i j x ↦ (key i j x).trans ?_
    rw [sum_congr rfl hterm, ← mul_sum, hsum, h4]
    exact add_le_add (mul_le_mul_of_nonneg_left hS (by positivity)) le_rfl
  have hfin := mul_le_mul_of_nonneg_left htop hP0.le
  have e5 : P * (4100 / P * ε + 21 / 5 * (5028 / P * T)) =
      (P * P⁻¹) * (4100 * ε + 21 / 5 * 5028 * T) := by ring
  rw [e5, mul_inv_cancel₀ hP0.ne', one_mul] at hfin
  have hT' : T = norm2 (strength (n + (N + 1)) W φ n) + ∑ m ∈ range (N + 1),
      (L : ℝ) ^ (2 * (m + 1)) * gain (n + (N + 1)) W φ (n + (m + 1)) := rfl
  rw [← hT']
  linarith

/-! ## Section 7. All levels of a least chain -/

/-- **THE ONE-STEP INEQUALITIES HOLD ALONG A LEAST CHAIN** of small value, with numbers that see
    neither the side of the steps nor the depth nor the torus. -/
theorem ladder_of_leastChain (hk : L = 2 ^ k) (h : LeastChain J V W φ)
    (hs : 10000000 * √(total J W φ) ≤ 1) :
    Ladder J L (10 ^ 18) (1 / 1000000000) (8 * √(total J W φ)) (fun n ↦ top (W n))
      (fun n ↦ √(coarse (W n))) (fun n ↦ min ((L : ℝ) ^ 2 * top (W n)) √(coarse (W n)))
      (fun n ↦ most (strength J W φ n)) (fun n ↦ norm2 (strength J W φ n)) (gain J W φ) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hε0 := Real.sqrt_nonneg (total J W φ)
  have hs1 : total J W φ ≤ 1 := by
    have h1 : √(total J W φ) ≤ 1 := by linarith
    have h2 := Real.sq_sqrt (total_nonneg J W φ)
    have h3 := pow_le_pow_left₀ hε0 h1 2
    linarith
  have hu0 : ∀ n, 0 ≤ most (strength J W φ n) := fun n ↦ most_nonneg (strength_nonneg J W φ n)
  have hk0 : ∀ n, 0 ≤ norm2 (strength J W φ n) := fun n ↦ norm2_nonneg _
  refine
    { f_nonneg := fun n ↦ top_nonneg _
      g_nonneg := fun n ↦ Real.sqrt_nonneg _
      e_nonneg := fun n ↦ le_min (mul_nonneg (sq_nonneg _) (top_nonneg _)) (Real.sqrt_nonneg _)
      u_nonneg := hu0
      k_nonneg := hk0
      r_nonneg := gain_nonneg J W φ
      e_le_f := fun n ↦ min_le_left _ _
      e_le_g := fun n ↦ min_le_right _ _
      u_le_k := fun n ↦ most_le fun ν x ↦ le_norm2 _ ν x
      noises := fun n hn ↦ norm2_strength_le h hn
      last := ?_
      step_k := fun n hn hc ↦ ?_
      step_u := fun n hn hc ↦ ?_
      step_r := fun n hn hc ↦ ?_
      step_f := fun n hn hc ↦ ?_
      step_g := fun n hn hc ↦ ?_
      layers := fun n N hN hc ↦ ?_ }
  · have h1 : √(coarse (W J)) ≤ √(total J W φ) := Real.sqrt_le_sqrt (coarse_le_total J W φ)
    linarith
  · have hU : Calm (under W n) := calm_of_calmness hc
    refine (norm2_mono (strength_nonneg J W φ (n + 1)) fun ν x ↦
      strength_step hk h hn hU ν x).trans ((norm2_add_le _ _).trans ?_)
    exact add_le_add (norm2_lay_le (strength J W φ n)) le_rfl
  · have hU : Calm (under W n) := calm_of_calmness hc
    refine most_le fun ν x ↦ (strength_step hk h hn hU ν x).trans (add_le_add ?_ ?_)
    · refine (lay_le (hu0 n) (fun y _ ↦ le_most _ ν y) x).trans (le_of_eq ?_)
      rw [one_div_mul_eq_div]
    · exact le_norm2 _ ν x
  · refine (gain_le hk h hs1 hn hc).trans ?_
    have h1 : 0 ≤ 1 / (L : ℝ) * (calmness (under W n) + most (strength J W φ n)) *
        norm2 (strength J W φ n) :=
      mul_nonneg (mul_nonneg (by positivity) (add_nonneg (calmness_nonneg _) (hu0 n))) (hk0 n)
    change _ ≤ 10 ^ 18 / (L : ℝ) * (calmness (under W n) + most (strength J W φ n)) *
      norm2 (strength J W φ n)
    calc 15000000000000 / (L : ℝ) * (calmness (under W n) + most (strength J W φ n)) *
          norm2 (strength J W φ n) = 15000000000000 * (1 / (L : ℝ) *
            (calmness (under W n) + most (strength J W φ n)) * norm2 (strength J W φ n)) := by
          ring
      _ ≤ 10 ^ 18 * (1 / (L : ℝ) * (calmness (under W n) + most (strength J W φ n)) *
            norm2 (strength J W φ n)) := mul_le_mul_of_nonneg_right (by norm_num) h1
      _ = _ := by ring
  · have hU : Calm (under W n) := calm_of_calmness hc
    have h1 : ∀ y ν, ‖slope (W n) (under W n) (φ n) y ν‖ ≤ 2 * most (strength J W φ n) := by
      intro y ν
      have k1 := norm_slope_le hk h hs1 hn hU y ν
      have k2 := pow_le_pow_left₀ (strength_nonneg J W φ n ν y)
        (le_most (strength J W φ n) ν y) 2
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (hu0 n))
      rw [mul_pow]
      have k3 := sq_nonneg (most (strength J W φ n))
      linarith
    have h2 := top_step_le hk (h.1.2 n hn) hc (W n) h1
    have h3 : 0 ≤ (L : ℝ) ^ 2 * top (under W n) * calmness (under W n) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (top_nonneg _)) (calmness_nonneg _)
    change top (W n) ≤ (L : ℝ) ^ 2 * top (under W n) * (1 + 10 ^ 18 * calmness (under W n)) +
      8 * most (strength J W φ n)
    linarith
  · have hU : Calm (under W n) := calm_of_calmness hc
    have h1 : ∑ y, ∑ ν, ‖slope (W n) (under W n) (φ n) y ν‖ ^ 2 ≤
        (2 * norm2 (strength J W φ n)) ^ 2 := by
      rw [mul_pow, sq_norm2, sum_comm]
      have k1 : ∀ (ν : Fin 4) (y : Site4D (side L Nc n)),
          ‖slope (W n) (under W n) (φ n) y ν‖ ^ 2 ≤ 2 ^ 2 * strength J W φ n ν y ^ 2 := by
        intro ν y
        have k2 := norm_slope_le hk h hs1 hn hU y ν
        have k3 := sq_nonneg (strength J W φ n ν y)
        linarith
      simp only [mul_sum]
      exact sum_le_sum fun ν _ ↦ sum_le_sum fun y _ ↦ k1 ν y
    have h2 := sqrt_act_step_le hk (h.1.2 n hn) hc (W n)
      (mul_nonneg (by norm_num) (hk0 n)) h1
    have h3 := hk0 n
    change √(coarse (W n)) ≤ √(act (under W n)) * (1 + 10 ^ 18 * calmness (under W n)) +
      10 ^ 18 * norm2 (strength J W φ n)
    linarith
  · subst hN
    have hc' : ∀ m < N + 1, Calm (under W (n + m)) := fun m hm ↦ calm_of_calmness (hc m hm)
    have h1 := top_le_of_layers hk h hs hc'
    have h2 : 0 ≤ ∑ m ∈ range (N + 1), (L : ℝ) ^ (2 * (m + 1)) *
        gain (n + (N + 1)) W φ (n + (m + 1)) :=
      sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (gain_nonneg _ W φ _)
    have h3 := hk0 n
    refine h1.trans ?_
    change _ ≤ 10 ^ 18 * (8 * √(total (n + (N + 1)) W φ) +
      norm2 (strength (n + (N + 1)) W φ n) + ∑ m ∈ range (N + 1), (L : ℝ) ^ (2 * (m + 1)) *
        gain (n + (N + 1)) W φ (n + (m + 1)))
    linarith

/-- **THE PLAQUETTES OF EVERY LEVEL OF A LEAST CHAIN.** Let the side of the steps be a power of two,
    at least two, and let `ε` be the square root of the value of a least chain of any depth over
    any coarse field on any torus, `10 ^ 80 ε ≤ 1`. Then every plaquette of the field `n` steps
    below the coarse one is at a distance at most `10 ^ 60 (1 + ε L) ε / L ^ (2 n)` from the unit.
    No number reads the depth. -/
theorem plaquettes_of_leastChain (hk : L = 2 ^ k) (h2 : 2 ≤ L) (h : LeastChain J V W φ)
    (hs : 10 ^ 80 * √(total J W φ) ≤ 1) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ J) (i j : Fin 4)
    (x : Site4D (side L Nc n)) : ‖face (W n) i j x‖ ≤
      10 ^ 60 * (1 + √(total J W φ) * L) * √(total J W φ) / (L : ℝ) ^ (2 * n) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h2
  set ε : ℝ := √(total J W φ) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have hlad := ladder_of_leastChain hk h (by
    rw [← hε]
    linarith)
  rw [← hε] at hlad
  have hmain := (hlad.plaquettes_le hL2 (by norm_num) (by positivity) (by linarith)
    (by linarith)).2 n h1 hn
  have h3 : (L : ℝ) ^ (2 * n) * ‖face (W n) i j x‖ ≤
      12000 * (10 ^ 18) ^ 3 * (8 * ε) * (1 + 8 * ε * L) :=
    (mul_le_mul_of_nonneg_left (face_le_top (W n) i j x) (by positivity)).trans hmain
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine h3.trans ?_
  have h4 : 0 ≤ ε * (ε * L) := by positivity
  linarith

end

end Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D
