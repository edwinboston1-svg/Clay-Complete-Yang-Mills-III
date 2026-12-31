/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D

/-!
# The least chain of framed block steps costs at most a number times the coarse action

Namespace `Aperanton.LeastChainsOfFramedStepsCostAtMostTheCoarseAction4D`.

## What it binds

The chains of framed block steps of the side `L` over a coarse field `V` of SU(2) and their
functional `total J W φ` (`PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D`): Wilson's action of
the finest field and the noises of all `J` steps. `coarse V` is Wilson's action of the coarse field,
the sum of the squared distances of its plaquettes from the unit.

## What it holds

1. THE LEAST CHAIN COSTS AT MOST A NUMBER TIMES THE COARSE ACTION (`exists_total_le`). There is one
   number `K` such that for every side `L = 2 ^ k ≥ 2`, every torus, every `V` with `K √(coarse V) ≤
   1` and EVERY DEPTH `J` there is a chain over `V` with

       total J W φ ≤ K² coarse V .

2. ALL LEVELS FROM THE COARSE ACTION ALONE (`plaquettes_over_small_action`). There is one number `C`
   such that for every `V` with `C √(coarse V) ≤ 1` and every depth `J` a least chain exists, and in
   every least chain each plaquette of the level `n`, `1 ≤ n ≤ J`, is within

       C (1 + √(coarse V) L) √(coarse V) / L ^ (2 n)

   of the unit.
3. THE FINEST PLAQUETTES AFTER `m` HALVINGS OF THE SPACING (`finest_plaquettes_after_halvings`):
   with `L = 2` every plaquette of the finest field is within `C √(coarse V) / 4 ^ m` of the unit,
   for every `m ≥ 1`.
4. ONE STEP UPWARD FROM THE PLAQUETTES NEAR ONE COARSE SITE (`norm_face_le_local`): if the
   plaquettes of a calm field near a coarse site are at most `s`, the plaquettes of its normalised
   average there are at most `L² s (1 + 10¹⁷ L² s)`.
5. A CHAIN OF AVERAGES over every field of small plaquettes (`exists_means`), with the plaquettes of
   all levels near one coarse site (`small_levels`) and the runs of all levels over one coarse link
   (`runs_levels`).

## From which hypotheses, and what supplies each

`L = 2 ^ k ≥ 2` and the smallness of the action of the coarse field, and nothing else: the least
value of the chain, in which the statement of `PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D`
is written, is bounded here.

## The names that this module holds

`spot`; `unroll`; `unit_unroll`; `spot_next`; `spot_val`; `up_up`; `run_add`;
`norm_mul_sub_mul_le_of_unit`; `norm_run_sub_run_le`; `place_spot`; `fld_spot`; `defect_fld_spot`;
`run_fld_spot`; `side_eq`; `act_le_of_hood`; `exists_filled`; `wide`; `wide_nonneg`; `sum_wide_le`;
`le_sum_all`; `hood_le_wide`; `up_mem`; `pt_mem`; `Within`; `Within.mono`; `Within.step`;
`Within.pay_le`; `Within.near_le`; `Within.strip_le`; `Within.load_le`; `Within.rim_le`;
`Within.flux_le`; `Within.patch_le`; `Within.patch2_le`; `norm_face_le_local`; `cube`;
`defect_le_cube`; `cube_le`; `cube_nonneg`; `cube_le_top`; `Mean`; `calm_of_top`; `norm_unitAvg`;
`exists_mean`; `Mean.step_top`; `carry`; `one_le_pow_mul_half`; `exists_means`; `Around`; `Small`;
`Small.mono`; `norm_unit_sub_le`; `Small.step`; `Small.reads_le`; `Mean.centre_le`; `Mean.link_le`;
`Mean.run_le`; `Mean.noises_eq`; `levelSize`; `levelSize_nonneg`; `pow_mul_levelSize`;
`pow_mul_levelSize_le`; `small_levels`; `runs_levels`; `norm_first_sub_le`; `noises_first_le`;
`small_filled`; `top_le_of_small`; `exists_total_le`; `plaquettes_over_small_action`;
`finest_plaquettes_after_halvings`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every side `L = 2 ^ k ≥ 2`, every number `J` of
steps, every coarse field of SU(2) whose action is below a number that depends on nothing. The
functional is that of the finest level at Wilson's action; no fluctuation of the fields enters.

## The proof

The trial chain is made from below. The coarse field is filled on the whole grid at the side `L ^ J`
at once (`exists_fine_field`): the runs of `L ^ J` links of the filled field `U` over the coarse
links are the coarse links, and its plaquettes in the cell of a coarse site are at most `c h / L ^
(2 J)`, where `h` is the size of the coarse plaquettes near this site. Every other level is the
normalised average of the level below, so the noises of all steps but the first vanish. Near a
coarse site the plaquettes grow by `L² (1 + 10¹⁷ L² s)` from one level to the next one, and the
product of these factors is at most two since the numbers `L² s` of the levels form a geometric
series. A link of the level `n` is within `10048 L² s` of the run of `L` links below it, so the runs
over a coarse link change from level to level by a geometric series too, and the first average is
within `30144 c h` of the coarse link. The square of this distance bounds the noise of the first
step, and the sum over the coarse links is a number times the action of the coarse field.

## The constants at the values the hypotheses force

`K = 10²⁶ c` with the constant `c` of the filling. AGAINST THE QUANTITY IT STANDS BESIDE: the action
of the trial chain is of the order of `coarse V` itself, the action of the filled field and one
noise for each coarse link, both of the second order in the coarse plaquettes near. No number
depends on `J`, `L` or the torus, and no attempt at the best values is made.

## The row

`exists_value_le` (`FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D`) bounds the least value of
one step. Bounded step by step, the constants of `J` steps would multiply; the filling at the full
side and the averages above it have one constant for all depths.

## The controls

`V` constant one: the filled field and all averages are one, and both sides of the first statement
are zero. The forged claim puts `5 ^ m` in the place of `4 ^ m`: the finest action, a sum over a
number times `16 ^ m` plaquettes, would go to zero with `m`, while over a coarse field with a
plaquette off the unit the finest action of the least chains stays above a positive number. It is
refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
factor `4 ^ (-m)` of the finest plaquettes of the classical field of a chain, uniformly in the
coarse fields of small action and in the depth, for the second hypothesis of the end theorem of
SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.LeastChainsOfFramedStepsCostAtMostTheCoarseAction4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne up up_self up_ne up_zero UnitField defect defect_nonneg run run_zero
    run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D
  (coarse coarse_nonneg hood hood_nonneg sum_hood_le exists_fine_field sum_le_sum_cells)
open Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D (side)

local notation "G" => SU2Group

/-! ## Section 1. The sites of a torus by integer positions -/

/-- The site of a torus at an integer position. -/
def spot (N : Fin 4 → ℕ) (p : Fin 4 → ℤ) : Site4D N := fun i ↦ ((p i : ℤ) : ZMod (N i))

/-- A field of a torus as a field on the whole lattice. -/
def unroll {N : Fin 4 → ℕ} (U : Link4D N → G) : Field4 := fun x μ ↦ u U μ (spot N x)

theorem unit_unroll {N : Fin 4 → ℕ} (U : Link4D N → G) : UnitField (unroll U) :=
  fun _ _ ↦ quat_unit _

theorem spot_next (N : Fin 4 → ℕ) (p : Fin 4 → ℤ) (μ : Fin 4) :
    spot N (next p μ) = spot N p + unitStep μ := by
  funext i
  by_cases h : i = μ
  · rw [h]
    change ((next p μ μ : ℤ) : ZMod (N μ)) = ((p μ : ℤ) : ZMod (N μ)) + (unitStep μ : Site4D N) μ
    rw [next_self, unitStep, Pi.single_eq_same, Int.cast_add, Int.cast_one]
  · change ((next p μ i : ℤ) : ZMod (N i)) = ((p i : ℤ) : ZMod (N i)) + (unitStep μ : Site4D N) i
    rw [next_ne _ h, unitStep, Pi.single_eq_of_ne h, add_zero]

/-- Every site stands at an integer position. -/
theorem spot_val {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (x : Site4D N) :
    spot N (fun i ↦ ((x i).val : ℤ)) = x := by
  funext i
  change ((((x i).val : ℕ) : ℤ) : ZMod (N i)) = x i
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem up_up (x : Fin 4 → ℤ) (μ : Fin 4) (m n : ℕ) : up (up x μ m) μ n = up x μ (m + n) := by
  funext i
  by_cases h : i = μ
  · rw [h, up_self, up_self, up_self, Nat.cast_add, add_assoc]
  · rw [up_ne _ _ h, up_ne _ _ h, up_ne _ _ h]

/-- A run goes on where the first part of it ends. -/
theorem run_add (b : Field4) (x : Fin 4 → ℤ) (ν : Fin 4) (m n : ℕ) :
    run b x ν (m + n) = run b x ν m * run b (up x ν m) ν n := by
  induction n with
  | zero => rw [add_zero, run_zero, mul_one]
  | succ n ih => rw [← add_assoc, run_succ, run_succ, ih, up_up, mul_assoc]

theorem norm_mul_sub_mul_le_of_unit {p q p' q' : ℍ} (hq : ‖q‖ = 1) (hp' : ‖p'‖ = 1) :
    ‖p * q - p' * q'‖ ≤ ‖p - p'‖ + ‖q - q'‖ := by
  have e : p * q - p' * q' = (p - p') * q + p' * (q - q') := by
    rw [sub_mul, mul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, hq, hp', mul_one, one_mul]

/-- **A RUN AGAINST A RUN OF `L` TIMES AS MANY LINKS.** If each link of a line is within `d` of the
    run of `L` links that stands under it, the run of `m` links is within `m d` of the run under
    it. -/
theorem norm_run_sub_run_le {b b' : Field4} (hb : UnitField b) (hb' : UnitField b') (L : ℕ)
    (x : Fin 4 → ℤ) (ν : Fin 4) {d : ℝ} (m : ℕ) (h : ∀ j < m,
      ‖b (up x ν j) ν - run b' (fun i ↦ (L : ℤ) * up x ν j i) ν L‖ ≤ d) :
    ‖run b x ν m - run b' (fun i ↦ (L : ℤ) * x i) ν (L * m)‖ ≤ m * d := by
  induction m with
  | zero => rw [Nat.mul_zero, run_zero, run_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ m ih =>
    have e : up (fun i ↦ (L : ℤ) * x i) ν (L * m) = fun i ↦ (L : ℤ) * up x ν m i := by
      funext i
      by_cases hi : i = ν
      · rw [hi, up_self, up_self, Nat.cast_mul, mul_add]
      · rw [up_ne _ _ hi, up_ne _ _ hi]
    have h1 := ih fun j hj ↦ h j (by omega)
    have h2 := h m (by omega)
    have h3 := norm_mul_sub_mul_le_of_unit (p := run b x ν m)
      (q' := run b' (fun i ↦ (L : ℤ) * up x ν m i) ν L) (hb (up x ν m) ν)
      (norm_run hb' (fun i ↦ (L : ℤ) * x i) ν (L * m))
    rw [run_succ, Nat.mul_succ, run_add, e, Nat.cast_succ, add_mul, one_mul]
    exact h3.trans (add_le_add h1 h2)

variable {L : ℕ} {Nc : Fin 4 → ℕ}

/-- **THE PLACES OF THE CUBE** round a coarse site by integer positions. -/
theorem place_spot [∀ i, NeZero (Nc i)] (p v : Fin 4 → ℤ) :
    place (L := L) (spot Nc p) v = spot (fine L Nc) fun i ↦ L * p i + v i - L := by
  funext i
  change ((((L * ((p i : ℤ) : ZMod (Nc i)).val : ℕ) : ℤ) + v i - L : ℤ) : ZMod (L * Nc i)) =
    ((L * p i + v i - L : ℤ) : ZMod (L * Nc i))
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨p i / (Nc i : ℤ), ?_⟩
  have h1 : ((((p i : ℤ) : ZMod (Nc i)).val : ℕ) : ℤ) = p i % (Nc i : ℤ) := ZMod.val_intCast (p i)
  have h2 := Int.emod_def (p i) (Nc i : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
  ring

theorem fld_spot [∀ i, NeZero (Nc i)] (U : Link4D (fine L Nc) → G) (p v : Fin 4 → ℤ)
    (μ : Fin 4) : fld U (spot Nc p) v μ = unroll U (fun i ↦ L * p i + v i - L) μ := by
  change u U μ (place (spot Nc p) v) = u U μ (spot (fine L Nc) fun i ↦ L * p i + v i - L)
  rw [place_spot]

theorem defect_fld_spot [∀ i, NeZero (Nc i)] (U : Link4D (fine L Nc) → G) (p v : Fin 4 → ℤ)
    (i k : Fin 4) : defect (fld U (spot Nc p)) v i k =
      ‖face U i k (spot (fine L Nc) fun l ↦ L * p l + v l - L)‖ := by
  rw [defect_fld, place_spot]

/-- The run along the centre line of a cube is a run from the site `L p`. -/
theorem run_fld_spot [∀ i, NeZero (Nc i)] (U : Link4D (fine L Nc) → G) (p : Fin 4 → ℤ)
    (ν : Fin 4) (n : ℕ) : run (fld U (spot Nc p)) (fun _ ↦ (L : ℤ)) ν n =
      run (unroll U) (fun i ↦ L * p i) ν n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (fun i ↦ L * p i + up (fun _ ↦ (L : ℤ)) ν n i - L) = up (fun i ↦ L * p i) ν n := by
      funext i
      by_cases h : i = ν
      · rw [h, up_self, up_self]
        ring
      · rw [up_ne _ _ h, up_ne _ _ h]
        ring
    rw [run_succ, run_succ, ih, fld_spot, e]

/-- The sides of the torus `n` steps below the coarse one. -/
theorem side_eq (n : ℕ) : side L Nc n = fine (L ^ n) Nc := by
  induction n with
  | zero =>
    funext i
    change Nc i = L ^ 0 * Nc i
    rw [pow_zero, one_mul]
  | succ n ih =>
    funext i
    change L * side L Nc n i = L ^ (n + 1) * Nc i
    rw [ih, pow_succ]
    change L * (L ^ n * Nc i) = L ^ n * L * Nc i
    ring

/-! ## Section 2. The filled field of any side -/

section Filled

variable [∀ i, NeZero (Nc i)]

/-- The action of a field over `V` whose plaquettes are as small as those of the filled field. -/
theorem act_le_of_hood [NeZero L] {c : ℝ} (V : Link4D Nc → G) {U : Link4D (fine L Nc) → G}
    (hdef : ∀ (y : Site4D Nc) (v : Fin 4 → ℤ), (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k,
      defect (fld U y) v i k ≤ c * √(hood V y) / (L : ℝ) ^ 2) :
    act U ≤ 24576 * (c ^ 2 * coarse V) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hh0 : ∀ y, 0 ≤ hood V y := hood_nonneg V
  have h1 : act U = ∑ x, ∑ p : Plane, ‖face U p.val.1 p.val.2 x‖ ^ 2 := by
    rw [sum_comm]
    exact (sum_faces U).symm
  have h2 : ∀ (y : Site4D Nc) (w : Fin 4 → Fin L), ∑ p : Plane,
      ‖face U p.val.1 p.val.2 (place y fun i ↦ ((w i).val : ℤ) + L)‖ ^ 2 ≤
        6 * (c ^ 2 * hood V y / (L : ℝ) ^ 4) := by
    intro y w
    have h3 : ∀ p : Plane,
        ‖face U p.val.1 p.val.2 (place y fun i ↦ ((w i).val : ℤ) + L)‖ ^ 2 ≤
          c ^ 2 * hood V y / (L : ℝ) ^ 4 := by
      intro p
      rw [← defect_fld]
      refine (pow_le_pow_left₀ (defect_nonneg _ _ _ _) (hdef y _ (fun i ↦ ?_) _ _) 2).trans
        (le_of_eq ?_)
      · have := (w i).isLt
        change 0 ≤ ((w i).val : ℤ) + L ∧ ((w i).val : ℤ) + L < 3 * L
        omega
      · have e4 : ((L : ℝ) ^ 2) ^ 2 = (L : ℝ) ^ 4 := by ring
        rw [div_pow, mul_pow, Real.sq_sqrt (hh0 y), e4]
    refine (sum_le_sum fun p _ ↦ h3 p).trans (le_of_eq ?_)
    have h4 : Fintype.card Plane = 6 := by decide
    rw [sum_const, card_univ, h4, nsmul_eq_mul]
    norm_num
  rw [h1]
  refine (sum_le_sum_cells (F := fun x ↦ ∑ p : Plane, ‖face U p.val.1 p.val.2 x‖ ^ 2)
    fun x ↦ sum_nonneg fun p _ ↦ sq_nonneg _).trans ?_
  calc ∑ y : Site4D Nc, ∑ w : Fin 4 → Fin L, ∑ p : Plane,
        ‖face U p.val.1 p.val.2 (place y fun i ↦ ((w i).val : ℤ) + L)‖ ^ 2 ≤
        ∑ y : Site4D Nc, ∑ _w : Fin 4 → Fin L, 6 * (c ^ 2 * hood V y / (L : ℝ) ^ 4) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun w _ ↦ h2 y w
    _ = ∑ y : Site4D Nc, 6 * c ^ 2 * hood V y := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        calc (L : ℝ) ^ 4 * (6 * (c ^ 2 * hood V y / (L : ℝ) ^ 4)) =
              6 * c ^ 2 * hood V y * ((L : ℝ) ^ 4 / (L : ℝ) ^ 4) := by ring
          _ = 6 * c ^ 2 * hood V y := by rw [div_self (pow_ne_zero 4 hL'.ne'), mul_one]
    _ = 6 * c ^ 2 * ∑ y, hood V y := by rw [mul_sum]
    _ ≤ 6 * c ^ 2 * (4096 * coarse V) :=
        mul_le_mul_of_nonneg_left (sum_hood_le V) (by positivity)
    _ = 24576 * (c ^ 2 * coarse V) := by ring

/-- **THE FILLED FIELD OF ANY SIDE** `M`, by integer positions, on any torus whose sides are `M`
    times those of the coarse one: its runs over the coarse links are the coarse links, its
    plaquettes in a cell are at most `c / M²` times the coarse ones near the cell, and its action is
    at most `24576 c²` times the coarse action. -/
theorem exists_filled : ∃ c : ℝ, 1 ≤ c ∧ ∀ (M : ℕ) [NeZero M] (Nc N : Fin 4 → ℕ)
    [∀ i, NeZero (Nc i)] [∀ i, NeZero (N i)] (V : Link4D Nc → G), N = fine M Nc →
      ∃ U : Link4D N → G,
        (∀ (p : Fin 4 → ℤ) (ν : Fin 4),
          run (unroll U) (fun i ↦ M * p i) ν M = quat (V (spot Nc p, ν))) ∧
        (∀ p v : Fin 4 → ℤ, (∀ i, 0 ≤ v i ∧ v i < M) → ∀ i k,
          ‖face U i k (spot N fun l ↦ M * p l + v l)‖ ≤
            c * √(hood V (spot Nc p)) / (M : ℝ) ^ 2) ∧
        coarse U ≤ 24576 * (c ^ 2 * coarse V) := by
  obtain ⟨c, hc1, hc⟩ := exists_fine_field
  refine ⟨c, hc1, ?_⟩
  intro M _ Nc N _ _ V hN
  subst hN
  obtain ⟨U, hrun, hdef⟩ := hc M Nc V
  refine ⟨U, fun p ν ↦ ?_, fun p v hv i k ↦ ?_, act_le_of_hood V hdef⟩
  · rw [← run_fld_spot (L := M) (Nc := Nc) U p ν M]
    exact hrun _ ν
  · have h1 := hdef (spot Nc p) (fun l ↦ v l + M) (fun l ↦ by
      have := hv l
      change 0 ≤ v l + M ∧ v l + M < 3 * M
      omega) i k
    have e : (fun l ↦ M * p l + (v l + M) - M) = fun l ↦ M * p l + v l := by
      funext l
      ring
    rw [defect_fld_spot, e] at h1
    exact h1

/-! ## Section 3. The coarse plaquettes in a wider neighbourhood -/

/-- The coarse plaquettes within thirty-one steps of a coarse site. -/
def wide (V : Link4D Nc → G) (y : Site4D Nc) : ℝ :=
  ∑ a : Fin 4 → Fin 64, hood V (y + spot Nc fun i ↦ ((a i).val : ℤ) - 32)

omit [∀ i, NeZero (Nc i)] in
theorem wide_nonneg (V : Link4D Nc → G) (y : Site4D Nc) : 0 ≤ wide V y :=
  sum_nonneg fun _ _ ↦ hood_nonneg V _

theorem sum_wide_le (V : Link4D Nc → G) : ∑ y, wide V y ≤ 68719476736 * coarse V := by
  have h1 : ∀ t : Site4D Nc, ∑ y : Site4D Nc, hood V (y + t) = ∑ y, hood V y :=
    fun t ↦ Equiv.sum_comp (Equiv.addRight t) (hood V)
  have h2 : ∑ y, wide V y = 16777216 * ∑ y, hood V y := by
    have h4 : ∀ a ∈ (univ : Finset (Fin 4 → Fin 64)), ∑ y : Site4D Nc,
        hood V (y + spot Nc fun i ↦ ((a i).val : ℤ) - 32) = ∑ y, hood V y := fun a _ ↦ h1 _
    unfold wide
    rw [sum_comm, sum_congr rfl h4, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h3 := sum_hood_le V
  rw [h2]
  linarith

theorem le_sum_all {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) (a : ι) :
    f a ≤ ∑ i, f i := single_le_sum (fun i _ ↦ h i) (mem_univ a)

omit [∀ i, NeZero (Nc i)] in
theorem hood_le_wide (V : Link4D Nc → G) {p q : Fin 4 → ℤ}
    (h : ∀ i, -31 ≤ q i - p i ∧ q i - p i ≤ 31) : hood V (spot Nc q) ≤ wide V (spot Nc p) := by
  have h1 : ∀ i, (q i - p i + 32).toNat < 64 := fun i ↦ by
    have := h i
    omega
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → Fin 64, ∀ i, ((a i).val : ℤ) - 32 = q i - p i := by
    refine ⟨fun i ↦ ⟨(q i - p i + 32).toNat, h1 i⟩, fun i ↦ ?_⟩
    have := h i
    change (((q i - p i + 32).toNat : ℕ) : ℤ) - 32 = q i - p i
    omega
  have e : spot Nc p + (spot Nc fun i ↦ ((a i).val : ℤ) - 32) = spot Nc q := by
    funext i
    change ((p i : ℤ) : ZMod (Nc i)) + ((((a i).val : ℤ) - 32 : ℤ) : ZMod (Nc i)) =
      ((q i : ℤ) : ZMod (Nc i))
    rw [ha, Int.cast_sub]
    ring
  have h3 := le_sum_all
    (f := fun a : Fin 4 → Fin 64 ↦ hood V (spot Nc p + spot Nc fun i ↦ ((a i).val : ℤ) - 32))
    (fun _ ↦ hood_nonneg V _) a
  refine le_trans (le_of_eq ?_) h3
  exact congrArg (hood V) e.symm

end Filled

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (up up_self up_ne UnitField defect defect_nonneg run norm_run)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D (noise_at_filled)
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
  (top top_nonneg top_le flux flux_nonneg patch patch2 rim unitAvg norm_face_le defect_le_top
    calm_of_calmness)
open Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D (side Fields Frames under)

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt

/-! ## Section 4. One step upward, from the plaquettes near one coarse site -/

theorem up_mem {v : Fin 4 → ℤ} {a b : ℤ} (hv : ∀ l, a ≤ v l ∧ v l ≤ b) (ν : Fin 4) (n : ℕ)
    (l : Fin 4) : a ≤ up v ν n l ∧ up v ν n l ≤ b + n := by
  have h1 := hv l
  by_cases hl : l = ν
  · rw [hl] at h1 ⊢
    rw [up_self]
    omega
  · rw [up_ne _ _ hl]
    omega

variable {L : ℕ} {Nc : Fin 4 → ℕ}
local notation "Ω" => (Link4D (fine L Nc) → G)

theorem pt_mem (z : Bx (2 * L)) (l : Fin 4) : 0 ≤ pt z l ∧ pt z l ≤ 2 * (L : ℤ) := by
  have := (z l).isLt
  change 0 ≤ ((z l).val : ℤ) ∧ ((z l).val : ℤ) ≤ 2 * (L : ℤ)
  omega

/-- The plaquettes of the fine field round the coarse site `y` are at most `s` at all places whose
    coordinates in the cube lie from `a` to `b`. -/
def Within (U : Ω) (y : Site4D Nc) (a b : ℤ) (s : ℝ) : Prop :=
  ∀ v : Fin 4 → ℤ, (∀ l, a ≤ v l ∧ v l ≤ b) → ∀ i k, defect (fld U y) v i k ≤ s

theorem Within.mono {U : Ω} {y : Site4D Nc} {a b a' b' : ℤ} {s : ℝ} (h : Within U y a b s)
    (ha : a ≤ a') (hb : b' ≤ b) : Within U y a' b' s :=
  fun v hv i k ↦ h v (fun l ↦ ⟨ha.trans (hv l).1, (hv l).2.trans hb⟩) i k

/-- Round the neighbour of a coarse site the coordinates are smaller by `L`. -/
theorem Within.step [∀ i, NeZero (Nc i)] {U : Ω} {y : Site4D Nc} {a b : ℤ} {s : ℝ}
    (h : Within U y a (b + L) s) (ν : Fin 4) : Within U (y + unitStep ν) a b s := by
  intro v hv i k
  rw [defect_fld, place_step, ← defect_fld]
  exact h (up v ν L) (up_mem hv ν L) i k

theorem Within.pay_le {U : Ω} {y : Site4D Nc} {a b : ℤ} {s : ℝ} (h : Within U y a b s)
    {v : Fin 4 → ℤ} (hv : ∀ l, a ≤ v l ∧ v l ≤ b) : pay (fld U y) v ≤ 16 * s ^ 2 := by
  calc pay (fld U y) v ≤ ∑ _k : Fin 4, ∑ _μ : Fin 4, s ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (defect_nonneg _ _ _ _) (h v hv i j) 2
    _ = 16 * s ^ 2 := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

theorem Within.near_le {U : Ω} {y : Site4D Nc} {s : ℝ}
    (h : Within U y (-(2 * (L : ℤ))) (2 * (L : ℤ)) s) :
    near U y ≤ 4096 * ((L : ℝ) ^ 2 * s) ^ 2 := by
  have h1 : ∀ w : Bx (2 * (2 * L)), pay (fld U y) (qt w) ≤ 16 * s ^ 2 := by
    intro w
    refine h.pay_le fun l ↦ ?_
    have := (w l).isLt
    change -(2 * (L : ℤ)) ≤ ((w l).val : ℤ) - ((2 * L : ℕ) : ℤ) ∧
      ((w l).val : ℤ) - ((2 * L : ℕ) : ℤ) ≤ 2 * (L : ℤ)
    omega
  calc near U y ≤ ∑ _w : Bx (2 * (2 * L)), 16 * s ^ 2 := sum_le_sum fun w _ ↦ h1 w
    _ = 4096 * ((L : ℝ) ^ 2 * s) ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_box]
        push_cast
        ring

theorem Within.strip_le {U : Ω} {y : Site4D Nc} {s : ℝ} (h : Within U y 0 (3 * (L : ℤ)) s)
    (ν : Fin 4) : strip U y ν ≤ 256 * L * ((L : ℝ) ^ 2 * s) ^ 2 := by
  have h1 : ∀ (z : Bx (2 * L)), ∀ t ∈ range L, pay (fld U y) (up (pt z) ν t) ≤ 16 * s ^ 2 := by
    intro z t ht
    refine h.pay_le fun l ↦ ?_
    have h2 := up_mem (pt_mem z) ν t l
    have h3 := mem_range.mp ht
    omega
  calc strip U y ν ≤ ∑ _z : Bx (2 * L), ∑ _t ∈ range L, 16 * s ^ 2 :=
        sum_le_sum fun z _ ↦ sum_le_sum fun t ht ↦ h1 z t ht
    _ = 256 * L * ((L : ℝ) ^ 2 * s) ^ 2 := by
        rw [sum_const, sum_const, card_univ, card_range, nsmul_eq_mul, nsmul_eq_mul, card_box]
        push_cast
        ring

variable [∀ i, NeZero (Nc i)] [NeZero L]

/-- What is near a coarse link, by the plaquettes near one of its ends. -/
theorem Within.load_le {U : Ω} {y : Site4D Nc} {s : ℝ}
    (h : Within U y (-(2 * (L : ℤ))) (3 * (L : ℤ)) s) (ν : Fin 4) :
    load U y ν ≤ 5600000 * ((L : ℝ) ^ 2 * s) ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : near U y ≤ 4096 * ((L : ℝ) ^ 2 * s) ^ 2 :=
    Within.near_le (h.mono le_rfl (by omega))
  have h2' : Within U y (-(2 * (L : ℤ))) (2 * (L : ℤ) + L) s := h.mono le_rfl (by omega)
  have h2 : near U (y + unitStep ν) ≤ 4096 * ((L : ℝ) ^ 2 * s) ^ 2 := (h2'.step ν).near_le
  have h3' : Within U y 0 (3 * (L : ℤ)) s := h.mono (by omega) le_rfl
  have h3 := h3'.strip_le ν
  have h4 : 18 / (L : ℝ) * strip U y ν ≤ 4608 * ((L : ℝ) ^ 2 * s) ^ 2 := by
    calc 18 / (L : ℝ) * strip U y ν ≤ 18 / L * (256 * L * ((L : ℝ) ^ 2 * s) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4608 * ((L : ℝ) ^ 2 * s) ^ 2 * (1 / L * L) := by ring
      _ = _ := by rw [one_div_mul_cancel hL.ne', mul_one]
  have h5 := sq_nonneg ((L : ℝ) ^ 2 * s)
  unfold load
  linarith

theorem Within.rim_le {U : Ω} {y : Site4D Nc} {s : ℝ}
    (h : Within U y (-(2 * (L : ℤ))) (4 * (L : ℤ)) s) (i j : Fin 4) :
    rim U y i j ≤ 22400000 * ((L : ℝ) ^ 2 * s) ^ 2 := by
  have h0 : Within U y (-(2 * (L : ℤ))) (3 * (L : ℤ)) s := h.mono le_rfl (by omega)
  have h' : Within U y (-(2 * (L : ℤ))) (3 * (L : ℤ) + L) s := h.mono le_rfl (by omega)
  have h1 := h0.load_le i
  have h2 := (h'.step i).load_le j
  have h3 := h0.load_le j
  have h4 := (h'.step j).load_le i
  unfold rim
  linarith

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem Within.flux_le {U : Ω} {y : Site4D Nc} {s : ℝ} (h : Within U y 0 (4 * (L : ℤ)) s)
    (i j : Fin 4) (z : Bx (2 * L)) : flux U y i j z ≤ (L : ℝ) ^ 2 * s := by
  have h1 : ∀ t ∈ range L, ∀ r ∈ range L,
      defect (fld U y) (up (up (pt z) j t) i r) i j ≤ s := by
    intro t ht r hr
    refine h _ (fun l ↦ ?_) i j
    have h2 := up_mem (up_mem (pt_mem z) j t) i r l
    have h3 := mem_range.mp ht
    have h4 := mem_range.mp hr
    omega
  calc flux U y i j z ≤ ∑ _t ∈ range L, ∑ _r ∈ range L, s :=
        sum_le_sum fun t ht ↦ sum_le_sum fun r hr ↦ h1 t ht r hr
    _ = (L : ℝ) ^ 2 * s := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

omit [∀ i, NeZero (Nc i)] in
theorem Within.patch_le {U : Ω} {y : Site4D Nc} {s : ℝ} (h : Within U y 0 (4 * (L : ℤ)) s)
    (i j : Fin 4) : patch U y i j ≤ (L : ℝ) ^ 2 * s := by
  calc patch U y i j ≤ ∑ z : Bx (2 * L), wt L z * ((L : ℝ) ^ 2 * s) :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (h.flux_le i j z) (wt_nonneg z)
    _ = (L : ℝ) ^ 2 * s := by rw [← sum_mul, sum_wt (NeZero.pos L), one_mul]

omit [∀ i, NeZero (Nc i)] in
theorem Within.patch2_le {U : Ω} {y : Site4D Nc} {s : ℝ} (h : Within U y 0 (4 * (L : ℤ)) s)
    (i j : Fin 4) : patch2 U y i j ≤ ((L : ℝ) ^ 2 * s) ^ 2 := by
  calc patch2 U y i j ≤ ∑ z : Bx (2 * L), wt L z * ((L : ℝ) ^ 2 * s) ^ 2 :=
        sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (flux_nonneg U y i j z) (h.flux_le i j z) 2) (wt_nonneg z)
    _ = ((L : ℝ) ^ 2 * s) ^ 2 := by rw [← sum_mul, sum_wt (NeZero.pos L), one_mul]

/-- **ONE STEP UPWARD, NEAR ONE COARSE SITE.** If a coarse field is the normalised average of a calm
    field and the plaquettes of this field near the coarse site `y` are at most `s`, the plaquettes
    of the coarse field at `y` are at most `L² s (1 + 10^17 L² s)`. -/
theorem norm_face_le_local {k : ℕ} (hk : L = 2 ^ k) {U : Ω} (hU : Calm U)
    {φ : Site4D Nc → Bx (2 * L) → ℍ} (hF : Framed U φ) {W : Link4D Nc → G}
    (hW : ∀ y ν, quat (W (y, ν)) = unitAvg U φ y ν) {y : Site4D Nc} {s : ℝ} (hs0 : 0 ≤ s)
    (h1 : (L : ℝ) ^ 2 * s ≤ 1 / 1000000000)
    (h : Within U y (-(2 * (L : ℤ))) (4 * (L : ℤ)) s) (i j : Fin 4) :
    ‖face W i j y‖ ≤
      (L : ℝ) ^ 2 * s * (1 + 100000000000000000 * ((L : ℝ) ^ 2 * s)) := by
  have h' : Within U y 0 (4 * (L : ℤ)) s := h.mono (by omega) le_rfl
  have k1 := h.rim_le i j
  have k2 := h'.patch_le i j
  have k3 := h'.patch2_le i j
  have hκ0 : 0 ≤ (L : ℝ) ^ 2 * s := mul_nonneg (sq_nonneg _) hs0
  generalize (L : ℝ) ^ 2 * s = κ at h1 k1 k2 k3 hκ0 ⊢
  have k4 : κ ^ 2 ≤ 1 / 1000000000 * κ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h1 hκ0
  have hz : ∀ y ν, slope W U φ y ν = 0 := fun y ν ↦ by
    change ‖avg U φ y ν‖⁻¹ • avg U φ y ν - quat (W (y, ν)) = 0
    rw [hW]
    exact sub_self _
  have k5 := norm_face_le hk hU hF W i j y (by linarith)
  rw [hz, hz, hz, hz, norm_zero] at k5
  have k6 := sq_nonneg κ
  linarith

/-! ## Section 5. A field and its average, read near the centre lines -/

/-- The largest plaquette of the fine field on the places that the average at a coarse site
    reads. -/
def cube (U : Ω) (y : Site4D Nc) : ℝ :=
  ⨆ q : (Fin 4 → Fin (3 * L)) × Fin 4 × Fin 4,
    defect (fld U y) (fun l ↦ ((q.1 l).val : ℤ)) q.2.1 q.2.2

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem defect_le_cube (U : Ω) (y : Site4D Nc) {v : Fin 4 → ℤ}
    (hv : ∀ i, 0 ≤ v i ∧ v i < 3 * L) (i k : Fin 4) : defect (fld U y) v i k ≤ cube U y := by
  have h1 : ∀ l, (v l).toNat < 3 * L := fun l ↦ by
    have := hv l
    omega
  have e : (fun l ↦ (((⟨(v l).toNat, h1 l⟩ : Fin (3 * L)).val : ℕ) : ℤ)) = v :=
    funext fun l ↦ Int.toNat_of_nonneg (hv l).1
  have h2 := le_ciSup (f := fun q : (Fin 4 → Fin (3 * L)) × Fin 4 × Fin 4 ↦
    defect (fld U y) (fun l ↦ ((q.1 l).val : ℤ)) q.2.1 q.2.2) (Set.finite_range _).bddAbove
      (fun l ↦ ⟨(v l).toNat, h1 l⟩, i, k)
  refine le_trans (le_of_eq ?_) h2
  exact congrArg (fun w ↦ defect (fld U y) w i k) e.symm

omit [∀ i, NeZero (Nc i)] in
theorem cube_le {U : Ω} {y : Site4D Nc} {s : ℝ} (h : ∀ v : Fin 4 → ℤ,
    (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k, defect (fld U y) v i k ≤ s) : cube U y ≤ s := by
  have hL : 0 < 3 * L := Nat.mul_pos (by norm_num) (NeZero.pos L)
  have : Nonempty ((Fin 4 → Fin (3 * L)) × Fin 4 × Fin 4) := ⟨(fun _ ↦ ⟨0, hL⟩, 0, 0)⟩
  refine ciSup_le fun q ↦ h _ (fun i ↦ ?_) _ _
  have := (q.1 i).isLt
  change 0 ≤ ((q.1 i).val : ℤ) ∧ ((q.1 i).val : ℤ) < 3 * L
  omega

omit [∀ i, NeZero (Nc i)] in
theorem cube_nonneg (U : Ω) (y : Site4D Nc) : 0 ≤ cube U y := by
  have hL := NeZero.pos L
  refine (defect_nonneg (fld U y) (fun _ ↦ 0) 0 0).trans
    (defect_le_cube U y (fun i ↦ ?_) 0 0)
  omega

theorem cube_le_top (U : Ω) (y : Site4D Nc) : cube U y ≤ top U :=
  cube_le fun v _ i k ↦ defect_le_top y v i k

/-- **A FIELD AND ITS AVERAGE** in frames that are near the unit on the centre lines: the coarse
    field is the normalised average, and the averages are near the runs along the centre lines. -/
structure Mean (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (W : Link4D Nc → G) : Prop where
  framed : Framed U φ
  unit : ∀ y ν, quat (W (y, ν)) = unitAvg U φ y ν
  centre : ∀ y ν, ‖avg U φ y ν - run (fld U y) (fun _ ↦ (L : ℤ)) ν L‖ ≤
    2512 * ((L : ℝ) ^ 2 * cube U y + (L : ℝ) ^ 2 * cube U (y + unitStep ν))

theorem calm_of_top {U : Ω} (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) : Calm U :=
  calm_of_calmness (le_trans (min_le_left ((L : ℝ) ^ 2 * top U) √(act U)) hc)

theorem norm_unitAvg {k : ℕ} (hk : L = 2 ^ k) {U : Ω} (hU : Calm U)
    {φ : Site4D Nc → Bx (2 * L) → ℍ} (hF : Framed U φ) (y : Site4D Nc) (ν : Fin 4) :
    ‖unitAvg U φ y ν‖ = 1 := by
  have h1 : 0 < ‖avg U φ y ν‖ := by
    have := half_le_avg hk hU hF y ν
    linarith
  rw [unitAvg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']

/-- **EVERY FIELD OF SMALL PLAQUETTES HAS SUCH AN AVERAGE.** -/
theorem exists_mean {k : ℕ} (hk : L = 2 ^ k) (U : Ω)
    (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) :
    ∃ (φ : Site4D Nc → Bx (2 * L) → ℍ) (W : Link4D Nc → G), Mean U φ W := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hU : Calm U := calm_of_top hc
  choose V hV using fun ℓ : Link4D Nc ↦
    exists_quat (norm_run (unit_fld U ℓ.1) (fun _ ↦ (L : ℤ)) ℓ.2 L)
  have h1 : ∀ y, (L : ℝ) ^ 2 * cube U y ≤ 1 / 100000 := fun y ↦
    ((mul_le_mul_of_nonneg_left (cube_le_top U y) (sq_nonneg _)).trans hc).trans (by norm_num)
  have h2 : ∀ (y : Site4D Nc) (v : Fin 4 → ℤ), (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k,
      defect (fld U y) v i k ≤ (L : ℝ) ^ 2 * cube U y / (L : ℝ) ^ 2 := by
    intro y v hv i k
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hL'.ne')]
    exact defect_le_cube U y hv i k
  obtain ⟨φ, hF, hφ⟩ := noise_at_filled hk hU (V := V) (fun y ν ↦ (hV (y, ν)).symm)
    (h := fun y ↦ (L : ℝ) ^ 2 * cube U y)
    (fun y ↦ mul_nonneg (sq_nonneg _) (cube_nonneg U y)) h1 h2
  choose W hW using fun ℓ : Link4D Nc ↦ exists_quat (norm_unitAvg hk hU hF ℓ.1 ℓ.2)
  refine ⟨φ, W, hF, fun y ν ↦ hW (y, ν), fun y ν ↦ ?_⟩
  have h3 := hφ y ν
  rw [hV (y, ν)] at h3
  exact h3

/-- The largest plaquette of the average. -/
theorem Mean.step_top {k : ℕ} (hk : L = 2 ^ k) {U : Ω} {φ : Site4D Nc → Bx (2 * L) → ℍ}
    {W : Link4D Nc → G} (h : Mean U φ W) (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) :
    top W ≤ (L : ℝ) ^ 2 * top U * (1 + 100000000000000000 * ((L : ℝ) ^ 2 * top U)) :=
  top_le fun i j y ↦ norm_face_le_local hk (calm_of_top hc) h.framed h.unit (top_nonneg U) hc
    (fun v _ i k ↦ defect_le_top y v i k) i j

/-- What a level costs the level above it: the growth of one step is paid by half of `b x`. -/
theorem carry {P κ x b : ℝ} (hP : 1 ≤ P) (hPx : 1 ≤ P * x) (hκ0 : 0 ≤ κ) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1 / 100000000000000000000)
    (h : P * κ ≤ b * (1 + x * (1 / 2))) : κ ≤ 1 / 1000000000 ∧
      P * (κ * (1 + 100000000000000000 * κ)) ≤ b * (1 + x) := by
  have h1 := mul_le_mul_of_nonneg_left hx1 hb0
  have h2 : P * κ ≤ 2 * b := by linarith
  have h3 := mul_le_mul_of_nonneg_right hP hκ0
  have h4 := mul_le_mul_of_nonneg_left hPx hκ0
  have h5 := mul_le_mul_of_nonneg_right h2 hx0.le
  have h6 : κ ≤ 2 * (b * x) := by linarith
  have h7 : 0 ≤ b * x := mul_nonneg hb0 hx0.le
  have h8 : κ * (P * κ) ≤ 2 * (b * x) * (2 * b) :=
    mul_le_mul h6 h2 (mul_nonneg (zero_le_one.trans hP) hκ0) (by positivity)
  have h9 := mul_le_mul_of_nonneg_left hb h7
  exact ⟨by linarith, by linarith⟩

/-- The powers of a side of at least two against the powers of one half. -/
theorem one_le_pow_mul_half {L : ℕ} (h2 : 2 ≤ L) (n : ℕ) :
    1 ≤ (L : ℝ) ^ (2 * n) * (1 / 2) ^ n := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h2
  rw [pow_mul, ← mul_pow]
  refine one_le_pow₀ ?_
  have := mul_le_mul hL2 hL2 (by norm_num) (by linarith)
  rw [sq]
  linarith

/-- **A CHAIN OF AVERAGES** over any fine field of small plaquettes: every field but the finest one
    is the average of the one below, and all of them are calm, at every depth. -/
theorem exists_means {k : ℕ} (hk : L = 2 ^ k) (h2 : 2 ≤ L) (J : ℕ) :
    ∀ U : Link4D (side L Nc J) → G,
      (L : ℝ) ^ (2 * J) * top U ≤ 1 / 100000000000000000000 * (1 + (1 / 2) ^ J) →
        ∃ (W : Fields L Nc) (φ : Frames L Nc), W J = U ∧ ∀ n < J,
          Mean (under W n) (φ n) (W n) ∧ (L : ℝ) ^ 2 * top (under W n) ≤ 1 / 1000000000 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h2
  induction J with
  | zero =>
    intro U _
    exact ⟨Function.update (β := fun n ↦ Link4D (side L Nc n) → G) (fun _ _ ↦ 1) 0 U,
      fun _ _ _ ↦ 0, Function.update_self 0 _ _, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  | succ J ih =>
    intro U hU
    have hx0 : (0 : ℝ) < (1 / 2) ^ J := by positivity
    have hx1 : ((1 : ℝ) / 2) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hP1 : 1 ≤ (L : ℝ) ^ (2 * J) := one_le_pow₀ (by linarith)
    have hPx : 1 ≤ (L : ℝ) ^ (2 * J) * (1 / 2) ^ J := one_le_pow_mul_half h2 J
    have e1 : (L : ℝ) ^ (2 * (J + 1)) = (L : ℝ) ^ (2 * J) * (L : ℝ) ^ 2 := by ring
    have e2 : ((1 : ℝ) / 2) ^ (J + 1) = (1 / 2) ^ J * (1 / 2) := pow_succ _ _
    have hκ0 : 0 ≤ (L : ℝ) ^ 2 * top U := mul_nonneg (sq_nonneg _) (top_nonneg U)
    have hκ : (L : ℝ) ^ (2 * J) * ((L : ℝ) ^ 2 * top U) ≤
        1 / 100000000000000000000 * (1 + (1 / 2) ^ J * (1 / 2)) := by
      rw [e1, e2, mul_assoc] at hU
      exact hU
    obtain ⟨hκ1, h3⟩ := carry hP1 hPx hκ0 hx0 hx1 (by norm_num) le_rfl hκ
    obtain ⟨ψ, U₁, hM⟩ := exists_mean (Nc := side L Nc J) hk U hκ1
    have h4 : (L : ℝ) ^ (2 * J) * top U₁ ≤
        1 / 100000000000000000000 * (1 + (1 / 2) ^ J) :=
      (mul_le_mul_of_nonneg_left (hM.step_top hk hκ1) (zero_le_one.trans hP1)).trans h3
    obtain ⟨W₁, φ₁, hW₁, hn⟩ := ih U₁ h4
    obtain ⟨W, a1, a2⟩ : ∃ W : Fields L Nc, W (J + 1) = U ∧ ∀ m, m ≠ J + 1 → W m = W₁ m :=
      ⟨Function.update W₁ (J + 1) U, Function.update_self (J + 1) _ _,
        fun m hm ↦ Function.update_of_ne hm _ _⟩
    obtain ⟨φ, b1, b2⟩ : ∃ φ : Frames L Nc, φ J = ψ ∧ ∀ m, m ≠ J → φ m = φ₁ m :=
      ⟨Function.update φ₁ J ψ, Function.update_self J _ _,
        fun m hm ↦ Function.update_of_ne hm _ _⟩
    refine ⟨W, φ, a1, fun n hnJ ↦ ?_⟩
    by_cases h : n = J
    · have e3 : under W J = U := a1
      have e4 : W J = U₁ := (a2 J (by omega)).trans hW₁
      rw [h, e3, e4, b1]
      exact ⟨hM, hκ1⟩
    · have e3 : under W n = under W₁ n := a2 (n + 1) (by omega)
      rw [e3, a2 n (by omega), b2 n h]
      exact hn n (by omega)

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne next_up_self up up_self up_ne UnitField run norm_run)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D
  (coarse coarse_nonneg hood hood_nonneg noise_le_sq)
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
  (top top_le unitAvg)
open Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D (noises)
open Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D
  (side Fields Frames under total Chained LeastChain exists_leastChain plaquettes_of_leastChain)

local notation "G" => SU2Group

/-! ## Section 6. The levels of a chain of averages near one coarse site -/

/-- The integer positions within `6 P - 6` of `P p` in each coordinate. -/
def Around (P : ℤ) (p q : Fin 4 → ℤ) : Prop :=
  ∀ l, -(6 * P - 6) ≤ q l - P * p l ∧ q l - P * p l ≤ 6 * P - 6

/-- The plaquettes of a field at the integer positions round `P p` are at most `s`. -/
def Small {N : Fin 4 → ℕ} (U : Link4D N → G) (P : ℤ) (p : Fin 4 → ℤ) (s : ℝ) : Prop :=
  ∀ q, Around P p q → ∀ i k, ‖face U i k (spot N q)‖ ≤ s

theorem Small.mono {N : Fin 4 → ℕ} {U : Link4D N → G} {P : ℤ} {p : Fin 4 → ℤ} {s s' : ℝ}
    (h : Small U P p s) (hs : s ≤ s') : Small U P p s' :=
  fun q hq i k ↦ (h q hq i k).trans hs

/-- The unit element of a mean is within twice the distance of the mean from any unit element. -/
theorem norm_unit_sub_le {M q : ℍ} (hq : ‖q‖ = 1) (hM : 0 < ‖M‖) :
    ‖‖M‖⁻¹ • M - q‖ ≤ 2 * ‖M - q‖ := by
  have h1 : ‖‖M‖⁻¹ • M - M‖ = |1 - ‖M‖| := by
    have e : ‖M‖⁻¹ • M - M = (‖M‖⁻¹ - 1) • M := by rw [sub_smul, one_smul]
    calc ‖‖M‖⁻¹ • M - M‖ = ‖‖M‖⁻¹ - 1‖ * ‖M‖ := by rw [e, norm_smul]
      _ = |‖M‖⁻¹ - 1| * |‖M‖| := by rw [Real.norm_eq_abs, abs_norm]
      _ = |1 - ‖M‖| := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hM.ne', one_mul]
  have h2 : |1 - ‖M‖| ≤ ‖M - q‖ := by
    have h := abs_norm_sub_norm_le q M
    rwa [hq, norm_sub_rev] at h
  have h3 := norm_sub_le_norm_sub_add_norm_sub (‖M‖⁻¹ • M) M q
  linarith

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
  {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}
  {W : Link4D Nc → G} {P : ℤ} {p q : Fin 4 → ℤ} {s : ℝ} {k : ℕ}

/-- One step upward for the plaquettes round one position. -/
theorem Small.step (hk : L = 2 ^ k) (h2 : 2 ≤ L) (hM : Mean U φ W)
    (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) (hs0 : 0 ≤ s)
    (hs : (L : ℝ) ^ 2 * s ≤ 1 / 1000000000) (hU : Small U (L * P) p s) :
    Small W P p ((L : ℝ) ^ 2 * s * (1 + 100000000000000000 * ((L : ℝ) ^ 2 * s))) := by
  intro q hq i j
  refine norm_face_le_local hk (calm_of_top hc) hM.framed hM.unit hs0 hs (fun v hv i k ↦ ?_) i j
  rw [defect_fld_spot]
  refine hU _ (fun l ↦ ?_) i k
  have hL : (2 : ℤ) ≤ L := by exact_mod_cast h2
  have hL0 : (0 : ℤ) ≤ L := by linarith
  have h1 := mul_le_mul_of_nonneg_left (hq l).1 hL0
  have h3 := mul_le_mul_of_nonneg_left (hq l).2 hL0
  obtain ⟨h4, h5⟩ := hv l
  change -(6 * (L * P) - 6) ≤ L * q l + v l - L - L * P * p l ∧
    L * q l + v l - L - L * P * p l ≤ 6 * (L * P) - 6
  constructor <;> linarith

/-- The places that an average reads lie round the position if its coarse site stands on the
    edges of the cell there. -/
theorem Small.reads_le (h2 : 2 ≤ L) (hP : 1 ≤ P) (hU : Small U (L * P) p s)
    (hq : ∀ l, 0 ≤ q l - P * p l ∧ q l - P * p l ≤ P) : cube U (spot Nc q) ≤ s := by
  refine cube_le fun v hv i k ↦ ?_
  rw [defect_fld_spot]
  refine hU _ (fun l ↦ ?_) i k
  have hL : (2 : ℤ) ≤ L := by exact_mod_cast h2
  have hL0 : (0 : ℤ) ≤ L := by linarith
  have h1 := mul_le_mul_of_nonneg_left (hq l).1 hL0
  have h3 := mul_le_mul_of_nonneg_left (hq l).2 hL0
  have h4 := mul_le_mul_of_nonneg_left hP hL0
  obtain ⟨h5, h6⟩ := hv l
  change -(6 * (L * P) - 6) ≤ L * q l + v l - L - L * P * p l ∧
    L * q l + v l - L - L * P * p l ≤ 6 * (L * P) - 6
  constructor <;> linarith

/-- An average at a coarse link on the edges of the cell, against the run of `L` links below. -/
theorem Mean.centre_le (h2 : 2 ≤ L) (hM : Mean U φ W) (hP : 1 ≤ P) (hU : Small U (L * P) p s)
    (ν : Fin 4) (hq : ∀ l, 0 ≤ q l - P * p l ∧ q l - P * p l ≤ P)
    (hq' : ∀ l, 0 ≤ next q ν l - P * p l ∧ next q ν l - P * p l ≤ P) :
    ‖avg U φ (spot Nc q) ν - run (unroll U) (fun i ↦ (L : ℤ) * q i) ν L‖ ≤
      5024 * ((L : ℝ) ^ 2 * s) := by
  have h1 := hM.centre (spot Nc q) ν
  rw [run_fld_spot, ← spot_next] at h1
  have h3 := mul_le_mul_of_nonneg_left (hU.reads_le h2 hP hq) (sq_nonneg (L : ℝ))
  have h4 := mul_le_mul_of_nonneg_left (hU.reads_le h2 hP hq') (sq_nonneg (L : ℝ))
  linarith

/-- A coarse link on the edges of the cell, against the run of `L` links below. -/
theorem Mean.link_le (hk : L = 2 ^ k) (h2 : 2 ≤ L) (hM : Mean U φ W)
    (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) (hP : 1 ≤ P) (hU : Small U (L * P) p s)
    (ν : Fin 4) (hq : ∀ l, 0 ≤ q l - P * p l ∧ q l - P * p l ≤ P)
    (hq' : ∀ l, 0 ≤ next q ν l - P * p l ∧ next q ν l - P * p l ≤ P) :
    ‖quat (W (spot Nc q, ν)) - run (unroll U) (fun i ↦ (L : ℤ) * q i) ν L‖ ≤
      10048 * ((L : ℝ) ^ 2 * s) := by
  have h1 := hM.centre_le h2 hP hU ν hq hq'
  have h3 : 0 < ‖avg U φ (spot Nc q) ν‖ := by
    have := half_le_avg hk (calm_of_top hc) hM.framed (spot Nc q) ν
    linarith
  have h4 := norm_unit_sub_le (norm_run (unit_unroll U) (fun i ↦ (L : ℤ) * q i) ν L) h3
  rw [hM.unit, unitAvg]
  linarith

/-- **THE RUNS OF TWO ADJACENT LEVELS** over one edge of the grid of the side `M` of the upper
    one. -/
theorem Mean.run_le (hk : L = 2 ^ k) (h2 : 2 ≤ L) (hM : Mean U φ W)
    (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) {M : ℕ} (hP : 1 ≤ M)
    (hU : Small U (L * (M : ℤ)) p s) (ν : Fin 4) :
    ‖run (unroll W) (fun i ↦ (M : ℤ) * p i) ν M -
      run (unroll U) (fun i ↦ (L : ℤ) * ((M : ℤ) * p i)) ν (L * M)‖ ≤
        M * (10048 * ((L : ℝ) ^ 2 * s)) := by
  have hP' : (1 : ℤ) ≤ M := by exact_mod_cast hP
  have h3 : ∀ j ≤ M, ∀ l, 0 ≤ up (fun i ↦ (M : ℤ) * p i) ν j l - M * p l ∧
      up (fun i ↦ (M : ℤ) * p i) ν j l - M * p l ≤ M := by
    intro j hj l
    by_cases hl : l = ν
    · rw [hl, up_self]
      omega
    · rw [up_ne _ _ hl]
      omega
  refine norm_run_sub_run_le (unit_unroll W) (unit_unroll U) L _ ν M fun j hj ↦ ?_
  refine hM.link_le hk h2 hc hP' hU ν (h3 j hj.le) ?_
  rw [next_up_self]
  exact h3 (j + 1) hj

/-- The noises of a step whose coarse field is the normalised average vanish. -/
theorem Mean.noises_eq (hk : L = 2 ^ k) (hM : Mean U φ W)
    (hc : (L : ℝ) ^ 2 * top U ≤ 1 / 1000000000) : noises W U φ = 0 := by
  refine sum_eq_zero fun y _ ↦ sum_eq_zero fun ν _ ↦ ?_
  have h1 : 0 < ‖avg U φ y ν‖ := by
    have := half_le_avg hk (calm_of_top hc) hM.framed y ν
    linarith
  rw [hM.unit, unitAvg, noise, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul, sub_self, mul_zero]

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne up up_self up_ne UnitField run norm_run)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D
  (coarse coarse_nonneg hood hood_nonneg noise_le_sq)
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D
  (top top_le unitAvg)
open Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D (noises)
open Aperanton.PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D
  (side Fields Frames under total Chained LeastChain exists_leastChain plaquettes_of_leastChain)

local notation "G" => SU2Group

/-! ## Section 7. All levels of a chain of averages -/

/-- The bound for the plaquettes `n` steps below the coarse field. -/
def levelSize (L : ℕ) (b : ℝ) (n : ℕ) : ℝ := b * (1 + (1 / 2) ^ n) / (L : ℝ) ^ (2 * n)

theorem levelSize_nonneg (L : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) : 0 ≤ levelSize L b n :=
  div_nonneg (mul_nonneg hb0 (by positivity)) (pow_nonneg (Nat.cast_nonneg L) _)

theorem pow_mul_levelSize {L : ℕ} (h2 : 2 ≤ L) (b : ℝ) (n : ℕ) :
    (L : ℝ) ^ (2 * n) * ((L : ℝ) ^ 2 * levelSize L b (n + 1)) =
      b * (1 + (1 / 2) ^ n * (1 / 2)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e1 : (L : ℝ) ^ (2 * (n + 1)) = (L : ℝ) ^ (2 * n) * (L : ℝ) ^ 2 := by ring
  have e2 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
  rw [← mul_assoc, ← e1, levelSize, e2]
  exact (mul_div_assoc _ _ _).symm.trans (mul_div_cancel_left₀ _ (pow_pos hL _).ne')

/-- What the runs of one level lose against those of the next one. -/
theorem pow_mul_levelSize_le {L : ℕ} (h2 : 2 ≤ L) {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) :
    (L : ℝ) ^ n * ((L : ℝ) ^ 2 * levelSize L b (n + 1)) ≤ 2 * b * (1 / 2) ^ n := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h2
  have hx0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have hx1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hA : 1 ≤ (L : ℝ) ^ n * (1 / 2) ^ n := by
    rw [← mul_pow]
    exact one_le_pow₀ (by linarith)
  have e := pow_mul_levelSize h2 b n
  have e5 : (L : ℝ) ^ (2 * n) = (L : ℝ) ^ n * (L : ℝ) ^ n := by ring
  rw [e5] at e
  have hκ0 : 0 ≤ (L : ℝ) ^ 2 * levelSize L b (n + 1) :=
    mul_nonneg (sq_nonneg _) (levelSize_nonneg L hb0 _)
  have hA0 : 0 ≤ (L : ℝ) ^ n := pow_nonneg (by linarith) n
  generalize (L : ℝ) ^ 2 * levelSize L b (n + 1) = κ at e hκ0 ⊢
  generalize (L : ℝ) ^ n = A at hA hA0 e ⊢
  generalize ((1 : ℝ) / 2) ^ n = x at hx0 hx1 hA e ⊢
  have h3 := mul_le_mul_of_nonneg_left hA (mul_nonneg hA0 hκ0)
  have h4 : A * κ * (A * x) = b * (1 + x * (1 / 2)) * x := by
    rw [← e]
    ring
  have h5 := mul_nonneg hb0 hx0.le
  have h6 := mul_le_mul_of_nonneg_left hx1 h5
  linarith

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L] {k J : ℕ} {W : Fields L Nc}
  {φ : Frames L Nc} {p : Fin 4 → ℤ} {b : ℝ}

/-- **THE PLAQUETTES OF ALL LEVELS NEAR ONE COARSE SITE**: if the finest field of a chain of
    averages is small there, every level is, with the square of its spacing. -/
theorem small_levels (hk : L = 2 ^ k) (h2 : 2 ≤ L)
    (hM : ∀ n < J, Mean (under W n) (φ n) (W n) ∧
      (L : ℝ) ^ 2 * top (under W n) ≤ 1 / 1000000000)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 100000000000000000000)
    (hJ : Small (W J) ((L ^ J : ℕ) : ℤ) p (b / (L : ℝ) ^ (2 * J))) (m : ℕ) :
    ∀ n, n + m = J → Small (W n) ((L ^ n : ℕ) : ℤ) p (levelSize L b n) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast h2
  induction m with
  | zero =>
    intro n hn
    have hn' : n = J := by omega
    rw [← hn'] at hJ
    refine hJ.mono (div_le_div_of_nonneg_right ?_ (pow_nonneg (by linarith) _))
    have : 0 ≤ b * (1 / 2) ^ n := mul_nonneg hb0 (by positivity)
    linarith
  | succ m ih =>
    intro n hn
    obtain ⟨hMn, hcn⟩ := hM n (by omega)
    have hx0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hx1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hP1 : 1 ≤ (L : ℝ) ^ (2 * n) := one_le_pow₀ (by linarith)
    have hs0 : 0 ≤ levelSize L b (n + 1) := levelSize_nonneg L hb0 _
    obtain ⟨h4, h5⟩ := carry hP1 (one_le_pow_mul_half h2 n) (mul_nonneg (sq_nonneg _) hs0)
      hx0 hx1 hb0 hb (pow_mul_levelSize h2 b n).le
    have h6 : Small (under W n) (L * ((L ^ n : ℕ) : ℤ)) p (levelSize L b (n + 1)) := by
      rw [← Nat.cast_mul, ← pow_succ']
      exact ih (n + 1) (by omega)
    refine (Small.step (L := L) (Nc := side L Nc n) (U := under W n) (P := ((L ^ n : ℕ) : ℤ)) hk h2
      hMn hcn hs0 h4 h6).mono ?_
    change _ ≤ b * (1 + (1 / 2) ^ n) / (L : ℝ) ^ (2 * n)
    rw [le_div_iff₀' (by linarith : (0 : ℝ) < (L : ℝ) ^ (2 * n))]
    exact h5

/-- **THE RUNS OF ALL LEVELS OVER ONE COARSE LINK** stay near the run of the finest field. -/
theorem runs_levels (hk : L = 2 ^ k) (h2 : 2 ≤ L)
    (hM : ∀ n < J, Mean (under W n) (φ n) (W n) ∧
      (L : ℝ) ^ 2 * top (under W n) ≤ 1 / 1000000000)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 100000000000000000000)
    (hJ : Small (W J) ((L ^ J : ℕ) : ℤ) p (b / (L : ℝ) ^ (2 * J))) {ν : Fin 4} {v : ℍ}
    (hv : run (unroll (W J)) (fun i ↦ ((L ^ J : ℕ) : ℤ) * p i) ν (L ^ J) = v) (m : ℕ) :
    ∀ n, n + m = J → ‖run (unroll (W n)) (fun i ↦ ((L ^ n : ℕ) : ℤ) * p i) ν (L ^ n) - v‖ ≤
      40192 * b * (1 / 2) ^ n := by
  induction m with
  | zero =>
    intro n hn
    have hn' : n = J := by omega
    rw [hn', hv, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hb0) (by positivity)
  | succ m ih =>
    intro n hn
    obtain ⟨hMn, hcn⟩ := hM n (by omega)
    have h4 := ih (n + 1) (by omega)
    have h6 : Small (under W n) (L * ((L ^ n : ℕ) : ℤ)) p (levelSize L b (n + 1)) := by
      rw [← Nat.cast_mul, ← pow_succ']
      exact small_levels hk h2 hM hb0 hb hJ m (n + 1) (by omega)
    have h7 := Mean.run_le (L := L) (Nc := side L Nc n) (U := under W n) (M := L ^ n) hk h2 hMn hcn
      (Nat.one_le_pow n L (NeZero.pos L)) h6 ν
    have e3 : (fun i ↦ (L : ℤ) * (((L ^ n : ℕ) : ℤ) * p i)) =
        fun i ↦ ((L ^ (n + 1) : ℕ) : ℤ) * p i := by
      funext i
      rw [pow_succ', Nat.cast_mul, mul_assoc]
    have e4 : ((L ^ n : ℕ) : ℝ) = (L : ℝ) ^ n := Nat.cast_pow L n
    rw [e3, ← pow_succ' L n, e4] at h7
    have h8 := pow_mul_levelSize_le h2 hb0 n
    have h9 := norm_sub_le_norm_sub_add_norm_sub
      (run (unroll (W n)) (fun i ↦ ((L ^ n : ℕ) : ℤ) * p i) ν (L ^ n))
      (run (unroll (W (n + 1))) (fun i ↦ ((L ^ (n + 1) : ℕ) : ℤ) * p i) ν (L ^ (n + 1))) v
    have h10 : ‖run (unroll (W n)) (fun i ↦ ((L ^ n : ℕ) : ℤ) * p i) ν (L ^ n) -
        run (unroll (W (n + 1))) (fun i ↦ ((L ^ (n + 1) : ℕ) : ℤ) * p i) ν (L ^ (n + 1))‖ ≤
          (L : ℝ) ^ n * (10048 * ((L : ℝ) ^ 2 * levelSize L b (n + 1))) := h7
    have e2 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    rw [e2] at h4
    linarith

/-- **THE FIRST AVERAGE AGAINST THE COARSE LINK**, for a chain of averages over a fine field whose
    runs over the coarse links are given. -/
theorem norm_first_sub_le (hk : L = 2 ^ k) (h2 : 2 ≤ L) (hJ0 : 0 < J)
    (hM : ∀ n < J, Mean (under W n) (φ n) (W n) ∧
      (L : ℝ) ^ 2 * top (under W n) ≤ 1 / 1000000000)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 100000000000000000000)
    (hJ : Small (W J) ((L ^ J : ℕ) : ℤ) p (b / (L : ℝ) ^ (2 * J))) {ν : Fin 4} {v : ℍ}
    (hv : run (unroll (W J)) (fun i ↦ ((L ^ J : ℕ) : ℤ) * p i) ν (L ^ J) = v) :
    ‖avg (under W 0) (φ 0) (spot (side L Nc 0) p) ν - v‖ ≤ 30144 * b := by
  obtain ⟨hM0, _⟩ := hM 0 hJ0
  obtain ⟨m, hm⟩ : ∃ m, 1 + m = J := ⟨J - 1, by omega⟩
  have h3 : Small (under W 0) ((L : ℤ) * 1) p (levelSize L b (0 + 1)) := by
    have h := small_levels hk h2 hM hb0 hb hJ m 1 hm
    rw [pow_one L] at h
    rw [mul_one]
    exact h
  have h4 : ‖run (unroll (under W 0)) (fun i ↦ (L : ℤ) * p i) ν L - v‖ ≤
      40192 * b * (1 / 2) ^ 1 := by
    have h := runs_levels hk h2 hM hb0 hb hJ hv m 1 hm
    rw [pow_one L] at h
    exact h
  have h5 := Mean.centre_le (L := L) (Nc := side L Nc 0) (U := under W 0) (P := 1) (q := p) h2 hM0
    le_rfl h3 ν (fun l ↦ by omega) fun l ↦ by
    by_cases hl : l = ν
    · rw [hl, next_self]
      omega
    · rw [next_ne _ hl]
      omega
  have h6 := pow_mul_levelSize h2 b 0
  rw [mul_zero, pow_zero, pow_zero, one_mul] at h6
  have h7 := norm_sub_le_norm_sub_add_norm_sub
    (avg (under W 0) (φ 0) (spot (side L Nc 0) p) ν)
    (run (unroll (under W 0)) (fun i ↦ (L : ℤ) * p i) ν L) v
  rw [h6] at h5
  linarith

/-! ## Section 8. The trial chain and the value of the least chain -/

/-- The noises of the first step of the trial chain. -/
theorem noises_first_le (hk : L = 2 ^ k) (h2 : 2 ≤ L) (hJ0 : 0 < J)
    (hM : ∀ n < J, Mean (under W n) (φ n) (W n) ∧
      (L : ℝ) ^ 2 * top (under W n) ≤ 1 / 1000000000)
    (V : Link4D Nc → G) {c : ℝ} (hc0 : 0 ≤ c)
    (hb : ∀ y, c * √(wide V y) ≤ 1 / 100000000000000000000)
    (hrun : ∀ (p : Fin 4 → ℤ) (ν : Fin 4),
      run (unroll (W J)) (fun i ↦ ((L ^ J : ℕ) : ℤ) * p i) ν (L ^ J) = quat (V (spot Nc p, ν)))
    (hsm : ∀ p : Fin 4 → ℤ, Small (W J) ((L ^ J : ℕ) : ℤ) p
      (c * √(wide V (spot Nc p)) / (L : ℝ) ^ (2 * J))) :
    noises (Nc := Nc) V (under W 0) (φ 0) ≤
      7269285888 * c ^ 2 * (68719476736 * coarse V) := by
  have h1 : ∀ (y : Site4D Nc) (ν : Fin 4),
      noise (avg (Nc := Nc) (under W 0) (φ 0) y ν) (quat (V (y, ν))) ≤
        2 * (30144 * (c * √(wide V y))) ^ 2 := by
    intro y ν
    have e := spot_val y
    have hs := hsm fun i ↦ ((y i).val : ℤ)
    have hr := hrun (fun i ↦ ((y i).val : ℤ)) ν
    rw [e] at hs hr
    have h3 := norm_first_sub_le hk h2 hJ0 hM (mul_nonneg hc0 (Real.sqrt_nonneg _)) (hb y) hs hr
    have h4 : ‖avg (Nc := Nc) (under W 0) (φ 0) (spot Nc fun i ↦ ((y i).val : ℤ)) ν -
        quat (V (y, ν))‖ ≤ 30144 * (c * √(wide V y)) := h3
    rw [e] at h4
    exact (noise_le_sq (quat_unit _) _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) (by norm_num))
  calc noises (Nc := Nc) V (under W 0) (φ 0) ≤
        ∑ y, ∑ _ν : Fin 4, 2 * (30144 * (c * √(wide V y))) ^ 2 :=
        sum_le_sum fun y _ ↦ sum_le_sum fun ν _ ↦ h1 y ν
    _ = ∑ y, 7269285888 * c ^ 2 * wide V y := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
          Real.sq_sqrt (wide_nonneg V y)]
        push_cast
        ring
    _ = 7269285888 * c ^ 2 * ∑ y, wide V y := by rw [mul_sum]
    _ ≤ 7269285888 * c ^ 2 * (68719476736 * coarse V) :=
        mul_le_mul_of_nonneg_left (sum_wide_le V) (by positivity)

omit [∀ i, NeZero (Nc i)] [NeZero L] in
/-- The filled field is small near every coarse site. -/
theorem small_filled {N : Fin 4 → ℕ} {V : Link4D Nc → G} {U : Link4D N → G} {c : ℝ}
    (hc0 : 0 ≤ c) {M : ℕ} (hM : 0 < M) (hface : ∀ p v : Fin 4 → ℤ, (∀ i, 0 ≤ v i ∧ v i < M) →
      ∀ i k, ‖face U i k (spot N fun l ↦ M * p l + v l)‖ ≤
        c * √(hood V (spot Nc p)) / (M : ℝ) ^ 2) (p : Fin 4 → ℤ) :
    Small U M p (c * √(wide V (spot Nc p)) / (M : ℝ) ^ 2) := by
  intro q hq i k
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have h3 : ‖face U i k (spot N fun l ↦ (M : ℤ) * (q l / M) + q l % M)‖ ≤
      c * √(hood V (spot Nc fun l ↦ q l / M)) / (M : ℝ) ^ 2 :=
    hface (fun l ↦ q l / M) (fun l ↦ q l % M)
      (fun l ↦ ⟨Int.emod_nonneg _ hMz.ne', Int.emod_lt_of_pos _ hMz⟩) i k
  have e : (fun l ↦ (M : ℤ) * (q l / M) + q l % M) = q :=
    funext fun l ↦ Int.mul_ediv_add_emod (q l) M
  rw [e] at h3
  refine h3.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hood_le_wide V fun l ↦ ?_)) hc0) (sq_nonneg _))
  obtain ⟨h4, h4'⟩ := hq l
  have h5 := Int.emod_nonneg (q l) hMz.ne'
  have h6 := Int.emod_lt_of_pos (q l) hMz
  have h7 := Int.mul_ediv_add_emod (q l) M
  change -31 ≤ q l / (M : ℤ) - p l ∧ q l / (M : ℤ) - p l ≤ 31
  generalize q l / (M : ℤ) = t at h7 ⊢
  exact ⟨le_of_mul_le_mul_left (by linarith) hMz, le_of_mul_le_mul_left (by linarith) hMz⟩

/-- The largest plaquette of a field that is small near every coarse site. -/
theorem top_le_of_small {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] {U : Link4D N → G} {M : ℕ}
    (hM : 0 < M) {s : ℝ} (h : ∀ p : Fin 4 → ℤ, Small U M p s) : top U ≤ s := by
  refine top_le fun i k x ↦ ?_
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have h3 := h (fun l ↦ ((x l).val : ℤ) / M) (fun l ↦ ((x l).val : ℤ)) (fun l ↦ ?_) i k
  · rwa [spot_val x] at h3
  · have h5 := Int.emod_nonneg ((x l).val : ℤ) hMz.ne'
    have h6 := Int.emod_lt_of_pos ((x l).val : ℤ) hMz
    have h7 := Int.mul_ediv_add_emod ((x l).val : ℤ) M
    change -(6 * (M : ℤ) - 6) ≤ ((x l).val : ℤ) - M * (((x l).val : ℤ) / M) ∧
      ((x l).val : ℤ) - M * (((x l).val : ℤ) / M) ≤ 6 * (M : ℤ) - 6
    constructor <;> linarith

/-- **THE LEAST CHAIN COSTS AT MOST A NUMBER TIMES THE COARSE ACTION.** There is one number `K`
    such that for every side `L = 2 ^ k ≥ 2`, every coarse torus, every coarse field `V` with
    `K √(coarse V) ≤ 1` and every depth `J` there is a chain over `V` whose functional is at most
    `K²` times the action of `V`. -/
theorem exists_total_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (k L : ℕ) [NeZero L] (Nc : Fin 4 → ℕ)
    [∀ i, NeZero (Nc i)] (V : Link4D Nc → G) (J : ℕ), L = 2 ^ k → 2 ≤ L →
      K * √(coarse V) ≤ 1 → ∃ (W : Fields L Nc) (φ : Frames L Nc),
        Chained J V W φ ∧ total J W φ ≤ K ^ 2 * coarse V := by
  obtain ⟨c, hc1, hfill⟩ := exists_filled
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  refine ⟨100000000000000000000000000 * c, by linarith, ?_⟩
  intro k L _ Nc _ V J hk h2 hV
  have hE0 : 0 ≤ coarse V := coarse_nonneg V
  have hcE : 0 ≤ c ^ 2 * coarse V := mul_nonneg (sq_nonneg c) hE0
  have eK : (100000000000000000000000000 * c) ^ 2 * coarse V =
      10000000000000000000000000000000000000000000000000000 * (c ^ 2 * coarse V) := by ring
  rw [eK]
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ
    obtain ⟨W, hW⟩ : ∃ W : Fields L Nc, W 0 = V :=
      ⟨Function.update (β := fun n ↦ Link4D (side L Nc n) → G) (fun _ _ ↦ 1) 0 V,
        Function.update_self 0 _ _⟩
    refine ⟨W, fun _ _ _ ↦ 0, ⟨hW, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩, ?_⟩
    have h3 : total 0 W (fun _ _ _ ↦ 0) = coarse (W 0) := by
      rw [total, range_zero, sum_empty, add_zero]
    have h4 : coarse (W 0) = coarse V :=
      congrArg (fun X : Link4D (side L Nc 0) → G ↦ coarse X) hW
    have h5 := mul_le_mul_of_nonneg_right (one_le_pow₀ hc1 : 1 ≤ c ^ 2) hE0
    rw [h3, h4]
    linarith
  · have hMpos : 0 < L ^ J := pow_pos (NeZero.pos L) J
    have : NeZero (L ^ J) := ⟨hMpos.ne'⟩
    obtain ⟨U, hrun, hface, hact⟩ := hfill (L ^ J) Nc (side L Nc J) V (side_eq J)
    have hM2 : ((L ^ J : ℕ) : ℝ) ^ 2 = (L : ℝ) ^ (2 * J) := by
      rw [Nat.cast_pow, ← pow_mul, mul_comm J 2]
    have hw : ∀ y, √(wide V y) ≤ 262144 * √(coarse V) := by
      intro y
      have h3 : wide V y ≤ 68719476736 * coarse V :=
        (single_le_sum (f := wide V) (fun y _ ↦ wide_nonneg V y) (mem_univ y)).trans
          (sum_wide_le V)
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
      rw [mul_pow, Real.sq_sqrt hE0]
      linarith
    have hb : ∀ y, c * √(wide V y) ≤ 1 / 100000000000000000000 := by
      intro y
      have h3 := mul_le_mul_of_nonneg_left (hw y) hc0
      linarith
    have hsm := small_filled hc0 hMpos hface
    have htop : (L : ℝ) ^ (2 * J) * top U ≤
        1 / 100000000000000000000 * (1 + (1 / 2) ^ J) := by
      have hP : (0 : ℝ) < (L : ℝ) ^ (2 * J) := pow_pos (by exact_mod_cast NeZero.pos L) _
      have h3 : top U ≤ 1 / 100000000000000000000 / ((L ^ J : ℕ) : ℝ) ^ 2 :=
        top_le_of_small hMpos fun p ↦
          (hsm p).mono (div_le_div_of_nonneg_right (hb _) (sq_nonneg _))
      rw [hM2, le_div_iff₀' hP] at h3
      have h4 : (0 : ℝ) < (1 / 2) ^ J := by positivity
      linarith
    obtain ⟨W, φ, hWJ, hM⟩ := exists_means hk h2 J U htop
    obtain ⟨W', a1, a2⟩ : ∃ W' : Fields L Nc, W' 0 = V ∧ ∀ m, m ≠ 0 → W' m = W m :=
      ⟨Function.update W 0 V, Function.update_self 0 _ _,
        fun m hm ↦ Function.update_of_ne hm _ _⟩
    have a3 : ∀ n, under W' n = under W n := fun n ↦ a2 (n + 1) (Nat.succ_ne_zero n)
    refine ⟨W', φ, ⟨a1, fun n hn ↦ ?_⟩, ?_⟩
    · rw [a3]
      exact (hM n hn).1.framed
    · have h5 : ∀ n ∈ range J, n ≠ 0 → noises (W' n) (under W' n) (φ n) = 0 := by
        intro n hn h0
        rw [a3, a2 n h0]
        obtain ⟨h6, h7⟩ := hM n (mem_range.mp hn)
        exact h6.noises_eq hk h7
      have h6 : ∑ n ∈ range J, noises (W' n) (under W' n) (φ n) =
          noises (W' 0) (under W' 0) (φ 0) :=
        sum_eq_single_of_mem 0 (mem_range.mpr hJ) h5
      have h7 : coarse (W' J) = coarse U := by rw [a2 J hJ.ne', hWJ]
      have h8 : noises (W' 0) (under W' 0) (φ 0) ≤
          7269285888 * c ^ 2 * (68719476736 * coarse V) := by
        rw [a3, a1]
        refine noises_first_le hk h2 hJ hM V hc0 hb (fun p ν ↦ ?_) fun p ↦ ?_
        · rw [hWJ]
          exact hrun p ν
        · rw [hWJ, ← hM2]
          exact hsm p
      rw [total, h6, h7]
      linarith

/-- **ALL LEVELS OF A LEAST CHAIN FROM THE COARSE ACTION ALONE.** There is one number `C` such that
    for every side `L = 2 ^ k ≥ 2`, every coarse torus, every coarse field `V` with
    `C √(coarse V) ≤ 1` and every depth `J` a least chain over `V` exists, and in every least chain
    the functional is at most `C` times the action of `V` and every plaquette `n ≥ 1` steps below
    the coarse field is within `C (1 + √(coarse V) L) √(coarse V) / L ^ (2 n)` of the unit. -/
theorem plaquettes_over_small_action : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k L : ℕ) [NeZero L]
    (Nc : Fin 4 → ℕ) [∀ i, NeZero (Nc i)] (V : Link4D Nc → G) (J : ℕ), L = 2 ^ k → 2 ≤ L →
      C * √(coarse V) ≤ 1 →
        (∃ (W : Fields L Nc) (φ : Frames L Nc), LeastChain J V W φ) ∧
        ∀ (W : Fields L Nc) (φ : Frames L Nc), LeastChain J V W φ →
          total J W φ ≤ C * coarse V ∧ ∀ n, 1 ≤ n → n ≤ J → ∀ (i j : Fin 4)
            (x : Site4D (side L Nc n)), ‖face (W n) i j x‖ ≤
              C * (1 + √(coarse V) * L) * √(coarse V) / (L : ℝ) ^ (2 * n) := by
  obtain ⟨K, hK1, hK⟩ := exists_total_le
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK1
  have hK3 : K ≤ K ^ 2 := by
    have := mul_le_mul_of_nonneg_left hK1 hK0
    rw [sq]
    linarith
  refine ⟨10 ^ 80 * K ^ 2, by linarith, ?_⟩
  intro k L _ Nc _ V J hk h2 hV
  have hE0 : 0 ≤ coarse V := coarse_nonneg V
  have hE2 : √(coarse V) ^ 2 = coarse V := Real.sq_sqrt hE0
  have hr := hK k L Nc V J hk h2
  have hE1 : 0 ≤ √(coarse V) := Real.sqrt_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  generalize √(coarse V) = E at hV hE2 hr hE1 ⊢
  have h3 := mul_le_mul_of_nonneg_right hK3 hE1
  have h4 : 0 ≤ K ^ 2 * E := mul_nonneg (sq_nonneg K) hE1
  obtain ⟨W₀, φ₀, hch, htot⟩ := hr (by linarith)
  refine ⟨exists_leastChain J V, fun W φ hW ↦ ?_⟩
  have h5 : total J W φ ≤ K ^ 2 * coarse V := (hW.2 W₀ φ₀ hch).trans htot
  have h6 : √(total J W φ) ≤ K * E := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hK0 hE1, ?_⟩
    rw [mul_pow, hE2]
    exact h5
  have h7 : 10 ^ 80 * √(total J W φ) ≤ 1 := by linarith
  refine ⟨?_, fun n h1 hn i j x ↦ ?_⟩
  · have h8 : 0 ≤ K ^ 2 * coarse V := mul_nonneg (sq_nonneg K) hE0
    linarith
  · refine (plaquettes_of_leastChain hk h2 hW h7 h1 hn i j x).trans
      (div_le_div_of_nonneg_right ?_ (pow_nonneg hL0 _))
    have hr0 : 0 ≤ √(total J W φ) := Real.sqrt_nonneg _
    generalize √(total J W φ) = r at h6 hr0 ⊢
    have hEL : 0 ≤ E * L := mul_nonneg hE1 hL0
    have h8 := mul_le_mul_of_nonneg_right h6 hL0
    have h9 : 1 + r * L ≤ K * (1 + E * L) := by linarith
    have h10 : (1 + r * L) * r ≤ K * (1 + E * L) * (K * E) :=
      mul_le_mul h9 h6 hr0 (mul_nonneg hK0 (by linarith))
    have h11 : 0 ≤ K ^ 2 * ((1 + E * L) * E) :=
      mul_nonneg (sq_nonneg K) (mul_nonneg (by linarith) hE1)
    calc 10 ^ 60 * (1 + r * L) * r = 10 ^ 60 * ((1 + r * L) * r) := by ring
      _ ≤ 10 ^ 60 * (K * (1 + E * L) * (K * E)) :=
          mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = 10 ^ 60 * (K ^ 2 * ((1 + E * L) * E)) := by ring
      _ ≤ 10 ^ 80 * (K ^ 2 * ((1 + E * L) * E)) :=
          mul_le_mul_of_nonneg_right (by norm_num) h11
      _ = 10 ^ 80 * K ^ 2 * (1 + E * L) * E := by ring

/-- **THE FINEST PLAQUETTES AFTER `m` HALVINGS OF THE SPACING.** There is one number `C` such that
    over every coarse field `V` with `C √(coarse V) ≤ 1`, on every torus and for every number
    `m ≥ 1` of halvings, a least chain exists, and every plaquette of its finest field is within
    `C √(coarse V) / 4 ^ m` of the unit. -/
theorem finest_plaquettes_after_halvings : ∃ C : ℝ, 1 ≤ C ∧ ∀ (Nc : Fin 4 → ℕ)
    [∀ i, NeZero (Nc i)] (V : Link4D Nc → G) (m : ℕ), 1 ≤ m → C * √(coarse V) ≤ 1 →
      (∃ (W : Fields 2 Nc) (φ : Frames 2 Nc), LeastChain m V W φ) ∧
      ∀ (W : Fields 2 Nc) (φ : Frames 2 Nc), LeastChain m V W φ → ∀ (i j : Fin 4)
        (x : Site4D (side 2 Nc m)), ‖face (W m) i j x‖ ≤ C * √(coarse V) / 4 ^ m := by
  obtain ⟨C, hC1, hC⟩ := plaquettes_over_small_action
  refine ⟨3 * C, by linarith, ?_⟩
  intro Nc _ V m hm hV
  have hE1 : 0 ≤ √(coarse V) := Real.sqrt_nonneg _
  have h3 := mul_le_mul_of_nonneg_right hC1 hE1
  have h4 : 0 ≤ C * √(coarse V) := mul_nonneg (by linarith) hE1
  obtain ⟨h5, h6⟩ := hC 1 2 Nc V m (by norm_num) le_rfl (by linarith)
  refine ⟨h5, fun W φ hW i j x ↦ ?_⟩
  refine ((h6 W φ hW).2 m hm le_rfl i j x).trans ?_
  have e : ((2 : ℕ) : ℝ) ^ (2 * m) = 4 ^ m := by
    rw [pow_mul]
    norm_num
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h7 : √(coarse V) ≤ 1 := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 h4
  push_cast
  linarith

end

end Aperanton.LeastChainsOfFramedStepsCostAtMostTheCoarseAction4D
