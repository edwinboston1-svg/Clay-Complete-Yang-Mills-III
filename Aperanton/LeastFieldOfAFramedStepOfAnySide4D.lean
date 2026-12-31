/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LowestCovariantModesOfACube4D
import Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D

/-!
# The least field of a framed block step of any side `L = 2 ^ k` has small finest plaquettes

Namespace `Aperanton.LeastFieldOfAFramedStepOfAnySide4D`.

## What it binds

A coarse torus with the sides `Nc` and the fine torus with the sides `L Nc` (`fine`). Round every
coarse site `y` stands the cube with `2 L` fine sites a side (`fld U y`, `quats U y`), and `U` is
any field of SU(2) on the links of the fine torus. `act U` is Wilson's action, the sum of the
squares of the distances of the plaquettes from the unit. The frame of `y` is a lowest covariant
mode of `U` on the cube of `y` (`Framed`, `IsLow`). The average on the coarse link from `y` in the
direction `ν` is

    avg U φ y ν = Σ_z w(z) φ_y(z)* U(z → z + L e_ν) φ_y'(z + L e_ν) ,    y' = y + e_ν ,

`w` the product of four hats over the cube, with the sum one (`wt`, `sum_wt`). The noise of an
average `M` against a coarse link `v` is `2 (|M| - (M, v))` (`noise`), and the functional of the
step over a coarse field `V` of SU(2) is

    value V U φ = act U + Σ_y Σ_ν noise (avg U φ y ν) (V (y, ν)) .

It is, divided by `a`, the exponent of a block step whose average is the unit part of `M` drawn with
the weight `exp (2 a (M, V))`, above the law with the weight `exp (- a act U)`, which is Wilson's
law with the number `2 a` in front of the sum of `1 - Re` over the plaquettes. `IsLeast V U φ` says
that `U` with its frames has the least value.

## What it holds

1. A LEAST FIELD EXISTS over every coarse field (`exists_isLeast`).
2. THE FRAMES OF A FIELD OF SMALL ACTION (`tame_of_low`): with an action at most `10 ^ (-13)` a
   frame is at most three at every site, has a gap of `1 / (144 L²)` above it, an energy at most
   `336 L²` times the sum of the squares of the plaquettes of its cube, and an average length near
   one.
3. THE CHANGE OF THE FRAMES ALONG A CURVE OF FIELDS (`exists_frames`) and of the averages and the
   noises (`first_order`): the change of a frame enters the noise of a least field only by a product
   of two small numbers, because its weighted product with the frame is real.
4. THE BALANCE (`balance`): the force of the least field and half of the current that the noises
   spread along the lines of the averages (`spread`) add up to a field whose square norm is at most
   `5 · 10¹⁵ / L` times the value.
5. THE CURL OF THE SPREAD CURRENT (`rise_spread`): a part from the weights, at most `408 / L⁴` times
   the square root of the value at every site (`norm_curlA_le`), and a part from the plaquettes that
   the lines cross, small in the square norm (`sqrt_mass_curlB_le`).
6. THE FINEST PLAQUETTES (`face_of_least`): if `10⁹ √v ≤ 1`, `v` the value of a least field, every
   plaquette of it is at a distance at most

       (6000 / L² + 10¹⁸ √v / L) √v

   from the unit. The smallness asked of `v` is free of the side `L`.

## From which hypotheses, and what supplies each

`L = 2 ^ k` and the smallness of the value of the least field. The value is at most the value of any
other field with its frames; `FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D` supplies one whose
value is a number times the action of the coarse field.

## The names that this module holds

`fine`; `neZero_fine`; `place`; `place_next`; `cast_val_succ`; `place_step`; `card_line_le`;
`sum_place_le`; `fld`; `unit_fld`; `fld_step`; `defect_fld`; `cost`; `cost_nonneg`; `pay_fld`;
`act`; `sum_cost_le`; `act_nonneg`; `near`; `near_nonneg`; `sum_near_le`; `near_le`; `hat`; `wt`;
`wn`; `hat_nonneg`; `hat_le`; `abs_hat_succ_sub_le`; `sum_hat`; `wt_nonneg`; `prod_erase_le`;
`prod_erase_nonneg`; `wt_eq`; `wt_le`; `wn_nonneg`; `wn_le`; `abs_wn_sub_wt_le`; `wt_tgt`;
`wn_last`; `wt_first`; `sum_wt`; `quats`; `line`; `norm_line`; `norm_quats`; `sweep`;
`sweep_nonneg`; `norm_line_sub_le`; `en_line_le`; `en_star_line_le`; `strip`; `strip_nonneg`;
`sum_sq_sweep_le`; `sum_strip_le`; `load`; `load_nonneg`; `sum_load_le`; `noise`; `tilt`;
`noise_nonneg`; `inner_tilt`; `norm_tilt_sq`; `noise_le`; `inner_star_star`; `Framed`; `avg`;
`value`; `IsLeast`; `noises_nonneg`; `act_le_value`; `noises_le_value`; `hdeg`; `Tame`; `Calm`;
`tame_of_low`; `Tame.sqrt_size`; `Tame.split`; `load_le`; `sz_line`; `sz_star_line`; `sq_mul_load`;
`energy_ahead`; `energy_behind`; `link_algebra`; `calm_of_act`; `half_le_avg`; `frames_pay`;
`exists_quat`; `norm_exp_one`; `norm_exp_sub_one_le`; `norm_turned`; `star_eq_inv`; `inner_im`;
`move`; `u_move`; `u_move_zero`; `hasDerivAt_u`; `hasDerivAt_face`; `pairing_lap`;
`hasDerivAt_action`; `part`; `norm_part`; `part_move_zero`; `twist`; `hasDerivAt_part`;
`norm_part_move_sub_le`; `seed`; `bead`; `inner_bead`; `spread`; `pairing_spread`; `re_spread`;
`inner_avg_twist`; `tug`; `bend`; `tug_zero`; `act_move_zero`; `bend_zero`; `hasDerivAt_tug`;
`hasDerivAt_bend`; `norm_le_of_sum`; `sum_turns_le`; `exists_frames`; `wip_change`;
`sqrt_sz_mul_le`; `norm_tilt_le`; `norm_wip_le_of`; `link_expand`; `link_along`; `value_along`;
`slope`; `first_order`; `balance`; `remainder_le`; `norm_im_le'`; `rotate_im`; `star_mul_self_one`;
`mul_star_self_one`; `norm_carry_sub_le`; `sum_next`; `advance_spike`; `spike_zero`; `spike_add`;
`mass_sum_spike_le`; `sum_lines_le`; `shear`; `curlA`; `curlB`; `fld_ne`; `rise_spread`;
`norm_seed_le`; `norm_bead_le`; `norm_curlA_le`; `norm_shear_le`; `sum_triple`; `sum_shear_le`;
`mass_curlB_le`; `slope_sq_le`; `sum_noise_dir_le`; `norm_slope_le`; `sqrt_mass_curlB_le`;
`mass_half_sub_le`; `face_of_least`; `continuous_u`; `continuous_quats`; `continuous_line`;
`continuous_act`; `continuous_value`; `isClosed_framed`; `isCompact_framed`; `exists_isLeast`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every side `L = 2 ^ k` of the step, `k = 0`
included, every coarse field of SU(2). One block step above Wilson's action.

## The proof

A least field is compared with the fields `exp (τ Y) U` and frames of these near the old ones. The
derivative of the action is the pairing of `Y` with the force, the derivative of the noises at fixed
frames is the pairing with half of the spread current, and the frames give a term that is smaller by
the size of the field. The square norm of a frame's change is a number times `L` times the change of
the field on the lines of `L` links, so the remainder has the factor `1 / L`. The covariant curl of
the spread current gains `L ^ (-4)` from the weights: each link lies on `L³ · L` lines with weights
`L ^ (-4)`, and a difference of the weights gains `1 / L`. The statement on all plaquettes of a
field from its action and its force then gives the bound at every site.

## The constants at the values the hypotheses force

`10⁹ √v ≤ 1`, for every side. AGAINST THE QUANTITY IT STANDS BESIDE: a coarse plaquette of the size
`t` is the product of `L²` fine ones, so `t / L²` is the least size of the largest of them, and
`6000 √v / L²` is of this order in `L`; the second term is of the second order in the size of the
field and is below the first as soon as `√v ≤ 6 · 10 ^ (-15) / L`, and it is a power of `1/L` times
a square otherwise.

## The row

Root 2854 is the same clause for the stapled average, with the rate `1/2` a step in the largest
value; `TheFinestCurlOfAStapledChainIsNotOfTheOrderOfTheSquaredSpacing4D` shows that its rate is not
`1/4`. Here the average runs over a whole cube with smooth weights, the frames replace the gauge,
and the finest plaquettes have the order of the squared spacing, for the nonlinear functional of the
step.

## The controls

`V` constant one: the least value is zero and every plaquette is one. The forged claim leaves out
the term of the first order, `6000 / L²`: for a small coarse field the finest plaquettes are of the
first order in it, so the bound by the second order fails. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
finest plaquettes of the least field, for the second hypothesis of the end theorem of SU(2) (root
2935).
-/

set_option autoImplicit false

namespace Aperanton.LeastFieldOfAFramedStepOfAnySide4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face face_anti face_self)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne next_up up up_self up_ne up_zero next_up_self UnitField defect
    defect_nonneg run run_zero run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 norm_ladder_le_sum)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (mass_face_le_action)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.Klitys (plaqSum)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep

/-! ## Section 1. The fine torus over a coarse torus, and the cubes round the coarse sites -/

/-- The sides of the fine torus: `L` times the sides of the coarse one. -/
abbrev fine (L : ℕ) (Nc : Fin 4 → ℕ) : Fin 4 → ℕ := fun i ↦ L * Nc i

variable {L : ℕ} [NeZero L] {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)]

instance neZero_fine : ∀ i, NeZero (fine L Nc i) :=
  fun i ↦ ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne (Nc i))⟩

/-- The site of the fine torus at `v` in the cube round the coarse site `y`, whose centre is at
    `v = (L, L, L, L)`. -/
def place (y : Site4D Nc) (v : Fin 4 → ℤ) : Site4D (fine L Nc) :=
  fun i ↦ (((L * (y i).val : ℕ) : ℤ) + v i - L : ℤ)

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem place_next (y : Site4D Nc) (v : Fin 4 → ℤ) (μ : Fin 4) :
    place (L := L) y (next v μ) = place y v + unitStep μ := by
  funext i
  by_cases h : i = μ
  · rw [h]
    change ((((L * (y μ).val : ℕ) : ℤ) + next v μ μ - L : ℤ) : ZMod (L * Nc μ)) =
      (((L * (y μ).val : ℕ) : ℤ) + v μ - L : ℤ) + (unitStep μ : Site4D (fine L Nc)) μ
    rw [next_self, unitStep, Pi.single_eq_same]
    push_cast
    ring
  · change ((((L * (y i).val : ℕ) : ℤ) + next v μ i - L : ℤ) : ZMod (L * Nc i)) =
      (((L * (y i).val : ℕ) : ℤ) + v i - L : ℤ) + (unitStep μ : Site4D (fine L Nc)) i
    rw [next_ne _ h, unitStep, Pi.single_eq_of_ne h, add_zero]

omit [NeZero L] in
theorem cast_val_succ (n : ℕ) [NeZero n] (a : ZMod n) :
    ((L * (a + 1).val : ℕ) : ZMod (L * n)) = ((L * a.val : ℕ) : ZMod (L * n)) + L := by
  have h1 : (a + 1).val ≡ a.val + 1 [MOD n] := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
    exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).add_left _)
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1.mul_left' L)
  rw [h2]
  push_cast
  ring

omit [NeZero L] in
/-- One step on the coarse torus is `L` steps on the fine one. -/
theorem place_step (y : Site4D Nc) (ν : Fin 4) (v : Fin 4 → ℤ) :
    place (L := L) (y + unitStep ν) v = place y (up v ν L) := by
  funext i
  by_cases h : i = ν
  · rw [h]
    change ((((L * ((y + unitStep ν : Site4D Nc) ν).val : ℕ) : ℤ) + v ν - L : ℤ) :
      ZMod (L * Nc ν)) =
      (((L * (y ν).val : ℕ) : ℤ) + up v ν L ν - L : ℤ)
    have e : (y + unitStep ν : Site4D Nc) ν = y ν + 1 := by
      rw [Pi.add_apply, unitStep, Pi.single_eq_same]
    have h1 := cast_val_succ (L := L) (Nc ν) (y ν)
    rw [e, up_self]
    push_cast at h1 ⊢
    rw [h1]
    ring
  · change ((((L * ((y + unitStep ν : Site4D Nc) i).val : ℕ) : ℤ) + v i - L : ℤ) :
      ZMod (L * Nc i)) =
      (((L * (y i).val : ℕ) : ℤ) + up v ν L i - L : ℤ)
    have e : (y + unitStep ν : Site4D Nc) i = y i := by
      rw [Pi.add_apply, unitStep, Pi.single_eq_of_ne h, add_zero]
    rw [e, up_ne _ _ h]

/-- In one direction a site of the fine torus is met at most `q` times by the lines of `q L` sites
    at the coarse sites. -/
theorem card_line_le {n : ℕ} [NeZero n] (q : ℕ) (t : ℤ) (x : ZMod (L * n)) :
    #{p : ZMod n × Fin (q * L) |
      (((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t) - L : ℤ) = x} ≤ q := by
  have hL : 0 < L := NeZero.pos L
  have h := card_le_card_of_injOn (s := {p : ZMod n × Fin (q * L) |
      (((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t) - L : ℤ) = x}) (t := range q)
      (fun p ↦ p.2.val / L) (fun p _ ↦ ?_) ?_
  · rwa [card_range] at h
  · rw [coe_range, Set.mem_Iio]
    exact (Nat.div_lt_iff_lt_mul hL).mpr p.2.isLt
  · intro p hp p' hp' hpp
    have h1 := (mem_filter.mp (mem_coe.mp hp)).2
    have h2 := (mem_filter.mp (mem_coe.mp hp')).2
    have h3 : p.2.val / L = p'.2.val / L := hpp
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h1.trans h2.symm)
    simp only [Nat.cast_mul] at hk
    have h4 : p.2.val ≡ p'.2.val [MOD L] := by
      refine (Nat.modEq_iff_dvd).mpr ⟨n * k - p'.1.val + p.1.val, ?_⟩
      linear_combination hk
    have h4' : p.2.val % L = p'.2.val % L := h4
    have h5 : p.2.val = p'.2.val := by
      rw [← Nat.div_add_mod p.2.val L, ← Nat.div_add_mod p'.2.val L, h3, h4']
    have h6 : p.1.val ≡ p'.1.val [MOD n] := by
      refine (Nat.modEq_iff_dvd).mpr ⟨k, ?_⟩
      have h7 : (L : ℤ) * ((p'.1.val : ℤ) - p.1.val) = L * (n * k) := by
        have h8 : (p.2.val : ℤ) = p'.2.val := by exact_mod_cast h5
        linear_combination hk + h8
      exact mul_left_cancel₀ (by exact_mod_cast hL.ne') h7
    have h7 : p.1.val = p'.1.val := by
      have h8 := Nat.mod_eq_of_lt (ZMod.val_lt p.1)
      have h9 := Nat.mod_eq_of_lt (ZMod.val_lt p'.1)
      rw [← h8, ← h9]
      exact h6
    exact Prod.ext (ZMod.val_injective n h7) (Fin.ext h5)

/-- **COUNTING.** The sums of a nonnegative function over the cubes of `q L` sites a side at all
    coarse sites, moved by any vector, add up to at most `q ^ 4` times its sum over the torus. -/
theorem sum_place_le (q : ℕ) (t : Fin 4 → ℤ) {F : Site4D (fine L Nc) → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ y : Site4D Nc, ∑ w : Fin 4 → Fin (q * L), F (place y fun i ↦ ((w i).val : ℤ) + t i) ≤
      (q : ℝ) ^ 4 * ∑ x, F x := by
  set Ψ : Site4D Nc × (Fin 4 → Fin (q * L)) → Site4D (fine L Nc) :=
    fun p ↦ place p.1 fun i ↦ ((p.2 i).val : ℤ) + t i with hΨ
  have hcard : ∀ x, #{p | Ψ p = x} ≤ q ^ 4 := by
    intro x
    have h := card_le_card_of_injOn (s := {p | Ψ p = x})
      (t := Fintype.piFinset fun i ↦ ({p : ZMod (Nc i) × Fin (q * L) |
        (((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t i) - L : ℤ) = x i} :
          Finset (ZMod (Nc i) × Fin (q * L))))
      (fun p i ↦ (p.1 i, p.2 i)) (fun p hp ↦ ?_) ?_
    · refine h.trans ?_
      rw [Fintype.card_piFinset]
      calc ∏ i, #{p : ZMod (Nc i) × Fin (q * L) |
            (((L * p.1.val : ℕ) : ℤ) + ((p.2.val : ℤ) + t i) - L : ℤ) = x i} ≤ ∏ _i : Fin 4, q :=
            prod_le_prod fun i _ ↦ card_line_le q (t i) (x i)
        _ = q ^ 4 := by rw [prod_const, card_univ, Fintype.card_fin]
    · rw [mem_coe, Fintype.mem_piFinset]
      intro i
      rw [mem_filter]
      exact ⟨mem_univ _, congrFun (mem_filter.mp (mem_coe.mp hp)).2 i⟩
    · intro p _ p' _ h
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · exact congrArg Prod.fst (congrFun h i)
      · exact congrArg Prod.snd (congrFun h i)
  calc ∑ y : Site4D Nc, ∑ w : Fin 4 → Fin (q * L), F (place y fun i ↦ ((w i).val : ℤ) + t i)
      = ∑ p, F (Ψ p) := (Fintype.sum_prod_type fun p ↦ F (Ψ p)).symm
    _ = ∑ x, ∑ p ∈ univ.filter (fun p ↦ Ψ p = x), F x := (sum_fiberwise' univ Ψ F).symm
    _ ≤ ∑ x, (q : ℝ) ^ 4 * F x := by
        refine sum_le_sum fun x _ ↦ ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x) (hF x)
    _ = _ := by rw [mul_sum]

/-! ## Section 2. A field of the fine torus round a coarse site -/

local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- The field round the coarse site `y`, as a field on the lattice. -/
def fld (U : Ω) (y : Site4D Nc) : Field4 := fun v μ ↦ u U μ (place y v)

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem unit_fld (U : Ω) (y : Site4D Nc) : UnitField (fld U y) := fun _ _ ↦ quat_unit _

omit [NeZero L] in
/-- The field round the neighbour is the field `L` links on. -/
theorem fld_step (U : Ω) (y : Site4D Nc) (ν : Fin 4) (v : Fin 4 → ℤ) (μ : Fin 4) :
    fld U (y + unitStep ν) v μ = fld U y (up v ν L) μ := by
  change u U μ (place (y + unitStep ν) v) = u U μ (place y (up v ν L))
  rw [place_step]

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem defect_fld (U : Ω) (y : Site4D Nc) (v : Fin 4 → ℤ) (k μ : Fin 4) :
    defect (fld U y) v k μ = ‖face U k μ (place y v)‖ := by
  change ‖u U k (place y v) * u U μ (place y (next v k)) -
    u U μ (place y v) * u U k (place y (next v μ))‖ = _
  rw [place_next, place_next]
  rfl

/-- The sum of the squares of all plaquettes at a site, in both orientations. -/
def cost (U : Ω) (x : Λ) : ℝ := ∑ k, ∑ μ, ‖face U k μ x‖ ^ 2

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem cost_nonneg (U : Ω) (x : Λ) : 0 ≤ cost U x :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem pay_fld (U : Ω) (y : Site4D Nc) (v : Fin 4 → ℤ) :
    pay (fld U y) v = cost U (place y v) := by
  unfold pay cost
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun μ _ ↦ by rw [defect_fld]

/-- Wilson's action: the sum over the plaquettes of the squared distance of the product round them
    from the unit. -/
def act (U : Ω) : ℝ := 12 * (Fintype.card Λ : ℝ) - plaqSum χ U

theorem sum_cost_le (U : Ω) : ∑ x, cost U x ≤ 16 * act U := by
  have h : ∑ x, cost U x = ∑ k : Fin 4, ∑ μ : Fin 4, mass (face U k μ) := by
    unfold cost mass
    rw [sum_comm]
    exact sum_congr rfl fun k _ ↦ sum_comm
  rw [h]
  calc ∑ k : Fin 4, ∑ μ : Fin 4, mass (face U k μ) ≤ ∑ _k : Fin 4, ∑ _μ : Fin 4, act U :=
        sum_le_sum fun k _ ↦ sum_le_sum fun μ _ ↦
          mass_face_le_action U k μ
    _ = 16 * act U := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem act_nonneg (U : Ω) : 0 ≤ act U := by
  have h1 := sum_cost_le U
  have h2 : 0 ≤ ∑ x, cost U x := sum_nonneg fun x _ ↦ cost_nonneg U x
  linarith

/-- The plaquettes round one coarse site. -/
def near (U : Ω) (y : Site4D Nc) : ℝ := ∑ w : Bx (2 * (2 * L)), pay (fld U y) (qt w)

omit [NeZero L] [∀ i, NeZero (Nc i)] in
theorem near_nonneg (U : Ω) (y : Site4D Nc) : 0 ≤ near U y := sum_nonneg fun _ _ ↦ pay_nonneg _ _

theorem sum_near_le (U : Ω) : ∑ y, near U y ≤ 4096 * act U := by
  have h1 := sum_place_le (L := L) (Nc := Nc) 4 (fun _ ↦ -((2 * L : ℕ) : ℤ))
    (F := cost U) (cost_nonneg U)
  have e : ∀ y, near U y = ∑ w : Fin 4 → Fin (4 * L),
      cost U (place y fun i ↦ ((w i).val : ℤ) + -((2 * L : ℕ) : ℤ)) := by
    intro y
    have h4 : 2 * (2 * L) = 4 * L := by ring
    unfold near
    simp only [pay_fld]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin 4 ↦ finCongr h4) _ _ fun w ↦
      congrArg (fun v ↦ cost U (place y v)) (funext fun i ↦ sub_eq_add_neg _ _)
  rw [sum_congr rfl fun y _ ↦ e y]
  refine h1.trans ?_
  have h2 := sum_cost_le U
  push_cast
  linarith

theorem near_le (U : Ω) (y : Site4D Nc) : near U y ≤ 4096 * act U :=
  (single_le_sum (fun y _ ↦ near_nonneg U y) (mem_univ y)).trans (sum_near_le U)

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face face_anti face_self)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_self next_ne next_up up up_self up_ne up_zero next_up_self UnitField defect
    defect_nonneg run run_zero run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 norm_ladder_le_sum)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

/-! ## Section 3. The weights -/

/-- The weight of a place of a line of `2 L` places: a hat with its top `1 / L` in the middle. -/
def hat (L c : ℕ) : ℝ := ((min c (2 * L - c) : ℕ) : ℝ) / (L : ℝ) ^ 2

/-- The weight of a site of a cube, the product of the weights of its places. -/
def wt (L : ℕ) (z : Bx (2 * L)) : ℝ := ∏ i, hat L (z i).val

/-- The weight of the next site in the direction `μ`, zero beyond the cube. -/
def wn (L : ℕ) (z : Bx (2 * L)) (μ : Fin 4) : ℝ :=
  hat L ((z μ).val + 1) * ∏ i ∈ univ.erase μ, hat L (z i).val

variable {L : ℕ}

theorem hat_nonneg (L c : ℕ) : 0 ≤ hat L c := by
  unfold hat
  positivity

theorem hat_le (hL : 0 < L) (c : ℕ) : hat L c ≤ 1 / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h : ((min c (2 * L - c) : ℕ) : ℝ) ≤ L := by
    have : min c (2 * L - c) ≤ L := by omega
    exact_mod_cast this
  rw [hat, div_le_div_iff₀ (pow_pos hL' 2) hL', one_mul, sq]
  exact mul_le_mul_of_nonneg_right h hL'.le

theorem abs_hat_succ_sub_le (L c : ℕ) : |hat L (c + 1) - hat L c| ≤ 1 / (L : ℝ) ^ 2 := by
  have h1 : ((min (c + 1) (2 * L - (c + 1)) : ℕ) : ℤ) - ((min c (2 * L - c) : ℕ) : ℤ) ≤ 1 := by
    omega
  have h2 : -1 ≤ ((min (c + 1) (2 * L - (c + 1)) : ℕ) : ℤ) - ((min c (2 * L - c) : ℕ) : ℤ) := by
    omega
  have h3 : |((min (c + 1) (2 * L - (c + 1)) : ℕ) : ℝ) - ((min c (2 * L - c) : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
  rw [hat, hat, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (L : ℝ))]
  exact div_le_div_of_nonneg_right h3 (sq_nonneg _)

theorem sum_hat (hL : 0 < L) : ∑ c : Fin (2 * L), hat L c.val = 1 := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h1 : ∑ c ∈ range (2 * L), min c (2 * L - c) = L * L := by
    rw [two_mul, sum_range_add, ← sum_add_distrib]
    have h2 : ∀ x ∈ range L, min x (L + L - x) + min (L + x) (L + L - (L + x)) = L := by
      intro x hx
      have := mem_range.mp hx
      omega
    rw [sum_congr rfl h2, sum_const, card_range, smul_eq_mul]
  have h3 : ∑ c : Fin (2 * L), hat L c.val =
      ((∑ c ∈ range (2 * L), min c (2 * L - c) : ℕ) : ℝ) / (L : ℝ) ^ 2 := by
    rw [Nat.cast_sum, sum_range, sum_div]
    rfl
  rw [h3, h1, Nat.cast_mul, ← sq]
  exact div_self (pow_ne_zero 2 hL')

theorem wt_nonneg (z : Bx (2 * L)) : 0 ≤ wt L z := prod_nonneg fun _ _ ↦ hat_nonneg _ _

theorem prod_erase_le (hL : 0 < L) (z : Bx (2 * L)) (μ : Fin 4) :
    ∏ i ∈ univ.erase μ, hat L (z i).val ≤ (1 / (L : ℝ)) ^ 3 := by
  calc ∏ i ∈ univ.erase μ, hat L (z i).val ≤ ∏ _i ∈ univ.erase μ, 1 / (L : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ hat_nonneg _ _) fun _ _ ↦ hat_le hL _
    _ = (1 / (L : ℝ)) ^ 3 := by
        rw [prod_const, card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]

theorem prod_erase_nonneg (z : Bx (2 * L)) (μ : Fin 4) :
    0 ≤ ∏ i ∈ univ.erase μ, hat L (z i).val := prod_nonneg fun _ _ ↦ hat_nonneg _ _

theorem wt_eq (z : Bx (2 * L)) (μ : Fin 4) :
    wt L z = hat L (z μ).val * ∏ i ∈ univ.erase μ, hat L (z i).val :=
  (mul_prod_erase univ (fun i ↦ hat L (z i).val) (mem_univ μ)).symm

theorem wt_le (hL : 0 < L) (z : Bx (2 * L)) : wt L z ≤ 1 / (L : ℝ) ^ 4 := by
  rw [wt_eq z 0]
  calc hat L (z 0).val * ∏ i ∈ univ.erase 0, hat L (z i).val ≤ 1 / L * (1 / (L : ℝ)) ^ 3 :=
        mul_le_mul (hat_le hL _) (prod_erase_le hL z 0) (prod_erase_nonneg z 0) (by positivity)
    _ = 1 / (L : ℝ) ^ 4 := by rw [← pow_succ', one_div_pow]

theorem wn_nonneg (z : Bx (2 * L)) (μ : Fin 4) : 0 ≤ wn L z μ :=
  mul_nonneg (hat_nonneg _ _) (prod_erase_nonneg z μ)

theorem wn_le (hL : 0 < L) (z : Bx (2 * L)) (μ : Fin 4) : wn L z μ ≤ 1 / (L : ℝ) ^ 4 := by
  unfold wn
  calc hat L ((z μ).val + 1) * ∏ i ∈ univ.erase μ, hat L (z i).val ≤ 1 / L * (1 / (L : ℝ)) ^ 3 :=
        mul_le_mul (hat_le hL _) (prod_erase_le hL z μ) (prod_erase_nonneg z μ) (by positivity)
    _ = 1 / (L : ℝ) ^ 4 := by rw [← pow_succ', one_div_pow]

/-- The weights of neighbours differ by at most `1 / L ^ 5`. -/
theorem abs_wn_sub_wt_le (hL : 0 < L) (z : Bx (2 * L)) (μ : Fin 4) :
    |wn L z μ - wt L z| ≤ 1 / (L : ℝ) ^ 5 := by
  rw [wt_eq z μ, wn, ← sub_mul, abs_mul, abs_of_nonneg (prod_erase_nonneg z μ)]
  calc |hat L ((z μ).val + 1) - hat L (z μ).val| * ∏ i ∈ univ.erase μ, hat L (z i).val
      ≤ 1 / (L : ℝ) ^ 2 * (1 / (L : ℝ)) ^ 3 :=
        mul_le_mul (abs_hat_succ_sub_le L _) (prod_erase_le hL z μ) (prod_erase_nonneg z μ)
          (by positivity)
    _ = 1 / (L : ℝ) ^ 5 := by
        rw [one_div_pow, one_div_mul_one_div, ← pow_add]

theorem wt_tgt {z : Bx (2 * L)} {μ : Fin 4} (h : (z μ).val + 1 < 2 * L) :
    wt L ((boxNet (2 * L)).tgt (z, μ)) = wn L z μ := by
  rw [wt_eq _ μ, wn, tgt_eq, Function.update_self, sc_val, ite_eq_left h]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem wn_last {z : Bx (2 * L)} {μ : Fin 4} (h : ¬(z μ).val + 1 < 2 * L) : wn L z μ = 0 := by
  have e : (z μ).val + 1 = 2 * L := by
    have := (z μ).isLt
    omega
  rw [wn, e, hat, Nat.sub_self, Nat.min_zero, Nat.cast_zero, zero_div, zero_mul]

theorem wt_first {z : Bx (2 * L)} {μ : Fin 4} (h : (z μ).val = 0) : wt L z = 0 := by
  rw [wt_eq z μ, h, hat, Nat.zero_min, Nat.cast_zero, zero_div, zero_mul]

theorem sum_wt (hL : 0 < L) : ∑ z, wt L z = 1 := by
  have h := prod_univ_sum (fun _ : Fin 4 ↦ (univ : Finset (Fin (2 * L)))) fun _ c ↦ hat L c.val
  rw [Fintype.piFinset_univ] at h
  unfold wt
  rw [← h]
  simp only [sum_hat hL, prod_const_one]

/-! ## Section 4. Lines, and the energy of a mode carried along them -/

variable {Nc : Fin 4 → ℕ}
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- The quaternions of a field on the edges of the cube round the coarse site `y`. -/
def quats (U : Ω) (y : Site4D Nc) : Bx (2 * L) × Fin 4 → ℍ := bq (fld U y) (2 * L)

/-- The product along the line of `L` links in the direction `ν` from a site of the cube at `y` to
    the site at the same place in the cube at the neighbour of `y`. -/
def line (U : Ω) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) : ℍ := run (fld U y) (pt z) ν L

theorem norm_line (U : Ω) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) : ‖line U y ν z‖ = 1 :=
  norm_run (unit_fld U y) _ _ _

theorem norm_quats (U : Ω) (y : Site4D Nc) (p : Bx (2 * L) × Fin 4) : ‖quats U y p‖ = 1 :=
  norm_bq (unit_fld U y) p

/-- The plaquettes between a line and the next one in the direction `μ`. -/
def sweep (U : Ω) (y : Site4D Nc) (ν : Fin 4) (p : Bx (2 * L) × Fin 4) : ℝ :=
  ∑ s ∈ range L, defect (fld U y) (up (pt p.1) ν s) ν p.2

theorem sweep_nonneg (U : Ω) (y : Site4D Nc) (ν : Fin 4) (p : Bx (2 * L) × Fin 4) :
    0 ≤ sweep U y ν p := sum_nonneg fun _ _ ↦ defect_nonneg _ _ _ _

variable [∀ i, NeZero (Nc i)]

/-- What a line and the next one differ by. -/
theorem norm_line_sub_le (U : Ω) (y : Site4D Nc) (ν : Fin 4) {z : Bx (2 * L)} {μ : Fin 4}
    (h : (z μ).val + 1 < 2 * L) :
    ‖line U y ν z * quats U (y + unitStep ν) (z, μ) -
      quats U y (z, μ) * line U y ν ((boxNet (2 * L)).tgt (z, μ))‖ ≤ sweep U y ν (z, μ) := by
  have h1 := norm_ladder_le_sum (unit_fld U y) (pt z) ν μ L
  have e1 : quats U (y + unitStep ν) (z, μ) = fld U y (up (pt z) ν L) μ :=
    (ite_eq_left h).trans (fld_step U y ν (pt z) μ)
  have e2 : quats U y (z, μ) = fld U y (pt z) μ := ite_eq_left h
  rw [e1, e2, line, line, pt_tgt h]
  exact h1

/-- **THE ENERGY OF A FUNCTION CARRIED ALONG THE LINES** to the cube before. -/
theorem en_line_le (U : Ω) (y : Site4D Nc) (ν : Fin 4) {φ : Bx (2 * L) → ℍ} {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) :
    en (boxNet (2 * L)) (quats U y) (fun z ↦ line U y ν z * φ z) ≤
      2 * en (boxNet (2 * L)) (quats U (y + unitStep ν)) φ +
        2 * C ^ 2 * ∑ p, sweep U y ν p ^ 2 := by
  rw [en, en, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  obtain ⟨z, μ⟩ := p
  have hs := sweep_nonneg U y ν (z, μ)
  by_cases h : (z μ).val + 1 < 2 * L
  · set z' := (boxNet (2 * L)).tgt (z, μ) with hz'
    have e : dl (boxNet (2 * L)) (quats U y) (fun z ↦ line U y ν z * φ z) (z, μ) =
        line U y ν z * dl (boxNet (2 * L)) (quats U (y + unitStep ν)) φ (z, μ) -
          (line U y ν z * quats U (y + unitStep ν) (z, μ) -
            quats U y (z, μ) * line U y ν z') * φ z' := by
      change quats U y (z, μ) * (line U y ν z' * φ z') - line U y ν z * φ z =
        line U y ν z * (quats U (y + unitStep ν) (z, μ) * φ z' - φ z) -
          (line U y ν z * quats U (y + unitStep ν) (z, μ) -
            quats U y (z, μ) * line U y ν z') * φ z'
      noncomm_ring
    have h1 : ‖dl (boxNet (2 * L)) (quats U y) (fun z ↦ line U y ν z * φ z) (z, μ)‖ ≤
        ‖dl (boxNet (2 * L)) (quats U (y + unitStep ν)) φ (z, μ)‖ + sweep U y ν (z, μ) * C := by
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_mul, norm_line, one_mul]
      · rw [norm_mul]
        exact mul_le_mul (norm_line_sub_le U y ν h) (hC _) (norm_nonneg _) hs
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖dl (boxNet (2 * L)) (quats U (y + unitStep ν)) φ (z, μ)‖ -
      sweep U y ν (z, μ) * C)]
  · have e : dl (boxNet (2 * L)) (quats U y) (fun z ↦ line U y ν z * φ z) (z, μ) = 0 := by
      have e1 : quats U y (z, μ) = 1 := ite_eq_right h
      change quats U y (z, μ) * (line U y ν ((boxNet (2 * L)).tgt (z, μ)) *
        φ ((boxNet (2 * L)).tgt (z, μ))) - line U y ν z * φ z = 0
      rw [e1, tgt_last h, one_mul, sub_self]
    rw [e, norm_zero, zero_pow two_ne_zero]
    positivity

/-- **THE SAME IN THE OTHER DIRECTION**: a function carried along the lines to the cube after. -/
theorem en_star_line_le (U : Ω) (y : Site4D Nc) (ν : Fin 4) {φ : Bx (2 * L) → ℍ} {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) :
    en (boxNet (2 * L)) (quats U (y + unitStep ν)) (fun z ↦ star (line U y ν z) * φ z) ≤
      2 * en (boxNet (2 * L)) (quats U y) φ + 2 * C ^ 2 * ∑ p, sweep U y ν p ^ 2 := by
  rw [en, en, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  obtain ⟨z, μ⟩ := p
  have hs := sweep_nonneg U y ν (z, μ)
  by_cases h : (z μ).val + 1 < 2 * L
  · set z' := (boxNet (2 * L)).tgt (z, μ) with hz'
    have q1 : star (line U y ν z) * line U y ν z = 1 := by
      rw [star_mul_self', norm_line]
      simp
    have q2 : line U y ν z' * star (line U y ν z') = 1 := by
      rw [mul_star_self', norm_line]
      simp
    have e : dl (boxNet (2 * L)) (quats U (y + unitStep ν)) (fun z ↦ star (line U y ν z) * φ z)
        (z, μ) = star (line U y ν z) * dl (boxNet (2 * L)) (quats U y) φ (z, μ) +
          star (line U y ν z) * (line U y ν z * quats U (y + unitStep ν) (z, μ) -
            quats U y (z, μ) * line U y ν z') * star (line U y ν z') * φ z' := by
      change quats U (y + unitStep ν) (z, μ) * (star (line U y ν z') * φ z') -
          star (line U y ν z) * φ z =
        star (line U y ν z) * (quats U y (z, μ) * φ z' - φ z) +
          star (line U y ν z) * (line U y ν z * quats U (y + unitStep ν) (z, μ) -
            quats U y (z, μ) * line U y ν z') * star (line U y ν z') * φ z'
      have q3 : star (line U y ν z) * (line U y ν z * quats U (y + unitStep ν) (z, μ) -
            quats U y (z, μ) * line U y ν z') * star (line U y ν z') =
          (star (line U y ν z) * line U y ν z) * quats U (y + unitStep ν) (z, μ) *
              star (line U y ν z') -
            star (line U y ν z) * quats U y (z, μ) * (line U y ν z' * star (line U y ν z')) := by
        noncomm_ring
      rw [q3, q1, q2]
      noncomm_ring
    have h1 : ‖dl (boxNet (2 * L)) (quats U (y + unitStep ν))
        (fun z ↦ star (line U y ν z) * φ z) (z, μ)‖ ≤
        ‖dl (boxNet (2 * L)) (quats U y) φ (z, μ)‖ + sweep U y ν (z, μ) * C := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_mul, norm_star, norm_line, one_mul]
      · rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_line, norm_line, one_mul,
          mul_one]
        exact mul_le_mul (norm_line_sub_le U y ν h) (hC _) (norm_nonneg _) hs
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖dl (boxNet (2 * L)) (quats U y) φ (z, μ)‖ - sweep U y ν (z, μ) * C)]
  · have e : dl (boxNet (2 * L)) (quats U (y + unitStep ν)) (fun z ↦ star (line U y ν z) * φ z)
        (z, μ) = 0 := by
      have e1 : quats U (y + unitStep ν) (z, μ) = 1 := ite_eq_right h
      change quats U (y + unitStep ν) (z, μ) * (star (line U y ν ((boxNet (2 * L)).tgt (z, μ))) *
        φ ((boxNet (2 * L)).tgt (z, μ))) - star (line U y ν z) * φ z = 0
      rw [e1, tgt_last h, one_mul, sub_self]
    rw [e, norm_zero, zero_pow two_ne_zero]
    positivity

/-- The plaquettes round the lines from the cube at `y` in the direction `ν`. -/
def strip (U : Ω) (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  ∑ z : Bx (2 * L), ∑ s ∈ range L, pay (fld U y) (up (pt z) ν s)

omit [∀ i, NeZero (Nc i)] in
theorem strip_nonneg (U : Ω) (y : Site4D Nc) (ν : Fin 4) : 0 ≤ strip U y ν :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pay_nonneg _ _

omit [∀ i, NeZero (Nc i)] in
theorem sum_sq_sweep_le (U : Ω) (y : Site4D Nc) (ν : Fin 4) :
    ∑ p, sweep U y ν p ^ 2 ≤ L * strip U y ν := by
  rw [Fintype.sum_prod_type, strip, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  have h1 : ∀ μ, sweep U y ν (z, μ) ^ 2 ≤
      L * ∑ s ∈ range L, defect (fld U y) (up (pt z) ν s) ν μ ^ 2 := by
    intro μ
    have := sq_sum_le_card_mul_sum_sq (s := range L)
      (f := fun s ↦ defect (fld U y) (up (pt z) ν s) ν μ)
    rwa [card_range] at this
  refine (sum_le_sum fun μ _ ↦ h1 μ).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ ↦ ?_) (Nat.cast_nonneg _)
  exact single_le_sum (f := fun k ↦ ∑ μ, defect (fld U y) (up (pt z) ν s) k μ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)

variable [NeZero L]

theorem sum_strip_le (U : Ω) (ν : Fin 4) : ∑ y, strip U y ν ≤ 256 * L * act U := by
  have h1 : ∀ s : ℕ, ∑ y : Site4D Nc, ∑ z : Bx (2 * L), pay (fld U y) (up (pt z) ν s) ≤
      256 * act U := by
    intro s
    have h2 := sum_place_le (L := L) (Nc := Nc) 2 (Pi.single ν (s : ℤ)) (F := cost U)
      (cost_nonneg U)
    have h3 := sum_cost_le U
    have e : ∑ y : Site4D Nc, ∑ z : Bx (2 * L), pay (fld U y) (up (pt z) ν s) =
        ∑ y : Site4D Nc, ∑ w : Fin 4 → Fin (2 * L), cost U (place y fun i ↦
          ((w i).val : ℤ) + (Pi.single ν (s : ℤ) : Fin 4 → ℤ) i) :=
      sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ pay_fld U y _
    rw [e]
    refine h2.trans ?_
    push_cast
    linarith
  calc ∑ y, strip U y ν = ∑ s ∈ range L, ∑ y : Site4D Nc, ∑ z : Bx (2 * L),
        pay (fld U y) (up (pt z) ν s) := by
        unfold strip
        exact (sum_congr rfl fun y _ ↦ sum_comm).trans sum_comm
    _ ≤ ∑ _s ∈ range L, 256 * act U := sum_le_sum fun s _ ↦ h1 s
    _ = 256 * L * act U := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- What is near a coarse link. -/
def load (U : Ω) (y : Site4D Nc) (ν : Fin 4) : ℝ :=
  672 * (near U y + near U (y + unitStep ν)) + 18 / L * strip U y ν

omit [∀ i, NeZero (Nc i)] in
omit [NeZero L] in
theorem load_nonneg (U : Ω) (y : Site4D Nc) (ν : Fin 4) : 0 ≤ load U y ν := by
  have h1 := near_nonneg U y
  have h2 := near_nonneg U (y + unitStep ν)
  have h3 := strip_nonneg U y ν
  unfold load
  positivity

theorem sum_load_le (U : Ω) : ∑ y, ∑ ν, load U y ν ≤ 23000000 * act U := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 := sum_near_le U
  have h2 : ∀ ν : Fin 4, ∑ y : Site4D Nc, near U (y + unitStep ν) = ∑ y, near U y :=
    fun ν ↦ Equiv.sum_comp (Equiv.addRight (unitStep ν)) (near U)
  have h3 : ∀ ν : Fin 4, ∑ y, load U y ν ≤ 5600000 * act U := by
    intro ν
    have h4 := sum_strip_le U ν
    have h5 : ∑ y, load U y ν = 672 * (∑ y, near U y + ∑ y, near U y) +
        18 / L * ∑ y, strip U y ν := by
      unfold load
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, h2]
    have h6 : 18 / (L : ℝ) * ∑ y, strip U y ν ≤ 18 / L * (256 * L * act U) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h7 : 18 / (L : ℝ) * (256 * L * act U) = 4608 * act U := by
      rw [div_mul_eq_mul_div, div_eq_iff hL.ne']
      ring
    have h8 := act_nonneg U
    rw [h5]
    linarith
  rw [sum_comm]
  calc ∑ ν, ∑ y, load U y ν ≤ ∑ _ν : Fin 4, 5600000 * act U := sum_le_sum fun ν _ ↦ h3 ν
    _ ≤ 23000000 * act U := by
        have h8 := act_nonneg U
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (UnitField)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

/-! ## Section 5. The step: frames, averages, noises, and the functional -/

section Noise

/-- The noise of a unit quaternion `v` against a mean `M`: `2 (‖M‖ - Re (M* v))`. -/
def noise (M v : ℍ) : ℝ := 2 * (‖M‖ - inner ℝ M v)

/-- Half the gradient of the noise at the mean `M`. -/
def tilt (M v : ℍ) : ℍ := ‖M‖⁻¹ • M - v

theorem noise_nonneg {v : ℍ} (hv : ‖v‖ = 1) (M : ℍ) : 0 ≤ noise M v := by
  have := real_inner_le_norm M v
  rw [hv, mul_one] at this
  unfold noise
  linarith

theorem inner_tilt {M : ℍ} (hM : 0 < ‖M‖) (v : ℍ) : inner ℝ (tilt M v) M = noise M v / 2 := by
  rw [tilt, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm M v,
    noise, sq, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  ring

theorem norm_tilt_sq {M v : ℍ} (hv : ‖v‖ = 1) (hM : 1 / 2 ≤ ‖M‖) :
    ‖tilt M v‖ ^ 2 ≤ 2 * noise M v := by
  have hM0 : 0 < ‖M‖ := by linarith
  have h1 : ‖tilt M v‖ ^ 2 = ‖M‖⁻¹ * noise M v := by
    rw [tilt, norm_sub_sq_real, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hM0.ne', hv,
      real_inner_smul_left, noise]
    have : ‖M‖⁻¹ * (2 * (‖M‖ - inner ℝ M v)) = 2 * (‖M‖⁻¹ * ‖M‖) - 2 * (‖M‖⁻¹ * inner ℝ M v) := by
      ring
    rw [this, inv_mul_cancel₀ hM0.ne']
    ring
  have h2 : ‖M‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hM0 (by norm_num)]
    linarith
  rw [h1]
  exact mul_le_mul_of_nonneg_right h2 (noise_nonneg hv M)

/-- The noise at another mean, from the gradient. -/
theorem noise_le {M : ℍ} (hM : 1 / 2 ≤ ‖M‖) (M' v : ℍ) :
    noise M' v ≤ noise M v + 2 * inner ℝ (tilt M v) (M' - M) + 2 * ‖M' - M‖ ^ 2 := by
  have hM0 : 0 < ‖M‖ := by linarith
  have h1 : ‖M'‖ ^ 2 = ‖M‖ ^ 2 + 2 * inner ℝ M (M' - M) + ‖M' - M‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h2 : ‖M‖ * ‖M'‖ ≤ ‖M‖ ^ 2 + inner ℝ M (M' - M) + ‖M' - M‖ ^ 2 / 2 := by
    nlinarith [sq_nonneg (‖M‖ - ‖M'‖)]
  have h3 : ‖M'‖ ≤ ‖M‖ + ‖M‖⁻¹ * inner ℝ M (M' - M) + ‖M' - M‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hM0
    have h4 : ‖M‖ * (‖M‖ + ‖M‖⁻¹ * inner ℝ M (M' - M) + ‖M' - M‖ ^ 2) =
        ‖M‖ ^ 2 + ‖M‖ * ‖M‖⁻¹ * inner ℝ M (M' - M) + ‖M‖ * ‖M' - M‖ ^ 2 := by ring
    rw [h4, mul_inv_cancel₀ hM0.ne', one_mul]
    have h5 := mul_le_mul_of_nonneg_right hM (sq_nonneg ‖M' - M‖)
    linarith
  have h6 : inner ℝ (tilt M v) (M' - M) =
      ‖M‖⁻¹ * inner ℝ M (M' - M) - (inner ℝ M' v - inner ℝ M v) := by
    rw [tilt, inner_sub_left, real_inner_smul_left, ← inner_sub_left, real_inner_comm (M' - M) v]
  rw [noise, noise, h6]
  linarith

theorem inner_star_star (x y : ℍ) : inner ℝ (star x) (star y) = inner ℝ x y := by
  rw [inner_eq_re, star_star, ← inner_eq_re']

end Noise

variable {L : ℕ} {Nc : Fin 4 → ℕ}
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- Every frame is a lowest covariant mode of the field in its cube. -/
def Framed (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) : Prop :=
  ∀ y, IsLow (boxNet (2 * L)) (quats U y) (φ y)

/-- **THE FRAMED AVERAGE**: the products along the lines of `L` links that start in the cube at `y`,
    read in the frames of both ends, with the weights of the starts. -/
def avg (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc) (ν : Fin 4) : ℍ :=
  wip (wt L) (φ y) fun z ↦ line U y ν z * φ (y + unitStep ν) z

variable [∀ i, NeZero (Nc i)] [NeZero L]

/-- **THE FUNCTIONAL OF THE STEP** over the coarse field `V`: Wilson's action of the fine field and
    the noises of the coarse links against the framed averages. -/
def value (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) : ℝ :=
  act U + ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν)))

/-- **THE LEAST FIELD OF THE STEP** over the coarse field `V`, with its frames. -/
def IsLeast (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) : Prop :=
  Framed U φ ∧ ∀ (U' : Ω) (φ' : Site4D Nc → Bx (2 * L) → ℍ),
    Framed U' φ' → value V U φ ≤ value V U' φ'

omit [NeZero L] in
theorem noises_nonneg (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) :
    0 ≤ ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ noise_nonneg (quat_unit _) _

theorem act_le_value (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) :
    act U ≤ value V U φ := le_add_of_nonneg_right (noises_nonneg V U φ)

theorem noises_le_value (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) :
    ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) ≤ value V U φ :=
  le_add_of_nonneg_left (act_nonneg U)

/-! ## Section 6. The frames of a field of small action -/

omit [NeZero L] in
theorem hdeg (η : Bx (2 * L) → ℍ) :
    ∑ p, ‖η ((boxNet (2 * L)).src p)‖ ^ 2 ≤ 4 * sz η := (sum_src_sq η).le

/-- What is known of the frame in the cube at a coarse site. -/
structure Tame (U : Ω) (y : Site4D Nc) (φ : Bx (2 * L) → ℍ) : Prop where
  low : IsLow (boxNet (2 * L)) (quats U y) φ
  size : sz φ = 16 * (L : ℝ) ^ 4
  three : ∀ z, ‖φ z‖ ≤ 3
  gap : ∀ η, hip φ η = 0 → sz η ≤ 144 * (L : ℝ) ^ 2 * en (boxNet (2 * L)) (quats U y) η
  energy : en (boxNet (2 * L)) (quats U y) φ ≤ 336 * (L : ℝ) ^ 2 * near U y
  mean : 3 / 4 ≤ ∑ z, wt L z * ‖φ z‖ ^ 2

/-- **A CALM FIELD**: the sums of the squares of its plaquettes near every coarse site and every
    coarse link are small. -/
structure Calm (U : Ω) : Prop where
  sites : ∀ y : Site4D Nc, near U y ≤ 1 / 1000000000
  links : ∀ (y : Site4D Nc) (ν : Fin 4), load U y ν ≤ 1 / 100000

omit [∀ (i : Fin 4), NeZero (Nc i)] in
/-- **THE FRAMES OF A CALM FIELD** on a fine torus over any coarse one. -/
theorem tame_of_low {k : ℕ} (hk : L = 2 ^ k) {U : Ω} (hU : Calm U) {y : Site4D Nc}
    {φ : Bx (2 * L) → ℍ} (h : IsLow (boxNet (2 * L)) (quats U y) φ) : Tame U y φ := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : 0 < 2 * L := by omega
  have hn0 := near_nonneg U y
  have hc : ((2 * L : ℕ) : ℝ) = 2 * L := by push_cast; ring
  have ha := norm_quats U y
  have h1 : sz φ = ((2 * L : ℕ) : ℝ) ^ 4 := h.1.trans (card_box (2 * L))
  have hen : en (boxNet (2 * L)) (quats U y) φ ≤ 336 * (L : ℝ) ^ 2 * near U y := by
    refine (h.en_le_pay hm (unit_fld U y)).trans (le_of_eq ?_)
    rw [hc]
    change 84 * (2 * (L : ℝ)) ^ 2 * near U y = _
    ring
  have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have hn1 := hU.sites y
  have he1 : en (boxNet (2 * L)) (quats U y) φ ≤ ((2 * L : ℕ) : ℝ) ^ 2 / 4096 := by
    refine hen.trans ?_
    have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 336 * (L : ℝ) ^ 2)
    rw [hc]
    linarith
  have he2 : en (boxNet (2 * L)) (quats U y) φ ≤ ((2 * L : ℕ) : ℝ) ^ 2 / 36 := by
    refine he1.trans ?_
    have h2 : 0 ≤ ((2 * L : ℕ) : ℝ) ^ 2 := sq_nonneg _
    linarith
  have h3 : ∀ z, ‖φ z‖ ≤ 3 := h.le_three (k := k + 2) (by rw [hk]; ring) ha he1
  refine ⟨h, ?_, h3, fun η hη ↦ ?_, hen, ?_⟩
  · rw [h1, hc]
    ring
  · refine (Aperanton.LowestCovariantModesOfACube4D.gap hm ha h1 he2 η hη).trans (le_of_eq ?_)
    rw [hc]
    ring
  · have t1 := sum_abs_sq_sub_one_le hm ha h1 h3
    have t2 : √(en (boxNet (2 * L)) (quats U y) φ) ≤ L * (1 / 1000) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hen.trans ?_⟩
      have := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 336 * (L : ℝ) ^ 2)
      linarith
    have t3 : ∑ z, |‖φ z‖ ^ 2 - 1| ≤ (L : ℝ) ^ 4 / 10 := by
      refine t1.trans ?_
      rw [hc]
      calc 12 * (2 * (L : ℝ)) ^ 3 * √(en (boxNet (2 * L)) (quats U y) φ)
          ≤ 12 * (2 * (L : ℝ)) ^ 3 * (L * (1 / 1000)) :=
            mul_le_mul_of_nonneg_left t2 (by positivity)
        _ = 96 / 1000 * (L : ℝ) ^ 4 := by ring
        _ ≤ (L : ℝ) ^ 4 / 10 := by
            have : 0 ≤ (L : ℝ) ^ 4 := by positivity
            linarith
    have t4 : |∑ z, wt L z * ‖φ z‖ ^ 2 - 1| ≤ 1 / 10 := by
      have e : ∑ z, wt L z * ‖φ z‖ ^ 2 - 1 = ∑ z, wt L z * (‖φ z‖ ^ 2 - 1) := by
        calc ∑ z, wt L z * ‖φ z‖ ^ 2 - 1 = ∑ z, wt L z * ‖φ z‖ ^ 2 - ∑ z, wt L z := by
              rw [sum_wt hL]
          _ = _ := by
              rw [← sum_sub_distrib]
              exact sum_congr rfl fun z _ ↦ by ring
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z, |wt L z * (‖φ z‖ ^ 2 - 1)| ≤ ∑ z, 1 / (L : ℝ) ^ 4 * |‖φ z‖ ^ 2 - 1| :=
            sum_le_sum fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (wt_nonneg z)]
              exact mul_le_mul_of_nonneg_right (wt_le hL z) (abs_nonneg _)
        _ = 1 / (L : ℝ) ^ 4 * ∑ z, |‖φ z‖ ^ 2 - 1| := by rw [mul_sum]
        _ ≤ 1 / (L : ℝ) ^ 4 * ((L : ℝ) ^ 4 / 10) :=
            mul_le_mul_of_nonneg_left t3 (by positivity)
        _ = 1 / 10 * ((L : ℝ) ^ 4 / (L : ℝ) ^ 4) := by ring
        _ = 1 / 10 := by rw [div_self (pow_ne_zero 4 hL'.ne'), mul_one]
    have := (abs_le.mp t4).1
    linarith

omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
theorem Tame.sqrt_size {U : Ω} {y : Site4D Nc} {φ : Bx (2 * L) → ℍ} (h : Tame U y φ) :
    √(sz φ) = 4 * (L : ℝ) ^ 2 := by
  rw [h.size, show 16 * (L : ℝ) ^ 4 = (4 * (L : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

omit [∀ (i : Fin 4), NeZero (Nc i)] in
/-- A function on the cube with the size of a frame and an energy at most `L² e` is a right multiple
    of the frame plus a function whose square norm is at most `12 L² √e`. -/
theorem Tame.split {U : Ω} {y : Site4D Nc} {φ : Bx (2 * L) → ℍ} (h : Tame U y φ)
    {ω : Bx (2 * L) → ℍ} (hω : sz ω = 16 * (L : ℝ) ^ 4) {e : ℝ} (he0 : 0 ≤ e)
    (he : en (boxNet (2 * L)) (quats U y) ω ≤ (L : ℝ) ^ 2 * e) (he1 : e ≤ 1 / 100000) :
    ∃ β : ℍ, ∃ ξ : Bx (2 * L) → ℍ, ω = (fun z ↦ φ z * β + ξ z) ∧
      √(sz ξ) ≤ 12 * (L : ℝ) ^ 2 * √e ∧ 1 / 2 ≤ ‖wip (wt L) φ ω‖ := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hs0 : 0 < sz φ := by rw [h.size]; positivity
  obtain ⟨β, ξ, hξ, hβ⟩ := exists_split hs0 ω
  have h1 : en (boxNet (2 * L)) (quats U y) ω =
      ‖β‖ ^ 2 * en (boxNet (2 * L)) (quats U y) φ + en (boxNet (2 * L)) (quats U y) ξ := by
    rw [hβ]
    exact h.low.en_split hξ β
  have h2 : sz ω = ‖β‖ ^ 2 * sz φ + sz ξ := by
    rw [hβ]
    exact sz_split hξ β
  have h3 : sz ξ ≤ 144 * (L : ℝ) ^ 4 * e := by
    have h4 : en (boxNet (2 * L)) (quats U y) ξ ≤ (L : ℝ) ^ 2 * e := by
      have : 0 ≤ ‖β‖ ^ 2 * en (boxNet (2 * L)) (quats U y) φ :=
        mul_nonneg (sq_nonneg _) (en_nonneg _)
      linarith
    calc sz ξ ≤ 144 * (L : ℝ) ^ 2 * en (boxNet (2 * L)) (quats U y) ξ := h.gap ξ hξ
      _ ≤ 144 * (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * e) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 144 * (L : ℝ) ^ 4 * e := by ring
  have h5 : √(sz ξ) ≤ 12 * (L : ℝ) ^ 2 * √e := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, h3.trans (le_of_eq ?_)⟩
    rw [mul_pow, Real.sq_sqrt he0]
    ring
  refine ⟨β, ξ, hβ, h5, ?_⟩
  -- the constant on the right is nearly a unit
  have h6 : 99 / 100 ≤ ‖β‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hω, h.size] at h2
    have h7 : 16 * (L : ℝ) ^ 4 * (99 / 100) ^ 2 ≤ 16 * (L : ℝ) ^ 4 * ‖β‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 144 * (L : ℝ) ^ 4)
      linarith
    exact le_of_mul_le_mul_left h7 (by positivity)
  have h8 : wip (wt L) φ ω = (∑ z, wt L z * ‖φ z‖ ^ 2) • β + wip (wt L) φ ξ := by
    rw [hβ]
    change wip (wt L) φ (fun z ↦ (fun z ↦ φ z * β) z + ξ z) = _
    rw [wip_add_right φ (fun z ↦ φ z * β) ξ, wip_mulR, wip_self, smul_mul_assoc, one_mul]
  have h9 : ‖wip (wt L) φ ξ‖ ≤ 48 * √e := by
    refine (norm_wip_le wt_nonneg (wt_le hL) (by positivity) φ ξ).trans ?_
    rw [h.sqrt_size]
    calc 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * √(sz ξ))
        ≤ 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (12 * (L : ℝ) ^ 2 * √e)) := by gcongr
      _ = 48 * √e * ((L : ℝ) ^ 4 / (L : ℝ) ^ 4) := by ring
      _ = 48 * √e := by rw [div_self hL4.ne', mul_one]
  have h10 : √e ≤ 1 / 300 := Real.sqrt_le_iff.mpr ⟨by norm_num, he1.trans (by norm_num)⟩
  have h11 : ‖(∑ z, wt L z * ‖φ z‖ ^ 2) • β‖ ≤ ‖wip (wt L) φ ω‖ + ‖wip (wt L) φ ξ‖ := by
    have : (∑ z, wt L z * ‖φ z‖ ^ 2) • β = wip (wt L) φ ω - wip (wt L) φ ξ := by
      rw [h8, add_sub_cancel_right]
    rw [this]
    exact norm_sub_le _ _
  have h12 : 3 / 4 * (99 / 100) ≤ ‖(∑ z, wt L z * ‖φ z‖ ^ 2) • β‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.mean])]
    exact mul_le_mul h.mean h6 (by norm_num) (by linarith [h.mean])
  linarith

/-! ## Section 7. The two sides of a coarse link -/

theorem load_le (U : Ω) (y : Site4D Nc) (ν : Fin 4) : load U y ν ≤ 23000000 * act U := by
  refine le_trans ?_ (sum_load_le U)
  refine (single_le_sum (f := fun ν ↦ load U y ν) (fun ν _ ↦ load_nonneg U y ν)
    (mem_univ ν)).trans ?_
  exact single_le_sum (f := fun y ↦ ∑ ν, load U y ν)
    (fun y _ ↦ sum_nonneg fun ν _ ↦ load_nonneg U y ν) (mem_univ y)

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem sz_line (U : Ω) (y : Site4D Nc) (ν : Fin 4) (φ : Bx (2 * L) → ℍ) :
    sz (fun z ↦ line U y ν z * φ z) = sz φ :=
  sum_congr rfl fun z _ ↦ by rw [norm_mul, norm_line, one_mul]

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem sz_star_line (U : Ω) (y : Site4D Nc) (ν : Fin 4) (φ : Bx (2 * L) → ℍ) :
    sz (fun z ↦ star (line U y ν z) * φ z) = sz φ :=
  sum_congr rfl fun z _ ↦ by rw [norm_mul, norm_star, norm_line, one_mul]

omit [∀ i, NeZero (Nc i)] in
theorem sq_mul_load (U : Ω) (y : Site4D Nc) (ν : Fin 4) :
    (L : ℝ) ^ 2 * load U y ν = 672 * (L : ℝ) ^ 2 * near U y +
      672 * (L : ℝ) ^ 2 * near U (y + unitStep ν) + 18 * (L * strip U y ν) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  unfold load
  calc (L : ℝ) ^ 2 * (672 * (near U y + near U (y + unitStep ν)) + 18 / L * strip U y ν) =
        672 * (L : ℝ) ^ 2 * near U y + 672 * (L : ℝ) ^ 2 * near U (y + unitStep ν) +
          18 * (L * strip U y ν) * ((L : ℝ) / L) := by ring
    _ = _ := by rw [div_self hL'.ne', mul_one]

/-- The energy of the frame of the neighbour, carried along the lines. -/
theorem energy_ahead {U : Ω} {y : Site4D Nc} {ν : Fin 4} {φ : Bx (2 * L) → ℍ}
    (h : Tame U (y + unitStep ν) φ) :
    en (boxNet (2 * L)) (quats U y) (fun z ↦ line U y ν z * φ z) ≤ (L : ℝ) ^ 2 * load U y ν := by
  have h1 := en_line_le U y ν h.three
  have h2 := sum_sq_sweep_le U y ν
  have h3 := h.energy
  have h4 := sq_mul_load U y ν
  have h5 : 0 ≤ 672 * (L : ℝ) ^ 2 * near U y := mul_nonneg (by positivity) (near_nonneg U y)
  rw [h4]
  linarith

theorem energy_behind {U : Ω} {y : Site4D Nc} {ν : Fin 4} {φ : Bx (2 * L) → ℍ}
    (h : Tame U y φ) :
    en (boxNet (2 * L)) (quats U (y + unitStep ν)) (fun z ↦ star (line U y ν z) * φ z) ≤
      (L : ℝ) ^ 2 * load U y ν := by
  have h1 := en_star_line_le U y ν h.three
  have h2 := sum_sq_sweep_le U y ν
  have h3 := h.energy
  have h4 := sq_mul_load U y ν
  have h5 : 0 ≤ 672 * (L : ℝ) ^ 2 * near U (y + unitStep ν) :=
    mul_nonneg (by positivity) (near_nonneg U _)
  rw [h4]
  linarith

/-- The numbers of `frame_term` at a coarse link. -/
theorem link_algebra {l Z ψ e d x : ℝ} (hl : 0 < l) (hZ : 0 ≤ Z) (hψ : 0 ≤ ψ) (he : 0 ≤ e)
    (hd0 : 0 ≤ d) (hd : d ^ 2 ≤ 2 * ψ) (hx : x ≤ 12 * l ^ 2 * √e) :
    4 / 3 * (1 / l ^ 4 * (Z * (4 * l ^ 2))) * (ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x))) +
      d * (1 / l ^ 4 * (Z * x)) ≤ 204 / l ^ 2 * Z * (ψ + e) := by
  have h1 : d * √e ≤ 3 / 4 * (ψ + e) := by
    have h2 : √e ^ 2 = e := Real.sq_sqrt he
    nlinarith [sq_nonneg (3 * d - 4 * √e)]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have h3 : 1 / l ^ 4 * (4 * l ^ 2 * x) ≤ 48 * √e := by
    calc 1 / l ^ 4 * (4 * l ^ 2 * x) ≤ 1 / l ^ 4 * (4 * l ^ 2 * (12 * l ^ 2 * √e)) := by gcongr
      _ = 48 * √e * (l ^ 4 / l ^ 4) := by ring
      _ = 48 * √e := by rw [div_self (pow_ne_zero 4 hl.ne'), mul_one]
  have h4 : ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x)) ≤ 73 / 2 * (ψ + e) := by
    have := mul_le_mul_of_nonneg_left h3 hd0
    linarith
  have h50 : 1 / l ^ 4 * l ^ 2 = 1 / l ^ 2 := by
    rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring, ← one_div_mul_one_div, mul_assoc,
      one_div_mul_cancel hl2, mul_one]
  have h5 : 1 / l ^ 4 * (Z * (4 * l ^ 2)) = 4 / l ^ 2 * Z := by
    calc 1 / l ^ 4 * (Z * (4 * l ^ 2)) = 4 * Z * (1 / l ^ 4 * l ^ 2) := by ring
      _ = 4 / l ^ 2 * Z := by
          rw [h50]
          ring
  have h6 : d * (1 / l ^ 4 * (Z * x)) ≤ 9 / l ^ 2 * Z * (ψ + e) := by
    calc d * (1 / l ^ 4 * (Z * x)) ≤ d * (1 / l ^ 4 * (Z * (12 * l ^ 2 * √e))) := by gcongr
      _ = 12 * Z * (d * √e) * (1 / l ^ 4 * l ^ 2) := by ring
      _ = 12 / l ^ 2 * Z * (d * √e) := by
          rw [h50]
          ring
      _ ≤ 12 / l ^ 2 * Z * (3 / 4 * (ψ + e)) := by gcongr
      _ = 9 / l ^ 2 * Z * (ψ + e) := by ring
  rw [h5]
  have h7 : 4 / 3 * (4 / l ^ 2 * Z) * (ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x))) ≤
      4 / 3 * (4 / l ^ 2 * Z) * (73 / 2 * (ψ + e)) := by gcongr
  have h8 : 0 ≤ 1 / l ^ 2 * Z * (ψ + e) := by positivity
  have h9 : 4 / 3 * (4 / l ^ 2 * Z) * (73 / 2 * (ψ + e)) = 584 / 3 * (1 / l ^ 2 * Z * (ψ + e)) := by
    ring
  have h10 : 9 / l ^ 2 * Z * (ψ + e) = 9 * (1 / l ^ 2 * Z * (ψ + e)) := by ring
  have h11 : 204 / l ^ 2 * Z * (ψ + e) = 204 * (1 / l ^ 2 * Z * (ψ + e)) := by ring
  rw [h11]
  rw [h9] at h7
  rw [h10] at h6
  linarith

variable {k : ℕ} {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}

/-- A field of small action is calm. -/
theorem calm_of_act (hU : act U ≤ 1 / 10 ^ 13) : Calm U := by
  have hU' : act U ≤ 1 / 10000000000000 := hU.trans (by norm_num)
  refine ⟨fun y ↦ ?_, fun y ν ↦ ?_⟩
  · have h := near_le U y
    linarith
  · have h := load_le U y ν
    linarith

theorem half_le_avg (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (ν : Fin 4) : 1 / 2 ≤ ‖avg U φ y ν‖ := by
  have h1 := tame_of_low hk hU (hF y)
  have h2 := tame_of_low hk hU (hF (y + unitStep ν))
  obtain ⟨_, _, _, _, h⟩ := h1.split ((sz_line U y ν _).trans h2.size) (load_nonneg U y ν)
    (energy_ahead h2) (hU.links y ν)
  exact h

/-- **THE CHANGE OF THE FRAMES IS PAID IN THE SECOND ORDER.** Let the frames of a calm field
    change by `ζ`, with weighted products with the old frames that are real numbers. Then the
    first order of the noise at a coarse link moves by at most a number times `L⁻²` times the sizes
    of the changes at its two ends times the noise and the plaquettes near the link. -/
theorem frames_pay (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (ν : Fin 4) {v : ℍ} (hv : ‖v‖ = 1) {ζ : Site4D Nc → Bx (2 * L) → ℍ}
    (hρ : ∀ y, ∃ ρ : ℝ, wip (wt L) (ζ y) (φ y) = ρ • (1 : ℍ)) {Z : Site4D Nc → ℝ}
    (hZ0 : ∀ y, 0 ≤ Z y) (hZ : ∀ y, sz (ζ y) ≤ Z y ^ 2) :
    |inner ℝ (tilt (avg U φ y ν) v)
        (wip (wt L) (ζ y) fun z ↦ line U y ν z * φ (y + unitStep ν) z)| +
      |inner ℝ (tilt (avg U φ y ν) v)
        (wip (wt L) (φ y) fun z ↦ line U y ν z * ζ (y + unitStep ν) z)| ≤
      204 / (L : ℝ) ^ 2 * (Z y + Z (y + unitStep ν)) *
        (noise (avg U φ y ν) v + load U y ν) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hW : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 4 := by positivity
  have h1 := tame_of_low hk hU (hF y)
  have h2 := tame_of_low hk hU (hF (y + unitStep ν))
  have hM := half_le_avg hk hU hF y ν
  have hM0 : 0 < ‖avg U φ y ν‖ := by linarith
  set δ := tilt (avg U φ y ν) v with hδ
  set ψ := noise (avg U φ y ν) v with hψ
  have hψ0 : 0 ≤ ψ := noise_nonneg hv _
  have he0 := load_nonneg U y ν
  have hδ2 : ‖δ‖ ^ 2 ≤ 2 * ψ := norm_tilt_sq hv hM
  have hsZ : ∀ y, √(sz (ζ y)) ≤ Z y := fun y ↦ Real.sqrt_le_iff.mpr ⟨hZ0 y, hZ y⟩
  -- the frame at the start
  have part1 : |inner ℝ δ (wip (wt L) (ζ y) fun z ↦ line U y ν z * φ (y + unitStep ν) z)| ≤
      204 / (L : ℝ) ^ 2 * Z y * (ψ + load U y ν) := by
    obtain ⟨β, ξ, hω, hξ, _⟩ := h1.split ((sz_line U y ν _).trans h2.size) he0 (energy_ahead h2)
      (hU.links y ν)
    obtain ⟨ρ, hρ'⟩ := hρ y
    have := frame_term wt_nonneg (wt_le hL) hW hω h1.mean hψ0 (inner_tilt hM0 v) hρ'
    rw [h1.sqrt_size] at this
    refine this.trans (le_trans ?_ (link_algebra hL' (hZ0 y) hψ0 he0 (norm_nonneg δ) hδ2 hξ))
    have hs := hsZ y
    gcongr
  -- the frame at the end
  have part2 : |inner ℝ δ (wip (wt L) (φ y) fun z ↦ line U y ν z * ζ (y + unitStep ν) z)| ≤
      204 / (L : ℝ) ^ 2 * Z (y + unitStep ν) * (ψ + load U y ν) := by
    obtain ⟨β, ξ, hω, hξ, _⟩ := h2.split ((sz_star_line U y ν _).trans h1.size) he0
      (energy_behind h1) (hU.links y ν)
    obtain ⟨ρ, hρ'⟩ := hρ (y + unitStep ν)
    have flip : ∀ χ : Bx (2 * L) → ℍ, star (wip (wt L) (φ y) fun z ↦ line U y ν z * χ z) =
        wip (wt L) χ fun z ↦ star (line U y ν z) * φ y z := by
      intro χ
      rw [star_wip]
      exact sum_congr rfl fun z _ ↦ by rw [star_mul, mul_assoc]
    have e1 : inner ℝ (star δ) (wip (wt L) (φ (y + unitStep ν))
        fun z ↦ star (line U y ν z) * φ y z) = ψ / 2 := by
      rw [← flip, inner_star_star]
      exact inner_tilt hM0 v
    have := frame_term wt_nonneg (wt_le hL) hW hω h2.mean hψ0 e1 hρ'
    rw [h2.sqrt_size, ← flip, inner_star_star, norm_star] at this
    refine this.trans (le_trans ?_ (link_algebra hL' (hZ0 (y + unitStep ν)) hψ0 he0
      (norm_nonneg δ) hδ2 hξ))
    have hs := hsZ (y + unitStep ν)
    gcongr
  calc _ ≤ 204 / (L : ℝ) ^ 2 * Z y * (ψ + load U y ν) +
        204 / (L : ℝ) ^ 2 * Z (y + unitStep ν) * (ψ + load U y ν) := add_le_add part1 part2
    _ = _ := by ring

end

noncomputable section

open Finset
open scoped Quaternion
open NormedSpace (exp exp_zero)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
  (pairing pairing_symm pairing_add_right pairing_sum lap lap_symm lap_pairing current)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike spike_pair)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face face_anti face_self
  up_grad)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.ClaySpecCellReflection4D (sum_planes)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next up UnitField run run_zero run_succ norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.Klitys (plaqSum)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep

/-! ## Section 8. A curve of fields -/

/-- Every unit quaternion is the quaternion of an element of SU(2). -/
theorem exists_quat {q : ℍ} (hq : ‖q‖ = 1) : ∃ g : G, quat g = q := by
  have h : Complex.normSq ⟨q.re, q.imI⟩ + Complex.normSq ⟨q.imJ, -q.imK⟩ = 1 := by
    have h1 := Quaternion.normSq_eq_norm_mul_self q
    rw [hq, mul_one, Quaternion.normSq_def'] at h1
    rw [Complex.normSq_mk, Complex.normSq_mk]
    linear_combination h1
  exact ⟨su2OfPair ⟨q.re, q.imI⟩ ⟨q.imJ, -q.imK⟩ h, Quaternion.ext _ _ rfl rfl rfl (neg_neg _)⟩

theorem norm_exp_one {q : ℍ} (hq : q.re = 0) : ‖exp q‖ = 1 := by
  rw [Quaternion.norm_exp, hq, exp_zero, norm_one]

/-- A chord is at most its arc. -/
theorem norm_exp_sub_one_le {q : ℍ} (hq : q.re = 0) : ‖exp q - 1‖ ≤ ‖q‖ := by
  have h1 := re_sub_one (norm_exp_one hq)
  have h2 : (exp q).re = Real.cos ‖q‖ := by
    rw [Quaternion.re_exp, hq, exp_zero, one_mul, Quaternion.coe_zero, sub_zero]
  have h3 := Real.one_sub_sq_div_two_le_cos (x := ‖q‖)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Quaternion.re_sub, h2, Quaternion.re_one] at h1
  linarith

/-- The quaternion of a link turned by the exponential of an imaginary quaternion is a unit. -/
theorem norm_turned {q : ℍ} (hq : q.re = 0) (τ : ℝ) (g : G) : ‖exp (τ • q) * quat g‖ = 1 := by
  rw [norm_mul, quat_unit, mul_one]
  exact norm_exp_one (by rw [Quaternion.re_smul, hq, smul_zero])

theorem star_eq_inv {q : ℍ} (hq : ‖q‖ = 1) : star q = q⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [star_mul_self', hq]
  simp

/-- An imaginary quaternion sees the imaginary part alone. -/
theorem inner_im {q : ℍ} (hq : q.re = 0) (p : ℍ) : inner ℝ q p.im = inner ℝ q p := by
  rw [inner_eq_re, inner_eq_re, Quaternion.re_mul, Quaternion.re_mul]
  simp [hq]

section Curve

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]
local notation "Λ'" => Site4D N
local notation "Ω'" => (Link4D N → G)

/-- The field whose links are turned from the left by the exponentials of `τ Y`. -/
def move (U : Ω') {Y : Fin 4 → Λ' → ℍ} (hY : ∀ μ x, (Y μ x).re = 0) (τ : ℝ) : Ω' := fun ℓ ↦
  (exists_quat (norm_turned (hY ℓ.2 ℓ.1) τ (U ℓ))).choose

variable (U : Link4D N → G) {Y : Fin 4 → Site4D N → ℍ} (hY : ∀ μ x, (Y μ x).re = 0)

omit [∀ i, NeZero (N i)] in
theorem u_move (τ : ℝ) (μ : Fin 4) (x : Λ') :
    u (move U hY τ) μ x = exp (τ • Y μ x) * u U μ x :=
  (exists_quat (norm_turned (hY μ x) τ (U (x, μ)))).choose_spec

omit [∀ i, NeZero (N i)] in
theorem u_move_zero (μ : Fin 4) : u (move U hY 0) μ = u U μ := by
  funext x
  rw [u_move, zero_smul, exp_zero, one_mul]

omit [∀ i, NeZero (N i)] in
theorem hasDerivAt_u (μ : Fin 4) (x : Λ') :
    HasDerivAt (fun τ ↦ u (move U hY τ) μ x) (Y μ x * u U μ x) 0 := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y μ x) 0).mul_const (u U μ x)
  rw [zero_smul, exp_zero, one_mul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ u_move U hY τ μ x)

omit [∀ (i : Fin 4), NeZero (N i)] in
/-- The first order of a plaquette along the curve. -/
theorem hasDerivAt_face (i j : Fin 4) (x : Λ') :
    HasDerivAt (fun τ ↦ face (move U hY τ) i j x)
      (grad U (unitStep j) i (fun x ↦ Y j x * u U j x) x -
        grad U (unitStep i) j (fun x ↦ Y i x * u U i x) x) 0 := by
  have h1 := (hasDerivAt_u U hY i x).mul (hasDerivAt_u U hY j (x + unitStep i))
  have h2 := (hasDerivAt_u U hY j x).mul (hasDerivAt_u U hY i (x + unitStep j))
  have h3 := h1.sub h2
  simp only [u_move_zero] at h3
  have e : Y i x * u U i x * u U j (x + unitStep i) +
        u U i x * (Y j (x + unitStep i) * u U j (x + unitStep i)) -
      (Y j x * u U j x * u U i (x + unitStep j) +
        u U j x * (Y i (x + unitStep j) * u U i (x + unitStep j))) =
      grad U (unitStep j) i (fun x ↦ Y j x * u U j x) x -
        grad U (unitStep i) j (fun x ↦ Y i x * u U i x) x := by
    rw [grad, grad]
    abel
  exact h3.congr_deriv e

/-- The form of the transverse Laplacian, polarized. -/
theorem pairing_lap (r : Fin 4) (X Z : Λ' → ℍ) :
    pairing X (lap U r Z) = ∑ i ∈ univ.erase r, ∑ x,
      inner ℝ (grad U (unitStep r) i X x) (grad U (unitStep r) i Z x) := by
  have h1 := lap_pairing U r (X + Z)
  have h2 := lap_pairing U r X
  have h3 := lap_pairing U r Z
  have h4 : pairing Z (lap U r X) = pairing X (lap U r Z) := by
    rw [lap_symm, pairing_symm]
  have h5 : pairing (X + Z) (lap U r (X + Z)) = pairing X (lap U r X) +
      2 * pairing X (lap U r Z) + pairing Z (lap U r Z) := by
    have e1 : pairing (X + Z) (lap U r (X + Z)) = pairing X (lap U r X) + pairing X (lap U r Z) +
        (pairing Z (lap U r X) + pairing Z (lap U r Z)) := by
      rw [map_add]
      simp only [pairing, Pi.add_apply, inner_add_left, inner_add_right, sum_add_distrib]
      ring
    rw [e1, h4]
    ring
  have h6 : ∀ i x, grad U (unitStep r) i (X + Z) x =
      grad U (unitStep r) i X x + grad U (unitStep r) i Z x := by
    intro i x
    rw [grad, grad, grad, Pi.add_apply, Pi.add_apply, mul_add, add_mul]
    abel
  have h7 : transverse U (unitStep r) r (X + Z) = transverse U (unitStep r) r X +
      2 * (∑ i ∈ univ.erase r, ∑ x,
        inner ℝ (grad U (unitStep r) i X x) (grad U (unitStep r) i Z x)) +
      transverse U (unitStep r) r Z := by
    simp only [transverse, along, mass]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [h6, norm_add_sq_real]
  rw [h5, h2, h3, h7] at h1
  linarith

/-- **THE FIRST ORDER OF WILSON'S ACTION** along the curve is twice the pairing with the force. -/
theorem hasDerivAt_action :
    HasDerivAt (fun τ ↦ 12 * (Fintype.card Λ' : ℝ) - plaqSum χ (move U hY τ))
      (2 * ∑ μ, pairing (Y μ) (force U μ)) 0 := by
  set X : Fin 4 → Λ' → ℍ := fun μ x ↦ Y μ x * u U μ x with hX
  set B : Fin 4 → Fin 4 → ℝ := fun i j ↦
    ∑ x, inner ℝ (grad U (unitStep j) i (X j) x) (face U i j x) with hB
  have h1 : HasDerivAt (fun τ ↦ ∑ p : Plane, ∑ x, ‖face (move U hY τ) p.val.1 p.val.2 x‖ ^ 2)
      (∑ p : Plane, ∑ x, 2 * inner ℝ (face (move U hY 0) p.val.1 p.val.2 x)
        (grad U (unitStep p.val.2) p.val.1 (X p.val.2) x -
          grad U (unitStep p.val.1) p.val.2 (X p.val.1) x)) 0 :=
    HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun x _ ↦
      (hasDerivAt_face U hY p.val.1 p.val.2 x).norm_sq
  have h2 : (fun τ ↦ 12 * (Fintype.card Λ' : ℝ) - plaqSum χ (move U hY τ)) =
      fun τ ↦ ∑ p : Plane, ∑ x, ‖face (move U hY τ) p.val.1 p.val.2 x‖ ^ 2 := by
    funext τ
    rw [← sum_faces]
    rfl
  have h0 : ∀ i j x, face (move U hY 0) i j x = face U i j x := by
    intro i j x
    change u (move U hY 0) i x * u (move U hY 0) j (x + unitStep i) -
      u (move U hY 0) j x * u (move U hY 0) i (x + unitStep j) = _
    rw [u_move_zero, u_move_zero]
    rfl
  have h3 : ∀ i j, ∑ x, 2 * inner ℝ (face (move U hY 0) i j x)
      (grad U (unitStep j) i (X j) x - grad U (unitStep i) j (X i) x) = 2 * (B i j + B j i) := by
    intro i j
    change _ = 2 * ((∑ x, inner ℝ (grad U (unitStep j) i (X j) x) (face U i j x)) +
      ∑ x, inner ℝ (grad U (unitStep i) j (X i) x) (face U j i x))
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have e : face U j i x = -face U i j x := by rw [face_anti U j i, Pi.neg_apply]
    rw [h0, inner_sub_right, e, inner_neg_right, real_inner_comm (grad U (unitStep j) i (X j) x),
      real_inner_comm (grad U (unitStep i) j (X i) x)]
    ring
  have h4 : ∀ j, ∑ i ∈ univ.erase j, B i j = pairing (Y j) (force U j) := by
    intro j
    have e1 : ∑ i ∈ univ.erase j, B i j = pairing (X j) (current U j) :=
      (pairing_lap U j (X j) (u U j)).symm
    rw [e1]
    refine sum_congr rfl fun x _ ↦ ?_
    change inner ℝ (Y j x * u U j x) (current U j x) =
      inner ℝ (Y j x) (current U j x * (u U j x)⁻¹).im
    rw [inner_im (hY j x), inner_mulR, star_eq_inv (show ‖u U j x‖ = 1 from quat_unit _)]
  have h5 : ∑ p : Plane, 2 * (B p.val.1 p.val.2 + B p.val.2 p.val.1) =
      2 * ∑ j, ∑ i ∈ univ.erase j, B i j := by
    have e : ∀ j, ∑ i ∈ univ.erase j, B i j = ∑ i, B i j - B j j := fun j ↦ by
      rw [← add_sum_erase univ (fun i ↦ B i j) (mem_univ j)]
      ring
    rw [sum_planes, sum_congr rfl fun j _ ↦ e j, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    try dsimp only
    ring
  rw [h2]
  refine h1.congr_deriv ?_
  rw [sum_congr rfl fun p _ ↦ h3 p.val.1 p.val.2, h5, sum_congr rfl fun j _ ↦ h4 j]

end Curve

/-! ## Section 9. The first order of the averages along the curve -/

variable {L : ℕ} {Nc : Fin 4 → ℕ}
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

variable (U : Link4D (fine L Nc) → G) {Y : Fin 4 → Site4D (fine L Nc) → ℍ}
  (hY : ∀ μ x, (Y μ x).re = 0)

/-- The first `j` links of a line. -/
def part (U : Ω) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (j : ℕ) : ℍ :=
  run (fld U y) (pt z) ν j

theorem norm_part (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (j : ℕ) : ‖part U y ν z j‖ = 1 :=
  norm_run (unit_fld U y) _ _ _

theorem part_move_zero (y : Site4D Nc) : fld (move U hY 0) y = fld U y := by
  funext v μ
  change u (move U hY 0) μ (place y v) = u U μ (place y v)
  rw [u_move_zero]

/-- What the first `n` links of a line are turned by in the first order. -/
def twist (U : Ω) (Y : Fin 4 → Λ → ℍ) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (n : ℕ) : ℍ :=
  ∑ j ∈ range n, part U y ν z j * Y ν (place y (up (pt z) ν j)) * star (part U y ν z j)

theorem hasDerivAt_part (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (n : ℕ) :
    HasDerivAt (fun τ ↦ part (move U hY τ) y ν z n)
      (twist U Y y ν z n * part U y ν z n) 0 := by
  induction n with
  | zero =>
    have e : twist U Y y ν z 0 * part U y ν z 0 = 0 := by
      rw [twist, range_zero, sum_empty, zero_mul]
    rw [e]
    exact hasDerivAt_const (0 : ℝ) (1 : ℍ)
  | succ n ih =>
    have h1 := ih.mul (hasDerivAt_u U hY ν (place y (up (pt z) ν n)))
    have e0 : part (move U hY 0) y ν z n = part U y ν z n := by
      rw [part, part, part_move_zero]
    simp only [e0, u_move_zero] at h1
    have q1 : star (part U y ν z n) * part U y ν z n = 1 := by
      rw [star_mul_self', norm_part]
      simp
    have e1 : part U y ν z (n + 1) = part U y ν z n * u U ν (place y (up (pt z) ν n)) := rfl
    have e2 : twist U Y y ν z n * part U y ν z n * u U ν (place y (up (pt z) ν n)) +
        part U y ν z n * (Y ν (place y (up (pt z) ν n)) * u U ν (place y (up (pt z) ν n))) =
        twist U Y y ν z (n + 1) * part U y ν z (n + 1) := by
      have e3 : twist U Y y ν z (n + 1) = twist U Y y ν z n +
          part U y ν z n * Y ν (place y (up (pt z) ν n)) * star (part U y ν z n) := by
        rw [twist, sum_range_succ]
        rfl
      have e4 : part U y ν z n * Y ν (place y (up (pt z) ν n)) * star (part U y ν z n) *
          (part U y ν z n * u U ν (place y (up (pt z) ν n))) =
          part U y ν z n * Y ν (place y (up (pt z) ν n)) *
            (star (part U y ν z n) * part U y ν z n) * u U ν (place y (up (pt z) ν n)) := by
        noncomm_ring
      rw [e3, e1, add_mul, e4, q1]
      noncomm_ring
    exact h1.congr_deriv e2

/-- The links of a line turned by a small amount: the product moves by at most the sum of the
    turns. -/
theorem norm_part_move_sub_le {S : ℝ} (hS : ∀ μ x, ‖Y μ x‖ ≤ S) {τ : ℝ} (hτ : 0 ≤ τ)
    (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (n : ℕ) :
    ‖part (move U hY τ) y ν z n - part U y ν z n‖ ≤ n * (τ * S) := by
  induction n with
  | zero =>
    have e : part (move U hY τ) y ν z 0 - part U y ν z 0 = 0 := sub_self (1 : ℍ)
    rw [e, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    set p := place (L := L) y (up (pt z) ν n) with hp
    have e : part (move U hY τ) y ν z (n + 1) - part U y ν z (n + 1) =
        (part (move U hY τ) y ν z n - part U y ν z n) * u (move U hY τ) ν p +
          part U y ν z n * ((exp (τ • Y ν p) - 1) * u U ν p) := by
      have e1 : part (move U hY τ) y ν z (n + 1) =
          part (move U hY τ) y ν z n * u (move U hY τ) ν p := rfl
      have e2 : part U y ν z (n + 1) = part U y ν z n * u U ν p := rfl
      rw [e1, e2, u_move]
      noncomm_ring
    have h1 : ‖exp (τ • Y ν p) - 1‖ ≤ τ * S := by
      refine (norm_exp_sub_one_le (by rw [Quaternion.re_smul, hY, smul_zero])).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (hS ν p) hτ
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have n1 : ‖u (move U hY τ) ν p‖ = 1 := quat_unit _
    have n2 : ‖u U ν p‖ = 1 := quat_unit _
    rw [norm_mul, n1, mul_one, norm_mul, norm_part, one_mul, norm_mul, n2, mul_one]
    push_cast
    linarith

variable {φ : Site4D Nc → Bx (2 * L) → ℍ} {δ : Site4D Nc → Fin 4 → ℍ}

/-- The noise of the coarse link at the start of a line, read in the frames. -/
def seed (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ) (y : Site4D Nc)
    (ν : Fin 4) (z : Bx (2 * L)) : ℍ :=
  φ y z * δ y ν * star (line U y ν z * φ (y + unitStep ν) z)

/-- The noise carried to the link number `j` of the line. -/
def bead (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ) (y : Site4D Nc)
    (ν : Fin 4) (z : Bx (2 * L)) (j : ℕ) : ℍ :=
  star (part U y ν z j) * seed U φ δ y ν z * part U y ν z j

/-- One link of a line in the first order of an average. -/
theorem inner_bead (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) (j : ℕ) {q : ℍ} (hq : q.re = 0) :
    inner ℝ (δ y ν) (star (φ y z) * (part U y ν z j * q * star (part U y ν z j) *
      line U y ν z * φ (y + unitStep ν) z)) = inner ℝ q (bead U φ δ y ν z j).im := by
  have e1 : inner ℝ (bead U φ δ y ν z j) q = inner ℝ (seed U φ δ y ν z)
      (part U y ν z j * (q * star (part U y ν z j))) := by
    rw [bead, inner_mulR, inner_mulL, star_star]
  have e2 : inner ℝ (seed U φ δ y ν z) (part U y ν z j * (q * star (part U y ν z j))) =
      inner ℝ (δ y ν) (star (φ y z) * (part U y ν z j * (q * star (part U y ν z j)) *
        (line U y ν z * φ (y + unitStep ν) z))) := by
    rw [seed, inner_mulR, star_star, inner_mulL]
  have e3 : part U y ν z j * q * star (part U y ν z j) * line U y ν z * φ (y + unitStep ν) z =
      part U y ν z j * (q * star (part U y ν z j)) *
        (line U y ν z * φ (y + unitStep ν) z) := by
    noncomm_ring
  rw [e3, ← e2, ← e1, inner_im hq]
  exact real_inner_comm _ _

end

noncomputable section

open Finset Filter Topology
open scoped Quaternion
open NormedSpace (exp exp_zero)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
  (pairing pairing_symm pairing_add_right pairing_smul pairing_sum)
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike spike_pair)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (next up UnitField run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

/-! ## Section 10. The spread current of the noises -/

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- **THE SPREAD CURRENT**: the noises of the coarse links, read in the frames and carried along the
    lines of the average, with the weights of the lines. -/
def spread (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ) (ν : Fin 4) :
    Λ → ℍ :=
  ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
    spike (place y (up (pt z) ν j)) ((2 * wt L z) • (bead U φ δ y ν z j).im)

variable (U : Link4D (fine L Nc) → G) {φ : Site4D Nc → Bx (2 * L) → ℍ}
  {δ : Site4D Nc → Fin 4 → ℍ}

theorem pairing_spread (ν : Fin 4) (X : Λ → ℍ) :
    pairing X (spread U φ δ ν) = ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      2 * wt L z * inner ℝ (X (place y (up (pt z) ν j))) (bead U φ δ y ν z j).im := by
  rw [spread, pairing_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [pairing_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [pairing_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [pairing_symm, spike_pair, real_inner_smul_left, real_inner_comm]

theorem re_spread (ν : Fin 4) (x : Λ) : (spread U φ δ ν x).re = 0 := by
  have h1 : (spread U φ δ ν x).re = inner ℝ (1 : ℍ) (spread U φ δ ν x) := by
    rw [real_inner_comm, ← re_eq_inner_one]
  rw [h1, ← spike_pair, pairing_spread]
  refine sum_eq_zero fun y _ ↦ sum_eq_zero fun z _ ↦ sum_eq_zero fun j _ ↦ ?_
  have h2 : inner ℝ (spike x (1 : ℍ) (place y (up (pt z) ν j))) (bead U φ δ y ν z j).im = 0 := by
    unfold spike
    split_ifs
    · rw [real_inner_comm, ← re_eq_inner_one, Quaternion.re_im]
    · exact inner_zero_left _
  rw [h2, mul_zero]

variable {Y : Fin 4 → Site4D (fine L Nc) → ℍ} (hY : ∀ μ x, (Y μ x).re = 0)

include hY in
omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
/-- The first order of an average along the curve, as a sum over the links of its lines. -/
theorem inner_avg_twist (y : Site4D Nc) (ν : Fin 4) :
    2 * inner ℝ (δ y ν) (wip (wt L) (φ y) fun z ↦
        twist U Y y ν z L * line U y ν z * φ (y + unitStep ν) z) =
      ∑ z : Bx (2 * L), ∑ j ∈ range L,
        2 * wt L z * inner ℝ (Y ν (place y (up (pt z) ν j))) (bead U φ δ y ν z j).im := by
  rw [wip, inner_sum, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [real_inner_smul_right, twist, sum_mul, sum_mul, mul_sum, inner_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [inner_bead U y ν z j (hY ν _)]
  ring

/-- The noises along the curve in the old frames, to the first order in the averages. -/
def tug (U : Ω) {Y : Fin 4 → Λ → ℍ} (hY : ∀ μ x, (Y μ x).re = 0)
    (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ) (τ : ℝ) : ℝ :=
  ∑ y, ∑ ν, 2 * inner ℝ (δ y ν) (wip (wt L) (φ y) fun z ↦
    (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z)

/-- The functional along the curve, in the old frames and with the noises to the first order. -/
def bend (U : Ω) {Y : Fin 4 → Λ → ℍ} (hY : ∀ μ x, (Y μ x).re = 0)
    (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ) (τ : ℝ) : ℝ :=
  act (move U hY τ) + tug U hY φ δ τ

omit [NeZero L] in
theorem tug_zero : tug U hY φ δ 0 = 0 := by
  have h3 : ∀ y ν z, line (move U hY 0) y ν z - line U y ν z = 0 := by
    intro y ν z
    rw [line, line, part_move_zero, sub_self]
  unfold tug
  simp only [h3, zero_mul, wip, mul_zero, smul_zero, sum_const_zero, inner_zero_right]

theorem act_move_zero : act (move U hY 0) = act U := by
  unfold act
  rw [← Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D.sum_faces,
    ← Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D.sum_faces]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun x _ ↦ ?_
  change ‖u (move U hY 0) p.val.1 x * u (move U hY 0) p.val.2 (x + unitStep p.val.1) -
    u (move U hY 0) p.val.2 x * u (move U hY 0) p.val.1 (x + unitStep p.val.2)‖ ^ 2 = _
  rw [u_move_zero, u_move_zero]
  rfl

theorem bend_zero : bend U hY φ δ 0 = act U := by
  unfold bend
  rw [act_move_zero, tug_zero, add_zero]

/-- **THE FIRST ORDER OF THE NOISES ALONG THE CURVE** is the product with the spread current. -/
theorem hasDerivAt_tug :
    HasDerivAt (tug U hY φ δ) (∑ ν, pairing (Y ν) (spread U φ δ ν)) 0 := by
  have h2 : ∀ (y : Site4D Nc) (ν : Fin 4), HasDerivAt (fun τ ↦ 2 * inner ℝ (δ y ν)
      (wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z))
      (2 * inner ℝ (δ y ν) (wip (wt L) (φ y) fun z ↦
        twist U Y y ν z L * line U y ν z * φ (y + unitStep ν) z)) 0 := by
    intro y ν
    have k1 : HasDerivAt (fun τ ↦ wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z)
        (wip (wt L) (φ y) fun z ↦ twist U Y y ν z L * line U y ν z * φ (y + unitStep ν) z) 0 :=
      HasDerivAt.fun_sum fun z _ ↦ ((((hasDerivAt_part U hY y ν z L).sub_const
        (line U y ν z)).mul_const (φ (y + unitStep ν) z)).const_mul (star (φ y z))).const_smul
          (wt L z)
    exact ((innerSL ℝ (δ y ν)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) k1).const_mul 2
  have h3 := HasDerivAt.fun_sum (u := (univ : Finset (Site4D Nc))) fun y _ ↦
    HasDerivAt.fun_sum (u := (univ : Finset (Fin 4))) fun ν _ ↦ h2 y ν
  refine h3.congr_deriv ?_
  rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [pairing_spread]
  exact sum_congr rfl fun y _ ↦ inner_avg_twist U hY y ν

theorem hasDerivAt_bend :
    HasDerivAt (bend U hY φ δ)
      (∑ ν, pairing (Y ν) ((2 : ℝ) • force U ν + spread U φ δ ν)) 0 := by
  refine ((hasDerivAt_action U hY).add (hasDerivAt_tug U hY (φ := φ) (δ := δ))).congr_deriv ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun ν _ ↦ by rw [pairing_add_right, pairing_smul]

/-! ## Section 11. The frames along the curve -/

section Along

variable {U} {k : ℕ} {S τ : ℝ}

theorem norm_le_of_sum (hS0 : 0 ≤ S) (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) (μ : Fin 4) (x : Λ) :
    ‖Y μ x‖ ≤ S := by
  refine le_of_sq_le_sq (le_trans ?_ hS) hS0
  refine le_trans ?_ (single_le_sum (f := fun μ ↦ ∑ x, ‖Y μ x‖ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ μ))
  exact single_le_sum (f := fun x ↦ ‖Y μ x‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ x)

/-- The sum of the squares of the turns in the cube at one coarse site. -/
theorem sum_turns_le (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) (y : Site4D Nc) :
    ∑ z : Bx (2 * L), ∑ μ, ‖Y μ (place y (pt z))‖ ^ 2 ≤ 16 * S ^ 2 := by
  have h1 := sum_place_le (L := L) (Nc := Nc) 2 (fun _ ↦ 0) (F := fun x ↦ ∑ μ, ‖Y μ x‖ ^ 2)
    fun x ↦ sum_nonneg fun μ _ ↦ sq_nonneg _
  have h2 : ∑ x, ∑ μ, ‖Y μ x‖ ^ 2 ≤ S ^ 2 := by
    rw [sum_comm]
    exact hS
  have h3 : ∑ z : Bx (2 * L), ∑ μ, ‖Y μ (place y (pt z))‖ ^ 2 =
      ∑ w : Fin 4 → Fin (2 * L), ∑ μ, ‖Y μ (place y fun i ↦ ((w i).val : ℤ) + 0)‖ ^ 2 := by
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun μ _ ↦ ?_
    simp only [add_zero]
    rfl
  rw [h3]
  refine (single_le_sum (f := fun y ↦ ∑ w : Fin 4 → Fin (2 * L),
    ∑ μ, ‖Y μ (place y fun i ↦ ((w i).val : ℤ) + 0)‖ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ y)).trans
    (h1.trans ?_)
  push_cast
  linarith

/-- **FRAMES ALONG THE CURVE**: lowest modes of the turned field near the old frames, with weighted
    products with them that are real numbers. -/
theorem exists_frames (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (hS0 : 0 ≤ S) (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) (hτ0 : 0 ≤ τ)
    (hτ : L * (τ * S) ≤ 1 / 1000000) :
    ∃ φ' : Site4D Nc → Bx (2 * L) → ℍ, Framed (move U hY τ) φ' ∧
      ∀ y, (∃ ρ : ℝ, wip (wt L) (fun z ↦ φ' y z - φ y z) (φ y) = ρ • (1 : ℍ)) ∧
        sz (fun z ↦ φ' y z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by linarith
  have hts0 : 0 ≤ τ * S := mul_nonneg hτ0 hS0
  have hts : τ * S ≤ 1 / 1000000 := by
    have := mul_le_mul_of_nonneg_right hL1 hts0
    linarith
  have key : ∀ y, ∃ χ : Bx (2 * L) → ℍ, IsLow (boxNet (2 * L)) (quats (move U hY τ) y) χ ∧
      (∃ ρ : ℝ, wip (wt L) (fun z ↦ χ z - φ y z) (φ y) = ρ • (1 : ℍ)) ∧
        sz (fun z ↦ χ z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2 := by
    intro y
    have ht := tame_of_low hk hU (hF y)
    have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
    have hL4 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    set e : Bx (2 * L) × Fin 4 → ℍ := fun p ↦
      if (p.1 p.2).val + 1 < 2 * L then exp (τ • Y p.2 (place y (pt p.1))) else 1 with he
    have re0 : ∀ μ x, (τ • Y μ x).re = 0 := fun μ x ↦ by rw [Quaternion.re_smul, hY, smul_zero]
    have he1 : ∀ p, ‖e p‖ = 1 := by
      intro p
      rw [he]
      dsimp only
      split_ifs
      · exact norm_exp_one (re0 _ _)
      · exact norm_one
    have he2 : ∀ p, ‖e p - 1‖ ≤ τ * ‖Y p.2 (place y (pt p.1))‖ := by
      intro p
      rw [he]
      dsimp only
      split_ifs
      · refine (norm_exp_sub_one_le (re0 _ _)).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
      · rw [sub_self, norm_zero]
        exact mul_nonneg hτ0 (norm_nonneg _)
    have he3 : (fun p ↦ e p * quats U y p) = quats (move U hY τ) y := by
      funext p
      by_cases h : (p.1 p.2).val + 1 < 2 * L
      · have k1 : e p = exp (τ • Y p.2 (place y (pt p.1))) := ite_eq_left h
        have k2 : quats U y p = u U p.2 (place y (pt p.1)) := ite_eq_left h
        have k3 : quats (move U hY τ) y p = u (move U hY τ) p.2 (place y (pt p.1)) := ite_eq_left h
        rw [k1, k2, k3, u_move]
      · have k1 : e p = 1 := ite_eq_right h
        have k2 : quats U y p = 1 := ite_eq_right h
        have k3 : quats (move U hY τ) y p = 1 := ite_eq_right h
        rw [k1, k2, k3, one_mul]
    have hκ : ∀ p, ‖e p - 1‖ ≤ τ * S := fun p ↦ (he2 p).trans
      (mul_le_mul_of_nonneg_left (norm_le_of_sum hS0 hS _ _) hτ0)
    have hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ (4 * (τ * S)) ^ 2 := by
      calc ∑ p, ‖e p - 1‖ ^ 2 ≤ ∑ p : Bx (2 * L) × Fin 4,
            τ ^ 2 * ‖Y p.2 (place y (pt p.1))‖ ^ 2 := sum_le_sum fun p _ ↦ by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (he2 p) 2
        _ = τ ^ 2 * ∑ z : Bx (2 * L), ∑ μ, ‖Y μ (place y (pt z))‖ ^ 2 := by
            rw [← mul_sum, Fintype.sum_prod_type]
        _ ≤ τ ^ 2 * (16 * S ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_turns_le hS y) (sq_nonneg _)
        _ = (4 * (τ * S)) ^ 2 := by ring
    have hen0 := en_nonneg (Γ := boxNet (2 * L)) (a := quats U y) (φ y)
    have hn := hU.sites y
    have hen : en (boxNet (2 * L)) (quats U y) (φ y) ≤ (L : ℝ) ^ 2 / 1000000 := by
      refine ht.energy.trans ?_
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 336 * (L : ℝ) ^ 2)
      linarith
    have hsq : √(en (boxNet (2 * L)) (quats U y) (φ y)) ≤ L / 1000 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hen.trans (le_of_eq ?_)⟩
      ring
    have hg : √(144 * (L : ℝ) ^ 2) = 12 * L := by
      rw [show 144 * (L : ℝ) ^ 2 = (12 * L) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hθ : L * (τ * S) * (L * (τ * S)) ≤ 1 / 1000000 * (1 / 1000000) :=
      mul_le_mul hτ hτ (by positivity) (by norm_num)
    obtain ⟨χ, h1, h2, h3⟩ := ht.low.exists_near (norm_quats U y) hdeg ht.three
      (g := 144 * (L : ℝ) ^ 2) (by positivity) ht.gap (by
        rw [ht.size]
        have := mul_le_mul_of_nonneg_right hen (by positivity : 0 ≤ 144 * (L : ℝ) ^ 2)
        have k1 : (L : ℝ) ^ 2 / 1000000 * (144 * (L : ℝ) ^ 2) = 144 / 1000000 * (L : ℝ) ^ 4 := by
          ring
        have k2 : 0 ≤ (L : ℝ) ^ 4 := by positivity
        linarith) he1 hts0 hκ
      (by positivity : 0 ≤ 4 * (τ * S)) hM (by
        rw [hg]
        linarith) (by
        rw [ht.size]
        have k1 : 144 * (L : ℝ) ^ 2 * (3 ^ 2 * (4 * (τ * S)) ^ 2 / 2 + 3 * (4 * (τ * S)) *
            √(en (boxNet (2 * L)) (quats U y) (φ y))) ≤ 144 * (L : ℝ) ^ 2 *
              (3 ^ 2 * (4 * (τ * S)) ^ 2 / 2 + 3 * (4 * (τ * S)) * (L / 1000)) := by gcongr
        refine k1.trans ?_
        have k2 : 144 * (L : ℝ) ^ 2 *
            (3 ^ 2 * (4 * (τ * S)) ^ 2 / 2 + 3 * (4 * (τ * S)) * (L / 1000)) =
            10368 * (L * (τ * S) * (L * (τ * S))) + 1728 / 1000 * (L : ℝ) ^ 2 * (L * (τ * S)) := by
          ring
        have k3 : 1728 / 1000 * (L : ℝ) ^ 2 * (L * (τ * S)) ≤
            1728 / 1000 * (L : ℝ) ^ 2 * (1 / 1000000) := by gcongr
        rw [k2]
        linarith) (by
        rw [ht.size, hg]
        have k1 : (12 * (L : ℝ) * (84 * (4 * (τ * S)))) ^ 2 =
            16257024 * (L * (τ * S) * (L * (τ * S))) := by ring
        rw [k1]
        linarith)
      wt_nonneg (wt_le hL) (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 4) (by
        rw [ht.size, one_div_mul_eq_div, mul_div_assoc, div_self (by positivity), mul_one])
      ht.mean
    refine ⟨χ, ?_, h2, h3.trans ?_⟩
    · rw [he3] at h1
      exact h1
    · rw [hg]
      have k1 : (111 * (12 * (L : ℝ) * (84 * (4 * (τ * S))))) ^ 2 =
          447552 ^ 2 * (L * (τ * S)) ^ 2 := by ring
      have k2 : (500000 * ((L : ℝ) * (τ * S))) ^ 2 = 500000 ^ 2 * (L * (τ * S)) ^ 2 := by ring
      rw [k1, k2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  choose φ' h1 h2 using key
  exact ⟨φ', h1, h2⟩

end Along

end

noncomputable section

open Finset Filter Topology
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D (pairing current)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

variable {L : ℕ} {Nc : Fin 4 → ℕ}

/-! ## Section 12. The averages along the curve -/

/-- What a weighted product of functions with a factor between them changes by. -/
theorem wip_change (w : Bx (2 * L) → ℝ) (a a' b b' t t' : Bx (2 * L) → ℍ) :
    wip w a' (fun z ↦ t' z * b' z) - wip w a (fun z ↦ t z * b z) =
      wip w a (fun z ↦ (t' z - t z) * b z) +
        (wip w (fun z ↦ a' z - a z) (fun z ↦ t z * b z) +
          wip w a (fun z ↦ t z * (b' z - b z))) +
        (wip w (fun z ↦ a' z - a z) (fun z ↦ (t' z - t z) * b z) +
          wip w a (fun z ↦ (t' z - t z) * (b' z - b z)) +
          wip w (fun z ↦ a' z - a z) (fun z ↦ t' z * (b' z - b z))) := by
  simp only [wip, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  simp only [← smul_sub, ← smul_add, star_sub]
  congr 1
  noncomm_ring

theorem sqrt_sz_mul_le {t χ : Bx (2 * L) → ℍ} {θ : ℝ} (hθ : 0 ≤ θ) (ht : ∀ z, ‖t z‖ ≤ θ) :
    √(sz fun z ↦ t z * χ z) ≤ θ * √(sz χ) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (sz_nonneg χ)]
  unfold sz
  rw [mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ht z) 2) (sq_nonneg _)

theorem norm_tilt_le {M v : ℍ} (hv : ‖v‖ = 1) (hM : 1 / 2 ≤ ‖M‖) : ‖tilt M v‖ ≤ 2 := by
  have hM0 : 0 < ‖M‖ := by linarith
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hM0.ne', hv]
  norm_num

variable [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

omit [∀ i, NeZero (Nc i)] in
theorem norm_wip_le_of {f g : Bx (2 * L) → ℍ} {A B : ℝ} (hA0 : 0 ≤ A) (hf : √(sz f) ≤ A)
    (hg : √(sz g) ≤ B) : ‖wip (wt L) f g‖ ≤ 1 / (L : ℝ) ^ 4 * (A * B) := by
  have hL : 0 < L := NeZero.pos L
  refine (norm_wip_le wt_nonneg (wt_le hL) (by positivity) f g).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul hf hg (Real.sqrt_nonneg _) hA0) (by positivity)

section Along

variable {U : Link4D (fine L Nc) → G} {φ φ' : Site4D Nc → Bx (2 * L) → ℍ}
  {Y : Fin 4 → Site4D (fine L Nc) → ℍ}
  (hY : ∀ μ x, (Y μ x).re = 0) {k : ℕ} {S τ : ℝ}

/-- **ONE COARSE LINK ALONG THE CURVE.** The noise at a coarse link after the turn, read in the new
    frames, is at most the noise before, plus its first order in the old frames, plus twice the
    first order of the change of the two frames, plus a term of the second order. -/
theorem link_expand (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (hS0 : 0 ≤ S)
    (hS : ∀ μ x, ‖Y μ x‖ ≤ S) (hτ0 : 0 ≤ τ) (hτ : L * (τ * S) ≤ 1 / 1000000)
    (hZ : ∀ y, sz (fun z ↦ φ' y z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2)
    (y : Site4D Nc) (ν : Fin 4) {v : ℍ} (hv : ‖v‖ = 1) :
    noise (avg (move U hY τ) φ' y ν) v ≤ noise (avg U φ y ν) v +
      2 * inner ℝ (tilt (avg U φ y ν) v) (wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) +
      2 * (|inner ℝ (tilt (avg U φ y ν) v) (wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦
          line U y ν z * φ (y + unitStep ν) z)| +
        |inner ℝ (tilt (avg U φ y ν) v) (wip (wt L) (φ y) fun z ↦
          line U y ν z * (φ' (y + unitStep ν) z - φ (y + unitStep ν) z))|) +
      100000000000000 * (L * (τ * S)) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hL' : (0 : ℝ) < L := by linarith
  have hts0 : 0 ≤ τ * S := mul_nonneg hτ0 hS0
  have h1 := tame_of_low hk hU (hF y)
  have h2 := tame_of_low hk hU (hF (y + unitStep ν))
  have hM := half_le_avg hk hU hF y ν
  have hline : ∀ z, ‖line (move U hY τ) y ν z - line U y ν z‖ ≤ L * (τ * S) := fun z ↦
    norm_part_move_sub_le U hY hS hτ0 y ν z L
  have hθ0 : 0 ≤ (L : ℝ) * (τ * S) := mul_nonneg hL'.le hts0
  set θ : ℝ := L * (τ * S) with hθ
  have hs : ∀ y, √(sz fun z ↦ φ' y z - φ y z) ≤ 500000 * θ := fun y ↦
    Real.sqrt_le_iff.mpr ⟨by positivity, hZ y⟩
  have s1 : √(sz (φ y)) ≤ 4 * (L : ℝ) ^ 2 := h1.sqrt_size.le
  have s2 : √(sz (φ (y + unitStep ν))) = 4 * (L : ℝ) ^ 2 := h2.sqrt_size
  have g1 : √(sz fun z ↦ (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) ≤
      θ * (4 * (L : ℝ) ^ 2) := (sqrt_sz_mul_le hθ0 hline).trans_eq (by rw [s2])
  have g2 : √(sz fun z ↦ line U y ν z * φ (y + unitStep ν) z) ≤ 4 * (L : ℝ) ^ 2 :=
    le_of_eq (by rw [sz_line, s2])
  have g3 : √(sz fun z ↦ line U y ν z * (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)) ≤
      500000 * θ := by
    rw [sz_line U y ν fun z ↦ φ' (y + unitStep ν) z - φ (y + unitStep ν) z]
    exact hs _
  have g4 : √(sz fun z ↦ (line (move U hY τ) y ν z - line U y ν z) *
      (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)) ≤ θ * (500000 * θ) :=
    (sqrt_sz_mul_le hθ0 hline).trans (mul_le_mul_of_nonneg_left (hs _) hθ0)
  have g5 : √(sz fun z ↦ line (move U hY τ) y ν z *
      (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)) ≤ 500000 * θ := by
    rw [sz_line (move U hY τ) y ν fun z ↦ φ' (y + unitStep ν) z - φ (y + unitStep ν) z]
    exact hs _
  have p4 : 1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4 = 1 := one_div_mul_cancel (by positivity)
  have p24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have p04 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
  have hW : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 4 := by positivity
  have p2 : 1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left p24 hW).trans_eq p4
  have p0 : 1 / (L : ℝ) ^ 4 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left p04 hW
    rwa [mul_one, p4] at this
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  -- the six terms of the change of the average
  have b1 : ‖wip (wt L) (φ y) fun z ↦
      (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z‖ ≤ 16 * θ := by
    refine (norm_wip_le_of (by positivity) s1 g1).trans (le_of_eq ?_)
    calc 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (θ * (4 * (L : ℝ) ^ 2))) =
          16 * θ * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by ring
      _ = 16 * θ := by rw [p4, mul_one]
  have b2 : ‖wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦
      line U y ν z * φ (y + unitStep ν) z‖ ≤ 2000000 * θ := by
    refine (norm_wip_le_of (by positivity) (hs y) g2).trans ?_
    calc 1 / (L : ℝ) ^ 4 * (500000 * θ * (4 * (L : ℝ) ^ 2)) =
          2000000 * θ * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2) := by ring
      _ ≤ 2000000 * θ * 1 := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = 2000000 * θ := mul_one _
  have b3 : ‖wip (wt L) (φ y) fun z ↦
      line U y ν z * (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)‖ ≤ 2000000 * θ := by
    refine (norm_wip_le_of (by positivity) s1 g3).trans ?_
    calc 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (500000 * θ)) =
          2000000 * θ * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2) := by ring
      _ ≤ 2000000 * θ * 1 := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = 2000000 * θ := mul_one _
  have b4 : ‖wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦
      (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z‖ ≤ 2000000 * θ ^ 2 := by
    refine (norm_wip_le_of (by positivity) (hs y) g1).trans ?_
    calc 1 / (L : ℝ) ^ 4 * (500000 * θ * (θ * (4 * (L : ℝ) ^ 2))) =
          2000000 * θ ^ 2 * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2) := by ring
      _ ≤ 2000000 * θ ^ 2 * 1 := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = 2000000 * θ ^ 2 := mul_one _
  have b5 : ‖wip (wt L) (φ y) fun z ↦ (line (move U hY τ) y ν z - line U y ν z) *
      (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)‖ ≤ 2000000 * θ ^ 2 := by
    refine (norm_wip_le_of (by positivity) s1 g4).trans ?_
    calc 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (θ * (500000 * θ))) =
          2000000 * θ ^ 2 * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 2) := by ring
      _ ≤ 2000000 * θ ^ 2 * 1 := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = 2000000 * θ ^ 2 := mul_one _
  have b6 : ‖wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦ line (move U hY τ) y ν z *
      (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)‖ ≤ 250000000000 * θ ^ 2 := by
    refine (norm_wip_le_of (by positivity) (hs y) g5).trans ?_
    calc 1 / (L : ℝ) ^ 4 * (500000 * θ * (500000 * θ)) =
          250000000000 * θ ^ 2 * (1 / (L : ℝ) ^ 4) := by ring
      _ ≤ 250000000000 * θ ^ 2 * 1 := mul_le_mul_of_nonneg_left p0 (by positivity)
      _ = 250000000000 * θ ^ 2 := mul_one _
  have he : avg (move U hY τ) φ' y ν - avg U φ y ν = _ :=
    wip_change (wt L) (φ y) (φ' y) (φ (y + unitStep ν)) (φ' (y + unitStep ν)) (line U y ν)
      (line (move U hY τ) y ν)
  set A1 := wip (wt L) (φ y) fun z ↦
    (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z
  set B1 := wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦ line U y ν z * φ (y + unitStep ν) z
  set C1 := wip (wt L) (φ y) fun z ↦
    line U y ν z * (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)
  set Q1 := wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦
    (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z
  set Q2 := wip (wt L) (φ y) fun z ↦ (line (move U hY τ) y ν z - line U y ν z) *
    (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)
  set Q3 := wip (wt L) (fun z ↦ φ' y z - φ y z) fun z ↦ line (move U hY τ) y ν z *
    (φ' (y + unitStep ν) z - φ (y + unitStep ν) z)
  set δ := tilt (avg U φ y ν) v with hδ
  have hq : ‖Q1 + Q2 + Q3‖ ≤ 260000000000 * θ ^ 2 := by
    have t1 := norm_add_le (Q1 + Q2) Q3
    have t2 := norm_add_le Q1 Q2
    linarith
  have hθ3 : θ ^ 2 ≤ 1 / 1000000 * θ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hτ hθ0
  have hn : ‖avg (move U hY τ) φ' y ν - avg U φ y ν‖ ≤ 5000000 * θ := by
    rw [he]
    have t1 := norm_add_le (A1 + (B1 + C1)) (Q1 + Q2 + Q3)
    have t2 := norm_add_le A1 (B1 + C1)
    have t3 := norm_add_le B1 C1
    linarith
  have hn2 : ‖avg (move U hY τ) φ' y ν - avg U φ y ν‖ ^ 2 ≤ 25000000000000 * θ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (le_of_eq ?_)
    ring
  have hin : inner ℝ δ (avg (move U hY τ) φ' y ν - avg U φ y ν) =
      inner ℝ δ A1 + (inner ℝ δ B1 + inner ℝ δ C1) + inner ℝ δ (Q1 + Q2 + Q3) := by
    rw [he, inner_add_right, inner_add_right, inner_add_right δ B1 C1]
  have hq2 : inner ℝ δ (Q1 + Q2 + Q3) ≤ 520000000000 * θ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc ‖δ‖ * ‖Q1 + Q2 + Q3‖ ≤ 2 * (260000000000 * θ ^ 2) :=
          mul_le_mul (norm_tilt_le hv hM) hq (norm_nonneg _) (by norm_num)
      _ = 520000000000 * θ ^ 2 := by ring
  have c1 := le_abs_self (inner ℝ δ B1)
  have c2 := le_abs_self (inner ℝ δ C1)
  have hle := noise_le hM (avg (move U hY τ) φ' y ν) v
  rw [← hδ, hin] at hle
  linarith

/-- The same with the price of the change of the frames. -/
theorem link_along (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (hS0 : 0 ≤ S)
    (hS : ∀ μ x, ‖Y μ x‖ ≤ S) (hτ0 : 0 ≤ τ) (hτ : L * (τ * S) ≤ 1 / 1000000)
    (hρ : ∀ y, ∃ ρ : ℝ, wip (wt L) (fun z ↦ φ' y z - φ y z) (φ y) = ρ • (1 : ℍ))
    (hZ : ∀ y, sz (fun z ↦ φ' y z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2)
    (y : Site4D Nc) (ν : Fin 4) {v : ℍ} (hv : ‖v‖ = 1) :
    noise (avg (move U hY τ) φ' y ν) v ≤ noise (avg U φ y ν) v +
      2 * inner ℝ (tilt (avg U φ y ν) v) (wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) +
      408000000 * (τ * S / L) * (noise (avg U φ y ν) v + load U y ν) +
      100000000000000 * (L * (τ * S)) ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hts0 : 0 ≤ τ * S := mul_nonneg hτ0 hS0
  have hZ0 : 0 ≤ 500000 * ((L : ℝ) * (τ * S)) := by positivity
  have pay := frames_pay hk hU hF y ν hv (ζ := fun y z ↦ φ' y z - φ y z) hρ
    (Z := fun _ ↦ 500000 * ((L : ℝ) * (τ * S))) (fun _ ↦ hZ0) hZ
  have hcoef : 204 / (L : ℝ) ^ 2 * (500000 * (L * (τ * S)) + 500000 * (L * (τ * S))) =
      204000000 * (τ * S / L) := by
    have e1 : (L : ℝ) / L ^ 2 = 1 / L := by
      rw [sq, div_mul_cancel_left₀ hL'.ne', one_div]
    calc 204 / (L : ℝ) ^ 2 * (500000 * (L * (τ * S)) + 500000 * (L * (τ * S))) =
          204000000 * (τ * S) * ((L : ℝ) / L ^ 2) := by ring
      _ = _ := by
          rw [e1]
          ring
  rw [hcoef] at pay
  have := link_expand hY hk hU hF hS0 hS hτ0 hτ hZ y ν hv
  linarith

/-- **THE FUNCTIONAL ALONG THE CURVE** with the new frames, by the functional in the old frames. -/
theorem value_along (V : Link4D Nc → G) (hk : L = 2 ^ k) (hU : Calm U)
    (hF : Framed U φ) (hS0 : 0 ≤ S) (hS : ∀ μ x, ‖Y μ x‖ ≤ S) (hτ0 : 0 ≤ τ)
    (hτ : L * (τ * S) ≤ 1 / 1000000)
    (hρ : ∀ y, ∃ ρ : ℝ, wip (wt L) (fun z ↦ φ' y z - φ y z) (φ y) = ρ • (1 : ℍ))
    (hZ : ∀ y, sz (fun z ↦ φ' y z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2) :
    value V (move U hY τ) φ' ≤ value V U φ +
      (bend U hY φ (fun y ν ↦ tilt (avg U φ y ν) (quat (V (y, ν)))) τ - act U) +
      10000000000000000 * (τ * S / L) * value V U φ +
      400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hκ : 0 ≤ τ * S / L := div_nonneg (mul_nonneg hτ0 hS0) hL'.le
  have key := sum_le_sum fun y (_ : y ∈ (univ : Finset (Site4D Nc))) ↦
    sum_le_sum fun ν (_ : ν ∈ (univ : Finset (Fin 4))) ↦
      link_along hY hk hU hF hS0 hS hτ0 hτ hρ hZ y ν (quat_unit (V (y, ν)))
  have e : ∀ (f g h : Site4D Nc → Fin 4 → ℝ) (c q : ℝ),
      ∑ y, ∑ ν, (f y ν + g y ν + c * (f y ν + h y ν) + q) =
        ∑ y, ∑ ν, f y ν + ∑ y, ∑ ν, g y ν + c * (∑ y, ∑ ν, f y ν + ∑ y, ∑ ν, h y ν) +
          (Fintype.card (Site4D Nc) : ℝ) * (4 * q) := by
    intro f g h c q
    have e1 : ∀ y, ∑ ν, (f y ν + g y ν + c * (f y ν + h y ν) + q) =
        ∑ ν, f y ν + ∑ ν, g y ν + c * (∑ ν, f y ν + ∑ ν, h y ν) + 4 * q := by
      intro y
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [sum_congr rfl fun y _ ↦ e1 y, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have key2 := key.trans_eq (e _ _ _ _ _)
  have hN := noises_nonneg V U φ
  have hload := sum_load_le U
  have hact := act_nonneg U
  have hv : value V U φ = act U + ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) := rfl
  have hmain : 408000000 * (τ * S / L) * (∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) +
      ∑ y, ∑ ν, load U y ν) ≤ 10000000000000000 * (τ * S / L) * value V U φ := by
    have h1 : ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) + ∑ y, ∑ ν, load U y ν ≤
        23000000 * value V U φ := by
      rw [hv]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 408000000 * (τ * S / L))
    have h3 : 0 ≤ τ * S / L * value V U φ := mul_nonneg hκ (by rw [hv]; linarith)
    linarith
  have hb : bend U hY φ (fun y ν ↦ tilt (avg U φ y ν) (quat (V (y, ν)))) τ =
      act (move U hY τ) + ∑ y, ∑ ν, 2 * inner ℝ (tilt (avg U φ y ν) (quat (V (y, ν))))
        (wip (wt L) (φ y) fun z ↦
          (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) := rfl
  have hv' : value V (move U hY τ) φ' = act (move U hY τ) +
      ∑ y, ∑ ν, noise (avg (move U hY τ) φ' y ν) (quat (V (y, ν))) := rfl
  rw [hv', hb]
  linarith

/-! ## Section 13. The least field balances its force with the spread current -/

/-- Half the gradients of the noises at the coarse links. -/
def slope (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (y : Site4D Nc)
    (ν : Fin 4) : ℍ := tilt (avg U φ y ν) (quat (V (y, ν)))

include hY in
/-- **THE FIRST ORDER OF THE FUNCTIONAL AT A LEAST FIELD** is at least minus a term of the second
    order in the field with the factor `1 / L`: the frames change along the curve, and the change is
    paid by the noises and the plaquettes. -/
theorem first_order (hk : L = 2 ^ k) {V : Link4D Nc → G} (h : IsLeast V U φ)
    (hU : Calm U) (hS0 : 0 ≤ S) (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) :
    0 ≤ (∑ ν, pairing (Y ν) ((2 : ℝ) • force U ν + spread U φ (slope V U φ) ν)) +
      10000000000000000 * (S / L) * value V U φ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set c1 : ℝ := 10000000000000000 * (S / L) * value V U φ with hc1
  set c2 : ℝ := 400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * S) ^ 2 with hc2
  have hd := (hasDerivAt_bend U hY (φ := φ) (δ := slope V U φ)).tendsto_slope_zero_right
  have hid : Tendsto (fun τ : ℝ ↦ c2 * τ) (𝓝[>] 0) (𝓝 (c2 * 0)) :=
    ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht := (hd.add_const c1).add hid
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ τ⁻¹ • (bend U hY φ (slope V U φ) (0 + τ) -
      bend U hY φ (slope V U φ) 0) + c1 + c2 * τ := by
    have hb : 0 < 1 / (1000000 * ((L : ℝ) * (S + 1))) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hb] with τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    have hsmall : (L : ℝ) * (τ * S) ≤ 1 / 1000000 := by
      rw [lt_div_iff₀ (by positivity)] at hτ1
      have h1 : 0 ≤ τ * (L : ℝ) := by positivity
      linarith
    obtain ⟨φ', hF', hφ'⟩ := exists_frames hY hk hU h.1 hS0 hS hτ0.le hsmall
    have hv := value_along hY V hk hU h.1 hS0 (norm_le_of_sum hS0 hS) hτ0.le hsmall
      (fun y ↦ (hφ' y).1) (fun y ↦ (hφ' y).2)
    have hl := h.2 _ _ hF'
    have h1 : 0 ≤ (bend U hY φ (slope V U φ) τ - act U) +
        10000000000000000 * (τ * S / L) * value V U φ +
        400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2 := by
      have h2 := hl.trans hv
      have h3 : bend U hY φ (slope V U φ) τ =
        bend U hY φ (fun y ν ↦ tilt (avg U φ y ν) (quat (V (y, ν)))) τ := rfl
      rw [h3]
      linarith
    have h2 := mul_nonneg (inv_nonneg.mpr hτ0.le) h1
    have h3 : τ⁻¹ * ((bend U hY φ (slope V U φ) τ - act U) +
        10000000000000000 * (τ * S / L) * value V U φ +
        400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2) =
        τ⁻¹ * (bend U hY φ (slope V U φ) τ - act U) + c1 + c2 * τ := by
      calc _ = τ⁻¹ * (bend U hY φ (slope V U φ) τ - act U) + τ⁻¹ * τ * c1 +
            τ⁻¹ * τ * (c2 * τ) := by
            rw [hc1, hc2]
            ring
        _ = _ := by rw [inv_mul_cancel₀ hτ0.ne', one_mul, one_mul]
    rw [zero_add, bend_zero, smul_eq_mul, ← h3]
    exact h2
  have hlim := ge_of_tendsto ht he
  linarith

/-- **THE BALANCE.** At a least field of small action twice the force and the spread current of the
    noises cancel up to a field whose square norm is at most a number times the value of the
    functional over `L`. -/
theorem balance (hk : L = 2 ^ k) {V : Link4D Nc → G} (h : IsLeast V U φ)
    (hU : Calm U) :
    √(∑ ν, mass ((2 : ℝ) • force U ν + spread U φ (slope V U φ) ν)) ≤
      10000000000000000 / L * value V U φ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hval : 0 ≤ value V U φ := (act_nonneg U).trans (act_le_value V U φ)
  set X : Fin 4 → Λ → ℍ := fun ν ↦ (2 : ℝ) • force U ν + spread U φ (slope V U φ) ν with hX
  change √(∑ ν, mass (X ν)) ≤ 10000000000000000 / L * value V U φ
  set m : ℝ := ∑ ν, mass (X ν) with hm
  have hm0 : 0 ≤ m := sum_nonneg fun ν _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  have hre : ∀ μ x, (-X μ x).re = 0 := by
    intro μ x
    change (-((2 : ℝ) • (current U μ x * (u U μ x)⁻¹).im + spread U φ (slope V U φ) μ x)).re = 0
    rw [Quaternion.re_neg, Quaternion.re_add, Quaternion.re_smul, Quaternion.re_im, re_spread,
      smul_zero, add_zero, neg_zero]
  have hS : ∑ μ, ∑ x, ‖-X μ x‖ ^ 2 ≤ √m ^ 2 := by
    rw [Real.sq_sqrt hm0, hm]
    exact le_of_eq (sum_congr rfl fun μ _ ↦ sum_congr rfl fun x _ ↦ by rw [norm_neg])
  have key : 0 ≤ (∑ ν, pairing (fun x ↦ -X ν x) (X ν)) +
      10000000000000000 * (√m / L) * value V U φ :=
    first_order (Y := fun μ x ↦ -X μ x) hre hk h hU (Real.sqrt_nonneg m) hS
  have e : ∑ ν, pairing (fun x ↦ -X ν x) (X ν) = -m := by
    rw [hm, ← sum_neg_distrib]
    refine sum_congr rfl fun ν _ ↦ ?_
    unfold pairing mass
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [inner_neg_left, real_inner_self_eq_norm_sq]
  rw [e] at key
  by_cases h0 : √m = 0
  · rw [h0]
    positivity
  · have hpos : 0 < √m := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    refine le_of_mul_le_mul_left ?_ hpos
    rw [Real.mul_self_sqrt hm0]
    calc m ≤ 10000000000000000 * (√m / L) * value V U φ := by linarith
      _ = √m * (10000000000000000 / L * value V U φ) := by ring

/-- The force at a least field and half the spread current, in one direction. -/
theorem remainder_le (hk : L = 2 ^ k) {V : Link4D Nc → G} (h : IsLeast V U φ)
    (hU : Calm U) (j : Fin 4) :
    √(mass (force U j + (1 / 2 : ℝ) • spread U φ (slope V U φ) j)) ≤
      5000000000000000 / L * value V U φ := by
  have hb := balance hk h hU
  set m : ℝ := ∑ ν, mass ((2 : ℝ) • force U ν + spread U φ (slope V U φ) ν) with hm
  have hm0 : 0 ≤ m := sum_nonneg fun ν _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  have h1 : mass ((2 : ℝ) • force U j + spread U φ (slope V U φ) j) ≤ m :=
    single_le_sum (f := fun ν ↦ mass ((2 : ℝ) • force U ν + spread U φ (slope V U φ) ν))
      (fun ν _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _) (mem_univ j)
  have h2 : mass (force U j + (1 / 2 : ℝ) • spread U φ (slope V U φ) j) =
      (1 / 2) ^ 2 * mass ((2 : ℝ) • force U j + spread U φ (slope V U φ) j) := by
    unfold mass
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    have e : (force U j + (1 / 2 : ℝ) • spread U φ (slope V U φ) j) x =
        (1 / 2 : ℝ) • ((2 : ℝ) • force U j + spread U φ (slope V U φ) j) x := by
      change force U j x + (1 / 2 : ℝ) • spread U φ (slope V U φ) j x =
        (1 / 2 : ℝ) • ((2 : ℝ) • force U j x + spread U φ (slope V U φ) j x)
      rw [smul_add, smul_smul]
      norm_num
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : √(mass (force U j + (1 / 2 : ℝ) • spread U φ (slope V U φ) j)) ≤ 1 / 2 * √m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [h2, mul_pow, Real.sq_sqrt hm0]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  calc _ ≤ 1 / 2 * √m := h3
    _ ≤ 1 / 2 * (10000000000000000 / L * value V U φ) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end Along

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D
  (rotate rotate_val rotate_re advance advance_at rise)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next next_up up up_zero UnitField defect defect_nonneg run norm_run)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 norm_ladder_le_sum)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

/-! ## Section 14. Quaternions carried by units -/

theorem norm_im_le' (p : ℍ) : ‖p.im‖ ≤ ‖p‖ := by
  by_cases h0 : ‖p.im‖ = 0
  · rw [h0]
    exact norm_nonneg _
  have hpos : 0 < ‖p.im‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  refine le_of_mul_le_mul_left ?_ hpos
  calc ‖p.im‖ * ‖p.im‖ = inner ℝ p.im p.im := (real_inner_self_eq_norm_mul_norm _).symm
    _ = inner ℝ p.im p := inner_im (Quaternion.re_im p) p
    _ ≤ ‖p.im‖ * ‖p‖ := real_inner_le_norm _ _

/-- A rotation keeps the imaginary part. -/
theorem rotate_im {q : ℍ} (hq : q ≠ 0) (v : ℍ) : rotate q v.im = (rotate q v).im := by
  have h1 : rotate q (v.re : ℍ) = (v.re : ℍ) := by
    rw [rotate_val, ← Quaternion.coe_commutes, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  rw [← Quaternion.sub_re_self v, map_sub, h1, ← Quaternion.sub_re_self (rotate q v),
    rotate_re hq]

theorem star_mul_self_one {q : ℍ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [star_mul_self', hq]
  simp

theorem mul_star_self_one {q : ℍ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [mul_star_self', hq]
  simp

/-- **A QUANTITY CARRIED ALONG TWO SIDES OF A LADDER.** The products `R` and `R'` along the two
    sides, the first rung `a` and the last rung `q`: what is carried along the far side and the last
    rung is what is carried along the near side, up to the defect of the ladder and up to the change
    along the first rung. -/
theorem norm_carry_sub_le {R R' q a s s' : ℍ} (hR : ‖R‖ = 1) (hR' : ‖R'‖ = 1) (hq : ‖q‖ = 1)
    (ha : ‖a‖ = 1) :
    ‖q * (star R' * s' * R') * star q - star R * s * R‖ ≤
      2 * (‖R * q - a * R'‖ * ‖s'‖) + ‖a * s' * star a - s‖ := by
  have r1 := star_mul_self_one hR
  have r2 := mul_star_self_one hR'
  set P : ℍ := R * q * star R' with hP
  have hP1 : ‖P‖ = 1 := by
    rw [hP, norm_mul, norm_mul, norm_star, hR, hq, hR']
    norm_num
  have e1 : q * (star R' * s' * R') * star q = star R * (P * s' * star P) * R := by
    have e : star P = R' * star q * star R := by
      rw [hP, star_mul, star_mul, star_star, mul_assoc]
    rw [e, hP]
    calc q * (star R' * s' * R') * star q =
          1 * q * (star R' * s' * R') * star q * 1 := by rw [one_mul, mul_one]
      _ = star R * R * q * (star R' * s' * R') * star q * (star R * R) := by rw [r1]
      _ = _ := by noncomm_ring
  have e2 : P - a = (R * q - a * R') * star R' := by
    calc P - a = R * q * star R' - a * 1 := by rw [mul_one]
      _ = R * q * star R' - a * (R' * star R') := by rw [r2]
      _ = _ := by noncomm_ring
  have e3 : ‖P - a‖ = ‖R * q - a * R'‖ := by rw [e2, norm_mul, norm_star, hR', mul_one]
  have e4 : q * (star R' * s' * R') * star q - star R * s * R =
      star R * ((P - a) * s' * star P + a * s' * star (P - a) + (a * s' * star a - s)) * R := by
    rw [e1, star_sub]
    noncomm_ring
  rw [e4, norm_mul, norm_mul, norm_star, hR, one_mul, mul_one, ← e3]
  have t1 := norm_add_le ((P - a) * s' * star P + a * s' * star (P - a)) (a * s' * star a - s)
  have t2 := norm_add_le ((P - a) * s' * star P) (a * s' * star (P - a))
  have t3 : ‖(P - a) * s' * star P‖ = ‖P - a‖ * ‖s'‖ := by
    rw [norm_mul, norm_mul, norm_star, hP1, mul_one]
  have t4 : ‖a * s' * star (P - a)‖ = ‖P - a‖ * ‖s'‖ := by
    rw [norm_mul, norm_mul, norm_star, ha, one_mul, mul_comm]
  linarith

/-! ## Section 15. The curl of the spread current -/

theorem sum_next {m : ℕ} {E : Type*} [AddCommMonoid E] (μ : Fin 4) (F : Bx m → E)
    (h0 : ∀ z, (z μ).val = 0 → F z = 0) :
    ∑ z, F z = ∑ z : Bx m, if (z μ).val + 1 < m then F ((boxNet m).tgt (z, μ)) else 0 := by
  have e1 : ∑ z, F z = ∑ z with 0 < (z μ).val, F z :=
    (sum_filter_of_ne fun z _ hz ↦ Nat.pos_of_ne_zero fun h ↦ hz (h0 z h)).symm
  rw [e1, ← sum_filter]
  symm
  refine sum_nbij' (fun z ↦ (boxNet m).tgt (z, μ)) (back μ) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro z hz
    have h := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    show 0 < ((boxNet m).tgt (z, μ) μ).val
    rw [tgt_eq, Function.update_self, sc_val, ite_eq_left h]
    exact Nat.succ_pos _
  · intro z hz
    have h := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    show (back μ z μ).val + 1 < m
    rw [back, Function.update_self, pd_val]
    have := (z μ).isLt
    omega
  · intro z hz
    have h := (mem_filter.mp hz).2
    change back μ ((boxNet m).tgt (z, μ)) = z
    have e : pd (sc (z μ)) = z μ := by
      have h1 := pd_val (sc (z μ))
      have h2 := sc_val (z μ)
      rw [ite_eq_left h] at h2
      exact Fin.ext (by omega)
    rw [back, tgt_eq, Function.update_idem, Function.update_self, e, Function.update_eq_self]
  · intro z hz
    have h := (mem_filter.mp hz).2
    change (boxNet m).tgt (back μ z, μ) = z
    have e : sc (pd (z μ)) = z μ := by
      have h1 := pd_val (z μ)
      have h2 := sc_val (pd (z μ))
      have h3 := (z μ).isLt
      rw [ite_eq_left (by omega)] at h2
      exact Fin.ext (by omega)
    rw [tgt_eq, back, Function.update_idem, Function.update_self, e, Function.update_eq_self]

section Spikes

variable {N : Fin 4 → ℕ} [∀ i, NeZero (N i)]

omit [∀ i, NeZero (N i)] in
theorem advance_spike (U : Link4D N → G) (μ : Fin 4) (p : Site4D N) (q : ℍ) :
    advance U μ (spike (p + unitStep μ) q) = spike p (rotate (u U μ p) q) := by
  funext x
  rw [advance_at]
  unfold spike
  by_cases h : x = p
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]
  · have h2 : ¬x + unitStep μ = p + unitStep μ := fun e ↦ h (add_right_cancel e)
    rw [ite_eq_right h, ite_eq_right h2, map_zero]

omit [∀ i, NeZero (N i)] in
theorem spike_zero (p : Site4D N) : spike p (0 : ℍ) = 0 := by
  funext x
  exact ite_self _

omit [∀ i, NeZero (N i)] in
theorem spike_add (p : Site4D N) (a b : ℍ) : spike p (a + b) = spike p a + spike p b := by
  funext x
  change (if x = p then a + b else 0) = (if x = p then a else 0) + if x = p then b else 0
  split_ifs
  · rfl
  · rw [add_zero]

/-- The square norm of a sum of spikes no more than `n` of which are at one site. -/
theorem mass_sum_spike_le {ι : Type*} (s : Finset ι) (p : ι → Site4D N) (v : ι → ℍ) {n : ℝ}
    (hn : ∀ x, (∑ i ∈ s, if p i = x then (1 : ℝ) else 0) ≤ n) :
    mass (∑ i ∈ s, spike (p i) (v i)) ≤ n * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have h1 : ∀ x, ‖(∑ i ∈ s, spike (p i) (v i)) x‖ ^ 2 ≤
      n * ∑ i ∈ s, if p i = x then ‖v i‖ ^ 2 else 0 := by
    intro x
    have h2 : ‖(∑ i ∈ s, spike (p i) (v i)) x‖ ≤
        ∑ i ∈ s, (if p i = x then (1 : ℝ) else 0) * (if p i = x then ‖v i‖ else 0) := by
      rw [Finset.sum_apply]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      change ‖if x = p i then v i else 0‖ ≤ _
      by_cases h : x = p i
      · rw [ite_eq_left h, ite_eq_left h.symm, ite_eq_left h.symm, one_mul]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, norm_zero]
    have h3 := sum_mul_sq_le_sq_mul_sq s (fun i ↦ if p i = x then (1 : ℝ) else 0)
      (fun i ↦ if p i = x then ‖v i‖ else 0)
    have h4 : ∑ i ∈ s, (if p i = x then (1 : ℝ) else 0) ^ 2 =
        ∑ i ∈ s, if p i = x then (1 : ℝ) else 0 :=
      sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
    have h5 : ∑ i ∈ s, (if p i = x then ‖v i‖ else 0) ^ 2 =
        ∑ i ∈ s, if p i = x then ‖v i‖ ^ 2 else 0 :=
      sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
    have h6 : 0 ≤ ∑ i ∈ s, if p i = x then ‖v i‖ ^ 2 else 0 :=
      sum_nonneg fun i _ ↦ by
        split_ifs
        · exact sq_nonneg _
        · exact le_rfl
    rw [h4, h5] at h3
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      (h3.trans (mul_le_mul_of_nonneg_right (hn x) h6))
  calc mass (∑ i ∈ s, spike (p i) (v i)) = ∑ x, ‖(∑ i ∈ s, spike (p i) (v i)) x‖ ^ 2 := rfl
    _ ≤ ∑ x, n * ∑ i ∈ s, if p i = x then ‖v i‖ ^ 2 else 0 := sum_le_sum fun x _ ↦ h1 x
    _ = n * ∑ i ∈ s, ‖v i‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun i _ ↦ (sum_ite_eq univ (p i) _).trans (ite_eq_left (mem_univ _))

end Spikes

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- **COUNTING THE LINES.** The sums of a nonnegative function along the lines of `L` sites from the
    sites of all cubes add up to at most `16 L` times its sum over the torus. -/
theorem sum_lines_le (ν : Fin 4) {F : Λ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∑ j ∈ range L, F (place y (up (pt z) ν j)) ≤
      16 * L * ∑ x, F x := by
  have h1 : ∀ j : ℕ, ∑ y : Site4D Nc, ∑ z : Bx (2 * L), F (place y (up (pt z) ν j)) ≤
      16 * ∑ x, F x := by
    intro j
    refine (sum_place_le (L := L) (Nc := Nc) 2 (Pi.single ν (j : ℤ)) hF).trans (le_of_eq ?_)
    push_cast
    norm_num
  calc _ = ∑ j ∈ range L, ∑ y : Site4D Nc, ∑ z : Bx (2 * L), F (place y (up (pt z) ν j)) :=
        (sum_congr rfl fun y _ ↦ sum_comm).trans sum_comm
    _ ≤ ∑ _j ∈ range L, 16 * ∑ x, F x := sum_le_sum fun j _ ↦ h1 j
    _ = 16 * L * ∑ x, F x := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

variable (U : Link4D (fine L Nc) → G) (φ : Site4D Nc → Bx (2 * L) → ℍ) (δ : Site4D Nc → Fin 4 → ℍ)

/-- The noise at the next site, carried back to the line, less the noise on the line. -/
def shear (y : Site4D Nc) (ν μ : Fin 4) (z : Bx (2 * L)) (j : ℕ) : ℍ :=
  rotate (fld U y (up (pt z) ν j) μ) (bead U φ δ y ν ((boxNet (2 * L)).tgt (z, μ)) j).im -
    (bead U φ δ y ν z j).im

/-- The part of the curl from the change of the weights. -/
def curlA (ν μ : Fin 4) : Λ → ℍ := ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
  spike (place y (up (pt z) ν j)) ((2 * (wn L z μ - wt L z)) • (bead U φ δ y ν z j).im)

/-- The part of the curl from the change of the noises. -/
def curlB (ν μ : Fin 4) : Λ → ℍ := ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
  spike (place y (up (pt z) ν j)) ((2 * wn L z μ) • shear U φ δ y ν μ z j)

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem fld_ne (y : Site4D Nc) (v : Fin 4 → ℤ) (μ : Fin 4) : fld U y v μ ≠ 0 := by
  intro h
  have h1 := unit_fld U y v μ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

omit [NeZero L] in
/-- **THE DIFFERENCE OF THE SPREAD CURRENT ALONG A DIRECTION**: a summation by parts moves it to the
    weights and to the noises. -/
theorem rise_spread (ν μ : Fin 4) :
    rise U μ (spread U φ δ ν) = curlA U φ δ ν μ + curlB U φ δ ν μ := by
  have h1 : advance U μ (spread U φ δ ν) = ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      spike (place y (up (pt z) ν j)) ((2 * wn L z μ) •
        rotate (fld U y (up (pt z) ν j) μ)
          (bead U φ δ y ν ((boxNet (2 * L)).tgt (z, μ)) j).im) := by
    rw [spread, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_sum, sum_next μ]
    · refine sum_congr rfl fun z _ ↦ ?_
      by_cases h : (z μ).val + 1 < 2 * L
      · rw [ite_eq_left h, map_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [wt_tgt h, pt_tgt h, ← next_up, place_next, advance_spike, map_smul]
        rfl
      · rw [ite_eq_right h]
        symm
        refine sum_eq_zero fun j _ ↦ ?_
        rw [wn_last h, mul_zero, zero_smul, spike_zero]
    · intro z hz
      rw [wt_first hz]
      simp only [mul_zero, zero_smul, spike_zero, sum_const_zero, map_zero]
  change advance U μ (spread U φ δ ν) - spread U φ δ ν = _
  rw [h1, spread, curlA, curlB, sub_eq_iff_eq_add, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← spike_add, ← spike_add]
  congr 1
  rw [shear, smul_sub, mul_sub, sub_smul]
  abel

variable {U φ δ}

omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
theorem norm_seed_le (hφ : ∀ y z, ‖φ y z‖ ≤ 3) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) :
    ‖seed U φ δ y ν z‖ ≤ 9 * ‖δ y ν‖ := by
  rw [seed, norm_mul, norm_mul, norm_star, norm_mul, norm_line, one_mul]
  calc ‖φ y z‖ * ‖δ y ν‖ * ‖φ (y + unitStep ν) z‖ ≤ 3 * ‖δ y ν‖ * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hφ y z) (norm_nonneg _)) (hφ _ z) (norm_nonneg _)
          (by positivity)
    _ = 9 * ‖δ y ν‖ := by ring

omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
theorem norm_bead_le (hφ : ∀ y z, ‖φ y z‖ ≤ 3) (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L))
    (j : ℕ) : ‖(bead U φ δ y ν z j).im‖ ≤ 9 * ‖δ y ν‖ := by
  refine (norm_im_le' _).trans ?_
  rw [bead, norm_mul, norm_mul, norm_star, norm_part, one_mul, mul_one]
  exact norm_seed_le hφ y ν z

/-- **THE PART FROM THE WEIGHTS IS SMALL AT EVERY SITE.** -/
theorem norm_curlA_le {D : ℝ} (hD0 : 0 ≤ D) (hφ : ∀ y z, ‖φ y z‖ ≤ 3) (hδ : ∀ y ν, ‖δ y ν‖ ≤ D)
    (ν μ : Fin 4) (x : Λ) : ‖curlA U φ δ ν μ x‖ ≤ 288 / (L : ℝ) ^ 4 * D := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set F : Λ → ℝ := fun x' ↦ if x' = x then 18 / (L : ℝ) ^ 5 * D else 0 with hF
  have hF0 : ∀ x', 0 ≤ F x' := by
    intro x'
    change 0 ≤ if x' = x then 18 / (L : ℝ) ^ 5 * D else 0
    split_ifs
    · positivity
    · exact le_rfl
  have h1 : ‖curlA U φ δ ν μ x‖ ≤
      ∑ y : Site4D Nc, ∑ z : Bx (2 * L), ∑ j ∈ range L, F (place y (up (pt z) ν j)) := by
    rw [curlA, Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
    rw [Finset.sum_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    change ‖if x = place y (up (pt z) ν j) then
      (2 * (wn L z μ - wt L z)) • (bead U φ δ y ν z j).im else 0‖ ≤
        if place y (up (pt z) ν j) = x then 18 / (L : ℝ) ^ 5 * D else 0
    by_cases h : x = place y (up (pt z) ν j)
    · rw [ite_eq_left h, ite_eq_left h.symm, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
      have b1 := abs_wn_sub_wt_le hL z μ
      have b2 : ‖(bead U φ δ y ν z j).im‖ ≤ 9 * D :=
        (norm_bead_le hφ y ν z j).trans (mul_le_mul_of_nonneg_left (hδ y ν) (by norm_num))
      calc 2 * |wn L z μ - wt L z| * ‖(bead U φ δ y ν z j).im‖ ≤
            2 * (1 / (L : ℝ) ^ 5) * (9 * D) :=
            mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b2 (norm_nonneg _)
              (by positivity)
        _ = 18 / (L : ℝ) ^ 5 * D := by ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), norm_zero]
  refine h1.trans ((sum_lines_le ν hF0).trans (le_of_eq ?_))
  have e : ∑ x', F x' = 18 / (L : ℝ) ^ 5 * D :=
    (sum_ite_eq' univ x fun _ ↦ 18 / (L : ℝ) ^ 5 * D).trans (ite_eq_left (mem_univ x))
  have e2 : (L : ℝ) / (L : ℝ) ^ 5 = 1 / (L : ℝ) ^ 4 := by
    rw [show (L : ℝ) ^ 5 = L * (L : ℝ) ^ 4 by ring, div_mul_cancel_left₀ hL'.ne', one_div]
  rw [e]
  calc 16 * (L : ℝ) * (18 / (L : ℝ) ^ 5 * D) = 288 * D * ((L : ℝ) / (L : ℝ) ^ 5) := by ring
    _ = 288 / (L : ℝ) ^ 4 * D := by
        rw [e2]
        ring

omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
/-- **THE CHANGE OF THE NOISES FROM A LINE TO THE NEXT ONE**, by the plaquettes swept and by the
    covariant differences of the two frames. -/
theorem norm_shear_le (hφ : ∀ y z, ‖φ y z‖ ≤ 3) (y : Site4D Nc) (ν μ : Fin 4) {z : Bx (2 * L)}
    (h : (z μ).val + 1 < 2 * L) {j : ℕ} (hj : j ≤ L) :
    ‖shear U φ δ y ν μ z j‖ ≤ ‖δ y ν‖ * (18 * sweep U y ν (z, μ) +
      3 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) (z, μ)‖ +
      3 * ‖dl (boxNet (2 * L)) (quats U y)
        (fun z ↦ line U y ν z * φ (y + unitStep ν) z) (z, μ)‖) := by
  set z' := (boxNet (2 * L)).tgt (z, μ) with hz'
  set a := fld U y (pt z) μ with ha
  set q := fld U y (up (pt z) ν j) μ with hq
  have hq1 : ‖q‖ = 1 := unit_fld U y _ _
  have ha1 : ‖a‖ = 1 := unit_fld U y _ _
  have hqa : quats U y (z, μ) = a := ite_eq_left h
  have lad : ‖part U y ν z j * q - a * part U y ν z' j‖ ≤ sweep U y ν (z, μ) := by
    have h1 := norm_ladder_le_sum (unit_fld U y) (pt z) ν μ j
    have h2 : ∑ s ∈ range j, defect (fld U y) (up (pt z) ν s) ν μ ≤ sweep U y ν (z, μ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hj) fun _ _ _ ↦ defect_nonneg _ _ _ _
    rw [part, part, hz', pt_tgt h]
    exact h1.trans h2
  have e1 : shear U φ δ y ν μ z j =
      (q * (star (part U y ν z' j) * seed U φ δ y ν z' * part U y ν z' j) * star q -
        star (part U y ν z j) * seed U φ δ y ν z * part U y ν z j).im := by
    have hq0 : q ≠ 0 := fld_ne U y _ _
    rw [Quaternion.im_sub, star_eq_inv hq1]
    change rotate q (bead U φ δ y ν z' j).im - _ = _
    rw [rotate_im hq0]
    rfl
  -- the change of the seed along the first rung
  have e2 : ‖a * seed U φ δ y ν z' * star a - seed U φ δ y ν z‖ ≤
      ‖δ y ν‖ * (3 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) (z, μ)‖ +
        3 * ‖dl (boxNet (2 * L)) (quats U y)
          (fun z ↦ line U y ν z * φ (y + unitStep ν) z) (z, μ)‖) := by
    set d1 := dl (boxNet (2 * L)) (quats U y) (φ y) (z, μ) with hd1
    set d2 := dl (boxNet (2 * L)) (quats U y)
      (fun z ↦ line U y ν z * φ (y + unitStep ν) z) (z, μ) with hd2
    have f1 : d1 = a * φ y z' - φ y z := by
      rw [← hqa]
      rfl
    have f2 : d2 = a * (line U y ν z' * φ (y + unitStep ν) z') -
        line U y ν z * φ (y + unitStep ν) z := by
      rw [← hqa]
      rfl
    have f3 : a * seed U φ δ y ν z' * star a - seed U φ δ y ν z =
        d1 * δ y ν * star (a * (line U y ν z' * φ (y + unitStep ν) z')) +
          φ y z * δ y ν * star d2 := by
      rw [f1, f2, seed, seed, star_sub, star_mul a]
      noncomm_ring
    have f4 : ‖a * (line U y ν z' * φ (y + unitStep ν) z')‖ ≤ 3 := by
      rw [norm_mul, norm_mul, ha1, norm_line, one_mul, one_mul]
      exact hφ _ _
    have f5 := hφ y z
    rw [f3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star]
    have g1 : ‖d1‖ * ‖δ y ν‖ * ‖a * (line U y ν z' * φ (y + unitStep ν) z')‖ ≤
        ‖d1‖ * ‖δ y ν‖ * 3 := mul_le_mul_of_nonneg_left f4 (by positivity)
    have g2 : ‖φ y z‖ * ‖δ y ν‖ * ‖d2‖ ≤ 3 * ‖δ y ν‖ * ‖d2‖ := by gcongr
    linarith
  have e3 := norm_carry_sub_le (s := seed U φ δ y ν z) (s' := seed U φ δ y ν z')
    (norm_part U y ν z j) (norm_part U y ν z' j) hq1 ha1
  have e4 : ‖part U y ν z j * q - a * part U y ν z' j‖ * ‖seed U φ δ y ν z'‖ ≤
      sweep U y ν (z, μ) * (9 * ‖δ y ν‖) :=
    mul_le_mul lad (norm_seed_le hφ y ν z') (norm_nonneg _) (sweep_nonneg U y ν (z, μ))
  rw [e1]
  refine (norm_im_le' _).trans (e3.trans ?_)
  linarith

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheTransverseWilsonCurrentAndItsVanishingAwayFromContact4D (spike)
open Aperanton.CancellationOfThePrincipalWilsonContactAtAllAdjointHeatTimes4D (rise)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (up)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (face_le mass_face_le_action)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-! ## Section 16. The square norm of the part from the noises -/

omit [NeZero L] in
theorem sum_triple {M : Type*} [AddCommMonoid M] (f : Site4D Nc → Bx (2 * L) → ℕ → M) :
    ∑ i ∈ (univ : Finset (Site4D Nc)) ×ˢ ((univ : Finset (Bx (2 * L))) ×ˢ range L),
      f i.1 i.2.1 i.2.2 = ∑ y, ∑ z, ∑ j ∈ range L, f y z j := by
  rw [sum_product]
  exact sum_congr rfl fun y _ ↦ sum_product _ _ _

variable {k : ℕ} {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}
  {δ : Site4D Nc → Fin 4 → ℍ}

/-- The changes of the noises along the lines from one cube. -/
theorem sum_shear_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (ν μ : Fin 4)
    (y : Site4D Nc) :
    ∑ z : Bx (2 * L), ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 ≤
      378 / (L : ℝ) ^ 5 * (‖δ y ν‖ ^ 2 * load U y ν) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hφ : ∀ y z, ‖φ y z‖ ≤ 3 := fun y ↦ (tame_of_low hk hU (hF y)).three
  set ω : Bx (2 * L) → ℍ := fun z ↦ line U y ν z * φ (y + unitStep ν) z with hω
  set g : Bx (2 * L) × Fin 4 → ℝ := fun p ↦ 324 * sweep U y ν p ^ 2 +
    9 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) p‖ ^ 2 +
      9 * ‖dl (boxNet (2 * L)) (quats U y) ω p‖ ^ 2 with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦ by
    change 0 ≤ 324 * sweep U y ν p ^ 2 + 9 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) p‖ ^ 2 +
      9 * ‖dl (boxNet (2 * L)) (quats U y) ω p‖ ^ 2
    positivity
  have hsum : ∑ p, g p ≤ 63 / 2 * ((L : ℝ) ^ 2 * load U y ν) := by
    have s1 := sum_sq_sweep_le U y ν
    have s2 := (tame_of_low hk hU (hF y)).energy
    have s3 : en (boxNet (2 * L)) (quats U y) ω ≤ (L : ℝ) ^ 2 * load U y ν :=
      energy_ahead (tame_of_low hk hU (hF (y + unitStep ν)))
    have s4 := sq_mul_load U y ν
    have s5 : 0 ≤ (L : ℝ) ^ 2 * near U y := mul_nonneg (by positivity) (near_nonneg U y)
    have s6 : 0 ≤ (L : ℝ) ^ 2 * near U (y + unitStep ν) :=
      mul_nonneg (by positivity) (near_nonneg U _)
    have s7 : 0 ≤ (L : ℝ) * strip U y ν := mul_nonneg hL'.le (strip_nonneg U y ν)
    have e : ∑ p, g p = 324 * ∑ p, sweep U y ν p ^ 2 +
        9 * en (boxNet (2 * L)) (quats U y) (φ y) + 9 * en (boxNet (2 * L)) (quats U y) ω := by
      change ∑ p, (324 * sweep U y ν p ^ 2 +
        9 * ‖dl (boxNet (2 * L)) (quats U y) (φ y) p‖ ^ 2 +
          9 * ‖dl (boxNet (2 * L)) (quats U y) ω p‖ ^ 2) = _
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      rfl
    rw [e]
    linarith
  set c : ℝ := 12 * ‖δ y ν‖ ^ 2 * ((L : ℝ) / (L : ℝ) ^ 8) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hz : ∀ z : Bx (2 * L), ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 ≤
      c * g (z, μ) := by
    intro z
    by_cases h : (z μ).val + 1 < 2 * L
    · calc ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 ≤
            ∑ _j ∈ range L, 4 * (1 / (L : ℝ) ^ 4) ^ 2 * (‖δ y ν‖ ^ 2 * (3 * g (z, μ))) := by
            refine sum_le_sum fun j hj ↦ ?_
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
            have t1 : (2 * wn L z μ) ^ 2 ≤ 4 * (1 / (L : ℝ) ^ 4) ^ 2 := by
              have := pow_le_pow_left₀ (wn_nonneg z μ) (wn_le hL z μ) 2
              calc (2 * wn L z μ) ^ 2 = 4 * wn L z μ ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left this (by norm_num)
            have t2 : ‖shear U φ δ y ν μ z j‖ ^ 2 ≤ ‖δ y ν‖ ^ 2 * (3 * g (z, μ)) := by
              have t3 := norm_shear_le (U := U) (δ := δ) hφ y ν μ h (mem_range.mp hj).le
              refine (pow_le_pow_left₀ (norm_nonneg _) t3 2).trans ?_
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have t4 : ∀ a b d : ℝ, (18 * a + 3 * b + 3 * d) ^ 2 ≤
                  3 * (324 * a ^ 2 + 9 * b ^ 2 + 9 * d ^ 2) := fun a b d ↦ by
                nlinarith [sq_nonneg (18 * a - 3 * b), sq_nonneg (18 * a - 3 * d),
                  sq_nonneg (3 * b - 3 * d)]
              exact t4 _ _ _
            exact mul_le_mul t1 t2 (sq_nonneg _) (by positivity)
        _ = c * g (z, μ) := by
            rw [sum_const, card_range, nsmul_eq_mul, hc]
            ring
    · have e : ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 = 0 :=
        sum_eq_zero fun j _ ↦ by
          rw [wn_last h, mul_zero, zero_smul, norm_zero, zero_pow two_ne_zero]
      rw [e]
      exact mul_nonneg hc0 (hg0 _)
  have hone : ∑ z : Bx (2 * L), g (z, μ) ≤ ∑ p, g p := by
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun z _ ↦ single_le_sum (f := fun μ ↦ g (z, μ)) (fun _ _ ↦ hg0 _) (mem_univ μ)
  have p5 : (L : ℝ) / (L : ℝ) ^ 8 * (L : ℝ) ^ 2 = 1 / (L : ℝ) ^ 5 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  calc ∑ z : Bx (2 * L), ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 ≤
        ∑ z : Bx (2 * L), c * g (z, μ) := sum_le_sum fun z _ ↦ hz z
    _ = c * ∑ z : Bx (2 * L), g (z, μ) := by rw [mul_sum]
    _ ≤ c * (63 / 2 * ((L : ℝ) ^ 2 * load U y ν)) :=
        mul_le_mul_of_nonneg_left (hone.trans hsum) hc0
    _ = 378 * (‖δ y ν‖ ^ 2 * load U y ν) * ((L : ℝ) / (L : ℝ) ^ 8 * (L : ℝ) ^ 2) := by
        rw [hc]
        ring
    _ = 378 / (L : ℝ) ^ 5 * (‖δ y ν‖ ^ 2 * load U y ν) := by
        rw [p5]
        ring

/-- **THE PART FROM THE NOISES IN THE SQUARE NORM.** -/
theorem mass_curlB_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (ν μ : Fin 4) :
    mass (curlB U φ δ ν μ) ≤ 6048 / (L : ℝ) ^ 4 * ∑ y, ‖δ y ν‖ ^ 2 * load U y ν := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set T : Finset (Site4D Nc × Bx (2 * L) × ℕ) :=
    (univ : Finset (Site4D Nc)) ×ˢ ((univ : Finset (Bx (2 * L))) ×ˢ range L) with hT
  have e0 : curlB U φ δ ν μ = ∑ i ∈ T, spike (place i.1 (up (pt i.2.1) ν i.2.2))
      ((2 * wn L i.2.1 μ) • shear U φ δ i.1 ν μ i.2.1 i.2.2) :=
    (sum_triple fun y z j ↦ (spike (place y (up (pt z) ν j))
      ((2 * wn L z μ) • shear U φ δ y ν μ z j) : Λ → ℍ)).symm
  have hn : ∀ x : Λ, (∑ i ∈ T, if place i.1 (up (pt i.2.1) ν i.2.2) = x then (1 : ℝ) else 0) ≤
      16 * L := by
    intro x
    have h1 := sum_lines_le (L := L) (Nc := Nc) ν (F := fun x' ↦ if x' = x then (1 : ℝ) else 0)
      fun x' ↦ by split_ifs <;> norm_num
    have h2 : ∑ x' : Λ, (if x' = x then (1 : ℝ) else 0) = 1 :=
      (sum_ite_eq' univ x fun _ ↦ (1 : ℝ)).trans (ite_eq_left (mem_univ x))
    rw [h2, mul_one] at h1
    exact (le_of_eq (sum_triple fun y z j ↦
      if place y (up (pt z) ν j) = x then (1 : ℝ) else 0)).trans h1
  have h3 := mass_sum_spike_le T (fun i ↦ place i.1 (up (pt i.2.1) ν i.2.2))
    (fun i ↦ (2 * wn L i.2.1 μ) • shear U φ δ i.1 ν μ i.2.1 i.2.2) hn
  have h4 : ∑ i ∈ T, ‖(2 * wn L i.2.1 μ) • shear U φ δ i.1 ν μ i.2.1 i.2.2‖ ^ 2 =
      ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L, ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 :=
    sum_triple fun y z j ↦ ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2
  have h5 : ∑ y, ∑ z : Bx (2 * L), ∑ j ∈ range L,
      ‖(2 * wn L z μ) • shear U φ δ y ν μ z j‖ ^ 2 ≤
        ∑ y, 378 / (L : ℝ) ^ 5 * (‖δ y ν‖ ^ 2 * load U y ν) :=
    sum_le_sum fun y _ ↦ sum_shear_le hk hU hF ν μ y
  have e2 : (L : ℝ) / (L : ℝ) ^ 5 = 1 / (L : ℝ) ^ 4 := by
    rw [show (L : ℝ) ^ 5 = L * (L : ℝ) ^ 4 by ring, div_mul_cancel_left₀ hL'.ne', one_div]
  rw [e0]
  refine h3.trans ?_
  rw [h4]
  calc _ ≤ 16 * (L : ℝ) * ∑ y, 378 / (L : ℝ) ^ 5 * (‖δ y ν‖ ^ 2 * load U y ν) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 6048 * ((L : ℝ) / (L : ℝ) ^ 5) * ∑ y, ‖δ y ν‖ ^ 2 * load U y ν := by
        rw [← mul_sum]
        ring
    _ = _ := by
        rw [e2]
        ring

/-! ## Section 17. The plaquettes of the least field -/

variable {V : Link4D Nc → G}

theorem slope_sq_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (y : Site4D Nc) (ν : Fin 4) :
    ‖slope V U φ y ν‖ ^ 2 ≤ 2 * noise (avg U φ y ν) (quat (V (y, ν))) :=
  norm_tilt_sq (quat_unit _) (half_le_avg hk hU hF y ν)

theorem sum_noise_dir_le (ν : Fin 4) :
    ∑ y, noise (avg U φ y ν) (quat (V (y, ν))) ≤ value V U φ := by
  refine le_trans ?_ (noises_le_value V U φ)
  exact sum_le_sum fun y _ ↦ single_le_sum (f := fun ν ↦ noise (avg U φ y ν) (quat (V (y, ν))))
    (fun ν _ ↦ noise_nonneg (quat_unit _) _) (mem_univ ν)

theorem norm_slope_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (y : Site4D Nc) (ν : Fin 4) : ‖slope V U φ y ν‖ ≤ 17 / 12 * √(value V U φ) := by
  have hval : 0 ≤ value V U φ := (act_nonneg U).trans (act_le_value V U φ)
  have h1 : noise (avg U φ y ν) (quat (V (y, ν))) ≤ value V U φ :=
    (single_le_sum (f := fun y ↦ noise (avg U φ y ν) (quat (V (y, ν))))
      (fun y _ ↦ noise_nonneg (quat_unit _) _) (mem_univ y)).trans (sum_noise_dir_le ν)
  have h2 := slope_sq_le (V := V) hk hU hF y ν
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hval]
  linarith

theorem sqrt_mass_curlB_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (ν μ : Fin 4) :
    mass (curlB U φ (slope V U φ) ν μ) ≤ (530000 / (L : ℝ) ^ 2 * value V U φ) ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hval : 0 ≤ value V U φ := (act_nonneg U).trans (act_le_value V U φ)
  have hact := act_nonneg U
  have h1 : ∑ y, ‖slope V U φ y ν‖ ^ 2 * load U y ν ≤ 46000000 * value V U φ ^ 2 := by
    calc ∑ y, ‖slope V U φ y ν‖ ^ 2 * load U y ν ≤
          ∑ y, 2 * noise (avg U φ y ν) (quat (V (y, ν))) * (23000000 * act U) :=
          sum_le_sum fun y _ ↦ mul_le_mul (slope_sq_le hk hU hF y ν) (load_le U y ν)
            (load_nonneg U y ν) (mul_nonneg (by norm_num) (noise_nonneg (quat_unit _) _))
      _ = 46000000 * act U * ∑ y, noise (avg U φ y ν) (quat (V (y, ν))) := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
      _ ≤ 46000000 * value V U φ * value V U φ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (act_le_value V U φ) (by norm_num))
            (sum_noise_dir_le ν) (sum_nonneg fun y _ ↦ noise_nonneg (quat_unit _) _)
            (by positivity)
      _ = 46000000 * value V U φ ^ 2 := by ring
  refine (mass_curlB_le hk hU hF ν μ).trans ?_
  calc 6048 / (L : ℝ) ^ 4 * ∑ y, ‖slope V U φ y ν‖ ^ 2 * load U y ν ≤
        6048 / (L : ℝ) ^ 4 * (46000000 * value V U φ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 278208000000 * (1 / (L : ℝ) ^ 4 * value V U φ ^ 2) := by ring
    _ ≤ 280900000000 * (1 / (L : ℝ) ^ 4 * value V U φ ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (530000 / (L : ℝ) ^ 2 * value V U φ) ^ 2 := by ring

theorem mass_half_sub_le {N : Fin 4 → ℕ} [∀ i, NeZero (N i)] (X W : Site4D N → ℍ) {d : ℝ}
    (hX : mass X ≤ d) (hW : mass W ≤ d) : mass (-(1 / 2 : ℝ) • (X - W)) ≤ d := by
  have h1 : mass (-(1 / 2 : ℝ) • (X - W)) ≤ 1 / 2 * mass X + 1 / 2 * mass W := by
    unfold mass
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    change ‖-(1 / 2 : ℝ) • (X x - W x)‖ ^ 2 ≤ 1 / 2 * ‖X x‖ ^ 2 + 1 / 2 * ‖W x‖ ^ 2
    have h2 := norm_sub_le (X x) (W x)
    have h3 := norm_nonneg (X x - W x)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 := pow_le_pow_left₀ h3 h2 2
    nlinarith [sq_nonneg (‖X x‖ - ‖W x‖)]
  linarith

/-- **THE FINEST PLAQUETTES OF THE LEAST FIELD OF A FRAMED STEP.** Let the side `L` of the step be a
    power of two, `L = 2 ^ k`, and let `U` with its frames be a least field of the step over any
    coarse field `V` on any torus of coarse sites. When the least value `v` of the functional has
    `10⁹ √v ≤ 1`, every plaquette of `U` is at a distance at most `(6000 / L² + 10¹⁸ √v / L) √v`
    from the unit. The smallness of `v` does not read `L`. -/
theorem face_of_least (hk : L = 2 ^ k) (h : IsLeast V U φ)
    (hv : 1000000000 * √(value V U φ) ≤ 1) (i j : Fin 4) (x : Λ) :
    ‖face U i j x‖ ≤ (6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * √(value V U φ)) *
      √(value V U φ) := by
  have hL : 0 < L := NeZero.pos L
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hval : 0 ≤ value V U φ := (act_nonneg U).trans (act_le_value V U φ)
  set v : ℝ := value V U φ with hvdef
  set s : ℝ := √v with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s * s = v := Real.mul_self_sqrt hval
  have hs1 : s ≤ 1 / 1000000000 := by linarith
  have hU : Calm U := by
    refine calm_of_act ((act_le_value V U φ).trans ?_)
    rw [← hvdef, ← hs2]
    refine (mul_le_mul hs1 hs1 hs0 (by norm_num)).trans ?_
    norm_num
  have hF := h.1
  set J : Fin 4 → Λ → ℍ := spread U φ (slope V U φ) with hJ
  set A : Fin 4 → Fin 4 → Λ → ℍ := curlA U φ (slope V U φ) with hA
  set B : Fin 4 → Fin 4 → Λ → ℍ := curlB U φ (slope V U φ) with hB
  have hφ : ∀ y z, ‖φ y z‖ ≤ 3 := fun y ↦ (tame_of_low hk hU (hF y)).three
  have hAx : ∀ a b x, ‖A a b x‖ ≤ 408 / (L : ℝ) ^ 4 * s := by
    intro a b x
    refine (norm_curlA_le (by positivity) hφ (norm_slope_le hk hU hF) a b x).trans (le_of_eq ?_)
    change 288 / (L : ℝ) ^ 4 * (17 / 12 * s) = 408 / (L : ℝ) ^ 4 * s
    ring
  have hNc : ∀ i, 2 ^ k ≤ fine L Nc i := by
    intro i
    change 2 ^ k ≤ L * Nc i
    rw [← hk]
    exact Nat.le_mul_of_pos_right L (NeZero.pos (Nc i))
  have hS : ∀ a b, mass (face U a b) ≤ v := fun a b ↦
    (mass_face_le_action U a b).trans (act_le_value V U φ)
  have hf : ∀ j, force U j = -(1 / 2 : ℝ) • J j + (force U j + (1 / 2 : ℝ) • J j) := by
    intro j
    rw [neg_smul]
    abel
  have hc : ∀ i j x, ‖(rise U i (-(1 / 2 : ℝ) • J j) - rise U j (-(1 / 2 : ℝ) • J i) -
      -(1 / 2 : ℝ) • (B j i - B i j)) x‖ ≤ 408 / (L : ℝ) ^ 4 * s := by
    intro i j x
    have e : rise U i (-(1 / 2 : ℝ) • J j) - rise U j (-(1 / 2 : ℝ) • J i) -
        -(1 / 2 : ℝ) • (B j i - B i j) = -(1 / 2 : ℝ) • (A j i - A i j) := by
      rw [map_smul, map_smul, hJ, rise_spread, rise_spread, ← hA, ← hB, smul_add, smul_add,
        smul_sub, smul_sub]
      abel
    rw [e]
    change ‖-(1 / 2 : ℝ) • (A j i x - A i j x)‖ ≤ _
    have t1 := norm_sub_le (A j i x) (A i j x)
    have t2 := hAx j i x
    have t3 := hAx i j x
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hd : ∀ i j, √(mass (-(1 / 2 : ℝ) • (B j i - B i j))) ≤ 530000 / (L : ℝ) ^ 2 * v :=
    fun i j ↦ Real.sqrt_le_iff.mpr ⟨by positivity, mass_half_sub_le _ _
      (sqrt_mass_curlB_le hk hU hF j i) (sqrt_mass_curlB_le hk hU hF i j)⟩
  have hr : ∀ j, √(mass (force U j + (1 / 2 : ℝ) • J j)) ≤ 5000000000000000 / L * v :=
    remainder_le hk h hU
  have hs6 : 10000000 * √v ≤ 1 := by
    rw [← hs]
    linarith
  have key := face_le U hNc hS hs6 hf hc hd hr i j x
  refine key.trans ?_
  have h4 : (4 : ℝ) ^ k = (L : ℝ) ^ 2 := by
    rw [hk]
    push_cast
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have e4 : (L : ℝ) ^ 2 * (1 / (L : ℝ) ^ 4) = 1 / (L : ℝ) ^ 2 := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hq : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
  have hkL : 1 + (k : ℝ) ≤ L := by
    have h1 : 1 + k ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    rw [hk]
    exact_mod_cast h1
  have e5 : (L : ℝ) * (1 / (L : ℝ) ^ 2) = 1 / L := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have t2 : (1 + (k : ℝ)) * (1 / (L : ℝ) ^ 2 * v) ≤ 1 / (L : ℝ) * v := by
    calc (1 + (k : ℝ)) * (1 / (L : ℝ) ^ 2 * v) ≤ L * (1 / (L : ℝ) ^ 2 * v) :=
          mul_le_mul_of_nonneg_right hkL (mul_nonneg hq hval)
      _ = L * (1 / (L : ℝ) ^ 2) * v := by ring
      _ = 1 / (L : ℝ) * v := by rw [e5]
  have t3 : 0 ≤ 1 / (L : ℝ) ^ 2 * s := mul_nonneg hq hs0
  have t4 : 0 ≤ 1 / (L : ℝ) * v := by positivity
  rw [h4]
  calc 4100 / (L : ℝ) ^ 2 * s + 3 * (L : ℝ) ^ 2 * (408 / (L : ℝ) ^ 4 * s) +
        8300 * (1 + (k : ℝ)) * (530000 / (L : ℝ) ^ 2 * v) + 165 * (5000000000000000 / L * v) =
        4100 * (1 / (L : ℝ) ^ 2 * s) + 1224 * ((L : ℝ) ^ 2 * (1 / (L : ℝ) ^ 4)) * s +
          4399000000 * ((1 + (k : ℝ)) * (1 / (L : ℝ) ^ 2 * v)) +
            825000000000000000 * (1 / (L : ℝ) * v) := by ring
    _ ≤ 6000 * (1 / (L : ℝ) ^ 2 * s) + 1000000000000000000 * (1 / (L : ℝ) * v) := by
        rw [e4]
        linarith
    _ = (6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * s) * s := by
        rw [← hs2]
        ring

end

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
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D (up run)
open Aperanton.LowestCovariantModesOfACube4D

local notation "G" => SU2Group

variable {L : ℕ} {Nc : Fin 4 → ℕ}
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-! ## Section 18. A least field exists -/

theorem continuous_u (i : Fin 4) (x : Λ) : Continuous (fun U : Ω ↦ u U i x) :=
  quat_cont.comp (continuous_apply (x, i))

theorem continuous_quats (y : Site4D Nc) : Continuous (fun U : Ω ↦ quats U y) := by
  refine continuous_pi fun p ↦ ?_
  by_cases h : (p.1 p.2).val + 1 < 2 * L
  · have e : (fun U : Ω ↦ quats U y p) = fun U ↦ u U p.2 (place y (pt p.1)) :=
      funext fun U ↦ ite_eq_left h
    rw [e]
    exact continuous_u _ _
  · have e : (fun U : Ω ↦ quats U y p) = fun _ ↦ (1 : ℍ) := funext fun U ↦ ite_eq_right h
    rw [e]
    exact continuous_const

theorem continuous_line (y : Site4D Nc) (ν : Fin 4) (z : Bx (2 * L)) :
    Continuous (fun U : Ω ↦ line U y ν z) := by
  have h : ∀ n, Continuous (fun U : Ω ↦ run (fld U y) (pt z) ν n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact ih.mul (continuous_u ν (place y (up (pt z) ν n)))
  exact h L

variable [∀ i, NeZero (Nc i)] [NeZero L]

theorem continuous_act : Continuous (fun U : Ω ↦ act U) := by
  have e : (fun U : Ω ↦ act U) = fun U ↦ ∑ p : Plane, ∑ x, ‖face U p.val.1 p.val.2 x‖ ^ 2 :=
    funext fun U ↦ (sum_faces U).symm
  rw [e]
  refine continuous_finsetSum _ fun p _ ↦ continuous_finsetSum _ fun x _ ↦
    (Continuous.norm ?_).pow 2
  exact ((continuous_u p.val.1 x).mul (continuous_u p.val.2 (x + unitStep p.val.1))).sub
    ((continuous_u p.val.2 x).mul (continuous_u p.val.1 (x + unitStep p.val.2)))

theorem continuous_value (V : Link4D Nc → G) :
    Continuous (fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ value V p.1 p.2) := by
  have hφ : ∀ y z, Continuous fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ p.2 y z := fun y z ↦
    (continuous_apply z).comp ((continuous_apply y).comp continuous_snd)
  refine (continuous_act.comp continuous_fst).add (continuous_finsetSum _ fun y _ ↦
    continuous_finsetSum _ fun ν _ ↦ ?_)
  have h1 : Continuous fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ avg p.1 p.2 y ν :=
    continuous_finsetSum _ fun z _ ↦ ((hφ y z).star.mul
      (((continuous_line y ν z).comp continuous_fst).mul (hφ (y + unitStep ν) z))).const_smul
        (wt L z)
  exact continuous_const.mul (h1.norm.sub (h1.inner continuous_const))

omit [∀ (i : Fin 4), NeZero (Nc i)] [NeZero L] in
/-- The fields with frames form a closed set. -/
theorem isClosed_framed :
    IsClosed {p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) | Framed p.1 p.2} := by
  have hq : ∀ y, Continuous fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ quats p.1 y := fun y ↦
    (continuous_quats y).comp continuous_fst
  have hf : ∀ y, Continuous fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ p.2 y := fun y ↦
    (continuous_apply y).comp continuous_snd
  have e : {p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) | Framed p.1 p.2} =
      ⋂ y, (fun p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) ↦ (quats p.1 y, p.2 y)) ⁻¹'
        {x | IsLow (boxNet (2 * L)) x.1 x.2} := by
    ext p
    exact ⟨fun h ↦ Set.mem_iInter.mpr h, fun h ↦ Set.mem_iInter.mp h⟩
  rw [e]
  exact isClosed_iInter fun y ↦ (isClosed_isLow (boxNet (2 * L))).preimage ((hq y).prodMk (hf y))

omit [∀ i, NeZero (Nc i)] [NeZero L] in
/-- The fields with frames form a compact set. -/
theorem isCompact_framed :
    IsCompact {p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) | Framed p.1 p.2} := by
  have hball : IsCompact (Set.pi (Set.univ : Set (Site4D Nc))
      fun _ ↦ {ψ : Bx (2 * L) → ℍ | ∀ z, ‖ψ z‖ ≤ √(Fintype.card (Bx (2 * L)) : ℝ)}) :=
    isCompact_univ_pi fun _ ↦ isCompact_bounded (Bx (2 * L)) _
  refine ((isCompact_univ (X := Ω)).prod hball).of_isClosed_subset isClosed_framed ?_
  exact fun p hp ↦ ⟨Set.mem_univ _, fun y _ z ↦ (hp y).norm_le_card z⟩

/-- **A LEAST FIELD OF THE STEP EXISTS** over every coarse field, for every side of the step. -/
theorem exists_isLeast (V : Link4D Nc → G) :
    ∃ (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ), IsLeast V U φ := by
  have hL : 0 < 2 * L := Nat.mul_pos two_pos (NeZero.pos L)
  have : Nonempty (Bx (2 * L)) := ⟨fun _ ↦ ⟨0, hL⟩⟩
  have hne : {p : Ω × (Site4D Nc → Bx (2 * L) → ℍ) | Framed p.1 p.2}.Nonempty := by
    choose φ hφ using fun y : Site4D Nc ↦
      exists_isLow (boxNet (2 * L)) (quats (1 : Ω) y)
    exact ⟨((1 : Ω), φ), hφ⟩
  obtain ⟨p, hp, hmin⟩ := isCompact_framed.exists_isMinOn hne (continuous_value V).continuousOn
  exact ⟨p.1, p.2, hp, fun U' φ' h ↦ hmin (a := (U', φ')) h⟩

end

end Aperanton.LeastFieldOfAFramedStepOfAnySide4D
