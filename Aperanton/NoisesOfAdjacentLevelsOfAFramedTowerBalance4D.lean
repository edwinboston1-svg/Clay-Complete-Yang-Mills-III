/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D

/-!
# The balance of a framed block step for any functional of its fine field

Namespace `Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D`.

## What it binds

The framed block step of the side `L = 2 ^ k` of `LeastFieldOfAFramedStepOfAnySide4D`. `noises V U
φ` is the sum over the coarse links of `2 (|M| - (M, V))`, `M` the average of the fine field `U` in
the frames `φ`. `Ψ` is any function of the fine field. `HasForce Ψ U g` says that the derivative of
`Ψ` along `exp (τ Y) U` at `τ = 0` is twice the pairing of `Y` with `g`, and `LeastFor Ψ V U φ` that
`U` with its frames has the least `Ψ + noises V` of all framed fields. `spread U φ (slope V U φ)` is
the current that the noises make on the lines of the averages.

## What it holds

1. THE FRAMES ALONG A CURVE OF FIELDS, CUBE BY CUBE (`exists_frames_local`): for a small `τ` the
   field `exp (τ Y) U` has frames whose distance from the old ones on the cube of `y` is at most
   `112000 L τ` times the root of the sum of the squares of `Y` on this cube, and whose product with
   the old frame has a real mean.
2. THE NOISES ALONG THE CURVE (`noises_along`): with these frames the noises are at most the old
   ones, plus the pairing of `Y` with the spread current, plus a term of the first order with the
   factor `η √(noises) / L`, plus a term of the second order in `τ`. `η` is a bound at every coarse
   link for the root of the noise plus the root of the squares of the plaquettes near it.
3. THE BALANCE (`balance_of`): at a least pair

       ‖2 g + spread‖₂ ≤ (2 · 10⁹ / L) η √(noises V U φ) .

4. TWO STEPS, ONE ON THE OTHER (`hasForce_noises`, `norm_two_force_le`, `sqrt_added_le`): the noises
   of a step, as a function of the coarse field that they are read against, have the force that
   pulls this field to the averages. So at a least pair the force `2 g` that the levels below exert
   is at every link at most the forces of the noises above, laid on the lines with the factor one,
   plus a function with the square norm at most `(3 · 10⁹ / L) η √(noises V U φ)`.

## From which hypotheses, and what supplies each

A least pair, a derivative of `Ψ`, and a fine field of small action (`Calm`). Wilson's action has
its derivative by `hasForce_act`, the noises of the next step by `hasForce_noises`;
`PlaquettesOfLeastChainsOfFramedStepsAtEveryDepth4D` has the least pairs.

## The names that this module holds

`link_algebra_prod`; `frames_pay_prod`; `turns`; `turns_nonneg`; `sum_turns_all_le`;
`exists_frames_local`; `noises`; `noises_nonneg'`; `sum_links_mul_le`; `noises_along`; `HasForce`;
`LeastFor`; `first_order_of`; `balance_of`; `hasForce_act`; `hasForce_noises`; `added`;
`added_nonneg`; `norm_two_force_le`; `sqrt_added_le`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every side `L = 2 ^ k`, every coarse field of SU(2),
every functional of the fine field with a derivative.

## The proof

The new frames are lowest modes of the moved field, turned so that their product with the old ones
has a real mean; the gap of the modes on the cube bounds their distance. The change of a frame
enters a noise only by its product with the slope of the noise or with the distance of a summand
from its average, because the real part of the product drops out; so every coarse link pays a
product of the change with the root of its noise and with `η`. The sum over the links is bounded by
the inequality of Cauchy and Schwarz, which leaves the root of all noises once and `η` at one place.
The first order at a least pair cannot be negative for any `Y`; the choice of `Y` along `2 g +
spread` gives item 3.

## The constants at the values the hypotheses force

AGAINST THE QUANTITY IT STANDS BESIDE: the forces of the noises have the square norm of the size
`√(noises)` on the coarse links and `√(noises) / L` on the fine ones. The bound of item 4 is this
number times `η`, which is small. So what a step adds is of the second order.

## The row

`LeastFieldOfAFramedStepOfAnySide4D` has the balance for Wilson's action, with the value in the
place of the product `η √(noises)`. A chain of steps needs the product: `η` is read at one link, and
the square norm of the noises falls from level to level.

## The controls

`Ψ = 0` and `V` the unit part of the averages: no noise, no slope, and both sides are zero. The
forged claim says that the frames need not move, zero in the place of `112000`: for `U` constant one
and `Y` at a single link of a cube a constant frame is no lowest mode of the moved field. It is
refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
balance at every level of a least chain, for the second hypothesis of the end theorem of SU(2) (root
2935).
-/

set_option autoImplicit false

namespace Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D

noncomputable section

open Finset Filter Topology
open scoped Quaternion
open NormedSpace (exp exp_zero)
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D (pairing)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt

/-! ## Section 1. The price of the change of the frames, as a product of the noise and the field -/

/-- The numbers of `frame_term` at a coarse link, with the square root of the noise as a factor. -/
theorem link_algebra_prod {l Z ψ e d x : ℝ} (hl : 0 < l) (hZ : 0 ≤ Z) (hψ : 0 ≤ ψ) (hd0 : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * ψ) (hx0 : 0 ≤ x) (hx : x ≤ 12 * l ^ 2 * √e) :
    4 / 3 * (1 / l ^ 4 * (Z * (4 * l ^ 2))) * (ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x))) +
      d * (1 / l ^ 4 * (Z * x)) ≤ 500 / l ^ 2 * Z * (√ψ * (√ψ + √e)) := by
  have ha0 := Real.sqrt_nonneg ψ
  have hb0 := Real.sqrt_nonneg e
  have ha : √ψ ^ 2 = ψ := Real.sq_sqrt hψ
  set a := √ψ
  set b := √e
  have hda : d ≤ 3 / 2 * a := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ha]
    linarith
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have h3 : 1 / l ^ 4 * (4 * l ^ 2 * x) ≤ 48 * b := by
    calc 1 / l ^ 4 * (4 * l ^ 2 * x) ≤ 1 / l ^ 4 * (4 * l ^ 2 * (12 * l ^ 2 * b)) := by gcongr
      _ = 48 * b * (l ^ 4 / l ^ 4) := by ring
      _ = 48 * b := by rw [div_self (pow_ne_zero 4 hl.ne'), mul_one]
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h4 : ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x)) ≤ 72 * (a * (a + b)) := by
    have k1 := mul_le_mul_of_nonneg_left h3 hd0
    have k2 := mul_le_mul_of_nonneg_right hda (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hb0)
    have k3 := sq_nonneg a
    rw [← ha]
    linarith
  have h50 : 1 / l ^ 4 * l ^ 2 = 1 / l ^ 2 := by
    rw [show l ^ 4 = l ^ 2 * l ^ 2 by ring, ← one_div_mul_one_div, mul_assoc,
      one_div_mul_cancel hl2, mul_one]
  have h5 : 1 / l ^ 4 * (Z * (4 * l ^ 2)) = 4 / l ^ 2 * Z := by
    calc 1 / l ^ 4 * (Z * (4 * l ^ 2)) = 4 * Z * (1 / l ^ 4 * l ^ 2) := by ring
      _ = 4 / l ^ 2 * Z := by
          rw [h50]
          ring
  have h6 : d * (1 / l ^ 4 * (Z * x)) ≤ 18 * (1 / l ^ 2 * Z * (a * b)) := by
    calc d * (1 / l ^ 4 * (Z * x)) ≤ 3 / 2 * a * (1 / l ^ 4 * (Z * (12 * l ^ 2 * b))) := by gcongr
      _ = 18 * Z * (a * b) * (1 / l ^ 4 * l ^ 2) := by ring
      _ = 18 * (1 / l ^ 2 * Z * (a * b)) := by
          rw [h50]
          ring
  have h7 : 4 / 3 * (4 / l ^ 2 * Z) * (ψ / 2 + d * (1 / l ^ 4 * (4 * l ^ 2 * x))) ≤
      4 / 3 * (4 / l ^ 2 * Z) * (72 * (a * (a + b))) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h8 : 4 / 3 * (4 / l ^ 2 * Z) * (72 * (a * (a + b))) =
      384 * (1 / l ^ 2 * Z * a ^ 2) + 384 * (1 / l ^ 2 * Z * (a * b)) := by ring
  have h9 : 500 / l ^ 2 * Z * (a * (a + b)) =
      500 * (1 / l ^ 2 * Z * a ^ 2) + 500 * (1 / l ^ 2 * Z * (a * b)) := by ring
  have h10 : 0 ≤ 1 / l ^ 2 * Z * a ^ 2 := by positivity
  have h11 : 0 ≤ 1 / l ^ 2 * Z * (a * b) := by positivity
  rw [h5, h9]
  rw [h8] at h7
  linarith

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

section Price

variable {k : ℕ} {U : Link4D (fine L Nc) → G} {φ : Site4D Nc → Bx (2 * L) → ℍ}

/-- **THE PRICE OF THE CHANGE OF THE FRAMES**, with the square root of the noise at the coarse link
    as a factor: without a noise the frames may change for nothing. -/
theorem frames_pay_prod (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (y : Site4D Nc)
    (ν : Fin 4) {v : ℍ} (hv : ‖v‖ = 1) {ζ : Site4D Nc → Bx (2 * L) → ℍ}
    (hρ : ∀ y, ∃ ρ : ℝ, wip (wt L) (ζ y) (φ y) = ρ • (1 : ℍ)) {Z : Site4D Nc → ℝ}
    (hZ0 : ∀ y, 0 ≤ Z y) (hZ : ∀ y, sz (ζ y) ≤ Z y ^ 2) :
    |inner ℝ (tilt (avg U φ y ν) v)
        (wip (wt L) (ζ y) fun z ↦ line U y ν z * φ (y + unitStep ν) z)| +
      |inner ℝ (tilt (avg U φ y ν) v)
        (wip (wt L) (φ y) fun z ↦ line U y ν z * ζ (y + unitStep ν) z)| ≤
      500 / (L : ℝ) ^ 2 * (Z y + Z (y + unitStep ν)) *
        (√(noise (avg U φ y ν) v) * (√(noise (avg U φ y ν) v) + √(load U y ν))) := by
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
      500 / (L : ℝ) ^ 2 * Z y * (√ψ * (√ψ + √(load U y ν))) := by
    obtain ⟨β, ξ, hω, hξ, _⟩ := h1.split ((sz_line U y ν _).trans h2.size) he0 (energy_ahead h2)
      (hU.links y ν)
    obtain ⟨ρ, hρ'⟩ := hρ y
    have := frame_term wt_nonneg (wt_le hL) hW hω h1.mean hψ0 (inner_tilt hM0 v) hρ'
    rw [h1.sqrt_size] at this
    refine this.trans (le_trans ?_ (link_algebra_prod hL' (hZ0 y) hψ0 (norm_nonneg δ) hδ2
      (Real.sqrt_nonneg _) hξ))
    have hs := hsZ y
    gcongr
  -- the frame at the end
  have part2 : |inner ℝ δ (wip (wt L) (φ y) fun z ↦ line U y ν z * ζ (y + unitStep ν) z)| ≤
      500 / (L : ℝ) ^ 2 * Z (y + unitStep ν) * (√ψ * (√ψ + √(load U y ν))) := by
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
    refine this.trans (le_trans ?_ (link_algebra_prod hL' (hZ0 (y + unitStep ν)) hψ0
      (norm_nonneg δ) hδ2 (Real.sqrt_nonneg _) hξ))
    have hs := hsZ (y + unitStep ν)
    gcongr
  calc _ ≤ 500 / (L : ℝ) ^ 2 * Z y * (√ψ * (√ψ + √(load U y ν))) +
        500 / (L : ℝ) ^ 2 * Z (y + unitStep ν) * (√ψ * (√ψ + √(load U y ν))) :=
        add_le_add part1 part2
    _ = _ := by ring

end Price

/-! ## Section 2. The frames along a curve of fields, cube by cube -/

/-- The squares of the turns of the links in the cube at a coarse site. -/
def turns (Y : Fin 4 → Λ → ℍ) (y : Site4D Nc) : ℝ :=
  ∑ z : Bx (2 * L), ∑ μ, ‖Y μ (place y (pt z))‖ ^ 2

variable {Y : Fin 4 → Site4D (fine L Nc) → ℍ}

omit [∀ i, NeZero (Nc i)] [NeZero L] in
theorem turns_nonneg (Y : Fin 4 → Λ → ℍ) (y : Site4D Nc) : 0 ≤ turns Y y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_turns_all_le (Y : Fin 4 → Λ → ℍ) :
    ∑ y : Site4D Nc, turns Y y ≤ 16 * ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 := by
  have h1 := sum_place_le (L := L) (Nc := Nc) 2 (fun _ ↦ 0) (F := fun x ↦ ∑ μ, ‖Y μ x‖ ^ 2)
    fun x ↦ sum_nonneg fun μ _ ↦ sq_nonneg _
  have h2 : ∑ x, ∑ μ, ‖Y μ x‖ ^ 2 = ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 := sum_comm
  have h3 : ∀ y : Site4D Nc, turns Y y =
      ∑ w : Fin 4 → Fin (2 * L), ∑ μ, ‖Y μ (place y fun i ↦ ((w i).val : ℤ) + 0)‖ ^ 2 := by
    intro y
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun μ _ ↦ ?_
    simp only [add_zero]
    rfl
  rw [h2] at h1
  rw [sum_congr rfl fun y _ ↦ h3 y]
  refine h1.trans (le_of_eq ?_)
  push_cast
  ring

variable (hY : ∀ μ x, (Y μ x).re = 0) {k : ℕ} {S τ : ℝ} {U : Link4D (fine L Nc) → G}
  {φ : Site4D Nc → Bx (2 * L) → ℍ}

/-- **FRAMES ALONG THE CURVE, CUBE BY CUBE**: the frame of a cube changes by the turns of the links
    in this cube alone. -/
theorem exists_frames_local (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (hS0 : 0 ≤ S)
    (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) (hτ0 : 0 ≤ τ) (hτ : L * (τ * S) ≤ 1 / 1000000) :
    ∃ φ' : Site4D Nc → Bx (2 * L) → ℍ, Framed (move U hY τ) φ' ∧
      ∀ y, (∃ ρ : ℝ, wip (wt L) (fun z ↦ φ' y z - φ y z) (φ y) = ρ • (1 : ℍ)) ∧
        sz (fun z ↦ φ' y z - φ y z) ≤ (112000 * (L * (τ * √(turns Y y)))) ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by linarith
  have hts0 : 0 ≤ τ * S := mul_nonneg hτ0 hS0
  have key : ∀ y, ∃ χ : Bx (2 * L) → ℍ, IsLow (boxNet (2 * L)) (quats (move U hY τ) y) χ ∧
      (∃ ρ : ℝ, wip (wt L) (fun z ↦ χ z - φ y z) (φ y) = ρ • (1 : ℍ)) ∧
        sz (fun z ↦ χ z - φ y z) ≤ (112000 * (L * (τ * √(turns Y y)))) ^ 2 := by
    intro y
    have ht := tame_of_low hk hU (hF y)
    set M : ℝ := τ * √(turns Y y) with hMdef
    have hM0 : 0 ≤ M := mul_nonneg hτ0 (Real.sqrt_nonneg _)
    have hM4 : M ≤ 4 * (τ * S) := by
      have k1 : √(turns Y y) ≤ 4 * S := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have k2 := (single_le_sum (f := fun y ↦ turns Y y) (fun y _ ↦ turns_nonneg Y y)
          (mem_univ y)).trans (sum_turns_all_le Y)
        linarith
      have := mul_le_mul_of_nonneg_left k1 hτ0
      linarith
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
    have hM : ∑ p, ‖e p - 1‖ ^ 2 ≤ M ^ 2 := by
      calc ∑ p, ‖e p - 1‖ ^ 2 ≤ ∑ p : Bx (2 * L) × Fin 4,
            τ ^ 2 * ‖Y p.2 (place y (pt p.1))‖ ^ 2 := sum_le_sum fun p _ ↦ by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (he2 p) 2
        _ = τ ^ 2 * turns Y y := by
            rw [← mul_sum, Fintype.sum_prod_type]
            rfl
        _ = M ^ 2 := by rw [hMdef, mul_pow, Real.sq_sqrt (turns_nonneg Y y)]
    have hn := hU.sites y
    have hen : en (boxNet (2 * L)) (quats U y) (φ y) ≤ (L : ℝ) ^ 2 / 1000000 := by
      refine ht.energy.trans ?_
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 336 * (L : ℝ) ^ 2)
      have := sq_nonneg (L : ℝ)
      linarith
    have hsq : √(en (boxNet (2 * L)) (quats U y) (φ y)) ≤ L / 1000 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hen.trans (le_of_eq ?_)⟩
      ring
    have hg : √(144 * (L : ℝ) ^ 2) = 12 * L := by
      rw [show 144 * (L : ℝ) ^ 2 = (12 * L) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hLM : L * M ≤ 4 / 1000000 := by
      have := mul_le_mul_of_nonneg_left hM4 hL'.le
      linarith
    have hθ : L * M * (L * M) ≤ 4 / 1000000 * (4 / 1000000) :=
      mul_le_mul hLM hLM (by positivity) (by norm_num)
    have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hL1
    have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    obtain ⟨χ, h1, h2, h3⟩ := ht.low.exists_near (norm_quats U y) hdeg ht.three
      (g := 144 * (L : ℝ) ^ 2) (by positivity) ht.gap (by
        rw [ht.size]
        have := mul_le_mul_of_nonneg_right hen (by positivity : 0 ≤ 144 * (L : ℝ) ^ 2)
        have k1 : (L : ℝ) ^ 2 / 1000000 * (144 * (L : ℝ) ^ 2) = 144 / 1000000 * (L : ℝ) ^ 4 := by
          ring
        linarith) he1 hts0 hκ hM0 hM (by
        rw [hg]
        linarith) (by
        rw [ht.size]
        have k1 : 144 * (L : ℝ) ^ 2 * (3 ^ 2 * M ^ 2 / 2 + 3 * M *
            √(en (boxNet (2 * L)) (quats U y) (φ y))) ≤
              144 * (L : ℝ) ^ 2 * (3 ^ 2 * M ^ 2 / 2 + 3 * M * (L / 1000)) := by gcongr
        refine k1.trans ?_
        have k2 : 144 * (L : ℝ) ^ 2 * (3 ^ 2 * M ^ 2 / 2 + 3 * M * (L / 1000)) =
            648 * (L * M * (L * M)) + 432 / 1000 * (L : ℝ) ^ 2 * (L * M) := by ring
        have k3 : 432 / 1000 * (L : ℝ) ^ 2 * (L * M) ≤
            432 / 1000 * (L : ℝ) ^ 2 * (4 / 1000000) := by gcongr
        rw [k2]
        linarith) (by
        rw [ht.size, hg]
        have k1 : (12 * (L : ℝ) * (84 * M)) ^ 2 = 1016064 * (L * M * (L * M)) := by ring
        rw [k1]
        linarith)
      wt_nonneg (wt_le hL) (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 4) (by
        rw [ht.size, one_div_mul_eq_div, mul_div_assoc, div_self (by positivity), mul_one])
      ht.mean
    refine ⟨χ, ?_, h2, h3.trans ?_⟩
    · rw [he3] at h1
      exact h1
    · rw [hg]
      have k1 : (111 * (12 * (L : ℝ) * (84 * M))) ^ 2 = 111888 ^ 2 * (L * M) ^ 2 := by ring
      have k2 : (112000 * ((L : ℝ) * M)) ^ 2 = 112000 ^ 2 * (L * M) ^ 2 := by ring
      rw [k1, k2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  choose φ' h1 h2 using key
  exact ⟨φ', h1, h2⟩

end

noncomputable section

open Finset Filter Topology
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FiniteRangeInversionOfTheTransverseWilsonFormInOneDirection4D
  (pairing pairing_add_right pairing_smul current)
open Aperanton.TheAdjointCurlEquationOfTheWilsonLawWithAQuadraticSource4D (force)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.ForcesOfTheNoisesOfAFramedStepLaidOnTheLinesOfItsAverages4D
open Aperanton.PlaquettesOfAFramedAverageInWeightedSquaresOfThePlaquettesBelow4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-! ## Section 3. The noises along a curve of fields -/

/-- The noises of all coarse links. -/
def noises (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) : ℝ :=
  ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν)))

omit [NeZero L] in
theorem noises_nonneg' (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) :
    0 ≤ noises V U φ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ noise_nonneg (quat_unit _) _

/-- The inequality of Cauchy and Schwarz over the coarse links. -/
theorem sum_links_mul_le (f g : Site4D Nc → Fin 4 → ℝ) :
    ∑ y, ∑ ν, f y ν * g y ν ≤ √(∑ y, ∑ ν, f y ν ^ 2) * √(∑ y, ∑ ν, g y ν ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Site4D Nc × Fin 4)) (fun p ↦ f p.1 p.2)
    fun p ↦ g p.1 p.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

variable {k : ℕ} {U : Link4D (fine L Nc) → G} {φ φ' : Site4D Nc → Bx (2 * L) → ℍ}
  {Y : Fin 4 → Site4D (fine L Nc) → ℍ} (hY : ∀ μ x, (Y μ x).re = 0) {S τ η : ℝ}

/-- **THE NOISES ALONG THE CURVE.** With the new frames they are at most the old ones, plus their
    first order in the old frames, plus the price of the change of the frames, plus a term of the
    second order. The price has as factors the square root of all noises and the largest square root
    `η` of a noise and of what is near a coarse link. -/
theorem noises_along (V : Link4D Nc → G) (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ)
    (hS0 : 0 ≤ S) (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2) (hτ0 : 0 ≤ τ)
    (hτ : L * (τ * S) ≤ 1 / 1000000)
    (hη : ∀ y ν, √(noise (avg U φ y ν) (quat (V (y, ν)))) + √(load U y ν) ≤ η)
    (hφ : ∀ y, (∃ ρ : ℝ, wip (wt L) (fun z ↦ φ' y z - φ y z) (φ y) = ρ • (1 : ℍ)) ∧
      sz (fun z ↦ φ' y z - φ y z) ≤ (112000 * (L * (τ * √(turns Y y)))) ^ 2) :
    noises V (move U hY τ) φ' ≤ noises V U φ + tug U hY φ (slope V U φ) τ +
      2000000000 * (τ * S / L) * (η * √(noises V U φ)) +
      400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hts0 : 0 ≤ τ * S := mul_nonneg hτ0 hS0
  have hη0 : 0 ≤ η :=
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hη 0 0)
  have hall := (sum_turns_all_le Y).trans (mul_le_mul_of_nonneg_left hS (by norm_num))
  have ht4 : ∀ y, √(turns Y y) ≤ 4 * S := fun y ↦ by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have := (single_le_sum (f := fun y ↦ turns Y y) (fun y _ ↦ turns_nonneg Y y)
      (mem_univ y)).trans hall
    linarith
  have hZ : ∀ y, sz (fun z ↦ φ' y z - φ y z) ≤ (500000 * (L * (τ * S))) ^ 2 := fun y ↦ by
    refine (hφ y).2.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have k1 := mul_le_mul_of_nonneg_left (ht4 y) (mul_nonneg hL'.le hτ0)
    have k2 : 0 ≤ L * (τ * S) := by positivity
    linarith
  set ψ : Site4D Nc → Fin 4 → ℝ := fun y ν ↦ noise (avg U φ y ν) (quat (V (y, ν))) with hψ
  have hψ0 : ∀ y ν, 0 ≤ ψ y ν := fun y ν ↦ noise_nonneg (quat_unit _) _
  set T : Site4D Nc → Fin 4 → ℝ := fun y ν ↦ √(turns Y y) + √(turns Y (y + unitStep ν)) with hT
  -- one coarse link
  have key : ∀ y ν, noise (avg (move U hY τ) φ' y ν) (quat (V (y, ν))) ≤ ψ y ν +
      2 * inner ℝ (slope V U φ y ν) (wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) +
      112000000 * (τ / L) * η * (T y ν * √(ψ y ν)) +
      100000000000000 * (L * (τ * S)) ^ 2 := by
    intro y ν
    have h1 := link_expand hY hk hU hF hS0 (norm_le_of_sum hS0 hS) hτ0 hτ hZ y ν
      (quat_unit (V (y, ν)))
    have h2 := frames_pay_prod hk hU hF y ν (quat_unit (V (y, ν)))
      (ζ := fun y z ↦ φ' y z - φ y z) (fun y ↦ (hφ y).1)
      (Z := fun y ↦ 112000 * (L * (τ * √(turns Y y)))) (fun y ↦ by positivity) fun y ↦ (hφ y).2
    have h3 : 500 / (L : ℝ) ^ 2 * (112000 * (L * (τ * √(turns Y y))) +
        112000 * (L * (τ * √(turns Y (y + unitStep ν))))) *
          (√(ψ y ν) * (√(ψ y ν) + √(load U y ν))) ≤
            56000000 * (τ / L) * η * (T y ν * √(ψ y ν)) := by
      have e1 : (L : ℝ) / L ^ 2 = 1 / L := by
        rw [sq, div_mul_cancel_left₀ hL'.ne', one_div]
      calc 500 / (L : ℝ) ^ 2 * (112000 * (L * (τ * √(turns Y y))) +
          112000 * (L * (τ * √(turns Y (y + unitStep ν))))) *
            (√(ψ y ν) * (√(ψ y ν) + √(load U y ν))) =
            56000000 * τ * ((L : ℝ) / L ^ 2) * (T y ν * √(ψ y ν)) *
              (√(ψ y ν) + √(load U y ν)) := by
              rw [hT]
              ring
        _ ≤ 56000000 * τ * ((L : ℝ) / L ^ 2) * (T y ν * √(ψ y ν)) * η :=
            mul_le_mul_of_nonneg_left (hη y ν) (by
              rw [hT]
              positivity)
        _ = _ := by
            rw [e1]
            ring
    have h4 := h2.trans h3
    have h5 : slope V U φ y ν = tilt (avg U φ y ν) (quat (V (y, ν))) := rfl
    rw [h5]
    linarith
  -- the sum over the coarse links
  have hsum := sum_le_sum fun y (_ : y ∈ (univ : Finset (Site4D Nc))) ↦
    sum_le_sum fun ν (_ : ν ∈ (univ : Finset (Fin 4))) ↦ key y ν
  have e : ∀ (f g h : Site4D Nc → Fin 4 → ℝ) (c q : ℝ),
      ∑ y, ∑ ν, (f y ν + g y ν + c * h y ν + q) =
        ∑ y, ∑ ν, f y ν + ∑ y, ∑ ν, g y ν + c * ∑ y, ∑ ν, h y ν +
          (Fintype.card (Site4D Nc) : ℝ) * (4 * q) := by
    intro f g h c q
    have e1 : ∀ y, ∑ ν, (f y ν + g y ν + c * h y ν + q) =
        ∑ ν, f y ν + ∑ ν, g y ν + c * ∑ ν, h y ν + 4 * q := by
      intro y
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [sum_congr rfl fun y _ ↦ e1 y, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
  have hsum2 := hsum.trans_eq (e _ _ _ _ _)
  -- the price
  have hTT : √(∑ y, ∑ ν, T y ν ^ 2) ≤ 16 * S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have k1 : ∀ y ν, T y ν ^ 2 ≤ 2 * turns Y y + 2 * turns Y (y + unitStep ν) := by
      intro y ν
      have a1 := Real.sq_sqrt (turns_nonneg Y y)
      have a2 := Real.sq_sqrt (turns_nonneg Y (y + unitStep ν))
      have a3 := sq_nonneg (√(turns Y y) - √(turns Y (y + unitStep ν)))
      change (√(turns Y y) + √(turns Y (y + unitStep ν))) ^ 2 ≤ _
      linarith
    have k2 : ∀ ν : Fin 4, ∑ y : Site4D Nc, turns Y (y + unitStep ν) = ∑ y, turns Y y := fun ν ↦
      Equiv.sum_comp (Equiv.addRight (unitStep ν)) (turns Y)
    calc ∑ y, ∑ ν, T y ν ^ 2 ≤ ∑ y, ∑ ν, (2 * turns Y y + 2 * turns Y (y + unitStep ν)) :=
          sum_le_sum fun y _ ↦ sum_le_sum fun ν _ ↦ k1 y ν
      _ = ∑ ν : Fin 4, 4 * ∑ y, turns Y y := by
          rw [sum_comm]
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, k2]
          ring
      _ = 16 * ∑ y, turns Y y := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ (16 * S) ^ 2 := by linarith
  have hψs : ∑ y, ∑ ν, √(ψ y ν) ^ 2 = noises V U φ :=
    sum_congr rfl fun y _ ↦ sum_congr rfl fun ν _ ↦ Real.sq_sqrt (hψ0 y ν)
  have hprice : ∑ y, ∑ ν, T y ν * √(ψ y ν) ≤ 16 * S * √(noises V U φ) := by
    have := sum_links_mul_le T fun y ν ↦ √(ψ y ν)
    rw [hψs] at this
    exact this.trans (mul_le_mul_of_nonneg_right hTT (Real.sqrt_nonneg _))
  have hprice2 : 112000000 * (τ / L) * η * ∑ y, ∑ ν, T y ν * √(ψ y ν) ≤
      2000000000 * (τ * S / L) * (η * √(noises V U φ)) := by
    refine (mul_le_mul_of_nonneg_left hprice (by positivity)).trans ?_
    have k1 : 0 ≤ τ * S / L * (η * √(noises V U φ)) := by positivity
    have k2 : 112000000 * (τ / L) * η * (16 * S * √(noises V U φ)) =
        1792000000 * (τ * S / L * (η * √(noises V U φ))) := by ring
    rw [k2]
    linarith
  have hn : noises V U φ = ∑ y, ∑ ν, ψ y ν := rfl
  have hn' : noises V (move U hY τ) φ' =
      ∑ y, ∑ ν, noise (avg (move U hY τ) φ' y ν) (quat (V (y, ν))) := rfl
  have ht : tug U hY φ (slope V U φ) τ = ∑ y, ∑ ν, 2 * inner ℝ (slope V U φ y ν)
      (wip (wt L) (φ y) fun z ↦
        (line (move U hY τ) y ν z - line U y ν z) * φ (y + unitStep ν) z) := rfl
  rw [hn', ht]
  rw [← hn] at hsum2
  linarith

/-! ## Section 4. The balance at a least field, for any functional of the fine field -/

/-- **A FORCE OF A FUNCTIONAL** of the fine field: the first order of the functional along every
    curve is twice the product with `g`. -/
def HasForce (Ψ : Ω → ℝ) (U : Ω) (g : Fin 4 → Λ → ℍ) : Prop :=
  ∀ (Y : Fin 4 → Λ → ℍ) (hY : ∀ μ x, (Y μ x).re = 0), Ψ (move U hY 0) = Ψ U ∧
    HasDerivAt (fun τ ↦ Ψ (move U hY τ)) (∑ ν, pairing (Y ν) ((2 : ℝ) • g ν)) 0

/-- A field and its frames that make a functional of the fine field and the noises against the
    coarse field `V` as small as possible. -/
def LeastFor (Ψ : Ω → ℝ) (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) : Prop :=
  Framed U φ ∧ ∀ (U' : Ω) (φ' : Site4D Nc → Bx (2 * L) → ℍ),
    Framed U' φ' → Ψ U + noises V U φ ≤ Ψ U' + noises V U' φ'

variable {Ψ : (Link4D (fine L Nc) → G) → ℝ} {g : Fin 4 → Site4D (fine L Nc) → ℍ}
  {V : Link4D Nc → G}

include hY in
/-- **THE FIRST ORDER AT A LEAST FIELD** is at least minus the price of the change of the frames. -/
theorem first_order_of (hk : L = 2 ^ k) (hΨ : HasForce Ψ U g) (h : LeastFor Ψ V U φ)
    (hU : Calm U) (hS0 : 0 ≤ S) (hS : ∑ μ, ∑ x, ‖Y μ x‖ ^ 2 ≤ S ^ 2)
    (hη : ∀ y ν, √(noise (avg U φ y ν) (quat (V (y, ν)))) + √(load U y ν) ≤ η) :
    0 ≤ (∑ ν, pairing (Y ν) ((2 : ℝ) • g ν + spread U φ (slope V U φ) ν)) +
      2000000000 * (S / L) * (η * √(noises V U φ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  obtain ⟨hz, hder⟩ := hΨ Y hY
  set c1 : ℝ := 2000000000 * (S / L) * (η * √(noises V U φ)) with hc1
  set c2 : ℝ := 400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * S) ^ 2 with hc2
  set F : ℝ → ℝ := fun τ ↦ Ψ (move U hY τ) + tug U hY φ (slope V U φ) τ with hFdef
  have hF0 : F 0 = Ψ U := by
    rw [hFdef]
    dsimp only
    rw [hz, tug_zero, add_zero]
  have hdF : HasDerivAt F (∑ ν, pairing (Y ν) ((2 : ℝ) • g ν + spread U φ (slope V U φ) ν)) 0 := by
    refine (hder.add (hasDerivAt_tug U hY (φ := φ) (δ := slope V U φ))).congr_deriv ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ν _ ↦ (pairing_add_right _ _ _).symm
  have hd := hdF.tendsto_slope_zero_right
  have hid : Tendsto (fun τ : ℝ ↦ c2 * τ) (𝓝[>] 0) (𝓝 (c2 * 0)) :=
    ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht := (hd.add_const c1).add hid
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ τ⁻¹ • (F (0 + τ) - F 0) + c1 + c2 * τ := by
    have hb : 0 < 1 / (1000000 * ((L : ℝ) * (S + 1))) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hb] with τ hτ
    obtain ⟨hτ0, hτ1⟩ := hτ
    have hsmall : (L : ℝ) * (τ * S) ≤ 1 / 1000000 := by
      rw [lt_div_iff₀ (by positivity)] at hτ1
      have h1 : 0 ≤ τ * (L : ℝ) := by positivity
      linarith
    obtain ⟨φ', hF', hφ'⟩ := exists_frames_local hY hk hU h.1 hS0 hS hτ0.le hsmall
    have hv := noises_along hY V hk hU h.1 hS0 hS hτ0.le hsmall hη hφ'
    have hl := h.2 _ _ hF'
    have h1 : 0 ≤ (F τ - Ψ U) + 2000000000 * (τ * S / L) * (η * √(noises V U φ)) +
        400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2 := by
      rw [hFdef]
      dsimp only
      linarith
    have h2 := mul_nonneg (inv_nonneg.mpr hτ0.le) h1
    have h3 : τ⁻¹ * ((F τ - Ψ U) + 2000000000 * (τ * S / L) * (η * √(noises V U φ)) +
        400000000000000 * (Fintype.card (Site4D Nc) : ℝ) * (L * (τ * S)) ^ 2) =
        τ⁻¹ * (F τ - Ψ U) + c1 + c2 * τ := by
      calc _ = τ⁻¹ * (F τ - Ψ U) + τ⁻¹ * τ * c1 + τ⁻¹ * τ * (c2 * τ) := by
            rw [hc1, hc2]
            ring
        _ = _ := by rw [inv_mul_cancel₀ hτ0.ne', one_mul, one_mul]
    rw [zero_add, hF0, smul_eq_mul, ← h3]
    exact h2
  have hlim := ge_of_tendsto ht he
  linarith

/-- **THE BALANCE AT A LEAST FIELD.** Twice the force of the functional and the spread current of
    the noises cancel up to a field whose square norm has the square root of all noises as a
    factor. -/
theorem balance_of (hk : L = 2 ^ k) (hΨ : HasForce Ψ U g) (hg : ∀ ν x, (g ν x).re = 0)
    (h : LeastFor Ψ V U φ) (hU : Calm U)
    (hη : ∀ y ν, √(noise (avg U φ y ν) (quat (V (y, ν)))) + √(load U y ν) ≤ η) :
    √(∑ ν, mass ((2 : ℝ) • g ν + spread U φ (slope V U φ) ν)) ≤
      2000000000 / L * (η * √(noises V U φ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hη0 : 0 ≤ η :=
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hη 0 0)
  set X : Fin 4 → Λ → ℍ := fun ν ↦ (2 : ℝ) • g ν + spread U φ (slope V U φ) ν with hX
  change √(∑ ν, mass (X ν)) ≤ _
  set m : ℝ := ∑ ν, mass (X ν) with hm
  have hm0 : 0 ≤ m := sum_nonneg fun ν _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  have hre : ∀ μ x, (-X μ x).re = 0 := by
    intro μ x
    change (-((2 : ℝ) • g μ x + spread U φ (slope V U φ) μ x)).re = 0
    rw [Quaternion.re_neg, Quaternion.re_add, Quaternion.re_smul, hg, re_spread, smul_zero,
      add_zero, neg_zero]
  have hS : ∑ μ, ∑ x, ‖-X μ x‖ ^ 2 ≤ √m ^ 2 := by
    rw [Real.sq_sqrt hm0, hm]
    exact le_of_eq (sum_congr rfl fun μ _ ↦ sum_congr rfl fun x _ ↦ by rw [norm_neg])
  have key : 0 ≤ (∑ ν, pairing (fun x ↦ -X ν x) (X ν)) +
      2000000000 * (√m / L) * (η * √(noises V U φ)) :=
    first_order_of (Y := fun μ x ↦ -X μ x) hre hk hΨ h hU (Real.sqrt_nonneg m) hS hη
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
    calc m ≤ 2000000000 * (√m / L) * (η * √(noises V U φ)) := by linarith
      _ = √m * (2000000000 / L * (η * √(noises V U φ))) := by ring

/-- The force of Wilson's action. -/
theorem hasForce_act (U : Ω) : HasForce act U (force U) := by
  intro Y hY
  refine ⟨act_move_zero U hY, (hasDerivAt_action U hY).congr_deriv ?_⟩
  rw [mul_sum]
  exact sum_congr rfl fun ν _ ↦ (pairing_smul _ _ _).symm

/-- **THE FORCE OF THE NOISES OF THE LEVEL BELOW**, as a function of the field they are read
    against: at a link it is minus half the force of the noise of this link. -/
theorem hasForce_noises (M : Λ → Fin 4 → ℍ) (U : Ω) :
    HasForce (fun W ↦ ∑ x, ∑ μ, noise (M x μ) (quat (W (x, μ)))) U
      fun μ x ↦ -(M x μ * star (u U μ x)).im := by
  intro Y hY
  have hz : ∀ μ x, quat (move U hY 0 (x, μ)) = quat (U (x, μ)) := fun μ x ↦
    congrFun (u_move_zero U hY μ) x
  refine ⟨sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ by rw [hz], ?_⟩
  have h1 : ∀ (x : Λ) (μ : Fin 4), HasDerivAt (fun τ ↦ noise (M x μ) (quat (move U hY τ (x, μ))))
      (2 * inner ℝ (Y μ x) (-(M x μ * star (u U μ x)).im)) 0 := by
    intro x μ
    have k1 : HasDerivAt (fun τ ↦ inner ℝ (M x μ) (u (move U hY τ) μ x))
        (inner ℝ (M x μ) (Y μ x * u U μ x)) 0 :=
      (innerSL ℝ (M x μ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_u U hY μ x)
    have k2 := (k1.const_sub ‖M x μ‖).const_mul 2
    refine k2.congr_deriv ?_
    rw [inner_neg_right, inner_im (hY μ x), real_inner_comm, inner_mulR]
  refine (HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun μ _ ↦ h1 x μ).congr_deriv ?_
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [pairing_smul]
  unfold pairing
  rw [mul_sum]

/-! ## Section 5. The forces of the noises of adjacent levels -/

/-- What is added to the forces of the noises on their way one level down. -/
def added (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ) (g : Fin 4 → Λ → ℍ)
    (ν : Fin 4) (x : Λ) : ℝ :=
  lay ν (fun y z ↦ 2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)) x +
    ‖((2 : ℝ) • g ν + spread U φ (slope V U φ) ν) x‖

omit [NeZero L] in
theorem added_nonneg (V : Link4D Nc → G) (U : Ω) (φ : Site4D Nc → Bx (2 * L) → ℍ)
    (g : Fin 4 → Λ → ℍ) (ν : Fin 4) (x : Λ) : 0 ≤ added V U φ g ν x :=
  add_nonneg (lay_nonneg (fun _ _ ↦ by positivity) x) (norm_nonneg _)

/-- **THE FORCE AT A LINK IS BELOW THE FORCES OF THE NOISES ONE LEVEL UP**, laid on the lines of the
    averages with the factor one, plus what is added. -/
theorem norm_two_force_le (hk : L = 2 ^ k) (hU : Calm U) (hF : Framed U φ) (V : Link4D Nc → G)
    (g : Fin 4 → Λ → ℍ) (ν : Fin 4) (x : Λ) :
    ‖(2 : ℝ) • g ν x‖ ≤ lay ν (fun y _ ↦ ‖pull (avg U φ y ν) (quat (V (y, ν)))‖) x +
      added V U φ g ν x := by
  have hM : ∀ y ν, 0 < ‖avg U φ y ν‖ := fun y ν ↦ by
    have := half_le_avg hk hU hF y ν
    linarith
  have h1 := norm_spread_le hM V ν x
  have e : (2 : ℝ) • g ν x = ((2 : ℝ) • g ν + spread U φ (slope V U φ) ν) x -
      spread U φ (slope V U φ) ν x := by
    change (2 : ℝ) • g ν x = (2 : ℝ) • g ν x + spread U φ (slope V U φ) ν x -
      spread U φ (slope V U φ) ν x
    abel
  have h2 := norm_sub_le (((2 : ℝ) • g ν + spread U φ (slope V U φ) ν) x)
    (spread U φ (slope V U φ) ν x)
  rw [e]
  unfold added
  linarith

/-- **WHAT IS ADDED TO THE FORCES** at a step is small in the square norm, with the square root of
    all noises as a factor and the side of the step in the denominator. -/
theorem sqrt_added_le (hk : L = 2 ^ k) (hΨ : HasForce Ψ U g) (hg : ∀ ν x, (g ν x).re = 0)
    (h : LeastFor Ψ V U φ) (hU : Calm U)
    (hη : ∀ y ν, √(noise (avg U φ y ν) (quat (V (y, ν)))) + √(load U y ν) ≤ η) :
    √(∑ ν, ∑ x, added V U φ g ν x ^ 2) ≤ 3000000000 / L * (η * √(noises V U φ)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hη0 : 0 ≤ η :=
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (hη 0 0)
  have h1 := balance_of hk hΨ hg h hU hη
  have h2 : √(∑ ν, ∑ x : Λ,
      lay ν (fun y z ↦ 2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)) x ^ 2) ≤
        42 / L * (η * √(noises V U φ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have k1 : ∀ ν : Fin 4, ∑ x : Λ,
        lay ν (fun y z ↦ 2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)) x ^ 2 ≤
          1728 / (L : ℝ) ^ 2 * η ^ 2 * ∑ y, noise (avg U φ y ν) (quat (V (y, ν))) := by
      intro ν
      refine (sum_lay_sq_le ν _).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ ↦ ?_
      have a1 : ∑ z, wt L z * (2 * (‖slope V U φ y ν‖ * ‖term U φ y ν z - avg U φ y ν‖)) ^ 2 =
          4 * ‖slope V U φ y ν‖ ^ 2 * dev (wt L) (term U φ y ν) := by
        rw [dev, mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [← avg_eq_mean]
        ring
      have a2 := dev_term_le hk hU h.1 y ν
      have a3 := slope_sq_le (V := V) hk hU h.1 y ν
      have a4 : load U y ν ≤ η ^ 2 := by
        have b1 := hη y ν
        have b2 := Real.sqrt_nonneg (noise (avg U φ y ν) (quat (V (y, ν))))
        have b3 := pow_le_pow_left₀ (Real.sqrt_nonneg (load U y ν)) (by linarith) 2 (b := η)
        rwa [Real.sq_sqrt (load_nonneg U y ν)] at b3
      have a5 : 0 ≤ noise (avg U φ y ν) (quat (V (y, ν))) := noise_nonneg (quat_unit _) _
      have a6 : 4 * ‖slope V U φ y ν‖ ^ 2 * dev (wt L) (term U φ y ν) ≤
          4 * (2 * noise (avg U φ y ν) (quat (V (y, ν)))) * (216 * η ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left a3 (by norm_num))
          (a2.trans (mul_le_mul_of_nonneg_left a4 (by norm_num))) (dev_nonneg wt_nonneg _)
          (by positivity)
      rw [a1]
      calc 1 / (L : ℝ) ^ 2 * (4 * ‖slope V U φ y ν‖ ^ 2 * dev (wt L) (term U φ y ν)) ≤
            1 / (L : ℝ) ^ 2 * (4 * (2 * noise (avg U φ y ν) (quat (V (y, ν)))) *
              (216 * η ^ 2)) := mul_le_mul_of_nonneg_left a6 (by positivity)
        _ = _ := by ring
    have k2 : ∑ ν, ∑ y, noise (avg U φ y ν) (quat (V (y, ν))) = noises V U φ := sum_comm
    refine (sum_le_sum fun ν _ ↦ k1 ν).trans ?_
    rw [← mul_sum, k2]
    have k3 := noises_nonneg' V U φ
    have k4 : (42 / (L : ℝ) * (η * √(noises V U φ))) ^ 2 =
        1764 / (L : ℝ) ^ 2 * η ^ 2 * noises V U φ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt k3]
      ring
    rw [k4]
    gcongr
    norm_num
  have h3 := sqrt_sum_sq_add_le (univ : Finset (Fin 4 × Λ))
    (fun p ↦ lay p.1 (fun y z ↦ 2 * (‖slope V U φ y p.1‖ * ‖term U φ y p.1 z - avg U φ y p.1‖)) p.2)
    fun p ↦ ‖((2 : ℝ) • g p.1 + spread U φ (slope V U φ) p.1) p.2‖
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h3
  have h4 : √(∑ ν, ∑ x, added V U φ g ν x ^ 2) ≤ 42 / L * (η * √(noises V U φ)) +
      2000000000 / L * (η * √(noises V U φ)) := h3.trans (add_le_add h2 h1)
  have h5 : 0 ≤ 1 / (L : ℝ) * (η * √(noises V U φ)) := by positivity
  have h6 : 42 / (L : ℝ) * (η * √(noises V U φ)) + 2000000000 / L * (η * √(noises V U φ)) =
      2000000042 * (1 / (L : ℝ) * (η * √(noises V U φ))) := by ring
  have h7 : 3000000000 / (L : ℝ) * (η * √(noises V U φ)) =
      3000000000 * (1 / (L : ℝ) * (η * √(noises V U φ))) := by ring
  rw [h6] at h4
  rw [h7]
  linarith

end

end Aperanton.NoisesOfAdjacentLevelsOfAFramedTowerBalance4D
