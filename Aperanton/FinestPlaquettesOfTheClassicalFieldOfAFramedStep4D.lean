/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D
import Aperanton.LeastFieldOfAFramedStepOfAnySide4D

/-!
# The finest plaquettes of the classical field of a framed block step, from the coarse action alone

Namespace `Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D`.

## What it binds

The framed block step of any side `L = 2 ^ k` over a torus of coarse sites, its functional `value V
U φ` and its least fields `IsLeast V U φ` (`LeastFieldOfAFramedStepOfAnySide4D`); `coarse V` is
Wilson's action of the coarse field `V` of SU(2), the sum of the squares of the distances of its
plaquettes from the unit; the filling of a grid (`ACoarseFieldIsFilledOnTheWholeGrid4D`).

## What it holds

1. A FINE FIELD OVER A COARSE ONE (`exists_fine_field`): there is one number `c` such that every
   coarse field on every torus has for every side `L` a fine field whose products along the coarse
   links are the coarse field, with plaquettes at most `c h(y) / L²` near a coarse site `y`, `h(y)²`
   the sum of the squares of the coarse plaquettes near `y` (`hood`).
2. ITS AVERAGES (`noise_at_filled`): in the frames of this field the average on a coarse link is
   within a number times `h(y) + h(y')` of the coarse link.
3. THE LEAST VALUE IS OF THE SIZE OF THE COARSE ACTION (`exists_value_le`): there is one number `K`
   with `value ≤ K² (coarse action)` for some field, as soon as `K` times the root of the coarse
   action is at most one.
4. THE FINEST PLAQUETTES (`finest_plaquettes_of_the_classical_field`): there is one number `C` such
   that for every side `L = 2 ^ k` of the step, every torus and every coarse field `V` with the
   action `E`,

       C √E ≤ 1   gives   |U(∂p) - 1| ≤ C (1 / L² + √E / L) √E

   at every plaquette `p` of every least field `U` over `V`; and a least field exists. The smallness
   asked of `E` is free of `L`: the statement is uniform in the number `k` of doublings between the
   two lattices.
5. OVER A CLEAN COARSE FIELD (`finest_plaquettes_over_a_clean_field`): if the plaquettes of `V` are
   at most `t` on a set of `n` plaquettes and the unit off it, and `C √n t ≤ 1`, every plaquette of
   every least field is at most `C (1 / L² + √n t / L) √n t`, with the same number `C` for every
   side, every torus and every such field.

## From which hypotheses, and what supplies each

`L = 2 ^ k` and the smallness of the coarse action, free of `L`. A coarse field that is clean in a
window is cut off to one that is the same in the window, flat outside of a box and clean everywhere
by root 2913; there `n` is the number of plaquettes of the box.

## The names that this module holds

`low`; `edges`; `edges_of_dvd`; `edges_of_not_dvd`; `unit_edges`; `low_add`; `shift_edges`;
`run_edges`; `low_up`; `square_edges`; `exists_field_of_periodic`; `hood`; `hood_nonneg`; `coarse`;
`sum_hood_le`; `coarse_nonneg`; `exists_fine_field`; `norm_carried_carry_le`; `norm_comb_carry_le`;
`off_comb_zero_le`; `exists_unit_near`; `noise_le_sq`; `noise_at_filled`; `sum_le_sum_cells`;
`exists_value_le`; `finest_plaquettes_of_the_classical_field`; `coarse_le_of_clean`;
`finest_plaquettes_over_a_clean_field`.

## The domain of the statement

Every torus of coarse sites of four dimensions, every `k`, every coarse field of SU(2) whose action
is at most `C ^ (-2)`. One block step above Wilson's action, of any side.

## The proof

The coarse field is put on the edges of the grid of the side `L`, one coarse link on one fine link,
and all cells are filled. The filling moves with the grid, so it is a field on the fine torus. A
comb in the cube of a coarse site gives a function whose covariant energy is small, so by the gap it
is near a frame; the comb of the next coarse site is the comb moved, up to the plaquettes that a
ladder of `L` links sweeps, so the averages in these frames are near the coarse links. The value of
this field bounds the least value, and the bound of the plaquettes of a least field by its value
gives the statement.

## The constants at the values the hypotheses force

`C` is one number, free of `L`, of the torus and of the field. AGAINST THE QUANTITY IT STANDS
BESIDE: with `L = 2 ^ k` a power of the logarithm of the coupling and coarse plaquettes at most a
power of `1/L` in a window of a power of `log L`, `√E` is a power of `1/L`, so the finest plaquettes
are at most `L ^ (-2)` times the coarse ones up to powers of `log L`, which come from the size of
the window.

## The row

`LeastFieldOfAFramedStepOfAnySide4D` has the plaquettes of a least field from its value. Here the
value is replaced by the action of the coarse field, so the statement has no hypothesis on the fine
field.

## The controls

`V` constant one: `E = 0` and the least field is flat. The forged claim puts `L³` in the place of
`L²`: a coarse plaquette is the product of `L²` fine ones, so for a small field and a large `L` it
fails. It is refused.

## The field it works towards

Clause (K) of the kernel of a chain of block steps, sections 11.11 and 11.12 of
`DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`: the
healing of the finest plaquettes by the classical field of one step of a large side, for the second
hypothesis of the end theorem of SU(2) (root 2935).
-/

set_option autoImplicit false

namespace Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.TheConditionalWilsonLawInOneDirectionOnATransverseQuadraticForm4D (Plane)
open Aperanton.ExactTangentContactInTheFourDimensionalWilsonCurvatureEquation4D (sum_faces)
open Aperanton.TheCovariantCurlEquationForTheActualWilsonPlaquette4D (face face_self)
open Aperanton.PlaquettesOfAWilsonFieldFromItsActionAndItsForceAtEveryScale4D
  (mass_face_le_action)
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next up up_self up_ne up_zero UnitField defect defect_nonneg run run_zero run_succ PlaqIn)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D
  (Field4 Fills corner corner_dvd corner_le lt_corner_add FaceOf FaceOf.dvd square run_congr
    shiftField defect_shiftField up_apply)
open Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.Klitys (plaqSum)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep

/-! ## Section 1. A coarse field on the edges of the grid -/

variable {L : ℕ} {Nc : Fin 4 → ℕ}

/-- The coarse site under a site of the lattice. -/
def low (L : ℕ) (x : Fin 4 → ℤ) : Site4D Nc := fun i ↦ ((x i / L : ℤ) : ZMod (Nc i))

open scoped Classical in
/-- The coarse field on the edges of the grid of the side `L`: the whole coarse link on the first
    fine link of the edge, one on the others. -/
def edges (L : ℕ) (V : Link4D Nc → G) : Field4 := fun x μ ↦
  if ∀ i, (L : ℤ) ∣ x i then quat (V (low L x, μ)) else 1

theorem edges_of_dvd (V : Link4D Nc → G) {x : Fin 4 → ℤ} (h : ∀ i, (L : ℤ) ∣ x i) (μ : Fin 4) :
    edges L V x μ = quat (V (low L x, μ)) := by
  unfold edges
  exact ite_eq_left h

theorem edges_of_not_dvd (V : Link4D Nc → G) {x : Fin 4 → ℤ} (h : ¬∀ i, (L : ℤ) ∣ x i)
    (μ : Fin 4) : edges L V x μ = 1 := by
  unfold edges
  exact ite_eq_right h

theorem unit_edges (V : Link4D Nc → G) : UnitField (edges L V) := by
  intro x μ
  by_cases h : ∀ i, (L : ℤ) ∣ x i
  · rw [edges_of_dvd V h]
    exact quat_unit _
  · rw [edges_of_not_dvd V h]
    exact norm_one

theorem low_add (hL : 0 < L) (x : Fin 4 → ℤ) (w : Fin 4 → ℤ) :
    (low L fun i ↦ x i + L * w i : Site4D Nc) = fun i ↦ low L x i + (w i : ZMod (Nc i)) := by
  funext i
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  change (((x i + L * w i) / L : ℤ) : ZMod (Nc i)) =
    ((x i / L : ℤ) : ZMod (Nc i)) + (w i : ZMod (Nc i))
  rw [Int.add_mul_ediv_left _ _ hL', Int.cast_add]

/-- The coarse field on the edges has the periods of the torus. -/
theorem shift_edges (hL : 0 < L) (V : Link4D Nc → G) (w : Fin 4 → ℤ) :
    shiftField (edges L V) (fun i ↦ L * (Nc i * w i)) = edges L V := by
  funext x μ
  have h1 : (∀ i, (L : ℤ) ∣ x i + L * (Nc i * w i)) ↔ ∀ i, (L : ℤ) ∣ x i :=
    forall_congr' fun i ↦ dvd_add_left (dvd_mul_right _ _)
  have h2 : (low L fun i ↦ x i + L * (Nc i * w i) : Site4D Nc) = low L x := by
    rw [low_add hL x fun i ↦ Nc i * w i]
    funext i
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  change edges L V (fun i ↦ x i + L * (Nc i * w i)) μ = edges L V x μ
  by_cases h : ∀ i, (L : ℤ) ∣ x i
  · rw [edges_of_dvd V (h1.mpr h), edges_of_dvd V h, h2]
  · rw [edges_of_not_dvd V (mt h1.mp h), edges_of_not_dvd V h]

/-- The product along an edge of the grid is the coarse link. -/
theorem run_edges (hL : 0 < L) (V : Link4D Nc → G) {z : Fin 4 → ℤ} (hz : ∀ i, (L : ℤ) ∣ z i)
    (k : Fin 4) : run (edges L V) z k L = quat (V (low L z, k)) := by
  have h : ∀ n : ℕ, n < L → run (edges L V) z k (n + 1) = quat (V (low L z, k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [run_succ, run_zero, up_zero, one_mul, edges_of_dvd V hz]
    | succ n ih =>
      intro hn
      have h1 : ¬∀ i, (L : ℤ) ∣ up z k (n + 1) i := by
        intro h2
        have h3 := h2 k
        rw [up_self] at h3
        have h4 : (L : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := (dvd_add_right (hz k)).mp h3
        have h5 := Int.le_of_dvd (by exact_mod_cast Nat.succ_pos n) h4
        have h6 : L ≤ n + 1 := by exact_mod_cast h5
        omega
      rw [run_succ, ih (by omega), edges_of_not_dvd V h1, mul_one]
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact h n (Nat.lt_succ_self n)

theorem low_up (hL : 0 < L) (z : Fin 4 → ℤ) (k : Fin 4) :
    (low L (up z k L) : Site4D Nc) = low L z + unitStep k := by
  have e : up z k L = fun i ↦ z i + L * (Pi.single k 1 : Fin 4 → ℤ) i := by
    funext i
    rw [up_apply]
    by_cases h : i = k
    · rw [ite_eq_left h, h, Pi.single_eq_same, mul_one]
    · rw [ite_eq_right h, Pi.single_eq_of_ne h, mul_zero]
  rw [e, low_add hL]
  funext i
  change low L z i + ((Pi.single k 1 : Fin 4 → ℤ) i : ZMod (Nc i)) =
    low L z i + (unitStep k : Site4D Nc) i
  unfold unitStep
  by_cases h : i = k
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Int.cast_zero]

/-- The products round the squares of the grid are the coarse plaquettes. -/
theorem square_edges (hL : 0 < L) (V : Link4D Nc → G) {z : Fin 4 → ℤ} (hz : ∀ i, (L : ℤ) ∣ z i)
    (i k : Fin 4) : square (edges L V) L z i k = ‖face V k i (low L z)‖ := by
  have h1 : ∀ j l, (L : ℤ) ∣ up z j L l := by
    intro j l
    rw [up_apply]
    refine dvd_add (hz l) ?_
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero _
  rw [square, run_edges hL V hz, run_edges hL V (h1 k), run_edges hL V hz, run_edges hL V (h1 i),
    low_up hL, low_up hL]
  rfl

/-! ## Section 2. The filled field on the torus -/

variable [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-- A field on the lattice with the periods of the torus is a field on the torus. -/
theorem exists_field_of_periodic {W : Field4} (hW : UnitField W)
    (hper : ∀ w : Fin 4 → ℤ, shiftField W (fun i ↦ L * (Nc i * w i)) = W) :
    ∃ U : Ω, ∀ (x : Fin 4 → ℤ) (μ : Fin 4),
      u U μ (fun i ↦ ((x i : ℤ) : ZMod (L * Nc i))) = W x μ := by
  choose g hg using fun ℓ : Link4D (fine L Nc) ↦
    exists_quat (hW (fun i ↦ ((ℓ.1 i).val : ℤ)) ℓ.2)
  refine ⟨g, fun x μ ↦ (hg _).trans ?_⟩
  have h1 : ∀ i, (((x i : ℤ) : ZMod (L * Nc i)).val : ℤ) = x i % ((L * Nc i : ℕ) : ℤ) := fun i ↦ by
    have : NeZero (L * Nc i) := ⟨mul_ne_zero (NeZero.ne L) (NeZero.ne (Nc i))⟩
    exact ZMod.val_intCast _
  have h2 : (fun i ↦ (((x i : ℤ) : ZMod (L * Nc i)).val : ℤ)) =
      fun i ↦ x i + L * (Nc i * -(x i / ((L * Nc i : ℕ) : ℤ))) := by
    funext i
    rw [h1, Int.emod_def]
    push_cast
    ring
  change W (fun i ↦ (((x i : ℤ) : ZMod (L * Nc i)).val : ℤ)) μ = W x μ
  rw [h2]
  exact congrFun (congrFun (hper fun i ↦ -(x i / ((L * Nc i : ℕ) : ℤ))) x) μ

/-- The coarse plaquettes near a coarse site. -/
def hood (V : Link4D Nc → G) (y : Site4D Nc) : ℝ := ∑ a : Fin 4 → Fin 4, ∑ i, ∑ k,
  ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2

omit [∀ i, NeZero (Nc i)] in
theorem hood_nonneg (V : Link4D Nc → G) (y : Site4D Nc) : 0 ≤ hood V y :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Wilson's action of the coarse field. -/
def coarse (V : Link4D Nc → G) : ℝ := 12 * (Fintype.card (Site4D Nc) : ℝ) - plaqSum χ V

theorem sum_hood_le (V : Link4D Nc → G) : ∑ y, hood V y ≤ 4096 * coarse V := by
  have h1 : ∀ (a : Fin 4 → Fin 4) (i k : Fin 4), ∑ y : Site4D Nc,
      ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2 ≤ coarse V := by
    intro a i k
    have h2 := Equiv.sum_comp (Equiv.addRight
      (fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)) : Site4D Nc)) fun y ↦ ‖face V i k y‖ ^ 2
    exact (le_of_eq h2).trans (mass_face_le_action V i k)
  have h3 : ∑ y, hood V y = ∑ a : Fin 4 → Fin 4, ∑ i, ∑ k, ∑ y : Site4D Nc,
      ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2 := by
    unfold hood
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
  rw [h3]
  calc ∑ a : Fin 4 → Fin 4, ∑ i, ∑ k, ∑ y : Site4D Nc,
      ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2 ≤
        ∑ _a : Fin 4 → Fin 4, ∑ _i : Fin 4, ∑ _k : Fin 4, coarse V :=
        sum_le_sum fun a _ ↦ sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ h1 a i k
    _ = 4096 * coarse V := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem coarse_nonneg (V : Link4D Nc → G) : 0 ≤ coarse V := by
  have h1 := sum_hood_le V
  have h2 : 0 ≤ ∑ y, hood V y := sum_nonneg fun y _ ↦ hood_nonneg V y
  linarith

/-- **A FINE FIELD OVER A COARSE ONE.** There is one number `c` such that every coarse field, on any
    torus, has for every side `L` a fine field whose products along the coarse links are the coarse
    field and whose plaquettes near a coarse site are within `c / L²` times the size of the coarse
    plaquettes near this site of the unit. -/
theorem exists_fine_field : ∃ c : ℝ, 1 ≤ c ∧ ∀ (L : ℕ) [NeZero L] (Nc : Fin 4 → ℕ)
    [∀ i, NeZero (Nc i)] (V : Link4D Nc → G), ∃ U : Link4D (fine L Nc) → G,
      (∀ (y : Site4D Nc) (ν : Fin 4), run (fld U y) (fun _ ↦ (L : ℤ)) ν L = quat (V (y, ν))) ∧
      ∀ (y : Site4D Nc) (v : Fin 4 → ℤ), (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k,
        defect (fld U y) v i k ≤ c * √(hood V y) / (L : ℝ) ^ 2 := by
  obtain ⟨C, hCm, f, hfill⟩ := exists_moving_fills
  refine ⟨gridConst C, one_le_gridConst C, fun L _ Nc _ V ↦ ?_⟩
  have hL : 0 < L := NeZero.pos L
  have hLz : (0 : ℤ) < L := by exact_mod_cast hL
  have hF := hfill L hL
  set F : Field4 → (Fin 4 → ℤ) → Finset (Fin 4) → Field4 :=
    fun b z S x μ ↦ f L (shiftField b z) S (x - z) μ with hFd
  set W := fillGrid F L (edges L V) with hW
  have hWu : UnitField W := unit_fillGrid hF (unit_edges V)
  have hper : ∀ w : Fin 4 → ℤ, shiftField W (fun i ↦ L * (Nc i * w i)) = W := by
    intro w
    rw [hW, hFd, shift_fillGrid (f L) hL (v := fun i ↦ L * (Nc i * w i))
      (fun i ↦ dvd_mul_right _ _), shift_edges hL]
  obtain ⟨U, hU⟩ := exists_field_of_periodic (Nc := Nc) hWu hper
  -- the field round a coarse site is the filled field moved
  have hfld : ∀ y : Site4D Nc, fld U y = shiftField W fun i ↦ L * ((y i).val : ℤ) - L := by
    intro y
    funext v μ
    have h1 := hU (fun i ↦ ((L * (y i).val : ℕ) : ℤ) + v i - L) μ
    have h2 : (fun i ↦ ((L * (y i).val : ℕ) : ℤ) + v i - L) =
        v + fun i ↦ (L : ℤ) * ((y i).val : ℤ) - L := by
      funext i
      change ((L * (y i).val : ℕ) : ℤ) + v i - L = v i + (L * ((y i).val : ℤ) - L)
      push_cast
      ring
    change u U μ (place y v) = W (v + fun i ↦ (L : ℤ) * ((y i).val : ℤ) - L) μ
    rw [← h2, ← h1]
    rfl
  refine ⟨U, fun y ν ↦ ?_, fun y v hv i k ↦ ?_⟩
  · have h1 : ∀ i, (L : ℤ) ∣ ((fun _ ↦ (L : ℤ)) + fun i ↦ (L : ℤ) * ((y i).val : ℤ) - L :
        Fin 4 → ℤ) i := fun i ↦ by
      change (L : ℤ) ∣ L + (L * ((y i).val : ℤ) - L)
      rw [add_sub_cancel]
      exact dvd_mul_right _ _
    rw [hfld, run_shiftField, hW, run_congr (L := L) (b' := edges L V)
      (fun x μ h ↦ fillGrid_edge h) (fun i _ ↦ h1 i), run_edges hL V h1]
    have h2 : (low L ((fun _ ↦ (L : ℤ)) + fun i ↦ (L : ℤ) * ((y i).val : ℤ) - L) :
        Site4D Nc) = y := by
      funext i
      change (((L + (L * ((y i).val : ℤ) - L)) / L : ℤ) : ZMod (Nc i)) = y i
      rw [add_sub_cancel, Int.mul_ediv_cancel_left _ hLz.ne', Int.cast_natCast,
        ZMod.natCast_zmod_val]
    rw [h2]
  · by_cases hik : i = k
    · have h0 : defect (fld U y) v i k = 0 := by
        rw [hik]
        change ‖fld U y v k * fld U y (next v k) k - fld U y v k * fld U y (next v k) k‖ = 0
        rw [sub_self, norm_zero]
      rw [h0]
      exact div_nonneg (mul_nonneg (zero_le_one.trans (one_le_gridConst C)) (Real.sqrt_nonneg _))
        (sq_nonneg _)
    have hbase : ∀ j, (L : ℤ) ∣ L * ((y j).val : ℤ) - L := fun j ↦
      dvd_sub (dvd_mul_right _ _) dvd_rfl
    set z : Fin 4 → ℤ := fun j ↦ corner L v j + (L * ((y j).val : ℤ) - L) with hzd
    have hz : ∀ j, (L : ℤ) ∣ z j := fun j ↦ dvd_add (corner_dvd L v j) (hbase j)
    have hp : PlaqIn z L univ (v + fun j ↦ (L : ℤ) * ((y j).val : ℤ) - L) i k := by
      have h1 : ∀ j, z j ≤ v j + (L * ((y j).val : ℤ) - L) ∧
          v j + (L * ((y j).val : ℤ) - L) < z j + L := fun j ↦ by
        have a1 := corner_le hL v j
        have a2 := lt_corner_add hL v j
        rw [hzd]
        constructor
        · change corner L v j + (L * ((y j).val : ℤ) - L) ≤ _
          linarith
        · change _ < corner L v j + (L * ((y j).val : ℤ) - L) + L
          linarith
      exact ⟨mem_univ _, mem_univ _, hik, ⟨fun j _ ↦ ⟨(h1 j).1, (h1 j).2.le⟩, fun j hj ↦
        absurd (mem_univ j) hj⟩, (h1 i).2, (h1 k).2⟩
    have hsq : ∀ z' i k, i ≠ k → FaceOf z L z' {i, k} →
        square (edges L V) L z' i k ≤ √(hood V y) := by
      intro z' i' k' _ hf
      rw [square_edges hL V (hf.dvd hz)]
      -- the coarse site of the face is near `y`
      have h1 : ∀ j, ∃ a : Fin 4, z' j = L * (((y j).val : ℤ) + ((a.val : ℤ) - 1)) := by
        intro j
        have b1 : 0 ≤ v j / L := Int.ediv_nonneg (hv j).1 hLz.le
        have b2 : v j / L < 3 := Int.ediv_lt_of_lt_mul hLz (hv j).2
        have b3 : z' j = z j ∨ z' j = z j + L := by
          by_cases hj : j ∈ ({i', k'} : Finset (Fin 4))
          · exact Or.inl ((hf j).1 hj)
          · exact (hf j).2 hj
        have b4 : z j = L * (v j / L) + (L * ((y j).val : ℤ) - L) := rfl
        rcases b3 with b3 | b3
        · refine ⟨⟨(v j / L).toNat, by omega⟩, ?_⟩
          have b5 : (((v j / L).toNat : ℕ) : ℤ) = v j / L := Int.toNat_of_nonneg b1
          change z' j = L * (((y j).val : ℤ) + ((((v j / L).toNat : ℕ) : ℤ) - 1))
          rw [b3, b4, b5]
          ring
        · refine ⟨⟨(v j / L).toNat + 1, by omega⟩, ?_⟩
          have b5 : (((v j / L).toNat : ℕ) : ℤ) = v j / L := Int.toNat_of_nonneg b1
          change z' j = L * (((y j).val : ℤ) + ((((v j / L).toNat + 1 : ℕ) : ℤ) - 1))
          rw [b3, b4, Nat.cast_add, Nat.cast_one, b5]
          ring
      choose a ha using h1
      have h2 : (low L z' : Site4D Nc) = y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)) := by
        funext j
        change ((z' j / L : ℤ) : ZMod (Nc j)) = y j + ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j))
        rw [ha j, Int.mul_ediv_cancel_left _ hLz.ne', Int.cast_add, Int.cast_natCast,
          ZMod.natCast_zmod_val]
      rw [h2]
      refine Real.le_sqrt_of_sq_le ?_
      unfold hood
      refine le_trans ?_ (single_le_sum (f := fun a : Fin 4 → Fin 4 ↦ ∑ i, ∑ k,
        ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ a))
      refine le_trans ?_ (single_le_sum (f := fun i ↦ ∑ k,
        ‖face V i k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ k'))
      exact single_le_sum (f := fun k ↦
        ‖face V k' k (y + fun j ↦ ((((a j).val : ℤ) - 1 : ℤ) : ZMod (Nc j)))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ i')
    rw [hfld, defect_shiftField, mul_div_assoc]
    exact defect_fillGrid_le hCm hF (unit_edges V) hL hz (Real.sqrt_nonneg _) hsq hp

end

noncomputable section

open Finset
open scoped Quaternion
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TheWilsonActionAroundALinkWithSmallStapleRadius4D (unitStep)
open Aperanton.AClassDistanceLowerBoundForTheWilsonCovariantDirichletForm4D
open Aperanton.FillingOfACubeByAFieldOfUnitQuaternions4D
  (next up up_self up_ne up_zero up_update UnitField defect defect_nonneg run run_zero norm_run
    carried norm_carried)
open Aperanton.GradedMeshOfAFieldOfUnitQuaternions4D (Field4 norm_rect_le_sum shiftField up_apply)
open Aperanton.ACoarseFieldIsFilledOnTheWholeGrid4D (run_shiftField)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D

local notation "G" => SU2Group
local notation "wt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.wt
local notation "tilt" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.tilt
local notation "sweep" => Aperanton.LeastFieldOfAFramedStepOfAnySide4D.sweep

/-! ## Section 3. A comb and the comb one coarse link on -/

section Comb

variable {b : Field4}

/-- A gauge carried along an axis, against the same gauge of the field moved by `m` links in the
    direction `ν`. -/
theorem norm_carried_carry_le (hb : UnitField b) {g g' : (Fin 4 → ℤ) → ℍ} (hg : ∀ x, ‖g x‖ = 1)
    {k ν : Fin 4} {m : ℕ} {c : ℤ} {x : Fin 4 → ℤ} (hx : c ≤ x k) {τ : ℍ} {ε₀ ε₁ : ℝ}
    (h0 : ‖g (Function.update x k c) * run b (Function.update x k c) ν m -
      τ * g' (Function.update x k c)‖ ≤ ε₀)
    (h1 : ∑ t ∈ range m, ∑ s ∈ range (x k - c).toNat,
      defect b (up (up (Function.update x k c) ν t) k s) k ν ≤ ε₁) :
    ‖carried b g k c x * run b x ν m -
      τ * carried (shiftField b (Pi.single ν (m : ℤ))) g' k c x‖ ≤ ε₀ + ε₁ := by
  have h2 := norm_rect_le_sum hb (Function.update x k c) ν k (x k - c).toNat m
  rw [up_update hx] at h2
  have e0 : ∀ y n, run (shiftField b (Pi.single ν (m : ℤ))) y k n = run b (up y ν m) k n :=
    fun y n ↦ run_shiftField b _ y k n
  rw [carried, carried, e0]
  set y := Function.update x k c with hy
  set n := (x k - c).toNat with hn
  have e : g y * run b y k n * run b x ν m - τ * (g' y * run b (up y ν m) k n) =
      g y * (run b y k n * run b x ν m - run b y ν m * run b (up y ν m) k n) +
        (g y * run b y ν m - τ * g' y) * run b (up y ν m) k n := by
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hg, one_mul, norm_mul, norm_run hb, mul_one]
  linarith

/-- **THE COMB ONE COARSE LINK ON.** What carries the comb from the lowest corner of a cube to a
    site and on by `L` links is what goes first `L` links from the corner and then along the comb of
    the field moved, up to the plaquettes swept. -/
theorem norm_comb_carry_le (hb : UnitField b) {L : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ v : Fin 4 → ℤ, (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k, defect b v i k ≤ σ) (ν : Fin 4)
    {x : Fin 4 → ℤ} (hx : ∀ i, 0 ≤ x i ∧ x i < 2 * L) :
    ‖comb b (fun _ ↦ 0) x * run b x ν L - run b (fun _ ↦ 0) ν L *
      comb (shiftField b (Pi.single ν (L : ℤ))) (fun _ ↦ 0) x‖ ≤ 8 * ((L : ℝ) ^ 2 * σ) := by
  -- the plaquettes of one rectangle
  have rect : ∀ (w : Fin 4 → ℤ) (k : Fin 4), (∀ i, 0 ≤ w i ∧ w i < 2 * L) →
      ∑ t ∈ range L, ∑ s ∈ range (w k - 0).toNat,
        defect b (up (up (Function.update w k 0) ν t) k s) k ν ≤ 2 * ((L : ℝ) ^ 2 * σ) := by
    intro w k hw
    have h1 : ∀ t ∈ range L, ∀ s ∈ range (w k - 0).toNat,
        defect b (up (up (Function.update w k 0) ν t) k s) k ν ≤ σ := by
      intro t ht s hs
      refine hσ _ (fun i ↦ ?_) k ν
      have ht' := mem_range.mp ht
      have hs' := mem_range.mp hs
      have hwk := hw k
      have hwi := hw i
      rw [up_apply, up_apply]
      by_cases hi : i = k
      · rw [ite_eq_left hi, hi, Function.update_self]
        split_ifs <;> omega
      · rw [ite_eq_right hi, Function.update_of_ne hi]
        split_ifs <;> omega
    have h2 : (((w k - 0).toNat : ℕ) : ℝ) ≤ 2 * L := by
      have h3 : (w k - 0).toNat ≤ 2 * L := by
        have := hw k
        omega
      exact_mod_cast h3
    calc ∑ t ∈ range L, ∑ s ∈ range (w k - 0).toNat,
          defect b (up (up (Function.update w k 0) ν t) k s) k ν ≤
          ∑ _t ∈ range L, ∑ _s ∈ range (w k - 0).toNat, σ :=
          sum_le_sum fun t ht ↦ sum_le_sum fun s hs ↦ h1 t ht s hs
      _ = L * (((w k - 0).toNat : ℕ) * σ) := by
          rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ L * (2 * L * σ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hσ0)
          (Nat.cast_nonneg _)
      _ = 2 * ((L : ℝ) ^ 2 * σ) := by ring
  have upd : ∀ (w : Fin 4 → ℤ) (k : Fin 4), (∀ i, 0 ≤ w i ∧ w i < 2 * L) →
      ∀ i, 0 ≤ Function.update w k 0 i ∧ Function.update w k 0 i < 2 * L := by
    intro w k hw i
    by_cases hi : i = k
    · have := hw k
      rw [hi, Function.update_self]
      omega
    · rw [Function.update_of_ne hi]
      exact hw i
  set b' := shiftField b (Pi.single ν (L : ℤ)) with hb'
  have n0 : ∀ x : Fin 4 → ℤ, ‖(fun _ ↦ 1 : (Fin 4 → ℤ) → ℍ) x‖ = 1 := fun _ ↦ norm_one
  have n1 := norm_carried hb n0 0 0
  have n2 := norm_carried hb n1 1 0
  have n3 := norm_carried hb n2 2 0
  set x3 := Function.update x 3 0 with hx3
  set x2 := Function.update x3 2 0 with hx2
  set x1 := Function.update x2 1 0 with hx1
  have q3 := upd x 3 hx
  have q2 := upd x3 2 q3
  have q1 := upd x2 1 q2
  have hzero : Function.update x1 0 0 = fun _ ↦ 0 := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
      (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    rcases hi with rfl | rfl | rfl | rfl
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by decide), hx1, Function.update_self]
    · rw [Function.update_of_ne (by decide), hx1, Function.update_of_ne (by decide), hx2,
        Function.update_self]
    · rw [Function.update_of_ne (by decide), hx1, Function.update_of_ne (by decide), hx2,
        Function.update_of_ne (by decide), hx3, Function.update_self]
  have s0 : ‖(1 : ℍ) * run b (Function.update x1 0 0) ν L -
      run b (fun _ ↦ 0) ν L * (1 : ℍ)‖ ≤ 0 := by
    rw [hzero, one_mul, mul_one, sub_self, norm_zero]
  have s1 := norm_carried_carry_le hb (g := fun _ ↦ 1) (g' := fun _ ↦ 1) n0 (q1 0).1 s0
    (rect x1 0 q1)
  have s2 := norm_carried_carry_le hb (g' := carried b' (fun _ ↦ 1) 0 0) n1 (q2 1).1 s1
    (rect x2 1 q2)
  have s3 := norm_carried_carry_le hb (g' := carried b' (carried b' (fun _ ↦ 1) 0 0) 1 0) n2
    (q3 2).1 s2 (rect x3 2 q3)
  have s4 := norm_carried_carry_le hb
    (g' := carried b' (carried b' (carried b' (fun _ ↦ 1) 0 0) 1 0) 2 0) n3 (hx 3).1 s3
    (rect x 3 hx)
  refine s4.trans (le_of_eq ?_)
  ring

/-- The comb carries the links of the cube to the unit up to the plaquettes swept. -/
theorem off_comb_zero_le (hb : UnitField b) {L : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : ∀ v : Fin 4 → ℤ, (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k, defect b v i k ≤ σ)
    {x : Fin 4 → ℤ} (hx : ∀ i, 0 ≤ x i ∧ x i < 2 * L) (μ : Fin 4) :
    off b (comb b fun _ ↦ 0) x μ ≤ 6 * L * σ := by
  have line : ∀ (w : Fin 4 → ℤ) (k : Fin 4), (∀ i, 0 ≤ w i ∧ w i < 2 * L) →
      swept b k 0 w μ ≤ 2 * L * σ := by
    intro w k hw
    have h2 : (((w k - 0).toNat : ℕ) : ℝ) ≤ 2 * L := by
      have h3 : (w k - 0).toNat ≤ 2 * L := by
        have := hw k
        omega
      exact_mod_cast h3
    calc swept b k 0 w μ ≤ ∑ _s ∈ range (w k - 0).toNat, σ := by
          refine sum_le_sum fun s hs ↦ hσ _ (fun i ↦ ?_) k μ
          have hs' := mem_range.mp hs
          have hwk := hw k
          have hwi := hw i
          rw [up_apply]
          by_cases hi : i = k
          · rw [ite_eq_left hi, hi, Function.update_self]
            omega
          · rw [ite_eq_right hi, Function.update_of_ne hi]
            omega
      _ = ((w k - 0).toNat : ℕ) * σ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 2 * L * σ := mul_le_mul_of_nonneg_right h2 hσ0
  have upd : ∀ (w : Fin 4 → ℤ) (k : Fin 4), (∀ i, 0 ≤ w i ∧ w i < 2 * L) →
      ∀ i, 0 ≤ Function.update w k 0 i ∧ Function.update w k 0 i < 2 * L := by
    intro w k hw i
    by_cases hi : i = k
    · have := hw k
      rw [hi, Function.update_self]
      omega
    · rw [Function.update_of_ne hi]
      exact hw i
  have h1 := off_comb_le hb (c := fun _ ↦ 0) (x := x) (fun i ↦ (hx i).1) μ
  have h2 := line x 3 hx
  have h3 := line _ 2 (upd x 3 hx)
  have h4 := line _ 1 (upd _ 2 (upd x 3 hx))
  refine h1.trans ?_
  linarith

end Comb

/-! ## Section 4. The value of the functional at the filled field -/

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

omit [∀ (i : Fin 4), NeZero (Nc i)] in
/-- A function of the size of a frame and of small energy is a unit multiple of the frame up to a
    function whose square norm is at most `13 L² √e`. -/
theorem exists_unit_near {U : Ω} {y : Site4D Nc} {φ : Bx (2 * L) → ℍ} (h : Tame U y φ)
    {ω : Bx (2 * L) → ℍ} (hω : sz ω = 16 * (L : ℝ) ^ 4) {e : ℝ} (he0 : 0 ≤ e)
    (he : en (boxNet (2 * L)) (quats U y) ω ≤ (L : ℝ) ^ 2 * e) (he1 : e ≤ 1 / 100000) :
    ∃ c : ℍ, ‖c‖ = 1 ∧ √(sz fun z ↦ ω z - φ z * c) ≤ 13 * (L : ℝ) ^ 2 * √e := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have : Nonempty (Bx (2 * L)) :=
    ⟨fun _ ↦ ⟨0, Nat.mul_pos two_pos (NeZero.pos L)⟩⟩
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
  rw [hω, h.size] at h2
  -- the size of the constant on the right
  have h5 : 1 - 9 * e ≤ ‖β‖ ^ 2 := by
    have h6 : 16 * (L : ℝ) ^ 4 * (1 - 9 * e) ≤ 16 * (L : ℝ) ^ 4 * ‖β‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_left h6 (by positivity)
  have h7 : ‖β‖ ^ 2 ≤ 1 := by
    have h8 : 16 * (L : ℝ) ^ 4 * ‖β‖ ^ 2 ≤ 16 * (L : ℝ) ^ 4 * 1 := by
      have := sz_nonneg ξ
      linarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hβ1 : ‖β‖ ≤ 1 := le_of_sq_le_sq (by rw [one_pow]; exact h7) zero_le_one
  have hβ0 : 0 < ‖β‖ := by
    by_contra h9
    have h10 : ‖β‖ = 0 := le_antisymm (not_lt.mp h9) (norm_nonneg _)
    rw [h10] at h5
    linarith
  have h11 : 1 - 9 * e ≤ ‖β‖ := by
    refine h5.trans ?_
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hβ1
  set c : ℍ := ‖β‖⁻¹ • β with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hβ0.ne']
  have hβc : ‖β - c‖ = 1 - ‖β‖ := by
    have e1 : β - c = (1 - ‖β‖⁻¹) • β := by rw [hc, sub_smul, one_smul]
    have e2 : 1 ≤ ‖β‖⁻¹ := (one_le_inv₀ hβ0).mpr hβ1
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, sub_mul,
      inv_mul_cancel₀ hβ0.ne', one_mul]
  refine ⟨c, hc1, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  have e3 : (fun z ↦ ω z - φ z * c) = (fun z ↦ φ z * (β - c)) + ξ := by
    funext z
    have e4 : ω z = φ z * β + ξ z := congrFun hβ z
    change ω z - φ z * c = φ z * (β - c) + ξ z
    rw [e4, mul_sub]
    abel
  rw [e3, sz_split hξ, h.size, hβc, mul_pow, Real.sq_sqrt he0]
  have h12 : (1 - ‖β‖) ^ 2 ≤ 1 / 1000 * e := by
    have h13 : 1 - ‖β‖ ≤ 9 * e := by linarith
    have h14 : 0 ≤ 1 - ‖β‖ := by linarith
    calc (1 - ‖β‖) ^ 2 ≤ (9 * e) ^ 2 := pow_le_pow_left₀ h14 h13 2
      _ = 81 * (e * e) := by ring
      _ ≤ 81 * (1 / 100000 * e) := by gcongr
      _ ≤ 1 / 1000 * e := by linarith
  have h15 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ 16 * (L : ℝ) ^ 4)
  have h16 : 0 ≤ (L : ℝ) ^ 4 * e := by positivity
  linarith

/-- The noise is at most twice the square of the distance to the mean. -/
theorem noise_le_sq {v : ℍ} (hv : ‖v‖ = 1) (M : ℍ) : noise M v ≤ 2 * ‖M - v‖ ^ 2 := by
  have h1 := noise_le (by rw [hv]; norm_num : (1 : ℝ) / 2 ≤ ‖v‖) M v
  have h2 : noise v v = 0 := by
    rw [noise, real_inner_self_eq_norm_sq, hv]
    norm_num
  have h3 : LeastFieldOfAFramedStepOfAnySide4D.tilt v v = 0 := by
    rw [LeastFieldOfAFramedStepOfAnySide4D.tilt, hv, inv_one, one_smul, sub_self]
  rw [h2, h3, inner_zero_left] at h1
  linarith

/-- **THE FILLED FIELD AT ONE COARSE LINK.** A field over the coarse field whose plaquettes near two
    coarse neighbours are within `σ` of the unit has frames in which its average on their link is
    near the coarse link. -/
theorem noise_at_filled {k : ℕ} (hk : L = 2 ^ k) {U : Ω} (hU : Calm U)
    {V : Link4D Nc → G}
    (hrun : ∀ (y : Site4D Nc) (ν : Fin 4), run (fld U y) (fun _ ↦ (L : ℤ)) ν L = quat (V (y, ν)))
    {h : Site4D Nc → ℝ} (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1 / 100000)
    (hdef : ∀ (y : Site4D Nc) (v : Fin 4 → ℤ), (∀ i, 0 ≤ v i ∧ v i < 3 * L) → ∀ i k,
      defect (fld U y) v i k ≤ h y / (L : ℝ) ^ 2) :
    ∃ φ : Site4D Nc → Bx (2 * L) → ℍ, Framed U φ ∧ ∀ y ν,
      ‖avg U φ y ν - quat (V (y, ν))‖ ≤ 2512 * (h y + h (y + unitStep ν)) := by
  have hL : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL' : (0 : ℝ) < L := by linarith
  have : Nonempty (Bx (2 * L)) := ⟨fun _ ↦ ⟨0, Nat.mul_pos two_pos hL⟩⟩
  have hb := fun y ↦ unit_fld U y
  have hpt : ∀ (z : Bx (2 * L)) (i : Fin 4), 0 ≤ pt z i ∧ pt z i < 2 * L := by
    intro z i
    have := (z i).isLt
    change 0 ≤ ((z i).val : ℤ) ∧ ((z i).val : ℤ) < 2 * L
    omega
  have hctr : ∀ i : Fin 4, 0 ≤ (fun _ ↦ (L : ℤ) : Fin 4 → ℤ) i ∧
      (fun _ ↦ (L : ℤ) : Fin 4 → ℤ) i < 2 * L := by
    intro i
    change 0 ≤ (L : ℤ) ∧ (L : ℤ) < 2 * L
    omega
  have hσ0 : ∀ y, 0 ≤ h y / (L : ℝ) ^ 2 := fun y ↦ div_nonneg (h0 y) (sq_nonneg _)
  -- the reference functions
  set κ : Site4D Nc → ℍ := fun y ↦ comb (fld U y) (fun _ ↦ 0) (fun _ ↦ (L : ℤ)) with hκ
  set r : Site4D Nc → Bx (2 * L) → ℍ := fun y z ↦
    star (comb (fld U y) (fun _ ↦ 0) (pt z)) * κ y with hr
  have hκ1 : ∀ y, ‖κ y‖ = 1 := fun y ↦ norm_comb (hb y) _ _
  have hr1 : ∀ y z, ‖r y z‖ = 1 := fun y z ↦ by
    change ‖star (comb (fld U y) (fun _ ↦ 0) (pt z)) * κ y‖ = 1
    rw [norm_mul, norm_star, norm_comb (hb y), hκ1, one_mul]
  have hrs : ∀ y, sz (r y) = 16 * (L : ℝ) ^ 4 := by
    intro y
    have e : sz (r y) = ∑ _z : Bx (2 * L), (1 : ℝ) :=
      sum_congr rfl fun z _ ↦ by rw [hr1, one_pow]
    rw [e, sum_const, card_univ, nsmul_eq_mul, mul_one, card_box]
    push_cast
    ring
  have hre : ∀ y, en (boxNet (2 * L)) (quats U y) (r y) ≤ (L : ℝ) ^ 2 * (2304 * h y ^ 2) := by
    intro y
    have e1 : en (boxNet (2 * L)) (quats U y) (r y) = en (boxNet (2 * L)) (quats U y)
        fun z ↦ star (comb (fld U y) (fun _ ↦ 0) (pt z)) := by
      change en (boxNet (2 * L)) (quats U y)
        (fun z ↦ star (comb (fld U y) (fun _ ↦ 0) (pt z)) * κ y) = _
      rw [en_mulR, hκ1, one_pow, one_mul]
    have e2 := en_star_le (m := 2 * L) (b := fld U y) (norm_comb (hb y) fun _ ↦ 0)
    have e3 : ∑ z : Bx (2 * L), ∑ i, off (fld U y) (comb (fld U y) fun _ ↦ 0) (pt z) i ^ 2 ≤
        ∑ _z : Bx (2 * L), ∑ _i : Fin 4, (6 * L * (h y / (L : ℝ) ^ 2)) ^ 2 :=
      sum_le_sum fun z _ ↦ sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (off_comb_zero_le (hb y) (hσ0 y) (hdef y) (hpt z) i) 2
    rw [e1]
    refine e2.trans (e3.trans (le_of_eq ?_))
    rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      card_box]
    have e4 : (L : ℝ) ^ 4 * (L * (1 / (L : ℝ) ^ 2)) ^ 2 = (L : ℝ) ^ 2 := by
      rw [mul_one_div, sq (L : ℝ), div_mul_cancel_left₀ hL'.ne', inv_pow, ← div_eq_mul_inv,
        div_eq_iff (by positivity)]
      ring
    push_cast
    calc (2 * (L : ℝ)) ^ 4 * (4 * (6 * L * (h y / (L : ℝ) ^ 2)) ^ 2) =
          2304 * h y ^ 2 * ((L : ℝ) ^ 4 * (L * (1 / (L : ℝ) ^ 2)) ^ 2) := by ring
      _ = (L : ℝ) ^ 2 * (2304 * h y ^ 2) := by
          rw [e4]
          ring
  -- the frames next to the reference functions
  have hsmall : ∀ y, 2304 * h y ^ 2 ≤ 1 / 100000 := by
    intro y
    have := mul_le_mul (h1 y) (h1 y) (h0 y) (by norm_num)
    rw [sq]
    linarith
  have hsqrt : ∀ y, √(2304 * h y ^ 2) = 48 * h y := by
    intro y
    rw [show 2304 * h y ^ 2 = (48 * h y) ^ 2 by ring, Real.sqrt_sq (by linarith [h0 y])]
  have key : ∀ y, ∃ χ : Bx (2 * L) → ℍ, IsLow (boxNet (2 * L)) (quats U y) χ ∧
      √(sz fun z ↦ r y z - χ z) ≤ 13 * (L : ℝ) ^ 2 * (48 * h y) := by
    intro y
    obtain ⟨φ, hφ⟩ := exists_isLow (boxNet (2 * L)) (quats U y)
    obtain ⟨c, hc1, hc2⟩ := exists_unit_near (tame_of_low hk hU hφ) (hrs y)
      (by have := h0 y; positivity) (hre y) (hsmall y)
    rw [hsqrt] at hc2
    exact ⟨fun z ↦ φ z * c, hφ.mulR hc1, hc2⟩
  choose φ hφ1 hφ2 using key
  refine ⟨φ, hφ1, fun y ν ↦ ?_⟩
  set y' := y + unitStep ν with hy'
  set T := line U y ν with hT
  set v := quat (V (y, ν)) with hv
  -- the average of the reference functions
  have hfld : fld U y' = shiftField (fld U y) (Pi.single ν (L : ℤ)) := by
    funext x μ
    exact fld_step U y ν x μ
  have hcar : ∀ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i ∧ x i < 2 * L) →
      ‖comb (fld U y) (fun _ ↦ 0) x * run (fld U y) x ν L -
        run (fld U y) (fun _ ↦ 0) ν L * comb (fld U y') (fun _ ↦ 0) x‖ ≤ 8 * h y := by
    intro x hx
    rw [hfld]
    refine (norm_comb_carry_le (hb y) (hσ0 y) (hdef y) ν hx).trans (le_of_eq ?_)
    rw [← mul_div_assoc ((L : ℝ) ^ 2), mul_div_cancel_left₀ _ (pow_ne_zero 2 hL'.ne')]
  have hz : ∀ z, ‖star (r y z) * (T z * r y' z) - v‖ ≤ 16 * h y := by
    intro z
    set A := comb (fld U y) (fun _ ↦ 0) (pt z) with hA
    set A' := comb (fld U y') (fun _ ↦ 0) (pt z) with hA'
    set τ := run (fld U y) (fun _ ↦ 0) ν L with hτ
    have c1 : ‖A * T z - τ * A'‖ ≤ 8 * h y := hcar (pt z) (hpt z)
    have c2 : ‖κ y * v - τ * κ y'‖ ≤ 8 * h y := by
      have := hcar (fun _ ↦ (L : ℤ)) hctr
      rw [hrun] at this
      exact this
    have k1 : star (κ y) * κ y = 1 := star_mul_self_one (hκ1 y)
    have a1 : A' * star A' = 1 := mul_star_self_one (norm_comb (hb y') _ _)
    have e : star (r y z) * (T z * r y' z) - v =
        star (κ y) * (A * T z - τ * A') * star A' * κ y' - star (κ y) * (κ y * v - τ * κ y') := by
      change star (star A * κ y) * (T z * (star A' * κ y')) - v = _
      rw [star_mul, star_star]
      calc star (κ y) * A * (T z * (star A' * κ y')) - v =
            star (κ y) * A * T z * star A' * κ y' - 1 * v := by
            rw [one_mul]
            noncomm_ring
        _ = star (κ y) * A * T z * star A' * κ y' - star (κ y) * τ * 1 * κ y' +
              star (κ y) * τ * κ y' - star (κ y) * κ y * v := by
            rw [k1, mul_one]
            abel
        _ = star (κ y) * A * T z * star A' * κ y' - star (κ y) * τ * (A' * star A') * κ y' +
              star (κ y) * τ * κ y' - star (κ y) * κ y * v := by rw [a1]
        _ = _ := by noncomm_ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have n1 : ‖star (κ y) * (A * T z - τ * A') * star A' * κ y'‖ = ‖A * T z - τ * A'‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hκ1, hκ1, hA', norm_comb (hb y'),
        one_mul, mul_one, mul_one]
    have n2 : ‖star (κ y) * (κ y * v - τ * κ y')‖ = ‖κ y * v - τ * κ y'‖ := by
      rw [norm_mul, norm_star, hκ1, one_mul]
    rw [n1, n2]
    linarith
  have hmean : ‖wip (wt L) (r y) (fun z ↦ T z * r y' z) - v‖ ≤ 16 * h y := by
    have e : wip (wt L) (r y) (fun z ↦ T z * r y' z) - v =
        ∑ z, wt L z • (star (r y z) * (T z * r y' z) - v) := by
      simp only [smul_sub]
      rw [sum_sub_distrib, ← sum_smul, sum_wt hL, one_smul]
      rfl
    rw [e]
    calc ‖∑ z, wt L z • (star (r y z) * (T z * r y' z) - v)‖ ≤ ∑ z, wt L z * (16 * h y) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun z _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (wt_nonneg z)]
          exact mul_le_mul_of_nonneg_left (hz z) (wt_nonneg z)
      _ = 16 * h y := by rw [← sum_mul, sum_wt hL, one_mul]
  -- the change from the reference functions to the frames
  have hdiff : ‖wip (wt L) (r y) (fun z ↦ T z * r y' z) - avg U φ y ν‖ ≤
      2496 * (h y + h y') := by
    have e : wip (wt L) (r y) (fun z ↦ T z * r y' z) - avg U φ y ν =
        wip (wt L) (fun z ↦ r y z - φ y z) (fun z ↦ T z * r y' z) +
          wip (wt L) (φ y) fun z ↦ T z * (r y' z - φ y' z) := by
      change wip (wt L) (r y) (fun z ↦ T z * r y' z) -
        wip (wt L) (φ y) (fun z ↦ T z * φ y' z) = _
      simp only [wip, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun z _ ↦ ?_
      simp only [← smul_sub, ← smul_add, star_sub]
      congr 1
      noncomm_ring
    have s1 : √(sz fun z ↦ T z * r y' z) ≤ 4 * (L : ℝ) ^ 2 := by
      rw [hT, sz_line, hrs, show 16 * (L : ℝ) ^ 4 = (4 * (L : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have s2 : √(sz (φ y)) ≤ 4 * (L : ℝ) ^ 2 := (tame_of_low hk hU (hφ1 y)).sqrt_size.le
    have s3 : √(sz fun z ↦ T z * (r y' z - φ y' z)) ≤ 13 * (L : ℝ) ^ 2 * (48 * h y') := by
      rw [hT, sz_line U y ν fun z ↦ r y' z - φ y' z]
      exact hφ2 y'
    have p4 : 1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4 = 1 := one_div_mul_cancel (by positivity)
    have hy0 := h0 y
    have hy0' := h0 y'
    have t1 := norm_wip_le_of (L := L) (by positivity) (hφ2 y) s1
    have t2 := norm_wip_le_of (L := L) (by positivity) s2 s3
    have t3 : 1 / (L : ℝ) ^ 4 * (13 * (L : ℝ) ^ 2 * (48 * h y) * (4 * (L : ℝ) ^ 2)) =
        2496 * h y := by
      calc _ = 2496 * h y * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by ring
        _ = _ := by rw [p4, mul_one]
    have t4 : 1 / (L : ℝ) ^ 4 * (4 * (L : ℝ) ^ 2 * (13 * (L : ℝ) ^ 2 * (48 * h y'))) =
        2496 * h y' := by
      calc _ = 2496 * h y' * (1 / (L : ℝ) ^ 4 * (L : ℝ) ^ 4) := by ring
        _ = _ := by rw [p4, mul_one]
    rw [t3] at t1
    rw [t4] at t2
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hfin : avg U φ y ν - v = (wip (wt L) (r y) (fun z ↦ T z * r y' z) - v) -
      (wip (wt L) (r y) (fun z ↦ T z * r y' z) - avg U φ y ν) := by abel
  rw [hfin]
  refine (norm_sub_le _ _).trans ?_
  have := h0 y'
  linarith

end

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
  (next up UnitField defect defect_nonneg run)
open Aperanton.LowestCovariantModesOfACube4D
open Aperanton.LeastFieldOfAFramedStepOfAnySide4D
open Aperanton.Klitys (plaqSum)

local notation "G" => SU2Group
local notation "χ" => charPlaq G su2FundRep

variable {L : ℕ} {Nc : Fin 4 → ℕ} [∀ i, NeZero (Nc i)] [NeZero L]
local notation "Λ" => Site4D (fine L Nc)
local notation "Ω" => (Link4D (fine L Nc) → G)

/-! ## Section 5. The least value against the coarse plaquettes -/

/-- Every site of the fine torus lies in one of the cells above the coarse sites. -/
theorem sum_le_sum_cells {F : Λ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    ∑ x, F x ≤ ∑ y : Site4D Nc, ∑ w : Fin 4 → Fin L, F (place y fun i ↦ ((w i).val : ℤ) + L) := by
  have hL : 0 < L := NeZero.pos L
  set Ψ : Site4D Nc × (Fin 4 → Fin L) → Λ := fun p ↦ place p.1 fun i ↦ ((p.2 i).val : ℤ) + L
    with hΨ
  set s : Λ → Site4D Nc × (Fin 4 → Fin L) := fun x ↦
    (fun i ↦ (((x i).val / L : ℕ) : ZMod (Nc i)), fun i ↦ ⟨(x i).val % L, Nat.mod_lt _ hL⟩) with hs
  have h1 : ∀ x, Ψ (s x) = x := by
    intro x
    funext i
    have : NeZero (L * Nc i) := ⟨mul_ne_zero hL.ne' (NeZero.ne (Nc i))⟩
    have h2 : (x i).val / L < Nc i := Nat.div_lt_of_lt_mul (ZMod.val_lt (x i))
    change ((((L * (((x i).val / L : ℕ) : ZMod (Nc i)).val : ℕ) : ℤ) +
      ((((x i).val % L : ℕ) : ℤ) + L) - L : ℤ) : ZMod (L * Nc i)) = x i
    rw [ZMod.val_natCast_of_lt h2]
    have h3 : ((L * ((x i).val / L) : ℕ) : ℤ) + ((((x i).val % L : ℕ) : ℤ) + L) - L =
        ((x i).val : ℤ) := by
      rw [← add_assoc, add_sub_cancel_right]
      exact_mod_cast Nat.div_add_mod (x i).val L
    rw [h3, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective s := fun x x' h ↦ by rw [← h1 x, h, h1]
  calc ∑ x, F x = ∑ x, F (Ψ (s x)) := sum_congr rfl fun x _ ↦ by rw [h1]
    _ = ∑ p ∈ univ.image s, F (Ψ p) :=
        (sum_image (f := fun p ↦ F (Ψ p)) fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ ∑ p, F (Ψ p) := sum_le_univ_sum_of_nonneg fun p ↦ hF _
    _ = _ := Fintype.sum_prod_type fun p ↦ F (Ψ p)

/-- **THE LEAST VALUE IS OF THE SIZE OF THE COARSE ACTION.** There is a number `K` such that over
    every coarse field of small action, on any torus and for every side `L = 2 ^ k` of the step,
    some field with its frames has a value of the functional at most `K²` times the coarse
    action. -/
theorem exists_value_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ (k L : ℕ) [NeZero L] (Nc : Fin 4 → ℕ)
    [∀ i, NeZero (Nc i)] (V : Link4D Nc → G), L = 2 ^ k → K * √(coarse V) ≤ 1 →
      ∃ (U : Link4D (fine L Nc) → G) (φ : Site4D Nc → Bx (2 * L) → ℍ), Framed U φ ∧
        value V U φ ≤ K ^ 2 * coarse V := by
  obtain ⟨c, hc1, hc⟩ := exists_fine_field
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  refine ⟨1000000000 * c, by linarith, fun k L _ Nc _ V hk hE ↦ ?_⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  obtain ⟨U, hrun, hdef⟩ := hc L Nc V
  set E : ℝ := coarse V with hEd
  have hE0 : 0 ≤ E := coarse_nonneg V
  have hcE : c ^ 2 * E ≤ 1 / 1000000000000000000 := by
    have h1 : c * √E ≤ 1 / 1000000000 := by linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg hc0 (Real.sqrt_nonneg E)) h1 2
    rw [mul_pow, Real.sq_sqrt hE0] at h2
    refine h2.trans (le_of_eq ?_)
    norm_num
  have hhood := sum_hood_le V
  have hh0 : ∀ y, 0 ≤ hood V y := hood_nonneg V
  -- the action of the filled field
  have hact : act U ≤ 24576 * (c ^ 2 * E) := by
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
      _ ≤ 6 * c ^ 2 * (4096 * E) := mul_le_mul_of_nonneg_left hhood (by positivity)
      _ = 24576 * (c ^ 2 * E) := by ring
  have hU : act U ≤ 1 / 10 ^ 13 := by
    refine hact.trans (le_trans ?_ (by norm_num : (1 : ℝ) / 10000000000000 ≤ 1 / 10 ^ 13))
    linarith
  -- the frames of the filled field
  have hh1 : ∀ y, hood V y ≤ 4096 * E := fun y ↦
    (single_le_sum (fun y _ ↦ hh0 y) (mem_univ y)).trans hhood
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  have hsq : ∀ y, (c * √(hood V y)) ^ 2 = c ^ 2 * hood V y := fun y ↦ by
    rw [mul_pow, Real.sq_sqrt (hh0 y)]
  have hs1 : ∀ y, c * √(hood V y) ≤ 1 / 100000 := by
    intro y
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [hsq]
    have := mul_le_mul_of_nonneg_left (hh1 y) hc2
    refine le_trans ?_ (by norm_num : (1 : ℝ) / 10000000000 ≤ (1 / 100000) ^ 2)
    linarith
  obtain ⟨φ, hφ, havg⟩ := noise_at_filled hk (calm_of_act hU) hrun (h := fun y ↦ c * √(hood V y))
    (fun y ↦ mul_nonneg hc0 (Real.sqrt_nonneg _)) hs1 hdef
  refine ⟨U, φ, hφ, ?_⟩
  have hnoise : ∀ y ν, noise (avg U φ y ν) (quat (V (y, ν))) ≤
      25240576 * (c ^ 2 * hood V y) + 25240576 * (c ^ 2 * hood V (y + unitStep ν)) := by
    intro y ν
    refine (noise_le_sq (quat_unit _) _).trans ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (havg y ν) 2
    have h2 := sq_nonneg (c * √(hood V y) - c * √(hood V (y + unitStep ν)))
    have h3 := hsq y
    have h4 := hsq (y + unitStep ν)
    have h5 : (2512 * (c * √(hood V y) + c * √(hood V (y + unitStep ν)))) ^ 2 =
        6310144 * (2 * (c * √(hood V y)) ^ 2 + 2 * (c * √(hood V (y + unitStep ν))) ^ 2 -
          (c * √(hood V y) - c * √(hood V (y + unitStep ν))) ^ 2) := by ring
    have h6 : (2512 * (c * √(hood V y) + c * √(hood V (y + unitStep ν)))) ^ 2 ≤
        6310144 * (2 * (c ^ 2 * hood V y) + 2 * (c ^ 2 * hood V (y + unitStep ν))) := by
      rw [h5, h3, h4]
      linarith
    linarith
  have hshift : ∀ ν : Fin 4, ∑ y : Site4D Nc, hood V (y + unitStep ν) = ∑ y, hood V y :=
    fun ν ↦ Equiv.sum_comp (Equiv.addRight (unitStep ν)) (hood V)
  have hnoises : ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) ≤ 830000000000 * (c ^ 2 * E) := by
    calc ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) ≤
          ∑ y : Site4D Nc, ∑ ν : Fin 4, (25240576 * (c ^ 2 * hood V y) +
            25240576 * (c ^ 2 * hood V (y + unitStep ν))) :=
          sum_le_sum fun y _ ↦ sum_le_sum fun ν _ ↦ hnoise y ν
      _ = ∑ ν : Fin 4, (25240576 * (c ^ 2 * ∑ y, hood V y) +
            25240576 * (c ^ 2 * ∑ y, hood V y)) := by
          rw [sum_comm]
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hshift]
      _ = 201924608 * (c ^ 2 * ∑ y, hood V y) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 201924608 * (c ^ 2 * (4096 * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhood hc2) (by norm_num)
      _ ≤ 830000000000 * (c ^ 2 * E) := by
          have : 0 ≤ c ^ 2 * E := mul_nonneg hc2 hE0
          linarith
  have hv : value V U φ = act U + ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) := rfl
  have h0 : 0 ≤ c ^ 2 * E := mul_nonneg hc2 hE0
  rw [hv]
  calc act U + ∑ y, ∑ ν, noise (avg U φ y ν) (quat (V (y, ν))) ≤
        24576 * (c ^ 2 * E) + 830000000000 * (c ^ 2 * E) := add_le_add hact hnoises
    _ ≤ 1000000000000000000 * (c ^ 2 * E) := by linarith
    _ = (1000000000 * c) ^ 2 * E := by ring

/-- **THE CLASSICAL FIELD OF A FRAMED STEP HAS SMALL FINEST PLAQUETTES.** There is a number `C` such
    that the following holds for every side `L = 2 ^ k` of the step, every torus of coarse sites and
    every coarse field `V` of SU(2). Let `E` be Wilson's action of `V` and `C √E ≤ 1`. Then a least
    field of the step over `V` exists, and every plaquette of every least field is at a distance at
    most `C (1 / L² + √E / L) √E` from the unit. The smallness of `E` does not read `L`. -/
theorem finest_plaquettes_of_the_classical_field : ∃ C : ℝ, 0 < C ∧ ∀ (k L : ℕ) [NeZero L]
    (Nc : Fin 4 → ℕ) [∀ i, NeZero (Nc i)] (V : Link4D Nc → G), L = 2 ^ k →
      C * √(coarse V) ≤ 1 →
        (∃ (U : Link4D (fine L Nc) → G) (φ : Site4D Nc → Bx (2 * L) → ℍ), IsLeast V U φ) ∧
        ∀ (U : Link4D (fine L Nc) → G) (φ : Site4D Nc → Bx (2 * L) → ℍ), IsLeast V U φ →
          ∀ (i j : Fin 4) (x : Site4D (fine L Nc)),
            ‖face U i j x‖ ≤ C * (1 / (L : ℝ) ^ 2 + √(coarse V) / L) * √(coarse V) := by
  obtain ⟨K, hK1, hK⟩ := exists_value_le
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hK0 : 0 ≤ K := hKpos.le
  refine ⟨1000000000000000000 * K ^ 2 + 1000000000 * K, by positivity,
    fun k L _ Nc _ V hk hE ↦ ⟨exists_isLeast V, fun U φ hU i j x ↦ ?_⟩⟩
  have hL' : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set e : ℝ := √(coarse V) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hKe : 0 ≤ K * e := mul_nonneg hK0 he0
  have hK2e : 0 ≤ K ^ 2 * e := by positivity
  have h1 : K * √(coarse V) ≤ 1 := by
    rw [← he]
    linarith
  obtain ⟨U', φ', hF', hv'⟩ := hK k L Nc V hk h1
  have h2 : value V U φ ≤ (K * e) ^ 2 := by
    refine ((hU.2 U' φ' hF').trans hv').trans (le_of_eq ?_)
    rw [mul_pow, he, Real.sq_sqrt (coarse_nonneg V)]
  have h3 : √(value V U φ) ≤ K * e := Real.sqrt_le_iff.mpr ⟨hKe, h2⟩
  have hs0 := Real.sqrt_nonneg (value V U φ)
  have h4 : 1000000000 * √(value V U φ) ≤ 1 := by linarith
  refine (face_of_least hk hU h4 i j x).trans ?_
  have h6 : 6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * √(value V U φ) ≤
      6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * (K * e) := by gcongr
  calc (6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * √(value V U φ)) * √(value V U φ) ≤
        (6000 / (L : ℝ) ^ 2 + 1000000000000000000 / L * (K * e)) * (K * e) :=
        mul_le_mul h6 h3 hs0 (by positivity)
    _ = 6000 * K * (1 / (L : ℝ) ^ 2 * e) + 1000000000000000000 * K ^ 2 * (e / L * e) := by ring
    _ ≤ (1000000000000000000 * K ^ 2 + 1000000000 * K) * (1 / (L : ℝ) ^ 2 * e) +
          (1000000000000000000 * K ^ 2 + 1000000000 * K) * (e / L * e) := by
        have t1 : 0 ≤ 1 / (L : ℝ) ^ 2 * e := by positivity
        have t2 : 0 ≤ e / L * e := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ t1) (mul_le_mul_of_nonneg_right ?_ t2)
        · have : 0 ≤ K ^ 2 := sq_nonneg K
          linarith
        · linarith
    _ = _ := by ring

/-- Wilson's action of a coarse field whose plaquettes are the unit off a finite set `S` and at most
    `t` away from it on `S`. -/
theorem coarse_le_of_clean (V : Link4D Nc → G) (S : Finset (Plane × Site4D Nc)) {t : ℝ}
    (ht : ∀ q ∈ S, ‖face V q.1.val.1 q.1.val.2 q.2‖ ≤ t)
    (h0 : ∀ q ∉ S, face V q.1.val.1 q.1.val.2 q.2 = 0) : coarse V ≤ (S.card : ℝ) * t ^ 2 := by
  have e : coarse V = ∑ q : Plane × Site4D Nc, ‖face V q.1.val.1 q.1.val.2 q.2‖ ^ 2 := by
    rw [coarse, ← sum_faces, Fintype.sum_prod_type]
    rfl
  have h1 : ∑ q ∈ S, ‖face V q.1.val.1 q.1.val.2 q.2‖ ^ 2 =
      ∑ q : Plane × Site4D Nc, ‖face V q.1.val.1 q.1.val.2 q.2‖ ^ 2 :=
    sum_subset (subset_univ S) fun q _ hq ↦ by
      rw [h0 q hq, norm_zero]
      norm_num
  rw [e, ← h1, ← nsmul_eq_mul]
  exact sum_le_card_nsmul S _ _ fun q hq ↦ pow_le_pow_left₀ (norm_nonneg _) (ht q hq) 2

/-- **OVER A CLEAN COARSE FIELD.** With the number `C` of the last theorem: let the plaquettes of
    the coarse field be at most `t` on a set of `n` plaquettes and the unit off it, `C √n t ≤ 1`.
    Then every plaquette of every least field over it is at a distance at most
    `C (1 / L² + √n t / L) √n t` from the unit, for every side `L = 2 ^ k` and every torus. -/
theorem finest_plaquettes_over_a_clean_field : ∃ C : ℝ, 0 < C ∧ ∀ (k L : ℕ) [NeZero L]
    (Nc : Fin 4 → ℕ) [∀ i, NeZero (Nc i)] (V : Link4D Nc → G) (S : Finset (Plane × Site4D Nc))
    (t : ℝ), L = 2 ^ k → 0 ≤ t → (∀ q ∈ S, ‖face V q.1.val.1 q.1.val.2 q.2‖ ≤ t) →
      (∀ q ∉ S, face V q.1.val.1 q.1.val.2 q.2 = 0) → C * (√(S.card : ℝ) * t) ≤ 1 →
        ∀ (U : Link4D (fine L Nc) → G) (φ : Site4D Nc → Bx (2 * L) → ℍ), IsLeast V U φ →
          ∀ (i j : Fin 4) (x : Site4D (fine L Nc)),
            ‖face U i j x‖ ≤
              C * (1 / (L : ℝ) ^ 2 + √(S.card : ℝ) * t / L) * (√(S.card : ℝ) * t) := by
  obtain ⟨C, hC, h⟩ := finest_plaquettes_of_the_classical_field
  refine ⟨C, hC, fun k L _ Nc _ V S t hk ht0 ht h0 hs U φ hU i j x ↦ ?_⟩
  have he : √(coarse V) ≤ √(S.card : ℝ) * t := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) ht0, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact coarse_le_of_clean V S ht h0
  have h1 : C * √(coarse V) ≤ 1 := (mul_le_mul_of_nonneg_left he hC.le).trans hs
  refine ((h k L Nc V hk h1).2 U φ hU i j x).trans ?_
  gcongr

end

end Aperanton.FinestPlaquettesOfTheClassicalFieldOfAFramedStep4D
