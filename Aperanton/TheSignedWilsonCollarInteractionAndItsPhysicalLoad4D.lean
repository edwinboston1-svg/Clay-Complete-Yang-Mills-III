/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.SignedPosteriorErrorsOnATwoLayerWilsonCollar4D

/-!
# Signed interaction and the scalar comparison for the physical Wilson collar

Equation (31b) is evaluated record by record on a single normalized Wilson law.
Both neighboring discrepancies use the same odd posterior. The signed
Schur complement gives the comparison (24) for arbitrary real trial weights,
including zero costs, the two end records and a clipped exterior. The test
is at finite period. All fields use the unscaled centered shell convention.
-/

namespace Aperanton.TheSignedWilsonCollarInteractionAndItsPhysicalLoad4D

open Aperanton.SignedPosteriorErrorsOnATwoLayerWilsonCollar4D
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
open Aperanton.UVCompositeOperatorLocalization4D

set_option autoImplicit false
noncomputable section

variable {M : ℕ} [NeZero M] {s r R m : ℕ}
local notation "Bond" => Link4D (cube4 M)

/-! ## The actual two neighbors seen on one record -/

def fromLeft (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  edge M β s R r (charge M β s R r)

def fromRight (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  edge M β s R r (charge M β s R (r+4))

def assembled (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  x • fromLeft M β s R r + y • fromRight M β s R r

theorem on_record (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    (z : ℕ → ℝ) (hs : evenSite s r) :
    edge M β s R r (row M β s R I z) =
    assembled M β s R r (atSite I z r) (atSite I z (r+4)) :=
  edge_row M β hi z hs

theorem edge_again (β : ℝ) (f : Obs M) :
    edge M β s R r (edge M β s R r f) = edge M β s R r f :=
  inc_twice β (by omega : r ≤ r+4) f

theorem edge_jump (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    edge M β s R r (jump M β R r) = jump M β R r := by
  have h : edge M β s R r (cubeMean M β r) = jump M β R r :=
    record_cube β hs hr hR le_rfl
  rw [← h, edge_again]

theorem edge_far_end (M : ℕ) [NeZero M] (β : ℝ) (s r : ℕ) (hR : 1 ≤ R) :
    edge M β s R r (cubeMean M β R) = 0 := by
  have hf : fixedBy (hidden M s R (r+4)) (cubeMean M β R) := by
    apply layer_fixed β hR
    intro e he hh
    rcases hh with h|h <;> have := h.2 <;> omega
  rw [edge, inc_apply, draw_fixes β (fewer_links (hidden_mono (by omega : r ≤ r+4)) hf),
    draw_fixes β hf, sub_self]

theorem contact_flux (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r ≤ R) :
    dot β (assembled M β s R r x y) (jump M β R r) =
      x * cost M β s R r - y * cost M β s R (r+4) := by
  have shift (f : Obs M) : dot β (edge M β s R r f) (jump M β R r) =
      dot β f (jump M β R r) :=
    (inc_swap β _ _).trans (congrArg (dot β f) (edge_jump M β hs (by omega) hR))
  rw [assembled, fromLeft, fromRight, left_add, left_scale, left_scale, shift, shift,
    jump, right_sub, right_sub, cost_diag M β hs (by omega)]
  by_cases h : r+4 ≤ R
  · rw [min_eq_left h, separated_charge M β hs hr (next_site hs) (by omega) (by omega),
      separated_charge M β (next_site hs) (by omega) hs hr (by omega),
      cost_diag M β (next_site hs) (by omega)]
    ring
  have hzero := terminal_zero M β s (show 1 ≤ r+4 by omega) (by omega : R ≤ r+4)
  have hz : dot β (charge M β s R r) (cubeMean M β R) = 0 := by
    have hf : fixedBy (hidden M s R R) (cubeMean M β R) := by
      apply layer_fixed β (by omega)
      intro e he hh
      rcases hh with hh|hh <;> have := hh.2 <;> omega
    rw [← draw_fixes β hf, ← swap_draw, end_charge β hs hr le_rfl, left_zero]
  rw [min_eq_right (by omega : R ≤ r+4), hz, hzero.1, hzero.2, left_zero, left_zero]
  ring

def fraction (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) :=
  dropSq M β (min (r+2) R) (min (r+4) R) / energy β (jump M β R r)

def oddError (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  edge M β s R r (cubeMean M β (min (r+2) R)) -
    fraction M β R r • jump M β R r

theorem odd_posterior (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    oddError M β s R r =
      draw β (pinned M s R 0) (cubeMean M β (min (r+2) R)) -
        cubeMean M β (min (r+4) R) - fraction M β R r • jump M β R r := by
  have hp : draw β (hidden M s R r) (cubeMean M β (min (r+2) R)) =
      draw β (pinned M s R 0) (cubeMean M β (min (r+2) R)) := by
    by_cases h : r = R
    · subst R
      have hf : fixedBy (hidden M s r r) (cubeMean M β (min (r+2) r)) := by
        apply layer_fixed β (by omega)
        intro e he hh
        rcases hh with hh|hh <;> have := hh.2 <;> omega
      exact (draw_fixes β hf).trans
        (draw_fixes β (fewer_links (fun _ h ↦ Or.inl h) hf)).symm
    have ho : fixedBy (ballLinkPred M (r+1) 0) (cubeMean M β (min (r+2) R)) := by
      apply layer_fixed β (by omega)
      intro e he
      change ¬rad M e ≤ r+1
      omega
    have sep : ∀ e : Link4D (cube4 M), rad M e = r+1 → ¬pinned M s R 0 e :=
      fun e he ↦ retained_even hs e (by omega) (by omega)
    rw [← absorb_left β (D := pinned M s R 0) (E := hidden M s R r) (fun _ h ↦ Or.inl h)]
    apply draw_fixes
    exact fewer_links (fun _ h ↦ h.imp_right And.left)
      (join_fixed (reads_draw β _ _) (outside_draw β ho sep))
  rw [oddError, edge, inc_apply, hp, hidden_cube β (next_site hs) (by omega)
    (by omega : 1 ≤ R) (by omega : min (r+2) R ≤ min (r+4) R)]

theorem odd_fixed (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    edge M β s R r (oddError M β s R r) = oddError M β s R r := by
  rw [oddError, map_sub, edge_again, map_smul, edge_jump M β hs hr hR]

theorem odd_normal (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    dot β (oddError M β s R r) (jump M β R r) = 0 := by
  by_cases hd : energy β (jump M β R r) = 0
  · rw [eq_zero_of_energy β hd, right_zero]
  have h : dot β (cubeMean M β (min (r+2) R)) (jump M β R r) =
      dropSq M β (min (r+2) R) (min (r+4) R) := by
    rw [jump, right_sub, symmetry β _ (cubeMean M β r),
      cube_dot M β (by omega : r ≤ min (r+2) R),
      cube_dot M β (by omega : min (r+2) R ≤ min (r+4) R),
      drop_value M β (by omega : min (r+2) R ≤ min (r+4) R)]
  have hswap (f : Obs M) : dot β (edge M β s R r f) (jump M β R r) =
      dot β f (jump M β R r) :=
    (inc_swap β _ _).trans (congrArg (dot β f) (edge_jump M β hs hr hR))
  rw [oddError, left_sub, hswap, h, left_scale, ← energy, fraction,
    div_mul_cancel₀ _ hd, sub_self]

/-! ## Resolving the full posterior errors before squaring -/

def mix (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) :=
  let v := dropSq M β (r-2) r
  let u := dropSq M β r (min (r+2) R)
  v / (v+u)

def combinedError (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  x • oldError M β s R r + y • oldError M β s R (r+4)

def oddReading (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  edge M β s R r (cubeMean M β (min (r+2) R))

theorem next_odd_zero (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r) (hR : 1 ≤ R) :
    edge M β s R r (cubeMean M β (min (r+4+2) R)) = 0 := by
  rcases le_total R (r+4+2) with h|h
  · rw [min_eq_right h, edge_far_end M β s r hR]
  rw [min_eq_left h, edge]
  apply inc_away β (by omega)
  · intro e he hp
    exact hidden_layer (next_site hs) le_rfl (by omega) e he
      (hidden_mono (by omega : r ≤ r+4) e hp)
  apply layer_fixed β (by omega)
  intro e he
  change ¬rad M e ≤ r+4+1
  omega

theorem fit_left (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    fromLeft M β s R r + edge M β s R r (oldError M β s R r) =
      mix M β R r • (jump M β R r - oddReading M β s R r) := by
  have hc (a : ℕ) (ha : a ≤ r) : edge M β s R r (cubeMean M β a) = jump M β R r :=
    record_cube β hs hr hR ha
  have he : oldError M β s R r =
      discrepancy M β s R r (r-2) (min (r+2) R) (mix M β R r) := rfl
  rw [he, discrepancy, fit, map_sub, map_add, map_smul, map_smul, hc (r-2) (by omega)]
  have hh : fromLeft M β s R r =
      jump M β R r - edge M β s R r (draw β (pinned M s R 1) (cubeMean M β r)) := by
    rw [fromLeft, charge, edge, inc_even, noise, map_sub]
    exact congrArg (fun u ↦ u - _) (hc r le_rfl)
  rw [hh, oddReading]
  apply dot_ext β
  intro g
  simp only [left_add, left_sub, left_scale]
  ring

theorem fit_right (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hR : r + 4 ≤ R) :
    fromRight M β s R r + edge M β s R r (oldError M β s R (r+4)) =
      (0 : Obs M) - (1 - mix M β R (r+4)) • oddReading M β s R r := by
  have he : oldError M β s R (r+4) =
      discrepancy M β s R (r+4) (r+4-2) (min (r+4+2) R) (mix M β R (r+4)) := rfl
  have hh : fromRight M β s R r =
      0 - edge M β s R r (draw β (pinned M s R 1) (cubeMean M β (r+4))) := by
    rw [fromRight, charge, edge, inc_even, noise, map_sub]
    exact congrArg (fun u ↦ u - _) (record_next_cube (M := M) (R := R) β hs)
  rw [he, discrepancy, fit, map_sub, map_add, map_smul, map_smul, hh,
    next_odd_zero M β hs (by omega : 1 ≤ R), show r+4-2 = r+2 by omega, oddReading,
    min_eq_left (by omega : r+2 ≤ R)]
  rw [smul_zero, add_zero]
  abel

def oddWeight (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) (x y : ℝ) :=
  x * mix M β R r + y * (1 - mix M β R (r+4))

def rawSlope (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) (x y : ℝ) :=
  x * mix M β R r - oddWeight M β R r x y * fraction M β R r

/-- The two half weights add on the odd error. Only the scalar fluxes subtract. -/
theorem signed_fit (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) (hy : y = 0 ∨ r + 4 ≤ R) :
    assembled M β s R r x y + edge M β s R r (combinedError M β s R r x y) =
      rawSlope M β R r x y • jump M β R r -
        oddWeight M β R r x y • oddError M β s R r := by
  have hv : y • (fromRight M β s R r + edge M β s R r (oldError M β s R (r+4))) =
      y • ((0 : Obs M) - (1 - mix M β R (r+4)) • oddReading M β s R r) := by
    rcases hy with h|h
    · simp [h]
    rw [fit_right M β hs h]
  rw [assembled, combinedError, map_add, map_smul, map_smul, add_add_add_comm,
    ← smul_add, ← smul_add, fit_left M β hs hr hR, hv, rawSlope, oddWeight, oddError,
    oddReading]
  apply dot_ext β
  intro g
  simp only [left_add, left_sub, left_scale, left_zero]
  ring

def fluxSlope (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  (x * cost M β s R r - y * cost M β s R (r+4)) / energy β (jump M β R r)

/-- Removing the actual scalar component on this record. -/
def remainder (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  edge M β s R r (combinedError M β s R r x y) -
    (rawSlope M β R r x y - fluxSlope M β s R r x y) • jump M β R r

theorem resolved (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) (hy : y = 0 ∨ r + 4 ≤ R) :
    assembled M β s R r x y =
      fluxSlope M β s R r x y • jump M β R r -
        (oddWeight M β R r x y • oddError M β s R r + remainder M β s R r x y) := by
  have h := signed_fit M β x y hs hr hR hy
  apply dot_ext β
  intro g
  have hd := congrArg (fun f ↦ dot β f g) h
  simp only [left_add, left_sub, left_scale] at hd
  rw [remainder]
  simp only [left_add, left_sub, left_scale]
  linarith only [hd]

theorem no_scalar_error (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r ≤ R) (hy : y = 0 ∨ r + 4 ≤ R) :
    dot β (remainder M β s R r x y) (jump M β R r) = 0 := by
  by_cases hd : energy β (jump M β R r) = 0
  · rw [eq_zero_of_energy β hd, right_zero]
  have h := contact_flux M β x y hs hr hR
  rw [resolved M β x y hs (by omega) hR hy, left_sub, left_scale, ← energy, left_add,
    left_scale, odd_normal M β hs (by omega) hR, fluxSlope, div_mul_cancel₀ _ hd] at h
  linarith

def interaction (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  x * dot β (oddError M β s R r) (oldError M β s R r) +
    y * dot β (oddError M β s R r) (oldError M β s R (r+4))

theorem signed_interaction (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    dot β (oddError M β s R r) (remainder M β s R r x y) =
      interaction M β s R r x y := by
  have hf (g : Obs M) : dot β (oddError M β s R r) (edge M β s R r g) =
      dot β (oddError M β s R r) g := by
    rw [edge, ← inc_swap]
    exact congrArg (fun f ↦ dot β f g) (odd_fixed M β hs hr hR)
  rw [remainder, right_sub, hf, right_scale, odd_normal M β hs hr hR, mul_zero,
    sub_zero, combinedError, right_add, right_scale, right_scale, interaction]

def signedSquare (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x y : ℝ) :=
  fluxSlope M β s R r x y ^ 2 * energy β (jump M β R r) +
    oddWeight M β R r x y ^ 2 * energy β (oddError M β s R r) +
    energy β (remainder M β s R r x y) +
    2 * oddWeight M β R r x y * interaction M β s R r x y

/-- (31b) including both signed cross terms, valid also at zero drop. -/
theorem record_31b (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r ≤ R) (hy : y = 0 ∨ r + 4 ≤ R) :
    energy β (assembled M β s R r x y) = signedSquare M β s R r x y := by
  rw [resolved M β x y hs (by omega) hR hy, energy_sub, energy_scale, energy_add,
    energy_scale, left_scale, signed_interaction M β x y hs (by omega) hR,
    symmetry β (fluxSlope M β s R r x y • jump M β R r), left_add,
    right_scale, right_scale, left_scale,
    odd_normal M β hs (by omega) hR, no_scalar_error M β x y hs hr hR hy, signedSquare]
  ring

/-! ## A one-sided Schur price on the same signed row -/

/-- Only negative inner products of the *signed* neighbors can help
like-signed weights cancel. -/
def schur (β : ℝ) (f g : Obs M) := energy β g - dot β f g ^ 2 / energy β f

theorem completion (β : ℝ) (f g : Obs M) (x y : ℝ) :
    y^2 * schur β f g ≤ energy β (x • f + y • g) := by
  rcases (energy_nonneg β f).eq_or_lt with h|h
  · rw [eq_zero_of_energy β h.symm, smul_zero, zero_add, energy_scale, schur, left_zero]
    simp
  rw [energy_add, energy_scale, energy_scale, left_scale, right_scale, schur]
  apply le_of_mul_le_mul_right _ h
  have hv := div_mul_cancel₀ (dot β f g ^ 2) h.ne'
  linarith only [sq_nonneg (x * energy β f + y * dot β f g),
    congrArg (fun u ↦ y^2 * u) hv]

theorem schur_nonneg (β : ℝ) (f g : Obs M) : 0 ≤ schur β f g := by
  rcases (energy_nonneg β f).eq_or_lt with h|h
  · rw [schur, ← h, div_zero, sub_zero]
    exact energy_nonneg β g
  exact sub_nonneg.mpr ((div_le_iff₀ h).mpr ((dot_sq β f g).trans_eq (mul_comm _ _)))

def damp (β : ℝ) (f g : Obs M) (δ c α : ℝ) :=
  if dot β f g < 0 then
    if c = 0 then (1 : ℝ)
    else min 1 (Real.sqrt (δ * (schur β f g + α*c)) / c)
  else 1

theorem damp_bounds (β : ℝ) (f g : Obs M) (δ α : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ damp β f g δ c α ∧ damp β f g δ c α ≤ 1 := by
  unfold damp
  split
  · split
    · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨le_min zero_le_one (div_nonneg (Real.sqrt_nonneg _) hc), min_le_left _ _⟩
  exact ⟨zero_le_one, le_rfl⟩

theorem damping_price (β : ℝ) (f g : Obs M) {δ c α : ℝ}
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (ha : 0 ≤ α) (hfg : dot β f g < 0) :
    (damp β f g δ c α * c)^2 ≤ δ * (schur β f g + α*c) := by
  have he := mul_nonneg hd (add_nonneg (schur_nonneg β f g) (mul_nonneg ha hc))
  have hn := mul_nonneg (damp_bounds β f g δ α hc).1 hc
  calc
    _ ≤ Real.sqrt (δ * (schur β f g + α*c)) ^ 2 := by
      apply pow_le_pow_left₀ hn _ 2
      rcases hc.eq_or_lt with h|h
      · rw [← h, mul_zero]
        exact Real.sqrt_nonneg _
      rw [damp, ite_eq_left hfg, ite_eq_right h.ne']
      exact (le_div_iff₀ h).mp (min_le_right _ _)
    _ = _ := Real.sq_sqrt he

theorem like_sign (β : ℝ) (f g : Obs M) {x y : ℝ}
    (hp : 0 ≤ dot β f g) (hxy : 0 ≤ x * y) :
    y^2 * energy β g ≤ energy β (x • f + y • g) := by
  rw [energy_add, energy_scale, energy_scale, left_scale, right_scale]
  linarith only [mul_nonneg (sq_nonneg x) (energy_nonneg β f), mul_nonneg hxy hp]

/-- One step, in the original, undivided coordinates. This treats opposite
signs by the jump estimate and does not gauge-transform the physical load. -/
theorem step_estimate (β : ℝ) (f g : Obs M) {δ c d α x y : ℝ}
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (hd' : 0 ≤ d) (ha : 0 ≤ α)
    (hg : c ^ 2 ≤ δ * energy β g)
    (hflux : (x * d - y * c) ^ 2 ≤ δ * energy β (x • f + y • g)) :
    (y*c - (1 - damp β f g δ c α) * (x*d))^2 ≤
      4 * δ * (energy β (x • f + y • g) + α*(y^2*c)) := by
  let E := energy β (x • f + y • g) + α*(y^2*c)
  let γ := damp β f g δ c α
  have hγ : 0 ≤ γ ∧ γ ≤ 1 := damp_bounds β f g δ α hc
  have hz : energy β (x • f + y • g) ≤ E :=
    le_add_of_nonneg_right (mul_nonneg ha (mul_nonneg (sq_nonneg y) hc))
  have hf := hflux.trans (mul_le_mul_of_nonneg_left hz hd)
  have cap (u : ℝ) {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1) : (b*u)^2 ≤ u^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have h₁ : (γ*(y*c))^2 ≤ δ*E := by
    by_cases hp : dot β f g < 0
    · calc
        _ = y^2 * (damp β f g δ c α * c)^2 := by unfold γ; ring
        _ ≤ y^2 * (δ * (schur β f g + α*c)) :=
          mul_le_mul_of_nonneg_left (damping_price β f g hd hc ha hp) (sq_nonneg y)
        _ = δ * (y^2 * schur β f g + α*(y^2*c)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (completion β f g x y) le_rfl) hd
    refine (cap _ hγ.1 hγ.2).trans ?_
    rcases le_total 0 (x*y) with h|h
    · calc
        _ = y^2*c^2 := mul_pow _ _ _
        _ ≤ y^2 * (δ * energy β g) := mul_le_mul_of_nonneg_left hg (sq_nonneg y)
        _ = δ * (y^2 * energy β g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((like_sign β f g (le_of_not_gt hp) h).trans hz) hd
    apply le_trans _ hf
    linarith only [sq_nonneg (x*d), mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg hd' hc)]
  have h₂ := (cap (x*d-y*c) (sub_nonneg.mpr hγ.2) (sub_le_self 1 hγ.1)).trans hf
  change (y*c - (1-γ)*(x*d))^2 ≤ 4 * δ * E
  linarith only [h₁, h₂, sq_nonneg (γ*(y*c) + (1-γ)*(x*d-y*c))]

def gamma (M : ℕ) [NeZero M] (β α : ℝ) (s R r : ℕ) :=
  damp β (fromLeft M β s R r) (fromRight M β s R r)
    (energy β (jump M β R r)) (cost M β s R (r+4)) α

theorem signed_step (M : ℕ) [NeZero M] (β x y : ℝ) {α : ℝ} (ha : 0 ≤ α)
    (hs : evenSite s r) (hr : s < r) (hR : r ≤ R) :
    (y*cost M β s R (r+4) - (1 - gamma M β α s R r) * (x*cost M β s R r))^2 ≤
      4 * energy β (jump M β R r) *
        (energy β (assembled M β s R r x y) + α*(y^2*cost M β s R (r+4))) := by
  have hh (u v : ℝ) := dot_sq β (assembled M β s R r u v) (jump M β R r)
  have hg := hh 0 1
  rw [contact_flux M β 0 1 hs hr hR, zero_mul, one_mul, zero_sub, neg_sq,
    assembled, zero_smul, zero_add, one_smul, mul_comm] at hg
  have hf := hh x y
  rw [contact_flux M β x y hs hr hR, mul_comm (energy β _)] at hf
  exact step_estimate β _ _ (energy_nonneg β _) (energy_nonneg β _) (energy_nonneg β _)
    ha hg hf

/-! ## The weighted return sum in (24) -/

def spanBack (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, i => 1 + (1-q (i+1))*spanBack q n (i+1)

def lengthAt (q : ℕ → ℝ) (n i : ℕ) := spanBack q (n-i) i

theorem back_step (q : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    lengthAt q n i = 1 + (1-q (i+1))*lengthAt q n (i+1) := by
  unfold lengthAt
  rw [show n-i = (n-(i+1))+1 by omega, spanBack]

theorem sum_back (q X : ℕ → ℝ) (n : ℕ) (hx : X 0 = 0) :
    ∑ i ∈ Finset.range n, lengthAt q n i * (X (i+1) - (1-q i)*X i) =
      ∑ i ∈ Finset.range n, X (i+1) := by
  have H (j : ℕ) (hj : j ≤ n) :
      ∑ i ∈ Finset.range j, lengthAt q n i * (X (i+1) - (1-q i)*X i) =
      (∑ i ∈ Finset.range j, X (i+1)) + (1-q j)*lengthAt q n j*X j := by
    induction j with
    | zero => simp [hx]
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), back_step q hj]
      ring
  simpa [lengthAt, spanBack] using H n le_rfl

theorem step_dual {δ E u : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ E) (h : u ^ 2 ≤ 4 * δ * E)
    (b t : ℝ) : 2*t*(b*u) ≤ E + t^2*(4*b^2*δ) := by
  rcases he.eq_or_lt with hh|hh
  · have hu : u = 0 := by rw [← hh] at h; nlinarith
    rw [hu, ← hh, mul_zero, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ hh
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (t*b)), sq_nonneg (E-t*b*u)]

theorem scalar_return (n : ℕ) (q X E δ : ℕ → ℝ) (hx : X 0 = 0)
    (he : ∀ i < n, 0 ≤ E i) (hd : ∀ i < n, 0 ≤ δ i)
    (h : ∀ i < n, (X (i + 1) - (1 - q i) * X i) ^ 2 ≤ 4 * δ i * E i) :
    (∑ i ∈ Finset.range n, X (i+1))^2 ≤
    (∑ i ∈ Finset.range n, E i) * ∑ i ∈ Finset.range n, 4*(lengthAt q n i)^2*δ i := by
  apply real_duality (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (by positivity) (hd i (Finset.mem_range.mp hi)))
  intro t
  rw [← sum_back q X n hx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hh := Finset.mem_range.mp hi
  exact step_dual (hd i hh) (he i hh) (h i hh) _ _

def radius (m R i : ℕ) := first m R - 4 + 4*i

theorem radius_succ (m R i : ℕ) : radius m R (i+1) = first m R + 4*i := by
  unfold radius first
  omega

theorem radius_step (m R i : ℕ) : radius m R (i+1) = radius m R i + 4 := by
  unfold radius
  omega

theorem radius_row (hs : evenSite s m) (hm : m ≤ R / 2) (hR : 2 * s + 8 ≤ R)
    {i : ℕ} (hi : i ≤ count m R) :
    evenSite s (radius m R i) ∧ s < radius m R i ∧ radius m R i ≤ R := by
  obtain ⟨k,hk⟩ := hs
  have hb := first_bounds hm (by omega)
  unfold count at hi
  unfold radius first at *
  exact ⟨⟨k + depth m R + i, by omega⟩, by omega, by omega⟩

theorem tested {i : ℕ} (hi : i < count m R) : radius m R (i+1) ∈ cuts m R := by
  rw [radius_succ]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

theorem start_zero (m R : ℕ) (z : ℕ → ℝ) : atSite (cuts m R) z (radius m R 0) = 0 := by
  apply ite_eq_right
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
  unfold radius first at hi
  omega

theorem reindex (m R : ℕ) (F : ℕ → ℝ) :
    ∑ r ∈ cuts m R, F r = ∑ i ∈ Finset.range (count m R), F (radius m R (i+1)) := by
  have hin : Function.Injective (fun i : ℕ ↦ first m R + 4*i) := by
    intro i j he
    dsimp only at he
    omega
  rw [cuts, Finset.sum_image hin.injOn]
  simp only [radius_succ]

def fluxAt (M : ℕ) [NeZero M] (β : ℝ) (s m R : ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  atSite (cuts m R) z (radius m R i) * cost M β s R (radius m R i)

def priceAt (M : ℕ) [NeZero M] (β α : ℝ) (s m R : ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  energy β (edge M β s R (radius m R i) (row M β s R (cuts m R) z)) +
    α * (atSite (cuts m R) z (radius m R (i+1)) ^ 2 * cost M β s R (radius m R (i+1)))

theorem load_eq (M : ℕ) [NeZero M] (β : ℝ) (s m R : ℕ) (z : ℕ → ℝ) :
    load M β s R (cuts m R) z =
      ∑ i ∈ Finset.range (count m R), fluxAt M β s m R z (i+1) := by
  rw [load, reindex]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [fluxAt, atSite, ite_eq_left (tested (Finset.mem_range.mp hi))]

/-- The extra right boundary square is paid in the denominator. -/
theorem form_eq (M : ℕ) [NeZero M] (β α : ℝ) (hs : evenSite s m)
    (hm : m ≤ R / 2) (hR : 8 ≤ R) (z : ℕ → ℝ) :
    formCost M β s R (cuts m R) z α =
      (∑ i ∈ Finset.range (count m R), priceAt M β α s m R z i) +
      energy β (edge M β s R (radius m R (count m R)) (row M β s R (cuts m R) z)) := by
  rw [formCost, cuts_energy M β hs hm hR, Finset.sum_range_succ, penalty, reindex,
    Finset.mul_sum, add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [priceAt, atSite, ite_eq_left (tested (Finset.mem_range.mp hi))]
  rfl

def returnCost (M : ℕ) [NeZero M] (β α : ℝ) (s m R : ℕ) :=
  let q := fun i ↦ gamma M β α s R (radius m R i)
  ∑ i ∈ Finset.range (count m R), 4*(lengthAt q (count m R) i)^2 *
    energy β (jump M β R (radius m R i))

/-- SC (24) before dividing by the number of cuts squared and the form.
There is no positivity requirement on the trial or a nonvanishing assumption
on the individual drops. -/
theorem scalar_24 (M : ℕ) [NeZero M] (β : ℝ) {α : ℝ} (ha : 0 ≤ α)
    (hs : evenSite s m) (hm : m ≤ R / 2) (hR : 2 * s + 8 ≤ R) (z : ℕ → ℝ) :
    load M β s R (cuts m R) z ^ 2 ≤
      formCost M β s R (cuts m R) z α * returnCost M β α s m R := by
  let n := count m R
  let q := fun i ↦ gamma M β α s R (radius m R i)
  let E := priceAt M β α s m R z
  let X := fluxAt M β s m R z
  let δ := fun i ↦ energy β (jump M β R (radius m R i))
  have hx : X 0 = 0 := by rw [show X = fluxAt M β s m R z from rfl, fluxAt, start_zero, zero_mul]
  have hd (i : ℕ) (_ : i < n) : 0 ≤ δ i := energy_nonneg β _
  have he (i : ℕ) (_ : i < n) : 0 ≤ E i :=
    add_nonneg (energy_nonneg β _) (mul_nonneg ha (mul_nonneg (sq_nonneg _) (energy_nonneg β _)))
  have hh (i : ℕ) (hi : i < n) : (X (i+1) - (1-q i)*X i)^2 ≤ 4*δ i*E i := by
    obtain ⟨hr,hl,hu⟩ := radius_row hs hm hR (Nat.le_of_lt hi)
    dsimp only [X, fluxAt, E, q, δ, priceAt]
    rw [radius_step, on_record M β (cuts_row hs hm (by omega : 8 ≤ R)) z hr]
    exact signed_step M β _ _ ha hr hl hu
  rw [load_eq, form_eq M β α hs hm (by omega : 8 ≤ R)]
  refine (scalar_return n q X E δ hx he hd hh).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (energy_nonneg β _)) ?_)
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (energy_nonneg β _)

/-! ## What the inner innovation forces on the signed interaction -/

theorem full_31b (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s m)
    (hm : m ≤ R / 2) (hR : 2 * s + 8 ≤ R) (z : ℕ → ℝ) :
    energy β (row M β s R (cuts m R) z) =
    ∑ i ∈ Finset.range (count m R + 1),
      signedSquare M β s R (radius m R i)
        (atSite (cuts m R) z (radius m R i)) (atSite (cuts m R) z (radius m R i + 4)) := by
  have hh := cuts_row hs hm (by omega : 8 ≤ R)
  rw [cuts_energy M β hs hm (by omega : 8 ≤ R)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hr,hl,hu⟩ := radius_row hs hm hR (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  change energy β (edge M β s R (radius m R i) _) = _
  rw [on_record M β hh z hr]
  apply record_31b M β _ _ hr hl hu
  by_cases h : radius m R i + 4 ∈ cuts m R
  · exact Or.inr (hh _ h).2.2
  exact Or.inl (ite_eq_right h)

theorem inner_edge (β : ℝ) (f : Obs M) :
    innerPart M β s R r (edge M β s R r f) = innerPart M β s R r f := by
  rw [innerPart, edge, inc_apply, inc_apply, map_sub, map_sub, draw_twice,
    absorb_right β (hidden_mono (by omega : r ≤ r+4)),
    absorb_left β (hidden_mono (by omega : r ≤ r+1)),
    absorb_right β (hidden_mono (by omega : r+1 ≤ r+4)), inc_apply]
  abel

/-- In the full square the two signed errors cannot erase the inner
innovation of the left neighbor. -/
theorem signed_floor (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r ≤ R) (hy : y = 0 ∨ r + 4 ≤ R) :
    x^2 * theta M β s R r ≤ signedSquare M β s R r x y := by
  have h := inc_le (s := s) (R := R) β (by omega : r ≤ r+1) (assembled M β s R r x y)
  rw [← record_31b M β x y hs hr hR hy]
  apply le_trans _ h
  change _ ≤ energy β (innerPart M β s R r (assembled M β s R r x y))
  rw [assembled, map_add, map_smul, map_smul, fromLeft, fromRight,
    inner_edge, inner_edge, innerPart, later_erased β hs (next_site hs) (by omega),
    smul_zero, add_zero, energy_scale]
  exact le_rfl

theorem left_norm (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :
    energy β (fromLeft M β s R r) ≤ cost M β s R r :=
  (inc_le β (by omega : r ≤ r+4) _).trans (charge_le M β s R r)

/-- The geometric part of the Schur complement. The missing inner term
in the next charge bounds the signed correlation even at singular records. -/
theorem contact_defect (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r) :
    let f := fromLeft M β s R r
    let g := fromRight M β s R r
    dot β f g ^ 2 ≤ (energy β f - theta M β s R r) * energy β g := by
  intro f g
  let h := innerPart M β s R r f
  have he : energy β h = theta M β s R r := by
    unfold h f fromLeft
    rw [inner_edge]
    rfl
  have hg : innerPart M β s R r g = 0 := by
    unfold g fromRight
    rw [inner_edge, innerPart, later_erased β hs (next_site hs) (by omega)]
  have hz : dot β h g = 0 := by
    rw [show dot β h g = dot β f (innerPart M β s R r g) from inc_swap β f g,
      hg, right_zero]
  have hf : dot β f h = energy β h :=
    (symmetry β f h).trans (inc_diag β (by omega : r ≤ r+1) f)
  have hh := dot_sq β (f-h) g
  rw [left_sub, hz, sub_zero, energy_sub, hf, he, show energy β f +
    theta M β s R r - 2 * theta M β s R r = energy β f - theta M β s R r by ring] at hh
  exact hh

/-- Division-free price entering (23) and hence (24), on a favorable contact. -/
theorem schur_floor (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hp : dot β (fromLeft M β s R r) (fromRight M β s R r) < 0) :
    theta M β s R r * energy β (fromRight M β s R r) ≤
      cost M β s R r * schur β (fromLeft M β s R r) (fromRight M β s R r) := by
  let f := fromLeft M β s R r
  let g := fromRight M β s R r
  have he : energy β f ≠ 0 := by
    intro hn
    change dot β f g < 0 at hp
    rw [eq_zero_of_energy β hn, left_zero] at hp
    exact lt_irrefl 0 hp
  have h : dot β f g ^ 2 ≤ (energy β f - theta M β s R r)*energy β g :=
    contact_defect M β hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (left_norm M β s R r) (schur_nonneg β f g))
  change theta M β s R r * energy β g ≤ energy β f * schur β f g
  rw [schur, mul_sub, mul_div_cancel₀ _ he]
  linarith only [h]

/-! ## Common law, original two masks and the finite window -/

open Aperanton.CompressedWilsonHeatOnTheMovingCollar4D (history)

theorem clip_same (β : ℝ) {a i : ℕ} (ha : a ≤ R)
    (hs : separator (mask M s i) a) {f : Obs M} (hf : inside a f) :
    draw β (mask M s i) f = draw β (pinned M s R i) f := by
  have hh : fixedBy (mask M s i) (draw β (clipped (mask M s i) a) f) :=
    clip_fixed β hs hf
  have hp : ∀ e : Bond, pinned M s R i e → mask M s i e := fun _ h ↦ h.1
  have he : ∀ e : Bond, clipped (mask M s i) a e → pinned M s R i e :=
    fun _ h ↦ ⟨h.1,h.2.trans ha⟩
  exact (local_draw β (fun _ h ↦ h.1) hh).trans
    (local_draw β he (fewer_links hp hh)).symm

theorem full_separator (M : ℕ) [NeZero M] (hs : evenSite s r) :
    separator (mask M s 0) r ∧ separator (mask M s 1) (r+2) := by
  constructor
  · intro e hl hu h
    exact retained_even (R := r+2) hs e hl hu ⟨h,hu⟩
  intro e hl hu h
  exact retained_odd (R := r+2+2) hs e hl hu ⟨h,hu⟩

/-- Only while the unpinned cone fits can one identify the pinned history
with R2918. No such identification is used for the R² continuing cycles. -/
theorem common_history (M : ℕ) [NeZero M] (β : ℝ) {a n : ℕ}
    (hs : evenSite s a) (ha : 1 ≤ a) (hn : a + 4 * n + 2 ≤ R) :
    ⇑(path M β s R n (cubeMean M β a)) = history β s (cubeMean M β a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history, ← ih (by omega), path_step_left]
    let f := path M β s R n (cubeMean M β a)
    have h := input_path (R := R) M β hs ha n
    have hr : evenSite s (a+4*n) := by
      obtain ⟨k,hk⟩ := hs
      exact ⟨k+n,by omega⟩
    have h₁ := (full_separator M hr).2
    have h₂ := (full_separator M (next_site hr)).1
    have hp : fixedBy (mask M s 0) f := by
      have hfar : fixedBy (fun e ↦ a+4*n+2 < rad M e) f :=
        fun U V he ↦ h.2 U V fun e hl ↦ he e (not_lt.mpr hl)
      refine fewer_links ?_ (join_fixed h.1 hfar)
      intro e he
      by_cases hrad : rad M e ≤ R
      · exact Or.inl ⟨he,hrad⟩
      exact Or.inr (by omega)
    have hh : inside (a+4*n+4) (draw β (mask M s 1) f) := draw_inside β h₁ h.2
    change ⇑(bath M β s R f) =
      ⇑(draw β (mask M s 0) (draw β (mask M s 1) (draw β (mask M s 0) f)))
    rw [bath_apply, draw_fixes β hp, draw_fixes β h.1,
      clip_same β (by omega : a+4*n+4 ≤ R) h₂ hh,
      clip_same β (by omega : a+4*n+2 ≤ R) h₁ h.2]

theorem filtered_history (M : ℕ) [NeZero M] (β : ℝ) {a : ℕ}
    (hs : evenSite s a) (ha : 1 ≤ a) (ham : a ≤ m) (hm : m ≤ R / 2) (hR : 8 ≤ R)
    (w : ℕ → ℝ) (U : Link4D (cube4 M) → SU2Group) :
    filtered M β s R m a w U =
      ∑ i ∈ Finset.range (depth m R + 1), w i * history β s (cubeMean M β a) i U := by
  simp only [filtered, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, depth] at hi
  exact congrArg (fun x ↦ w i * x) (congrFun (common_history M β hs ha (by omega :
    a+4*i+2 ≤ R)) U)

/-! ## The two starts and the physical normalization -/

theorem first_odd (M : ℕ) [NeZero M] (β : ℝ) (h : s + 2 ≤ R) :
    draw β (pinned M s R 1) (cubeMean M β s) = cubeMean M β (s+2) := by
  apply redraw_cube β (by omega) (by omega)
  · intro e he
    refine ⟨?_,he.trans h⟩
    rintro ⟨j,hj,h₁,_⟩
    change s + 2*j < rad M e at h₁
    omega
  intro e he
  exact retained_odd (show evenSite s s from ⟨0,by omega⟩) e (by omega) (by omega)

theorem first_charge (M : ℕ) [NeZero M] (β : ℝ) (h : s + 2 ≤ R) :
    charge M β s R s =
      draw β (pinned M s R 0) (cubeMean M β s - cubeMean M β (s+2)) := by
  rw [charge, noise, first_odd M β h]

/-- The inner neighbor survives for the second start. -/
theorem inner_odd_test (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s m)
    (hm : s < m) (hR : m + 2 ≤ R) :
    let j := draw β (pinned M s R 1) (cubeMean M β m) - cubeMean M β (m+2)
    dot β j (cubeMean M β (m-2) - cubeMean M β (m+2)) = dropSq M β m (m+2) ∧
      dropSq M β m (m+2) ^ 2 ≤ energy β j * dropSq M β (m-2) (m+2) := by
  intro j
  have h₁ : fixedBy (pinned M s R 1) (cubeMean M β (m-2)) := by
    have : s+4 ≤ m := by obtain ⟨k,hk⟩ := hs; omega
    apply layer_fixed β (by omega)
    exact fun e he ↦ odd_interval hs hm (by omega) (by omega)
  have h₂ : fixedBy (pinned M s R 1) (cubeMean M β (m+2)) := by
    simpa only [min_eq_left hR] using next_odd_read (M := M) β hs (by omega : m < R)
  have hd : dot β j (cubeMean M β (m-2) - cubeMean M β (m+2)) = dropSq M β m (m+2) := by
    unfold j
    rw [left_sub, right_sub, right_sub, swap_draw, swap_draw, draw_fixes β h₁, draw_fixes β h₂,
      symmetry β (cubeMean M β m) (cubeMean M β (m-2)),
      symmetry β (cubeMean M β (m+2)) (cubeMean M β (m-2)),
      cube_dot M β (by omega : m-2 ≤ m), cube_dot M β (by omega : m ≤ m+2),
      cube_dot M β (by omega : m-2 ≤ m+2), cube_dot M β le_rfl, drop_value M β (by omega : m ≤ m+2)]
    ring
  refine ⟨hd,?_⟩
  have hh := dot_sq β j (cubeMean M β (m-2) - cubeMean M β (m+2))
  rw [hd] at hh
  exact hh

def scaled (β : ℝ) (s : ℕ) (f : Obs M) := (β * (s : ℝ)^4) • f

theorem scaled_energy (β : ℝ) (s : ℕ) (f : Obs M) :
    energy β (scaled β s f) = β^2 * (s : ℝ)^8 * energy β f := by
  rw [scaled, energy_scale]
  ring

theorem scaled_loss (β : ℝ) (s R t : ℕ) (f : Obs M) :
    twoLoss β s R t (scaled β s f) = β^2 * (s : ℝ)^8 * twoLoss β s R t f := by
  have h : path M β s R t (scaled β s f) = scaled β s (path M β s R t f) :=
    map_smul _ _ _
  rw [twoLoss, h, scaled_energy, scaled_energy, twoLoss, mul_sub]

/-- Both ceilings for the normalized trial. The first is a genuine
two-head loss on the pinned law. The second is the scalar obstruction
with the actual signs. No lower bound for the trial is assumed here. -/
theorem physical_ceiling (M : ℕ) [NeZero M] (β : ℝ) {a : ℕ}
    (hs : evenSite s m) (ha : evenSite s a) (ha₁ : 1 ≤ a) (ham : a ≤ m)
    (hm : m ≤ R / 2) (hR : 2 * s + 8 ≤ R) (w z : ℕ → ℝ) :
    let I := cuts m R
    let T := R^2
    let α := (2*(T : ℝ))⁻¹
    let g := scaled β s (predictor β I (filtered M β s R m a w))
    let k := (count m R : ℝ)⁻¹
    let scale := β^2 * (s : ℝ)^8
    scale * (k * load M β s R I z)^2 ≤
      formCost M β s R I z α * min (twoLoss β s R T g)
        (scale*k^2 * min (returnCost M β α s m R) (obstruction M β s R I α)) := by
  intro I T α g k scale
  have ht : 0 < R := by omega
  have hα : 0 < α := by unfold α T; positivity
  have hc : 0 ≤ scale := by unfold scale; positivity
  have he : 0 ≤ formCost M β s R I z α := by
    refine add_nonneg (energy_nonneg β _) (mul_nonneg hα.le ?_)
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (energy_nonneg β _)
  rw [mul_min_of_nonneg _ _ he]
  refine le_min ?_ ?_
  · have hh := mul_le_mul_of_nonneg_left
      (physical_test M β hs ha ha₁ ham hm (by omega : 8 ≤ R) w z) hc
    unfold g
    rw [scaled_loss, mul_comm (formCost _ _ _ _ _ _ _),
      mul_assoc (β^2 * (s : ℝ)^8) (twoLoss _ _ _ _ _) _]
    exact hh
  · have ha₀ : load M β s R I z ^ 2 ≤ formCost M β s R I z α *
        min (returnCost M β α s m R) (obstruction M β s R I α) := by
      rw [mul_min_of_nonneg _ _ he]
      exact le_min (scalar_24 M β hα.le hs hm hR z)
        (row_obstruction M β (cuts_row hs hm (by omega : 8 ≤ R)) z hα)
    rw [mul_pow, ← mul_assoc, mul_left_comm (formCost _ _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left ha₀ (mul_nonneg hc (sq_nonneg k))

/-! ## From the observed posterior error to a quantitative obstruction -/

/-- The normalized inner innovation bounds the actual damping from below.
The formulation covers both inactive neighbors by continuity-free case splits. -/
theorem damping_floor (M : ℕ) [NeZero M] (β : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hs : evenSite s r) (hr : s < r) (hR : r ≤ R) :
    theta M β s R r ≤ cost M β s R r * (gamma M β α s R r)^2 := by
  let f := fromLeft M β s R r
  let g := fromRight M β s R r
  let c := cost M β s R (r+4)
  let d := cost M β s R r
  let δ := energy β (jump M β R r)
  let θ := theta M β s R r
  have hc : 0 ≤ c := energy_nonneg β _
  have hd : 0 ≤ d := energy_nonneg β _
  have hδ : 0 ≤ δ := energy_nonneg β _
  have ht : 0 ≤ θ := energy_nonneg β _
  have hb : θ ≤ d :=
    (inc_le β (by omega : r ≤ r+1) _).trans (charge_le M β s R r)
  change θ ≤ d * (damp β f g δ c α)^2
  have ho : θ ≤ d * 1^2 := by simpa only [one_pow, mul_one] using hb
  rw [damp]
  split
  · next hp =>
      split
      · exact ho
      next hn =>
        rcases le_total 1 (Real.sqrt (δ * (schur β f g + α*c)) / c) with h|h
        · rw [min_eq_left h]
          exact ho
        have hx := dot_sq β (assembled M β s R r 0 1) (jump M β R r)
        rw [contact_flux M β 0 1 hs hr hR, zero_mul, one_mul, zero_sub, neg_sq,
          assembled, zero_smul, zero_add, one_smul] at hx
        change c^2 ≤ energy β g * δ at hx
        have hv : θ * energy β g ≤ d * schur β f g := schur_floor M β hs hp
        have hh := mul_nonneg hδ (add_nonneg (schur_nonneg β f g) (mul_nonneg hα hc))
        rw [min_eq_right h, div_pow, Real.sq_sqrt hh, ← mul_div_assoc]
        apply (le_div_iff₀ (sq_pos_of_ne_zero hn)).mpr
        linarith only [mul_le_mul_of_nonneg_left hx ht,
          mul_le_mul_of_nonneg_right hv hδ, mul_nonneg (mul_nonneg hd hδ) (mul_nonneg hα hc)]
  exact ho

/-- A necessary signed response even without a regularity assumption
on the drops. The two factors on the right are measured on the same law. -/
theorem necessary_response (M : ℕ) [NeZero M] (β : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hs : evenSite s r) (hr : s < r) (hR : r < R) :
    nearWeight M β R r ^ 2 * dropSq M β r (r+1) ≤
      2 * cost M β s R r * (gamma M β α s R r)^2 +
      2 * energy β (nearError M β s R r) := by
  linarith only [inner_price M β hs hr hR, damping_floor M β hα hs hr hR.le]

/-- On three equal drops with small near error the actual cancellation
price has a fixed floor. In particular the return length cannot be made
large on a whole interval of such records by choosing a different trial. -/
theorem equal_drop_damping (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r < R) {x : ℝ} (hx : 0 < x)
    (hd : dropSq M β (r - 1) r = x)
    (ha : dropSq M β r (r + 1) = x)
    (hb : dropSq M β (r + 1) (min (r + 2) R) = x)
    (he : energy β (nearError M β s R r) ≤ x / 36)
    {α : ℝ} (hα : 0 ≤ α) : 1/5 ≤ gamma M β α s R r := by
  obtain ⟨hl,hu⟩ := equal_drop_obstruction M β hs hr hR hx hd ha hb he
  have ht : 0 < theta M β s R r := by linarith only [hl,hx]
  have hc : 0 < cost M β s R r := ht.trans_le
    ((inc_le β (by omega : r ≤ r+1) _).trans (charge_le M β s R r))
  have hq : 0 ≤ gamma M β α s R r :=
    (damp_bounds β _ _ _ _ (show 0 ≤ cost M β s R (r+4) from energy_nonneg β _)).1
  have hh := damping_floor M β hα hs hr hR.le
  have h₀ := le_of_mul_le_mul_left
    (show cost M β s R r * 1 ≤ cost M β s R r * (24 * gamma M β α s R r ^ 2)
      by linarith only [hu, hh]) hc
  nlinarith only [h₀, hq]

theorem bounded_length (q : ℕ → ℝ) {n : ℕ}
    (h : ∀ i, 0 < i → i < n → 1 / 5 ≤ q i ∧ q i ≤ 1) {i : ℕ} (hi : i < n) :
    0 ≤ lengthAt q n i ∧ lengthAt q n i ≤ 5 := by
  have H (k j : ℕ) (hj : k+j = n) : 0 ≤ spanBack q k j ∧ spanBack q k j ≤ 5 := by
    induction k generalizing j with
    | zero => simp [spanBack]
    | succ k ih =>
      rw [spanBack]
      by_cases hk : k = 0
      · simp [hk, spanBack]
      obtain ⟨hl,hu⟩ := h (j+1) (by omega) (by omega)
      obtain ⟨h₁,h₂⟩ := ih (j+1) (by omega)
      constructor
      · exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hu) h₁)
      linarith only [mul_le_mul_of_nonneg_right hl h₁, h₂]
  exact H (n-i) i (by omega)

/-- If the projected costs on all *interior* transitions obey the
displayed comparison, the full weighted sum loses K² after normalization.
There is no requirement on the first incoming or the last outgoing edge. -/
theorem uniform_obstruction (M : ℕ) [NeZero M] (β : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hs : evenSite s m) (hm : m ≤ R / 2) (hR : 2 * s + 8 ≤ R)
    (hp : ∀ i, 0 < i → i < count m R →
      0 < cost M β s R (radius m R i) ∧
      cost M β s R (radius m R i) ≤ 25 * theta M β s R (radius m R i))
    (z : ℕ → ℝ) :
    load M β s R (cuts m R) z ^ 2 ≤ formCost M β s R (cuts m R) z α *
      (100 * dropSq M β (first m R - 4) (radius m R (count m R))) := by
  let n := count m R
  let q := fun i ↦ gamma M β α s R (radius m R i)
  have hq (i : ℕ) (hi : 0 < i) (hi' : i < n) : 1/5 ≤ q i ∧ q i ≤ 1 := by
    obtain ⟨hr,hl,hu⟩ := radius_row hs hm hR (Nat.le_of_lt hi')
    obtain ⟨hc,hp'⟩ := hp i hi hi'
    have hg : 0 ≤ q i ∧ q i ≤ 1 :=
      damp_bounds β _ _ _ _ (show 0 ≤ cost M β s R (radius m R i + 4) from
        energy_nonneg β _)
    have h₀ : cost M β s R (radius m R i) ≤
        cost M β s R (radius m R i) * (25 * (q i)^2) := by
      have hh : theta M β s R (radius m R i) ≤ cost M β s R (radius m R i) * (q i)^2 :=
        damping_floor M β hα hr hl hu
      linarith only [hh, hp']
    have ht := le_of_mul_le_mul_left (show cost M β s R (radius m R i) * 1 ≤
      cost M β s R (radius m R i) * (25 * (q i)^2) by simpa only [mul_one] using h₀) hc
    exact ⟨by nlinarith only [ht, hg.1],hg.2⟩
  have he : 0 ≤ formCost M β s R (cuts m R) z α := by
    refine add_nonneg (energy_nonneg β _) (mul_nonneg hα ?_)
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (energy_nonneg β _)
  apply (scalar_24 M β hα hs hm hR z).trans
  apply mul_le_mul_of_nonneg_left _ he
  have hsum (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ Finset.range k, energy β (jump M β R (radius m R i)) =
        dropSq M β (first m R - 4) (radius m R k) := by
    induction k with
    | zero => simp [radius,dropSq,energy_zero]
    | succ k ih =>
      have hb := (radius_row hs hm hR hk).2.2
      rw [radius_step] at hb
      rw [Finset.sum_range_succ, ih (by omega), radius_step,
        drop_add M β (by unfold radius; omega : first m R - 4 ≤ radius m R k)
          (by omega : radius m R k ≤ radius m R k + 4), jump, min_eq_left hb]
      rfl
  rw [← hsum n le_rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hh := bounded_length q hq (Finset.mem_range.mp hi)
  change 4 * lengthAt q n i ^ 2 * _ ≤ _
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hh.1,hh.2]) (energy_nonneg β _)

/-! ## Signed part of the mixed posterior pairing on the inner layer -/

def insideJump (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) :=
  cubeMean M β r - cubeMean M β (r+1)

theorem inner_jumps (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r < R) :
    innerPart M β s R r (jump M β R r) = insideJump M β r ∧
    innerPart M β s R r (oddError M β s R r) =
      (0 : Obs M) - fraction M β R r • insideJump M β r := by
  have hj : innerPart M β s R r (jump M β R r) = insideJump M β r := by
    rw [innerPart, jump, map_sub, inc_cube β hs hr hR le_rfl,
      inc_later β hs (by omega : r < min (r+4) R), sub_zero]
    rfl
  refine ⟨hj,?_⟩
  rw [oddError, map_sub, map_smul, inner_edge, hj, innerPart,
    inc_later β hs (by omega : r < min (r+2) R)]

/-- The right posterior has no inner error increment. The left one
differs from its near error by an explicitly signed multiple of the jump. -/
theorem inner_combined (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r < R) (hy : y = 0 ∨ r + 4 ≤ R) :
    innerPart M β s R r (combinedError M β s R r x y) =
      x • ((mix M β R r - nearWeight M β R r) • insideJump M β r +
        innerPart M β s R r (nearError M β s R r)) := by
  obtain ⟨hj,ho⟩ := inner_jumps M β hs (by omega) hR
  have hh := congrArg (fun u ↦ innerPart M β s R r u)
    (signed_fit M β x y hs (by omega) hR.le hy)
  have hz : innerPart M β s R r (fromRight M β s R r) = 0 := by
    rw [fromRight, inner_edge, innerPart, later_erased β hs (next_site hs) (by omega)]
  rw [map_add, inner_edge, assembled, map_add, map_smul, map_smul, hz,
    smul_zero, add_zero, fromLeft, inner_edge, inner_signed M β hs hr hR,
    map_sub (innerPart M β s R r) (_ • jump M β R r) _, map_smul, map_smul,
    hj, ho, rawSlope] at hh
  apply dot_ext β
  intro g
  have hd := congrArg (fun f ↦ dot β f g) hh
  simp only [left_add, left_scale, left_sub, left_zero, insideJump] at hd ⊢
  linarith only [hd]

def innerInteraction (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) (x : ℝ) :=
  x * fraction M β R r * ((nearWeight M β R r - mix M β R r) * dropSq M β r (r+1) -
    dot β (insideJump M β r) (innerPart M β s R r (nearError M β s R r)))

theorem projected_mixed (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r < R) (hy : y = 0 ∨ r + 4 ≤ R) :
    dot β (innerPart M β s R r (oddError M β s R r))
      (innerPart M β s R r (combinedError M β s R r x y)) =
      innerInteraction M β s R r x := by
  rw [(inner_jumps M β hs (by omega) hR).2, inner_combined M β x y hs hr hR hy,
    left_sub, left_zero, left_scale, right_scale, right_add, right_scale,
    ← energy, innerInteraction, show energy β (insideJump M β r) =
      dropSq M β r (r+1) from rfl]
  ring

theorem project_pair (β : ℝ) {a b : ℕ} (h : a ≤ b) (f g : Obs M) :
    dot β (inc M β s R a b f) g =
      dot β (inc M β s R a b f) (inc M β s R a b g) := by
  rw [inc_swap, inc_swap, inc_twice β h]

/-- The signed mixed term in (31b), with the entire outer response left
in the original common law. Neither piece is estimated by its absolute value. -/
theorem mixed_layers (M : ℕ) [NeZero M] (β x y : ℝ) (hs : evenSite s r)
    (hr : s < r) (hR : r < R) (hy : y = 0 ∨ r + 4 ≤ R) :
    let out := inc M β s R (r+1) (r+4)
    interaction M β s R r x y = innerInteraction M β s R r x +
      dot β (out (oddError M β s R r)) (out (combinedError M β s R r x y)) := by
  intro out
  have h : interaction M β s R r x y =
      dot β (edge M β s R r (oddError M β s R r)) (combinedError M β s R r x y) := by
    rw [odd_fixed M β hs (by omega) hR.le, combinedError, right_add, right_scale,
      right_scale, interaction]
  rw [h, edge, inc_split β (r+1), left_add, project_pair β (by omega : r ≤ r+1),
    project_pair β (by omega : r+1 ≤ r+4), ← projected_mixed M β x y hs hr hR hy]
  rfl

/-! ## Separate evaluation of the two signed terms in equation (12) -/

theorem test_record (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hR : r ≤ R)
    (g : Obs M) :
    dot β (oddError M β s R r) (edge M β s R r g) =
      dot β (oddError M β s R r) g := by
  rw [edge, ← inc_swap]
  exact congrArg (fun f ↦ dot β f g) (odd_fixed M β hs hr hR)

theorem test_odd_reading (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    dot β (oddError M β s R r) (oddReading M β s R r) =
      energy β (oddError M β s R r) := by
  have h : oddReading M β s R r =
      oddError M β s R r + fraction M β R r • jump M β R r := by
    rw [oddError, sub_add_cancel]
    rfl
  rw [h, right_add, right_scale, odd_normal M β hs hr hR, mul_zero, add_zero]
  rfl

theorem response_left (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r ≤ R) :
    dot β (oddError M β s R r) (oldError M β s R r) =
      dot β (oddError M β s R r) (response M β s R r r) -
        mix M β R r * energy β (oddError M β s R r) := by
  have h := congrArg (dot β (oddError M β s R r)) (fit_left M β hs hr hR)
  have hh : fromLeft M β s R r = jump M β R r - response M β s R r r := by
    rw [fromLeft, charge, edge, inc_even, noise, map_sub]
    exact congrArg (fun g ↦ g - response M β s R r r)
      (record_cube (M := M) β hs hr hR le_rfl)
  rw [right_add, hh, right_sub, odd_normal M β hs hr hR, test_record β hs hr hR,
    right_scale, right_sub, odd_normal M β hs hr hR, test_odd_reading M β hs hr hR] at h
  linarith only [h]

theorem response_right (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r)
    (hr : 1 ≤ r) (hR : r + 4 ≤ R) :
    dot β (oddError M β s R r) (oldError M β s R (r+4)) =
      dot β (oddError M β s R r) (response M β s R r (r+4)) -
        (1-mix M β R (r+4)) * energy β (oddError M β s R r) := by
  have h := congrArg (dot β (oddError M β s R r)) (fit_right M β hs hR)
  have hh : fromRight M β s R r = 0 - response M β s R r (r+4) := by
    rw [fromRight, charge, edge, inc_even, noise, map_sub]
    exact congrArg (fun g ↦ g - response M β s R r (r+4))
      (record_next_cube (M := M) (R := R) β hs)
  have hu : r ≤ R := by omega
  rw [right_add, hh, right_sub, right_zero, test_record β hs hr hu,
    right_sub, right_zero, right_scale, test_odd_reading M β hs hr hu] at h
  linarith only [h]

end

end Aperanton.TheSignedWilsonCollarInteractionAndItsPhysicalLoad4D
