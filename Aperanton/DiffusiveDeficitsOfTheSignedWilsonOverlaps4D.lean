import Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Diffusive tests of the signed overlaps at a pinned Wilson trial

P is a conditional redraw on a space with an auxiliary choice of update.
Q forgets that choice. For x and y in Q, assume that the first m redraw
moments across a band all equal their initial pairing. Two orthogonal
reflections and a fourth moment give a multiplicative comparison of the
squared mismatch at diffusive time with the initial mismatch. There is
no additive tail even for nearly aligned inputs. Apply it to the signed
arrivals and suffixes of SignedSlowOverlapsAtAPinnedWilsonTrial4D.

The band law, masks, disintegration, finite propagation and any physical
estimate of the remaining autocorrelations are discussed in the note.
-/

namespace Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D

open MeasureTheory
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A reflection in the range of each projection, in order. -/
def orbit (U : E ≃ₗᵢ[ℝ] E) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | n + 1 => U.trans (orbit U n)

theorem orbit_add (U : E ≃ₗᵢ[ℝ] E) (j m : ℕ) (x : E) :
    orbit U (j + m) x = orbit U j (orbit U m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih (U x)

/-- Equal short distances control all longer ones by translation. -/
theorem distance_growth {m : ℕ} (hm : 0 < m) (U : E ≃ₗᵢ[ℝ] E) (x y : E)
    (h : ∀ i ≤ m, ‖orbit U i x - y‖ = ‖x - y‖) (j : ℕ) :
    (m : ℝ) * ‖orbit U j x - y‖ ≤ (m + 2 * (j : ℝ)) * ‖x - y‖ := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ m
    · rw [h j hj]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (norm_nonneg _)
    let i := j - m
    have hi : i + m = j := by unfold i; omega
    have he : ‖orbit U j x - orbit U i x‖ ≤ 2 * ‖x - y‖ := by
      rw [← hi, orbit_add, ← map_sub, LinearIsometryEquiv.norm_map]
      exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_eq
        (by rw [h m le_rfl, norm_sub_rev y x, two_mul])
    have hh := ih i (by omega)
    have ht := (norm_sub_le_norm_sub_add_norm_sub (orbit U j x) (orbit U i x) y).trans
      (add_le_add he le_rfl)
    have hc : (j : ℝ) = i + (m : ℝ) := by exact_mod_cast hi.symm
    refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans ?_
    rw [hc]
    linarith only [hh]

theorem distance_fourth {m : ℕ} (hm : 0 < m) (U : E ≃ₗᵢ[ℝ] E) (x y : E)
    (h : ∀ i ≤ m, ‖orbit U i x - y‖ = ‖x - y‖) (j : ℕ) :
    (m : ℝ) ^ 4 * ‖orbit U j x - y‖ ^ 2 ≤
      ((m : ℝ) ^ 4 + 8 * (j : ℝ) ^ 4) * ‖x - y‖ ^ 2 := by
  by_cases hj : j ≤ m
  · rw [h j hj]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  have h₁ : (m : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_ge hj
  have h₂ := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m) h₁ 2
  have hc : (m : ℝ)^2 * (m + 2 * (j : ℝ))^2 ≤ (m : ℝ)^4 + 8 * (j : ℝ)^4 := by
    have ht := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (m : ℝ)^2 * (j : ℝ))
    linarith only [ht, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (j : ℝ))]
  have hd := pow_le_pow_left₀ (by positivity) (distance_growth hm U x y h j) 2
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (m : ℝ)),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x - y‖)]

variable (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

def turn := Q.reflection.trans P.reflection

def redraw (x : E) := Q.starProjection (P.starProjection x)

theorem redraw_mem {x : E} (hx : x ∈ Q) (t : ℕ) : (redraw P Q)^[t] x ∈ Q := by
  cases t with
  | zero => exact hx
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact Q.starProjection_apply_mem _

theorem turn_step {x : E} (hx : x ∈ Q) :
    turn P Q x + (turn P Q).symm x = (4 : ℝ) • redraw P Q x - (2 : ℝ) • x := by
  change P.reflection (Q.reflection x) + Q.reflection.symm (P.reflection.symm x) = _
  rw [Submodule.reflection_mem_subspace_eq_self hx, Submodule.reflection_symm,
    Submodule.reflection_symm, Submodule.reflection_apply (K := Q),
    add_sub_cancel, Submodule.reflection_apply, two_smul, map_sub, two_smul, map_add,
    Submodule.starProjection_eq_self_iff.mpr hx]
  unfold redraw
  rw [show (4 : ℝ) = 2 + 2 by norm_num, add_smul, two_smul, two_smul]
  abel

/-- Reflected lazy walk on distances from zero. -/
def cross (x y : E) (t j : ℕ) : ℝ := ⟪orbit (turn P Q) j ((redraw P Q)^[t] x), y⟫_ℝ

theorem boundary {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) (t : ℕ) :
    2 * cross P Q x y (t + 1) 0 = cross P Q x y t 0 + cross P Q x y t 1 := by
  have h := redraw_mem P Q hx t
  simp only [cross, Function.iterate_succ_apply', orbit,
    show ∀ z : E, (LinearIsometryEquiv.refl ℝ E) z = z from fun _ ↦ rfl,
    LinearIsometryEquiv.trans_apply, turn, Submodule.reflection_mem_subspace_eq_self h,
    redraw, Q.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy]
  rw [Submodule.reflection_apply, two_smul, inner_sub_left, inner_add_left]
  ring

theorem interior {x : E} (hx : x ∈ Q) (y : E) (t j : ℕ) :
    4 * cross P Q x y (t + 1) (j + 1) =
      cross P Q x y t j + 2 * cross P Q x y t (j + 1) + cross P Q x y t (j + 2) := by
  have he := congrArg (fun a ↦ ⟪orbit (turn P Q) (j + 1) a, y⟫_ℝ)
    (turn_step P Q (redraw_mem P Q hx t))
  rw [map_add, inner_add_left, map_sub, map_smul, map_smul, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left] at he
  have hu (a : E) : orbit (turn P Q) (j + 1) ((turn P Q).symm a) =
      orbit (turn P Q) j a := by
    rw [orbit, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hu] at he
  unfold cross
  rw [Function.iterate_succ_apply', show ∀ a : E, orbit (turn P Q) (j + 2) a =
    orbit (turn P Q) (j + 1) (turn P Q a) from fun _ ↦ rfl]
  linarith only [he]

/-- The finite speed hypothesis for the physical kernel only involves
ordinary redraw powers. It gives exactly the same cross moments up to
that degree for the unitary orbit. -/
theorem short_cross {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {m : ℕ}
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    (j t : ℕ) (hj : t + j ≤ m) :
    cross P Q x y t j = ⟪x, y⟫_ℝ := by
  induction j using Nat.strong_induction_on generalizing t with
  | h j ih =>
    match j with
    | 0 => exact h _ (by omega)
    | 1 =>
      have h₀ : cross P Q x y t 0 = ⟪x, y⟫_ℝ := h _ (by omega)
      have h₁ : cross P Q x y (t + 1) 0 = ⟪x, y⟫_ℝ := h _ (by omega)
      linarith only [h₀, h₁, boundary P Q hx hy t]
    | j + 2 =>
      linarith only [interior P Q hx y t j, ih j (by omega) t (by omega),
        ih (j + 1) (by omega) t (by omega), ih (j + 1) (by omega) (t + 1) (by omega)]

/-- Fourth moment of the lazy walk, with the factor eight already applied. -/
def major (m t j : ℕ) : ℝ :=
  (m : ℝ) ^ 4 + 8 * (j : ℝ) ^ 4 + 24 * t * (j : ℝ) ^ 2 + 6 * (t : ℝ) ^ 2 - 2 * t

theorem major_zero (m t : ℕ) :
    2 * major m (t + 1) 0 = major m t 0 + major m t 1 := by
  unfold major
  push_cast
  ring

theorem major_step (m t j : ℕ) :
    4 * major m (t + 1) (j + 1) =
      major m t j + 2 * major m t (j + 1) + major m t (j + 2) := by
  unfold major
  push_cast
  ring

theorem comparison {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ) (t j : ℕ) :
    (m : ℝ) ^ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * cross P Q x y t j) ≤
      major m t j * ‖x - y‖ ^ 2 := by
  induction t generalizing j with
  | zero =>
    have hd (i : ℕ) (hi : i ≤ m) : ‖orbit (turn P Q) i x - y‖ = ‖x - y‖ := by
      have hc : ⟪orbit (turn P Q) i x, y⟫_ℝ = ⟪x, y⟫_ℝ :=
        short_cross P Q hx hy h i 0 (by omega)
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real, norm_sub_sq_real, LinearIsometryEquiv.norm_map, hc]
    have he := distance_fourth hm _ _ _ hd j
    rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map] at he
    simp only [major, cross, Function.iterate_zero_apply, Nat.cast_zero]
    linarith only [he]
  | succ t ih =>
    cases j with
    | zero =>
      linarith only [ih 0, ih 1, congrArg (fun a ↦ a * ‖x - y‖ ^ 2) (major_zero m t),
        congrArg (fun a ↦ (m : ℝ) ^ 4 * a) (boundary P Q hx hy t)]
    | succ j =>
      linarith only [ih j, ih (j + 1), ih (j + 2),
        congrArg (fun a ↦ a * ‖x - y‖ ^ 2) (major_step m t j),
        congrArg (fun a ↦ (m : ℝ) ^ 4 * a) (interior P Q hx y t j)]

theorem redraw_adjoint {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ⟪redraw P Q x, y⟫_ℝ = ⟪x, redraw P Q y⟫_ℝ := by
  unfold redraw
  rw [Q.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy,
    ← Q.inner_starProjection_left_eq_right x, Submodule.starProjection_eq_self_iff.mpr hx,
    P.inner_starProjection_left_eq_right]

theorem powers_adjoint {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) (s : ℕ) :
    ⟪(redraw P Q)^[s] x, y⟫_ℝ = ⟪x, (redraw P Q)^[s] y⟫_ℝ := by
  induction s generalizing y with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      redraw_adjoint P Q (redraw_mem P Q hx s) hy]
    exact ih (Q.starProjection_apply_mem _)

/-- A bound at time 2s has a symmetric interpretation at time s.
The last term is the signed mismatch of the two evolved endpoints. -/
theorem mismatch {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    {s : ℕ} {C : ℝ} (hc : major m (2 * s) 0 ≤ (m : ℝ) ^ 4 * C) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪(redraw P Q)^[s] x, (redraw P Q)^[s] y⟫_ℝ ≤
      C * ‖x - y‖ ^ 2 := by
  have hd : cross P Q x y (2 * s) 0 = ⟪(redraw P Q)^[s] x, (redraw P Q)^[s] y⟫_ℝ := by
    change ⟪(redraw P Q)^[2 * s] x, y⟫_ℝ = _
    rw [two_mul, Function.iterate_add_apply]
    exact powers_adjoint P Q (redraw_mem P Q hx s) hy s
  have hh := comparison P Q hx hy hm h (2 * s) 0
  rw [hd] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m : ℝ) ^ 4)
  exact hh.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (mul_assoc _ _ _))

theorem time_price {s m : ℕ} (hs : 32 * s ≤ m ^ 2) :
    major m (2 * s) 0 ≤ (m : ℝ) ^ 4 * (131 / 128) := by
  have ht : 32 * (s : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hs
  unfold major
  push_cast
  linarith only [pow_le_pow_left₀ (by positivity) ht 2, Nat.cast_nonneg (α := ℝ) s]

theorem redraw_scale (x : E) (r : ℝ) (s : ℕ) :
    (redraw P Q)^[s] (r • x) = r • (redraw P Q)^[s] x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [redraw, map_smul]

/-- An estimate on the actual signed correlation, with both physical
endpoints of norm at most one. Zero endpoints are included. -/
theorem signed_correlation {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    {s : ℕ} {C : ℝ} (hC : 1 ≤ C) (hc : major m (2 * s) 0 ≤ (m : ℝ) ^ 4 * C) :
    |C * ⟪x, y⟫_ℝ - ⟪(redraw P Q)^[s] x, (redraw P Q)^[s] y⟫_ℝ| ≤ C - 1 := by
  have h₁ := mismatch P Q hx hy hm h hc
  have h₂ := mismatch P Q hx (Q.neg_mem hy) hm
    (fun i hi ↦ by rw [inner_neg_right, inner_neg_right, h i hi]) hc
  have he : (redraw P Q)^[s] (-y) = -(redraw P Q)^[s] y := by
    simpa using redraw_scale P Q y (-1) s
  rw [norm_sub_sq_real] at h₁ h₂
  rw [he, inner_neg_right, inner_neg_right, norm_neg] at h₂
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nx 2)
    (sub_nonneg.mpr hC)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ny 2)
    (sub_nonneg.mpr hC)
  exact abs_le.mpr ⟨by linarith only [h₂, ha, hb], by linarith only [h₁, ha, hb]⟩

/-- Slotwise signed arrival normalized before the mask, with a suffix
of norm at most one. The heat losses can be taken on just the arrival.
The inequality also keeps the mass lost to the mask. -/
theorem arrival_loss {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    {s : ℕ} {C : ℝ} (hC : 1 ≤ C) (hc : major m (2 * s) 0 ≤ (m : ℝ) ^ 4 * C) :
    1 - ‖(redraw P Q)^[s] x‖ ^ 2 ≤ C * (1 - ⟪x, y⟫_ℝ ^ 2) := by
  let a := ⟪x, y⟫_ℝ
  have hs := mismatch P Q hx (Q.smul_mem a hy) hm
    (fun i hi ↦ by rw [real_inner_smul_right, real_inner_smul_right, h i hi]) hc
  rw [norm_sub_sq_real, real_inner_smul_right, redraw_scale, real_inner_smul_right] at hs
  have ht : ‖(redraw P Q)^[s] y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    clear hs hc
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (Q.norm_starProjection_apply_le _).trans
        ((P.norm_starProjection_apply_le _).trans ih)
  have hv := sq_nonneg ‖(redraw P Q)^[s] x - a • (redraw P Q)^[s] y‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at hv
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  have hn : a ^ 2 * ‖y‖ ^ 2 ≤ a ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ny 2)
      (sq_nonneg a)
  change 1 - _ ≤ C * (1 - a ^ 2)
  change _ ≤ C * (‖x‖ ^ 2 - 2 * (a * a) + _) at hs
  linarith only [hs, hv, hn, mul_le_mul_of_nonneg_left ht (sq_nonneg a),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hC),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nx 2) (sub_nonneg.mpr hC)]

/-- Heat loss of the actual arrival gives a lower bound for the
normalized deficit in the root's loss hypothesis. -/
theorem deficit {x y : E} (hx : x ∈ Q) (hy : y ∈ Q)
    (nx : ‖x‖ ≤ 1) (ny : ‖y‖ ≤ 1) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    {s : ℕ} (hs : 32 * s ≤ m ^ 2) {a r : ℝ} (ha : a = r * ⟪x, y⟫_ℝ) :
    a ^ 2 ≤ (1 - 128 / 131 * (1 - ‖(redraw P Q)^[s] x‖ ^ 2)) * r ^ 2 := by
  have hl := arrival_loss P Q hx hy nx ny hm h (by norm_num : (1 : ℝ) ≤ 131 / 128)
    (time_price hs)
  rw [ha, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (sq_nonneg _)

/-- Test both compressed coordinates at once. For the truncated
polynomial give every degree weight one. The fast coordinate is paired
against the backwards shift of its line. -/
theorem two_coordinate_loss {x u v : E} (hx : x ∈ Q) (hu : u ∈ Q) (hv : v ∈ Q)
    (nx : ‖x‖ ≤ 1) (row : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 ≤ a ^ 2 + b ^ 2)
    {m : ℕ} (hm : 0 < m) {s : ℕ} (hs : 32 * s ≤ m ^ 2)
    (h₁ : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, u⟫_ℝ = ⟪x, u⟫_ℝ)
    (h₂ : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, v⟫_ℝ = ⟪x, v⟫_ℝ) :
    ⟪x, u⟫_ℝ ^ 2 + ⟪x, v⟫_ℝ ^ 2 ≤
      1 - 128 / 131 * (1 - ‖(redraw P Q)^[s] x‖ ^ 2) := by
  let a := ⟪x, u⟫_ℝ
  let b := ⟪x, v⟫_ℝ
  let w := a • u + b • v
  have hw : w ∈ Q := Q.add_mem (Q.smul_mem _ hu) (Q.smul_mem _ hv)
  have hh : ⟪x, w⟫_ℝ = a ^ 2 + b ^ 2 := by
    unfold w a b
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hn : ‖w‖ ^ 2 ≤ a ^ 2 + b ^ 2 := row a b
  have hp (i : ℕ) (hi : i ≤ m) :
      ⟪(redraw P Q)^[i] x, w⟫_ℝ = ⟪x, w⟫_ℝ := by
    unfold w
    simp only [inner_add_right, real_inner_smul_right, h₁ i hi, h₂ i hi]
  have hd := mismatch P Q hx hw hm hp (time_price hs)
  rw [norm_sub_sq_real, hh] at hd
  have ht : ‖(redraw P Q)^[s] w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    clear hs hd
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (Q.norm_starProjection_apply_le _).trans
        ((P.norm_starProjection_apply_le _).trans ih)
  have hb := sq_nonneg ‖(redraw P Q)^[s] x - (redraw P Q)^[s] w‖
  rw [norm_sub_sq_real] at hb
  change a ^ 2 + b ^ 2 ≤ _
  linarith only [hn, hd, ht, hb, pow_le_pow_left₀ (norm_nonneg _) nx 2]

/-- The row assumption is stable under passing from the original wall
norm to an indicator-restricted band norm. No post-mask orthogonality
is needed. -/
theorem row_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : E →ₗ[ℝ] F) (hj : ∀ z, ‖J z‖ ≤ ‖z‖)
    {u v : E} (nu : ‖u‖ ≤ 1) (nv : ‖v‖ ≤ 1) (huv : ⟪u, v⟫_ℝ = 0) (a b : ℝ) :
    ‖a • J u + b • J v‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
  rw [← map_smul, ← map_smul, ← map_add]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hj _) 2).trans ?_
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nu 2)
    (sq_nonneg a), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nv 2)
    (sq_nonneg b)]

/-- Locality in support classes implies finite propagation of the tested
moments. The classes need not be nested or finite dimensional. -/
theorem moments_of_locality (V : ℕ → Set E) {x y : E} {m : ℕ}
    (hx : x ∈ V 0)
    (expand : ∀ j < m, ∀ z ∈ V j, redraw P Q z ∈ V (j + 1))
    (separate : ∀ j < m, ∀ z ∈ V j, ⟪redraw P Q z, y⟫_ℝ = ⟪z, y⟫_ℝ)
    (i : ℕ) (hi : i ≤ m) :
    ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  suffices (redraw P Q)^[i] x ∈ V i ∧ ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ from
    this.2
  induction i with
  | zero => exact ⟨hx, rfl⟩
  | succ i ih =>
    obtain ⟨ha, hb⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨expand i hi _ ha, (separate i hi _ ha).trans hb⟩

/-- Norms here are in the original walls. Use the two-coordinate bound
at each nonzero input and zero output at a zero input. -/
theorem signed_product (n : ℕ) (x y : ℕ → E) (d : ℕ → ℝ)
    (keep : ∀ j < n, ⟪x j, y j⟫_ℝ = ⟪x (j + 1), y (j + 1)⟫_ℝ)
    (hd : ∀ j < n, d j ≤ 1)
    (step : ∀ j < n, ‖x (j + 1)‖ ^ 2 ≤ (1 - 128 / 131 * d j) * ‖x j‖ ^ 2) :
    ⟪x 0, y 0⟫_ℝ ^ 2 ≤ ‖x 0‖ ^ 2 * ‖y n‖ ^ 2 *
      ∏ j ∈ Finset.range n, (1 - 128 / 131 * d j) := by
  have h : ⟪x 0, y 0⟫_ℝ = ⟪x n, y n⟫_ℝ ∧
      ‖x n‖ ^ 2 ≤ ‖x 0‖ ^ 2 * ∏ j ∈ Finset.range n, (1 - 128 / 131 * d j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨he, hh⟩ := ih (fun j hj ↦ keep j (by omega)) (fun j hj ↦ hd j (by omega))
        (fun j hj ↦ step j (by omega))
      have hm := Nat.lt_succ_self n
      refine ⟨he.trans (keep n hm), (step n hm).trans ?_⟩
      rw [Finset.prod_range_succ, ← mul_assoc, mul_comm _ (1 - 128 / 131 * d n)]
      exact mul_le_mul_of_nonneg_left hh (by linarith only [hd n hm])
  rw [h.1]
  exact Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D.endpoint h.2 le_rfl

/-- Moment filtering with signed coefficients. The residual after an
optimal finite prediction is one example. -/
def test (x : E) (I : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ i ∈ I, c i • (redraw P Q)^[i] x

theorem test_pair {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) {m : ℕ}
    (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ)
    (I J : Finset ℕ) (c d : ℕ → ℝ)
    (hc : ∑ i ∈ I, c i = 1) (hd : ∑ j ∈ J, d j = 1)
    (room : ∀ i ∈ I, ∀ j ∈ J, i + j ≤ m) :
    ⟪test P Q x I c, test P Q y J d⟫_ℝ = ⟪x, y⟫_ℝ := by
  unfold test
  rw [sum_inner]
  trans ∑ i ∈ I, c i * ⟪x, y⟫_ℝ
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    congr 1
    trans ∑ j ∈ J, d j * ⟪x, y⟫_ℝ
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [real_inner_smul_right, ← powers_adjoint P Q (redraw_mem P Q hx i) hy j,
        ← Function.iterate_add_apply, add_comm j i, h _ (room i hi j hj)]
    rw [← Finset.sum_mul, hd, one_mul]
  rw [← Finset.sum_mul, hc, one_mul]

/-- The cost only needs the original signed autocorrelations through
twice the degree. No orthogonality across different slots is assumed. -/
theorem test_energy {x : E} (hx : x ∈ Q) (I : Finset ℕ) (c : ℕ → ℝ) :
    ‖test P Q x I c‖ ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * ⟪(redraw P Q)^[i + j] x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, test, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    ← powers_adjoint P Q (redraw_mem P Q hx i) hx j,
    ← Function.iterate_add_apply, add_comm j i, mul_assoc]

/-- Filtering can be applied before testing either coordinate. This
version allows a joint row bound in a restricted norm. -/
theorem coordinate_bound (x u v : E)
    (row : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 ≤ a ^ 2 + b ^ 2) :
    ⟪x, u⟫_ℝ ^ 2 + ⟪x, v⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  let a := ⟪x, u⟫_ℝ
  let b := ⟪x, v⟫_ℝ
  have ht := sq_nonneg ‖x - (a • u + b • v)‖
  rw [norm_sub_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right] at ht
  change a ^ 2 + b ^ 2 ≤ _
  change 0 ≤ ‖x‖ ^ 2 - 2 * (a * a + b * b) + _ at ht
  linarith only [ht, row a b]

/-- The input is normalized before restricting the measure. A single
finite moment witness applies to both output coordinates. -/
theorem filtered_coordinates {x u v : E}
    (row : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 ≤ a ^ 2 + b ^ 2)
    (hx : x ∈ Q) {m : ℕ}
    (h₁ : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, u⟫_ℝ = ⟪x, u⟫_ℝ)
    (h₂ : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, v⟫_ℝ = ⟪x, v⟫_ℝ)
    (I : Finset ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ I, c i = 1) (hi : ∀ i ∈ I, i ≤ m) :
    ⟪x, u⟫_ℝ ^ 2 + ⟪x, v⟫_ℝ ^ 2 ≤
      ∑ i ∈ I, ∑ j ∈ I, c i * c j * ⟪(redraw P Q)^[i + j] x, x⟫_ℝ := by
  have ht (y : E) (h : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ) :
      ⟪test P Q x I c, y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [test, sum_inner]
    trans ∑ i ∈ I, c i * ⟪x, y⟫_ℝ
    · refine Finset.sum_congr rfl fun i hi' ↦ ?_
      rw [real_inner_smul_left, h _ (hi _ hi')]
    rw [← Finset.sum_mul, hc, one_mul]
  have hs := coordinate_bound (test P Q x I c) u v row
  rwa [ht u h₁, ht v h₂, test_energy P Q hx] at hs

/-- Every normalized vector preserving the m moments certifies a
lower bound on all filters. Conversely the normalized least residual
preserves them. This implication transfers the diffusive estimate to
the least residual, including a singular moment matrix. -/
theorem optimal_residual {x z : E} (hx : x ∈ Q) (hz : z ∈ Q)
    {m : ℕ} (hm : 0 < m) {s : ℕ} (hs : 32 * s ≤ m ^ 2)
    (proj : ∀ i ≤ m, ⟪(redraw P Q)^[i] x, z⟫_ℝ = ‖z‖ ^ 2) :
    ‖z‖ ^ 2 ≤ ‖x‖ ^ 2 - 128 / 131 * (‖x‖ ^ 2 - ‖(redraw P Q)^[s] x‖ ^ 2) := by
  have hh : ⟪x, z⟫_ℝ = ‖z‖ ^ 2 := proj 0 (Nat.zero_le _)
  have hd := mismatch P Q hx hz hm (fun i hi ↦ (proj i hi).trans hh.symm) (time_price hs)
  rw [norm_sub_sq_real, hh] at hd
  have ht : ‖(redraw P Q)^[s] z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    clear hs hd
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (Q.norm_starProjection_apply_le _).trans
        ((P.norm_starProjection_apply_le _).trans ih)
  have hb := sq_nonneg ‖(redraw P Q)^[s] x - (redraw P Q)^[s] z‖
  rw [norm_sub_sq_real] at hb
  linarith only [hd, ht, hb]

/-- The two output lines can use a common space of differences. This
lets a test on one line subtract differences from the other line. -/
def differences {ι : Type*} (f : ι → E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun p : ι × Fin (k + 1) ↦
    (redraw P Q)^[p.2.val] (f p.1) - f p.1))

variable {ι κ : Type*}

theorem difference_mem (f : ι → E) {k i : ℕ} (hi : i ≤ k) (a : ι) :
    (redraw P Q)^[i] (f a) - f a ∈ differences P Q f k :=
  Submodule.subset_span ⟨(a, ⟨i, Nat.lt_succ_of_le hi⟩), rfl⟩

theorem orthogonal_differences (f : ι → E) (k : ℕ) (x : E)
    (h : ∀ a i, i ≤ k → ⟪(redraw P Q)^[i] (f a), x⟫_ℝ = ⟪f a, x⟫_ℝ) :
    x ∈ (differences P Q f k)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a, i⟩, rfl⟩ := hz
    dsimp
    rw [inner_sub_left, h a i.val (Nat.le_of_lt_succ i.isLt), sub_self]
  | zero => exact inner_zero_left _
  | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => rw [real_inner_smul_left, h₁, mul_zero]

variable [Finite ι] [Finite κ]

theorem differences_finite (f : ι → E) (k : ℕ) :
    FiniteDimensional ℝ (differences P Q f k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

attribute [local instance] differences_finite

def residual (f : ι → E) (k : ℕ) (x : E) := (differences P Q f k)ᗮ.starProjection x

theorem residual_difference (f : ι → E) (k : ℕ) (x : E) :
    x - residual P Q f k x ∈ differences P Q f k := by
  rw [residual, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ _

theorem residual_min (f : ι → E) (k : ℕ) (x z : E) (hz : x - z ∈ differences P Q f k) :
    ‖residual P Q f k x‖ ≤ ‖z‖ := by
  let w := residual P Q f k x
  have hw : w ∈ (differences P Q f k)ᗮ := Submodule.starProjection_apply_mem _ _
  have hd := (differences P Q f k).sub_mem (residual_difference P Q f k x) hz
  rw [sub_sub_sub_cancel_left] at hd
  have he := (Submodule.mem_orthogonal _ _).mp hw _ hd
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖w‖ ^ 2 ≤ ‖z‖ ^ 2
  have hh := norm_add_sq_real (z - w) w
  rw [sub_add_cancel, he, mul_zero, add_zero] at hh
  exact hh.symm ▸ le_add_of_nonneg_left (sq_nonneg _)

theorem residual_unchanged (f : ι → E) (k : ℕ) {x z : E}
    (hz : z ∈ (differences P Q f k)ᗮ) :
    ⟪residual P Q f k x, z⟫_ℝ = ⟪x, z⟫_ℝ := by
  have he := (Submodule.mem_orthogonal _ _).mp hz _ (residual_difference P Q f k x)
  exact (sub_eq_zero.mp ((inner_sub_left ..).symm.trans he)).symm

theorem residual_heat (f : ι → E) (hf : ∀ a, f a ∈ Q) (a : ι)
    {m : ℕ} (hm : 0 < m) {s : ℕ} (hs : 32 * s ≤ m ^ 2) :
    ‖residual P Q f m (f a)‖ ^ 2 ≤
      ‖f a‖ ^ 2 - 128 / 131 * (‖f a‖ ^ 2 - ‖(redraw P Q)^[s] (f a)‖ ^ 2) := by
  let z := residual P Q f m (f a)
  have hz : z ∈ (differences P Q f m)ᗮ := Submodule.starProjection_apply_mem _ _
  have hd : differences P Q f m ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b, i⟩, rfl⟩
    exact Q.sub_mem (redraw_mem P Q (hf b) _) (hf b)
  have hq := Q.sub_mem (hf a) (hd (residual_difference P Q f m (f a)))
  rw [sub_sub_cancel] at hq
  refine optimal_residual P Q (hf a) hq hm hs ?_
  intro i hi
  have he := (Submodule.mem_orthogonal _ _).mp hz _ (difference_mem P Q f hi a)
  rw [inner_sub_left] at he
  exact (sub_eq_zero.mp he).trans ((residual_unchanged P Q f m hz).symm.trans
    (real_inner_self_eq_norm_sq z))

/-- Split the propagation distance arbitrarily. The residuals minimize
the norms on their affine spaces while keeping every cross pairing. -/
theorem residual_pair (f : ι → E) (g : κ → E) (hf : ∀ a, f a ∈ Q) (hg : ∀ b, g b ∈ Q)
    {k l m : ℕ} (room : k + l ≤ m)
    (h : ∀ a b i, i ≤ m → ⟪(redraw P Q)^[i] (f a), g b⟫_ℝ = ⟪f a, g b⟫_ℝ)
    (a : ι) (b : κ) :
    ⟪residual P Q f k (f a), residual P Q g l (g b)⟫_ℝ = ⟪f a, g b⟫_ℝ := by
  have hp (b : κ) (j : ℕ) (hj : j ≤ l) :
      ⟪(redraw P Q)^[j] (g b), residual P Q f k (f a)⟫_ℝ = ⟪g b, f a⟫_ℝ := by
    have hz : (redraw P Q)^[j] (g b) ∈ (differences P Q f k)ᗮ := by
      apply orthogonal_differences
      intro c i hi
      rw [← powers_adjoint P Q (redraw_mem P Q (hf c) i) (hg b) j,
        ← Function.iterate_add_apply, h c b _ (by omega),
        ← powers_adjoint P Q (hf c) (hg b) j, h c b _ (by omega)]
    rw [real_inner_comm, residual_unchanged P Q f k hz,
      ← powers_adjoint P Q (hf a) (hg b) j, h a b _ (by omega), real_inner_comm]
  have hz : residual P Q f k (f a) ∈ (differences P Q g l)ᗮ := by
    apply orthogonal_differences
    intro c i hi
    exact (hp c i hi).trans (hp c 0 (Nat.zero_le _)).symm
  rw [real_inner_comm, residual_unchanged P Q g l hz]
  exact (hp b 0 (Nat.zero_le _)).trans (real_inner_comm _ _)

/-- The two-by-two Gram test, including the off-diagonal term. -/
theorem joint_gram (x u v : E) (a b : ℝ) :
    (a * ⟪x, u⟫_ℝ + b * ⟪x, v⟫_ℝ) ^ 2 ≤ ‖x‖ ^ 2 *
      (a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x (a • u + b • v)) 2
  rw [sq_abs, mul_pow, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at he
  convert he using 1
  ring

/-- Convert the common Gram estimate to a retention factor, for any
slot weight r. L may be any upper bound on the largest eigenvalue
of the weighted two-by-two matrix. -/
theorem gram_price {a b r L A : ℝ}
    (h : ∀ p q : ℝ, (p * a + q * (r * b)) ^ 2 ≤ A * (L * (p ^ 2 + q ^ 2))) :
    a ^ 2 + (r * b) ^ 2 ≤ A * L := by
  have hp := h a (r * b)
  rw [← sq a, ← sq (r * b), ← mul_assoc] at hp
  have hn : 0 ≤ A * L := by simpa using (sq_nonneg _).trans (h 1 0)
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg (r * b))).eq_or_lt with hz | hz
  · exact hz ▸ hn
  · exact le_of_mul_le_mul_right (by rwa [← sq]) hz

/-- Chebyshev pair (T_n, U_{n-1}) with U_{-1} = 0. -/
def pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => (x * (pair x n).1 + (x ^ 2 - 1) * (pair x n).2,
              (pair x n).1 + x * (pair x n).2)

theorem pair_identity (x : ℝ) (n : ℕ) :
    (pair x n).1 ^ 2 + (1 - x ^ 2) * (pair x n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pair]
    dsimp only
    linarith only [ih]

theorem pair_growth {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 + (n : ℝ) ^ 2 * (x - 1) ≤ (pair x n).1 ∧ (n : ℝ) ≤ (pair x n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have ha := mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hx)
    have hb : 0 ≤ (pair x n).2 := (Nat.cast_nonneg n).trans ih.2
    have hc : 1 ≤ (pair x n).1 := by linarith only [ih.1, ha]
    rw [pair]
    dsimp only
    push_cast
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hx),
        mul_nonneg (sq_nonneg (x - 1)) hb, mul_le_mul_of_nonneg_left ih.2 (sub_nonneg.mpr hx)]
    · linarith only [hc, ih.2, le_mul_of_one_le_left hb hx]

theorem pair_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    (pair x n).1 ≤ (pair y n).1 ∧ (pair x n).2 ≤ (pair y n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have hp : 0 ≤ x := by linarith
    have ht := (Nat.cast_nonneg n).trans (pair_growth hx n).2
    have hu : 0 ≤ (pair x n).1 := le_trans
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)))
      (pair_growth hx n).1
    rw [pair, pair]
    dsimp only
    exact ⟨add_le_add (mul_le_mul hxy ih.1 hu (hp.trans hxy))
      (mul_le_mul (sub_le_sub_right (pow_le_pow_left₀ hp hxy 2) 1) ih.2 ht
        (by nlinarith)), add_le_add ih.1 (mul_le_mul hxy ih.2 ht (hp.trans hxy))⟩

/-- Scalar multiplier at kernel eigenvalue t in [0,1]. The shifted
stop interval is [-1,1] and its outer endpoint corresponds to loss
1 / m² when a = 1 + 2 / (m² - 1). -/
def filterValue (a : ℝ) (m : ℕ) (t : ℝ) :=
  (pair ((a + 1) * t - 1) m).1 / (pair a m).1

theorem filter_one (a : ℝ) (ha : 1 ≤ a) (m : ℕ) : filterValue a m 1 = 1 := by
  have h : 0 < (pair a m).1 := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)))
    (pair_growth ha m).1
  rw [filterValue, mul_one, add_sub_cancel_right, div_self h.ne']

theorem filter_bound {a t : ℝ} {m : ℕ} (ha : 1 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : 2 ≤ (m : ℝ) ^ 2 * (a - 1)) :
    filterValue a m t ^ 2 ≤ 1 ∧
    ((a + 1) * t ≤ 2 → filterValue a m t ^ 2 ≤ 1 / 9) := by
  let z := (a + 1) * t - 1
  have h₁ : 3 ≤ (pair a m).1 := by linarith only [hm, (pair_growth ha m).1]
  have h₂ : 9 ≤ (pair a m).1 ^ 2 := by nlinarith
  have hz : -1 ≤ z := by unfold z; nlinarith
  have hz' : z ≤ a := by unfold z; nlinarith
  unfold filterValue
  rw [div_pow]
  change (pair z m).1 ^ 2 / (pair a m).1 ^ 2 ≤ _ ∧ _
  have hd : 0 < (pair a m).1 ^ 2 := by linarith
  by_cases h : z ≤ 1
  · have hv : (pair z m).1 ^ 2 ≤ 1 := by
      linarith only [pair_identity z m,
        mul_nonneg (show 0 ≤ 1 - z ^ 2 by nlinarith) (sq_nonneg (pair z m).2)]
    have hu : (pair z m).1 ^ 2 / (pair a m).1 ^ 2 ≤ 1 / 9 :=
      (div_le_iff₀ hd).mpr (by linarith)
    exact ⟨hu.trans (by norm_num), fun _ ↦ hu⟩
  · have hh := le_of_not_ge h
    have hp : 0 ≤ (pair z m).1 := le_trans
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hh)))
      (pair_growth hh m).1
    refine ⟨(div_le_one hd).mpr (pow_le_pow_left₀ hp (pair_mono hh hz' m).1 2), ?_⟩
    intro hf
    exact (h (by unfold z; linarith)).elim

/-- Integrate the filter bound against the actual scalar spectral
measure. Its total mass may already be less than one after masking. -/
theorem filtered_mass {μ : Measure ℝ} {f : ℝ → ℝ} {B : Set ℝ}
    (hi : Integrable (fun t ↦ f t ^ 2) μ) (hm : Integrable (fun _ ↦ (1 : ℝ)) μ)
    (hb : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hc : (∫ _t, (1 : ℝ) ∂μ) ≤ 1)
    (he : ∀ᵐ t ∂μ, f t ^ 2 ≤ 1 ∧ (t ∈ B → f t ^ 2 ≤ 1 / 9)) :
    (∫ t, f t ^ 2 ∂μ) ≤ 1 - 8 / 9 * ∫ t, B.indicator (fun _ ↦ (1 : ℝ)) t ∂μ := by
  have hp : ∀ᵐ t ∂μ, f t ^ 2 ≤ 1 - 8 / 9 * B.indicator (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [he] with t ht
    by_cases h : t ∈ B
    · rw [Set.indicator_of_mem h]
      linarith only [ht.2 h]
    · simpa [h] using ht.1
  have hu := MeasureTheory.integral_mono_ae hi (hm.sub (hb.const_mul (8 / 9))) hp
  simp only [Pi.sub_apply, MeasureTheory.integral_sub hm (hb.const_mul (8 / 9)),
    MeasureTheory.integral_const_mul] at hu
  exact hu.trans (by linarith only [hc])

end

end Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D
