import Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D

/-!
# Signed overlap deficits and the pinned Wilson comparison

This file proves the common pinned normalization, a conditional product
criterion for separated walls, parity propagation, the full transfer
inequality, the signed path product and both localized CG418 forms.
For a band with m internal walls the propagation length is m + 1.

Band.transfer_residual tests the whole masked transfer against its own
output before compression. Band.signed_deficit and Band.advance_heat
apply the resulting loss to the original wall norm. SignedReturn.both
uses one list of backward vectors for the two columns. comparison51
charges the two resulting products at the same localized trial.

The estimates are conditional on the specified realizations and prices.
In particular neither the physical size of the regular-sector loss nor
an ordinary exceptional-history bound is an axiom or conclusion here.
See DiffusiveDeficitsOfTheSignedWilsonOverlaps4D.md for the geometry.
-/

namespace Aperanton.PinnedWilsonDeficitComparison4D

open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option autoImplicit false

section Input

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Density after the ordinary and tilted masses have each been normalized. -/
def mixture (p q : ℝ) : ℝ := (p + q) / 2

def likelihoodInput (p q : ℝ) : ℝ := 2 * (q - p) / (p + q)

def correctionInput (p q centered : ℝ) : ℝ :=
  2 * p * centered / (p + q) - likelihoodInput p q

theorem trial_normalized (w T : Ω → ℝ)
    (iw : Integrable w μ) (it : Integrable (fun u ↦ w u * T u) μ)
    (ha : 0 < ∫ u, w u ∂μ) (hb : 0 < ∫ u, w u * T u ∂μ) :
    let a := ∫ u, w u ∂μ
    let b := ∫ u, w u * T u ∂μ
    (∫ u, mixture (w u / a) (w u * T u / b) ∂μ) = 1 := by
  intro a b
  unfold mixture
  rw [integral_div, integral_add (iw.div_const a) (it.div_const b), integral_div, integral_div]
  unfold a b
  rw [div_self ha.ne', div_self hb.ne']
  norm_num

/-- The raw field may already have been composed with a pinning map.
A constant score offset includes the original mixture centering. -/
theorem at_trial (w T X F : Ω → ℝ) (offset : ℝ)
    (pos : ∀ u, 0 < w u) (tilt : ∀ u, 0 < T u)
    (iw : Integrable w μ) (it : Integrable (fun u ↦ w u * T u) μ)
    (ix : Integrable (fun u ↦ w u * X u) μ)
    (iF : Integrable (fun u ↦ w u * F u) μ)
    (iFT : Integrable (fun u ↦ w u * (F u * T u)) μ)
    (iFX : Integrable (fun u ↦ w u * (F u * X u)) μ)
    (ha : 0 < ∫ u, w u ∂μ) (hb : 0 < ∫ u, w u * T u ∂μ) :
    let a := ∫ u, w u ∂μ
    let b := ∫ u, w u * T u ∂μ
    let x := ∫ u, w u * X u ∂μ
    let da := ∫ u, w u * F u ∂μ
    let db := ∫ u, w u * (F u * T u) ∂μ
    let dx := ∫ u, w u * (F u * X u) ∂μ
    let p := fun u ↦ w u / a
    let q := fun u ↦ w u * T u / b
    let score := fun u ↦ mixture (p u) (q u) * (F u - offset)
    let J := a * (a * db - b * da)
    (∫ u, score u * likelihoodInput (p u) (q u) ∂μ) = J / (a^2*b) ∧
    (∫ u, score u * correctionInput (p u) (q u) (X u - x/a) ∂μ) =
      (b * (a * dx - x * da) - J) / (a^2*b) := by
  intro a b x da db dx p q score J
  change 0 < a at ha
  change 0 < b at hb
  have hp (u : Ω) : 0 < p u + q u :=
    add_pos (div_pos (pos u) ha) (div_pos (mul_pos (pos u) (tilt u)) hb)
  let l := fun u ↦ (w u * (F u * T u) - w u * T u * offset) / b -
    (w u * F u - w u * offset) / a
  let g := fun u ↦ ((w u * (F u * X u) - w u * X u * offset) -
    (w u * F u - w u * offset) * (x / a)) / a
  have il : Integrable l μ :=
    ((iFT.sub' (it.mul_const offset)).div_const b).sub
      ((iF.sub' (iw.mul_const offset)).div_const a)
  have ig : Integrable g μ :=
    ((iFX.sub' (ix.mul_const offset)).sub' ((iF.sub' (iw.mul_const offset)).mul_const (x/a)))
      |>.div_const a
  have hl (u : Ω) : score u * likelihoodInput (p u) (q u) = l u := by
    have e : mixture (p u) (q u) * likelihoodInput (p u) (q u) = q u - p u := by
      unfold mixture likelihoodInput
      field_simp [(hp u).ne']
    unfold score
    rw [mul_right_comm, e]
    unfold l p q
    ring
  have hc (u : Ω) : score u * correctionInput (p u) (q u) (X u - x/a) = g u - l u := by
    have e : mixture (p u) (q u) * (2 * p u * (X u - x / a) / (p u + q u)) =
        p u * (X u - x/a) := by
      unfold mixture
      field_simp [(hp u).ne']
    rw [correctionInput, mul_sub, hl]
    unfold score
    rw [mul_right_comm, e]
    unfold p g
    ring
  have hl' : (∫ u, l u ∂μ) = J/(a^2*b) := by
    unfold l
    rw [integral_sub ((iFT.sub' (it.mul_const offset)).div_const b)
      ((iF.sub' (iw.mul_const offset)).div_const a), integral_div, integral_div,
      integral_sub iFT (it.mul_const offset), integral_sub iF (iw.mul_const offset),
      integral_mul_const, integral_mul_const]
    change (db - b * offset) / b - (da - a * offset) / a = _
    unfold J
    field_simp
    ring
  constructor
  · simp_rw [hl]
    exact hl'
  · simp_rw [hc]
    rw [integral_sub ig il, hl']
    unfold g
    rw [integral_div, integral_sub (iFX.sub' (ix.mul_const offset))
      ((iF.sub' (iw.mul_const offset)).mul_const _), integral_mul_const,
      integral_sub iFX (ix.mul_const offset), integral_sub iF (iw.mul_const offset),
      integral_mul_const, integral_mul_const]
    change ((dx - x * offset) - (da - a * offset) * (x / a)) / a - J / (a^2*b) = _
    field_simp
    ring

end Input

end

end Aperanton.PinnedWilsonDeficitComparison4D

/-!
# Finite propagation from individual wall projections

Work in the real slot space with the independent parity coin.  L i is
the subspace of functions which do not read wall i.  The algebraic
locality condition is commutation of individual conditional projections
when their levels are more than one step apart.  The walls are numbered
0 through n, so a band with m intermediate levels uses n = m + 1.
No independence of the two endpoints or of distinct boxes is used.
-/

namespace Aperanton.PinnedWilsonDeficitComparison4D

open Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : ℕ → Submodule ℝ E) [∀ i, (L i).HasOrthogonalProjection]

/-- One ordered product of individual conditional expectations. -/
def levelSweep : List ℕ → E → E
  | [], z => z
  | i :: tail, z => (L i).starProjection (levelSweep tail z)

/-- The right wall is included. -/
def parityLevels (n p : ℕ) := (List.range (n + 1)).filter (fun i ↦ i % 2 == p)

theorem parityLevels_mem {n p i : ℕ} (hi : i ∈ parityLevels n p) :
    i ≤ n ∧ i % 2 = p := by
  obtain ⟨hr, hp⟩ := List.mem_filter.mp hi
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hr), eq_of_beq hp⟩

/-- Distant conditional expectations commute.  In a nearest-neighbor
density this is Fubini at fixed complement of the two levels. -/
def distantLevels (n : ℕ) : Prop :=
  ∀ i k, i + 1 < k → k ≤ n → ∀ z : E,
    (L k).starProjection ((L i).starProjection z) =
    (L i).starProjection ((L k).starProjection z)

/-- Conditional independence tested on scalar products gives the
ordered product of projections. W represents the outside of both
levels. All inner products can use the restricted measure as given. -/
theorem pair_projection (U V W : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (hu : W ≤ U) (hv : W ≤ V)
    (indep : ∀ f ∈ U, ∀ g ∈ V, ⟪f, g⟫_ℝ = ⟪W.starProjection f, W.starProjection g⟫_ℝ)
    (x : E) : U.starProjection (V.starProjection x) = W.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hu (W.starProjection_apply_mem x)) ?_
  intro f hf
  rw [real_inner_comm, inner_sub_right, indep f hf _ (V.starProjection_apply_mem x),
    ← W.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem f),
    ← V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hv (W.starProjection_apply_mem f)),
    W.inner_starProjection_left_eq_right, sub_self]

/-- Only the two-level conditional product test is needed to obtain
commutation. It concerns arbitrary functions omitting i and k
respectively, with all the other levels still present. -/
theorem distantLevels_of_pairs {n : ℕ} (outside : ℕ → ℕ → Submodule ℝ E)
    [∀ i k, (outside i k).HasOrthogonalProjection]
    (sub : ∀ i k, i + 1 < k → k ≤ n → outside i k ≤ L i ∧ outside i k ≤ L k)
    (indep : ∀ i k, i + 1 < k → k ≤ n → ∀ f ∈ L i, ∀ g ∈ L k,
      ⟪f, g⟫_ℝ = ⟪(outside i k).starProjection f, (outside i k).starProjection g⟫_ℝ) :
    distantLevels L n := by
  intro i k h hn z
  obtain ⟨hi, hk⟩ := sub i k h hn
  have hi' := indep i k h hn
  rw [pair_projection (L i) (L k) (outside i k) hi hk hi' z]
  exact pair_projection (L k) (L i) (outside i k) hk hi
    (fun g hg f hf ↦ by rw [real_inner_comm, hi' f hf g hg, real_inner_comm]) z

/-- While sweeping one parity, every still-unread level of that parity
stays unread, even at j+1. This is what prevents a second step of
propagation inside a single sweep. -/
theorem levelSweep_support {n j p : ℕ} (comm : distantLevels L n)
    (levels : List ℕ) (classify : ∀ i ∈ levels, i ≤ n ∧ i % 2 = p)
    {x y : E} (hx : ∀ k, j < k → k ≤ n → x ∈ L k) (hy : ∀ i ≤ j, y ∈ L i) :
    (∀ k, j < k → k ≤ n → (k % 2 = p ∨ j + 1 < k) → levelSweep L levels x ∈ L k) ∧
      ⟪levelSweep L levels x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  induction levels with
  | nil => exact ⟨fun k hk hn _ ↦ hx k hk hn, rfl⟩
  | cons i tail ih =>
    obtain ⟨hi, hp⟩ := classify i (by simp)
    obtain ⟨hfix, hpair⟩ := ih (fun k hk ↦ classify k (List.mem_cons_of_mem _ hk))
    rw [levelSweep]
    by_cases h : i ≤ j
    · constructor
      · intro k hk hn hsep
        have hdist : i + 1 < k := by omega
        apply Submodule.starProjection_eq_self_iff.mp
        rw [comm i k hdist hn, Submodule.starProjection_eq_self_iff.mpr (hfix k hk hn hsep)]
      · rw [(L i).inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (hy i h), hpair]
    · rw [Submodule.starProjection_eq_self_iff.mpr
          (hfix i (Nat.lt_of_not_ge h) hi (Or.inl hp))]
      exact ⟨hfix, hpair⟩

variable (P Q : Submodule ℝ E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- On coin-constant vectors, integrate the selected levels and forget
the fair coin.  The two sweeps retain their own conditional normalizers. -/
def parityRedraw (n : ℕ) : Prop :=
  ∀ z ∈ Q, redraw P Q z = (2 : ℝ)⁻¹ •
    (levelSweep L (parityLevels n 0) z + levelSweep L (parityLevels n 1) z)

/-- Every selected level has been integrated out by the entire sweep.
Projections onto different parities need never commute. -/
theorem levelSweep_mem {n p : ℕ} (comm : distantLevels L n)
    (levels : List ℕ) (classify : ∀ i ∈ levels, i ≤ n ∧ i % 2 = p)
    (z : E) : ∀ k ∈ levels, levelSweep L levels z ∈ L k := by
  induction levels with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨hi, hp⟩ := classify i (by simp)
    intro k hk
    obtain ⟨hn, hq⟩ := classify k hk
    rw [levelSweep]
    by_cases he : k = i
    · rw [he]
      exact (L i).starProjection_apply_mem _
    have ht := ih (fun a ha ↦ classify a (List.mem_cons_of_mem _ ha)) k
      ((List.mem_cons.mp hk).resolve_left he)
    apply Submodule.starProjection_eq_self_iff.mp
    have hcomm : ∀ v : E, (L k).starProjection ((L i).starProjection v) =
        (L i).starProjection ((L k).starProjection v) := by
      intro v
      rcases lt_or_gt_of_ne he with h | h
      · exact (comm k i (by omega) hi v).symm
      · exact comm i k (by omega) hn v
    rw [hcomm, Submodule.starProjection_eq_self_iff.mpr ht]

theorem levelSweep_pair (levels : List ℕ) {x y : E} (hy : ∀ i ∈ levels, y ∈ L i) :
    ⟪levelSweep L levels x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  induction levels with
  | nil => rfl
  | cons i tail ih =>
    rw [levelSweep, (L i).inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hy i (by simp))]
    exact ih (fun k hk ↦ hy k (List.mem_cons_of_mem _ hk))

omit [Q.HasOrthogonalProjection] in
theorem levelSweep_preserves {n : ℕ} (levels : List ℕ) (bound : ∀ i ∈ levels, i ≤ n)
    (stay : ∀ i ≤ n, ∀ z ∈ Q, (L i).starProjection z ∈ Q)
    {x : E} (hx : x ∈ Q) : levelSweep L levels x ∈ Q := by
  induction levels with
  | nil => exact hx
  | cons i tail ih =>
    exact stay i (bound i (by simp)) _ (ih (fun k hk ↦ bound k (List.mem_cons_of_mem _ hk)))

/-- Derive the mean of the two sweeps from the defining coin slices.
C projects onto functions supported on the even slice. The other slice
is its orthogonal complement. The range of P imposes independence of
each selected wall coordinate on its own slice. -/
theorem parityRedraw_of_slices {n : ℕ} (comm : distantLevels L n)
    (C : Submodule ℝ E) [C.HasOrthogonalProjection]
    (fair : ∀ z ∈ Q, Q.starProjection (C.starProjection z) = (2 : ℝ)⁻¹ • z)
    (forget : ∀ i ≤ n, ∀ z ∈ Q, (L i).starProjection z ∈ Q)
    (slice : ∀ i ≤ n, ∀ z ∈ L i, C.starProjection z ∈ L i)
    (rangeP : ∀ w : E, w ∈ P ↔
      (∀ i ∈ parityLevels n 0, C.starProjection w ∈ L i) ∧
      (∀ i ∈ parityLevels n 1, Cᗮ.starProjection w ∈ L i)) :
    parityRedraw L P Q n := by
  intro z hz
  let f (p : ℕ) := levelSweep L (parityLevels n p) z
  have hf (p : ℕ) : f p ∈ Q :=
    levelSweep_preserves L Q (parityLevels n p) (fun _ h ↦ (parityLevels_mem h).1) forget hz
  have hm (p : ℕ) : ∀ i ∈ parityLevels n p, f p ∈ L i :=
    levelSweep_mem L comm (parityLevels n p) (fun _ h ↦ parityLevels_mem h) z
  let w := C.starProjection (f 0) + Cᗮ.starProjection (f 1)
  have hw : C.starProjection w = C.starProjection (f 0) := by
    unfold w
    rw [Submodule.starProjection_orthogonal_val, map_add, map_sub,
      Submodule.starProjection_eq_self_iff.mpr (C.starProjection_apply_mem (f 0)),
      Submodule.starProjection_eq_self_iff.mpr (C.starProjection_apply_mem (f 1)),
      sub_self, add_zero]
  have hw' : Cᗮ.starProjection w = Cᗮ.starProjection (f 1) := by
    rw [Submodule.starProjection_orthogonal_val, hw]
    exact add_sub_cancel_left _ _
  have hmem : w ∈ P := by
    rw [rangeP, hw, hw']
    constructor
    · intro i hi
      exact slice i (parityLevels_mem hi).1 _ (hm 0 i hi)
    · intro i hi
      rw [Submodule.starProjection_orthogonal_val]
      exact (L i).sub_mem (hm 1 i hi) (slice i (parityLevels_mem hi).1 _ (hm 1 i hi))
  have hp : P.starProjection z = w := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro y hy
    obtain ⟨h₀, h₁⟩ := (rangeP y).mp hy
    unfold w f
    rw [inner_sub_left, inner_add_left, C.inner_starProjection_left_eq_right,
      Cᗮ.inner_starProjection_left_eq_right, levelSweep_pair L _ h₀, levelSweep_pair L _ h₁,
      ← inner_add_right, Submodule.starProjection_orthogonal_val, add_sub_cancel, sub_self]
  have half (x : E) : x - (2 : ℝ)⁻¹ • x = (2 : ℝ)⁻¹ • x := by
    rw [sub_eq_iff_eq_add, ← add_smul]
    norm_num
  rw [redraw, hp]
  unfold w
  rw [map_add, Submodule.starProjection_orthogonal_val, map_sub, fair _ (hf 0),
    Submodule.starProjection_eq_self_iff.mpr (hf 1), fair _ (hf 1), half, ← smul_add]

/-- Projection algebra gives both hypotheses of moments_of_locality. -/
theorem parity_step {n j : ℕ} (comm : distantLevels L n) (avg : parityRedraw L P Q n)
    (hj : j < n) {x y : E} (hx : x ∈ Q) (hl : ∀ k, j < k → k ≤ n → x ∈ L k)
    (hr : ∀ i < n, y ∈ L i) :
    (∀ k, j + 1 < k → k ≤ n → redraw P Q x ∈ L k) ∧
      ⟪redraw P Q x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have sweep (p : ℕ) := levelSweep_support L comm (parityLevels n p)
    (fun _ h ↦ parityLevels_mem h) hl (fun i hi ↦ hr i (lt_of_le_of_lt hi hj))
  rw [avg x hx]
  constructor
  · intro k hk hn
    exact (L k).smul_mem _ ((L k).add_mem
      ((sweep 0).1 k (by omega) hn (Or.inr hk))
      ((sweep 1).1 k (by omega) hn (Or.inr hk)))
  · rw [real_inner_smul_left, inner_add_left, (sweep 0).2, (sweep 1).2]
    ring

/-- Up to and including the full wall distance the signed endpoint
pairing survives exactly. Neither a moment nor a support-growth bound
is required as an input. -/
theorem parity_moments {n : ℕ} (comm : distantLevels L n) (avg : parityRedraw L P Q n)
    {x y : E} (hx : x ∈ Q) (hl : ∀ k, 0 < k → k ≤ n → x ∈ L k)
    (hr : ∀ i < n, y ∈ L i) (i : ℕ) (hi : i ≤ n) :
    ⟪(redraw P Q)^[i] x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let V : ℕ → Set E := fun j ↦ {z | z ∈ Q ∧ ∀ k, j < k → k ≤ n → z ∈ L k}
  refine moments_of_locality P Q V (m := n) (x := x) (y := y) ⟨hx, hl⟩ ?_ ?_ i hi
  · intro j hj z hz
    exact ⟨Q.starProjection_apply_mem _, (parity_step L P Q comm avg hj hz.1 hz.2 hr).1⟩
  · intro j hj z hz
    exact (parity_step L P Q comm avg hj hz.1 hz.2 hr).2

/-- A joint estimate in the original restricted norm.  No division by
its mass or by the norm of the arrival occurs, even at a zero arrival. -/
theorem parity_joint_loss {n s : ℕ} (comm : distantLevels L n) (avg : parityRedraw L P Q n)
    (hn : 0 < n) (hs : 32 * s ≤ n ^ 2)
    {x u v : E} (hx : x ∈ Q) (hl : ∀ k, 0 < k → k ≤ n → x ∈ L k)
    (hu : ∀ i < n, u ∈ L i) (hv : ∀ i < n, v ∈ L i)
    (row : ∀ a b : ℝ, ‖a • u + b • v‖ ^ 2 ≤ a ^ 2 + b ^ 2) :
    ⟪x, u⟫_ℝ ^ 2 + ⟪x, v⟫_ℝ ^ 2 ≤
      ‖x‖ ^ 2 - 128 / 131 * (‖x‖ ^ 2 - ‖(redraw P Q)^[s] x‖ ^ 2) := by
  let f : Unit → E := fun _ ↦ x
  have keep {y : E} (hy : ∀ i < n, y ∈ L i) :
      ⟪residual P Q f n x, y⟫_ℝ = ⟪x, y⟫_ℝ := by
    exact residual_unchanged P Q f n
      (orthogonal_differences P Q f n y (fun _ ↦ parity_moments L P Q comm avg hx hl hy))
  have h := coordinate_bound (residual P Q f n x) u v row
  rw [keep hu, keep hv] at h
  exact h.trans (residual_heat P Q f (fun _ ↦ hx) () hn hs)

end

end Aperanton.PinnedWilsonDeficitComparison4D

/-!
# Conditional product test on two separated walls

At fixed other coordinates o, including the slot and coin, the factors
which depend on a and the factors which depend on b are disjoint. The
weight r(o) includes any exterior normalization. The one-wall factors
may include zero masks. The tested functions are signed.
-/

namespace Aperanton.PinnedWilsonDeficitComparison4D

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {Ω A B : Type*}

/-- No face or mask reads both selected walls. This gives an exact
product at each value of all the remaining coordinates. The reference
values are used only at coordinates ignored by that factor. -/
theorem wallFactors_split {ι : Type*} (s : Finset ι) (w : ι → Ω → A → B → ℝ)
    (a₀ : A) (b₀ : B)
    (sep : ∀ i ∈ s, (∀ o a b, w i o a b = w i o a b₀) ∨
      (∀ o a b, w i o a b = w i o a₀ b)) :
    ∃ p : Ω → A → ℝ, ∃ q : Ω → B → ℝ,
      ∀ o a b, (∏ i ∈ s, w i o a b) = p o a * q o b := by
  classical
  let left (i : ι) := ∀ o a b, w i o a b = w i o a b₀
  refine ⟨fun o a ↦ ∏ i ∈ s, if left i then w i o a b₀ else 1,
    fun o b ↦ ∏ i ∈ s, if left i then 1 else w i o a₀ b, ?_⟩
  intro o a b
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  by_cases h : left i
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
    exact h o a b
  · rw [ite_eq_right h, ite_eq_right h, one_mul]
    exact (sep i hi).resolve_left h o a b

variable [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- Only the individual conditional normalizer is used. -/
def wallMean (τ : Measure B) (q f : B → ℝ) : ℝ :=
  (∫ b, q b * f b ∂τ) / (∫ b, q b ∂τ)

/-- Restoring the one-wall mass works on null fibers as well. -/
theorem wallMean_restore {τ : Measure B} {q : B → ℝ} (f : B → ℝ)
    (hq : Integrable q τ) (pos : 0 ≤ᵐ[τ] q) :
    (∫ b, q b ∂τ) * wallMean τ q f = ∫ b, q b * f b ∂τ := by
  by_cases h : (∫ b, q b ∂τ) = 0
  · have hz := (integral_eq_zero_iff_of_nonneg_ae pos hq).mp h
    rw [h, zero_mul]
    symm
    refine (integral_congr_ae (g := fun _ : B ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [hz] with b hb
    change q b = 0 at hb
    simp [hb]
  · exact mul_div_cancel₀ _ h

/-- The weighted squared mean fits the original energy. This controls
the representative needed for a square-integrable outside lift. -/
theorem wallMean_energy {τ : Measure B} {q f : B → ℝ}
    (hq : Integrable q τ) (pos : 0 ≤ᵐ[τ] q)
    (h₁ : Integrable (fun b ↦ q b * f b) τ)
    (h₂ : Integrable (fun b ↦ q b * f b ^ 2) τ) :
    (∫ b, q b ∂τ) * wallMean τ q f ^ 2 ≤ ∫ b, q b * f b ^ 2 ∂τ := by
  let t := wallMean τ q f
  have he : 0 ≤ ∫ b, (q b * f b ^ 2 - (2 * t) * (q b * f b)) + t ^ 2 * q b ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [pos] with b hb
    change 0 ≤ q b at hb
    change 0 ≤ q b * f b ^ 2 - 2 * t * (q b * f b) + t ^ 2 * q b
    convert mul_nonneg hb (sq_nonneg (f b - t)) using 1
    ring
  have hsub : Integrable (fun b ↦ q b * f b ^ 2 - 2 * t * (q b * f b)) τ :=
    h₂.sub (h₁.const_mul (2 * t))
  rw [integral_add hsub (hq.const_mul (t ^ 2)),
    integral_sub h₂ (h₁.const_mul (2 * t)), integral_const_mul, integral_const_mul,
    ← wallMean_restore f hq pos] at he
  unfold t at he
  linarith only [he]

/-- At a fixed complement the b-mean of f can replace f inside the
mixed product. The equality of representatives is required only on
the mass of the b-weight, permitting zeros from the prescribed masks. -/
theorem wallMean_replace {τ : Measure B} {q f u : B → ℝ}
    (hq : Integrable q τ) (pos : 0 ≤ᵐ[τ] q)
    (hu : ∀ᵐ b ∂τ, q b * u b = q b * wallMean τ q f) (c : ℝ) :
    (∫ b, c * (q b * f b) ∂τ) = ∫ b, c * (q b * u b) ∂τ := by
  rw [integral_const_mul, integral_const_mul]
  congr 1
  symm
  exact (integral_congr_ae hu).trans
    ((integral_mul_const _ q).trans (wallMean_restore f hq pos))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A factorized integral for the mixed inner product and closure of
the outside space under the explicit one-wall mean imply the scalar
test of distantLevels_of_pairs. The orthogonal projection of f onto W
is identified in the proof. No projection formula is assumed. -/
theorem wallFactors_pair (U V W : Submodule ℝ E) [W.HasOrthogonalProjection]
    (hw : W ≤ U) (hv : W ≤ V)
    (μ : Measure Ω) (ν : Measure A) (τ : Measure B)
    (r : Ω → ℝ) (p : Ω → A → ℝ) (q : Ω → B → ℝ)
    (F : E → Ω → B → ℝ) (G : E → Ω → A → ℝ)
    (hq : ∀ᵐ o ∂μ, Integrable (q o) τ ∧ 0 ≤ᵐ[τ] q o)
    (mixed : ∀ f ∈ U, ∀ g ∈ V, ⟪f, g⟫_ℝ =
      ∫ o, ∫ a, ∫ b, (r o * p o a * G g o a) * (q o b * F f o b) ∂τ ∂ν ∂μ)
    (closed : ∀ f ∈ U, ∃ u ∈ W, ∀ᵐ o ∂μ, ∀ᵐ b ∂τ,
      q o b * F u o b = q o b * wallMean τ (q o) (F f o)) :
    ∀ f ∈ U, ∀ g ∈ V, ⟪f, g⟫_ℝ = ⟪W.starProjection f, W.starProjection g⟫_ℝ := by
  intro f hf
  obtain ⟨u, hu, hmean⟩ := closed f hf
  have he (g : E) (hg : g ∈ V) : ⟪f, g⟫_ℝ = ⟪u, g⟫_ℝ := by
    rw [mixed f hf g hg, mixed u (hw hu) g hg]
    apply integral_congr_ae
    filter_upwards [hq, hmean] with o ho hm
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun a ↦
      wallMean_replace ho.1 ho.2 hm (r o * p o a * G g o a))
  have hproj : W.starProjection f = u := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu ?_
    intro z hz
    rw [inner_sub_left, he z (hv hz), sub_self]
  intro g hg
  rw [hproj, ← W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hu]
  exact he g hg

end

end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

open MeasureTheory
open scoped InnerProductSpace
open Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D

set_option autoImplicit false

noncomputable section
section Rough

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E : Type*} [NormedAddCommGroup E]

section Packing
variable {α : Type*} (N : α → Finset α)

/-- Greedy selection of marked faces. N lists closed graph neighborhoods. -/
theorem rough_packing {J : ℕ} (self : ∀ i, i ∈ N i)
    (symm : ∀ i j, i ∈ N j → j ∈ N i) (deg : ∀ i, (N i).card ≤ J)
    (S : Finset α) :
    ∃ T ⊆ S, S.card ≤ T.card * J ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → j ∉ N i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs | ⟨a, ha⟩
    · subst S
      exact ⟨∅, by simp⟩
    have sub : S \ N a ⊂ S := by
      exact ⟨Finset.sdiff_subset, fun h ↦ (Finset.mem_sdiff.mp (h ha)).2 (self a)⟩
    obtain ⟨T, ht, hc, hi⟩ := ih (S \ N a) sub
    have avoid (i : α) (hi : i ∈ T) : i ∉ N a := (Finset.mem_sdiff.mp (ht hi)).2
    have hna : a ∉ T := fun h ↦ avoid a h (self a)
    refine ⟨insert a T, Finset.insert_subset ha (ht.trans sub.1), ?_, ?_⟩
    · have cover : S ⊆ (S \ N a) ∪ N a := by
        intro i hi
        by_cases h : i ∈ N a
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      rw [Finset.card_insert_of_notMem hna, Nat.add_mul, one_mul]
      exact (Finset.card_le_card cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hc (deg a)))
    · intro i hx j hy hne
      rcases Finset.mem_insert.mp hx with rfl | hiT <;>
        rcases Finset.mem_insert.mp hy with rfl | hjT
      · exact (hne rfl).elim
      · exact avoid j hjT
      · exact fun h ↦ avoid i hiT (symm _ _ h)
      · exact hi i hiT j hjT hne

/-- Successive conditioning off one ball. The single-face input only
needs to apply to events involving faces outside its neighborhood. -/
theorem rough_separated [IsProbabilityMeasure μ] (A : α → Set Ω)
    {p : ℝ} (hp : 0 ≤ p)
    (one : ∀ i (T : Finset α), (∀ j ∈ T, j ∉ N i) →
      μ.real (A i ∩ ⋂ j ∈ T, A j) ≤ p * μ.real (⋂ j ∈ T, A j))
    (T : Finset α) (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → j ∉ N i) :
    μ.real (⋂ i ∈ T, A i) ≤ p ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hn ih =>
    have hs (j : α) (hj : j ∈ T) : j ∉ N i :=
      sep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ hn (h.symm ▸ hj))
    have ht := ih fun a ha b hb ↦
      sep a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    simp only [Finset.card_insert_of_notMem hn, pow_succ', Finset.mem_insert,
      Set.iInter_iInter_eq_or_left]
    exact (one i T hs).trans (mul_le_mul_of_nonneg_left ht hp)

/-- An exact finite-volume upper bound on any event forcing at least
(k - 1) J + 1 marked faces in a specified set. Apply on a whole wall or
on each connected witness, with the very same conditional law. -/
theorem rough_marked [IsProbabilityMeasure μ] (A : α → Set Ω)
    {p : ℝ} (hp : 0 ≤ p)
    (one : ∀ i (T : Finset α), (∀ j ∈ T, j ∉ N i) →
      μ.real (A i ∩ ⋂ j ∈ T, A j) ≤ p * μ.real (⋂ j ∈ T, A j))
    {J : ℕ} (self : ∀ i, i ∈ N i)
    (symm : ∀ i j, i ∈ N j → j ∈ N i) (deg : ∀ i, (N i).card ≤ J)
    (S : Finset α) {bad : Set Ω} {k : ℕ}
    (many : ∀ z ∈ bad, ∃ T ⊆ S, (k - 1) * J < T.card ∧ ∀ i ∈ T, z ∈ A i) :
    μ.real bad ≤ (S.card.choose k : ℝ) * p ^ k := by
  classical
  let independent (U : Finset α) := ∀ i ∈ U, ∀ j ∈ U, i ≠ j → j ∉ N i
  let B := (S.powersetCard k).filter independent
  have cover : bad ⊆ ⋃ U ∈ B, ⋂ i ∈ U, A i := by
    intro z hz
    obtain ⟨T, hT, hc, hm⟩ := many z hz
    obtain ⟨W, hW, hw, hi⟩ := rough_packing N self symm deg T
    have hk : k ≤ W.card := by
      by_contra! h
      exact (not_lt_of_ge (hw.trans (Nat.mul_le_mul_right J (show W.card ≤ k - 1 by omega)))) hc
    obtain ⟨U, hU, hu⟩ := Finset.exists_subset_card_eq hk
    have sub := hU.trans hW
    have h : U ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨sub.trans hT, hu⟩,
        fun i hi' j hj' ↦ hi i (hU hi') j (hU hj')⟩
    exact Set.mem_biUnion h (Set.mem_iInter₂.mpr fun i h ↦ hm i (sub h))
  apply (measureReal_mono cover (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le B _).trans
  calc
    _ ≤ ∑ _U ∈ B, p ^ k := by
      refine Finset.sum_le_sum fun U hU ↦ ?_
      obtain ⟨hcard, hsep⟩ := Finset.mem_filter.mp hU
      simpa only [(Finset.mem_powersetCard.mp hcard).2] using rough_separated N A hp one U hsep
    _ = (B.card : ℝ) * p ^ k := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_powersetCard k S)

/-- Sets of faces visited by a walk of exactly n edges from the given face. -/
def roughWalk [DecidableEq α] : ℕ → α → Finset (Finset α)
  | 0, a => {{a}}
  | n + 1, a => (N a).biUnion fun b ↦ (roughWalk n b).image (insert a)

theorem rough_walk_count [DecidableEq α] {J : ℕ} (deg : ∀ i, (N i).card ≤ J)
    (n : ℕ) (a : α) : (roughWalk N n a).card ≤ J ^ n := by
  induction n generalizing a with
  | zero => simp [roughWalk]
  | succ n ih =>
    rw [roughWalk, pow_succ']
    exact (Finset.card_biUnion_le_card_mul _ _ (J ^ n)
      (fun b _ ↦ Finset.card_image_le.trans (ih b))).trans (Nat.mul_le_mul_right _ (deg a))

theorem rough_walk_prepend [DecidableEq α] {a b : α} {S : Finset α} {n : ℕ}
    (edge : b ∈ N a) (h : S ∈ roughWalk N n b) :
    insert a S ∈ roughWalk N (n + 1) a := by
  rw [roughWalk]
  exact Finset.mem_biUnion.mpr ⟨b, edge, Finset.mem_image.mpr ⟨S, h, rfl⟩⟩

/-- At any visited face splice in a trip to a neighbor and back. -/
theorem rough_detour [DecidableEq α] (symm : ∀ i j, i ∈ N j → j ∈ N i)
    {a x y : α} {n : ℕ} {S : Finset α} (h : S ∈ roughWalk N n a)
    (hx : x ∈ S) (hy : y ∈ N x) : insert y S ∈ roughWalk N (n + 2) a := by
  have atStart {A : Finset α} {k : ℕ} (hA : A ∈ roughWalk N k x) (hxA : x ∈ A) :
      insert y A ∈ roughWalk N (k + 2) x := by
    have ht := rough_walk_prepend N hy (rough_walk_prepend N (symm _ _ hy) hA)
    rwa [Finset.insert_comm, Finset.insert_eq_of_mem hxA] at ht
  induction n generalizing S a with
  | zero =>
    have hS : S = {a} := by simpa [roughWalk] using h
    have ha : x = a := by simpa [hS] using hx
    subst a
    exact atStart h hx
  | succ n ih =>
    by_cases ha : x = a
    · subst a
      exact atStart h hx
    rw [roughWalk] at h
    obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.insert_comm]
    exact rough_walk_prepend N hb (ih ht ((Finset.mem_insert.mp hx).resolve_left ha))

/-- Grow the visited set inside a connected witness, two steps per new face. -/
theorem rough_connected_walk [DecidableEq α] (symm : ∀ i j, i ∈ N j → j ∈ N i)
    {S : Finset α} (ne : S.Nonempty)
    (conn : ∀ T ⊂ S, T.Nonempty → ∃ i ∈ T, ∃ j ∈ S, j ∉ T ∧ j ∈ N i) :
    ∃ a ∈ S, S ∈ roughWalk N (2 * (S.card - 1)) a := by
  obtain ⟨a, ha⟩ := ne
  refine ⟨a, ha, ?_⟩
  have grow (k : ℕ) (hk : k + 1 ≤ S.card) :
      ∃ T ⊆ S, T.card = k + 1 ∧ T ∈ roughWalk N (2 * k) a := by
    induction k with
    | zero => exact ⟨{a}, by simp [ha, roughWalk]⟩
    | succ k ih =>
      obtain ⟨T, ht, hc, hw⟩ := ih (by omega)
      have sub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨ht, fun he ↦ by rw [he] at hc; omega⟩
      obtain ⟨i, hi, j, hj, hn, he⟩ := conn T sub (Finset.card_pos.mp (by omega))
      refine ⟨insert j T, Finset.insert_subset hj ht,
        by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
      rw [Nat.mul_succ]
      exact rough_detour N symm hw hi he
  have hs : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨T, ht, hc, hw⟩ := grow (S.card - 1) (by omega)
  rwa [Finset.eq_of_subset_of_card_le ht (by omega)] at hw

/-- One summand in the connected-witness union bound at fixed endpoints.
The face set and all admissible walks are finite, with no independence
assumption between the events for different walks. -/
theorem rough_connected [IsProbabilityMeasure μ] (A : α → Set Ω)
    {p : ℝ} (hp : 0 ≤ p)
    (one : ∀ i (T : Finset α), (∀ j ∈ T, j ∉ N i) →
      μ.real (A i ∩ ⋂ j ∈ T, A j) ≤ p * μ.real (⋂ j ∈ T, A j))
    {J : ℕ} (self : ∀ i, i ∈ N i)
    (symm : ∀ i j, i ∈ N j → j ∈ N i) (deg : ∀ i, (N i).card ≤ J)
    (S : Finset α) {bad : Set Ω} {k l : ℕ}
    (many : ∀ z ∈ bad, ∃ W ⊆ S, W.Nonempty ∧ W.card = l ∧
      (∀ T ⊂ W, T.Nonempty → ∃ i ∈ T, ∃ j ∈ W, j ∉ T ∧ j ∈ N i) ∧
      ∃ T ⊆ W, (k - 1) * J < T.card ∧ ∀ i ∈ T, z ∈ A i) :
    μ.real bad ≤ (S.card : ℝ) * J ^ (2 * (l - 1)) * ((l.choose k : ℝ) * p ^ k) := by
  classical
  let B := (S.biUnion (roughWalk N (2 * (l - 1)))).filter fun W ↦ W.card = l
  let E (W : Finset α) := {z | ∃ T ⊆ W, (k - 1) * J < T.card ∧ ∀ i ∈ T, z ∈ A i}
  have cover : bad ⊆ ⋃ W ∈ B, E W := by
    intro z hz
    obtain ⟨W, hw, ne, he, hc, ht⟩ := many z hz
    obtain ⟨a, ha, hmem⟩ := rough_connected_walk N symm ne hc
    rw [he] at hmem
    have hW : W ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, hw ha, hmem⟩, he⟩
    exact Set.mem_biUnion hW ht
  have count : B.card ≤ S.card * J ^ (2 * (l - 1)) :=
    (Finset.card_filter_le _ _).trans
      (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ rough_walk_count N deg _ a))
  apply (measureReal_mono cover (measure_ne_top μ _)).trans
  apply (measureReal_biUnion_finset_le B _).trans
  calc
    _ ≤ ∑ _W ∈ B, ((l.choose k : ℝ) * p ^ k) := by
      refine Finset.sum_le_sum fun W hW ↦ ?_
      have hc : W.card = l := (Finset.mem_filter.mp hW).2
      rw [← hc]
      exact rough_marked N A hp one self symm deg W (bad := E W) (fun _ h ↦ h)
    _ = (B.card : ℝ) * ((l.choose k : ℝ) * p ^ k) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

end Packing

/-- Sum over the possible witness sizes starting at L. The finite
geometric majorant uses no independence and incurs no factor for
conditioning on patch success. -/
theorem rough_tail [IsFiniteMeasure μ] {C r : ℝ} (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hs : r < 1) (L K : ℕ) (B : ℕ → Set Ω)
    (bound : ∀ j < K, μ.real (B (L + j)) ≤ C * r ^ (L + j)) :
    μ.real (⋃ j ∈ Finset.range K, B (L + j)) ≤ C * r ^ L / (1 - r) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj ↦ bound j (Finset.mem_range.mp hj)).trans ?_
  apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
  rw [Finset.sum_mul]
  let f (i : ℕ) := C * r ^ (L + i)
  calc
    _ = ∑ j ∈ Finset.range K, (f j - f (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      unfold f
      rw [← Nat.add_assoc, pow_succ]
      ring
    _ = f 0 - f K := Finset.sum_range_sub' f K
    _ ≤ _ := sub_le_self _ (mul_nonneg hc (pow_nonneg hr _))

/-- The conditional law at fixed wall endpoints is arbitrary. Lowering the
union indicator by the interior mask costs no extra normalization. -/
theorem rough_union [IsFiniteMeasure μ] {n m : ℕ}
    (dense connected : Fin n → Fin m → Set Ω) {bad : Set Ω}
    (cover : bad ⊆ ⋃ i, ⋃ j, dense i j ∪ connected i j)
    {p q : ℝ} (hd : ∀ i j, μ.real (dense i j) ≤ p)
    (hc : ∀ i j, μ.real (connected i j) ≤ q) :
    μ.real bad ≤ (n : ℝ) * m * (p + q) := by
  apply (measureReal_mono cover (measure_ne_top μ _)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin m, (p + q) := by
      refine Finset.sum_le_sum fun i _ ↦ (measureReal_iUnion_fintype_le _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ (measureReal_union_le _ _).trans ?_
      exact add_le_add (hd i j) (hc i j)
    _ = _ := by simp [mul_assoc, mul_add]

/-- Work on the endpoint marginal. The density h is the conditional
probability of the intersection of the rough event and the interior
mask. All original wall energies are measured before this restriction. -/
theorem rough_energy {h : Ω → ℝ} {ε T : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ᵐ z ∂μ, 0 ≤ h z ∧ h z ≤ ε)
    (x : Ω → E) (ix : Integrable (fun z ↦ ‖x z‖ ^ 2) μ)
    (nx : (∫ z, ‖x z‖ ^ 2 ∂μ) ≤ T) :
    (∫ z, h z * ‖x z‖ ^ 2 ∂μ) ≤ ε * T := by
  have hl : 0 ≤ᵐ[μ] fun z ↦ h z * ‖x z‖ ^ 2 := by
    filter_upwards [hh] with z hz using mul_nonneg hz.1 (sq_nonneg _)
  have hu : (fun z ↦ h z * ‖x z‖ ^ 2) ≤ᵐ[μ] fun z ↦ ε * ‖x z‖ ^ 2 := by
    filter_upwards [hh] with z hz using mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _)
  refine (integral_mono_of_nonneg hl (ix.const_mul ε) hu).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left nx hε

variable [InnerProductSpace ℝ E]

/-- The vector of both signed rough coordinates has length at most ε.
Only the unmasked joint row bound is used. The calculation also works
for a zero conditional probability and a singular output Gram matrix. -/
theorem rough_signed {h : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hh : ∀ᵐ z ∂μ, 0 ≤ h z ∧ h z ≤ ε) (x u v : Ω → E)
    (ix : Integrable (fun z ↦ ‖x z‖ ^ 2) μ)
    (nx : (∫ z, ‖x z‖ ^ 2 ∂μ) ≤ 1)
    (ir : ∀ a b : ℝ, Integrable (fun z ↦ ‖a • u z + b • v z‖ ^ 2) μ)
    (row : ∀ a b : ℝ, (∫ z, ‖a • u z + b • v z‖ ^ 2 ∂μ) ≤ a ^ 2 + b ^ 2)
    (iu : Integrable (fun z ↦ h z * ⟪x z, u z⟫_ℝ) μ)
    (iv : Integrable (fun z ↦ h z * ⟪x z, v z⟫_ℝ) μ) :
    (∫ z, h z * ⟪x z, u z⟫_ℝ ∂μ) ^ 2 + (∫ z, h z * ⟪x z, v z⟫_ℝ ∂μ) ^ 2 ≤ ε ^ 2 := by
  rcases hε.eq_or_lt with he | he
  · subst ε
    have hz (y : Ω → E) : (∫ z, h z * ⟪x z, y z⟫_ℝ ∂μ) = 0 := by
      trans ∫ _z : Ω, (0 : ℝ) ∂μ
      swap
      · exact integral_zero ..
      refine integral_congr_ae ?_
      filter_upwards [hh] with z hz
      rw [le_antisymm hz.2 hz.1, zero_mul]
    rw [hz u, hz v]
    norm_num
  let a := ∫ z, h z * ⟪x z, u z⟫_ℝ ∂μ
  let b := ∫ z, h z * ⟪x z, v z⟫_ℝ ∂μ
  have hp : (fun z ↦ 2 * ε * (a * (h z * ⟪x z, u z⟫_ℝ) +
      b * (h z * ⟪x z, v z⟫_ℝ))) ≤ᵐ[μ]
      fun z ↦ ε ^ 3 * ‖x z‖ ^ 2 + ε * ‖a • u z + b • v z‖ ^ 2 := by
    filter_upwards [hh] with z hz
    have hy := sq_nonneg ‖ε • x z - (a • u z + b • v z)‖
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hy
    linarith only [mul_nonneg hz.1 hy,
      mul_le_mul_of_nonneg_right hz.2 (sq_nonneg ‖a • u z + b • v z‖),
      mul_le_mul_of_nonneg_right hz.2 (mul_nonneg (sq_nonneg ε) (sq_nonneg ‖x z‖))]
  have ht := integral_mono_ae (((iu.const_mul a).add (iv.const_mul b)).const_mul (2 * ε))
    ((ix.const_mul (ε ^ 3)).add ((ir a b).const_mul ε)) hp
  simp only [Pi.add_apply, integral_const_mul,
    integral_add (iu.const_mul a) (iv.const_mul b),
    integral_add (ix.const_mul (ε ^ 3)) ((ir a b).const_mul ε)] at ht
  change 2 * ε * (a * a + b * b) ≤ _ at ht
  change a ^ 2 + b ^ 2 ≤ ε ^ 2
  apply le_of_mul_le_mul_left _ he
  linarith only [ht, mul_le_mul_of_nonneg_left nx (pow_nonneg hε 3),
    mul_le_mul_of_nonneg_left (row a b) hε]

variable {ι : Type*} [Finite ι] (P Q : Submodule ℝ E)
  [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- Freeze the bad summand. Removing good redraw differences does not
move either tested coordinate and leaves the residual orthogonal to the
frozen vector. Thus the bad mass enters additively at squared scale. -/
theorem frozen_residual (f : ι → E) (hf : ∀ i, f i ∈ Q) (a : ι)
    {b u v : E} (hb : b ∈ Q) (fixed : redraw P Q b = b)
    (disjoint : ⟪f a, b⟫_ℝ = 0)
    (row : ∀ c d : ℝ, ‖c • u + d • v‖ ^ 2 ≤ c ^ 2 + d ^ 2)
    (m : ℕ)
    (hu : ∀ i j, j ≤ m → ⟪(redraw P Q)^[j] (f i), u⟫_ℝ = ⟪f i, u⟫_ℝ)
    (hv : ∀ i j, j ≤ m → ⟪(redraw P Q)^[j] (f i), v⟫_ℝ = ⟪f i, v⟫_ℝ) :
    ⟪f a + b, u⟫_ℝ ^ 2 + ⟪f a + b, v⟫_ℝ ^ 2 ≤
      ‖b‖ ^ 2 + ‖residual P Q f m (f a)‖ ^ 2 := by
  have hz : b ∈ (differences P Q f m)ᗮ := by
    apply orthogonal_differences
    intro i j _
    rw [powers_adjoint P Q (hf i) hb, Function.iterate_fixed fixed j]
  have ht := coordinate_bound (residual P Q f m (f a) + b) u v row
  rw [inner_add_left, inner_add_left, norm_add_sq_real,
    residual_unchanged P Q f m (orthogonal_differences P Q f m u hu),
    residual_unchanged P Q f m (orthogonal_differences P Q f m v hv),
    residual_unchanged P Q f m hz, disjoint, mul_zero, add_zero] at ht
  rw [inner_add_left, inner_add_left, add_comm (‖b‖ ^ 2)]
  exact ht

/-- Equation (14) and the ensuing diffusive estimate in the same run.
The complementary probability is charged at most once. -/
theorem frozen_heat (f : ι → E) (hf : ∀ i, f i ∈ Q) (a : ι)
    {b u v : E} (hb : b ∈ Q) (fixed : redraw P Q b = b)
    (disjoint : ⟪f a, b⟫_ℝ = 0) {ε : ℝ} (bad : ‖b‖ ^ 2 ≤ ε)
    (norm : ‖f a + b‖ ^ 2 ≤ 1)
    (row : ∀ c d : ℝ, ‖c • u + d • v‖ ^ 2 ≤ c ^ 2 + d ^ 2)
    {m s : ℕ} (hm : 0 < m) (hs : 32 * s ≤ m ^ 2)
    (hu : ∀ i j, j ≤ m → ⟪(redraw P Q)^[j] (f i), u⟫_ℝ = ⟪f i, u⟫_ℝ)
    (hv : ∀ i j, j ≤ m → ⟪(redraw P Q)^[j] (f i), v⟫_ℝ = ⟪f i, v⟫_ℝ) :
    ⟪f a + b, u⟫_ℝ ^ 2 + ⟪f a + b, v⟫_ℝ ^ 2 ≤
      min ε (1 - ‖f a‖ ^ 2) + ‖residual P Q f m (f a)‖ ^ 2 ∧
    ⟪f a + b, u⟫_ℝ ^ 2 + ⟪f a + b, v⟫_ℝ ^ 2 ≤
      ‖f a + b‖ ^ 2 - 128 / 131 * (‖f a‖ ^ 2 - ‖(redraw P Q)^[s] (f a)‖ ^ 2) := by
  have ht := frozen_residual P Q f hf a hb fixed disjoint row m hu hv
  rw [norm_add_sq_real, disjoint, mul_zero, add_zero] at norm ⊢
  have hl : ‖b‖ ^ 2 ≤ min ε (1 - ‖f a‖ ^ 2) := le_min bad (by linarith only [norm])
  exact ⟨ht.trans (add_le_add hl le_rfl),
    ht.trans ((add_le_add le_rfl (residual_heat P Q f hf a hm hs)).trans_eq (by ring))⟩

end Rough
end
end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

set_option autoImplicit false
noncomputable section
section RoughRates

/-- Binomial test avoiding division by the wall size. -/
theorem rough_binomial (n k : ℕ) {a : ℝ} (ha : 0 ≤ a) (size : n * a ≤ (k : ℝ)) :
    (n.choose k : ℝ) * a ^ k ≤ Real.exp k := by
  rcases le_or_gt k n with h | h
  · have hm : a ^ k * (1 : ℝ) ^ (n - k) * ↑(n.choose k) ≤ (a + 1) ^ n := by
      rw [add_pow]
      exact Finset.single_le_sum (f := fun i ↦ a ^ i * (1 : ℝ) ^ (n - i) * ↑(n.choose i))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [one_pow, mul_one, mul_comm] at hm
    refine hm.trans ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) n).trans ?_)
    rwa [← Real.exp_nat_mul, Real.exp_le_exp]
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
    exact (Real.exp_pos _).le

/-- Dense term of (12). L is log R, N the number of faces and J the
closed neighborhood size bound. The onset comparison is explicit. -/
theorem rough_dense_rate {N M J k : ℕ} {p C L : ℝ} (hL : 0 ≤ L)
    (hj : 0 < (J : ℝ)) (hp : 0 ≤ p) (hp' : p ≤ Real.exp (-L / 24))
    (vol : (N : ℝ) ≤ C * Real.exp (3 * L)) (many : Real.exp (95 * L / 32) ≤ M)
    (pack : M ≤ J * k) (onset : J * C * Real.exp 1 ≤ Real.exp (L / 240)) :
    (N.choose k : ℝ) * p ^ k ≤ Real.exp (-(M : ℝ) * L / (160 * J)) := by
  let a := Real.exp (1 - 17 * L / 480)
  have hc : (M : ℝ) ≤ (J : ℝ) * k := by exact_mod_cast pack
  have hn : (N : ℝ) * a ≤ (k : ℝ) := by
    apply le_of_mul_le_mul_left _ hj
    calc
      _ ≤ (J : ℝ) * (C * Real.exp (3 * L) * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vol (Real.exp_pos _).le) hj.le
      _ = (J * C * Real.exp 1) * Real.exp (3 * L - 17 * L / 480) := by
        unfold a
        rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ Real.exp (L / 240) * Real.exp (3 * L - 17 * L / 480) :=
        mul_le_mul_of_nonneg_right onset (Real.exp_pos _).le
      _ = Real.exp (95 * L / 32) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := many.trans hc
  have hl : p ≤ a * Real.exp (-1 - L / 160) := by
    unfold a
    rw [← Real.exp_add]
    exact hp'.trans_eq (by congr 1; ring)
  calc
    _ ≤ (N.choose k : ℝ) * (a * Real.exp (-1 - L / 160)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hl k) (by positivity)
    _ = (N.choose k : ℝ) * a ^ k * Real.exp (-1 - L / 160) ^ k := by
      rw [mul_pow, mul_assoc]
    _ ≤ Real.exp k * Real.exp (-1 - L / 160) ^ k :=
      mul_le_mul_of_nonneg_right (rough_binomial N k (Real.exp_pos _).le hn) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hc hL]

/-- Connected term at one size l. The parameter d is the fraction of
rough faces divided by J. This pays for two walk steps per face. -/
theorem rough_connected_rate {N J k l : ℕ} {p d L : ℝ}
    (hL : 0 ≤ L) (hj : 1 ≤ (J : ℝ)) (hp : 0 ≤ p) (hp' : p ≤ Real.exp (-L / 24))
    (pack : d * l ≤ (k : ℝ)) (onset : 2 * (J : ℝ) ^ 2 ≤ Real.exp (d * L / 48)) :
    (N : ℝ) * J ^ (2 * (l - 1)) * ((l.choose k : ℝ) * p ^ k) ≤
      N * Real.exp (-(d * L / 48)) ^ l := by
  have hpw : p ^ k ≤ Real.exp (-(d * L / 24)) ^ l := by
    refine (pow_le_pow_left₀ hp hp' k).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right pack hL]
  have hch : (l.choose k : ℝ) ≤ 2 ^ l := by exact_mod_cast Nat.choose_le_two_pow l k
  have hJ : (J : ℝ) ^ (2 * (l - 1)) ≤ ((J : ℝ) ^ 2) ^ l := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hj (by omega)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ((J : ℝ) ^ 2) ^ l * (2 ^ l * Real.exp (-(d * L / 24)) ^ l) :=
      mul_le_mul hJ (mul_le_mul hch hpw (pow_nonneg hp _) (by positivity))
        (by positivity) (by positivity)
    _ = ((2 * (J : ℝ) ^ 2) * Real.exp (-(d * L / 24))) ^ l := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      refine (mul_le_mul_of_nonneg_right onset (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

/-- Exponential bound for the tail from size m with G = g R ≤ m log R. -/
theorem rough_tail_rate {N m : ℕ} {d L G : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ G)
    (hm : G ≤ (m : ℝ) * L) (onset : 2 ≤ Real.exp (d * L / 48))
    (vol : 2 * (N : ℝ) ≤ Real.exp (d * G / 100)) :
    Real.exp (-(d * L / 48)) < 1 ∧
    N * Real.exp (-(d * L / 48)) ^ m / (1 - Real.exp (-(d * L / 48))) ≤
      Real.exp (-(d * G / 100)) := by
  have hs : Real.exp (-(d * L / 48)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) onset
  have hh : 0 < 1 - Real.exp (-(d * L / 48)) := by linarith
  refine ⟨by linarith, (div_le_iff₀ hh).mpr ?_⟩
  have ht : 2 * (N : ℝ) * Real.exp (-(d * L / 48)) ^ m ≤ Real.exp (-(d * G / 100)) := by
    refine (mul_le_mul_of_nonneg_right vol (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hm hd, mul_nonneg hd hg]
  linarith only [ht, mul_le_mul_of_nonneg_left hs (Real.exp_pos (-(d * G / 100))).le]

end RoughRates
end
end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! The exact product test and its arithmetic mean sufficient condition. -/

/-- If the mean loss is at least 1 - t then the product is at most t^n.
The statement includes a vanished coordinate and the empty product. -/
theorem band_product (n : ℕ) (q : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (hq : ∀ j < n, 0 ≤ q j)
    (hloss : (n : ℝ) * (1 - t) ≤ ∑ j ∈ Finset.range n, (1 - q j)) :
    (∏ j ∈ Finset.range n, q j) ≤ t ^ n := by
  have h := Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D.product_loss n
    (fun j ↦ 1 - q j / t) zero_le_one le_rfl
    (fun j hj ↦ sub_le_self 1 (div_nonneg (hq j hj) ht.le))
  have hs : 0 ≤ ∑ j ∈ Finset.range n, (1 - q j / t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← Finset.sum_div, sub_nonneg, div_le_iff₀ ht]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hloss
    linarith only [hloss]
  simp only [one_mul, sub_sub_cancel, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range] at h
  apply (div_le_one (pow_pos ht n)).mp
  exact h.trans (Real.exp_le_one_iff.mpr (by linarith only [hs]))

/-- The same threshold applies to the diffusive test with c = 128/131
and the explicit spectral test with c = 8/9. Retain all missing mass
even when d counts only the loss on a restricted sector. -/
theorem certified_deficits (n : ℕ) (q mass d : ℕ → ℝ) {t c : ℝ} (hc : 0 < c)
    (step : ∀ j < n, q j ≤ mass j - c * d j)
    (loss : c⁻¹ * ((n : ℝ) * (1 - t) - ∑ j ∈ Finset.range n, (1 - mass j)) ≤
      ∑ j ∈ Finset.range n, d j) :
    (n : ℝ) * (1 - t) ≤ ∑ j ∈ Finset.range n, (1 - q j) := by
  have h := mul_le_mul_of_nonneg_left loss hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
  calc
    _ ≤ (∑ j ∈ Finset.range n, (1 - mass j)) + c * ∑ j ∈ Finset.range n, d j := by
      linarith only [h]
    _ = ∑ j ∈ Finset.range n, (1 - mass j + c * d j) := by
      rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by linarith only [step j (Finset.mem_range.mp hj)]

section Components

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Arbitrary nonnegative retention factors can include a zero best
Gram price. Only the initial and final inner products are identified. -/
theorem retained_component (n : ℕ) (x y : ℕ → E) (q : ℕ → ℝ)
    (hq : ∀ j < n, 0 ≤ q j)
    (keep : ∀ j < n, ⟪x j, y j⟫_ℝ = ⟪x (j + 1), y (j + 1)⟫_ℝ)
    (step : ∀ j < n, ‖x (j + 1)‖ ^ 2 ≤ q j * ‖x j‖ ^ 2) :
    ⟪x 0, y 0⟫_ℝ ^ 2 ≤ ‖x 0‖ ^ 2 * ‖y n‖ ^ 2 * ∏ j ∈ Finset.range n, q j := by
  have h : ⟪x 0, y 0⟫_ℝ = ⟪x n, y n⟫_ℝ ∧
      ‖x n‖ ^ 2 ≤ ‖x 0‖ ^ 2 * ∏ j ∈ Finset.range n, q j := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih (fun j hj ↦ hq j (by omega)) (fun j hj ↦ keep j (by omega))
        (fun j hj ↦ step j (by omega))
      refine ⟨h₁.trans (keep n (Nat.lt_succ_self _)), (step n (Nat.lt_succ_self _)).trans ?_⟩
      rw [Finset.prod_range_succ, ← mul_assoc, mul_comm _ (q n)]
      exact mul_le_mul_of_nonneg_left h₂ (hq n (Nat.lt_succ_self _))
  rw [h.1]
  exact Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D.endpoint h.2 le_rfl

/-- In (15) the three terminal squared norms sum to at most l F².
The test (17) is written with a positive candidate threshold t and
a numerical check on t^n, so there is no division by a zero energy. -/
theorem retained_trial (n : ℕ) (x y : Fin 3 → ℕ → E) (q : Fin 3 → ℕ → ℝ)
    {t l F B J R : ℝ} (ht : 0 < t)
    (hq : ∀ a j, j < n → 0 ≤ q a j)
    (keep : ∀ a j, j < n → ⟪x a j, y a j⟫_ℝ = ⟪x a (j + 1), y a (j + 1)⟫_ℝ)
    (step : ∀ a j, j < n → ‖x a (j + 1)‖ ^ 2 ≤ q a j * ‖x a j‖ ^ 2)
    (hi : ∀ a, ‖x a 0‖ ^ 2 ≤ B ^ 2)
    (hf : (∑ a, ‖y a n‖ ^ 2) ≤ l * F ^ 2)
    (loss : ∀ a, (n : ℝ) * (1 - t) ≤ ∑ j ∈ Finset.range n, (1 - q a j))
    (price : B ^ 2 * (l * F ^ 2) * t ^ n ≤ (J / R ^ 2) ^ 2) :
    (∑ a, ⟪x a 0, y a 0⟫_ℝ ^ 2) ≤ (J / R ^ 2) ^ 2 := by
  calc
    _ ≤ ∑ a, B ^ 2 * ‖y a n‖ ^ 2 * t ^ n := by
      apply Finset.sum_le_sum
      intro a _
      refine (retained_component n (x a) (y a) (q a) (hq a) (keep a) (step a)).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hi a) (sq_nonneg _))
        (band_product n (q a) ht (hq a) (loss a))
        (Finset.prod_nonneg fun j hj ↦ hq a j (Finset.mem_range.mp hj))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = B ^ 2 * (∑ a, ‖y a n‖ ^ 2) * t ^ n := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ B ^ 2 * (l * F ^ 2) * t ^ n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (sq_nonneg _)) (pow_nonneg ht.le _)
    _ ≤ _ := price

end Components

section Localized

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The same trial argument enters both the denominator and the
approximation error. A zero localized square is allowed. -/
theorem localized_vector (φ H : Ω → ℝ) (J U : Ω → E) (B : Ω → ℝ)
    {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hh : ∀ z, 0 < H z)
    (hU : ∀ z, ‖U z‖ ^ 2 ≤ B z)
    (herr : ∀ z, ‖(H z)⁻¹ • J z - U z‖ ≤ e)
    (ij : Integrable (fun z ↦ φ z ^ 2 * ‖J z‖ ^ 2) μ)
    (iw : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2) μ)
    (ib : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2 * B z) μ)
    (price : (∫ z, φ z ^ 2 * H z ^ 2 * B z ∂μ) ≤
      p ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ) :
    (∫ z, φ z ^ 2 * ‖J z‖ ^ 2 ∂μ) ≤ (p + e) ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ := by
  refine Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D.localized φ H
    (fun z ↦ ‖J z‖) B hp he hh ?_ ij iw ib price
  intro z
  refine ⟨‖U z‖, hU z, ?_⟩
  have h := (abs_norm_sub_norm_le ((H z)⁻¹ • J z) (U z)).trans (herr z)
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hh z)), mul_comm,
    ← div_eq_mul_inv] at h

/-- The signed column is formed before squaring even on outer shells.
No integrability assumptions are required on the two separated terms. -/
theorem signed_gram (φ H : Ω → ℝ) (G L U : Ω → E) (B : Ω → ℝ)
    {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) (hh : ∀ z, 0 < H z)
    (hU : ∀ z, ‖U z‖ ^ 2 ≤ B z)
    (herr : ∀ z, ‖(H z)⁻¹ • (G z - L z) - U z‖ ≤ e)
    (ij : Integrable (fun z ↦ φ z ^ 2 * ‖G z - L z‖ ^ 2) μ)
    (iw : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2) μ)
    (ib : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2 * B z) μ)
    (price : (∫ z, φ z ^ 2 * H z ^ 2 * B z ∂μ) ≤
      p ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ) :
    (∫ z, φ z ^ 2 * (‖G z‖ ^ 2 + ‖L z‖ ^ 2 - 2 * ⟪G z, L z⟫_ℝ) ∂μ) ≤
      (p + e) ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ := by
  have h := localized_vector φ H (fun z ↦ G z - L z) U B hp he hh hU herr ij iw ib price
  have idn (z : Ω) : ‖G z - L z‖ ^ 2 =
      ‖G z‖ ^ 2 + ‖L z‖ ^ 2 - 2 * ⟪G z, L z⟫_ℝ := by rw [norm_sub_sq_real]; ring
  simpa only [idn] using h

end Localized

section Weighted

variable {ι : Type*}

/-- Squared two-column price with precisely the two CG418 weights. -/
def trialCost (I : Finset ι) (ω L C : ι → ℝ) :=
  ∑ i ∈ I, (ω i * L i ^ 2 + ω i ^ 2 * C i ^ 2)

/-- Minkowski with the likelihood and the signed correction on the same
list. No cancellation between different trials is assumed. -/
theorem weighted_triangle (I : Finset ι) {ω L C L' C' : ι → ℝ}
    {A B : ℝ} (hw : ∀ i ∈ I, 0 ≤ ω i) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : trialCost I ω L C ≤ A ^ 2) (h' : trialCost I ω L' C' ≤ B ^ 2) :
    trialCost I ω (fun i ↦ L i + L' i) (fun i ↦ C i + C' i) ≤ (A + B) ^ 2 := by
  let f := fun i ↦ ω i * L i ^ 2 + ω i ^ 2 * C i ^ 2
  let g := fun i ↦ ω i * L' i ^ 2 + ω i ^ 2 * C' i ^ 2
  let r := fun i ↦ ω i * L i * L' i + ω i ^ 2 * C i * C' i
  have hf (i) (hi : i ∈ I) : 0 ≤ f i :=
    add_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hg (i) (hi : i ∈ I) : 0 ≤ g i :=
    add_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hfg (i) (hi : i ∈ I) : r i ^ 2 ≤ f i * g i := by
    unfold r f g
    linarith only [mul_nonneg (pow_nonneg (hw i hi) 3) (sq_nonneg (L i * C' i - L' i * C i))]
  have hp : (∑ i ∈ I, r i) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow]
    exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hf hg hfg).trans
      (mul_le_mul h h' (Finset.sum_nonneg hg) (sq_nonneg _))
  have hc := le_of_sq_le_sq hp (mul_nonneg ha hb)
  change (∑ i ∈ I, f i) ≤ A ^ 2 at h
  change (∑ i ∈ I, g i) ≤ B ^ 2 at h'
  calc
    _ = (∑ i ∈ I, f i) + 2 * (∑ i ∈ I, r i) + ∑ i ∈ I, g i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      unfold trialCost
      apply Finset.sum_congr rfl
      intro i _
      unfold f g r
      ring
    _ ≤ _ := by linarith only [h, h', hc]

/-- Uniform upper prices with no additional weight on the outer shell. -/
theorem constant_cost (I : Finset ι) {ω L C : ι → ℝ} {R n u v : ℝ}
    (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hl : ∀ i ∈ I, L i ^ 2 ≤ u ^ 2) (hs : ∀ i ∈ I, C i ^ 2 ≤ v ^ 2) :
    trialCost I ω L C ≤ 2304 * n * R ^ 4 * (u ^ 2 + v ^ 2) := by
  calc
    _ ≤ ∑ _i ∈ I, (u ^ 2 + v ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h₀,h₁⟩ := hw i hi
      have h₂ : ω i ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ h₀ h₁ 2
      exact add_le_add
        ((mul_le_of_le_one_left (sq_nonneg _) h₁).trans (hl i hi))
        ((mul_le_of_le_one_left (sq_nonneg _) h₂).trans (hs i hi))
    _ = (I.card : ℝ) * (u ^ 2 + v ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem pivot_allocation (I : Finset ι) {ω L C : ι → ℝ} {R n J K : ℝ}
    (hR : 0 < R) (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hl : ∀ i ∈ I, L i ^ 2 ≤ (J / R ^ 2) ^ 2)
    (hs : ∀ i ∈ I, C i ^ 2 ≤ (K / R ^ 2) ^ 2) :
    trialCost I ω L C ≤ 2304 * (J ^ 2 + K ^ 2) * n := by
  refine (constant_cost I hc hw hl hs).trans_eq ?_
  field_simp

/-- Formula (16). The input price U can come from the integrated
two-sided Gram tests without individual pivot allocations. The tail Δ
is shared, whereas the two source sizes are different. -/
theorem comparison_budget (I : Finset ι) {ω L C : ι → ℝ}
    {n R β Δ U : ℝ} (BL BC : ℝ)
    (hn : 0 ≤ n) (hR : 0 < R) (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ) (hU : 0 ≤ U)
    (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hp : trialCost I ω L C ≤ U ^ 2) :
    trialCost I ω (fun i ↦ L i + 12 * β * BL * Δ + 1 / R ^ 16)
      (fun i ↦ C i + 12 * β * BC * Δ + 1 / R ^ 16) ≤
      (U + 576 * √n * β * R ^ 2 * √(BL ^ 2 + BC ^ 2) * Δ + 48 * √(2 * n) / R ^ 14) ^ 2 := by
  let A := 576 * √n * β * R ^ 2 * √(BL ^ 2 + BC ^ 2) * Δ
  let B := 48 * √(2 * n) / R ^ 14
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have ha' : trialCost I ω (fun _ ↦ 12 * β * BL * Δ) (fun _ ↦ 12 * β * BC * Δ) ≤ A ^ 2 := by
    refine (constant_cost I (u := 12 * β * BL * Δ) (v := 12 * β * BC * Δ)
      hc hw (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).trans_eq ?_
    unfold A
    simp only [mul_pow, Real.sq_sqrt hn,
      Real.sq_sqrt (add_nonneg (sq_nonneg BL) (sq_nonneg BC))]
    ring
  have hb' : trialCost I ω (fun _ ↦ 1 / R ^ 16) (fun _ ↦ 1 / R ^ 16) ≤ B ^ 2 := by
    refine (constant_cost I (u := 1 / R ^ 16) (v := 1 / R ^ 16)
      hc hw (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).trans_eq ?_
    unfold B
    rw [div_pow (48 * _), mul_pow, Real.sq_sqrt (show 0 ≤ 2 * n by positivity)]
    field_simp
    ring
  have hw' := fun i hi ↦ (hw i hi).1
  exact weighted_triangle I hw' (add_nonneg hU ha) hb
    (weighted_triangle I hw' hU ha hp ha') hb'

end Weighted

end

end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

open scoped InnerProductSpace
open Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D
open Aperanton.DiffusiveDeficitsOfTheSignedWilsonOverlaps4D

set_option autoImplicit false
noncomputable section

/-- W holds the original wall slots. E uses the interior masked measure
and a fair coin. The transfer is specified by its defining weak pairing.
The two lifts include the endpoint projections. -/
structure Band (W E : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  width : ℕ
  L : ℕ → Submodule ℝ E
  P : Submodule ℝ E
  Q : Submodule ℝ E
  S : Submodule ℝ W
  [levels : ∀ i, (L i).HasOrthogonalProjection]
  [pProj : P.HasOrthogonalProjection]
  [qProj : Q.HasOrthogonalProjection]
  [sProj : S.HasOrthogonalProjection]
  localize : distantLevels L width
  sweep : parityRedraw L P Q width
  input : W →ₗ[ℝ] E
  output : W →ₗ[ℝ] E
  A : W →ₗ[ℝ] W
  J : W →ₗ[ℝ] W
  weak : ∀ x y, ⟪A x, y⟫_ℝ = ⟪input x, output y⟫_ℝ
  inBound : ∀ x, ‖input x‖ ≤ ‖x‖
  outBound : ∀ y, ‖output y‖ ≤ ‖y‖
  left : ∀ x, input x ∈ Q ∧ ∀ i, 0 < i → i ≤ width → input x ∈ L i
  right : ∀ y i, i < width → output y ∈ L i
  shift : ∀ w ∈ Sᗮ, J w ∈ Sᗮ ∧ ‖J w‖ ≤ ‖w‖

attribute [local instance] Band.levels Band.pProj Band.qProj Band.sProj

namespace Band

variable {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : Band W E)

def full (x : W) := b.S.starProjection (b.A x) + b.J (b.Sᗮ.starProjection (b.A x))

def advance (x y : W) :=
  lines (direction (b.S.starProjection y)) (direction (b.Sᗮ.starProjection y))
    (b.S.starProjection (b.A x)) (b.J (b.Sᗮ.starProjection (b.A x)))

theorem difference (x x' y : W) :
    b.advance (x - x') y = b.advance x y - b.advance x' y := by
  simp only [advance, map_sub, lines_signed]

theorem advance_pair (x y : W) : ⟪b.advance x y, y⟫_ℝ = ⟪b.full x, y⟫_ℝ :=
  lines_pair b.S (b.S.starProjection_apply_mem _)
    (b.shift _ (b.Sᗮ.starProjection_apply_mem _)).1 y

theorem advance_energy (x y : W) : ‖b.advance x y‖ ^ 2 ≤ ‖b.A x‖ ^ 2 := by
  let u := direction (b.S.starProjection y)
  let v := direction (b.Sᗮ.starProjection y)
  let g := b.S.starProjection (b.A x)
  let f := b.Sᗮ.starProjection (b.A x)
  have hv : v ∈ b.Sᗮ := b.Sᗮ.smul_mem _ (b.Sᗮ.starProjection_apply_mem _)
  have ho : ⟪u, v⟫_ℝ = 0 := direction_fast b.S hv y
  have ha : ‖⟪g, u⟫_ℝ • u‖ ≤ ‖g‖ := projected_norm (direction_norm _) _
  have hc : ‖⟪b.J f, v⟫_ℝ • v‖ ≤ ‖f‖ :=
    (projected_norm (direction_norm _) _).trans (b.shift _ (b.Sᗮ.starProjection_apply_mem _)).2
  change ‖⟪g, u⟫_ℝ • u + ⟪b.J f, v⟫_ℝ • v‖ ^ 2 ≤ _
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho,
    mul_zero, mul_zero, mul_zero, add_zero]
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    (pow_le_pow_left₀ (norm_nonneg _) hc 2)).trans_eq
      (Submodule.norm_sq_eq_add_norm_sq_projection (b.A x) b.S).symm

/-- The residual estimate applies to the entire transfer before either
coordinate is discarded. Signed inputs can share the same projection. -/
theorem transfer_residual {ι : Type*} [Finite ι] (f : ι → W) (a : ι) :
    ‖b.A (f a)‖ ^ 2 ≤
      ‖residual b.P b.Q (fun c ↦ b.input (f c)) b.width (b.input (f a))‖ ^ 2 := by
  let z := residual b.P b.Q (fun c ↦ b.input (f c)) b.width (b.input (f a))
  let v := b.A (f a)
  have hv : b.output v ∈ (differences b.P b.Q (fun c ↦ b.input (f c)) b.width)ᗮ := by
    apply orthogonal_differences
    intro c
    exact parity_moments b.L b.P b.Q b.localize b.sweep
      (b.left (f c)).1 (b.left (f c)).2 (b.right v)
  have hp : ⟪z, b.output v⟫_ℝ = ‖v‖ ^ 2 :=
    (residual_unchanged b.P b.Q _ _ hv).trans
      ((b.weak (f a) v).symm.trans (real_inner_self_eq_norm_sq v))
  have h := abs_real_inner_le_norm z (b.output v)
  rw [hp, abs_of_nonneg (sq_nonneg _)] at h
  have hu := h.trans (mul_le_mul_of_nonneg_left (b.outBound v) (norm_nonneg _))
  change ‖v‖ ^ 2 ≤ ‖z‖ ^ 2
  nlinarith only [hu, sq_nonneg (‖z‖ - ‖v‖)]

/-- The width includes the final step to the outer wall. -/
theorem transfer_heat (x : W) {s : ℕ} (hn : 0 < b.width) (hs : 32 * s ≤ b.width ^ 2) :
    ‖b.A x‖ ^ 2 ≤ ‖b.input x‖ ^ 2 -
      128 / 131 * (‖b.input x‖ ^ 2 - ‖(redraw b.P b.Q)^[s] (b.input x)‖ ^ 2) :=
  (b.transfer_residual (fun _ : Unit ↦ x) ()).trans
    (residual_heat b.P b.Q (fun _ : Unit ↦ b.input x) (fun _ ↦ (b.left x).1) () hn hs)

/-- Division by zero in the field makes the deficit one for zero input. -/
def slowDeficit (x y : W) :=
  1 - ⟪b.S.starProjection (b.A x), direction (b.S.starProjection y)⟫_ℝ ^ 2 / ‖x‖ ^ 2

theorem signed_deficit (x y : W) {s : ℕ} (hn : 0 < b.width) (hs : 32 * s ≤ b.width ^ 2) :
    1 - ‖b.input x‖ ^ 2 / ‖x‖ ^ 2 +
        128 / 131 * ((‖b.input x‖ ^ 2 - ‖(redraw b.P b.Q)^[s] (b.input x)‖ ^ 2) /
          ‖x‖ ^ 2) ≤ b.slowDeficit x y := by
  let u := direction (b.S.starProjection y)
  have h := (abs_real_inner_le_norm (b.S.starProjection (b.A x)) u).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (direction_norm _)).trans
      (b.S.norm_starProjection_apply_le _))
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  have hd := div_le_div_of_nonneg_right (h'.trans (b.transfer_heat x hn hs)) (sq_nonneg ‖x‖)
  rw [sub_div, mul_div_assoc] at hd
  unfold slowDeficit
  dsimp [u] at hd
  linarith only [hd]

/-- A retention price requiring only the input and its autocorrelation. -/
def retention (s : ℕ) (x : W) : ℝ :=
  (‖b.input x‖ ^ 2 - 128 / 131 *
    (‖b.input x‖ ^ 2 - ‖(redraw b.P b.Q)^[s] (b.input x)‖ ^ 2)) / ‖x‖ ^ 2

theorem retention_nonneg (s : ℕ) (x : W) : 0 ≤ b.retention s x := by
  apply div_nonneg _ (sq_nonneg _)
  linarith only [sq_nonneg ‖b.input x‖, sq_nonneg ‖(redraw b.P b.Q)^[s] (b.input x)‖]

theorem retention_le (s : ℕ) (x : W) : b.retention s x ≤ 1 := by
  have hd : ‖(redraw b.P b.Q)^[s] (b.input x)‖ ≤ ‖b.input x‖ := by
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact (b.Q.norm_starProjection_apply_le _).trans
        ((b.P.norm_starProjection_apply_le _).trans ih)
  by_cases hx : x = 0
  · simp [retention, hx]
  apply (div_le_one (pow_pos (norm_pos_iff.mpr hx) 2)).mpr
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2,
    pow_le_pow_left₀ (norm_nonneg _) (b.inBound x) 2]

theorem advance_heat (x y : W) {s : ℕ} (hn : 0 < b.width) (hs : 32 * s ≤ b.width ^ 2) :
    ‖b.advance x y‖ ^ 2 ≤ b.retention s x * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · refine (b.advance_energy x y).trans ?_
    simp [hx]
  rw [retention, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  exact (b.advance_energy x y).trans (b.transfer_heat x hn hs)

end Band

section Path

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  (bands : ∀ j, Band W (E j))

/-- A single signed scalar run. The incoming wall and the suffixes are
in the original Hilbert norm. Each masked norm can live in its own space. -/
def arrival (y : ℕ → W) (x : W) : ℕ → W
  | 0 => x
  | j + 1 => (bands j).advance (arrival y x j) (y (j + 1))

theorem arrival_signed (y : ℕ → W) (g l : W) (j : ℕ) :
    arrival bands y (g - l) j = arrival bands y g j - arrival bands y l j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [arrival, ih, Band.difference, arrival, arrival]

def pathPrice (s : ℕ → ℕ) (y : ℕ → W) (x : W) (j : ℕ) :=
  (bands j).retention (s j) (arrival bands y x j)

/-- From the transfer law and backward adjoints to the whole signed
product. No loss assumption, singular rank bound or survival divisor. -/
theorem path_bound (n : ℕ) (s : ℕ → ℕ) (y : ℕ → W) (x : W)
    (width : ∀ j < n, 0 < (bands j).width)
    (time : ∀ j < n, 32 * s j ≤ (bands j).width ^ 2)
    (back : ∀ j < n, ∀ w, ⟪w, y j⟫_ℝ = ⟪(bands j).full w, y (j + 1)⟫_ℝ) :
    ⟪x, y 0⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y n‖ ^ 2 *
      ∏ j ∈ Finset.range n, pathPrice bands s y x j := by
  refine retained_component n (arrival bands y x) y (pathPrice bands s y x)
    (fun j _ ↦ (bands j).retention_nonneg _ _) ?_ ?_
  · intro j hj
    rw [arrival, Band.advance_pair, back j hj]
  · intro j hj
    exact (bands j).advance_heat _ _ (width j hj) (time j hj)

/-- The sufficient arithmetic-mean test for one current, all three
directions. Instantiate with the likelihood or with the signed difference.
The latter subtracts before any possible normalization. -/
theorem path_trial (n : ℕ) (s : ℕ → ℕ) (y : Fin 3 → ℕ → W) (x : W)
    {t l F B J R : ℝ} (ht : 0 < t)
    (width : ∀ j < n, 0 < (bands j).width)
    (time : ∀ j < n, 32 * s j ≤ (bands j).width ^ 2)
    (back : ∀ a j, j < n → ∀ w,
      ⟪w, y a j⟫_ℝ = ⟪(bands j).full w, y a (j + 1)⟫_ℝ)
    (hi : ‖x‖ ^ 2 ≤ B ^ 2)
    (hf : (∑ a, ‖y a n‖ ^ 2) ≤ l * F ^ 2)
    (loss : ∀ a, (n : ℝ) * (1 - t) ≤
      ∑ j ∈ Finset.range n, (1 - pathPrice bands s (y a) x j))
    (price : B ^ 2 * (l * F ^ 2) * t ^ n ≤ (J / R ^ 2) ^ 2) :
    (∑ a, ⟪x, y a 0⟫_ℝ ^ 2) ≤ (J / R ^ 2) ^ 2 := by
  refine retained_trial n (fun a ↦ arrival bands (y a) x) y
    (fun a ↦ pathPrice bands s (y a) x) ht
    (fun _ j _ ↦ (bands j).retention_nonneg _ _) ?_ ?_ (fun _ ↦ hi) hf loss price
  · intro a j hj
    rw [arrival, Band.advance_pair, back a j hj]
  · intro a j hj
    exact (bands j).advance_heat _ _ (width j hj) (time j hj)

end Path

end

end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

open scoped InnerProductSpace
open MeasureTheory
noncomputable section
set_option autoImplicit false

/-- Data at a single pinned trial. The same frame, transfers and suffixes
are used for the two columns. UC is the signed correction.
The data do not assume any estimate of the return. -/
structure SignedReturn {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (UL UC : V) where
  W : Type*
  E : ℕ → Type*
  [nw : NormedAddCommGroup W]
  [iw : InnerProductSpace ℝ W]
  [ne : ∀ j, NormedAddCommGroup (E j)]
  [ie : ∀ j, InnerProductSpace ℝ (E j)]
  n : ℕ
  b : ∀ j, Band W (E j)
  s : ℕ → ℕ
  y : Fin 3 → ℕ → W
  g : W
  l : W
  frame : Fin 3 → V →ₗ[ℝ] ℝ
  parseval : ∀ z, ‖z‖ ^ 2 = ∑ a, (frame a z) ^ 2
  likelihood : ∀ a, frame a UL = ⟪l, y a 0⟫_ℝ
  ordinary : ∀ a, frame a (UC + UL) = ⟪g, y a 0⟫_ℝ
  width : ∀ j < n, 0 < (b j).width
  time : ∀ j < n, 32 * s j ≤ (b j).width ^ 2
  back : ∀ a j, j < n → ∀ w, ⟪w, y a j⟫_ℝ = ⟪(b j).full w, y a (j + 1)⟫_ℝ

attribute [local instance] SignedReturn.nw SignedReturn.iw SignedReturn.ne SignedReturn.ie

namespace SignedReturn

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {UL UC : V}
  (r : SignedReturn UL UC)

/-- Compute the localized majorant directly from the three time series. -/
def majorant (x : r.W) : ℝ :=
  ∑ a, ‖x‖ ^ 2 * ‖r.y a r.n‖ ^ 2 *
    ∏ j ∈ Finset.range r.n, pathPrice r.b r.s (r.y a) x j

def prices := (r.majorant r.l, r.majorant (r.g - r.l))

theorem correction (a : Fin 3) : r.frame a UC = ⟪r.g - r.l, r.y a 0⟫_ℝ := by
  have h := r.ordinary a
  rw [map_add, r.likelihood] at h
  rw [inner_sub_left, ← h, add_sub_cancel_right]

theorem majorant_le (z : V) (x : r.W)
    (hz : ∀ a, r.frame a z = ⟪x, r.y a 0⟫_ℝ) :
    ‖z‖ ^ 2 ≤ r.majorant x := by
  rw [r.parseval]
  apply Finset.sum_le_sum
  intro a _
  rw [hz]
  exact path_bound r.b r.n r.s (r.y a) x r.width r.time (r.back a)

theorem both : ‖UL‖ ^ 2 ≤ r.prices.1 ∧ ‖UC‖ ^ 2 ≤ r.prices.2 :=
  ⟨r.majorant_le UL r.l r.likelihood, r.majorant_le UC (r.g - r.l) r.correction⟩

end SignedReturn

end

end Aperanton.PinnedWilsonDeficitComparison4D

namespace Aperanton.PinnedWilsonDeficitComparison4D

open MeasureTheory
open scoped InnerProductSpace
set_option autoImplicit false

variable {ι : Type*}

/-- Both quadratic forms of CG418 (51) and the weighted estimate (16)
from the two signed return majorants. The index k ranges over the allowed
tests at the given pivot. The shell and polynomial tail are both included
in Δ for the retained run. The denominator H is common to both forms. -/
theorem comparison51 {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) {κ : ι → Type*} (φ : (i : ι) → κ i → Ω → ℝ)
    (H : ι → Ω → ℝ) (G L UL UC : ι → Ω → E)
    (run : ∀ i z, SignedReturn (UL i z) (UC i z))
    {ω pL pC : ι → ℝ} {n R β Δ U BL BC : ℝ}
    (hn : 0 ≤ n) (hR : 0 < R) (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ)
    (hU : 0 ≤ U) (hBL : 0 ≤ BL) (hBC : 0 ≤ BC)
    (hc : (I.card : ℝ) ≤ 2304 * n * R ^ 4)
    (hw : ∀ i ∈ I, 0 ≤ ω i ∧ ω i ≤ 1)
    (hp : trialCost I ω pL pC ≤ U ^ 2)
    (hpL : ∀ i ∈ I, 0 ≤ pL i) (hpC : ∀ i ∈ I, 0 ≤ pC i)
    (hh : ∀ i ∈ I, ∀ z, 0 < H i z)
    (errL : ∀ i ∈ I, ∀ z, ‖(H i z)⁻¹ • L i z - UL i z‖ ≤
      12 * β * BL * Δ + 1 / R ^ 16)
    (errC : ∀ i ∈ I, ∀ z, ‖(H i z)⁻¹ • (G i z - L i z) - UC i z‖ ≤
      12 * β * BC * Δ + 1 / R ^ 16)
    (iw : ∀ i ∈ I, ∀ k, Integrable (fun z ↦ φ i k z ^ 2 * H i z ^ 2) μ)
    (ijL : ∀ i ∈ I, ∀ k, Integrable (fun z ↦ φ i k z ^ 2 * ‖L i z‖ ^ 2) μ)
    (ijC : ∀ i ∈ I, ∀ k, Integrable (fun z ↦ φ i k z ^ 2 * ‖G i z - L i z‖ ^ 2) μ)
    (ibL : ∀ i ∈ I, ∀ k,
      Integrable (fun z ↦ φ i k z ^ 2 * H i z ^ 2 * (run i z).prices.1) μ)
    (ibC : ∀ i ∈ I, ∀ k,
      Integrable (fun z ↦ φ i k z ^ 2 * H i z ^ 2 * (run i z).prices.2) μ)
    (priceL : ∀ i ∈ I, ∀ k,
      (∫ z, φ i k z ^ 2 * H i z ^ 2 * (run i z).prices.1 ∂μ) ≤
      pL i ^ 2 * ∫ z, φ i k z ^ 2 * H i z ^ 2 ∂μ)
    (priceC : ∀ i ∈ I, ∀ k,
      (∫ z, φ i k z ^ 2 * H i z ^ 2 * (run i z).prices.2 ∂μ) ≤
      pC i ^ 2 * ∫ z, φ i k z ^ 2 * H i z ^ 2 ∂μ) :
    (∀ i ∈ I, ∀ k,
      (∫ z, φ i k z ^ 2 * ‖L i z‖ ^ 2 ∂μ) ≤
        (pL i + 12 * β * BL * Δ + 1 / R ^ 16) ^ 2 * ∫ z, φ i k z ^ 2 * H i z ^ 2 ∂μ ∧
      (∫ z, φ i k z ^ 2 * (‖G i z‖ ^ 2 + ‖L i z‖ ^ 2 - 2 * ⟪G i z, L i z⟫_ℝ) ∂μ) ≤
        (pC i + 12 * β * BC * Δ + 1 / R ^ 16) ^ 2 * ∫ z, φ i k z ^ 2 * H i z ^ 2 ∂μ) ∧
    trialCost I ω (fun i ↦ pL i + 12 * β * BL * Δ + 1 / R ^ 16)
      (fun i ↦ pC i + 12 * β * BC * Δ + 1 / R ^ 16) ≤
      (U + 576 * √n * β * R ^ 2 * √(BL ^ 2 + BC ^ 2) * Δ + 48 * √(2 * n) / R ^ 14) ^ 2 := by
  refine ⟨?_, comparison_budget I BL BC hn hR hβ hΔ hU hc hw hp⟩
  intro i hi k
  constructor
  · rw [add_assoc (pL i)]
    exact localized_vector (φ i k) (H i) (L i) (UL i)
      (fun z ↦ (run i z).prices.1) (hpL i hi)
      (by positivity) (hh i hi) (fun z ↦ (run i z).both.1)
      (errL i hi) (ijL i hi k)
      (iw i hi k) (ibL i hi k) (priceL i hi k)
  · rw [add_assoc (pC i)]
    exact signed_gram (φ i k) (H i) (G i) (L i) (UC i)
      (fun z ↦ (run i z).prices.2) (hpC i hi)
      (by positivity) (hh i hi) (fun z ↦ (run i z).both.2)
      (errC i hi) (ijC i hi k)
      (iw i hi k) (ibC i hi k) (priceC i hi k)

end Aperanton.PinnedWilsonDeficitComparison4D
