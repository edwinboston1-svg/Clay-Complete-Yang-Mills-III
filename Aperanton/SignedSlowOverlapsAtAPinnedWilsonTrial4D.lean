import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Signed slow overlaps at a pinned Wilson trial

A band has orthogonal slow and fast outputs. Keep only the slow line seen
by the backward force. This preserves the final signed pairing, even on
the direct sum that records the retained polynomial degrees. The loss
bound uses the compressed forward inputs. It can be applied direction by
direction to either current. The final integral uses one common square.

The companion note identifies the operators for the pinned law. Neither
a spectral gap nor small overlap on typical Wilson histories is proved.
-/

namespace Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D

open scoped InnerProductSpace
open MeasureTheory
set_option autoImplicit false
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector u is the normalized slow part of the backward prediction,
or zero when this part vanishes. -/
def keep (u b f : E) : E := ⟪b, u⟫_ℝ • u + f

theorem signed (u b g f h : E) :
    keep u (b - g) (f - h) = keep u b f - keep u g h := by
  simp only [keep, inner_sub_left, sub_smul]
  abel

/-- The discarded part has zero pairing against the whole suffix. -/
theorem preserve {u b y : E} (f : E)
    (h : ⟪b, y⟫_ℝ = ⟪b, u⟫_ℝ * ⟪u, y⟫_ℝ) :
    ⟪keep u b f, y⟫_ℝ = ⟪b + f, y⟫_ℝ := by
  rw [keep, inner_add_left, real_inner_smul_left, inner_add_left, h]

/-- An explicit choice which also covers the zero projection. -/
def direction (v : E) : E := ‖v‖⁻¹ • v

theorem direction_norm (v : E) : ‖direction v‖ ≤ 1 := by
  by_cases h : v = 0
  · simp [direction, h]
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem direction_pair (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    {b : E} (hb : b ∈ P) (y : E) :
    ⟪b, y⟫_ℝ = ⟪b, direction (P.starProjection y)⟫_ℝ *
      ⟪direction (P.starProjection y), y⟫_ℝ := by
  have hh (a : E) (ha : a ∈ P) : ⟪a, y⟫_ℝ = ⟪a, P.starProjection y⟫_ℝ := by
    rw [← P.inner_starProjection_left_eq_right, P.starProjection_eq_self_iff.mpr ha]
  rw [direction, real_inner_smul_right, real_inner_smul_left, hh b hb,
    hh _ (P.starProjection_apply_mem y), real_inner_self_eq_norm_sq]
  by_cases hz : P.starProjection y = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp

theorem direction_fast (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    {f : E} (hf : f ∈ Pᗮ) (y : E) :
    ⟪direction (P.starProjection y), f⟫_ℝ = 0 := by
  rw [direction, real_inner_smul_left, (Submodule.mem_orthogonal P f).mp hf _
    (P.starProjection_apply_mem y), mul_zero]

/-- Compress the complementary output too. The vectors u and v belong
to the two orthogonal output spaces at the same band. -/
def lines (u v b f : E) := keep u b (⟪f, v⟫_ℝ • v)

theorem lines_signed (u v b g f h : E) :
    lines u v (b - g) (f - h) = lines u v b f - lines u v g h := by
  rw [lines, inner_sub_left, sub_smul, signed]
  rfl

theorem lines_pair (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    {b f : E} (hb : b ∈ P) (hf : f ∈ Pᗮ) (y : E) :
    ⟪lines (direction (P.starProjection y)) (direction (Pᗮ.starProjection y)) b f, y⟫_ℝ =
      ⟪b + f, y⟫_ℝ := by
  rw [lines, preserve _ (direction_pair P hb y), inner_add_left, real_inner_smul_left,
    ← direction_pair Pᗮ hf y, inner_add_left]

theorem projected_norm {v : E} (hv : ‖v‖ ≤ 1) (f : E) :
    ‖⟪f, v⟫_ℝ • v‖ ≤ ‖f‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans
    ((abs_real_inner_le_norm f v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))

theorem lines_split {v b f : E} {k a : ℝ} (hk : 0 ≤ k) (hv : ‖v‖ ≤ 1)
    (hs : ‖b‖ ^ 2 + k * ‖f‖ ^ 2 ≤ a) :
    ‖b‖ ^ 2 + k * ‖⟪f, v⟫_ℝ • v‖ ^ 2 ≤ a := by
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (projected_norm hv f) 2) hk)) hs

/-- Each new coordinate is a row of the two by two transfer. -/
theorem row (T : E →ₗ[ℝ] E) (u v w : E) (a b : ℝ) :
    ⟪T (a • u + b • v), w⟫_ℝ =
      a * ⟪T u, w⟫_ℝ + b * ⟪T v, w⟫_ℝ := by
  rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]

/-- No norm bound strictly below one follows from the abstract split.
A single perfectly transmitted slow direction saturates it. -/
theorem aligned {u : E} (hu : ‖u‖ = 1) : lines u 0 u 0 = u := by
  simp [lines, keep, hu]

/-- At scale √2 the fast output has squared norm at most half the
complementary input energy. For scale one use k = 4. -/
theorem step {u b f : E} {k a : ℝ} (hk : 1 ≤ k)
    (hu : ‖u‖ ≤ 1) (hf : ⟪u, f⟫_ℝ = 0)
    (hs : ‖b‖ ^ 2 + k * ‖f‖ ^ 2 ≤ a) :
    k * ‖keep u b f‖ ^ 2 ≤ a + (k - 1) * ⟪b, u⟫_ℝ ^ 2 := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (show ‖⟪b, u⟫_ℝ • u‖ ≤ |⟪b, u⟫_ℝ| by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hu) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm b u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)) 2
  rw [sq_abs] at h₁ h₂
  rw [keep, norm_add_sq_real, real_inner_smul_left, hf]
  linarith only [hs, h₂, mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ k)]

/-- A local signed overlap deficit. At a zero input no division is needed. -/
theorem step_loss {u b f x : E} {k d : ℝ} (hk : 1 < k)
    (hu : ‖u‖ ≤ 1) (hf : ⟪u, f⟫_ℝ = 0)
    (hs : ‖b‖ ^ 2 + k * ‖f‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hd : ⟪b, u⟫_ℝ ^ 2 ≤ (1 - d) * ‖x‖ ^ 2) :
    ‖keep u b f‖ ^ 2 ≤ (1 - (1 - 1 / k) * d) * ‖x‖ ^ 2 := by
  have hp : 0 < k := by linarith
  apply le_of_mul_le_mul_left _ hp
  have h := step hk.le hu hf hs
  have h' := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk.le)
  rw [← mul_assoc k, show k * (1 - (1 - 1 / k) * d) = k - (k - 1) * d by
    field_simp]
  linarith only [h, h']

/-- One Hilbert space suffices by lifting the walls into the same
probability space. y is propagated with the original adjoints. -/
theorem traverse (m : ℕ) (x y b f u : ℕ → E) (k : ℝ) (d : ℕ → ℝ)
    (hk : 1 < k)
    (cap : ∀ j < m, d j ≤ 1)
    (adj : ∀ j < m, ⟪x j, y j⟫_ℝ = ⟪b j + f j, y (j + 1)⟫_ℝ)
    (seen : ∀ j < m, ⟪b j, y (j + 1)⟫_ℝ =
      ⟪b j, u j⟫_ℝ * ⟪u j, y (j + 1)⟫_ℝ)
    (next : ∀ j < m, x (j + 1) = keep (u j) (b j) (f j))
    (unit : ∀ j < m, ‖u j‖ ≤ 1)
    (orth : ∀ j < m, ⟪u j, f j⟫_ℝ = 0)
    (split : ∀ j < m, ‖b j‖ ^ 2 + k * ‖f j‖ ^ 2 ≤ ‖x j‖ ^ 2)
    (loss : ∀ j < m, ⟪b j, u j⟫_ℝ ^ 2 ≤ (1 - d j) * ‖x j‖ ^ 2) :
    ⟪x 0, y 0⟫_ℝ = ⟪x m, y m⟫_ℝ ∧
    ‖x m‖ ^ 2 ≤ ‖x 0‖ ^ 2 *
      ∏ j ∈ Finset.range m, (1 - (1 - 1 / k) * d j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨he, hi⟩ := ih (fun j hj ↦ cap j (by omega)) (fun j hj ↦ adj j (by omega))
      (fun j hj ↦ seen j (by omega))
      (fun j hj ↦ next j (by omega)) (fun j hj ↦ unit j (by omega))
      (fun j hj ↦ orth j (by omega)) (fun j hj ↦ split j (by omega))
      (fun j hj ↦ loss j (by omega))
    have hm := Nat.lt_succ_self m
    rw [next m hm, preserve _ (seen m hm), ← adj m hm, Finset.prod_range_succ]
    refine ⟨he, ?_⟩
    have ht := step_loss hk (unit m hm) (orth m hm) (split m hm) (loss m hm)
    have hd : 0 ≤ 1 - (1 - 1 / k) * d m := by
      have hp : 0 < k := by linarith
      have hp1 : 0 ≤ 1 - 1 / k := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      linarith only [mul_le_of_le_one_right hp1 (cap m hm), show 0 ≤ 1 / k by positivity]
    rw [← mul_assoc, mul_comm _ (1 - (1 - 1 / k) * d m)]
    exact ht.trans (mul_le_mul_of_nonneg_left hi hd)

/-- The exact product is also bounded by the exponential of the sum of
the deficits. The conversion does not count subsets of bands. -/
theorem product_loss (m : ℕ) (d : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (cap : ∀ j < m, d j ≤ 1) :
    (∏ j ∈ Finset.range m, (1 - c * d j)) ≤
      Real.exp (-c * ∑ j ∈ Finset.range m, d j) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro j hj
    exact sub_nonneg.mpr ((mul_le_of_le_one_right hc (cap j
      (Finset.mem_range.mp hj))).trans hc')
  · intro j _
    exact (show 1 - c * d j = -c * d j + 1 by ring).trans_le (Real.add_one_le_exp _)

/-- Endpoint pairing bound with a single direction of the external force. -/
theorem endpoint {x y : E} {a b p : ℝ} (hx : ‖x‖ ^ 2 ≤ a * p)
    (hy : ‖y‖ ^ 2 ≤ b) :
    ⟪x, y⟫_ℝ ^ 2 ≤ a * b * p := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, mul_pow] at h
  exact h.trans ((mul_le_mul hx hy (sq_nonneg _) ((sq_nonneg _).trans hx)).trans_eq
    (by ring))

/-- Directional signed return. P is the left singular subspace on
each wall (including all retained slots). The input x follows the
two-line recursion. Only the original suffix pairing is required. -/
theorem signed_return (m : ℕ) (P : ℕ → Submodule ℝ E)
    [∀ j, (P j).HasOrthogonalProjection] (x y b f : ℕ → E) (k : ℝ) (d : ℕ → ℝ)
    (hk : 1 < k)
    (slow : ∀ j < m, b j ∈ P j) (fast : ∀ j < m, f j ∈ (P j)ᗮ)
    (adj : ∀ j < m, ⟪x j, y j⟫_ℝ = ⟪b j + f j, y (j + 1)⟫_ℝ)
    (split : ∀ j < m, ‖b j‖ ^ 2 + k * ‖f j‖ ^ 2 ≤ ‖x j‖ ^ 2)
    (next : ∀ j < m, x (j + 1) = lines (direction ((P j).starProjection (y (j + 1))))
      (direction ((P j)ᗮ.starProjection (y (j + 1)))) (b j) (f j))
    (cap : ∀ j < m, d j ≤ 1)
    (loss : ∀ j < m, ⟪b j, direction ((P j).starProjection (y (j + 1)))⟫_ℝ ^ 2 ≤
      (1 - d j) * ‖x j‖ ^ 2) :
    ⟪x 0, y 0⟫_ℝ = ⟪x m, y m⟫_ℝ ∧
    ⟪x 0, y 0⟫_ℝ ^ 2 ≤ ‖x 0‖ ^ 2 * ‖y m‖ ^ 2 *
      ∏ j ∈ Finset.range m, (1 - (1 - 1 / k) * d j) := by
  let u := fun j ↦ direction ((P j).starProjection (y (j + 1)))
  let v := fun j ↦ direction ((P j)ᗮ.starProjection (y (j + 1)))
  let g := fun j ↦ ⟪f j, v j⟫_ℝ • v j
  have ha (j : ℕ) (hj : j < m) : ⟪x j, y j⟫_ℝ = ⟪b j + g j, y (j + 1)⟫_ℝ := by
    rw [adj j hj, inner_add_left, inner_add_left, direction_pair (P j)ᗮ (fast j hj)]
    unfold g
    rw [real_inner_smul_left]
  have ho (j : ℕ) (_ : j < m) : ⟪u j, g j⟫_ℝ = 0 := by
    have hv : v j ∈ (P j)ᗮ := (P j)ᗮ.smul_mem _ ((P j)ᗮ.starProjection_apply_mem _)
    unfold g
    rw [real_inner_smul_right, direction_fast (P j) hv, mul_zero]
  obtain ⟨he, hn⟩ := traverse m x y b g u k d hk cap ha
    (fun j hj ↦ direction_pair (P j) (slow j hj) _) next (fun j _ ↦ direction_norm _)
    ho (fun j hj ↦ lines_split (by linarith : 0 ≤ k) (direction_norm _) (split j hj)) loss
  refine ⟨he, ?_⟩
  rw [he]
  exact endpoint hn le_rfl

/-- The masked operator uses a subprobability, with no renormalization.
Half the sum of two squares suffices once the missing conditional mass
has been bounded from below. -/
theorem missing_mass {a b t e : ℝ} (ha : a ≤ 1 - e) (hb : b ≤ 1 - e)
    (ht : 2 * |t| ≤ a + b) : |t| ≤ 1 - e := by
  linarith

/-- Squared norm bound for the degree register. Index j records j fast
steps. The last fast output is dropped. -/
theorem register (l : ℕ) (a b f : ℕ → ℝ) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ j < l, b j + k * f (j + 1) ≤ a j)
    (hz : f 0 = 0) (hl : 0 ≤ f l) :
    (∑ j ∈ Finset.range l, b j) + k * (∑ j ∈ Finset.range l, f j) ≤
      ∑ j ∈ Finset.range l, a j := by
  have ht := Finset.sum_le_sum (s := Finset.range l)
    fun j hj ↦ h j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  have hs := Finset.sum_range_sub f l
  rw [Finset.sum_sub_distrib, hz, sub_zero] at hs
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hs, hl])
    hk)) ht

/-- A conditional success probability bounded below by an exponential in
the old action. Jensen in tangent form, allowing the bound to depend on
the actual links before the redraw. -/
theorem shell_failure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (cost chance : Ω → ℝ) {budget : ℝ}
    (hc : Integrable cost μ) (hp : Integrable chance μ)
    (h : ∀ z, Real.exp (-cost z) ≤ chance z) (hb : ∫ z, cost z ∂μ ≤ budget) :
    Real.exp (-budget) ≤ ∫ z, chance z ∂μ := by
  have hl (z : Ω) : Real.exp (-budget) * ((1 + budget) - cost z) ≤ chance z := by
    refine le_trans ?_ (h z)
    rw [show -cost z = -budget + ((1 + budget - cost z) - 1) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by
      simpa using Real.add_one_le_exp ((1 + budget - cost z) - 1)) (Real.exp_pos _).le
  have hi := (integrable_const (μ := μ) (1 + budget)).sub hc
  have ht := integral_mono (hi.const_mul (Real.exp (-budget))) hp hl
  simp only [Pi.sub_apply, integral_const_mul, integral_sub (integrable_const _) hc,
    integral_const, probReal_univ, one_smul] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Real.exp_pos (-budget)).le]

/-- Six incident deficits after putting the chosen square in the small
cap. d includes that square, r is the cap radius and a is its old chord. -/
theorem redraw_cost {d a r s β : ℝ} (ha : a ^ 2 ≤ d)
    (hs : s ≤ 2 * d + 12 * (a + r) ^ 2) (hb : 0 ≤ β)
    (hr : 24 * β * r ^ 2 ≤ 1) : β * s ≤ 26 * β * d + 1 := by
  linarith only [mul_le_mul_of_nonneg_left hs hb, mul_le_mul_of_nonneg_left ha hb,
    mul_nonneg hb (sq_nonneg (a - r)), hr]

/-- A lower bound on the deficit for every actual signed overlap,
given the masked band norm and the norm of its input. -/
theorem uniform_deficit {b u : E} {e a : ℝ} (hu : ‖u‖ ≤ 1)
    (hb : ‖b‖ ^ 2 ≤ (1 - e) ^ 2 * a) :
    ⟪b, u⟫_ℝ ^ 2 ≤ (1 - (2 * e - e ^ 2)) * a := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm b u).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)) 2
  rw [sq_abs] at ht
  exact ht.trans (hb.trans_eq (by ring))

/-- Apply an overlap majorant at the original trial. Both factors of the
denominator remain in the measure weight. The majorant may be merely
measurable at a crossing. This proof also covers zero test mass. -/
theorem localized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (φ H J B : Ω → ℝ) {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e)
    (hh : ∀ z, 0 < H z)
    (bound : ∀ z, ∃ u : ℝ, u ^ 2 ≤ B z ∧ |J z / H z - u| ≤ e)
    (ij : Integrable (fun z ↦ φ z ^ 2 * J z ^ 2) μ)
    (iw : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2) μ)
    (ib : Integrable (fun z ↦ φ z ^ 2 * H z ^ 2 * B z) μ)
    (price : (∫ z, φ z ^ 2 * H z ^ 2 * B z ∂μ) ≤
      p ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ) :
    (∫ z, φ z ^ 2 * J z ^ 2 ∂μ) ≤ (p + e) ^ 2 * ∫ z, φ z ^ 2 * H z ^ 2 ∂μ := by
  let w := fun z ↦ φ z ^ 2 * H z ^ 2
  have aux (s : ℝ) (hs : 0 < s) :
      s * (∫ z, φ z ^ 2 * J z ^ 2 ∂μ) ≤
        (s + e) * (p ^ 2 + s * e) * ∫ z, w z ∂μ := by
    have pt (z : Ω) :
        s * (φ z ^ 2 * J z ^ 2) ≤
        (s + e) * (w z * B z) + ((s + e) * (s * e)) * w z := by
      obtain ⟨u, hu, hv⟩ := bound z
      have ht : |J z / H z| ≤ |u| + e := by
        linarith only [hv, abs_sub_abs_le_abs_sub (J z / H z) u]
      have hj := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hj
      have h : s * (J z / H z) ^ 2 ≤ (s + e) * (B z + s * e) := by
        have hu' : |u| ^ 2 ≤ B z := by rwa [sq_abs]
        linarith only [mul_le_mul_of_nonneg_left hj hs.le,
          mul_le_mul_of_nonneg_left hu' (add_nonneg hs.le he),
          mul_nonneg he (sq_nonneg (|u| - s))]
      have hw : 0 ≤ w z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have heq : w z * (J z / H z) ^ 2 = φ z ^ 2 * J z ^ 2 := by
        have hz := hh z
        unfold w
        field_simp
      rw [← heq]
      linarith only [mul_le_mul_of_nonneg_left h hw]
    have h := integral_mono (ij.const_mul s)
      ((ib.const_mul (s + e)).add (iw.const_mul ((s + e) * (s * e)))) pt
    simp only [Pi.add_apply, integral_add (ib.const_mul (s + e))
      (iw.const_mul ((s + e) * (s * e))), integral_const_mul] at h
    unfold w
    linarith only [h, mul_le_mul_of_nonneg_left price (add_nonneg hs.le he)]
  have hw : 0 ≤ ∫ z, w z ∂μ :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hz : p = 0
  · subst p
    let M := ∫ z, w z ∂μ
    let V := ∫ z, φ z ^ 2 * J z ^ 2 ∂μ
    change V ≤ (0 + e) ^ 2 * M
    by_contra! hn
    let s := (V - (0 + e) ^ 2 * M) / (1 + e * M)
    have hm : 0 ≤ M := hw
    have hd : 0 < 1 + e * M := by positivity
    have hs : 0 < s := div_pos (sub_pos.mpr hn) hd
    have h₁ : V ≤ (s + e) * e * M := by
      apply le_of_mul_le_mul_left _ hs
      exact (aux s hs).trans_eq (by unfold M; ring)
    have h₂ : s * (1 + e * M) = V - (0 + e) ^ 2 * M := div_mul_cancel₀ _ hd.ne'
    linarith only [h₁, h₂, hs]
  · have h := lt_of_le_of_ne hp (Ne.symm hz)
    apply le_of_mul_le_mul_left _ h
    exact (aux p h).trans_eq (by unfold w; ring)

end

end Aperanton.SignedSlowOverlapsAtAPinnedWilsonTrial4D
