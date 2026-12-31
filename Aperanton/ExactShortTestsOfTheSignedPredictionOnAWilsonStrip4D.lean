import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact short tests of the unsmoothed signed prediction

Two partial resolvents act on a real inner product space (the space
need not be complete). Each has the energy equality on its own
variables. The hypothesis on frozen derivatives keeps the mixed
term. A scalar test is unchanged by a single step while its argument
is short of the last depth. No eigenvalue hypothesis is made.

The output is one function paired with the original force. It controls
the sum of both squared gradients, including the cost of the two final
orders, without a logarithm in the width. The application to the
integrated SU(2) strip is the paper calculation in
TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md.
No bound on a physical divergence current is a conclusion here.
-/

namespace Aperanton.WilsonStripLift4D
open scoped InnerProductSpace
noncomputable section
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Squared loss in the quadratic form, without a square root of an operator. -/
def loss (R : E →ₗ[ℝ] E) (v : E) : ℝ := ‖v‖^2 - ⟪R v, v⟫_ℝ

/-- On the active variables take b(R - R²) in the quadratic form. -/
def Active (R : E →ₗ[ℝ] E) (d : E →ₗ[ℝ] F) (b : ℝ) : Prop :=
  ∀ v, ‖d (R v)‖^2 = b * (⟪R v, v⟫_ℝ - ‖R v‖^2)

variable {R S : E →ₗ[ℝ] E} {d e : E →ₗ[ℝ] F} {b : ℝ}

theorem firm (hb : 0 < b) (h : Active R d b) (v : E) :
    ‖R v‖^2 ≤ ⟪R v, v⟫_ℝ := by
  have hp := sq_nonneg ‖d (R v)‖
  rw [h v] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hb)

theorem budget {J : E →ₗ[ℝ] E} (h : ∀ v, ‖J v‖ ^ 2 ≤ ⟪J v, v⟫_ℝ) (v : E) :
    ‖v - J v‖^2 ≤ loss J v ∧ 0 ≤ loss J v ∧ ‖J v‖ ≤ ‖v‖ := by
  have hd : ‖v - J v‖^2 ≤ loss J v := by
    rw [norm_sub_sq_real, real_inner_comm (J v) v, loss]
    linarith only [h v]
  have hn := (sq_nonneg ‖v - J v‖).trans hd
  refine ⟨hd, hn, ?_⟩
  unfold loss at hn
  exact le_of_sq_le_sq ((h v).trans (sub_nonneg.mp hn)) (norm_nonneg _)

theorem mean_firm (hb : 0 < b) (h : Active R d b) (k : Active S e b) (v : E) :
    let J : E →ₗ[ℝ] E := (1 / 2 : ℝ) • (R + S)
    ‖J v‖^2 ≤ ⟪J v, v⟫_ℝ := by
  dsimp only [LinearMap.smul_apply, LinearMap.add_apply]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mul_pow, norm_add_sq_real, real_inner_smul_left, inner_add_left]
  have ht := sq_nonneg ‖R v - S v‖
  rw [norm_sub_sq_real] at ht
  linarith only [ht, firm hb h v, firm hb k v]

theorem active_bound (hb : 0 < b) (h : Active R d b) (v : E) :
    ‖d (R v)‖^2 ≤ b * loss R v ∧ ‖d (R v)‖^2 ≤ b * ‖v‖^2 := by
  have hx := sq_nonneg ‖R v - v‖
  rw [norm_sub_sq_real] at hx
  have h1 : ‖d (R v)‖^2 ≤ b * loss R v := by
    rw [h v]
    exact mul_le_mul_of_nonneg_left (by unfold loss; linarith only [hx]) hb.le
  have h2 := (sq_nonneg ‖R v‖).trans (firm hb h v)
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h2) hb.le)⟩

theorem second_step (hb : 0 < b) (h : Active R d b) (k : Active S e b)
    (v : E) {x y : ℝ} (hp : 0 ≤ x) (hq : 0 ≤ y)
    (hx : x ^ 2 = b * loss R v) (hy : y ^ 2 = b * loss S v) :
    ‖d (R (S v))‖ ≤ x + y := by
  have ha : ‖d (R v)‖ ≤ x :=
    le_of_sq_le_sq ((active_bound hb h v).1.trans_eq hx.symm) hp
  have hz : ‖d (R (v - S v))‖ ≤ y := by
    apply le_of_sq_le_sq _ hq
    rw [hy]
    exact (active_bound hb h _).2.trans
      (mul_le_mul_of_nonneg_left (budget (firm hb k) v).1 hb.le)
  have hh := (norm_sub_le (d (R v)) (d (R (v - S v)))).trans (add_le_add ha hz)
  simpa only [map_sub, sub_sub_cancel] using hh

/-- Energy preserved by two successive reflections. -/
def energy (J : E →ₗ[ℝ] E) (x y : E) : ℝ :=
  ‖x‖^2 - 2 * ⟪J y, x⟫_ℝ + ⟪J y, y⟫_ℝ

theorem reflect_first (J : E →ₗ[ℝ] E) (x y : E) :
    energy J ((2 : ℝ) • J y - x) y = energy J x y := by
  simp only [energy, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 2), real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem reflect_second {J : E →ₗ[ℝ] E}
    (sym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪J y, x⟫_ℝ) (x y : E) :
    energy J x ((2 : ℝ) • x - y) = energy J x y := by
  simp only [energy, map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [sym x y]
  ring

theorem split_loss {J : E →ₗ[ℝ] E}
    (sym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪J y, x⟫_ℝ) (x y : E) :
    energy J x y = loss J x + ⟪J (y-x), y-x⟫_ℝ := by
  simp only [energy, loss, map_sub, inner_sub_left, inner_sub_right]
  rw [sym x y]
  ring

/-- A reflected pair of polynomial tests. The first component of order m
is U_(2m)(sqrt J) v, but neither a square root nor a spectral projection
is needed. -/
def pair (J : E →ₗ[ℝ] E) (v : E) : ℕ → E × E
  | 0 => (v, (2 : ℝ) • v)
  | n+1 =>
    let z := pair J v n
    let x := (2 : ℝ) • J z.2 - z.1
    (x, (2 : ℝ) • x - z.2)

theorem preserved {J : E →ₗ[ℝ] E}
    (sym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪J y, x⟫_ℝ) (v : E) (m : ℕ) :
    energy J (pair J v m).1 (pair J v m).2 = ‖v‖^2 := by
  induction m with
  | zero =>
    simp only [pair, energy, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  | succ m ih =>
    simp only [pair]
    rw [reflect_second sym, reflect_first, ih]

theorem pair_loss {J : E →ₗ[ℝ] E}
    (sym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪J y, x⟫_ℝ)
    (h : ∀ x, ‖J x‖ ^ 2 ≤ ⟪J x, x⟫_ℝ) (v : E) (m : ℕ) :
    loss J (pair J v m).1 + ‖J ((pair J v m).2 - (pair J v m).1)‖^2 ≤ ‖v‖^2 := by
  have hp := preserved sym v m
  rw [split_loss sym] at hp
  exact (add_le_add le_rfl (h _)).trans_eq hp

theorem pair_norm {J : E →ₗ[ℝ] E}
    (sym : ∀ x y, ⟪J x, y⟫_ℝ = ⟪J y, x⟫_ℝ)
    (h : ∀ x, ‖J x‖ ^ 2 ≤ ⟪J x, x⟫_ℝ) (v : E) (m : ℕ) :
    ‖(pair J v m).1‖ ≤ (2 * (m : ℝ) + 1) * ‖v‖ := by
  induction m with
  | zero => simp [pair]
  | succ m ih =>
    let x := (pair J v m).1
    let y := (pair J v m).2
    have hb : ‖J (y-x)‖ ≤ ‖v‖ :=
      le_of_sq_le_sq ((le_add_of_nonneg_left (budget h x).2.1).trans
        (pair_loss sym h v m)) (norm_nonneg _)
    have hr : ‖(2 : ℝ) • J x - x‖ ≤ ‖x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num :
        (0 : ℝ) ≤ 2), real_inner_smul_left, mul_pow]
      linarith only [h x]
    have he : (pair J v (m+1)).1 =
        (2 : ℝ) • J x - x + (2 : ℝ) • J (y-x) := by
      change (2 : ℝ) • J y - x = _
      rw [map_sub, smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_succ]
    have hx : ‖x‖ ≤ (2 * (m : ℝ) + 1) * ‖v‖ := ih
    linarith only [hr, hx, hb]

/-- Each step reaches at most one more index. The original pairing
survives one step on tests strictly short of the far wall. -/
def Propagates (R : E →ₗ[ℝ] E) (V : ℕ → Submodule ℝ E)
    (π : E →ₗ[ℝ] ℝ) (w : ℕ) : Prop :=
  ∀ n, n < w → ∀ v ∈ V n, R v ∈ V (n+1) ∧ π (R v) = π v

def avg (R S : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := (1/2 : ℝ) • (R+S)

theorem avg_apply (R S : E →ₗ[ℝ] E) (v : E) :
    avg R S v = (1/2 : ℝ) • (R v + S v) := rfl

theorem avg_symm
    (hr : ∀ x y, ⟪R x, y⟫_ℝ = ⟪R y, x⟫_ℝ)
    (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ) (x y : E) :
    ⟪avg R S x, y⟫_ℝ = ⟪avg R S y, x⟫_ℝ := by
  simp only [avg_apply, real_inner_smul_left, inner_add_left]
  rw [hr x y, hs x y]

variable {V : ℕ → Submodule ℝ E} {π : E →ₗ[ℝ] ℝ} {w : ℕ}

theorem avg_step (h : Propagates R V π w) (k : Propagates S V π w) :
    Propagates (avg R S) V π w := by
  intro n hn v hv
  obtain ⟨hr, hr'⟩ := h n hn v hv
  obtain ⟨hs, hs'⟩ := k n hn v hv
  rw [avg_apply]
  refine ⟨(V _).smul_mem _ ((V _).add_mem hr hs), ?_⟩
  rw [map_smul, map_add, hr', hs', smul_eq_mul]
  ring

theorem pair_score {J : E →ₗ[ℝ] E}
    (nested : Monotone V) (h : Propagates J V π w)
    {v : E} (hv : v ∈ V 0) (m : ℕ) (hm : m ≤ w) :
    (pair J v m).1 ∈ V m ∧ (pair J v m).2 ∈ V m ∧
    π (pair J v m).1 = (2 * (m : ℝ) + 1) * π v ∧
    π (pair J v m).2 = (2 * (m : ℝ) + 2) * π v := by
  induction m with
  | zero =>
    refine ⟨hv, (V _).smul_mem _ hv, ?_, ?_⟩ <;> simp [pair]
  | succ m ih =>
    obtain ⟨hx, hy, px, py⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hj, pj⟩ := h m hm _ hy
    have hp : (pair J v (m+1)).1 ∈ V (m+1) :=
      (V _).sub_mem ((V _).smul_mem _ hj) ((nested (Nat.le_succ m)) hx)
    refine ⟨hp, (V _).sub_mem ((V _).smul_mem _ hp) ((nested (Nat.le_succ m)) hy),
      ?_, ?_⟩ <;>
      simp only [pair, map_sub, map_smul, smul_eq_mul, pj, px, py, Nat.cast_succ] <;> ring

def both (R S : E →ₗ[ℝ] E) : E →ₗ[ℝ] E := avg (R.comp S) (S.comp R)

theorem both_step (h : Propagates R V π w) (k : Propagates S V π w)
    {m : ℕ} (hm : m + 2 ≤ w) {v : E} (hv : v ∈ V m) :
    both R S v ∈ V (m+2) ∧ π (both R S v) = π v := by
  obtain ⟨hr, hr'⟩ := h m (Nat.le_of_succ_le hm) v hv
  obtain ⟨hs, hs'⟩ := k m (Nat.le_of_succ_le hm) v hv
  obtain ⟨hrs, hrs'⟩ := h (m+1) hm _ hs
  obtain ⟨hsr, hsr'⟩ := k (m+1) hm _ hr
  change (1/2 : ℝ) • (R (S v) + S (R v)) ∈ V (m+2) ∧
    π ((1/2 : ℝ) • (R (S v) + S (R v))) = _
  refine ⟨(V _).smul_mem _ ((V _).add_mem hrs hsr), ?_⟩
  rw [map_smul, map_add, hrs', hsr', hr', hs', smul_eq_mul]
  ring

theorem both_norm (hb : 0 < b) (h : Active R d b) (k : Active S e b)
    (v : E) : ‖both R S v‖ ≤ ‖v‖ := by
  have hr := fun x ↦ (budget (firm hb h) x).2.2
  have hs := fun x ↦ (budget (firm hb k) x).2.2
  change ‖(1/2 : ℝ) • (R (S v) + S (R v))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith only [norm_add_le (R (S v)) (S (R v)), hr (S v), hs (R v), hr v, hs v]

/-- The differentiated resolvent with rate 8 beta has an additional
mixed derivative with coefficient up to 3/2 times the active gradient.
This bound is made separately for each frozen gradient. -/
def Frozen (S : E →ₗ[ℝ] E) (d e : E →ₗ[ℝ] F) : Prop :=
  ∀ v, ‖d (S v)‖ ≤ ‖d v‖ + 3/2 * ‖e (S v)‖

theorem frozen_of_equation (β : ℝ) (hp : 0 < β)
    (T C : F →ₗ[ℝ] F) (ht : ∀ z, ‖T z‖ ≤ ‖z‖)
    (hc : ∀ z, ‖C z‖ ≤ 12 * β * ‖z‖)
    (eqn : ∀ v, d (S v) = T (d v) + (8 * β)⁻¹ • T (C (e (S v)))) :
    Frozen S d e := by
  intro v
  rw [eqn]
  refine (norm_add_le _ _).trans (add_le_add (ht _) ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (8*β)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((ht _).trans (hc _)) (by positivity :
    0 ≤ (8*β)⁻¹)).trans_eq ?_
  field_simp
  ring

theorem half_gradient (hb : 0 < b) (h : Active R d b) (k : Active S e b)
    (hk : Frozen S d e) (v : E) {x y : ℝ} (hp : 0 ≤ x) (hq : 0 ≤ y)
    (hx : x ^ 2 = b * loss R v) (hy : y ^ 2 = b * loss S v) :
    ‖d (both R S v)‖ ≤ (7*x + 5*y)/4 := by
  have ha : ‖d (R v)‖ ≤ x :=
    le_of_sq_le_sq ((active_bound hb h v).1.trans_eq hx.symm) hp
  have hc := second_step hb h k v hp hq hx hy
  have hf := second_step hb k h v hq hp hy hx
  change ‖d ((1/2 : ℝ) • (R (S v) + S (R v)))‖ ≤ _
  rw [map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith only [ha, hc, hf, hk (R v), norm_add_le (d (R (S v))) (d (S (R v)))]

theorem both_gradient (hb : 0 < b) (h : Active R d b) (k : Active S e b)
    (hh : Frozen R e d) (hk : Frozen S d e) (v : E) :
    ‖d (both R S v)‖^2 + ‖e (both R S v)‖^2 ≤ 18 * b * loss (avg R S) v := by
  let x := Real.sqrt (b * loss R v)
  let y := Real.sqrt (b * loss S v)
  have hp : 0 ≤ x := Real.sqrt_nonneg _
  have hq : 0 ≤ y := Real.sqrt_nonneg _
  have hx : x^2 = b * loss R v :=
    Real.sq_sqrt (mul_nonneg hb.le (budget (firm hb h) v).2.1)
  have hy : y^2 = b * loss S v :=
    Real.sq_sqrt (mul_nonneg hb.le (budget (firm hb k) v).2.1)
  have hx' := pow_le_pow_left₀ (norm_nonneg _) (half_gradient hb h k hk v hp hq hx hy) 2
  have hy' := pow_le_pow_left₀ (norm_nonneg _) (half_gradient hb k h hh v hq hp hy hx) 2
  have he : both S R v = both R S v := by
    change (1/2 : ℝ) • (S (R v) + R (S v)) = (1/2 : ℝ) • (R (S v) + S (R v))
    rw [add_comm]
  rw [he] at hy'
  have hl : 2 * loss (avg R S) v = loss R v + loss S v := by
    simp only [loss, avg_apply, real_inner_smul_left, inner_add_left]
    ring
  refine (add_le_add hx' hy').trans ?_
  have hw : 18*b*loss (avg R S) v = 9*(x^2 + y^2) := by
    rw [hx, hy, ← mul_add, ← hl]
    ring
  rw [hw]
  linarith only [sq_nonneg (x-y)]

/-- An exact lift for the unsmoothed signed pairing, before division by
the positive factor 2m+1. The walls may contain multiple origins. -/
theorem short_lift {β : ℝ} (hp : 0 < β)
    (hr : ∀ x y, ⟪R x, y⟫_ℝ = ⟪R y, x⟫_ℝ)
    (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ)
    (h : Active R d (8 * β)) (k : Active S e (8 * β))
    (hh : Frozen R e d) (hk : Frozen S d e)
    (nested : Monotone V) (hR : Propagates R V π w) (hS : Propagates S V π w)
    {v : E} (hv : v ∈ V 0) {m : ℕ} (hm : m + 2 ≤ w) :
    ∃ z ∈ V (m+2), π z = (2 * (m : ℝ) + 1) * π v ∧
      ‖z‖ ≤ (2 * (m : ℝ) + 1) * ‖v‖ ∧
      ‖d z‖^2 + ‖e z‖^2 ≤ 144 * β * ‖v‖^2 := by
  have hb : 0 < 8*β := by positivity
  have sym := avg_symm hr hs
  have hf : ∀ x, ‖avg R S x‖^2 ≤ ⟪avg R S x, x⟫_ℝ := mean_firm hb h k
  obtain ⟨hx, _, py, _⟩ := pair_score nested (avg_step hR hS) hv m
    (Nat.le_of_succ_le (Nat.le_of_succ_le hm))
  obtain ⟨hz, pz⟩ := both_step hR hS hm hx
  refine ⟨_, hz, pz.trans py, (both_norm hb h k _).trans (pair_norm sym hf v m), ?_⟩
  have hl := (le_add_of_nonneg_right (sq_nonneg _)).trans (pair_loss sym hf v m)
  exact (both_gradient hb h k hh hk _).trans
    ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 18*(8*β))).trans_eq (by ring))

/-- The physical current, if used, need only test the shorter strip.
The two parities are charged together. -/
theorem tested {β : ℝ} (hp : 0 < β)
    (hr : ∀ x y, ⟪R x, y⟫_ℝ = ⟪R y, x⟫_ℝ)
    (hs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ)
    (h : Active R d (8 * β)) (k : Active S e (8 * β))
    (hh : Frozen R e d) (hk : Frozen S d e)
    (nested : Monotone V) (hR : Propagates R V π w) (hS : Propagates S V π w)
    {v : E} (hv : v ∈ V 0) {m : ℕ} (hm : m + 2 ≤ w)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (current : ∀ z ∈ V (m + 2),
      |π z| ≤ M * Real.sqrt (‖d z‖ ^ 2 + ‖e z‖ ^ 2) + L * ‖z‖) :
    (2 * (m : ℝ) + 1) * |π v| ≤
      (M * Real.sqrt (144*β) + L * (2*(m : ℝ)+1)) * ‖v‖ := by
  obtain ⟨z,hz,pz,nz,dz⟩ := short_lift hp hr hs h k hh hk nested hR hS hv hm
  have hz' := current z hz
  rw [pz, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(m : ℝ)+1)] at hz'
  have hq := Real.sqrt_le_sqrt dz
  rw [Real.sqrt_mul (by positivity : 0 ≤ 144*β), Real.sqrt_sq (norm_nonneg _)] at hq
  exact hz'.trans ((add_le_add (mul_le_mul_of_nonneg_left hq hM)
    (mul_le_mul_of_nonneg_left nz hL)).trans_eq (by ring))

end
end Aperanton.WilsonStripLift4D
