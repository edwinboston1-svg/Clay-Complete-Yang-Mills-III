/-
  Aperanton/SwapDefectEnlargement.lean -- ΜΕΓΕΘΥΝΣΙΣ (`megethynsis`): THE ENLARGEMENT OF A COLD BOX,
    THE RUNG AT EQUAL COUPLING, AND THE STRONG-COUPLING BAND.

  Serves: `DOCS/III-MEGETHYNSIS-THE-ENLARGEMENT-OF-A-COLD-BOX.md`. Lane A3 of 2026-11-15.

  THE LANE'S TARGET IS NOT PROVED HERE. The target was a term of
  `InterfaceIRung3 (swapDefect4D SU2Group C.wilsonPlaq) β_UV` whose step satisfies
  `step β ≥ β + δ` on the whole half line `[β_UV, ∞)` for one `δ > 0`. No such term is in this
  module or anywhere in the tree. Every term of `InterfaceIRung3` built below has a step that is
  the identity from some coupling on.

  WHAT IT PROVES. Four dimensions; `A = swapDefect4D G (charPlaq G R)` for a compact group `G` and a
  continuous unitary representation `R` of dimension `d`; a box is cold when `A ≤ 1/80`.
    1. `swapDefect4D_enlarge_crude`: `0 < L ≤ M ≤ 2L` and `A β L ≤ 1/1000` give
       `A β M ≤ 17 * A β L`.
    2. `swapDefect4D_enlarge_sharp`: `3L ≤ 2M`, `M ≤ 2L` and `A β L ≤ 41/10000` give
       `A β M ≤ (21/10) * A β L`.
    3. THE RUNG AT EQUAL COUPLING (`thirteen_of_laws`, `carrier_thirteen`, `su2_thirteen`):
       `A β N ≤ 1/80` gives `A β (13 * N) ≤ A β N`. As a term of `InterfaceIRung3` at every `β_UV`
       (`interfaceIRung3_equalCoupling`, `carrier_interfaceIRung3_equalCoupling`,
       `su2Crown_interfaceIRung3_equalCoupling`): ITS STEP IS THE IDENTITY.
    4. ONE COLD BOX GIVES EVERY LARGER SIDE (`far_of_laws`, `carrier_far`): `A β N ≤ 1/80`,
       `0 < N` and `32 * N ≤ M` give `A β M ≤ A β N` and `A β M ≤ 1/700`.
    5. STRONG COUPLING (`uniform_of_unit`, `carrier_strong_uniform`, `carrier_strong_anchor`,
       `su2_strong_anchor`): `0 ≤ β`, `192 d β ≤ 1/120` and `8 ≤ M` give
       `A β M ≤ (13056 d β)^8 / 4 ≤ 1/80`; for SU(2): every `β ≤ 1/46080`.
    6. THE RUNG'S INEQUALITY ON THAT BAND (`carrier_strong_band_rung`,
       `carrier_strong_band_rung_uniform`): `A β' (13 * N) ≤ A β N + (13056 d β')^8 / 4` for
       `0 ≤ β'`, `192 d β' ≤ 1/120`, every `β` and every `N`. It uses no coldness of the box `N`.
    7. A TERM OF `InterfaceIRung3` THAT WALKS THE BAND (`interfaceIRung3_band`,
       `carrier_interfaceIRung3_band`, `su2_interfaceIRung3_band`, `su2Crown_interfaceIRung3_band`):
       at `β_UV = 0` the step is `bandStep β₁ δ₀`; for SU(2), `β₁ = 1/200000` and
       `δ₀ = 1/200000000`: the step adds `δ₀` on `[0, β₁ - δ₀]`
       (`su2_interfaceIRung3_band_step_add`) and is the identity from `β₁` on
       (`su2_interfaceIRung3_band_step_self`).

  HOW. At a truncation degree the kernel has `Z_K(n; M) = trace (T ^ n)` with `T` positive
  semidefinite (`polyPartition4D_eq_trace_pow`, `gramSlice`), so `Z_K(n) = λ₀^n (1 + r(n))`,
  `r(n) = Σ_i q_i^n`, `0 ≤ q_i ≤ 1` (`poly_moment`). Four laws of one axis follow
  (`m_upper`, `m_lower`, `m_long`, `m_long_sharp`), each neutral to the constant per plaquette
  that the truncation adds, so the limit of `tendsto_polyPartition4D` keeps them for the exact
  partition function (`exact_upper`, `exact_lower`, `exact_long`, `exact_long_sharp`):
      (U)  n log Z(m) ≤ m log Z(n)                                   (n ≤ m)
      (L)  m (log Z(2n) - (e^{D(n)} - 1)^2) ≤ 2n log Z(m)
      (P') D(m) ≤ 2 (e^{D(n)} - 1)                                   (n ≤ m)
      (P)  D(m) ≤ 2 (e^{D(n)} - 1) sqrt(e^{D(n)} - 1)                (3n ≤ 2m)
  with `D(n) = 2 log Z(n) - log Z(2n)`. With the symmetry of the axes
  (`wilsonPartition4D_perm_axes`, `zt_swap`), (U) and (L) give the transverse step
  (`et_transverse`): a side `2b` of the slice enlarged to `b' ≥ 2b` multiplies the defect of the
  axis 0 by at most `b'/(2b)`, up to the SQUARE of the excited weight of the enlarged axis on the
  box with the axis 0 doubled and that side halved. Six such steps lead from the box
  `(L; 2L, 2L, 2L)` to the box `(M; 2M, 2M, 2M)` (`enl_core`), and the recursion closes
  numerically (`enl_numeric_crude`, `enl_numeric_sharp`). The tools are classical (positivity of
  the transfer matrix, monotonicity of power sums): `W = 0`, no novelty is claimed.

  CONVERGENCE. The law of the defect at every side of one coupling was landed the same morning by
  lane A2 as ΠΑΝΠΛΕΥΡΟΝ (`SwapDefectEverySide.lean`, `1463f576fe`: the constants 22, 176 and 64),
  by another proof. This module was built without it and imports none of it. What this module has
  that ΠΑΝΠΛΕΥΡΟΝ has not: the second-order loss in the transverse step, hence the constants 17 and
  21/10, the rung at equal coupling at the full bar `1/80`, the terms of `InterfaceIRung3`, and
  the bound at strong coupling from the side eight with its value.

  WHAT IT REFUSES. Every statement is at ONE coupling or on the bounded band `192 d β ≤ 1/120`.
  The `charPlaq` forms hold for every compact group, abelian and finite groups included, in every
  phase; so they make no claim at a large coupling and say nothing of how the cold side moves
  with `β`. A step in the coupling at a fixed side `N` costs `192 d N^4 δ` by the only bound in
  the kernel; a step free of the side is the open statement of the crossover.

  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.NonPerturbativeCrossoverBase
import Aperanton.ClayYangMillsDefs

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.show false
namespace Aperanton.SwapDefectEnlargement

open Finset

noncomputable section

section Moment

variable {ι : Type*} [Fintype ι]

/-- the excited weight `r(n) = Σ_i q_i^n` -/
def mr (q : ι → ℝ) (n : ℕ) : ℝ := ∑ i, q i ^ n

/-- the moment sequence `P(n) = lam^n (1 + r(n))` -/
def mP (lam : ℝ) (q : ι → ℝ) (n : ℕ) : ℝ := lam ^ n * (1 + mr q n)

/-- its doubling defect `D(n) = 2 log P(n) - log P(2n)` -/
def mD (lam : ℝ) (q : ι → ℝ) (n : ℕ) : ℝ :=
  2 * Real.log (mP lam q n) - Real.log (mP lam q (2 * n))

variable {lam : ℝ} {q : ι → ℝ}

lemma sum_sq_le_sq_sum' {κ : Type*} (s : Finset κ) (x : κ → ℝ) (hx : ∀ k ∈ s, 0 ≤ x k) :
    (∑ k ∈ s, (x k) ^ 2) ≤ (∑ k ∈ s, x k) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [sum_cons, sum_cons]
    have ha : 0 ≤ x a := hx a (mem_cons_self a t)
    have ht : ∀ k ∈ t, 0 ≤ x k := fun k hk => hx k (mem_cons_of_mem hk)
    have hsum_nonneg : 0 ≤ ∑ k ∈ t, x k := sum_nonneg ht
    have hmul : 0 ≤ 2 * x a * (∑ k ∈ t, x k) := by positivity
    have hih := ih ht
    nlinarith

lemma mr_nonneg (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) : 0 ≤ mr q n :=
  Finset.sum_nonneg fun i _ => pow_nonneg (hq0 i) n

lemma mr_anti (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {n m : ℕ} (h : n ≤ m) :
    mr q m ≤ mr q n :=
  Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (hq0 i) (hq1 i) h

lemma mr_two_mul_le_sq (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) : mr q (2 * n) ≤ (mr q n) ^ 2 := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), q i ^ (2 * n) = (q i ^ n) ^ 2 := fun i _ => by ring
  calc mr q (2 * n) = ∑ i, (q i ^ n) ^ 2 := Finset.sum_congr rfl h
    _ ≤ (∑ i, q i ^ n) ^ 2 :=
        sum_sq_le_sq_sum' Finset.univ (fun i => q i ^ n) (fun i _ => pow_nonneg (hq0 i) n)

lemma mP_pos (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) : 0 < mP lam q n := by
  have h := mr_nonneg hq0 n
  exact mul_pos (pow_pos hlam n) (by linarith)

lemma log_mP (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) :
    Real.log (mP lam q n) = (n : ℝ) * Real.log lam + Real.log (1 + mr q n) := by
  have h := mr_nonneg hq0 n
  have h1 : (1 + mr q n) ≠ 0 := by linarith
  unfold mP
  rw [Real.log_mul (pow_pos hlam n).ne' h1, Real.log_pow]

lemma mD_eq (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) :
    mD lam q n = 2 * Real.log (1 + mr q n) - Real.log (1 + mr q (2 * n)) := by
  unfold mD
  rw [log_mP hlam hq0 n, log_mP hlam hq0 (2 * n)]
  push_cast
  ring

lemma log_one_add_mr_le_mD (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (n : ℕ) :
    Real.log (1 + mr q n) ≤ mD lam q n := by
  rw [mD_eq hlam hq0 n]
  have h2 : mr q (2 * n) ≤ mr q n := mr_anti hq0 hq1 (by omega)
  have h0 := mr_nonneg hq0 (2 * n)
  have hlog : Real.log (1 + mr q (2 * n)) ≤ Real.log (1 + mr q n) :=
    Real.log_le_log (by linarith) (by linarith)
  linarith

lemma mr_le_exp_mD_sub_one (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (n : ℕ) :
    mr q n ≤ Real.exp (mD lam q n) - 1 := by
  have h := log_one_add_mr_le_mD hlam hq0 hq1 n
  have h0 := mr_nonneg hq0 n
  have hpos : 0 < 1 + mr q n := by linarith
  have h2 := Real.exp_le_exp.mpr h
  rw [Real.exp_log hpos] at h2
  linarith

lemma mD_nonneg (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (n : ℕ) :
    0 ≤ mD lam q n := by
  have h := log_one_add_mr_le_mD hlam hq0 hq1 n
  have h0 := mr_nonneg hq0 n
  have h1 : 0 ≤ Real.log (1 + mr q n) := Real.log_nonneg (by linarith)
  linarith

lemma mD_le_two_mr (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (n : ℕ) :
    mD lam q n ≤ 2 * mr q n := by
  rw [mD_eq hlam hq0 n]
  have h0 := mr_nonneg hq0 n
  have h02 := mr_nonneg hq0 (2 * n)
  have h1 : Real.log (1 + mr q n) ≤ mr q n := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + mr q n)
    linarith
  have h2 : 0 ≤ Real.log (1 + mr q (2 * n)) := Real.log_nonneg (by linarith)
  linarith

/-- (U) `P(m)^n ≤ P(n)^m` for `n ≤ m`, in logarithms. -/
theorem m_upper (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {n m : ℕ} (h : n ≤ m) :
    (n : ℝ) * Real.log (mP lam q m) ≤ (m : ℝ) * Real.log (mP lam q n) := by
  rw [log_mP hlam hq0 m, log_mP hlam hq0 n]
  have hmn : mr q m ≤ mr q n := mr_anti hq0 hq1 h
  have hm0 := mr_nonneg hq0 m
  have hn0' := mr_nonneg hq0 n
  have hlog : Real.log (1 + mr q m) ≤ Real.log (1 + mr q n) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (1 + mr q n) := Real.log_nonneg (by linarith)
  have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : (n : ℝ) * Real.log (1 + mr q m) ≤ (n : ℝ) * Real.log (1 + mr q n) :=
    mul_le_mul_of_nonneg_left hlog hn0
  have h2 : (n : ℝ) * Real.log (1 + mr q n) ≤ (m : ℝ) * Real.log (1 + mr q n) :=
    mul_le_mul_of_nonneg_right hcast hlog0
  calc (n : ℝ) * ((m : ℝ) * Real.log lam + Real.log (1 + mr q m))
      = (m : ℝ) * ((n : ℝ) * Real.log lam) + (n : ℝ) * Real.log (1 + mr q m) := by ring
    _ ≤ (m : ℝ) * ((n : ℝ) * Real.log lam) + (m : ℝ) * Real.log (1 + mr q n) := by linarith
    _ = (m : ℝ) * ((n : ℝ) * Real.log lam + Real.log (1 + mr q n)) := by ring

/-- (L) `P(m)^{2n} ≥ (P(2n) e^{-η²})^m`, `η = e^{D(n)} - 1`, in logarithms. -/
theorem m_lower (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (n m : ℕ) :
    (m : ℝ) * (Real.log (mP lam q (2 * n)) - (Real.exp (mD lam q n) - 1) ^ 2) ≤
      (2 * (n : ℝ)) * Real.log (mP lam q m) := by
  rw [log_mP hlam hq0 (2 * n), log_mP hlam hq0 m]
  have hr2 : mr q (2 * n) ≤ (mr q n) ^ 2 := mr_two_mul_le_sq hq0 n
  have hr0 := mr_nonneg hq0 n
  have hr20 := mr_nonneg hq0 (2 * n)
  have hrm0 := mr_nonneg hq0 m
  have hη : mr q n ≤ Real.exp (mD lam q n) - 1 := mr_le_exp_mD_sub_one hlam hq0 hq1 n
  have hsq : (mr q n) ^ 2 ≤ (Real.exp (mD lam q n) - 1) ^ 2 := pow_le_pow_left₀ hr0 hη 2
  have hlog2 : Real.log (1 + mr q (2 * n)) ≤ mr q (2 * n) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + mr q (2 * n))
    linarith
  have hlogm : 0 ≤ Real.log (1 + mr q m) := Real.log_nonneg (by linarith)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hbr : Real.log (1 + mr q (2 * n)) - (Real.exp (mD lam q n) - 1) ^ 2 ≤ 0 := by linarith
  have h1 : (m : ℝ) * (Real.log (1 + mr q (2 * n)) - (Real.exp (mD lam q n) - 1) ^ 2) ≤ 0 := by
    nlinarith
  have h2 : 0 ≤ (2 * (n : ℝ)) * Real.log (1 + mr q m) := mul_nonneg (by linarith) hlogm
  push_cast
  calc (m : ℝ) * (2 * (n : ℝ) * Real.log lam + Real.log (1 + mr q (2 * n)) -
        (Real.exp (mD lam q n) - 1) ^ 2)
      = 2 * (n : ℝ) * ((m : ℝ) * Real.log lam) +
          (m : ℝ) * (Real.log (1 + mr q (2 * n)) - (Real.exp (mD lam q n) - 1) ^ 2) := by ring
    _ ≤ 2 * (n : ℝ) * ((m : ℝ) * Real.log lam) + (2 * (n : ℝ)) * Real.log (1 + mr q m) := by
        linarith
    _ = 2 * (n : ℝ) * ((m : ℝ) * Real.log lam + Real.log (1 + mr q m)) := by ring

/-- (P′) the defect at a longer extent is at most twice the excited weight at the shorter. -/
theorem m_long (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {n m : ℕ} (h : n ≤ m) :
    mD lam q m ≤ 2 * (Real.exp (mD lam q n) - 1) := by
  have hη := mr_le_exp_mD_sub_one hlam hq0 hq1 n
  have h1 := mr_anti hq0 hq1 h
  have h2 := mD_le_two_mr hlam hq0 m
  linarith

/-- (P) with `3n ≤ 2m` the excited weight gains a square root. -/
theorem m_long_sharp (hlam : 0 < lam) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {n m : ℕ}
    (h : 3 * n ≤ 2 * m) :
    mD lam q m ≤
      2 * ((Real.exp (mD lam q n) - 1) * Real.sqrt (Real.exp (mD lam q n) - 1)) := by
  have hη : mr q n ≤ Real.exp (mD lam q n) - 1 := mr_le_exp_mD_sub_one hlam hq0 hq1 n
  have hr0 := mr_nonneg hq0 n
  have hterm : ∀ i, q i ^ m ≤ q i ^ n * Real.sqrt (mr q n) := by
    intro i
    have hsplit : q i ^ m = q i ^ n * q i ^ (m - n) := by
      rw [← pow_add]
      congr 1
      omega
    have hc0 : 0 ≤ q i ^ (m - n) := pow_nonneg (hq0 i) _
    have hsq : (q i ^ (m - n)) ^ 2 ≤ mr q n := by
      rw [← pow_mul]
      calc q i ^ ((m - n) * 2) ≤ q i ^ n := pow_le_pow_of_le_one (hq0 i) (hq1 i) (by omega)
        _ ≤ mr q n :=
          Finset.single_le_sum (f := fun j => q j ^ n) (fun j _ => pow_nonneg (hq0 j) n)
            (Finset.mem_univ i)
    have hc : q i ^ (m - n) ≤ Real.sqrt (mr q n) := by
      calc q i ^ (m - n) = Real.sqrt ((q i ^ (m - n)) ^ 2) := (Real.sqrt_sq hc0).symm
        _ ≤ Real.sqrt (mr q n) := Real.sqrt_le_sqrt hsq
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hc (pow_nonneg (hq0 i) n)
  have hrm : mr q m ≤ mr q n * Real.sqrt (mr q n) := by
    calc mr q m = ∑ i, q i ^ m := rfl
      _ ≤ ∑ i, q i ^ n * Real.sqrt (mr q n) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, q i ^ n) * Real.sqrt (mr q n) := (Finset.sum_mul _ _ _).symm
      _ = mr q n * Real.sqrt (mr q n) := rfl
  have hmono : mr q n * Real.sqrt (mr q n) ≤
      (Real.exp (mD lam q n) - 1) * Real.sqrt (Real.exp (mD lam q n) - 1) :=
    mul_le_mul hη (Real.sqrt_le_sqrt hη) (Real.sqrt_nonneg _) (by linarith)
  have h2 := mD_le_two_mr hlam hq0 m
  linarith

end Moment

/-! ## The numerical closure -/

lemma exp_sub_one_le_lin {x c a a0 : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ c * a) (ha : a ≤ a0)
    (hc0 : 0 ≤ c) (ha0 : 0 ≤ a) (hca : c * a0 ≤ 1) :
    Real.exp x - 1 ≤ c * (1 + c * a0) * a := by
  have hca0 : 0 ≤ c * a0 := mul_nonneg hc0 (le_trans ha0 ha)
  have hxa0 : x ≤ c * a0 := le_trans hx (mul_le_mul_of_nonneg_left ha hc0)
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]
    linarith
  have h := Real.abs_exp_sub_one_sub_id_le hx1
  have h' : Real.exp x - 1 - x ≤ x ^ 2 := le_trans (le_abs_self _) h
  have hx2 : x ^ 2 ≤ x * (c * a0) := by
    have := mul_le_mul_of_nonneg_left hxa0 hx0
    nlinarith
  have hxc : x * (1 + c * a0) ≤ c * a * (1 + c * a0) :=
    mul_le_mul_of_nonneg_right hx (by linarith)
  calc Real.exp x - 1 ≤ x + x ^ 2 := by linarith
    _ ≤ x + x * (c * a0) := by linarith
    _ = x * (1 + c * a0) := by ring
    _ ≤ c * a * (1 + c * a0) := hxc
    _ = c * (1 + c * a0) * a := by ring

lemma enl_step {ρ u x v a a0 cu cx cv : ℝ} (hρ2 : ρ ≤ 2) (ha0 : 0 ≤ a) (ha : a ≤ a0)
    (hx0 : 0 ≤ x) (hx : x ≤ cx * a) (hcx0 : 0 ≤ cx) (hcxa : cx * a0 ≤ 1)
    (hu0 : 0 ≤ u) (hu : u ≤ cu * a) (hv : v ≤ ρ * (u + (Real.exp x - 1) ^ 2))
    (hc : 2 * (cu + (cx * (1 + cx * a0)) ^ 2 * a0) ≤ cv) : v ≤ cv * a := by
  have hE : Real.exp x - 1 ≤ cx * (1 + cx * a0) * a :=
    exp_sub_one_le_lin hx0 hx ha hcx0 ha0 hcxa
  have hE0 : 0 ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
  have hsq : (Real.exp x - 1) ^ 2 ≤ (cx * (1 + cx * a0)) ^ 2 * a0 * a := by
    have h1 : (Real.exp x - 1) ^ 2 ≤ (cx * (1 + cx * a0) * a) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    have h2 : (cx * (1 + cx * a0) * a) ^ 2 = (cx * (1 + cx * a0)) ^ 2 * a * a := by ring
    have hk2 : 0 ≤ (cx * (1 + cx * a0)) ^ 2 := sq_nonneg _
    have h3 : (cx * (1 + cx * a0)) ^ 2 * a ≤ (cx * (1 + cx * a0)) ^ 2 * a0 :=
      mul_le_mul_of_nonneg_left ha hk2
    have h4 : (cx * (1 + cx * a0)) ^ 2 * a * a ≤ (cx * (1 + cx * a0)) ^ 2 * a0 * a :=
      mul_le_mul_of_nonneg_right h3 ha0
    linarith
  have hsum0 : 0 ≤ u + (Real.exp x - 1) ^ 2 := add_nonneg hu0 (sq_nonneg _)
  calc v ≤ ρ * (u + (Real.exp x - 1) ^ 2) := hv
    _ ≤ 2 * (u + (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_right hρ2 hsum0
    _ ≤ 2 * (cu * a + (cx * (1 + cx * a0)) ^ 2 * a0 * a) := by linarith
    _ = 2 * (cu + (cx * (1 + cx * a0)) ^ 2 * a0) * a := by ring
    _ ≤ cv * a := mul_le_mul_of_nonneg_right hc ha0

/-- the recursion of an enlargement by a factor `ρ ≤ 2` closes at seventeen times the defect -/
theorem enl_numeric_crude {ρ A d1 x2 x3 x4 d2 d3 d4 : ℝ} (hρ2 : ρ ≤ 2)
    (hA0 : 0 ≤ A) (hA : A ≤ 1 / 1000)
    (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (h1 : d1 ≤ 2 * (Real.exp A - 1))
    (h2 : x2 ≤ ρ * (A + (Real.exp A - 1) ^ 2))
    (h3 : x3 ≤ ρ * (x2 + (Real.exp x2 - 1) ^ 2))
    (h4 : x4 ≤ ρ * (x3 + (Real.exp x3 - 1) ^ 2))
    (g2 : d2 ≤ ρ * (d1 + (Real.exp x2 - 1) ^ 2))
    (g3 : d3 ≤ ρ * (d2 + (Real.exp x3 - 1) ^ 2))
    (g4 : d4 ≤ ρ * (d3 + (Real.exp x4 - 1) ^ 2)) : d4 ≤ 17 * A := by
  have hAA : A ≤ 1 * A := by linarith
  have hE : Real.exp A - 1 ≤ 1 * (1 + 1 * (1 / 1000)) * A :=
    exp_sub_one_le_lin hA0 hAA hA (by norm_num) hA0 (by norm_num)
  have hd1' : d1 ≤ (2002 / 1000) * A := by linarith
  have hx2' : x2 ≤ (20021 / 10000) * A :=
    enl_step hρ2 hA0 hA hA0 hAA (by norm_num) (by norm_num) hA0 hAA h2 (by norm_num)
  have hx3' : x3 ≤ (40123 / 10000) * A :=
    enl_step hρ2 hA0 hA hx2 hx2' (by norm_num) (by norm_num) hx2 hx2' h3 (by norm_num)
  have hx4' : x4 ≤ (80571 / 10000) * A :=
    enl_step hρ2 hA0 hA hx3 hx3' (by norm_num) (by norm_num) hx3 hx3' h4 (by norm_num)
  have hd2' : d2 ≤ (40121 / 10000) * A :=
    enl_step hρ2 hA0 hA hx2 hx2' (by norm_num) (by norm_num) hd1 hd1' g2 (by norm_num)
  have hd3' : d3 ≤ (80567 / 10000) * A :=
    enl_step hρ2 hA0 hA hx3 hx3' (by norm_num) (by norm_num) hd2 hd2' g3 (by norm_num)
  exact enl_step hρ2 hA0 hA hx4 hx4' (by norm_num) (by norm_num) hd3 hd3' g4 (by norm_num)

/-- with the square-root gain of the long direction the recursion closes at `21/10` -/
theorem enl_numeric_sharp {ρ A d1 x2 x3 x4 d2 d3 d4 : ℝ} (hρ2 : ρ ≤ 2)
    (hA0 : 0 ≤ A) (hA : A ≤ 41 / 10000)
    (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3)
    (h1 : d1 ≤ 2 * ((Real.exp A - 1) * Real.sqrt (Real.exp A - 1)))
    (h2 : x2 ≤ ρ * (A + (Real.exp A - 1) ^ 2))
    (h3 : x3 ≤ ρ * (x2 + (Real.exp x2 - 1) ^ 2))
    (h4 : x4 ≤ ρ * (x3 + (Real.exp x3 - 1) ^ 2))
    (g2 : d2 ≤ ρ * (d1 + (Real.exp x2 - 1) ^ 2))
    (g3 : d3 ≤ ρ * (d2 + (Real.exp x3 - 1) ^ 2))
    (g4 : d4 ≤ ρ * (d3 + (Real.exp x4 - 1) ^ 2)) : d4 ≤ (21 / 10) * A := by
  have hAA : A ≤ 1 * A := by linarith
  have hE : Real.exp A - 1 ≤ 1 * (1 + 1 * (41 / 10000)) * A :=
    exp_sub_one_le_lin hA0 hAA hA (by norm_num) hA0 (by norm_num)
  have hE0 : 0 ≤ Real.exp A - 1 := by linarith [Real.add_one_le_exp A]
  have hEsmall : Real.exp A - 1 ≤ (642 / 10000 : ℝ) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (Real.exp A - 1) ≤ 642 / 10000 := by
    calc Real.sqrt (Real.exp A - 1) ≤ Real.sqrt ((642 / 10000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hEsmall
      _ = 642 / 10000 := Real.sqrt_sq (by norm_num)
  have hprod : (Real.exp A - 1) * Real.sqrt (Real.exp A - 1) ≤
      (1 * (1 + 1 * (41 / 10000)) * A) * (642 / 10000) :=
    mul_le_mul hE hsqrt (Real.sqrt_nonneg _) (by nlinarith)
  have hd1' : d1 ≤ (129 / 1000) * A := by nlinarith
  have hx2' : x2 ≤ (20083 / 10000) * A :=
    enl_step hρ2 hA0 hA hA0 hAA (by norm_num) (by norm_num) hA0 hAA h2 (by norm_num)
  have hx3' : x3 ≤ (40503 / 10000) * A :=
    enl_step hρ2 hA0 hA hx2 hx2' (by norm_num) (by norm_num) hx2 hx2' h3 (by norm_num)
  have hx4' : x4 ≤ (82397 / 10000) * A :=
    enl_step hρ2 hA0 hA hx3 hx3' (by norm_num) (by norm_num) hx3 hx3' h4 (by norm_num)
  have hd2' : d2 ≤ (2917 / 10000) * A :=
    enl_step hρ2 hA0 hA hx2 hx2' (by norm_num) (by norm_num) hd1 hd1' g2 (by norm_num)
  have hd3' : d3 ≤ (7225 / 10000) * A :=
    enl_step hρ2 hA0 hA hx3 hx3' (by norm_num) (by norm_num) hd2 hd2' g3 (by norm_num)
  exact enl_step hρ2 hA0 hA hx4 hx4' (by norm_num) (by norm_num) hd3 hd3' g4 (by norm_num)

/-! ## Part B. One axis of the Wilson lattice: from the Gram transfer matrix to the exact `Z` -/

section Concrete

open Filter Topology MeasureTheory
open Aperanton.LatticeGaugeModel4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- at every truncation degree the partition function over a slice is a moment sequence in the
extent of the axis 0 -/
lemma poly_moment {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    ∃ (lam : ℝ) (q : SliceMode M d K → ℝ), 0 < lam ∧ (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ 1) ∧
      ∀ (n : ℕ) [NeZero n], polyPartition4D G R β K (cons4 n M) = mP lam q n := by
  classical
  set T := gramSlice G M R β (K := K) with hTdef
  set hT := gramSlice_isHermitian G M R β (K := K) with hhT
  have htr1 : 1 ≤ (T ^ 1).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
    rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
  rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT 1] at htr1
  simp only [pow_one] at htr1
  have hne_univ : (Finset.univ : Finset (SliceMode M d K)).Nonempty :=
    ⟨fun _ ↦ default, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues hne_univ
  have hlam0_pos : 0 < hT.eigenvalues i₀ := by
    by_contra hle
    have hle' : hT.eigenvalues i₀ ≤ 0 := not_lt.mp hle
    have hsum_le : ∑ i : SliceMode M d K, hT.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle'
    linarith
  refine ⟨hT.eigenvalues i₀,
    fun i => if i = i₀ then 0 else hT.eigenvalues i / hT.eigenvalues i₀, hlam0_pos, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = i₀
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
  · intro i
    by_cases h : i = i₀
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [polyPartition4D_eq_trace_pow G R hβ m M,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (m + 1)]
    have hterm : ∀ i : SliceMode M d K,
        hT.eigenvalues i₀ ^ (m + 1) *
          (if i = i₀ then 0 else hT.eigenvalues i / hT.eigenvalues i₀) ^ (m + 1) =
        if i = i₀ then 0 else hT.eigenvalues i ^ (m + 1) := by
      intro i
      by_cases h : i = i₀
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam0_pos.ne')]
    have hR : ∑ i : SliceMode M d K,
        (if i = i₀ then (0 : ℝ) else hT.eigenvalues i ^ (m + 1)) =
        ∑ i ∈ Finset.univ.erase i₀, hT.eigenvalues i ^ (m + 1) := by
      have h0 : (if i₀ = i₀ then (0 : ℝ) else hT.eigenvalues i₀ ^ (m + 1)) = 0 := by simp
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), h0, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.ne_of_mem_erase hi, ↓reduceIte]
    have hLs : ∑ i : SliceMode M d K, hT.eigenvalues i ^ (m + 1) =
        hT.eigenvalues i₀ ^ (m + 1) +
          ∑ i ∈ Finset.univ.erase i₀, hT.eigenvalues i ^ (m + 1) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
    show ∑ i : SliceMode M d K, hT.eigenvalues i ^ (m + 1) =
      hT.eigenvalues i₀ ^ (m + 1) *
        (1 + ∑ i : SliceMode M d K,
          (if i = i₀ then 0 else hT.eigenvalues i / hT.eigenvalues i₀) ^ (m + 1))
    rw [mul_add, mul_one, Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hterm i), hR, hLs]

/-- the logarithms of the truncated partition functions converge -/
lemma tendsto_log_poly {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Tendsto (fun K : ℕ => Real.log (polyPartition4D G R β K N)) atTop
      (𝓝 ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1)) +
        Real.log (wilsonPartition4D G (charPlaq G R) β N))) := by
  have hZ : 0 < wilsonPartition4D G (charPlaq G R) β N :=
    wilsonPartition4D_pos G (continuous_charPlaq G R) β N
  have h := (Real.continuousAt_log (mul_pos (Real.exp_pos
      ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1)))) hZ).ne').tendsto.comp
    (tendsto_polyPartition4D G R hβ N)
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at h
  exact h

/-- the number of plaquettes over a slice is linear in the extent of the axis 0 -/
lemma card_plaq_cons4 (n : ℕ) [NeZero n] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    (Fintype.card (Plaquette4D (cons4 n M)) : ℝ) = (n : ℝ) * (6 * ∏ a, (M a : ℝ)) := by
  rw [card_plaquette4D, Fin.prod_univ_succ]
  simp only [cons4_zero, cons4_succ]
  push_cast
  ring

/-- **(U)** `Z(m)^n ≤ Z(n)^m` for `n ≤ m`, in logarithms: the free energy per unit extent does not
increase with the extent. -/
theorem exact_upper {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n m : ℕ) [NeZero n] [NeZero m] (h : n ≤ m) :
    (n : ℝ) * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 m M)) ≤
      (m : ℝ) * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 n M)) := by
  have hK : ∀ K : ℕ, (n : ℝ) * Real.log (polyPartition4D G R β K (cons4 m M)) ≤
      (m : ℝ) * Real.log (polyPartition4D G R β K (cons4 n M)) := by
    intro K
    obtain ⟨lam, q, hlam, hq0, hq1, hP⟩ := poly_moment G R hβ K M
    rw [hP m, hP n]
    exact m_upper hlam hq0 hq1 h
  have hlim1 := (tendsto_log_poly G R hβ (cons4 m M)).const_mul (n : ℝ)
  have hlim2 := (tendsto_log_poly G R hβ (cons4 n M)).const_mul (m : ℝ)
  have hle := le_of_tendsto_of_tendsto' hlim1 hlim2 hK
  rw [card_plaq_cons4, card_plaq_cons4] at hle
  linarith

/-- **(L)** the lower bound with a loss of the second order in the defect of the axis. -/
theorem exact_lower {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n m : ℕ) [NeZero n] [NeZero m] [NeZero (2 * n)] :
    (m : ℝ) * (Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * n) M)) -
        (Real.exp (exactAxis0Defect G R β n M) - 1) ^ 2) ≤
      (2 * (n : ℝ)) * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 m M)) := by
  have hK : ∀ K : ℕ,
      (m : ℝ) * (Real.log (polyPartition4D G R β K (cons4 (2 * n) M)) -
        (Real.exp (polyAxis0Defect G R β K n M) - 1) ^ 2) ≤
      (2 * (n : ℝ)) * Real.log (polyPartition4D G R β K (cons4 m M)) := by
    intro K
    obtain ⟨lam, q, hlam, hq0, hq1, hP⟩ := poly_moment G R hβ K M
    have hD : polyAxis0Defect G R β K n M = mD lam q n := by
      unfold polyAxis0Defect mD
      rw [hP n, hP (2 * n)]
    rw [hD, hP (2 * n), hP m]
    exact m_lower hlam hq0 hq1 n m
  have hl1 := tendsto_log_poly G R hβ (cons4 (2 * n) M)
  have hl2 := tendsto_log_poly G R hβ (cons4 m M)
  have hDlim := tendsto_polyAxis0Defect G R hβ n M
  have hE : Tendsto (fun K : ℕ => (Real.exp (polyAxis0Defect G R β K n M) - 1) ^ 2) atTop
      (𝓝 ((Real.exp (exactAxis0Defect G R β n M) - 1) ^ 2)) :=
    (((Real.continuous_exp.tendsto _).comp hDlim).sub_const 1).pow 2
  have hlim1 := (hl1.sub hE).const_mul (m : ℝ)
  have hlim2 := hl2.const_mul (2 * (n : ℝ))
  have hle := le_of_tendsto_of_tendsto' hlim1 hlim2 hK
  rw [card_plaq_cons4, card_plaq_cons4] at hle
  push_cast at hle
  linarith

/-- **(P′)** the defect at a longer extent is at most twice the excited weight at a shorter. -/
theorem exact_long {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n m : ℕ) [NeZero n] [NeZero m] (h : n ≤ m) :
    exactAxis0Defect G R β m M ≤ 2 * (Real.exp (exactAxis0Defect G R β n M) - 1) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hK : ∀ K : ℕ, polyAxis0Defect G R β K m M ≤
      2 * (Real.exp (polyAxis0Defect G R β K n M) - 1) := by
    intro K
    obtain ⟨lam, q, hlam, hq0, hq1, hP⟩ := poly_moment G R hβ K M
    have hDn : polyAxis0Defect G R β K n M = mD lam q n := by
      unfold polyAxis0Defect mD
      rw [hP n, hP (2 * n)]
    have hDm : polyAxis0Defect G R β K m M = mD lam q m := by
      unfold polyAxis0Defect mD
      rw [hP m, hP (2 * m)]
    rw [hDn, hDm]
    exact m_long hlam hq0 hq1 h
  have hDn := tendsto_polyAxis0Defect G R hβ n M
  have hDm := tendsto_polyAxis0Defect G R hβ m M
  have hR : Tendsto (fun K : ℕ => 2 * (Real.exp (polyAxis0Defect G R β K n M) - 1)) atTop
      (𝓝 (2 * (Real.exp (exactAxis0Defect G R β n M) - 1))) :=
    (((Real.continuous_exp.tendsto _).comp hDn).sub_const 1).const_mul 2
  exact le_of_tendsto_of_tendsto' hDm hR hK

/-- **(P)** with `3n ≤ 2m` the long direction gains a square root. -/
theorem exact_long_sharp {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (n m : ℕ) [NeZero n] [NeZero m] (h : 3 * n ≤ 2 * m) :
    exactAxis0Defect G R β m M ≤
      2 * ((Real.exp (exactAxis0Defect G R β n M) - 1) *
        Real.sqrt (Real.exp (exactAxis0Defect G R β n M) - 1)) := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero (NeZero.ne n)⟩
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hK : ∀ K : ℕ, polyAxis0Defect G R β K m M ≤
      2 * ((Real.exp (polyAxis0Defect G R β K n M) - 1) *
        Real.sqrt (Real.exp (polyAxis0Defect G R β K n M) - 1)) := by
    intro K
    obtain ⟨lam, q, hlam, hq0, hq1, hP⟩ := poly_moment G R hβ K M
    have hDn : polyAxis0Defect G R β K n M = mD lam q n := by
      unfold polyAxis0Defect mD
      rw [hP n, hP (2 * n)]
    have hDm : polyAxis0Defect G R β K m M = mD lam q m := by
      unfold polyAxis0Defect mD
      rw [hP m, hP (2 * m)]
    rw [hDn, hDm]
    exact m_long_sharp hlam hq0 hq1 h
  have hDn := tendsto_polyAxis0Defect G R hβ n M
  have hDm := tendsto_polyAxis0Defect G R hβ m M
  have hE : Tendsto (fun K : ℕ => Real.exp (polyAxis0Defect G R β K n M) - 1) atTop
      (𝓝 (Real.exp (exactAxis0Defect G R β n M) - 1)) :=
    ((Real.continuous_exp.tendsto _).comp hDn).sub_const 1
  have hS : Tendsto (fun K : ℕ => Real.sqrt (Real.exp (polyAxis0Defect G R β K n M) - 1)) atTop
      (𝓝 (Real.sqrt (Real.exp (exactAxis0Defect G R β n M) - 1))) :=
    (Real.continuous_sqrt.tendsto _).comp hE
  have hR := (hE.mul hS).const_mul 2
  exact le_of_tendsto_of_tendsto' hDm hR hK

/-! ## Part C. Boxes with free sides, and the symmetry of the axes -/

/-- the Wilson partition function of the box with the side `t` on the axis 0 over the slice `M`,
as a total function of the sides (the value 1 off the positive sides) -/
def zt {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (t : ℕ) (M : Fin 3 → ℕ) : ℝ :=
  if h : 0 < t ∧ ∀ a, 0 < M a then
    haveI : NeZero t := ⟨h.1.ne'⟩
    haveI : ∀ a, NeZero (M a) := fun a => ⟨(h.2 a).ne'⟩
    wilsonPartition4D G (charPlaq G R) β (cons4 t M)
  else 1

omit [T2Space G] [SecondCountableTopology G] in
lemma zt_eq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (t : ℕ) [NeZero t]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    zt G R β t M = wilsonPartition4D G (charPlaq G R) β (cons4 t M) := by
  unfold zt
  split_ifs with h
  · rfl
  · exact absurd
      ⟨Nat.pos_of_ne_zero (NeZero.ne t), fun a => Nat.pos_of_ne_zero (NeZero.ne (M a))⟩ h

/-- the defect of doubling the axis 0, as a total function of the sides -/
def et {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (t : ℕ) (M : Fin 3 → ℕ) : ℝ :=
  2 * Real.log (zt G R β t M) - Real.log (zt G R β (2 * t) M)

omit [T2Space G] [SecondCountableTopology G] in
lemma et_eq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (t : ℕ) [NeZero t]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    et G R β t M = exactAxis0Defect G R β t M := by
  have : NeZero (2 * t) := ⟨mul_ne_zero two_ne_zero (NeZero.ne t)⟩
  unfold et exactAxis0Defect
  rw [zt_eq G R β t M, zt_eq G R β (2 * t) M]

theorem zt_upper {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) (hM : ∀ a, 0 < M a) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    (n : ℝ) * Real.log (zt G R β m M) ≤ (m : ℝ) * Real.log (zt G R β n M) := by
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(lt_of_lt_of_le hn h).ne'⟩
  rw [zt_eq G R β m M, zt_eq G R β n M]
  exact exact_upper G R hβ M n m h

theorem zt_lower {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) (hM : ∀ a, 0 < M a) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (m : ℝ) * (Real.log (zt G R β (2 * n) M) - (Real.exp (et G R β n M) - 1) ^ 2) ≤
      (2 * (n : ℝ)) * Real.log (zt G R β m M) := by
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (2 * n) := ⟨(Nat.mul_pos two_pos hn).ne'⟩
  rw [zt_eq G R β (2 * n) M, zt_eq G R β m M, et_eq G R β n M]
  exact exact_lower G R hβ M n m

theorem et_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) (hM : ∀ a, 0 < M a) {n : ℕ} (hn : 0 < n) : 0 ≤ et G R β n M := by
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [et_eq G R β n M]
  exact (exactAxis0Defect_bounds G R hβ n hn M).1

theorem et_long {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) (hM : ∀ a, 0 < M a) {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    et G R β m M ≤ 2 * (Real.exp (et G R β n M) - 1) := by
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(lt_of_lt_of_le hn h).ne'⟩
  rw [et_eq G R β m M, et_eq G R β n M]
  exact exact_long G R hβ M n m h

theorem et_long_sharp {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (M : Fin 3 → ℕ) (hM : ∀ a, 0 < M a) {n m : ℕ} (hn : 0 < n) (h : 3 * n ≤ 2 * m) :
    et G R β m M ≤
      2 * ((Real.exp (et G R β n M) - 1) * Real.sqrt (Real.exp (et G R β n M) - 1)) := by
  have hm : 0 < m := by omega
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  rw [et_eq G R β m M, et_eq G R β n M]
  exact exact_long_sharp G R hβ M n m h

lemma update_pos {M : Fin 3 → ℕ} (hM : ∀ a, 0 < M a) (j : Fin 3) {u : ℕ} (hu : 0 < u) :
    ∀ a, 0 < Function.update M j u a := by
  intro a
  by_cases h : a = j
  · rw [h, Function.update_self]
    exact hu
  · rw [Function.update_of_ne h]
    exact hM a

omit [T2Space G] [SecondCountableTopology G] in
/-- **the axis 0 and an axis of the slice may be exchanged** -/
lemma zt_swap {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (t : ℕ) (M : Fin 3 → ℕ) (j : Fin 3)
    (ht : 0 < t) (hM : ∀ a, 0 < M a) :
    zt G R β t M = zt G R β (M j) (Function.update M j t) := by
  have : NeZero t := ⟨ht.ne'⟩
  have : ∀ a, NeZero (M a) := fun a => ⟨(hM a).ne'⟩
  have : ∀ a, NeZero (Function.update M j t a) := fun a => ⟨(update_pos hM j ht a).ne'⟩
  rw [zt_eq G R β t M, zt_eq G R β (M j) (Function.update M j t)]
  have heq : (cons4 (M j) (Function.update M j t)) ∘ ⇑(Equiv.swap (0 : Fin 4) (Fin.succ j)) =
      cons4 t M := by
    funext μ
    refine Fin.cases ?_ (fun a => ?_) μ
    · simp only [Function.comp_apply, Equiv.swap_apply_left, cons4_succ, Function.update_self,
        cons4_zero]
    · by_cases haj : a = j
      · subst haj
        simp only [Function.comp_apply, Equiv.swap_apply_right, cons4_zero, cons4_succ]
      · have hne : Fin.succ a ≠ Fin.succ j := fun h => haj (Fin.succ_injective _ h)
        have h1 : Equiv.swap (0 : Fin 4) (Fin.succ j) (Fin.succ a) = Fin.succ a :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a) hne
        simp only [Function.comp_apply, h1, cons4_succ, Function.update_of_ne haj]
  have hs_inv : ∀ u : G, charPlaq G R u⁻¹ = charPlaq G R u := charPlaq_inv G R
  have : ∀ μ, NeZero (((cons4 (M j) (Function.update M j t)) ∘
      ⇑(Equiv.swap (0 : Fin 4) (Fin.succ j))) μ) := fun μ => by
    rw [heq]
    infer_instance
  have hp := wilsonPartition4D_perm_axes G hs_inv β (cons4 (M j) (Function.update M j t))
    (Equiv.swap (0 : Fin 4) (Fin.succ j))
  exact (wilsonPartition4D_congr_sides G heq.symm).trans hp

/-- **the transverse step**: a side `2b` of the slice enlarged to `b' ≥ 2b` multiplies the defect
of the axis 0 by at most `b'/(2b)`, up to the square of the excited weight of the enlarged axis
on the box with the axis 0 doubled and that side halved. -/
theorem et_transverse {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (t b b' : ℕ) (M : Fin 3 → ℕ) (j : Fin 3)
    (ht : 0 < t) (hb : 0 < b) (hM : ∀ a, 0 < M a) (hMj : M j = 2 * b) (hbb' : 2 * b ≤ b') :
    (2 * (b : ℝ)) * et G R β t (Function.update M j b') ≤
      (b' : ℝ) * (et G R β t M +
        (Real.exp (et G R β b (Function.update M j (2 * t))) - 1) ^ 2) := by
  have hb' : 0 < b' := by omega
  have h2b : 0 < 2 * b := by omega
  have h2t : 0 < 2 * t := by omega
  have hsw : ∀ s u : ℕ, 0 < s → 0 < u →
      zt G R β s (Function.update M j u) = zt G R β u (Function.update M j s) := by
    intro s u hs hu
    have h := zt_swap G R β s (Function.update M j u) j hs (update_pos hM j hu)
    rw [Function.update_self, Function.update_idem] at h
    exact h
  have hMeq : Function.update M j (2 * b) = M := by
    rw [← hMj]
    exact Function.update_eq_self j M
  have e1 : et G R β t (Function.update M j b') =
      2 * Real.log (zt G R β b' (Function.update M j t)) -
        Real.log (zt G R β b' (Function.update M j (2 * t))) := by
    unfold et
    rw [hsw t b' ht hb', hsw (2 * t) b' h2t hb']
  have e2 : et G R β t M =
      2 * Real.log (zt G R β (2 * b) (Function.update M j t)) -
        Real.log (zt G R β (2 * b) (Function.update M j (2 * t))) := by
    have h1 := hsw t (2 * b) ht h2b
    have h2 := hsw (2 * t) (2 * b) h2t h2b
    rw [hMeq] at h1 h2
    unfold et
    rw [h1, h2]
  have hU := zt_upper G R hβ (Function.update M j t) (update_pos hM j ht) h2b hbb'
  have hL := zt_lower G R hβ (Function.update M j (2 * t)) (update_pos hM j h2t) hb hb'
  rw [e1, e2]
  push_cast at hU
  linarith

lemma div_aux {l m x y : ℝ} (hl : 0 < l) (h : 2 * l * x ≤ 2 * m * y) : x ≤ m / l * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hl]
  linarith

/-- one side of the slice enlarged from `2L` to `2M`, for the two boxes of the sides `L` and `M`
on the axis 0 -/
lemma enl_two_step {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L Mm : ℕ)
    (hL : 0 < L) (hLM : L ≤ Mm) (S : Fin 3 → ℕ) (j : Fin 3) (hS : ∀ a, 0 < S a)
    (hSj : S j = 2 * L) :
    et G R β L (Function.update S j (2 * Mm)) ≤
        ((Mm : ℝ) / (L : ℝ)) * (et G R β L S + (Real.exp (et G R β L S) - 1) ^ 2) ∧
      et G R β Mm (Function.update S j (2 * Mm)) ≤
        ((Mm : ℝ) / (L : ℝ)) * (et G R β Mm S +
          (Real.exp (et G R β L (Function.update S j (2 * Mm))) - 1) ^ 2) := by
  have hMm : 0 < Mm := lt_of_lt_of_le hL hLM
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hSeq : Function.update S j (2 * L) = S := by
    rw [← hSj]
    exact Function.update_eq_self j S
  constructor
  · have h := et_transverse G R hβ L L (2 * Mm) S j hL hL hS hSj (by omega)
    rw [hSeq] at h
    push_cast at h
    exact div_aux hLr h
  · have h := et_transverse G R hβ Mm L (2 * Mm) S j hMm hL hS hSj (by omega)
    push_cast at h
    exact div_aux hLr h

/-- the slice with the three sides `2N` -/
def cubeSlice (N : ℕ) : Fin 3 → ℕ := fun _ => 2 * N

/-- the slice `(2M, 2L, 2L)` -/
def slice1 (L Mm : ℕ) : Fin 3 → ℕ := Function.update (cubeSlice L) 0 (2 * Mm)

/-- the slice `(2M, 2M, 2L)` -/
def slice2 (L Mm : ℕ) : Fin 3 → ℕ := Function.update (slice1 L Mm) 1 (2 * Mm)

lemma cubeSlice_pos {N : ℕ} (hN : 0 < N) : ∀ a, 0 < cubeSlice N a := by
  intro a
  show 0 < 2 * N
  omega

lemma slice3_eq (L Mm : ℕ) : Function.update (slice2 L Mm) 2 (2 * Mm) = cubeSlice Mm := by
  funext a
  fin_cases a <;> simp [slice2, slice1, cubeSlice]

lemma slice1_one (L Mm : ℕ) : slice1 L Mm 1 = 2 * L := by
  simp [slice1, cubeSlice]

lemma slice2_two (L Mm : ℕ) : slice2 L Mm 2 = 2 * L := by
  simp [slice2, slice1, cubeSlice]

/-- **the recursion of an enlargement**: the six steps from the box `(L; 2L, 2L, 2L)` to the box
`(M; 2M, 2M, 2M)`, the slice enlarged one side at a time. -/
theorem enl_core {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L Mm : ℕ)
    (hL : 0 < L) (hLM : L ≤ Mm) :
    ∃ x2 x3 x4 d2 d3 : ℝ, 0 ≤ x2 ∧ 0 ≤ x3 ∧ 0 ≤ x4 ∧ 0 ≤ d2 ∧ 0 ≤ d3 ∧
      x2 ≤ ((Mm : ℝ) / (L : ℝ)) * (et G R β L (cubeSlice L) +
        (Real.exp (et G R β L (cubeSlice L)) - 1) ^ 2) ∧
      x3 ≤ ((Mm : ℝ) / (L : ℝ)) * (x2 + (Real.exp x2 - 1) ^ 2) ∧
      x4 ≤ ((Mm : ℝ) / (L : ℝ)) * (x3 + (Real.exp x3 - 1) ^ 2) ∧
      d2 ≤ ((Mm : ℝ) / (L : ℝ)) * (et G R β Mm (cubeSlice L) + (Real.exp x2 - 1) ^ 2) ∧
      d3 ≤ ((Mm : ℝ) / (L : ℝ)) * (d2 + (Real.exp x3 - 1) ^ 2) ∧
      et G R β Mm (cubeSlice Mm) ≤ ((Mm : ℝ) / (L : ℝ)) * (d3 + (Real.exp x4 - 1) ^ 2) := by
  have hMm : 0 < Mm := lt_of_lt_of_le hL hLM
  have h2Mm : 0 < 2 * Mm := by omega
  have hS0 : ∀ a, 0 < cubeSlice L a := cubeSlice_pos hL
  have hS1 : ∀ a, 0 < slice1 L Mm a := update_pos hS0 0 h2Mm
  have hS2 : ∀ a, 0 < slice2 L Mm a := update_pos hS1 1 h2Mm
  obtain ⟨a1, b1⟩ := enl_two_step G R hβ L Mm hL hLM (cubeSlice L) 0 hS0 rfl
  obtain ⟨a2, b2⟩ := enl_two_step G R hβ L Mm hL hLM (slice1 L Mm) 1 hS1 (slice1_one L Mm)
  obtain ⟨a3, b3⟩ := enl_two_step G R hβ L Mm hL hLM (slice2 L Mm) 2 hS2 (slice2_two L Mm)
  rw [slice3_eq] at a3 b3
  exact ⟨et G R β L (slice1 L Mm), et G R β L (slice2 L Mm), et G R β L (cubeSlice Mm),
    et G R β Mm (slice1 L Mm), et G R β Mm (slice2 L Mm),
    et_nonneg G R hβ _ hS1 hL, et_nonneg G R hβ _ hS2 hL,
    et_nonneg G R hβ _ (cubeSlice_pos hMm) hL,
    et_nonneg G R hβ _ hS1 hMm, et_nonneg G R hβ _ hS2 hMm, a1, a2, a3, b1, b2, b3⟩

theorem et_enlarge_crude {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L Mm : ℕ)
    (hL : 0 < L) (hLM : L ≤ Mm) (hM2 : Mm ≤ 2 * L)
    (hA : et G R β L (cubeSlice L) ≤ 1 / 1000) :
    et G R β Mm (cubeSlice Mm) ≤ 17 * et G R β L (cubeSlice L) := by
  have hMm : 0 < Mm := lt_of_lt_of_le hL hLM
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM2r : (Mm : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hM2
  have hρ2 : (Mm : ℝ) / (L : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hLr]
    exact hM2r
  have hcs := cubeSlice_pos hL
  have hA0 := et_nonneg G R hβ (cubeSlice L) hcs hL
  have hd1 := et_nonneg G R hβ (cubeSlice L) hcs hMm
  have h1 := et_long G R hβ (cubeSlice L) hcs hL hLM
  obtain ⟨x2, x3, x4, d2, d3, hx2, hx3, hx4, hd2, hd3, h2, h3, h4, g2, g3, g4⟩ :=
    enl_core G R hβ L Mm hL hLM
  exact enl_numeric_crude hρ2 hA0 hA hx2 hx3 hx4 hd1 hd2 hd3 h1 h2 h3 h4 g2 g3 g4

theorem et_enlarge_sharp {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L Mm : ℕ)
    (hL : 0 < L) (h3L : 3 * L ≤ 2 * Mm) (hM2 : Mm ≤ 2 * L)
    (hA : et G R β L (cubeSlice L) ≤ 41 / 10000) :
    et G R β Mm (cubeSlice Mm) ≤ (21 / 10) * et G R β L (cubeSlice L) := by
  have hLM : L ≤ Mm := by omega
  have hMm : 0 < Mm := lt_of_lt_of_le hL hLM
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hM2r : (Mm : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hM2
  have hρ2 : (Mm : ℝ) / (L : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hLr]
    exact hM2r
  have hcs := cubeSlice_pos hL
  have hA0 := et_nonneg G R hβ (cubeSlice L) hcs hL
  have hd1 := et_nonneg G R hβ (cubeSlice L) hcs hMm
  have h1 := et_long_sharp G R hβ (cubeSlice L) hcs hL h3L
  obtain ⟨x2, x3, x4, d2, d3, hx2, hx3, hx4, hd2, hd3, h2, h3, h4, g2, g3, g4⟩ :=
    enl_core G R hβ L Mm hL hLM
  exact enl_numeric_sharp hρ2 hA0 hA hx2 hx3 hx4 hd1 hd2 hd3 h1 h2 h3 h4 g2 g3 g4

/-! ## Part E. The swap defect -/

omit [T2Space G] [SecondCountableTopology G] in
lemma swapDefect4D_clamp (s : G → ℝ) (β : ℝ) (N : ℕ) :
    swapDefect4D G s β N = swapDefect4D G s (max β 0) N := by
  unfold swapDefect4D
  rw [max_eq_left (le_max_right β 0)]

omit [T2Space G] [SecondCountableTopology G] in
lemma swapDefect4D_eq_et {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) {N : ℕ}
    (hN : 0 < N) :
    swapDefect4D G (charPlaq G R) β N = et G R β N (cubeSlice N) := by
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (2 * N) := ⟨(Nat.mul_pos two_pos hN).ne'⟩
  have : ∀ a, NeZero (cubeSlice N a) := fun a => ⟨(cubeSlice_pos hN a).ne'⟩
  rw [swapDefect4D_of_nonneg G (charPlaq G R) hβ hN]
  unfold et
  rw [zt_eq G R β N (cubeSlice N), zt_eq G R β (2 * N) (cubeSlice N)]
  have h1 : boxHalf4D N = cons4 N (cubeSlice N) := by
    funext μ
    fin_cases μ <;> rfl
  have h2 : boxFull4D N = cons4 (2 * N) (cubeSlice N) := by
    funext μ
    fin_cases μ <;> rfl
  rw [wilsonPartition4D_congr_sides G h1, wilsonPartition4D_congr_sides G h2]

/-- **THE ENLARGEMENT OF A COLD BOX, CRUDE FORM**: for `L ≤ M ≤ 2L`, a box of the side `L` with a
defect of at most `1/1000` gives at the side `M`, at the same coupling, at most seventeen times
its defect. -/
theorem swapDefect4D_enlarge_crude {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L Mm : ℕ}
    (hL : 0 < L) (hLM : L ≤ Mm) (hM2 : Mm ≤ 2 * L)
    (hA : swapDefect4D G (charPlaq G R) β L ≤ 1 / 1000) :
    swapDefect4D G (charPlaq G R) β Mm ≤ 17 * swapDefect4D G (charPlaq G R) β L := by
  have hβ : 0 ≤ max β 0 := le_max_right β 0
  have hMm : 0 < Mm := lt_of_lt_of_le hL hLM
  rw [swapDefect4D_clamp G _ β L, swapDefect4D_eq_et G R hβ hL] at hA
  rw [swapDefect4D_clamp G _ β L, swapDefect4D_clamp G _ β Mm, swapDefect4D_eq_et G R hβ hL,
    swapDefect4D_eq_et G R hβ hMm]
  exact et_enlarge_crude G R hβ L Mm hL hLM hM2 hA

/-- **THE ENLARGEMENT OF A COLD BOX, SHARP FORM**: for `3L ≤ 2M ≤ 4L`, a box of the side `L`
with a defect of at most `41/10000` gives at the side `M`, at the same coupling, at most `21/10`
of its defect. -/
theorem swapDefect4D_enlarge_sharp {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {L Mm : ℕ}
    (hL : 0 < L) (h3L : 3 * L ≤ 2 * Mm) (hM2 : Mm ≤ 2 * L)
    (hA : swapDefect4D G (charPlaq G R) β L ≤ 41 / 10000) :
    swapDefect4D G (charPlaq G R) β Mm ≤ (21 / 10) * swapDefect4D G (charPlaq G R) β L := by
  have hβ : 0 ≤ max β 0 := le_max_right β 0
  have hMm : 0 < Mm := by omega
  rw [swapDefect4D_clamp G _ β L, swapDefect4D_eq_et G R hβ hL] at hA
  rw [swapDefect4D_clamp G _ β L, swapDefect4D_clamp G _ β Mm, swapDefect4D_eq_et G R hβ hL,
    swapDefect4D_eq_et G R hβ hMm]
  exact et_enlarge_sharp G R hβ L Mm hL h3L hM2 hA

end Concrete

/-! ## Part F. What the enlargement gives on cold boxes -/

section Laws

/-- the two enlargement laws of a defect function -/
structure EnlargementLaws (A : ℝ → ℕ → ℝ) : Prop where
  crude : ∀ (β : ℝ) (L M : ℕ), 0 < L → L ≤ M → M ≤ 2 * L → A β L ≤ 1 / 1000 →
    A β M ≤ 17 * A β L
  sharp : ∀ (β : ℝ) (L M : ℕ), 0 < L → 3 * L ≤ 2 * M → M ≤ 2 * L → A β L ≤ 41 / 10000 →
    A β M ≤ (21 / 10) * A β L

/-- on a cold box the doublings square the defect: `68 A(2^k N) ≤ (68 A(N))^(2^k)` -/
lemma pow_chain {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ) (N : ℕ)
    (h : A β N ≤ 1 / 80) (k : ℕ) :
    68 * A β (2 ^ k * N) ≤ (68 * A β N) ^ (2 ^ k) ∧ A β (2 ^ k * N) ≤ 1 / 80 := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact ⟨le_refl _, h⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h0 := IC.hA_nonneg β (2 ^ k * N)
    have hd := IC.hdoub β (2 ^ k * N) ih2
    have hside : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    rw [hside]
    have h68 : 0 ≤ 68 * A β (2 ^ k * N) := by linarith
    have hsq : (68 * A β (2 ^ k * N)) ^ 2 ≤ ((68 * A β N) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ h68 ih1 2
    have hpow : ((68 * A β N) ^ (2 ^ k)) ^ 2 = (68 * A β N) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    have hsq80 : (A β (2 ^ k * N)) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ h0 ih2 2
    constructor
    · calc 68 * A β (2 * (2 ^ k * N)) ≤ 68 * (68 * (A β (2 ^ k * N)) ^ 2) := by linarith
        _ = (68 * A β (2 ^ k * N)) ^ 2 := by ring
        _ ≤ ((68 * A β N) ^ (2 ^ k)) ^ 2 := hsq
        _ = (68 * A β N) ^ (2 ^ (k + 1)) := hpow
    · have h2 : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
      linarith

/-- every side `M ≥ N` lies in one dyadic window over `N` -/
lemma exists_dyadic (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) :
    ∃ k : ℕ, 2 ^ k * N ≤ M ∧ M < 2 ^ (k + 1) * N := by
  have hex : ∃ k : ℕ, M < 2 ^ (k + 1) * N := by
    refine ⟨M, ?_⟩
    have h1 : M < 2 ^ (M + 1) :=
      Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))
    exact Nat.lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ hN)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simpa using hNM
  · have hmin := Nat.find_min hex (Nat.sub_one_lt hpos.ne')
    have hk : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
    rw [hk] at hmin
    exact not_lt.mp hmin

/-- **THE RUNG AT EQUAL COUPLING**: on a cold box, blocking by thirteen at the same coupling does
not increase the defect. -/
theorem thirteen_of_laws {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    (β : ℝ) (N : ℕ) (h : A β N ≤ 1 / 80) : A β (13 * N) ≤ A β N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have ha0 : 0 ≤ A β N := IC.hA_nonneg β N
  obtain ⟨h8, -⟩ := pow_chain IC β N h 3
  have h8N : (2 : ℕ) ^ 3 * N = 8 * N := by norm_num
  rw [h8N] at h8
  have h68 : 68 * A β N ≤ 17 / 20 := by linarith
  have h68' : 0 ≤ 68 * A β N := by linarith
  have hp7 : (68 * A β N) ^ 7 ≤ (17 / 20 : ℝ) ^ 7 := pow_le_pow_left₀ h68' h68 7
  have hp8 : (68 * A β N) ^ (2 ^ 3) = (68 * A β N) * (68 * A β N) ^ 7 := by ring
  have hA8 : A β (8 * N) ≤ A β N * (17 / 20 : ℝ) ^ 7 := by
    have h1 : (68 * A β N) * (68 * A β N) ^ 7 ≤ (68 * A β N) * (17 / 20 : ℝ) ^ 7 :=
      mul_le_mul_of_nonneg_left hp7 h68'
    rw [hp8] at h8
    linarith
  have hc7 : (17 / 20 : ℝ) ^ 7 ≤ 32058 / 100000 := by norm_num
  have hA8' : A β (8 * N) ≤ A β N * (32058 / 100000) :=
    le_trans hA8 (mul_le_mul_of_nonneg_left hc7 ha0)
  have hA8small : A β (8 * N) ≤ 41 / 10000 := by linarith
  have hE := EL.sharp β (8 * N) (13 * N) (by omega) (by omega) (by omega) hA8small
  linarith

/-- **COLD AT ONE SIDE, COLD AT EVERY SIDE FROM THIRTY-TWO TIMES IT ON**, at the same coupling,
with a defect at most the first one's and at most `1/700`. -/
theorem far_of_laws {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    (β : ℝ) {N : ℕ} (hN : 0 < N) (h : A β N ≤ 1 / 80) {M : ℕ} (hM : 32 * N ≤ M) :
    A β M ≤ A β N ∧ A β M ≤ 1 / 700 := by
  have ha0 : 0 ≤ A β N := IC.hA_nonneg β N
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic N M hN (by omega)
  have hk5 : 5 ≤ k := by
    by_contra hlt
    have hk4 : k + 1 ≤ 5 := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk4
    have h32N : 2 ^ (k + 1) * N ≤ 32 * N := by
      calc 2 ^ (k + 1) * N ≤ 2 ^ 5 * N := Nat.mul_le_mul_right N hpow
        _ = 32 * N := by norm_num
    exact absurd (lt_of_lt_of_le hk2 (le_trans h32N hM)) (lt_irrefl M)
  obtain ⟨hc, -⟩ := pow_chain IC β N h k
  have h68 : 68 * A β N ≤ 17 / 20 := by linarith
  have h68' : 0 ≤ 68 * A β N := by linarith
  have h68one : 68 * A β N ≤ 1 := by linarith
  have h32 : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk5
  have hmono : (68 * A β N) ^ (2 ^ k) ≤ (68 * A β N) ^ 32 :=
    pow_le_pow_of_le_one h68' h68one h32
  have hp31 : (68 * A β N) ^ 31 ≤ (17 / 20 : ℝ) ^ 31 := pow_le_pow_left₀ h68' h68 31
  have hsplit : (68 * A β N) ^ 32 = (68 * A β N) * (68 * A β N) ^ 31 := by ring
  have hAL : A β (2 ^ k * N) ≤ A β N * (17 / 20 : ℝ) ^ 31 := by
    have h1 : (68 * A β N) * (68 * A β N) ^ 31 ≤ (68 * A β N) * (17 / 20 : ℝ) ^ 31 :=
      mul_le_mul_of_nonneg_left hp31 h68'
    rw [hsplit] at hmono
    linarith
  have hc31 : (17 / 20 : ℝ) ^ 31 ≤ 65 / 10000 := by norm_num
  have hAL' : A β (2 ^ k * N) ≤ A β N * (65 / 10000) :=
    le_trans hAL (mul_le_mul_of_nonneg_left hc31 ha0)
  have hALsmall : A β (2 ^ k * N) ≤ 1 / 1000 := by linarith
  have hL : 0 < 2 ^ k * N := Nat.mul_pos (pow_pos (by norm_num) k) hN
  have hM2 : M ≤ 2 * (2 ^ k * N) := by
    have hside : 2 ^ (k + 1) * N = 2 * (2 ^ k * N) := by ring
    rw [hside] at hk2
    exact le_of_lt hk2
  have hE := EL.crude β (2 ^ k * N) M hL hk1 hM2 hALsmall
  constructor
  · linarith
  · linarith

/-- **UNIFORM COLDNESS FROM ONE VERY COLD UNIT BOX**: if the box of the side one has a defect of
at most `x ≤ 1/120`, every side from eight on has a defect of at most `(68 x)^8 / 4`. -/
theorem uniform_of_unit {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    (β : ℝ) (x : ℝ) (hx : A β 1 ≤ x) (hx120 : x ≤ 1 / 120) {M : ℕ} (hM : 8 ≤ M) :
    A β M ≤ (68 * x) ^ 8 / 4 := by
  have ha0 : 0 ≤ A β 1 := IC.hA_nonneg β 1
  have hcold : A β 1 ≤ 1 / 80 := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic 1 M one_pos (by omega)
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk' : k + 1 ≤ 3 := by omega
    have hpow : 2 ^ (k + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk'
    have h8 : 2 ^ (k + 1) * 1 ≤ 8 := by
      calc 2 ^ (k + 1) * 1 ≤ 2 ^ 3 * 1 := Nat.mul_le_mul_right 1 hpow
        _ = 8 := by norm_num
    exact absurd (lt_of_lt_of_le hk2 (le_trans h8 hM)) (lt_irrefl M)
  obtain ⟨hc, -⟩ := pow_chain IC β 1 hcold k
  have h68' : 0 ≤ 68 * A β 1 := by linarith
  have h68x : 68 * A β 1 ≤ 68 * x := by linarith
  have h68one : 68 * A β 1 ≤ 1 := by linarith
  have h8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  have hmono : (68 * A β 1) ^ (2 ^ k) ≤ (68 * A β 1) ^ 8 := pow_le_pow_of_le_one h68' h68one h8
  have hx8 : (68 * A β 1) ^ 8 ≤ (68 * x) ^ 8 := pow_le_pow_left₀ h68' h68x 8
  have hAL : 68 * A β (2 ^ k * 1) ≤ (68 * x) ^ 8 := le_trans hc (le_trans hmono hx8)
  have hx8small : (68 * x) ^ 8 ≤ (68 / 120 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 8
  have hnum : (68 / 120 : ℝ) ^ 8 ≤ 68 / 1000 := by norm_num
  have hALsmall : A β (2 ^ k * 1) ≤ 1 / 1000 := by linarith
  have hL : 0 < 2 ^ k * 1 := Nat.mul_pos (pow_pos (by norm_num) k) one_pos
  have hM2 : M ≤ 2 * (2 ^ k * 1) := by
    have hside : 2 ^ (k + 1) * 1 = 2 * (2 ^ k * 1) := by ring
    rw [hside] at hk2
    exact le_of_lt hk2
  have hE := EL.crude β (2 ^ k * 1) M hL hk1 hM2 hALsmall
  linarith

/-- the rung at equal coupling as a term of `InterfaceIRung3`: THE STEP IS THE IDENTITY, so the
orbit of the coupling does not move. -/
def interfaceIRung3_equalCoupling {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A)
    (EL : EnlargementLaws A) (β_UV : ℝ) : InterfaceIRung3 A β_UV where
  step := fun β => β
  hstep_mem := fun _ h => h
  hstep_mono := fun _ _ _ h => h
  ε := fun _ => 0
  hR3 := fun β N _ h => by
    have h13 := thirteen_of_laws IC EL β N h
    linarith
  hε_sum := fun m => by
    simp only [Finset.sum_const_zero]
    norm_num

end Laws

/-! ## Part H. A term of `InterfaceIRung3` whose coupling moves on the strong-coupling band -/

section Band

/-- the step of the band: `β + δ₀` capped at `β₁`, and the identity from `β₁` on -/
def bandStep (β₁ δ₀ β : ℝ) : ℝ := max β (min (β + δ₀) β₁)

lemma bandStep_ge (β₁ δ₀ β : ℝ) : β ≤ bandStep β₁ δ₀ β := le_max_left _ _

lemma bandStep_mono (β₁ δ₀ : ℝ) {β β' : ℝ} (h : β ≤ β') :
    bandStep β₁ δ₀ β ≤ bandStep β₁ δ₀ β' :=
  max_le_max h (min_le_min (by linarith) le_rfl)

/-- on the band the step raises the coupling by exactly `δ₀` -/
lemma bandStep_eq_add {β₁ δ₀ β : ℝ} (hδ : 0 ≤ δ₀) (h : β + δ₀ ≤ β₁) :
    bandStep β₁ δ₀ β = β + δ₀ := by
  unfold bandStep
  rw [min_eq_left h]
  exact max_eq_right (by linarith)

/-- from `β₁` on the step is the identity -/
lemma bandStep_eq_self {β₁ δ₀ β : ℝ} (h : β₁ ≤ β) : bandStep β₁ δ₀ β = β := by
  unfold bandStep
  exact max_eq_left (le_trans (min_le_right _ _) h)

lemma bandStep_le_cap {β₁ δ₀ β : ℝ} (h : β ≤ β₁) : bandStep β₁ δ₀ β ≤ β₁ :=
  max_le h (min_le_right _ _)

/-- the orbit of zero under the step is at least `min (j δ₀) β₁` -/
lemma bandStep_iterate_ge (β₁ δ₀ : ℝ) (j : ℕ) :
    min ((j : ℝ) * δ₀) β₁ ≤ (bandStep β₁ δ₀)^[j] 0 := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Function.iterate_zero, id_eq]
    exact min_le_left _ _
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases le_or_gt β₁ ((bandStep β₁ δ₀)^[j] 0) with hx | hx
    · exact le_trans (min_le_right _ _) (le_trans hx (bandStep_ge _ _ _))
    · have hj : (j : ℝ) * δ₀ ≤ (bandStep β₁ δ₀)^[j] 0 := by
        rcases min_le_iff.mp ih with h | h
        · exact h
        · exact absurd h (not_le.mpr hx)
      have hstep : min (((j + 1 : ℕ) : ℝ) * δ₀) β₁ ≤
          min ((bandStep β₁ δ₀)^[j] 0 + δ₀) β₁ := by
        refine min_le_min ?_ le_rfl
        push_cast
        linarith
      exact le_trans hstep (le_max_right _ _)

/-- **A TERM OF `InterfaceIRung3` THAT WALKS A BAND**: from a rung with one remainder `ε₁` on the
couplings `0 ≤ β' ≤ β₁` and the rung at equal coupling above, a term at `β_UV = 0` whose step
raises the coupling by `δ₀` on `[0, β₁ - δ₀]` and is the identity from `β₁` on. -/
def interfaceIRung3_band {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (EL : EnlargementLaws A)
    (β₁ δ₀ ε₁ : ℝ) (hδ : 0 < δ₀) (hε₁ : 0 ≤ ε₁)
    (hband : ∀ (β' β : ℝ) (N : ℕ), 0 ≤ β' → β' ≤ β₁ → A β' (13 * N) ≤ A β N + ε₁)
    (J : ℕ) (hJ : β₁ ≤ (J : ℝ) * δ₀) (hsum : (J : ℝ) * ε₁ ≤ 3 / 1600) :
    InterfaceIRung3 A 0 where
  step := bandStep β₁ δ₀
  hstep_mem := fun β h => le_trans h (bandStep_ge β₁ δ₀ β)
  hstep_mono := fun _ _ _ h => bandStep_mono β₁ δ₀ h
  ε := fun β => if β < β₁ then ε₁ else 0
  hR3 := by
    intro β N hβ0 hcold
    by_cases hlt : β < β₁
    · have h1 := hband (bandStep β₁ δ₀ β) β N (le_trans hβ0 (bandStep_ge β₁ δ₀ β))
        (bandStep_le_cap hlt.le)
      simp only [hlt, ↓reduceIte]
      exact h1
    · have hge : β₁ ≤ β := not_lt.mp hlt
      rw [bandStep_eq_self hge]
      simp only [hlt, ↓reduceIte, add_zero]
      exact thirteen_of_laws IC EL β N hcold
  hε_sum := by
    intro m
    have hterm : ∀ j : ℕ, (if (bandStep β₁ δ₀)^[j] 0 < β₁ then ε₁ else 0) ≤
        (if j < J then ε₁ else 0) := by
      intro j
      by_cases hx : (bandStep β₁ δ₀)^[j] 0 < β₁
      · have hmin := bandStep_iterate_ge β₁ δ₀ j
        have hjδ : (j : ℝ) * δ₀ < β₁ := by
          rcases min_le_iff.mp hmin with h | h
          · exact lt_of_le_of_lt h hx
          · exact absurd h (not_le.mpr hx)
        have hjJ : j < J := by
          have h2 : (j : ℝ) * δ₀ < (J : ℝ) * δ₀ := lt_of_lt_of_le hjδ hJ
          have h3 : (j : ℝ) < (J : ℝ) := lt_of_mul_lt_mul_right h2 hδ.le
          exact_mod_cast h3
        simp only [hx, hjJ, ↓reduceIte, le_refl]
      · simp only [hx, ↓reduceIte]
        split_ifs
        · exact hε₁
        · exact le_refl _
    have hcard : ((Finset.range m).filter (fun j => j < J)).card ≤ J := by
      calc ((Finset.range m).filter (fun j => j < J)).card ≤ (Finset.range J).card := by
            refine Finset.card_le_card fun j hj => ?_
            rw [Finset.mem_filter] at hj
            exact Finset.mem_range.mpr hj.2
        _ = J := Finset.card_range J
    calc (∑ j ∈ Finset.range m, (if (bandStep β₁ δ₀)^[j] 0 < β₁ then ε₁ else 0))
        ≤ ∑ j ∈ Finset.range m, (if j < J then ε₁ else 0) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ j ∈ (Finset.range m).filter (fun j => j < J), ε₁ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      _ = (((Finset.range m).filter (fun j => j < J)).card : ℝ) * ε₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * ε₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε₁
      _ ≤ 3 / 1600 := hsum

end Band

/-! ## Part G. The Wilson swap defect of a compact group -/

section Carrier

open Aperanton.LatticeGaugeModel4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the two enlargement laws hold for the Wilson swap defect of every compact group and every
continuous unitary representation -/
theorem enlargementLaws_swapDefect4D_char {d : ℕ} (R : ContUnitaryRep G d) :
    EnlargementLaws (swapDefect4D G (charPlaq G R)) where
  crude := fun β _ _ hL hLM hM2 hA => swapDefect4D_enlarge_crude G R β hL hLM hM2 hA
  sharp := fun β _ _ hL h3 hM2 hA => swapDefect4D_enlarge_sharp G R β hL h3 hM2 hA

/-- the enlargement laws of a gauge carrier -/
theorem carrier_enlargementLaws {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    EnlargementLaws (swapDefect4D G C.wilsonPlaq) :=
  enlargementLaws_swapDefect4D_char C.rep

/-- **THE RUNG AT EQUAL COUPLING** for a gauge carrier: `A(β; 13N) ≤ A(β; N)` on cold boxes. -/
theorem carrier_thirteen {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (N : ℕ)
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D G C.wilsonPlaq β (13 * N) ≤ swapDefect4D G C.wilsonPlaq β N :=
  thirteen_of_laws C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C) β N h

/-- **ONE COLD BOX GIVES EVERY LARGER SIDE** for a gauge carrier: cold at the side `N`, then at
every side `M ≥ 32 N`, at the same coupling. -/
theorem carrier_far {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) {N : ℕ} (hN : 0 < N)
    (h : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80) {M : ℕ} (hM : 32 * N ≤ M) :
    swapDefect4D G C.wilsonPlaq β M ≤ swapDefect4D G C.wilsonPlaq β N ∧
      swapDefect4D G C.wilsonPlaq β M ≤ 1 / 700 :=
  far_of_laws C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C) β hN h hM

/-- the term of `InterfaceIRung3` of a gauge carrier at EQUAL coupling (the step is the identity) -/
def carrier_interfaceIRung3_equalCoupling {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β_UV : ℝ) : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) β_UV :=
  interfaceIRung3_equalCoupling C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C) β_UV

/-- **UNIFORM COLDNESS AT STRONG COUPLING**: for `0 ≤ β` with `192 d β ≤ 1/120`, every side from
eight on has a defect of at most `(13056 d β)^8 / 4`. -/
theorem carrier_strong_uniform {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 ≤ β) (hsmall : 192 * (d : ℝ) * β ≤ 1 / 120) {M : ℕ} (hM : 8 ≤ M) :
    swapDefect4D G C.wilsonPlaq β M ≤ (13056 * (d : ℝ) * β) ^ 8 / 4 := by
  have h1 := (NonPerturbativeCrossoverBase.swapDefect4D_strong_upper_bound G C.rep hβ
    (L := 1) one_pos).2
  have h2 : swapDefect4D G (charPlaq G C.rep) β 1 ≤ 192 * (d : ℝ) * β := by
    simpa using h1
  have h1' : swapDefect4D G C.wilsonPlaq β 1 ≤ 192 * (d : ℝ) * β := h2
  have h := uniform_of_unit C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C) β
    (192 * (d : ℝ) * β) h1' hsmall hM
  have e : (68 * (192 * (d : ℝ) * β)) = 13056 * (d : ℝ) * β := by ring
  rw [e] at h
  exact h

/-- the same bound read against the bar: at strong coupling every side from eight on is cold -/
theorem carrier_strong_anchor {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 ≤ β) (hsmall : 192 * (d : ℝ) * β ≤ 1 / 120) {M : ℕ} (hM : 8 ≤ M) :
    swapDefect4D G C.wilsonPlaq β M ≤ 1 / 80 := by
  have h := carrier_strong_uniform C hβ hsmall hM
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h0 : 0 ≤ 13056 * (d : ℝ) * β := mul_nonneg (mul_nonneg (by norm_num) hd0) hβ
  have h1 : 13056 * (d : ℝ) * β ≤ 68 / 120 := by linarith
  have h8 : (13056 * (d : ℝ) * β) ^ 8 ≤ (68 / 120 : ℝ) ^ 8 := pow_le_pow_left₀ h0 h1 8
  have hnum : (68 / 120 : ℝ) ^ 8 ≤ 1 / 20 := by norm_num
  linarith

/-- **THE RUNG'S INEQUALITY ON THE STRONG-COUPLING BAND**: for a coupling `β'` with `0 ≤ β'` and
`192 d β' ≤ 1/120`, every coupling `β` and every side `N`:
`A(β'; 13N) ≤ A(β; N) + (13056 d β')^8 / 4`.
It uses neither the coldness of the box `N` nor any comparison with it: at such a `β'` every side
from eight on has a defect of at most the remainder (`carrier_strong_uniform`), and `A(β; N) ≥ 0`. -/
theorem carrier_strong_band_rung {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β' : ℝ}
    (hβ' : 0 ≤ β') (hsmall : 192 * (d : ℝ) * β' ≤ 1 / 120) (β : ℝ) (N : ℕ) :
    swapDefect4D G C.wilsonPlaq β' (13 * N) ≤
      swapDefect4D G C.wilsonPlaq β N + (13056 * (d : ℝ) * β') ^ 8 / 4 := by
  have h0 : 0 ≤ swapDefect4D G C.wilsonPlaq β N := C.interfaceICrit_swapDefect4D.hA_nonneg β N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : swapDefect4D G C.wilsonPlaq β' (13 * 0) = 0 := by simp [swapDefect4D]
    rw [hz]
    have hp : 0 ≤ (13056 * (d : ℝ) * β') ^ 8 / 4 := by positivity
    linarith
  · have h := carrier_strong_uniform C hβ' hsmall (M := 13 * N) (by omega)
    linarith


/-- the rung's inequality on the strong-coupling band with ONE remainder: for `0 ≤ β' ≤ β₁` with
`192 d β₁ ≤ 1/120`, every coupling `β` and every side `N`:
`A(β'; 13N) ≤ A(β; N) + (13056 d β₁)^8 / 4`. -/
theorem carrier_strong_band_rung_uniform {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β₁ : ℝ} (hsmall : 192 * (d : ℝ) * β₁ ≤ 1 / 120) (β' β : ℝ) (N : ℕ) (hβ' : 0 ≤ β')
    (hle : β' ≤ β₁) :
    swapDefect4D G C.wilsonPlaq β' (13 * N) ≤
      swapDefect4D G C.wilsonPlaq β N + (13056 * (d : ℝ) * β₁) ^ 8 / 4 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h192 : (0 : ℝ) ≤ 192 * (d : ℝ) := mul_nonneg (by norm_num) hd0
  have h13056 : (0 : ℝ) ≤ 13056 * (d : ℝ) := mul_nonneg (by norm_num) hd0
  have hsmall' : 192 * (d : ℝ) * β' ≤ 1 / 120 :=
    le_trans (mul_le_mul_of_nonneg_left hle h192) hsmall
  have h := carrier_strong_band_rung C hβ' hsmall' β N
  have h0 : 0 ≤ 13056 * (d : ℝ) * β' := mul_nonneg h13056 hβ'
  have h1 : 13056 * (d : ℝ) * β' ≤ 13056 * (d : ℝ) * β₁ := mul_le_mul_of_nonneg_left hle h13056
  have h8 : (13056 * (d : ℝ) * β') ^ 8 ≤ (13056 * (d : ℝ) * β₁) ^ 8 := pow_le_pow_left₀ h0 h1 8
  linarith

/-- **THE BAND TERM OF A GAUGE CARRIER**: a term of `InterfaceIRung3` at `β_UV = 0` whose step is
`bandStep β₁ δ₀` (it adds `δ₀` to the coupling on `[0, β₁ - δ₀]` and is the identity from `β₁`
on), for every `β₁` with `192 d β₁ ≤ 1/120` and every `J` with `β₁ ≤ J δ₀` whose `J` remainders
fit under `3/1600`. -/
def carrier_interfaceIRung3_band {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β₁ δ₀ : ℝ) (hδ : 0 < δ₀) (hsmall : 192 * (d : ℝ) * β₁ ≤ 1 / 120)
    (J : ℕ) (hJ : β₁ ≤ (J : ℝ) * δ₀)
    (hsum : (J : ℝ) * ((13056 * (d : ℝ) * β₁) ^ 8 / 4) ≤ 3 / 1600) :
    InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0 :=
  interfaceIRung3_band C.interfaceICrit_swapDefect4D (carrier_enlargementLaws C) β₁ δ₀
    ((13056 * (d : ℝ) * β₁) ^ 8 / 4) hδ (by positivity)
    (fun β' β N hβ' hle => carrier_strong_band_rung_uniform C hsmall β' β N hβ' hle) J hJ hsum

/-- **SU(2), THE BAND TERM WITH ITS NUMBERS**: at `β_UV = 0`, with `β₁ = 1/200000`,
`δ₀ = 1/200000000` and `J = 1000`. Its step adds `δ₀` to the coupling on `[0, β₁ - δ₀]`
(`su2_interfaceIRung3_band_step_add`) and IS THE IDENTITY FROM `β₁` ON
(`su2_interfaceIRung3_band_step_self`): this is not the rung of the crossover. -/
def su2_interfaceIRung3_band :
    InterfaceIRung3 (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) 0 :=
  carrier_interfaceIRung3_band su2GaugeCarrier (1 / 200000) (1 / 200000000) (by norm_num)
    (by norm_num) 1000 (by norm_num) (by norm_num)

/-- on the band the step of the SU(2) term adds `1/200000000` to the coupling -/
theorem su2_interfaceIRung3_band_step_add {β : ℝ} (h : β + 1 / 200000000 ≤ 1 / 200000) :
    su2_interfaceIRung3_band.step β = β + 1 / 200000000 :=
  bandStep_eq_add (by norm_num) h

/-- from `1/200000` on the step of the SU(2) term is the identity -/
theorem su2_interfaceIRung3_band_step_self {β : ℝ} (h : 1 / 200000 ≤ β) :
    su2_interfaceIRung3_band.step β = β :=
  bandStep_eq_self h

/-- SU(2): on a cold box, blocking by thirteen at the same coupling does not increase the defect -/
theorem su2_thirteen (β : ℝ) (N : ℕ)
    (h : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β (13 * N) ≤
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β N :=
  carrier_thirteen su2GaugeCarrier β N h

/-- SU(2): at `0 ≤ β ≤ 1/46080` every side from eight on is cold -/
theorem su2_strong_anchor {β : ℝ} (hβ : 0 ≤ β) (hle : β ≤ 1 / 46080) {M : ℕ} (hM : 8 ≤ M) :
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β M ≤ 1 / 80 := by
  refine carrier_strong_anchor su2GaugeCarrier hβ ?_ hM
  push_cast
  linarith

open Aperanton.ClayYangMillsDefs in
/-- the SU(2) band term typed on the carrier of the crown
(`su2IsCompactConnectedSimpleLieGroup.carrier`, which is `su2GaugeCarrier`) -/
def su2Crown_interfaceIRung3_band :
    InterfaceIRung3
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) 0 :=
  su2_interfaceIRung3_band

open Aperanton.ClayYangMillsDefs in
/-- the SU(2) term at equal coupling typed on the carrier of the crown: THE STEP IS THE IDENTITY -/
def su2Crown_interfaceIRung3_equalCoupling (β_UV : ℝ) :
    InterfaceIRung3
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) β_UV :=
  carrier_interfaceIRung3_equalCoupling su2IsCompactConnectedSimpleLieGroup.carrier β_UV

end Carrier

end

end Aperanton.SwapDefectEnlargement

#print axioms Aperanton.SwapDefectEnlargement.swapDefect4D_enlarge_crude
#print axioms Aperanton.SwapDefectEnlargement.swapDefect4D_enlarge_sharp
#print axioms Aperanton.SwapDefectEnlargement.enlargementLaws_swapDefect4D_char
#print axioms Aperanton.SwapDefectEnlargement.thirteen_of_laws
#print axioms Aperanton.SwapDefectEnlargement.far_of_laws
#print axioms Aperanton.SwapDefectEnlargement.uniform_of_unit
#print axioms Aperanton.SwapDefectEnlargement.carrier_thirteen
#print axioms Aperanton.SwapDefectEnlargement.carrier_far
#print axioms Aperanton.SwapDefectEnlargement.carrier_interfaceIRung3_equalCoupling
#print axioms Aperanton.SwapDefectEnlargement.carrier_strong_uniform
#print axioms Aperanton.SwapDefectEnlargement.carrier_strong_anchor
#print axioms Aperanton.SwapDefectEnlargement.carrier_strong_band_rung
#print axioms Aperanton.SwapDefectEnlargement.carrier_interfaceIRung3_band
#print axioms Aperanton.SwapDefectEnlargement.su2_interfaceIRung3_band
#print axioms Aperanton.SwapDefectEnlargement.su2_interfaceIRung3_band_step_add
#print axioms Aperanton.SwapDefectEnlargement.su2_interfaceIRung3_band_step_self
#print axioms Aperanton.SwapDefectEnlargement.su2_thirteen
#print axioms Aperanton.SwapDefectEnlargement.su2_strong_anchor
#print axioms Aperanton.SwapDefectEnlargement.su2Crown_interfaceIRung3_band
#print axioms Aperanton.SwapDefectEnlargement.su2Crown_interfaceIRung3_equalCoupling
