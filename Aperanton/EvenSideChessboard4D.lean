/-
  EvenSideChessboard4D: the reflection estimate along one axis on a torus of every even side
  (the slope page's section 113; the operator's roadmap of 2026-11-20 02:3x, Step B, second
  item; seat iii-5e, 2026-11-20).

  The kernel's two doubling theorems (`ymExpect4D_dyadic_slab_axis0`,
  `ymExpect4D_dyadic_odd_slice_axis0`) hold on sides that are powers of two.  Here the side of
  the axis is `2 n` with `n ≥ 1` arbitrary.

  * ES1 `site_refl_schwarz`: for two functions that do not read the negative half,
    `E[F(θU) H(U)]² ≤ E[F(θU) F(U)] E[H(θU) H(U)]`.
  * ES2 `pow_le_of_logConvex`, `pow_le_of_evenLogConvex`, `pow_le_of_two_families`: a sequence
    `a ≥ 0` with `a 0 = 1` that is log-convex (at every index, or at the even indices with
    `a 1 ² ≤ a 2`) has `a 1 ^ n ≤ a n`.
  * ES3 `ymExpect4D_even_slab_axis0`: `E[g(·, 0)] ^ (2 n) ≤ E[∏ over all 2n slabs]`.
  * ES4 `ymExpect4D_even_odd_slice_axis0`: `E[g(·, 1)] ^ n ≤ E[∏ over the n odd slices]`, for
    `n` even and for `n` odd.  For `n` odd the slice `n` lies on the mirror plane: each side
    takes the square root of its factor (`planeRun`).

  ES3 and ES4 are each in two steps: from the Schwarz family of the runs, a hypothesis on
  `ymExpect4D` (`slab_chess_of_schwarz`, `slice_chess_of_schwarz`), and the family itself
  (`slab_schwarz`, `slice_schwarz0`, `plane_schwarz`).

  WHAT IT IS NOT.  No estimate on a plaquette.  Every statement holds for every compact group.
  `(UNB)` is not proved.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.MonopoleFreeOpenCylinder4D
import Aperanton.SiteReflectionSchwarz4D

set_option linter.style.header false
set_option linter.style.setOption false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SiteReflectionSchwarz4D

namespace Aperanton.EvenSideChessboard4D

noncomputable section

/-! ## 1. ES2: log-convex sequences -/

/-- **ES2 (B).**  A sequence that is not negative, starts at `1` and is log-convex below `n`
has `a 1 ^ n ≤ a n`. -/
theorem pow_le_of_logConvex (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j, 0 ≤ a j) (h0 : a 0 = 1)
    (hc : ∀ j, j + 1 < n → a (j + 1) ^ 2 ≤ a j * a (j + 2)) :
    a 1 ^ n ≤ a n := by
  have hP : ∀ m, m < n → a m ^ (m + 1) ≤ a (m + 1) ^ m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [h0]
      simp
    | succ m ih =>
      intro hm
      have ih' : a m ^ (m + 1) ≤ a (m + 1) ^ m := ih (by omega)
      have hcm : a (m + 1) ^ 2 ≤ a m * a (m + 2) := hc m hm
      rcases (ha (m + 1)).eq_or_lt with hz | hpos
      · have hne : m + 1 + 1 ≠ 0 := by omega
        rw [← hz, zero_pow hne]
        exact pow_nonneg (ha _) _
      · have h1 : (a (m + 1) ^ 2) ^ (m + 1) ≤ (a m * a (m + 2)) ^ (m + 1) :=
          pow_le_pow_left₀ (sq_nonneg _) hcm _
        have h2 : (a m * a (m + 2)) ^ (m + 1) ≤ a (m + 1) ^ m * a (m + 2) ^ (m + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right ih' (pow_nonneg (ha _) _)
        have h3 : (a (m + 1) ^ 2) ^ (m + 1) = a (m + 1) ^ m * a (m + 1) ^ (m + 2) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
        rw [h3] at h1
        exact le_of_mul_le_mul_left (h1.trans h2) (pow_pos hpos m)
  have hQ : ∀ m, m ≤ n → a 1 ^ m ≤ a m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [h0]
      simp
    | succ m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · subst hm0
        simp
      · have ih' : a 1 ^ m ≤ a m := ih (by omega)
        have hPm : a m ^ (m + 1) ≤ a (m + 1) ^ m := hP m (by omega)
        have hne : m ≠ 0 := by omega
        have h1 : (a 1 ^ (m + 1)) ^ m ≤ a (m + 1) ^ m := by
          calc (a 1 ^ (m + 1)) ^ m = (a 1 ^ m) ^ (m + 1) := by
                rw [← pow_mul, ← pow_mul, Nat.mul_comm]
            _ ≤ a m ^ (m + 1) := pow_le_pow_left₀ (pow_nonneg (ha 1) m) ih' _
            _ ≤ a (m + 1) ^ m := hPm
        exact le_of_pow_le_pow_left₀ hne (ha (m + 1)) h1
  exact hQ n le_rfl

/-- **ES2 (A).**  A sequence that is not negative, starts at `1`, has `a 1 ² ≤ a 2` and is
log-convex along its even indices below `2 M` has `a 1 ^ (2 M) ≤ a (2 M)`. -/
theorem pow_le_of_evenLogConvex (a : ℕ → ℝ) (M : ℕ) (ha : ∀ j, 0 ≤ a j) (h0 : a 0 = 1)
    (h1 : a 1 ^ 2 ≤ a 2)
    (hc : ∀ m, m + 1 < M → a (2 * (m + 1)) ^ 2 ≤ a (2 * m) * a (2 * (m + 2))) :
    a 1 ^ (2 * M) ≤ a (2 * M) := by
  have hB : a (2 * 1) ^ M ≤ a (2 * M) :=
    pow_le_of_logConvex (fun m ↦ a (2 * m)) M (fun m ↦ ha (2 * m)) h0 hc
  calc a 1 ^ (2 * M) = (a 1 ^ 2) ^ M := pow_mul _ _ _
    _ ≤ a 2 ^ M := pow_le_pow_left₀ (sq_nonneg _) h1 M
    _ = a (2 * 1) ^ M := by norm_num
    _ ≤ a (2 * M) := hB

/-- **ES2, the two families.**  With the family of the plane between two members
(`a (i + i') ² ≤ a (2 i) a (2 i')`) and, when `n` is odd, the family of the plane through a
member (`a (i + i' + 1) ² ≤ a (2 i + 1) a (2 i' + 1)`), a sequence that is not negative and
starts at `1` has `a 1 ^ n ≤ a n`. -/
theorem pow_le_of_two_families (a : ℕ → ℝ) (n : ℕ) (ha : ∀ j, 0 ≤ a j) (h0 : a 0 = 1)
    (hS0 : ∀ i i' : ℕ, 2 * i ≤ n + 1 → 2 * i' ≤ n + 1 →
      a (i + i') ^ 2 ≤ a (2 * i) * a (2 * i'))
    (hSn : Odd n → ∀ i i' : ℕ, 2 * i + 1 ≤ n → 2 * i' + 1 ≤ n →
      a (i + i' + 1) ^ 2 ≤ a (2 * i + 1) * a (2 * i' + 1)) :
    a 1 ^ n ≤ a n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    rw [h0]
    simp
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨M, hM⟩ := he
    have h1 : a 1 ^ 2 ≤ a 2 := by
      have h := hS0 0 1 (by omega) (by omega)
      rw [Nat.zero_add, Nat.mul_zero, Nat.mul_one, h0, one_mul] at h
      exact h
    have hc : ∀ m, m + 1 < M → a (2 * (m + 1)) ^ 2 ≤ a (2 * m) * a (2 * (m + 2)) := by
      intro m hm
      have h := hS0 m (m + 2) (by omega) (by omega)
      have e : m + (m + 2) = 2 * (m + 1) := by ring
      rw [e] at h
      exact h
    have hA := pow_le_of_evenLogConvex a M ha h0 h1 hc
    have e : n = 2 * M := by omega
    rw [e]
    exact hA
  · refine pow_le_of_logConvex a n ha h0 fun j hj ↦ ?_
    rcases Nat.even_or_odd' j with ⟨m, hm | hm⟩
    · subst hm
      have h := hS0 m (m + 1) (by omega) (by omega)
      have e1 : m + (m + 1) = 2 * m + 1 := by ring
      have e3 : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [e1, e3] at h
      exact h
    · subst hm
      have h := hSn ho m (m + 1) (by omega) (by omega)
      have e1 : m + (m + 1) + 1 = 2 * m + 1 + 1 := by ring
      have e3 : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
      rw [e1, e3] at h
      exact h

/-! ## 2. The runs of a function of slabs and of slices -/

/-- The product of `g` over the `j` slabs from the time `0`. -/
def slabRun {G : Type*} {N : Fin 4 → ℕ} (g : (Link4D N → G) → ZMod (N 0) → ℝ) (j : ℕ)
    (U : Link4D N → G) : ℝ :=
  ∏ t ∈ Finset.range j, g U (t : ZMod (N 0))

/-- The product of `g` over the first `j` odd slices. -/
def oddRun {G : Type*} {N : Fin 4 → ℕ} (g : (Link4D N → G) → ZMod (N 0) → ℝ) (j : ℕ)
    (U : Link4D N → G) : ℝ :=
  ∏ k ∈ Finset.range j, g U ((2 * k + 1 : ℕ) : ZMod (N 0))

/-- The half run of the mirror plane at the time `2 h + 1`: the square root of the factor of
the slice on the plane, times the factors of the `i` odd slices below it. -/
def planeRun {G : Type*} {N : Fin 4 → ℕ} (g : (Link4D N → G) → ZMod (N 0) → ℝ) (h i : ℕ)
    (U : Link4D N → G) : ℝ :=
  Real.sqrt (g U ((2 * h + 1 : ℕ) : ZMod (N 0))) *
    ∏ k ∈ Finset.range i, g U ((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0))

/-- A run of slabs mirrored, times a run of slabs, is a run of slabs, after a shift. -/
theorem slabRun_refl_mul {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (U : Link4D N → G) :
    slabRun g i (reflLinkConfig0 (shift0Conf ((i : ℕ) : ℤ) U)) *
        slabRun g i' (shift0Conf ((i : ℕ) : ℤ) U) = slabRun g (i + i') U := by
  have h1 : slabRun g i (reflLinkConfig0 (shift0Conf ((i : ℕ) : ℤ) U)) =
      ∏ t ∈ Finset.range i, g U (t : ZMod (N 0)) := by
    unfold slabRun
    have hrew : ∀ t ∈ Finset.range i,
        g (reflLinkConfig0 (shift0Conf ((i : ℕ) : ℤ) U)) (t : ZMod (N 0)) =
          g U ((i - 1 - t : ℕ) : ZMod (N 0)) := by
      intro t ht
      have ht_lt : t < i := Finset.mem_range.mp ht
      rw [hg_refl, hg_shift, Int.cast_natCast]
      apply congrArg (g U)
      have hnat : (i - 1 - t) + t + 1 = i := by omega
      have hcast : ((i - 1 - t : ℕ) : ZMod (N 0)) + (t : ZMod (N 0)) + 1 =
          ((i : ℕ) : ZMod (N 0)) := by
        have hadd : (((i - 1 - t) + t + 1 : ℕ) : ZMod (N 0)) =
            ((i - 1 - t : ℕ) : ZMod (N 0)) + (t : ZMod (N 0)) + 1 := by
          simp only [Nat.cast_add, Nat.cast_one]
        rw [← hadd]
        exact congrArg (Nat.cast (R := ZMod (N 0))) hnat
      linear_combination -hcast
    rw [Finset.prod_congr rfl hrew]
    refine Finset.prod_bij (fun t _ ↦ i - 1 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨i - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _; rfl
  have h2 : slabRun g i' (shift0Conf ((i : ℕ) : ℤ) U) =
      ∏ t ∈ Finset.range i', g U ((i + t : ℕ) : ZMod (N 0)) := by
    unfold slabRun
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hg_shift, Int.cast_natCast]
    apply congrArg (g U)
    push_cast
    ring
  rw [h1, h2]
  unfold slabRun
  rw [Finset.prod_range_add (fun t ↦ g U (t : ZMod (N 0))) i i']

/-- A run of odd slices mirrored, times a run of odd slices, is a run of odd slices, after a
shift: the mirror plane at the time `0` lies between two odd slices. -/
theorem oddRun_refl_mul {G : Type*} [Group G] {N : Fin 4 → ℕ}
    (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (U : Link4D N → G) :
    oddRun g i (reflLinkConfig0 (shift0Conf ((2 * i : ℕ) : ℤ) U)) *
        oddRun g i' (shift0Conf ((2 * i : ℕ) : ℤ) U) = oddRun g (i + i') U := by
  have h1 : oddRun g i (reflLinkConfig0 (shift0Conf ((2 * i : ℕ) : ℤ) U)) =
      ∏ k ∈ Finset.range i, g U ((2 * k + 1 : ℕ) : ZMod (N 0)) := by
    unfold oddRun
    have hrew : ∀ k ∈ Finset.range i,
        g (reflLinkConfig0 (shift0Conf ((2 * i : ℕ) : ℤ) U))
            ((2 * k + 1 : ℕ) : ZMod (N 0)) =
          g U ((2 * (i - 1 - k) + 1 : ℕ) : ZMod (N 0)) := by
      intro k hk
      have hk_lt : k < i := Finset.mem_range.mp hk
      rw [hg_refl, hg_shift, Int.cast_natCast]
      apply congrArg (g U)
      have hnat : (2 * (i - 1 - k) + 1) + (2 * k + 1) = 2 * i := by omega
      have hcast : ((2 * (i - 1 - k) + 1 : ℕ) : ZMod (N 0)) +
          ((2 * k + 1 : ℕ) : ZMod (N 0)) = ((2 * i : ℕ) : ZMod (N 0)) := by
        rw [← Nat.cast_add]
        exact congrArg (Nat.cast (R := ZMod (N 0))) hnat
      linear_combination -hcast
    rw [Finset.prod_congr rfl hrew]
    refine Finset.prod_bij (fun k _ ↦ i - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨i - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have h2 : oddRun g i' (shift0Conf ((2 * i : ℕ) : ℤ) U) =
      ∏ k ∈ Finset.range i', g U ((2 * (i + k) + 1 : ℕ) : ZMod (N 0)) := by
    unfold oddRun
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hg_shift, Int.cast_natCast]
    apply congrArg (g U)
    push_cast
    ring
  rw [h1, h2]
  unfold oddRun
  rw [Finset.prod_range_add (fun k ↦ g U ((2 * k + 1 : ℕ) : ZMod (N 0))) i i']

/-- On a side `2 (2 h + 1)`: the half run of the mirror plane at the time `2 h + 1` mirrored,
times a half run, is a run of odd slices, after a shift.  The factor of the slice on the plane
is the product of its two square roots. -/
theorem planeRun_refl_mul {G : Type*} [Group G] {N : Fin 4 → ℕ} {h : ℕ}
    (hN0 : N 0 = 2 * (2 * h + 1))
    (g : (Link4D N → G) → ZMod (N 0) → ℝ) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (hi : i ≤ h) (hi' : i' ≤ h) (U : Link4D N → G) :
    planeRun g h i (reflLinkConfig0 (shift0Conf (-((2 * (h - i') : ℕ) : ℤ)) U)) *
        planeRun g h i' (shift0Conf (-((2 * (h - i') : ℕ) : ℤ)) U) =
      oddRun g (i' + 1 + i) U := by
  have hz : ((2 * (2 * h + 1) : ℕ) : ZMod (N 0)) = 0 := by
    rw [← hN0]
    exact ZMod.natCast_self (N 0)
  have hJ : ((-((2 * (h - i') : ℕ) : ℤ) : ℤ) : ZMod (N 0)) =
      -((2 * (h - i') : ℕ) : ZMod (N 0)) := by
    rw [Int.cast_neg, Int.cast_natCast]
  have p1 : -((2 * h + 1 : ℕ) : ZMod (N 0)) + -((2 * (h - i') : ℕ) : ZMod (N 0)) =
      ((2 * i' + 1 : ℕ) : ZMod (N 0)) := by
    have hnat : (2 * i' + 1) + (2 * h + 1) + 2 * (h - i') = 2 * (2 * h + 1) := by omega
    have hcast : ((2 * i' + 1 : ℕ) : ZMod (N 0)) + ((2 * h + 1 : ℕ) : ZMod (N 0)) +
        ((2 * (h - i') : ℕ) : ZMod (N 0)) = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_add, hnat]
      exact hz
    linear_combination -hcast
  have p2 : ∀ k, k < i →
      -((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0)) + -((2 * (h - i') : ℕ) : ZMod (N 0)) =
        ((2 * (i' + 1 + k) + 1 : ℕ) : ZMod (N 0)) := by
    intro k hk
    have hnat : (2 * (i' + 1 + k) + 1) + (2 * (h - 1 - k) + 1) + 2 * (h - i') =
        2 * (2 * h + 1) := by omega
    have hcast : ((2 * (i' + 1 + k) + 1 : ℕ) : ZMod (N 0)) +
        ((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0)) + ((2 * (h - i') : ℕ) : ZMod (N 0)) = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_add, hnat]
      exact hz
    linear_combination -hcast
  have p3 : ((2 * h + 1 : ℕ) : ZMod (N 0)) + -((2 * (h - i') : ℕ) : ZMod (N 0)) =
      ((2 * i' + 1 : ℕ) : ZMod (N 0)) := by
    have hnat : (2 * i' + 1) + 2 * (h - i') = 2 * h + 1 := by omega
    have hcast : ((2 * i' + 1 : ℕ) : ZMod (N 0)) + ((2 * (h - i') : ℕ) : ZMod (N 0)) =
        ((2 * h + 1 : ℕ) : ZMod (N 0)) := by
      rw [← Nat.cast_add, hnat]
    linear_combination -hcast
  have p4 : ∀ k, k < i' →
      ((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0)) + -((2 * (h - i') : ℕ) : ZMod (N 0)) =
        ((2 * (i' - 1 - k) + 1 : ℕ) : ZMod (N 0)) := by
    intro k hk
    have hnat : (2 * (i' - 1 - k) + 1) + 2 * (h - i') = 2 * (h - 1 - k) + 1 := by omega
    have hcast : ((2 * (i' - 1 - k) + 1 : ℕ) : ZMod (N 0)) +
        ((2 * (h - i') : ℕ) : ZMod (N 0)) = ((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0)) := by
      rw [← Nat.cast_add, hnat]
    linear_combination -hcast
  have hs1 : planeRun g h i (reflLinkConfig0 (shift0Conf (-((2 * (h - i') : ℕ) : ℤ)) U)) =
      Real.sqrt (g U ((2 * i' + 1 : ℕ) : ZMod (N 0))) *
        ∏ k ∈ Finset.range i, g U ((2 * (i' + 1 + k) + 1 : ℕ) : ZMod (N 0)) := by
    unfold planeRun
    rw [hg_refl, hg_shift, hJ, p1]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [hg_refl, hg_shift, hJ, p2 k (Finset.mem_range.mp hk)]
  have hs2 : planeRun g h i' (shift0Conf (-((2 * (h - i') : ℕ) : ℤ)) U) =
      Real.sqrt (g U ((2 * i' + 1 : ℕ) : ZMod (N 0))) *
        ∏ k ∈ Finset.range i', g U ((2 * (i' - 1 - k) + 1 : ℕ) : ZMod (N 0)) := by
    unfold planeRun
    rw [hg_shift, hJ, p3]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [hg_shift, hJ, p4 k (Finset.mem_range.mp hk)]
  have hsq : Real.sqrt (g U ((2 * i' + 1 : ℕ) : ZMod (N 0))) *
      Real.sqrt (g U ((2 * i' + 1 : ℕ) : ZMod (N 0))) = g U ((2 * i' + 1 : ℕ) : ZMod (N 0)) :=
    Real.mul_self_sqrt (hg_nn U _)
  have hrev : ∏ k ∈ Finset.range i', g U ((2 * (i' - 1 - k) + 1 : ℕ) : ZMod (N 0)) =
      ∏ k ∈ Finset.range i', g U ((2 * k + 1 : ℕ) : ZMod (N 0)) := by
    refine Finset.prod_bij (fun k _ ↦ i' - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨i' - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have hsplit : oddRun g (i' + 1 + i) U =
      (∏ k ∈ Finset.range i', g U ((2 * k + 1 : ℕ) : ZMod (N 0))) *
          g U ((2 * i' + 1 : ℕ) : ZMod (N 0)) *
        ∏ k ∈ Finset.range i, g U ((2 * (i' + 1 + k) + 1 : ℕ) : ZMod (N 0)) := by
    unfold oddRun
    rw [Finset.prod_range_add (fun k ↦ g U ((2 * k + 1 : ℕ) : ZMod (N 0))) (i' + 1) i,
      Finset.prod_range_succ]
  rw [hs1, hs2, hsplit, hrev]
  linear_combination
    ((∏ k ∈ Finset.range i, g U ((2 * (i' + 1 + k) + 1 : ℕ) : ZMod (N 0))) *
      (∏ k ∈ Finset.range i', g U ((2 * k + 1 : ℕ) : ZMod (N 0)))) * hsq

/-! ## 3. ES1: the Schwarz inequality of the site reflection for two functions -/

section Estimates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **ES1, THE SCHWARZ INEQUALITY OF THE SITE REFLECTION FOR TWO FUNCTIONS.**  For two
continuous functions that do not read the negative half, the square of the reflected pairing is
at most the product of the two reflected squares. -/
theorem site_refl_schwarz {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F H : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H)
    (hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      F U = F V)
    (hH_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      H U = H V) :
    (ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U)) ^ 2 ≤
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) *
        ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) :=
    ⟨_, rfl⟩
  rw [← hx, ← ha, ← hb]
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U)) :=
    hF.comp (continuous_reflLinkConfig0 G)
  have hHθ : Continuous (fun U : Link4D N → G ↦ H (reflLinkConfig0 U)) :=
    hH.comp (continuous_reflLinkConfig0 G)
  have hsymm : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * F U) = x := by
    rw [site_refl_form_symm hs_conj hs_inv β F H, hx]
  have hquad : ∀ r : ℝ, 0 ≤ b * (r * r) + 2 * x * r + a := by
    intro r
    have hcont : Continuous (fun U : Link4D N → G ↦ F U + r * H U) :=
      hF.add (continuous_const.mul hH)
    have hsupp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
        F U + r * H U = F V + r * H V := fun U V hUV ↦ by
      rw [hF_supp U V hUV, hH_supp U V hUV]
    have hrp := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hcont hsupp
    have c1 : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U) := hFθ.mul hF
    have c2 : Continuous (fun U : Link4D N → G ↦ r * (F (reflLinkConfig0 U) * H U)) :=
      continuous_const.mul (hFθ.mul hH)
    have c3 : Continuous (fun U : Link4D N → G ↦ r * (H (reflLinkConfig0 U) * F U)) :=
      continuous_const.mul (hHθ.mul hF)
    have c4 : Continuous (fun U : Link4D N → G ↦ r * r * (H (reflLinkConfig0 U) * H U)) :=
      continuous_const.mul (hHθ.mul hH)
    have c12 : Continuous (fun U : Link4D N → G ↦
        F (reflLinkConfig0 U) * F U + r * (F (reflLinkConfig0 U) * H U)) := c1.add c2
    have c123 : Continuous (fun U : Link4D N → G ↦
        (F (reflLinkConfig0 U) * F U + r * (F (reflLinkConfig0 U) * H U)) +
          r * (H (reflLinkConfig0 U) * F U)) := c12.add c3
    have hexp : (fun U : Link4D N → G ↦
        ((F (reflLinkConfig0 U) * F U + r * (F (reflLinkConfig0 U) * H U)) +
          r * (H (reflLinkConfig0 U) * F U)) + r * r * (H (reflLinkConfig0 U) * H U)) =
        fun U ↦ (F (reflLinkConfig0 U) + r * H (reflLinkConfig0 U)) * (F U + r * H U) := by
      funext U
      ring
    have hrp' : 0 ≤ ymExpect4D G s β N (fun U : Link4D N → G ↦
        ((F (reflLinkConfig0 U) * F U + r * (F (reflLinkConfig0 U) * H U)) +
          r * (H (reflLinkConfig0 U) * F U)) + r * r * (H (reflLinkConfig0 U) * H U)) := by
      rw [hexp]
      exact hrp
    rw [ymExpect4D_add G hs β N c123 c4, ymExpect4D_add G hs β N c12 c3,
      ymExpect4D_add G hs β N c1 c2,
      ymExpect4D_const_mul G s β N r (fun U ↦ F (reflLinkConfig0 U) * H U),
      ymExpect4D_const_mul G s β N r (fun U ↦ H (reflLinkConfig0 U) * F U),
      ymExpect4D_const_mul G s β N (r * r) (fun U ↦ H (reflLinkConfig0 U) * H U),
      hsymm, ← hx, ← ha, ← hb] at hrp'
    have hring : b * (r * r) + 2 * x * r + a = a + r * x + r * x + r * r * b := by ring
    rw [hring]
    exact hrp'
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

/-! ## 4. ES3: the slabs -/

/-- The Schwarz family of the runs of slabs. -/
theorem slab_schwarz {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t))
    (hg_supp : ∀ (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (hi : i ≤ n) (hi' : i' ≤ n) :
    (ymExpect4D G s β N (slabRun g (i + i'))) ^ 2 ≤
      ymExpect4D G s β N (slabRun g (2 * i)) * ymExpect4D G s β N (slabRun g (2 * i')) := by
  have hcont : ∀ j, Continuous (slabRun g j : (Link4D N → G) → ℝ) := fun j ↦ by
    have hc : Continuous (fun U : Link4D N → G ↦
        ∏ t ∈ Finset.range j, g U (t : ZMod (N 0))) :=
      continuous_finsetProd _ fun t _ ↦ hg_cont _
    exact hc
  have hsupp : ∀ j, j ≤ n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → slabRun g j U = slabRun g j V := by
    intro j hj U V hUV
    unfold slabRun
    exact Finset.prod_congr rfl fun t ht ↦
      hg_supp t (lt_of_lt_of_le (Finset.mem_range.mp ht) hj) U V hUV
  have hS := site_refl_schwarz hN0 hn hs hs_conj hs_inv β (hcont i) (hcont i')
    (hsupp i hi) (hsupp i' hi')
  have hid : ∀ a b : ℕ,
      ymExpect4D G s β N (fun U ↦ slabRun g a (reflLinkConfig0 U) * slabRun g b U) =
        ymExpect4D G s β N (slabRun g (a + b)) := by
    intro a b
    rw [← ymExpect4D_shift0Conf G s β N ((a : ℕ) : ℤ)
      (fun U ↦ slabRun g a (reflLinkConfig0 U) * slabRun g b U)]
    exact congrArg (ymExpect4D G s β N)
      (funext fun U ↦ slabRun_refl_mul g hg_refl hg_shift a b U)
  rw [hid i i', hid i i, hid i' i'] at hS
  rw [two_mul, two_mul]
  exact hS

/-- **ES3, first step (the slot of the first forgery).**  From the Schwarz family of the runs
of slabs, a hypothesis on `ymExpect4D`, to the estimate of the slabs. -/
theorem slab_chess_of_schwarz {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_nn : ∀ U t, 0 ≤ g U t)
    (hS : ∀ i i' : ℕ, i ≤ n → i' ≤ n →
      (ymExpect4D G s β N (slabRun g (i + i'))) ^ 2 ≤
        ymExpect4D G s β N (slabRun g (2 * i)) * ymExpect4D G s β N (slabRun g (2 * i'))) :
    (ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 * n) ≤
      ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g U t) := by
  have h0 : ymExpect4D G s β N (slabRun g 0) = 1 := by
    have h : (slabRun g 0 : (Link4D N → G) → ℝ) = fun _ ↦ (1 : ℝ) := by
      funext U
      unfold slabRun
      rw [Finset.range_zero, Finset.prod_empty]
    rw [h]
    exact ymExpect4D_const G hs β N 1
  have hnn : ∀ j, 0 ≤ ymExpect4D G s β N (slabRun g j) := fun j ↦
    ymExpect4D_nonneg G hs β N fun U ↦ by
      unfold slabRun
      exact Finset.prod_nonneg fun t _ ↦ hg_nn U _
  have h1 : ymExpect4D G s β N (slabRun g 1) ^ 2 ≤ ymExpect4D G s β N (slabRun g 2) := by
    have h := hS 0 1 (Nat.zero_le n) hn
    rw [Nat.zero_add, Nat.mul_zero, Nat.mul_one, h0, one_mul] at h
    exact h
  have hc : ∀ m, m + 1 < n →
      ymExpect4D G s β N (slabRun g (2 * (m + 1))) ^ 2 ≤
        ymExpect4D G s β N (slabRun g (2 * m)) *
          ymExpect4D G s β N (slabRun g (2 * (m + 2))) := by
    intro m hm
    have h := hS m (m + 2) (by omega) (by omega)
    have e : m + (m + 2) = 2 * (m + 1) := by ring
    rw [e] at h
    exact h
  have hA : ymExpect4D G s β N (slabRun g 1) ^ (2 * n) ≤
      ymExpect4D G s β N (slabRun g (2 * n)) :=
    pow_le_of_evenLogConvex (fun j ↦ ymExpect4D G s β N (slabRun g j)) n hnn h0 h1 hc
  have hone : (slabRun g 1 : (Link4D N → G) → ℝ) = fun U ↦ g U 0 := by
    funext U
    unfold slabRun
    rw [Finset.prod_range_one, Nat.cast_zero]
  have hfull : (slabRun g (2 * n) : (Link4D N → G) → ℝ) =
      fun U ↦ ∏ t : ZMod (N 0), g U t := by
    funext U
    unfold slabRun
    refine Finset.prod_bij (fun t _ ↦ (t : ZMod (N 0))) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_univ _
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      have hha : a < N 0 := hN0.symm ▸ ha
      have hhb : b < N 0 := hN0.symm ▸ hb
      have hv := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt hha, ZMod.val_natCast_of_lt hhb] at hv
    · intro z _
      exact ⟨z.val, Finset.mem_range.mpr (hN0 ▸ ZMod.val_lt z), ZMod.natCast_zmod_val z⟩
    · intro t _; rfl
  rw [hone, hfull] at hA
  exact hA

/-- **ES3, THE SLABS AT EVERY EVEN SIDE.**  On a torus whose axis `0` has the side `2 n`,
`n ≥ 1`: for a function of slabs that is continuous, not negative, covariant under the shifts
and under the site reflection, and that for `t < n` does not read the negative half,
`E[g(·, 0)] ^ (2 n) ≤ E[∏ over all slabs]`. -/
theorem ymExpect4D_even_slab_axis0 {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t)) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t < n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t - 1))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0)))) :
    (ymExpect4D G s β N (fun U ↦ g U 0)) ^ (2 * n) ≤
      ymExpect4D G s β N (fun U ↦ ∏ t : ZMod (N 0), g U t) :=
  slab_chess_of_schwarz hN0 hn hs β g hg_nn fun i i' hi hi' ↦
    slab_schwarz hN0 hn hs hs_conj hs_inv β g hg_cont hg_supp hg_refl hg_shift i i' hi hi'

/-! ## 5. ES4: the odd slices -/

/-- The Schwarz family of the runs of odd slices, for the mirror plane at the time `0`. -/
theorem slice_schwarz0 {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t))
    (hg_supp : ∀ (t : ℕ), t ≤ n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (hi : 2 * i ≤ n + 1) (hi' : 2 * i' ≤ n + 1) :
    (ymExpect4D G s β N (oddRun g (i + i'))) ^ 2 ≤
      ymExpect4D G s β N (oddRun g (2 * i)) * ymExpect4D G s β N (oddRun g (2 * i')) := by
  have hcont : ∀ j, Continuous (oddRun g j : (Link4D N → G) → ℝ) := fun j ↦ by
    have hc : Continuous (fun U : Link4D N → G ↦
        ∏ k ∈ Finset.range j, g U ((2 * k + 1 : ℕ) : ZMod (N 0))) :=
      continuous_finsetProd _ fun k _ ↦ hg_cont _
    exact hc
  have hsupp : ∀ j, 2 * j ≤ n + 1 → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → oddRun g j U = oddRun g j V := by
    intro j hj U V hUV
    unfold oddRun
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk_lt : k < j := Finset.mem_range.mp hk
    exact hg_supp (2 * k + 1) (by omega) U V hUV
  have hS := site_refl_schwarz hN0 hn hs hs_conj hs_inv β (hcont i) (hcont i')
    (hsupp i hi) (hsupp i' hi')
  have hid : ∀ a b : ℕ,
      ymExpect4D G s β N (fun U ↦ oddRun g a (reflLinkConfig0 U) * oddRun g b U) =
        ymExpect4D G s β N (oddRun g (a + b)) := by
    intro a b
    rw [← ymExpect4D_shift0Conf G s β N ((2 * a : ℕ) : ℤ)
      (fun U ↦ oddRun g a (reflLinkConfig0 U) * oddRun g b U)]
    exact congrArg (ymExpect4D G s β N)
      (funext fun U ↦ oddRun_refl_mul g hg_refl hg_shift a b U)
  rw [hid i i', hid i i, hid i' i'] at hS
  rw [two_mul, two_mul]
  exact hS

/-- The Schwarz family of the runs of odd slices on a side `2 (2 h + 1)`, for the mirror plane
at the time `2 h + 1`, which is an odd slice: runs of odd length. -/
theorem plane_schwarz {h : ℕ} (hN0 : N 0 = 2 * (2 * h + 1)) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t)) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t ≤ 2 * h + 1 → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink (2 * h + 1) e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0))))
    (i i' : ℕ) (hi : i ≤ h) (hi' : i' ≤ h) :
    (ymExpect4D G s β N (oddRun g (i + i' + 1))) ^ 2 ≤
      ymExpect4D G s β N (oddRun g (2 * i + 1)) *
        ymExpect4D G s β N (oddRun g (2 * i' + 1)) := by
  have hcont : ∀ j, Continuous (planeRun g h j : (Link4D N → G) → ℝ) := fun j ↦ by
    have hc : Continuous (fun U : Link4D N → G ↦
        Real.sqrt (g U ((2 * h + 1 : ℕ) : ZMod (N 0))) *
          ∏ k ∈ Finset.range j, g U ((2 * (h - 1 - k) + 1 : ℕ) : ZMod (N 0))) :=
      (Real.continuous_sqrt.comp (hg_cont _)).mul
        (continuous_finsetProd _ fun k _ ↦ hg_cont _)
    exact hc
  have hsupp : ∀ j, ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink (2 * h + 1) e → U e = V e) →
      planeRun g h j U = planeRun g h j V := by
    intro j U V hUV
    unfold planeRun
    rw [hg_supp (2 * h + 1) le_rfl U V hUV]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact hg_supp (2 * (h - 1 - k) + 1) (by omega) U V hUV
  have hpos : 0 < 2 * h + 1 := by omega
  have hS := site_refl_schwarz hN0 hpos hs hs_conj hs_inv β (hcont i) (hcont i')
    (hsupp i) (hsupp i')
  have hid : ∀ a b : ℕ, a ≤ h → b ≤ h →
      ymExpect4D G s β N (fun U ↦ planeRun g h a (reflLinkConfig0 U) * planeRun g h b U) =
        ymExpect4D G s β N (oddRun g (b + 1 + a)) := by
    intro a b hab hbb
    rw [← ymExpect4D_shift0Conf G s β N (-((2 * (h - b) : ℕ) : ℤ))
      (fun U ↦ planeRun g h a (reflLinkConfig0 U) * planeRun g h b U)]
    exact congrArg (ymExpect4D G s β N)
      (funext fun U ↦ planeRun_refl_mul hN0 g hg_nn hg_refl hg_shift a b hab hbb U)
  rw [hid i i' hi hi', hid i i hi hi, hid i' i' hi' hi'] at hS
  have e1 : i' + 1 + i = i + i' + 1 := by omega
  have e2 : i + 1 + i = 2 * i + 1 := by omega
  have e3 : i' + 1 + i' = 2 * i' + 1 := by omega
  rw [e1, e2, e3] at hS
  exact hS

/-- **ES4, first step.**  From the two Schwarz families of the runs of odd slices, hypotheses
on `ymExpect4D` (the second asked only when `n` is odd), to the estimate of the odd slices. -/
theorem slice_chess_of_schwarz {n : ℕ} {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (g : (Link4D N → G) → ZMod (N 0) → ℝ) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hS0 : ∀ i i' : ℕ, 2 * i ≤ n + 1 → 2 * i' ≤ n + 1 →
      (ymExpect4D G s β N (oddRun g (i + i'))) ^ 2 ≤
        ymExpect4D G s β N (oddRun g (2 * i)) * ymExpect4D G s β N (oddRun g (2 * i')))
    (hSn : Odd n → ∀ i i' : ℕ, 2 * i + 1 ≤ n → 2 * i' + 1 ≤ n →
      (ymExpect4D G s β N (oddRun g (i + i' + 1))) ^ 2 ≤
        ymExpect4D G s β N (oddRun g (2 * i + 1)) *
          ymExpect4D G s β N (oddRun g (2 * i' + 1))) :
    (ymExpect4D G s β N (fun U ↦ g U 1)) ^ n ≤
      ymExpect4D G s β N (fun U ↦
        ∏ j ∈ Finset.range n, g U ((2 * j + 1 : ℕ) : ZMod (N 0))) := by
  have h0 : ymExpect4D G s β N (oddRun g 0) = 1 := by
    have h : (oddRun g 0 : (Link4D N → G) → ℝ) = fun _ ↦ (1 : ℝ) := by
      funext U
      unfold oddRun
      rw [Finset.range_zero, Finset.prod_empty]
    rw [h]
    exact ymExpect4D_const G hs β N 1
  have hnn : ∀ j, 0 ≤ ymExpect4D G s β N (oddRun g j) := fun j ↦
    ymExpect4D_nonneg G hs β N fun U ↦ by
      unfold oddRun
      exact Finset.prod_nonneg fun k _ ↦ hg_nn U _
  have hC : ymExpect4D G s β N (oddRun g 1) ^ n ≤ ymExpect4D G s β N (oddRun g n) :=
    pow_le_of_two_families (fun j ↦ ymExpect4D G s β N (oddRun g j)) n hnn h0 hS0 hSn
  have hone : (oddRun g 1 : (Link4D N → G) → ℝ) = fun U ↦ g U 1 := by
    funext U
    unfold oddRun
    rw [Finset.prod_range_one]
    norm_num
  rw [hone] at hC
  exact hC

/-- **ES4, THE ODD SLICES AT EVERY EVEN SIDE.**  On a torus whose axis `0` has the side `2 n`,
`n ≥ 1`, `n` even or odd: for a function of slices that is continuous, not negative, covariant
under the shifts and under the site reflection, and that for `t ≤ n` does not read the negative
half, `E[g(·, 1)] ^ n ≤ E[∏ over the n odd slices]`. -/
theorem ymExpect4D_even_odd_slice_axis0 {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (g : (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ t, Continuous (fun U ↦ g U t)) (hg_nn : ∀ U t, 0 ≤ g U t)
    (hg_supp : ∀ (t : ℕ), t ≤ n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g U (t : ZMod (N 0)) = g V (t : ZMod (N 0)))
    (hg_refl : ∀ U t, g (reflLinkConfig0 U) t = g U (-t))
    (hg_shift : ∀ U (j : ℤ) t, g (shift0Conf j U) t = g U (t + (j : ZMod (N 0)))) :
    (ymExpect4D G s β N (fun U ↦ g U 1)) ^ n ≤
      ymExpect4D G s β N (fun U ↦
        ∏ j ∈ Finset.range n, g U ((2 * j + 1 : ℕ) : ZMod (N 0))) := by
  refine slice_chess_of_schwarz hs β g hg_nn
    (fun i i' hi hi' ↦ slice_schwarz0 hN0 hn hs hs_conj hs_inv β g hg_cont hg_supp hg_refl
      hg_shift i i' hi hi') ?_
  intro hodd i i' hi hi'
  obtain ⟨h, rfl⟩ := hodd
  exact plane_schwarz hN0 hs hs_conj hs_inv β g hg_cont hg_nn hg_supp hg_refl hg_shift i i'
    (by omega) (by omega)

end Estimates

end

end Aperanton.EvenSideChessboard4D

#print axioms Aperanton.EvenSideChessboard4D.site_refl_schwarz
#print axioms Aperanton.EvenSideChessboard4D.pow_le_of_two_families
#print axioms Aperanton.EvenSideChessboard4D.slab_chess_of_schwarz
#print axioms Aperanton.EvenSideChessboard4D.ymExpect4D_even_slab_axis0
#print axioms Aperanton.EvenSideChessboard4D.slice_chess_of_schwarz
#print axioms Aperanton.EvenSideChessboard4D.ymExpect4D_even_odd_slice_axis0
