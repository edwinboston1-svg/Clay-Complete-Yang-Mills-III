/-
  Aperanton.FlatTestsOfTheOutsideStatementAreLimitsOfTestsCarriedByDistinctPoints4D
  A flat test of the outside statement of the continuum limit (smooth, every seminorm finite,
  every partial derivative zero at the configurations with two equal points) is, in every
  seminorm of that statement, a limit of tests carried by compact sets of configurations of
  distinct points.
-/
import Aperanton.IteratedLineDerivativesAlongListsAndTheirProductBound4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Flat tests are limits of tests carried by distinct points

## What it proves
* `FC1` (`DB_of_flat`, `DB_zero_of_flat`): the coordinate derivatives of a flat test of order at
  most `K`, weighted by any power of the weight of the seminorms, are bounded, and they vanish at
  the configurations with two equal points.
* `FC2` (`vanishing_order`): FOR a flat test `F`, every `N` and every `K`: the weighted coordinate
  derivatives of `F` of order at most `K` at `x` are at most `C ‖x i - x j‖ ^ N` whenever
  `i ≠ j` and `‖x i - x j‖ ≤ 1` (the mean value inequality along the segment that moves the
  point `i` onto the point `j`, by induction on `N`).
* `FC3` (`cut`, `rho`, their smoothness, values and derivative bounds): the product over the
  pairs of points of `1 -` a bump of the scaled difference of the two points, and a bump of the
  scaled configuration.
* `FC4` (`exists_carriedInj_near_of_flat`): FOR a flat test `F`, every order `k` and every
  `η > 0`: some test `G` carried by a compact set of configurations of distinct points has
  `WilsonOS.seminorm k (F - G) ≤ η`.

## Its use
With root 1279 a flat test is a limit of finite combinations of tensors of separated families,
so a family with the linearity and growth clauses of the outside statement is fixed on every flat
test by its values on those tensors.

## From which hypotheses
The ones each statement names. No object of the lattice theory enters.
-/

namespace Aperanton.OutsideCutoff

open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth
open Aperanton.OutsideDerivatives Aperanton.OutsideDense Aperanton.OutsideIterated

noncomputable section

variable {n : ℕ}

/-! ## Part 1. The weight, and the bounds of a flat test -/

/-- The weight of the seminorms of the outside statement. -/
def wt (x : WilsonOS.Config n) : ℝ := 1 + ∑ i, ∑ μ, x i μ ^ 2

theorem one_le_wt (x : WilsonOS.Config n) : 1 ≤ wt x :=
  le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem wt_pos (x : WilsonOS.Config n) : 0 < wt x := lt_of_lt_of_le one_pos (one_le_wt x)

/-- **`FC1`.** The weighted coordinate derivatives of a flat test are bounded. -/
theorem DB_of_flat {F : WilsonOS.Test n} (hF : WilsonOS.Flat F) (m K : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ x : WilsonOS.Config n, DB K F x (Q / wt x ^ ((m : ℝ) / 2)) := by
  have hM1 : 1 ≤ max (max m K) 1 := le_max_right _ _
  have hfin : WilsonOS.seminorm (max (max m K) 1) F ≠ ⊤ := (hF.2.1 _ hM1).ne
  refine ⟨(WilsonOS.seminorm (max (max m K) 1) F).toReal, ENNReal.toReal_nonneg,
    fun x l hl => ?_⟩
  obtain ⟨α, hα, hαeq⟩ := exists_index_of_list l
  rw [hαeq F hF.1]
  have hαM : (∑ i, ∑ μ, α i μ) ≤ max (max m K) 1 := by
    rw [hα]
    exact hl.trans ((le_max_right m K).trans (le_max_left _ _))
  have h1 : wt x ^ (((max (max m K) 1 : ℕ) : ℝ) / 2) * ‖WilsonOS.partialDeriv α F x‖ ≤
      (WilsonOS.seminorm (max (max m K) 1) F).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_seminorm _ F x α hαM)
  have hexp : (m : ℝ) / 2 ≤ ((max (max m K) 1 : ℕ) : ℝ) / 2 :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast (le_max_left m K).trans (le_max_left (max m K) 1)) (by norm_num)
  have hwm : wt x ^ ((m : ℝ) / 2) ≤ wt x ^ (((max (max m K) 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_wt x) hexp
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (wt_pos x) _)]
  calc ‖WilsonOS.partialDeriv α F x‖ * wt x ^ ((m : ℝ) / 2)
      ≤ ‖WilsonOS.partialDeriv α F x‖ * wt x ^ (((max (max m K) 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hwm (norm_nonneg _)
    _ = wt x ^ (((max (max m K) 1 : ℕ) : ℝ) / 2) * ‖WilsonOS.partialDeriv α F x‖ := mul_comm _ _
    _ ≤ _ := h1

/-- **`FC1`.** The coordinate derivatives of a flat test vanish where two points are equal. -/
theorem DB_zero_of_flat {F : WilsonOS.Test n} (hF : WilsonOS.Flat F) (K : ℕ)
    {x : WilsonOS.Config n} (hx : ¬ Function.Injective x) : DB K F x 0 := by
  intro l _
  obtain ⟨α, -, hαeq⟩ := exists_index_of_list l
  rw [hαeq F hF.1, hF.2.2 x hx α, norm_zero]

/-! ## Part 2. The order of vanishing at the collisions -/

/-- The configuration with the point `i` moved onto the point `j`. -/
def collapse (x : WilsonOS.Config n) (i j : Fin n) : WilsonOS.Config n :=
  Function.update x i (x j)

/-- The configuration with the vector `d` at the point `i` and zero at the other points. -/
def slot (i : Fin n) (d : Point) : WilsonOS.Config n := Pi.single i d

theorem slot_apply_self (i : Fin n) (d : Point) : slot i d i = d := by
  simp [slot]

theorem slot_apply_of_ne (i : Fin n) (d : Point) {a : Fin n} (ha : a ≠ i) : slot i d a = 0 := by
  simp [slot, ha]

theorem seg_apply_self (x : WilsonOS.Config n) (i j : Fin n) (t : ℝ) :
    (collapse x i j + t • slot i (x i - x j)) i = x j + t • (x i - x j) := by
  rw [Pi.add_apply, Pi.smul_apply, slot_apply_self]
  simp [collapse]

theorem seg_apply_of_ne (x : WilsonOS.Config n) (i j : Fin n) (t : ℝ) {a : Fin n}
    (ha : a ≠ i) : (collapse x i j + t • slot i (x i - x j)) a = x a := by
  rw [Pi.add_apply, Pi.smul_apply, slot_apply_of_ne i _ ha, smul_zero, add_zero]
  simp [collapse, ha]

theorem collapse_add (x : WilsonOS.Config n) (i j : Fin n) :
    collapse x i j + slot i (x i - x j) = x := by
  funext a
  by_cases ha : a = i
  · have h := seg_apply_self x i j 1
    simp only [one_smul] at h
    rw [ha, h]
    abel
  · have h := seg_apply_of_ne x i j 1 ha
    simp only [one_smul] at h
    exact h

theorem collapse_not_injective (x : WilsonOS.Config n) {i j : Fin n} (hij : i ≠ j) :
    ¬ Function.Injective (collapse x i j) := by
  intro hinj
  apply hij
  apply hinj
  simp [collapse, hij.symm]

theorem slot_eq_sum (i : Fin n) (d : Point) :
    slot i d = ∑ μ : Fin 4, d μ • ev (i, μ) := by
  funext a
  funext ν
  simp only [slot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev]
  by_cases ha : a = i
  · subst ha
    simp [Pi.single_apply]
  · simp [ha]

theorem wt_le_of_slot (x y : WilsonOS.Config n) (i : Fin n) (h0 : ∀ a, a ≠ i → x a = y a)
    (h1 : ‖x i - y i‖ ≤ 1) : wt x ≤ 10 * wt y := by
  have hW := weight_le x (x - y)
  have hxy : x - (x - y) = y := sub_sub_cancel x y
  rw [hxy] at hW
  have hsum : ∑ a, ∑ μ, (x - y) a μ ^ 2 ≤ 4 := by
    rw [Finset.sum_eq_single i]
    · calc ∑ μ, (x - y) i μ ^ 2 ≤ ∑ _μ : Fin 4, (1 : ℝ) := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have h2 : |(x - y) i μ| ≤ 1 := by
              have h3 := norm_le_pi_norm (x i - y i) μ
              rw [Real.norm_eq_abs] at h3
              exact h3.trans h1
            calc (x - y) i μ ^ 2 = |(x - y) i μ| ^ 2 := (sq_abs _).symm
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
              _ = 1 := one_pow 2
        _ = 4 := by simp
    · intro a _ ha
      have hz : (x - y) a = 0 := by rw [Pi.sub_apply, h0 a ha, sub_self]
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hy0 : 0 ≤ wt y := (wt_pos y).le
  have h2 : 2 * (1 + ∑ a, ∑ μ, (x - y) a μ ^ 2) * wt y ≤ 10 * wt y := by
    refine mul_le_mul_of_nonneg_right ?_ hy0
    linarith
  exact hW.trans h2

theorem rpow_wt_le {x y : WilsonOS.Config n} (h : wt x ≤ 10 * wt y) (m : ℕ) :
    wt x ^ ((m : ℝ) / 2) ≤ (10 : ℝ) ^ ((m : ℝ) / 2) * wt y ^ ((m : ℝ) / 2) := by
  rw [← Real.mul_rpow (by norm_num) (wt_pos y).le]
  exact Real.rpow_le_rpow (wt_pos x).le h (by positivity)

/-- **`FC2`.** The weighted coordinate derivatives of a flat test vanish to every order at the
collisions. -/
theorem vanishing_order {F : WilsonOS.Test n} (hF : WilsonOS.Flat F) (m : ℕ) :
    ∀ N K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : WilsonOS.Config n) (i j : Fin n), i ≠ j →
      ‖x i - x j‖ ≤ 1 → DB K F x (C * ‖x i - x j‖ ^ N / wt x ^ ((m : ℝ) / 2)) := by
  intro N
  induction N with
  | zero =>
    intro K
    obtain ⟨Q, hQ, hQb⟩ := DB_of_flat hF m K
    refine ⟨Q, hQ, fun x i j _ _ => ?_⟩
    rw [pow_zero, mul_one]
    exact hQb x
  | succ N ih =>
    intro K
    obtain ⟨C', hC', hb⟩ := ih (K + 1)
    refine ⟨4 * (10 : ℝ) ^ ((m : ℝ) / 2) * C', by positivity, fun x i j hij hdist l hl => ?_⟩
    have hg : ContDiff ℝ ∞ (itD (l.map ev) F) := contDiff_itD _ hF.1
    have hg0 : itD (l.map ev) F (collapse x i j) = 0 :=
      norm_le_zero_iff.mp (DB_zero_of_flat hF K (collapse_not_injective x hij) l hl)
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun t : ℝ => itD (l.map ev) F (collapse x i j + t • slot i (x i - x j)))
        (fderiv ℝ (itD (l.map ev) F) (collapse x i j + t • slot i (x i - x j))
          (slot i (x i - x j))) t := by
      intro t
      have hg' := ((hg.differentiable (by simp))
        (collapse x i j + t • slot i (x i - x j))).hasFDerivAt
      have hy : HasDerivAt (fun t : ℝ => collapse x i j + t • slot i (x i - x j))
          (slot i (x i - x j)) t := by
        simpa using ((hasDerivAt_id t).smul_const (slot i (x i - x j))).const_add
          (collapse x i j)
      exact hg'.comp_hasDerivAt t hy
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖fderiv ℝ (itD (l.map ev) F) (collapse x i j + t • slot i (x i - x j))
          (slot i (x i - x j))‖ ≤
        4 * (10 : ℝ) ^ ((m : ℝ) / 2) * C' * ‖x i - x j‖ ^ (N + 1) / wt x ^ ((m : ℝ) / 2) := by
      intro t ht
      have hyij : (collapse x i j + t • slot i (x i - x j)) i -
          (collapse x i j + t • slot i (x i - x j)) j = t • (x i - x j) := by
        rw [seg_apply_self, seg_apply_of_ne x i j t (Ne.symm hij)]
        abel
      have hyd : ‖(collapse x i j + t • slot i (x i - x j)) i -
          (collapse x i j + t • slot i (x i - x j)) j‖ ≤ ‖x i - x j‖ := by
        rw [hyij, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
      have hwt : wt x ≤ 10 * wt (collapse x i j + t • slot i (x i - x j)) := by
        refine wt_le_of_slot x _ i (fun a ha => (seg_apply_of_ne x i j t ha).symm) ?_
        have h1 : x i - (collapse x i j + t • slot i (x i - x j)) i =
            (1 - t) • (x i - x j) := by
          rw [seg_apply_self, sub_smul, one_smul]
          abel
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hdist
      have hrp := rpow_wt_le hwt m
      have hpy : 0 < wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2) :=
        Real.rpow_pos_of_pos (wt_pos _) _
      have hpx : 0 < wt x ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos (wt_pos x) _
      have hterm : ∀ μ : Fin 4,
          ‖lineDeriv ℝ (itD (l.map ev) F)
            (collapse x i j + t • slot i (x i - x j)) (ev (i, μ))‖ ≤
          C' * ‖x i - x j‖ ^ N /
            wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2) := by
        intro μ
        have h := hb (collapse x i j + t • slot i (x i - x j)) i j hij (hyd.trans hdist)
          ((i, μ) :: l) (by simpa using hl)
        have h2 : itD (((i, μ) :: l).map ev) F
            (collapse x i j + t • slot i (x i - x j)) =
            lineDeriv ℝ (itD (l.map ev) F)
              (collapse x i j + t • slot i (x i - x j)) (ev (i, μ)) := rfl
        rw [h2] at h
        refine h.trans ?_
        refine div_le_div_of_nonneg_right ?_ hpy.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyd N) hC'
      have hsum : fderiv ℝ (itD (l.map ev) F)
          (collapse x i j + t • slot i (x i - x j)) (slot i (x i - x j)) =
          ∑ μ : Fin 4, (x i - x j) μ • lineDeriv ℝ (itD (l.map ev) F)
            (collapse x i j + t • slot i (x i - x j)) (ev (i, μ)) := by
        rw [slot_eq_sum i (x i - x j), map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_smul, ((hg.differentiable (by simp)) _).lineDeriv_eq_fderiv]
      rw [hsum]
      have hstep : ‖∑ μ : Fin 4, (x i - x j) μ • lineDeriv ℝ (itD (l.map ev) F)
          (collapse x i j + t • slot i (x i - x j)) (ev (i, μ))‖ ≤
          4 * (‖x i - x j‖ * (C' * ‖x i - x j‖ ^ N /
            wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2))) := by
        refine (norm_sum_le _ _).trans ?_
        have hconst : ∑ _μ : Fin 4, ‖x i - x j‖ * (C' * ‖x i - x j‖ ^ N /
            wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2)) =
            4 * (‖x i - x j‖ * (C' * ‖x i - x j‖ ^ N /
              wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2))) := by
          simp
        rw [← hconst]
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [norm_smul]
        exact mul_le_mul (norm_le_pi_norm (x i - x j) μ) (hterm μ) (norm_nonneg _)
          (norm_nonneg _)
      refine hstep.trans ?_
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hpy hpx]
      have hcoef : 0 ≤ 4 * C' * ‖x i - x j‖ ^ (N + 1) := by positivity
      calc 4 * (‖x i - x j‖ * (C' * ‖x i - x j‖ ^ N)) * wt x ^ ((m : ℝ) / 2)
          = 4 * C' * ‖x i - x j‖ ^ (N + 1) * wt x ^ ((m : ℝ) / 2) := by ring
        _ ≤ 4 * C' * ‖x i - x j‖ ^ (N + 1) * ((10 : ℝ) ^ ((m : ℝ) / 2) *
            wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hrp hcoef
        _ = 4 * (10 : ℝ) ^ ((m : ℝ) / 2) * C' * ‖x i - x j‖ ^ (N + 1) *
            wt (collapse x i j + t • slot i (x i - x j)) ^ ((m : ℝ) / 2) := by ring
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t : ℝ => itD (l.map ev) F (collapse x i j + t • slot i (x i - x j)))
      (fun t _ => (hderiv t).hasDerivWithinAt) hbound
    simp only [one_smul, zero_smul, add_zero] at hmv
    rw [collapse_add, hg0, sub_zero] at hmv
    exact hmv

/-! ## Part 3. The cutoffs -/

/-- One bump at the origin of four-space: `1` on the ball of radius `1`, `0` outside the ball of
radius `2`. -/
def bump4 : ContDiffBump (0 : Point) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump of four-space with complex values. -/
def bump4c (z : Point) : ℂ := ((bump4 z : ℝ) : ℂ)

theorem contDiff_bump4c : ContDiff ℝ ∞ bump4c :=
  Complex.ofRealCLM.contDiff.comp bump4.contDiff

theorem hasCompactSupport_bump4c : HasCompactSupport bump4c :=
  hasCompactSupport_of_zero bump4.hasCompactSupport fun z hz => by
    unfold bump4c
    rw [hz, Complex.ofReal_zero]

theorem bump4c_eq_one {z : Point} (hz : ‖z‖ ≤ 1) : bump4c z = 1 := by
  unfold bump4c
  rw [bump4.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), Complex.ofReal_one]

theorem bump4c_eq_zero {z : Point} (hz : 2 ≤ ‖z‖) : bump4c z = 0 := by
  unfold bump4c
  rw [bump4.zero_of_le_dist (by rwa [dist_zero_right]), Complex.ofReal_zero]

/-- One bump at the origin of the configurations. -/
def bumpN (n : ℕ) : ContDiffBump (0 : WilsonOS.Config n) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump of the configurations with complex values. -/
def bumpNc (z : WilsonOS.Config n) : ℂ := ((bumpN n z : ℝ) : ℂ)

theorem contDiff_bumpNc : ContDiff ℝ ∞ (bumpNc (n := n)) :=
  Complex.ofRealCLM.contDiff.comp (bumpN n).contDiff

theorem hasCompactSupport_bumpNc : HasCompactSupport (bumpNc (n := n)) :=
  hasCompactSupport_of_zero (bumpN n).hasCompactSupport fun z hz => by
    unfold bumpNc
    rw [hz, Complex.ofReal_zero]

theorem bumpNc_eq_one {z : WilsonOS.Config n} (hz : ‖z‖ ≤ 1) : bumpNc z = 1 := by
  unfold bumpNc
  rw [(bumpN n).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz), Complex.ofReal_one]

theorem bumpNc_eq_zero {z : WilsonOS.Config n} (hz : 2 ≤ ‖z‖) : bumpNc z = 0 := by
  unfold bumpNc
  rw [(bumpN n).zero_of_le_dist (by rwa [dist_zero_right]), Complex.ofReal_zero]

theorem abs_prod_map_le {ι : Type*} (s : ι → ℝ) {σ : ℝ} (hσ : ∀ c, |s c| ≤ σ) (l : List ι) :
    |(l.map s).prod| ≤ σ ^ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ,
      mul_comm (σ ^ l.length)]
    exact mul_le_mul (hσ c) ih (abs_nonneg _) ((abs_nonneg _).trans (hσ c))

/-- The coordinate derivatives of a function of a linear image of the configuration, when the
coordinate directions go to multiples of fixed vectors. -/
theorem DB_comp_scaled {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : WilsonOS.Config n →L[ℝ] W) (s : Fin n × Fin 4 → ℝ) (b : Fin n × Fin 4 → W)
    (hA : ∀ c, A (ev c) = s c • b c) {h : W → ℂ} (hh : ContDiff ℝ ∞ h) {σ B : ℝ}
    (hσ : ∀ c, |s c| ≤ σ) (hσ1 : 1 ≤ σ) (k : ℕ)
    (hB : ∀ l : List (Fin n × Fin 4), l.length ≤ k → ∀ z, ‖itD (l.map b) h z‖ ≤ B)
    (x : WilsonOS.Config n) : DB k (fun y => h (A y)) x (σ ^ k * B) := by
  intro l hl
  rw [itD_comp_scaled A ev s b hA hh l]
  change ‖(((l.map s).prod : ℝ) : ℂ) * itD (l.map b) h (A x)‖ ≤ σ ^ k * B
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_prod_map_le s hσ l
  have h2 : σ ^ l.length ≤ σ ^ k := pow_le_pow_right₀ hσ1 hl
  exact mul_le_mul (h1.trans h2) (hB l hl (A x)) (norm_nonneg _) (by positivity)

/-- The scaled difference of two points of a configuration. -/
def pairMap (i j : Fin n) (ε : ℝ) : WilsonOS.Config n →L[ℝ] Point :=
  ε⁻¹ • ((ContinuousLinearMap.proj i : WilsonOS.Config n →L[ℝ] Point) -
    ContinuousLinearMap.proj j)

theorem pairMap_apply (i j : Fin n) (ε : ℝ) (x : WilsonOS.Config n) :
    pairMap i j ε x = ε⁻¹ • (x i - x j) := rfl

theorem pairMap_ev (i j : Fin n) (ε : ℝ) (c : Fin n × Fin 4) :
    pairMap i j ε (ev c) =
      (ε⁻¹ * ((if i = c.1 then 1 else 0) - (if j = c.1 then 1 else 0))) •
        (Pi.single c.2 1 : Point) := by
  rw [pairMap_apply]
  unfold ev
  by_cases hi : i = c.1 <;> by_cases hj : j = c.1 <;>
    simp [hi, hj]

/-- The bump of the scaled difference of the points `i` and `j`. -/
def kf (i j : Fin n) (ε : ℝ) : WilsonOS.Test n := fun x => bump4c (pairMap i j ε x)

theorem contDiff_kf (i j : Fin n) (ε : ℝ) : ContDiff ℝ ∞ (kf i j ε) :=
  contDiff_bump4c.comp (pairMap i j ε).contDiff

/-- The pairs of distinct labels. -/
def Pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2

/-- The cutoff near the collisions: the product over the pairs of distinct points of `1 -` the
bump of their scaled difference. -/
def cut (ε : ℝ) : WilsonOS.Test n :=
  fun x => ∏ p ∈ Pairs n, (1 - kf p.1 p.2 ε x)

theorem contDiff_cut (ε : ℝ) : ContDiff ℝ ∞ (cut (n := n) ε) :=
  contDiff_prod fun p _ => contDiff_const.sub (contDiff_kf p.1 p.2 ε)

theorem cut_eq_zero {ε : ℝ} (hε : 0 < ε) {x : WilsonOS.Config n} {i j : Fin n} (hij : i ≠ j)
    (h : ‖x i - x j‖ ≤ ε) : cut ε x = 0 := by
  refine Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩) ?_
  change 1 - bump4c (pairMap i j ε x) = 0
  rw [bump4c_eq_one, sub_self]
  rw [pairMap_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
  rw [inv_mul_le_iff₀ hε, mul_one]
  exact h

theorem cut_eq_one {ε : ℝ} (hε : 0 < ε) {x : WilsonOS.Config n}
    (h : ∀ i j : Fin n, i ≠ j → 2 * ε ≤ ‖x i - x j‖) : cut ε x = 1 := by
  refine Finset.prod_eq_one fun p hp => ?_
  change 1 - bump4c (pairMap p.1 p.2 ε x) = 1
  rw [bump4c_eq_zero, sub_zero]
  rw [pairMap_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
  rw [le_inv_mul_iff₀ hε, mul_comm]
  exact h p.1 p.2 (Finset.mem_filter.mp hp).2

/-- The bound of the coordinate derivatives of a finite product. -/
theorem DB_prod {ι : Type*} (s : Finset ι) (f : ι → WilsonOS.Test n)
    (hf : ∀ p ∈ s, ContDiff ℝ ∞ (f p)) {k : ℕ} {x : WilsonOS.Config n} {B : ℝ}
    (hB : ∀ p ∈ s, DB k (f p) x B) :
    DB k (fun y => ∏ p ∈ s, f p y) x ((2 ^ k * B) ^ s.card) := by
  classical
  revert hf hB
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    have h := DB.const k (1 : ℂ) x
    rw [norm_one] at h
    simpa using h
  · intro a s ha ih hf hB
    have hfa := hf a (Finset.mem_insert_self a s)
    have hBa := hB a (Finset.mem_insert_self a s)
    have ih' := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      (fun p hp => hB p (Finset.mem_insert_of_mem hp))
    have hsm : ContDiff ℝ ∞ fun y => ∏ p ∈ s, f p y :=
      contDiff_prod fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hmul := DB.mul hfa hsm hBa ih'
    have hfun : (fun y => ∏ p ∈ insert a s, f p y) = f a * fun y => ∏ p ∈ s, f p y := by
      funext y
      rw [Finset.prod_insert ha]
      rfl
    rw [hfun, Finset.card_insert_of_notMem ha, pow_succ]
    refine hmul.mono (le_of_eq ?_)
    ring

/-- **`FC3`.** The bound of the coordinate derivatives of the cutoff near the collisions. -/
theorem exists_DB_cut (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ x : WilsonOS.Config n, DB k (cut ε) x (D * (ε⁻¹) ^ (k * (Pairs n).card)) := by
  obtain ⟨Bκ, hBκ, hbκ⟩ := exists_bound_itD (fun c : Fin n × Fin 4 => (Pi.single c.2 1 : Point))
    contDiff_bump4c hasCompactSupport_bump4c k
  refine ⟨(2 ^ k * (1 + Bκ)) ^ (Pairs n).card, by positivity, fun ε hε hε1 x => ?_⟩
  have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hkfb : ∀ p : Fin n × Fin n, DB k (kf p.1 p.2 ε) x ((ε⁻¹) ^ k * Bκ) := by
    intro p
    refine DB_comp_scaled (pairMap p.1 p.2 ε) _ _ (pairMap_ev p.1 p.2 ε) contDiff_bump4c
      (σ := ε⁻¹) (fun c => ?_) hinv1 k hbκ x
    rw [abs_mul, abs_inv, abs_of_pos hε]
    refine mul_le_of_le_one_right (inv_nonneg.mpr hε.le) ?_
    split_ifs <;> simp
  have hq : ∀ p ∈ Pairs n, DB k (fun y => 1 - kf p.1 p.2 ε y) x ((1 + Bκ) * (ε⁻¹) ^ k) := by
    intro p _
    have h1 := DB.const k (1 : ℂ) x
    rw [norm_one] at h1
    have h2 := DB.sub (contDiff_const (c := (1 : ℂ))) (contDiff_kf p.1 p.2 ε) h1 (hkfb p)
    refine h2.mono ?_
    have hpow : (1 : ℝ) ≤ (ε⁻¹) ^ k := one_le_pow₀ hinv1
    nlinarith
  have hprod := DB_prod (Pairs n) (fun p y => 1 - kf p.1 p.2 ε y)
    (fun p _ => contDiff_const.sub (contDiff_kf p.1 p.2 ε)) hq
  refine DB.mono hprod (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
  ring

/-- The bump of the scaled configuration. -/
def rho (R : ℝ) : WilsonOS.Test n := fun x => bumpNc (R⁻¹ • x)

theorem contDiff_rho (R : ℝ) : ContDiff ℝ ∞ (rho (n := n) R) :=
  contDiff_bumpNc.comp (contDiff_const_smul R⁻¹)

theorem rho_eq_one {R : ℝ} (hR : 0 < R) {x : WilsonOS.Config n} (h : ‖x‖ ≤ R) :
    rho R x = 1 := by
  refine bumpNc_eq_one ?_
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact h

theorem rho_eq_zero {R : ℝ} (hR : 0 < R) {x : WilsonOS.Config n} (h : 2 * R ≤ ‖x‖) :
    rho R x = 0 := by
  refine bumpNc_eq_zero ?_
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, le_inv_mul_iff₀ hR, mul_comm]
  exact h

/-- **`FC3`.** The bound of the coordinate derivatives of the cutoff at infinity. -/
theorem exists_DB_rho (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R →
    ∀ x : WilsonOS.Config n, DB k (rho R) x B := by
  obtain ⟨B, hB, hb⟩ := exists_bound_itD (ev (n := n)) contDiff_bumpNc
    hasCompactSupport_bumpNc k
  refine ⟨B, hB, fun R hR x => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have h := DB_comp_scaled (R⁻¹ • ContinuousLinearMap.id ℝ (WilsonOS.Config n))
    (fun _ => R⁻¹) ev (fun c => rfl) contDiff_bumpNc (σ := 1)
    (fun _ => by
      rw [abs_inv, abs_of_pos hR0]
      exact inv_le_one_of_one_le₀ hR) le_rfl k hb x
  rw [one_pow, one_mul] at h
  exact h

/-! ## Part 4. The approximation -/

theorem norm_sq_le_wt (x : WilsonOS.Config n) : ‖x‖ ^ 2 ≤ wt x := by
  have hS : 0 ≤ ∑ i, ∑ μ, x i μ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _
  have hx : ‖x‖ ≤ Real.sqrt (∑ i, ∑ μ, x i μ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    refine (Finset.single_le_sum (f := fun μ => x i μ ^ 2) (fun μ _ => sq_nonneg _)
      (Finset.mem_univ μ)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ μ, x i μ ^ 2)
      (fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖x‖ ^ 2 ≤ Real.sqrt (∑ i, ∑ μ, x i μ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [Real.sq_sqrt hS] at h2
  unfold wt
  linarith

/-- **`FC4`.** A flat test of the outside statement is, in every seminorm of that statement, a
limit of tests carried by compact sets of configurations of distinct points. -/
theorem exists_carriedInj_near_of_flat {F : WilsonOS.Test n} (hF : WilsonOS.Flat F) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ G : WilsonOS.Test n, CarriedInj G ∧ WilsonOS.seminorm k (F - G) ≤ ENNReal.ofReal η := by
  classical
  -- the constants
  obtain ⟨C₃, hC₃, hvan⟩ := vanishing_order hF k (k * (Pairs n).card + 1) k
  obtain ⟨D, hD, hcut⟩ := exists_DB_cut (n := n) k
  obtain ⟨Bρ, hBρ, hrho⟩ := exists_DB_rho (n := n) k
  obtain ⟨Q, hQ, hFb⟩ := DB_of_flat hF (k + 1) k
  -- the first constant and the choice of `ε`
  set C₁ : ℝ := 2 ^ k * (C₃ * 2 ^ (k * (Pairs n).card + 1)) * (1 + D) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set ε : ℝ := min (1 / 2) (η / (2 * (C₁ + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := hε2.trans (by norm_num)
  have hC₁ε : C₁ * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (C₁ + 1)) := min_le_right _ _
    have h2 : C₁ * ε ≤ C₁ * (η / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁0
    refine h2.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  -- the second constant and the choice of `R`
  set C₂ : ℝ := 2 ^ k * (2 ^ k * Q * (D * (ε⁻¹) ^ (k * (Pairs n).card))) * (1 + Bρ) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set R : ℝ := max 1 (2 * (C₂ + 1) / η) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  have hC₂R : C₂ / R ≤ η / 2 := by
    have h1 : 2 * (C₂ + 1) / η ≤ R := le_max_right _ _
    rw [div_le_iff₀ hR0]
    have h2 : 2 * (C₂ + 1) ≤ R * η := (div_le_iff₀ hη).mp h1
    nlinarith
  -- the smooth pieces
  have hc : ContDiff ℝ ∞ (cut (n := n) ε) := contDiff_cut ε
  have hr : ContDiff ℝ ∞ (rho (n := n) R) := contDiff_rho R
  have h1c : ContDiff ℝ ∞ ((fun _ => 1 : WilsonOS.Test n) - cut ε) := contDiff_const.sub hc
  have h1r : ContDiff ℝ ∞ ((fun _ => 1 : WilsonOS.Test n) - rho R) := contDiff_const.sub hr
  have hE₁ : ContDiff ℝ ∞ (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) := hF.1.mul h1c
  have hE₂ : ContDiff ℝ ∞ (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) :=
    (hF.1.mul hc).mul h1r
  refine ⟨F * cut ε * rho R, ⟨(hF.1.mul hc).mul hr, ?_⟩, ?_⟩
  · -- the support
    refine ⟨Metric.closedBall 0 (2 * R) ∩
        {x : WilsonOS.Config n | ∀ i j : Fin n, i ≠ j → ε ≤ ‖x i - x j‖}, ?_, ?_, ?_⟩
    · refine (isCompact_closedBall _ _).inter_right ?_
      have hset : {x : WilsonOS.Config n | ∀ i j : Fin n, i ≠ j → ε ≤ ‖x i - x j‖} =
          ⋂ i : Fin n, ⋂ j : Fin n, {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hset]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      by_cases hij : i = j
      · have : {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} = Set.univ := by
          ext x
          simp [hij]
        rw [this]
        exact isClosed_univ
      · have : {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} =
            {x : WilsonOS.Config n | ε ≤ ‖x i - x j‖} := by
          ext x
          simp [hij]
        rw [this]
        exact isClosed_le continuous_const
          (continuous_norm.comp ((continuous_apply i).sub (continuous_apply j)))
    · refine closure_minimal (fun x hx => ?_) ?_
      · have hx' : F x * cut ε x * rho R x ≠ 0 := hx
        have hcx : cut ε x ≠ 0 := fun h0 => hx' (by rw [h0, mul_zero, zero_mul])
        have hrx : rho R x ≠ 0 := fun h0 => hx' (by rw [h0, mul_zero])
        refine ⟨?_, fun i j hij => ?_⟩
        · rw [mem_closedBall_zero_iff]
          by_contra hlt
          exact hrx (rho_eq_zero hR0 (not_le.mp hlt).le)
        · by_contra hlt
          exact hcx (cut_eq_zero hε hij (not_le.mp hlt).le)
      · refine Metric.isClosed_closedBall.inter ?_
        have hset : {x : WilsonOS.Config n | ∀ i j : Fin n, i ≠ j → ε ≤ ‖x i - x j‖} =
            ⋂ i : Fin n, ⋂ j : Fin n, {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [hset]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        by_cases hij : i = j
        · have : {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} = Set.univ := by
            ext x
            simp [hij]
          rw [this]
          exact isClosed_univ
        · have : {x : WilsonOS.Config n | i ≠ j → ε ≤ ‖x i - x j‖} =
              {x : WilsonOS.Config n | ε ≤ ‖x i - x j‖} := by
            ext x
            simp [hij]
          rw [this]
          exact isClosed_le continuous_const
            (continuous_norm.comp ((continuous_apply i).sub (continuous_apply j)))
    · intro x hx i j hxij
      by_contra hne
      have h := hx.2 i j hne
      rw [hxij, sub_self, norm_zero] at h
      linarith
  · -- the estimate
    have hsplit : F - F * cut ε * rho R =
        F * ((fun _ => 1 : WilsonOS.Test n) - cut ε) +
          F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R) := by
      funext x
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      ring
    rw [hsplit]
    refine (seminorm_add_le hE₁ hE₂).trans ?_
    have hsum : ENNReal.ofReal η = ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hsum]
    refine add_le_add ?_ ?_
    · -- the term near the collisions
      refine (seminorm_le_of_forall (B := C₁ * ε) fun x α hα => ?_).trans
        (ENNReal.ofReal_le_ofReal hC₁ε)
      have hw0 : 0 < wt x ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (wt_pos x) _
      change wt x ^ ((k : ℝ) / 2) *
        ‖WilsonOS.partialDeriv α (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) x‖ ≤ C₁ * ε
      by_cases hnear : ∃ i j : Fin n, i ≠ j ∧ ‖x i - x j‖ ≤ 2 * ε
      · obtain ⟨i, j, hij, hdist⟩ := hnear
        have hd1 : ‖x i - x j‖ ≤ 1 := hdist.trans (by linarith)
        have hFx := (hvan x i j hij hd1).mono (A' := C₃ * (2 * ε) ^ (k * (Pairs n).card + 1) /
            wt x ^ ((k : ℝ) / 2))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hdist _) hC₃) hw0.le)
        have h1 := DB.const k (1 : ℂ) x
        rw [norm_one] at h1
        have hbx := DB.sub (contDiff_const (c := (1 : ℂ))) hc h1 (hcut ε hε hε1 x)
        have hmul := (DB.mul hF.1 h1c hFx hbx).partialDeriv α hα
        have hpow : (1 : ℝ) ≤ (ε⁻¹) ^ (k * (Pairs n).card) := one_le_pow₀ hinv1
        have hbb : 1 + D * (ε⁻¹) ^ (k * (Pairs n).card) ≤
            (1 + D) * (ε⁻¹) ^ (k * (Pairs n).card) := by nlinarith
        have hcancel : ε ^ (k * (Pairs n).card) * (ε⁻¹) ^ (k * (Pairs n).card) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
        calc wt x ^ ((k : ℝ) / 2) *
              ‖WilsonOS.partialDeriv α (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) x‖
            ≤ wt x ^ ((k : ℝ) / 2) * (2 ^ k * (C₃ * (2 * ε) ^ (k * (Pairs n).card + 1) /
                wt x ^ ((k : ℝ) / 2)) * (1 + D * (ε⁻¹) ^ (k * (Pairs n).card))) :=
              mul_le_mul_of_nonneg_left hmul hw0.le
          _ = 2 ^ k * (C₃ * (2 * ε) ^ (k * (Pairs n).card + 1)) *
                (1 + D * (ε⁻¹) ^ (k * (Pairs n).card)) := by
              field_simp
          _ ≤ 2 ^ k * (C₃ * (2 * ε) ^ (k * (Pairs n).card + 1)) *
                ((1 + D) * (ε⁻¹) ^ (k * (Pairs n).card)) :=
              mul_le_mul_of_nonneg_left hbb (by positivity)
          _ = C₁ * ε * (ε ^ (k * (Pairs n).card) * (ε⁻¹) ^ (k * (Pairs n).card)) := by
              rw [hC₁, mul_pow, pow_succ]
              ring
          _ = C₁ * ε := by rw [hcancel, mul_one]
      · -- away from the collisions the term vanishes near `x`
        have hfar : ∀ i j : Fin n, i ≠ j → 2 * ε < ‖x i - x j‖ := by
          intro i j hij
          by_contra hle
          exact hnear ⟨i, j, hij, not_lt.mp hle⟩
        have hopen : IsOpen {y : WilsonOS.Config n | ∀ i j : Fin n, i ≠ j →
            2 * ε < ‖y i - y j‖} := by
          have hset : {y : WilsonOS.Config n | ∀ i j : Fin n, i ≠ j → 2 * ε < ‖y i - y j‖} =
              ⋂ i : Fin n, ⋂ j : Fin n,
                {y : WilsonOS.Config n | i ≠ j → 2 * ε < ‖y i - y j‖} := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          rw [hset]
          refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
          by_cases hij : i = j
          · have : {y : WilsonOS.Config n | i ≠ j → 2 * ε < ‖y i - y j‖} = Set.univ := by
              ext y
              simp [hij]
            rw [this]
            exact isOpen_univ
          · have : {y : WilsonOS.Config n | i ≠ j → 2 * ε < ‖y i - y j‖} =
                {y : WilsonOS.Config n | 2 * ε < ‖y i - y j‖} := by
              ext y
              simp [hij]
            rw [this]
            exact isOpen_lt continuous_const
              (continuous_norm.comp ((continuous_apply i).sub (continuous_apply j)))
        have hev : (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hfar] with y hy
          change F y * (1 - cut ε y) = 0
          rw [cut_eq_one hε fun i j hij => (hy i j hij).le, sub_self, mul_zero]
        have hnot : x ∉ tsupport (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) :=
          notMem_tsupport_iff_eventuallyEq.mpr hev
        have hz : WilsonOS.partialDeriv α (F * ((fun _ => 1 : WilsonOS.Test n) - cut ε)) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem =>
            hnot (tsupport_partialDeriv_subset α hE₁ hmem)
        rw [hz, norm_zero, mul_zero]
        positivity
    · -- the term at infinity
      refine (seminorm_le_of_forall (B := C₂ / R) fun x α hα => ?_).trans
        (ENNReal.ofReal_le_ofReal hC₂R)
      have hw0 : 0 < wt x ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (wt_pos x) _
      change wt x ^ ((k : ℝ) / 2) *
        ‖WilsonOS.partialDeriv α (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) x‖ ≤
        C₂ / R
      by_cases hbig : R ≤ ‖x‖
      · have h1 := DB.const k (1 : ℂ) x
        rw [norm_one] at h1
        have hρx := DB.sub (contDiff_const (c := (1 : ℂ))) hr h1 (hrho R hR1 x)
        have hFc := DB.mul hF.1 hc (hFb x) (hcut ε hε hε1 x)
        have hmul := (DB.mul (hF.1.mul hc) h1r hFc hρx).partialDeriv α hα
        have hhalf : wt x ^ (((k + 1 : ℕ) : ℝ) / 2) =
            wt x ^ ((k : ℝ) / 2) * wt x ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add (wt_pos x)]
          congr 1
          push_cast
          ring
        have hsq : R ≤ wt x ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          refine Real.le_sqrt_of_sq_le ?_
          exact (pow_le_pow_left₀ hR0.le hbig 2).trans (norm_sq_le_wt x)
        have hsq0 : 0 < wt x ^ ((1 : ℝ) / 2) := lt_of_lt_of_le hR0 hsq
        calc wt x ^ ((k : ℝ) / 2) *
              ‖WilsonOS.partialDeriv α
                (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) x‖
            ≤ wt x ^ ((k : ℝ) / 2) * (2 ^ k * (2 ^ k * (Q / wt x ^ (((k + 1 : ℕ) : ℝ) / 2)) *
                (D * (ε⁻¹) ^ (k * (Pairs n).card))) * (1 + Bρ)) :=
              mul_le_mul_of_nonneg_left hmul hw0.le
          _ = C₂ / wt x ^ ((1 : ℝ) / 2) := by
              rw [hhalf, hC₂]
              field_simp
          _ ≤ C₂ / R := div_le_div_of_nonneg_left hC₂0 hR0 hsq
      · have hlt : ‖x‖ < R := not_le.mp hbig
        have hev : (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) =ᶠ[𝓝 x] 0 := by
          have hball : Metric.ball (0 : WilsonOS.Config n) R ∈ 𝓝 x :=
            Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)
          filter_upwards [hball] with y hy
          change F y * cut ε y * (1 - rho R y) = 0
          rw [rho_eq_one hR0 (mem_ball_zero_iff.mp hy).le, sub_self, mul_zero]
        have hnot : x ∉ tsupport (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) :=
          notMem_tsupport_iff_eventuallyEq.mpr hev
        have hz : WilsonOS.partialDeriv α
            (F * cut ε * ((fun _ => 1 : WilsonOS.Test n) - rho R)) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem =>
            hnot (tsupport_partialDeriv_subset α hE₂ hmem)
        rw [hz, norm_zero, mul_zero]
        positivity

end

end Aperanton.OutsideCutoff
