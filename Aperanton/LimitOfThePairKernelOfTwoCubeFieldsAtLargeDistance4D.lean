/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
import Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D

/-!
# The limit of the pair kernel of two cube fields at large distance

Namespace `Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The pair kernel `pairKernel x = (1 / 1536) ∑_q ∑_p entry x q p ²` of two cube fields at the
displacement `x` (root 1788), a sum over the twenty-four faces `q`, `p` of a cube of squares of
entries of the lattice projection `globalProj` onto closed two-forms (root 1747); the entries
as second differences of the Green function (`globalProj_basis_apply`, `wcand_eq`) and the
limit of those second differences (`tendsto_dd_green`, root 2344).

## What it proves

* `entry_eq`: an entry is a combination, with the Kronecker symbols of the two planes, of four
  second differences of `green` at the site `x + (offset p - offset q)`.
* `tendsto_entry`, `tendsto_entry_sq`: `|x|⁴ entry x q p - pim a b x → 0` and
  `|x|⁸ entry x q p ² - pim a b x ² → 0` along the cofinite filter of `ℤ⁴`, with `a`, `b` the
  planes of `q`, `p` and `pim a b x` the same combination of the second derivatives
  `hess` of `1 / (4 π² |x|²)`, times `|x|⁴`.
* `sum_plane`, `sum_cubeFace`: a sum over the six planes written out, and a sum over the
  twenty-four faces of a function of the plane as four times the sum over the planes.
* `sum_pnum_sq`, `sum_pim_sq`: THE ANGULAR SUM. For every site `x` other than the origin,
  `∑_q ∑_p pim a(q) b(p) x ² = 96 / π⁴`: the sum over the faces does not depend on the
  direction of `x`.
* `tendsto_pairKernel`: THE LIMIT.

      |x|⁸ pairKernel x → 1 / (16 π⁴)   along the cofinite filter of `ℤ⁴`.

## The constant

`1 / (16 π⁴)` is `6.4 · 10⁻⁴`. For SU(2) in the fundamental representation, with the cube
field of the two-point clause normalised by `c_R = 4`, and the one-loop coefficient
`c_1 = 11 / (6 π²)`: `c_R⁻² c_1⁻² / (16 π⁴) = 36 π⁴ / (16 · 121 · 16 π⁴) = 9 / 7744`, the
number `cAFCube 2 4 3 = 48 · 3 / (121 · 4 · 256)` of the clause (a computation at the desk; the
clause itself is not a statement of this text).

## The controls

At `x = (1, 0, 0, 0)` the numerators `pnum a b x` vanish off the diagonal `a = b`, are `-4` on
the three planes through the first axis and `4` on the three others, and the sum of the squares
is `96 = 96 |x|⁴` (`sum_pnum_sq`). The bounds of roots 1800 and 1830 hold `|x|⁸ pairKernel x`
between two positive constants; here it has a limit, and the limit does not depend on the
direction.

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594): with `cube_pair` and `all_pairs` (roots 1788, 1800), which hold
`β² cubeCubeCov` within a power of the distance of `pairKernel x` at weak coupling, this limit
is the constant of the law at the scale of the lattice.
-/

namespace Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D

open Filter
open Aperanton.ContinuumO4Restoration4D (CubeFace4D)
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.TwoSpatialAveragesForTheWilsonShellEnergy4D (offset)
open Aperanton.CubeCovarianceAndTheGlobalLatticeProjection4D (entry pairKernel)
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
open Aperanton.SecondDifferencesOfTheGreenFunctionOfZ4AgainstTheContinuumKernel4D
open Aperanton.LimitOfTheSecondDifferencesOfTheGreenFunctionOfZ4AtLargeDistance4D
open scoped Real Topology

set_option autoImplicit false
noncomputable section

/-! ## An entry as second differences of the Green function -/

theorem dd_comp_sub (α β : Fin 4) (φ : SiteZ4 → ℝ) (y x : SiteZ4) :
    dd α β (fun z => φ (z - y)) x = dd α β φ (x - y) := by
  simp only [dd, shiftZ4_sub, unshiftZ4_sub]

theorem ite_eq_kr (α β : Fin 4) (D : ℝ) : (if β = α then D else 0) = kr α β * D := by
  unfold kr
  split_ifs <;> ring

theorem wcand_plane (y : SiteZ4) (a : Plane) (μ ν : Fin 4) (x : SiteZ4) :
    wcand y a μ ν x =
      (if μ = a.1.2 then dd ν a.1.1 (fun z => green (z - y)) x else 0) -
        (if μ = a.1.1 then dd ν a.1.2 (fun z => green (z - y)) x else 0) -
        (if ν = a.1.2 then dd μ a.1.1 (fun z => green (z - y)) x else 0) +
        (if ν = a.1.1 then dd μ a.1.2 (fun z => green (z - y)) x else 0) := by
  obtain ⟨⟨a₁, a₂⟩, h⟩ := a
  exact wcand_eq y a₁ a₂ h μ ν x

/-- An entry of the lattice projection between two faces of a cube, as second differences of
the Green function. -/
theorem entry_eq (x : SiteZ4) (q p : CubeFace4D) :
    entry x q p =
      kr q.1.2.1.2 p.1.2.1.1 * dd p.1.2.1.2 q.1.2.1.1 green (x + (offset p - offset q)) -
        kr q.1.2.1.1 p.1.2.1.1 * dd p.1.2.1.2 q.1.2.1.2 green (x + (offset p - offset q)) -
        kr q.1.2.1.2 p.1.2.1.2 * dd p.1.2.1.1 q.1.2.1.1 green (x + (offset p - offset q)) +
        kr q.1.2.1.1 p.1.2.1.2 * dd p.1.2.1.1 q.1.2.1.2 green (x + (offset p - offset q)) := by
  have e0 : entry x q p = wcand (offset q) q.1.2 p.1.2.1.1 p.1.2.1.2 (offset p + x) :=
    globalProj_basis_apply (offset q) q.1.2 p.1.2 (offset p + x)
  have e1 : offset p + x - offset q = x + (offset p - offset q) := by abel
  rw [e0, wcand_plane]
  simp only [dd_comp_sub, e1, ite_eq_kr]

/-! ## The limit of an entry -/

/-- The numerator of the second derivative of the continuum kernel. -/
def tt (i j : Fin 4) (x : SiteZ4) : ℝ := 8 * (x i : ℝ) * (x j : ℝ) - 2 * kr i j * normSq x

theorem hess_eq_tt (i j : Fin 4) (x : SiteZ4) :
    hess i j x = tt i j x / (4 * π ^ 2 * normSq x) := rfl

/-- The numerator of the limit of an entry between the planes `a` and `b`. -/
def pnum (a b : Plane) (x : SiteZ4) : ℝ :=
  kr a.1.2 b.1.1 * tt b.1.2 a.1.1 x - kr a.1.1 b.1.1 * tt b.1.2 a.1.2 x -
    kr a.1.2 b.1.2 * tt b.1.1 a.1.1 x + kr a.1.1 b.1.2 * tt b.1.1 a.1.2 x

/-- The limit of `|x|⁴` times an entry of the lattice projection between the planes `a`, `b`. -/
def pim (a b : Plane) (x : SiteZ4) : ℝ := pnum a b x / (4 * π ^ 2 * normSq x)

theorem pim_eq (a b : Plane) (x : SiteZ4) :
    pim a b x =
      kr a.1.2 b.1.1 * hess b.1.2 a.1.1 x - kr a.1.1 b.1.1 * hess b.1.2 a.1.2 x -
        kr a.1.2 b.1.2 * hess b.1.1 a.1.1 x + kr a.1.1 b.1.2 * hess b.1.1 a.1.2 x := by
  unfold pim pnum
  simp only [hess_eq_tt]
  ring

theorem abs_pim_le (a b : Plane) (x : SiteZ4) : |pim a b x| ≤ 4 := by
  have h : ∀ i j k l : Fin 4, |kr i j * hess k l x| ≤ 1 := by
    intro i j k l
    rw [abs_mul]
    calc |kr i j| * |hess k l x| ≤ 1 * 1 :=
          mul_le_mul (abs_kr_le i j) (abs_hess_le k l x) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h1 := h a.1.2 b.1.1 b.1.2 a.1.1
  have h2 := h a.1.1 b.1.1 b.1.2 a.1.2
  have h3 := h a.1.2 b.1.2 b.1.1 a.1.1
  have h4 := h a.1.1 b.1.2 b.1.1 a.1.2
  rw [pim_eq]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem tendsto_entry (q p : CubeFace4D) :
    Tendsto (fun x : SiteZ4 => normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) cofinite
      (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c : SiteZ4, c = offset p - offset q := ⟨_, rfl⟩
  have t1 := (tendsto_dd_green p.1.2.1.2 q.1.2.1.1 c).const_mul (kr q.1.2.1.2 p.1.2.1.1)
  have t2 := (tendsto_dd_green p.1.2.1.2 q.1.2.1.2 c).const_mul (kr q.1.2.1.1 p.1.2.1.1)
  have t3 := (tendsto_dd_green p.1.2.1.1 q.1.2.1.1 c).const_mul (kr q.1.2.1.2 p.1.2.1.2)
  have t4 := (tendsto_dd_green p.1.2.1.1 q.1.2.1.2 c).const_mul (kr q.1.2.1.1 p.1.2.1.2)
  have h := ((t1.sub t2).sub t3).add t4
  simp only [mul_zero, sub_zero, add_zero] at h
  refine h.congr fun x => ?_
  rw [entry_eq, pim_eq, ← hc]
  ring

theorem tendsto_entry_sq (q p : CubeFace4D) :
    Tendsto (fun x : SiteZ4 => normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2)
      cofinite (𝓝 0) := by
  have h := tendsto_entry q p
  have hb : Tendsto (fun x : SiteZ4 =>
      ‖normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x‖ *
          ‖normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x‖ +
        8 * ‖normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x‖) cofinite (𝓝 0) := by
    have h1 := (h.norm.mul h.norm).add (h.norm.const_mul 8)
    rw [norm_zero, mul_zero, mul_zero, add_zero] at h1
    exact h1
  refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) hb
  have hv := abs_pim_le q.1.2 p.1.2 x
  have e : normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2 =
      (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) ^ 2 +
        2 * pim q.1.2 p.1.2 x * (normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x) := by ring
  rw [e]
  generalize normSq x ^ 2 * entry x q p - pim q.1.2 p.1.2 x = u
  generalize pim q.1.2 p.1.2 x = v at hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := abs_add_le (u ^ 2) (2 * v * u)
  have h4 : |u ^ 2| = |u| * |u| := by rw [pow_two, abs_mul]
  have h5 : |2 * v * u| ≤ 8 * |u| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg u]
  linarith

/-! ## Sums over the planes and over the faces of a cube -/

/-- The plane of the directions `0`, `1`. -/
def p01 : Plane := ⟨(0, 1), by decide⟩

/-- The plane of the directions `0`, `2`. -/
def p02 : Plane := ⟨(0, 2), by decide⟩

/-- The plane of the directions `0`, `3`. -/
def p03 : Plane := ⟨(0, 3), by decide⟩

/-- The plane of the directions `1`, `2`. -/
def p12 : Plane := ⟨(1, 2), by decide⟩

/-- The plane of the directions `1`, `3`. -/
def p13 : Plane := ⟨(1, 3), by decide⟩

/-- The plane of the directions `2`, `3`. -/
def p23 : Plane := ⟨(2, 3), by decide⟩

theorem univ_plane : (Finset.univ : Finset Plane) = {p01, p02, p03, p12, p13, p23} := by
  decide

theorem sum_plane (g : Plane → ℝ) :
    ∑ a : Plane, g a = g p01 + g p02 + g p03 + g p12 + g p13 + g p23 := by
  rw [univ_plane, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

theorem card_fiber_plane :
    ∀ a : Plane, (Finset.univ.filter fun q : CubeFace4D => q.1.2 = a).card = 4 := by
  decide +kernel

theorem sum_cubeFace (g : Plane → ℝ) :
    ∑ q : CubeFace4D, g q.1.2 = 4 * ∑ a : Plane, g a := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun q : CubeFace4D => q.1.2) g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_fiber_plane a

/-! ## The angular sum -/

theorem kr_self (i : Fin 4) : kr i i = 1 := by
  unfold kr
  rw [ite_eq_left rfl]

theorem kr_of_ne {i j : Fin 4} (h : j ≠ i) : kr i j = 0 := by
  unfold kr
  rw [ite_eq_right h]

theorem kr_01 : kr 0 1 = 0 := kr_of_ne (by decide)

theorem kr_02 : kr 0 2 = 0 := kr_of_ne (by decide)

theorem kr_03 : kr 0 3 = 0 := kr_of_ne (by decide)

theorem kr_10 : kr 1 0 = 0 := kr_of_ne (by decide)

theorem kr_12 : kr 1 2 = 0 := kr_of_ne (by decide)

theorem kr_13 : kr 1 3 = 0 := kr_of_ne (by decide)

theorem kr_20 : kr 2 0 = 0 := kr_of_ne (by decide)

theorem kr_21 : kr 2 1 = 0 := kr_of_ne (by decide)

theorem kr_23 : kr 2 3 = 0 := kr_of_ne (by decide)

theorem kr_30 : kr 3 0 = 0 := kr_of_ne (by decide)

theorem kr_31 : kr 3 1 = 0 := kr_of_ne (by decide)

theorem kr_32 : kr 3 2 = 0 := kr_of_ne (by decide)

/-- THE ANGULAR SUM of the numerators: the sum over the pairs of planes of the squares of the
numerators is `96 |x|⁴`, for every site. -/
theorem sum_pnum_sq (x : SiteZ4) :
    ∑ a : Plane, ∑ b : Plane, pnum a b x ^ 2 = 96 * normSq x ^ 2 := by
  simp only [sum_plane]
  simp only [pnum, tt, p01, p02, p03, p12, p13, p23, kr_self, kr_01, kr_02, kr_03, kr_10,
    kr_12, kr_13, kr_20, kr_21, kr_23, kr_30, kr_31, kr_32, normSq, Fin.sum_univ_four]
  ring

theorem sum_pim_sq {x : SiteZ4} (hQ : normSq x ≠ 0) :
    ∑ q : CubeFace4D, ∑ p : CubeFace4D, pim q.1.2 p.1.2 x ^ 2 = 96 / π ^ 4 := by
  have h1 : ∀ a : Plane,
      ∑ p : CubeFace4D, pim a p.1.2 x ^ 2 = 4 * ∑ b : Plane, pim a b x ^ 2 :=
    fun a => sum_cubeFace fun b => pim a b x ^ 2
  have h2 : ∑ q : CubeFace4D, ∑ p : CubeFace4D, pim q.1.2 p.1.2 x ^ 2 =
      4 * ∑ a : Plane, ∑ p : CubeFace4D, pim a p.1.2 x ^ 2 :=
    sum_cubeFace fun a => ∑ p : CubeFace4D, pim a p.1.2 x ^ 2
  have h3 : ∑ a : Plane, ∑ b : Plane, pim a b x ^ 2 =
      (∑ a : Plane, ∑ b : Plane, pnum a b x ^ 2) / (4 * π ^ 2 * normSq x) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold pim
    rw [div_pow]
  have h4pi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  have hd1 : (4 * π ^ 2 * normSq x) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h4pi hQ)
  have hd2 : π ^ 4 ≠ 0 := pow_ne_zero 4 Real.pi_ne_zero
  have h4 : 96 * normSq x ^ 2 / (4 * π ^ 2 * normSq x) ^ 2 = 6 / π ^ 4 := by
    rw [div_eq_div_iff hd1 hd2]
    ring
  rw [h2, Finset.sum_congr rfl fun a _ => h1 a, ← Finset.mul_sum, h3, sum_pnum_sq, h4]
  ring

/-! ## The limit of the pair kernel -/

/-- THE LIMIT of the pair kernel of two cube fields: `|x|⁸ pairKernel x → 1 / (16 π⁴)` along
the cofinite filter of `ℤ⁴`. -/
theorem tendsto_pairKernel :
    Tendsto (fun x : SiteZ4 => normSq x ^ 4 * pairKernel x) cofinite
      (𝓝 (1 / (16 * π ^ 4))) := by
  have h0 : Tendsto (fun x : SiteZ4 => (1 / 1536 : ℝ) *
      ∑ q : CubeFace4D, ∑ p : CubeFace4D,
        (normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2)) cofinite (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset CubeFace4D) fun q _ =>
      tendsto_finsetSum (Finset.univ : Finset CubeFace4D) fun p _ =>
        tendsto_entry_sq q p).const_mul (1 / 1536 : ℝ)
    simp only [Finset.sum_const_zero, mul_zero] at h
    exact h
  have h1 := h0.add_const (1 / (16 * π ^ 4))
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_one_le_normSq] with x hx
  have hQ : normSq x ≠ 0 := (lt_of_lt_of_le one_pos hx).ne'
  have hs := sum_pim_sq hQ
  have e : ∑ q : CubeFace4D, ∑ p : CubeFace4D,
      (normSq x ^ 4 * entry x q p ^ 2 - pim q.1.2 p.1.2 x ^ 2) =
      normSq x ^ 4 * (∑ q : CubeFace4D, ∑ p : CubeFace4D, entry x q p ^ 2) -
        ∑ q : CubeFace4D, ∑ p : CubeFace4D, pim q.1.2 p.1.2 x ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  unfold pairKernel
  rw [e, hs]
  ring

end

end Aperanton.LimitOfThePairKernelOfTwoCubeFieldsAtLargeDistance4D
