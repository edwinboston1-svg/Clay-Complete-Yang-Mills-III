/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
import Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls

/-!
# The entries of the lattice projection as second differences of the Green function

Namespace `Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D`.

ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
line stands in the root file. It entered without its probe and its forged claim: the probe and
its forged claim are owed. PROBE AND FORGED CLAIM OWED
(`hand_20261210b/ROOTS_ENTERED_WITHOUT_PROBE_AND_FORGED_CLAIM.md`).

## What it binds

The projection `globalProj` of the square-summable two-forms of `ℤ⁴` onto the closed ones
(root 1747, `HarmonicProjectionOfFourDimensionalLatticeCurls`), with its coordinates `val`, its
basis vectors `basis`, `closed_iff` and `global_div`; the Weitzenböck identity
`weitzenbock_skewTwoFormZ4` of root 705; the Green function `green` of `ℤ⁴` with
`neg_lapZ4_green` and `tendsto_green_cofinite` (root 2327).

## What it proves

* `eq_zero_of_lapZ4_eq_zero`: UNIQUENESS. A function on `ℤ⁴` with `lapZ4 u = 0` that tends to
  `0` along the cofinite filter is `0` (the maximum is attained, and a point of maximum of a
  harmonic function passes its value to its neighbours).
* `dd α β φ x = φ (x + e_α) - φ (x + e_α - e_β) - φ x + φ (x - e_β)`, the second difference
  `fwd_α bwd_β`; `lapZ4_dd`: it commutes with `lapZ4`.
* `val_basis_eq`, `cst_eq`: the two-form of a basis vector is `cst y a κ j` times the unit
  function at `y`, with `cst y a κ j = 1` at `(κ, j) = (a₁, a₂)`, `-1` at `(a₂, a₁)`, `0`
  elsewhere.
* `val_globalProj_basis`, `globalProj_basis_apply`: THE ENTRIES. For every base point `y`, plane
  `a = (a₁ < a₂)`, indices `μ ν` and site `x`,

      val (globalProj (basis (y, a))) μ ν x
        = ∑_κ cst y a κ μ · dd ν κ G_y x - ∑_κ cst y a κ ν · dd μ κ G_y x,

  with `G_y z = green (z - y)`: every entry of the lattice projection is a combination of at
  most four second differences of the Green function. `wcand_eq`: the sums written out,
  `[μ = a₂] dd ν a₁ - [μ = a₁] dd ν a₂ - [ν = a₂] dd μ a₁ + [ν = a₁] dd μ a₂`.

## The controls

At `(μ, ν) = (a₁, a₂)` the formula reads `-(dd a₁ a₁ + dd a₂ a₂) G_y x`: minus the two second
differences of the Green function in the directions of the plane; at `x = y` each is
`-(1/4)`, by the symmetry of the Green function in the four directions and `-Δ green 0 = 1`,
which gives the diagonal entry `1/2` of a projection of rank density three out of six (a number
at the desk; the symmetry of `green` is not a statement of this text).

## The field it works towards

The coarse two-point law of `CoverSpanningCutSetLayer2AHyp` (root 626; the premise `h2A` of the
end theorem of root 1594), through `pairKernel` (root 1788), a sum of squares of entries of
`globalProj`: with this text each entry is a second difference of `green`, whose behaviour at
large distances is that of the heat kernel of `ℤ⁴`.
-/

namespace Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D

open Filter
open Aperanton.WeitzenbockLatticeGreenTent4D
open Aperanton.HarmonicProjectionOfFourDimensionalLatticeCurls
open Aperanton.GreenFunctionOfTheLatticeZ4AsTheTimeIntegralOfItsHeatKernel4D
open scoped Topology

set_option autoImplicit false
noncomputable section

/-! ## The lattice Laplacian is linear and commutes with the shifts -/

theorem lapZ4_add (f g : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (fun z => f z + g z) x = lapZ4 f x + lapZ4 g x := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem lapZ4_sub (f g : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (fun z => f z - g z) x = lapZ4 f x - lapZ4 g x := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem lapZ4_neg (f : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (fun z => -f z) x = -lapZ4 f x := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem lapZ4_const_mul (c : ℝ) (f : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (fun z => c * f z) x = c * lapZ4 f x := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem lapZ4_sum (f : Fin 4 → SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (fun z => ∑ κ : Fin 4, f κ z) x = ∑ κ : Fin 4, lapZ4 (f κ) x := by
  have h : ∀ κ : Fin 4, lapZ4 (f κ) x =
      ∑ μ : Fin 4, (f κ (shiftZ4 x μ) + f κ (unshiftZ4 x μ) - 2 * f κ x) :=
    fun κ => lapZ4_eq_sum_secondDiff _ _
  rw [lapZ4_eq_sum_secondDiff, Finset.sum_congr rfl fun κ _ => h κ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem lapZ4_comp_shift (f : SiteZ4 → ℝ) (α : Fin 4) (x : SiteZ4) :
    lapZ4 (fun z => f (shiftZ4 z α)) x = lapZ4 f (shiftZ4 x α) := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [shiftZ4_comm x μ α, shiftZ4_unshiftZ4_comm x α μ]

theorem lapZ4_comp_unshift (f : SiteZ4 → ℝ) (β : Fin 4) (x : SiteZ4) :
    lapZ4 (fun z => f (unshiftZ4 z β)) x = lapZ4 f (unshiftZ4 x β) := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [shiftZ4_unshiftZ4_comm x μ β, unshiftZ4_comm x μ β]

theorem shiftZ4_sub (x v : SiteZ4) (μ : Fin 4) : shiftZ4 (x - v) μ = shiftZ4 x μ - v := by
  funext ρ
  simp only [shiftZ4, Pi.sub_apply]
  ring

theorem unshiftZ4_sub (x v : SiteZ4) (μ : Fin 4) :
    unshiftZ4 (x - v) μ = unshiftZ4 x μ - v := by
  funext ρ
  simp only [unshiftZ4, Pi.sub_apply]
  ring

theorem lapZ4_comp_sub (f : SiteZ4 → ℝ) (v x : SiteZ4) :
    lapZ4 (fun w => f (w - v)) x = lapZ4 f (x - v) := by
  rw [lapZ4_eq_sum_secondDiff, lapZ4_eq_sum_secondDiff]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [shiftZ4_sub, unshiftZ4_sub]

/-! ## Uniqueness of a harmonic function that tends to zero -/

theorem le_zero_of_lapZ4_eq_zero {u : SiteZ4 → ℝ} (hu : ∀ x, lapZ4 u x = 0)
    (h0 : Tendsto u cofinite (𝓝 0)) (x₁ : SiteZ4) : u x₁ ≤ 0 := by
  by_contra hcon
  have hpos : 0 < u x₁ := not_le.mp hcon
  have hfin : {x | u x₁ / 2 ≤ u x}.Finite := by
    have h := (Metric.tendsto_nhds.mp h0) (u x₁ / 2) (by positivity)
    rw [Filter.eventually_cofinite] at h
    refine h.subset fun x hx => ?_
    have hx' : u x₁ / 2 ≤ u x := hx
    change ¬dist (u x) 0 < u x₁ / 2
    rw [Real.dist_eq, sub_zero, not_lt]
    exact hx'.trans (le_abs_self _)
  have hx₁ : x₁ ∈ hfin.toFinset := hfin.mem_toFinset.mpr (by
    change u x₁ / 2 ≤ u x₁
    linarith)
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image hfin.toFinset u ⟨x₁, hx₁⟩
  have hx₀' : u x₁ / 2 ≤ u x₀ := hfin.mem_toFinset.mp hx₀
  have hglob : ∀ z, u z ≤ u x₀ := by
    intro z
    by_cases hz : u x₁ / 2 ≤ u z
    · exact hmax z (hfin.mem_toFinset.mpr hz)
    · linarith [not_le.mp hz]
  have hstep : ∀ x, (∀ z, u z ≤ u x) → u (shiftZ4 x 0) = u x := by
    intro x hx
    have hl := hu x
    rw [lapZ4_eq_sum_secondDiff] at hl
    have hnp : ∀ μ ∈ (Finset.univ : Finset (Fin 4)),
        u (shiftZ4 x μ) + u (unshiftZ4 x μ) - 2 * u x ≤ 0 := fun μ _ => by
      linarith [hx (shiftZ4 x μ), hx (unshiftZ4 x μ)]
    have h00 := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hl 0 (Finset.mem_univ 0)
    linarith [hx (shiftZ4 x 0), hx (unshiftZ4 x 0)]
  obtain ⟨xs, hxs⟩ : ∃ xs : ℕ → SiteZ4,
      ∀ (k : ℕ) (ρ : Fin 4), xs k ρ = x₀ ρ + if ρ = 0 then (k : ℤ) else 0 :=
    ⟨fun k ρ => x₀ ρ + if ρ = 0 then (k : ℤ) else 0, fun _ _ => rfl⟩
  have hx0 : xs 0 = x₀ := by
    funext ρ
    rw [hxs]
    simp
  have hsucc : ∀ k : ℕ, xs (k + 1) = shiftZ4 (xs k) 0 := by
    intro k
    funext ρ
    simp only [shiftZ4]
    rw [hxs, hxs]
    split_ifs
    · push_cast
      ring
    · ring
  have hseq : ∀ k : ℕ, u (xs k) = u x₀ := by
    intro k
    induction k with
    | zero => rw [hx0]
    | succ k ih =>
      rw [hsucc, hstep (xs k) (fun z => by
        rw [ih]
        exact hglob z), ih]
  have hinj : Function.Injective xs := by
    intro k l hkl
    have h := congrFun hkl 0
    rw [hxs, hxs, ite_eq_left rfl, ite_eq_left rfl] at h
    exact_mod_cast add_left_cancel h
  have hinf : {x | u x₁ / 2 ≤ u x}.Infinite :=
    Set.infinite_of_injective_forall_mem hinj fun k => by
      change u x₁ / 2 ≤ u (xs k)
      rw [hseq k]
      exact hx₀'
  exact hinf hfin

/-- UNIQUENESS: a harmonic function on `ℤ⁴` that tends to `0` at infinity is `0`. -/
theorem eq_zero_of_lapZ4_eq_zero {u : SiteZ4 → ℝ} (hu : ∀ x, lapZ4 u x = 0)
    (h0 : Tendsto u cofinite (𝓝 0)) (x : SiteZ4) : u x = 0 := by
  have h1 := le_zero_of_lapZ4_eq_zero hu h0 x
  have hn : Tendsto (fun z => -u z) cofinite (𝓝 0) := by
    have h := h0.neg
    rwa [neg_zero] at h
  have h2 := le_zero_of_lapZ4_eq_zero (u := fun z => -u z)
    (fun z => by rw [lapZ4_neg, hu, neg_zero]) hn x
  linarith

/-! ## The second difference and the operator of the projection -/

/-- The second difference `fwd_α bwd_β` of a function on `ℤ⁴`. -/
def dd (α β : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  φ (shiftZ4 x α) - φ (unshiftZ4 (shiftZ4 x α) β) - φ x + φ (unshiftZ4 x β)

theorem dd_eq (α β : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) :
    dd α β φ x = fwdDiffZ4 α (bwdDiffZ4 β φ) x := by
  unfold dd fwdDiffZ4 bwdDiffZ4
  ring

theorem dd_neg (α β : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) :
    dd α β (fun z => -φ z) x = -dd α β φ x := by
  unfold dd
  ring

theorem lapZ4_dd (α β : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (dd α β φ) x = dd α β (lapZ4 φ) x := by
  have h1 := lapZ4_comp_shift φ α x
  have h2 := lapZ4_comp_shift (fun w => φ (unshiftZ4 w β)) α x
  have h3 := lapZ4_comp_unshift φ β (shiftZ4 x α)
  have h4 := lapZ4_comp_unshift φ β x
  have e : dd α β φ = fun z =>
      ((φ (shiftZ4 z α) - φ (unshiftZ4 (shiftZ4 z α) β)) - φ z) + φ (unshiftZ4 z β) := rfl
  have e1 := lapZ4_add
    (fun z => (φ (shiftZ4 z α) - φ (unshiftZ4 (shiftZ4 z α) β)) - φ z)
    (fun z => φ (unshiftZ4 z β)) x
  have e2 := lapZ4_sub (fun z => φ (shiftZ4 z α) - φ (unshiftZ4 (shiftZ4 z α) β)) φ x
  have e3 := lapZ4_sub (fun z => φ (shiftZ4 z α)) (fun z => φ (unshiftZ4 (shiftZ4 z α) β)) x
  rw [e, e1, e2, e3, h1, h2, h3, h4]
  rfl

/-- The operator `d δ` of the two-form `c κ j φ`, at the indices `μ ν`. -/
def lop (c : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) : ℝ :=
  (∑ κ : Fin 4, c κ μ * dd ν κ φ x) - ∑ κ : Fin 4, c κ ν * dd μ κ φ x

theorem lapZ4_lop (c : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) :
    lapZ4 (lop c μ ν φ) x = lop c μ ν (lapZ4 φ) x := by
  have e : lop c μ ν φ = fun z =>
      (∑ κ : Fin 4, c κ μ * dd ν κ φ z) - ∑ κ : Fin 4, c κ ν * dd μ κ φ z := rfl
  have e1 := lapZ4_sub (fun z => ∑ κ : Fin 4, c κ μ * dd ν κ φ z)
    (fun z => ∑ κ : Fin 4, c κ ν * dd μ κ φ z) x
  have e2 := lapZ4_sum (fun κ z => c κ μ * dd ν κ φ z) x
  have e3 := lapZ4_sum (fun κ z => c κ ν * dd μ κ φ z) x
  have e4 : ∀ κ : Fin 4, lapZ4 (fun z => c κ μ * dd ν κ φ z) x =
      c κ μ * dd ν κ (lapZ4 φ) x := fun κ => by
    rw [lapZ4_const_mul, lapZ4_dd]
  have e5 : ∀ κ : Fin 4, lapZ4 (fun z => c κ ν * dd μ κ φ z) x =
      c κ ν * dd μ κ (lapZ4 φ) x := fun κ => by
    rw [lapZ4_const_mul, lapZ4_dd]
  rw [e, e1, e2, e3, Finset.sum_congr rfl fun κ _ => e4 κ, Finset.sum_congr rfl fun κ _ => e5 κ]
  rfl

theorem lop_neg (c : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) (φ : SiteZ4 → ℝ) (x : SiteZ4) :
    lop c μ ν (fun z => -φ z) x = -lop c μ ν φ x := by
  unfold lop
  simp_rw [dd_neg, mul_neg, Finset.sum_neg_distrib]
  ring

/-! ## The functions that tend to zero -/

theorem shiftZ4_injective (α : Fin 4) : Function.Injective fun x : SiteZ4 => shiftZ4 x α := by
  intro x y h
  have h' := congrArg (fun z => unshiftZ4 z α) h
  simpa using h'

theorem unshiftZ4_injective (α : Fin 4) :
    Function.Injective fun x : SiteZ4 => unshiftZ4 x α := by
  intro x y h
  have h' := congrArg (fun z => shiftZ4 z α) h
  simpa using h'

theorem tendsto_dd {φ : SiteZ4 → ℝ} (hφ : Tendsto φ cofinite (𝓝 0)) (α β : Fin 4) :
    Tendsto (fun x => dd α β φ x) cofinite (𝓝 0) := by
  have h1 : Tendsto (fun x => φ (shiftZ4 x α)) cofinite (𝓝 0) :=
    hφ.comp (shiftZ4_injective α).tendsto_cofinite
  have h2 : Tendsto (fun x => φ (unshiftZ4 (shiftZ4 x α) β)) cofinite (𝓝 0) :=
    hφ.comp ((unshiftZ4_injective β).comp (shiftZ4_injective α)).tendsto_cofinite
  have h4 : Tendsto (fun x => φ (unshiftZ4 x β)) cofinite (𝓝 0) :=
    hφ.comp (unshiftZ4_injective β).tendsto_cofinite
  have h := ((h1.sub h2).sub hφ).add h4
  have e : (0 : ℝ) - 0 - 0 + 0 = 0 := by norm_num
  rw [e] at h
  exact h

theorem tendsto_lop (c : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) {φ : SiteZ4 → ℝ}
    (hφ : Tendsto φ cofinite (𝓝 0)) : Tendsto (fun x => lop c μ ν φ x) cofinite (𝓝 0) := by
  have h1 : Tendsto (fun x => ∑ κ : Fin 4, c κ μ * dd ν κ φ x) cofinite (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
      (fun κ _ => (tendsto_dd hφ ν κ).const_mul (c κ μ))
    simpa using h
  have h2 : Tendsto (fun x => ∑ κ : Fin 4, c κ ν * dd μ κ φ x) cofinite (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 4))
      (fun κ _ => (tendsto_dd hφ μ κ).const_mul (c κ ν))
    simpa using h
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

theorem tendsto_forms (F : Forms) : Tendsto (fun p : Face => F p) cofinite (𝓝 0) := by
  have hs := (lp.memℓp F).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have h := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε (2 : ENNReal).toReal))]
    with p hp
  rw [Real.dist_eq, sub_zero]
  by_contra hcon
  have hle : ε ≤ ‖F p‖ := by
    rw [Real.norm_eq_abs]
    exact not_lt.mp hcon
  exact absurd (Real.rpow_le_rpow hε.le hle ENNReal.toReal_nonneg) (not_le.mpr hp)

theorem tendsto_val (F : Forms) (i j : Fin 4) :
    Tendsto (fun x => val F i j x) cofinite (𝓝 0) := by
  rcases lt_trichotomy i j with h | h | h
  · have e : (fun x => val F i j x) = fun x : SiteZ4 => F (x, ⟨(i, j), h⟩) := by
      funext x
      exact val_forward F h x
    rw [e]
    exact (tendsto_forms F).comp
      (Function.Injective.tendsto_cofinite fun x x' hxx' => congrArg Prod.fst hxx')
  · subst h
    have e : (fun x => val F i i x) = fun _ => (0 : ℝ) := by
      funext x
      have h1 := val_skew F i i x
      linarith
    rw [e]
    exact tendsto_const_nhds
  · have e : (fun x => val F i j x) = fun x : SiteZ4 => -F (x, ⟨(j, i), h⟩) := by
      funext x
      rw [val_skew, val_forward F h]
    have h1 := ((tendsto_forms F).comp (Function.Injective.tendsto_cofinite
      (f := fun x : SiteZ4 => ((x, ⟨(j, i), h⟩) : Face))
      fun x x' hxx' => congrArg Prod.fst hxx')).neg
    rw [neg_zero] at h1
    rw [e]
    exact h1

theorem tendsto_green_sub (y : SiteZ4) :
    Tendsto (fun w : SiteZ4 => green (w - y)) cofinite (𝓝 0) :=
  tendsto_green_cofinite.comp (Function.Injective.tendsto_cofinite sub_left_injective)

/-! ## The two-form of a basis vector -/

/-- The value at the base point of the two-form of a basis vector. -/
def cst (y : SiteZ4) (a : Plane) (κ j : Fin 4) : ℝ := val (basis (y, a)) κ j y

/-- The unit function at `y`. -/
def delta (y x : SiteZ4) : ℝ := if x = y then 1 else 0

theorem val_basis_of_ne {y x : SiteZ4} (hxy : x ≠ y) (a : Plane) (κ j : Fin 4) :
    val (basis (y, a)) κ j x = 0 := by
  unfold val blade
  split_ifs with h1 h2
  · rw [basis_dot, basis_apply, ite_eq_right]
    intro h
    exact hxy (congrArg Prod.fst h)
  · rw [inner_neg_left, basis_dot, basis_apply, ite_eq_right, neg_zero]
    intro h
    exact hxy (congrArg Prod.fst h)
  · exact inner_zero_left _

theorem val_basis_eq (y : SiteZ4) (a : Plane) (κ j : Fin 4) (x : SiteZ4) :
    val (basis (y, a)) κ j x = cst y a κ j * delta y x := by
  unfold delta cst
  by_cases hxy : x = y
  · rw [ite_eq_left hxy, mul_one, hxy]
  · rw [ite_eq_right hxy, mul_zero]
    exact val_basis_of_ne hxy a κ j

theorem cst_eq (y : SiteZ4) (a₁ a₂ : Fin 4) (h : a₁ < a₂) (κ j : Fin 4) :
    cst y ⟨(a₁, a₂), h⟩ κ j =
      (if κ = a₁ ∧ j = a₂ then 1 else 0) - (if κ = a₂ ∧ j = a₁ then 1 else 0) := by
  rcases lt_trichotomy κ j with h1 | h1 | h1
  · have e1 : val (basis (y, ⟨(a₁, a₂), h⟩)) κ j y = if κ = a₁ ∧ j = a₂ then 1 else 0 := by
      rw [val_forward _ h1, basis_apply]
      by_cases hc : κ = a₁ ∧ j = a₂
      · obtain ⟨rfl, rfl⟩ := hc
        simp
      · rw [ite_eq_right hc, ite_eq_right]
        intro heq
        apply hc
        have h2 := congrArg (fun p : Face => p.2.1) heq
        exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have e2 : ¬(κ = a₂ ∧ j = a₁) := by
      rintro ⟨rfl, rfl⟩
      exact absurd h1 (not_lt.mpr h.le)
    unfold cst
    rw [e1, ite_eq_right e2, sub_zero]
  · subst h1
    have hz : val (basis (y, ⟨(a₁, a₂), h⟩)) κ κ y = 0 := by
      have h2 := val_skew (basis (y, ⟨(a₁, a₂), h⟩)) κ κ y
      linarith
    have e1 : ¬(κ = a₁ ∧ κ = a₂) := by
      rintro ⟨h3, h4⟩
      exact absurd (h3.symm.trans h4) (ne_of_lt h)
    have e2 : ¬(κ = a₂ ∧ κ = a₁) := fun h' => e1 ⟨h'.2, h'.1⟩
    unfold cst
    rw [hz, ite_eq_right e1, ite_eq_right e2, sub_zero]
  · have e1 : val (basis (y, ⟨(a₁, a₂), h⟩)) κ j y =
        -(if j = a₁ ∧ κ = a₂ then 1 else 0) := by
      rw [val_skew, val_forward _ h1, basis_apply]
      congr 1
      by_cases hc : j = a₁ ∧ κ = a₂
      · obtain ⟨rfl, rfl⟩ := hc
        simp
      · rw [ite_eq_right hc, ite_eq_right]
        intro heq
        apply hc
        have h2 := congrArg (fun p : Face => p.2.1) heq
        exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have e2 : ¬(κ = a₁ ∧ j = a₂) := by
      rintro ⟨rfl, rfl⟩
      exact absurd h1 (not_lt.mpr h.le)
    have e3 : (if j = a₁ ∧ κ = a₂ then (1 : ℝ) else 0) =
        if κ = a₂ ∧ j = a₁ then 1 else 0 := by
      by_cases hc : j = a₁ ∧ κ = a₂
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.2, hc.1⟩]
      · rw [ite_eq_right hc, ite_eq_right fun h' => hc ⟨h'.2, h'.1⟩]
    unfold cst
    rw [e1, ite_eq_right e2, zero_sub, e3]

theorem source_eq (y : SiteZ4) (a : Plane) (μ ν : Fin 4) (x : SiteZ4) :
    fwdDiffZ4 μ (coDerivZ4 (val (basis (y, a))) ν) x -
      fwdDiffZ4 ν (coDerivZ4 (val (basis (y, a))) μ) x =
      lop (cst y a) μ ν (delta y) x := by
  have hc : ∀ (j : Fin 4) (z : SiteZ4), coDerivZ4 (val (basis (y, a))) j z =
      -∑ κ : Fin 4, cst y a κ j * (delta y z - delta y (unshiftZ4 z κ)) := by
    intro j z
    unfold coDerivZ4 bwdDiffZ4
    congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [val_basis_eq, val_basis_eq]
    ring
  have h1 : ∀ i j : Fin 4, fwdDiffZ4 i (coDerivZ4 (val (basis (y, a))) j) x =
      -∑ κ : Fin 4, cst y a κ j * dd i κ (delta y) x := by
    intro i j
    unfold fwdDiffZ4
    rw [hc, hc, neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ => ?_
    unfold dd
    ring
  rw [h1, h1]
  unfold lop
  ring

/-! ## The entries of the projection -/

/-- The candidate of an entry: the operator applied to the Green function with pole at `y`. -/
def wcand (y : SiteZ4) (a : Plane) (μ ν : Fin 4) (x : SiteZ4) : ℝ :=
  lop (cst y a) μ ν (fun z => green (z - y)) x

theorem lapZ4_green_sub (y z : SiteZ4) :
    lapZ4 (fun w => green (w - y)) z = -(delta y z) := by
  rw [lapZ4_comp_sub]
  have h := neg_lapZ4_green (z - y)
  by_cases hzy : z = y
  · have hz : z - y = 0 := sub_eq_zero.mpr hzy
    rw [delta, ite_eq_left hzy]
    rw [ite_eq_left hz] at h
    linarith
  · have hz : z - y ≠ 0 := fun h0 => hzy (sub_eq_zero.mp h0)
    rw [delta, ite_eq_right hzy]
    rw [ite_eq_right hz] at h
    linarith

/-- THE ENTRIES of the lattice projection, in the coordinates `val`. -/
theorem val_globalProj_basis (y : SiteZ4) (a : Plane) (μ ν : Fin 4) (x : SiteZ4) :
    val (globalProj (basis (y, a))) μ ν x = wcand y a μ ν x := by
  have hlapP : ∀ z, lapZ4 (val (globalProj (basis (y, a))) μ ν) z =
      -(lop (cst y a) μ ν (delta y) z) := by
    intro z
    have hW := weitzenbock_skewTwoFormZ4 (val (globalProj (basis (y, a))))
      (fun i j => val_skew (globalProj (basis (y, a))) j i) μ ν z
    have hc := closed_iff.mp (global_mem (basis (y, a)))
    have hd := global_div (basis (y, a))
    have hB : (∑ κ : Fin 4,
        bwdDiffZ4 κ (bianchiDefectZ4 (val (globalProj (basis (y, a)))) κ μ ν) z) = 0 := by
      refine Finset.sum_eq_zero fun κ _ => ?_
      unfold bwdDiffZ4
      rw [hc, hc, sub_self]
    have hF : ∀ i j : Fin 4,
        fwdDiffZ4 i (coDerivZ4 (val (globalProj (basis (y, a)))) j) z =
          fwdDiffZ4 i (coDerivZ4 (val (basis (y, a))) j) z := by
      intro i j
      unfold fwdDiffZ4
      rw [hd, hd]
    rw [hB, sub_zero, hF, hF, source_eq] at hW
    linarith
  have hlapW : ∀ z, lapZ4 (wcand y a μ ν) z = -(lop (cst y a) μ ν (delta y) z) := by
    intro z
    have e : wcand y a μ ν = lop (cst y a) μ ν (fun w => green (w - y)) := rfl
    have e2 : lapZ4 (fun w => green (w - y)) = fun w => -(delta y w) := by
      funext w
      exact lapZ4_green_sub y w
    rw [e, lapZ4_lop, e2, lop_neg]
  have hu : ∀ z, lapZ4
      (fun w => val (globalProj (basis (y, a))) μ ν w - wcand y a μ ν w) z = 0 := by
    intro z
    have e := lapZ4_sub (val (globalProj (basis (y, a))) μ ν) (wcand y a μ ν) z
    rw [e, hlapP, hlapW, sub_self]
  have ht : Tendsto
      (fun w => val (globalProj (basis (y, a))) μ ν w - wcand y a μ ν w) cofinite (𝓝 0) := by
    have h1 := tendsto_val (globalProj (basis (y, a))) μ ν
    have h2 : Tendsto (fun w => wcand y a μ ν w) cofinite (𝓝 0) :=
      tendsto_lop (cst y a) μ ν (tendsto_green_sub y)
    have h := h1.sub h2
    rwa [sub_zero] at h
  have h := eq_zero_of_lapZ4_eq_zero hu ht x
  linarith

/-- THE ENTRIES of the lattice projection are second differences of the Green function. -/
theorem globalProj_basis_apply (y : SiteZ4) (a b : Plane) (x : SiteZ4) :
    globalProj (basis (y, a)) (x, b) = wcand y a b.1.1 b.1.2 x := by
  rw [← val_plane (globalProj (basis (y, a))) b x, val_globalProj_basis]

/-- The candidate with its sums written out. -/
theorem wcand_eq (y : SiteZ4) (a₁ a₂ : Fin 4) (h : a₁ < a₂) (μ ν : Fin 4) (x : SiteZ4) :
    wcand y ⟨(a₁, a₂), h⟩ μ ν x =
      (if μ = a₂ then dd ν a₁ (fun z => green (z - y)) x else 0) -
        (if μ = a₁ then dd ν a₂ (fun z => green (z - y)) x else 0) -
        (if ν = a₂ then dd μ a₁ (fun z => green (z - y)) x else 0) +
        (if ν = a₁ then dd μ a₂ (fun z => green (z - y)) x else 0) := by
  have hsum : ∀ (j : Fin 4) (g : Fin 4 → ℝ),
      ∑ κ : Fin 4, cst y ⟨(a₁, a₂), h⟩ κ j * g κ =
        (if j = a₂ then g a₁ else 0) - (if j = a₁ then g a₂ else 0) := by
    intro j g
    have e : ∀ κ : Fin 4, cst y ⟨(a₁, a₂), h⟩ κ j * g κ =
        (if κ = a₁ then (if j = a₂ then g κ else 0) else 0) -
          (if κ = a₂ then (if j = a₁ then g κ else 0) else 0) := by
      intro κ
      rw [cst_eq, sub_mul]
      congr 1
      · by_cases h1 : κ = a₁
        · by_cases h2 : j = a₂
          · rw [ite_eq_left (And.intro h1 h2), ite_eq_left h1, ite_eq_left h2, one_mul]
          · rw [ite_eq_right (fun hc : κ = a₁ ∧ j = a₂ => h2 hc.2), ite_eq_left h1,
              ite_eq_right h2, zero_mul]
        · rw [ite_eq_right (fun hc : κ = a₁ ∧ j = a₂ => h1 hc.1), ite_eq_right h1, zero_mul]
      · by_cases h3 : κ = a₂
        · by_cases h4 : j = a₁
          · rw [ite_eq_left (And.intro h3 h4), ite_eq_left h3, ite_eq_left h4, one_mul]
          · rw [ite_eq_right (fun hc : κ = a₂ ∧ j = a₁ => h4 hc.2), ite_eq_left h3,
              ite_eq_right h4, zero_mul]
        · rw [ite_eq_right (fun hc : κ = a₂ ∧ j = a₁ => h3 hc.1), ite_eq_right h3, zero_mul]
    rw [Finset.sum_congr rfl fun κ _ => e κ, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ a₁, Finset.sum_ite_eq' Finset.univ a₂]
    simp
  unfold wcand lop
  rw [hsum μ, hsum ν]
  ring

end

end Aperanton.EntriesOfTheLatticeProjectionAsSecondDifferencesOfTheGreenFunction4D
