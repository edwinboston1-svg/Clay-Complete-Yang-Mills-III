/-
  Aperanton/DressedDobrushinColdBase4D.lean -- DRESSED DOBRUSHIN COLD BASE IN 4D:
  SYMANZIK `1 × 2` RECTANGULAR + FINITE-RANGE `r₀` POLYMER PATCH INTERDEPENDENCE ROWS,
  SPLIT-TORUS LEVEL COMPARISON AT ALL INTEGER SIDES `L ≥ 128 r₀²` (`L ≥ 512` AT `r₀ = 2`),
  AND `GradedBridgeReduction4D` COLD BASE CLASSES (`SU(2)`, `Spin(4k)` DIRAC, `E_8`).

  Serves: DOCS/III-LATTICE-DRESSED-DOBRUSHIN-COLD-BASE-4D-PREREGISTRATION.md
          (staked at ea1571cf84, Section 4 addendum at 0389a1b85d, strictly before code).

  SUMMARY OF SECTIONS (`DDB1`–`DDB6`):
  - `DDB1`: Exact `1 × 2` Symanzik rectangle boundary geometry on `Site4D N` (`6` distinct boundary
    links per rectangle, `18` staple rectangles per link, `≤ 90` neighbor incidences for
    `∀ μ, 3 ≤ N μ`,
    paired with the two-sided collapse witness on `cube4 2` where `(x + 2 e_μ, ν) = (x, ν)`
    drops the
    boundary size to `5` and link incidence to `15`).
  - `DDB2`: Torus-independent finite-range `r₀` patch potential `localPatchAction4D Φ`, continuity,
    `shiftConfig` translation invariance, and patch coordinate injectivity (`∀ μ, r₀ < N μ`).
  - `DDB3`: Dressed one-link Dobrushin interdependence rows (`Measure.Interdep (probHaar G)`) under
    BOTH supremum oscillation tilt (`dressed_interdep_tilt`, via `DW3` `tv_cond_le_of_ratio`) and
    Schur `L²` character norm (`dressed_interdep_l2_schur`, via
    `SchurOneLinkRow4D.tilt_l1_le_of_l2`),
    yielding the `N`-independent row sum `18 c_p + 90 c_r + (r₀ + 1)^4 ∑_i d_Φ i`.
  - `DDB4`: Measure-preserving split-torus equivalence `splitConfigEquiv`, exact Gibbs
    first-marginal
    identity `gibbs_splitWeight_fst`, circle-distance coarse level `torusCircleLev L r₀` centered at
    `t₀ = L / 2` (`rangeOne_dressedLinkC_torusCircleLev`), and interior moat zero-discrepancy
    `discrep_dressed_full_vs_split` (`r₀ ≤ linkTime e` and `linkTime e + r₀ < L`).
  - `DDB5`: Direct split-torus `Measure.comparison_level` +
    `tilted_bulk_sum_cancels_of_shift_invariant` + `dressedSwapDefect4D_to_wilson_tilted_le`
    at `β_base = 0`, proving `|dressedSwapDefect4D| ≤ 1 / 160`
    for every integer `L ≥ 128 * r₀ ^ 2` (`L ≥ 512` at `r₀ = 2`, both even and odd `L`, `d`-uniform,
    and real `β, c_rect` of arbitrary sign including negative Lüscher–Weisz `c_rect < 0`), plus
    wrapping polymer remainder `dressedSwapDefect4D_add_wrap_le`
    (`1 / 160 + 4 * (1 / 640) = 1 / 80`).
  - `DDB6`: `GradedBridgeReduction4D` (`BoxPair`, `SideTheory`, `ColdAt`) weld
    (`DressedTiltColdClass`, `DressedSchurColdClass`) and concrete `L = 512` landmarks for
    `SU(2)`, reducible chiral `Spin(4k)`
    Dirac carrier `spin4kDiracFaithfulCarrier`, and `E_8` (`d = 248` Schur ball `|β| ≤ 1 / 2976`,
    `|c_rect| ≤ 1 / 8928`).

  CLASSICAL ATTRIBUTION (`W = 0`):
  Dobrushin's uniqueness / comparison criterion (1968), Kotecký–Preiss cluster bounds (1986),
  Lüscher–Weisz `1 × 2` Symanzik rectangular improvement (1985), and compact group Schur character
  orthogonality are classical (`W = 0`); only the machine-checked 4D dressed torus geometry,
  split-moat
  level comparison, and `GradedBridgeReduction4D` weld are earned here.

  WHAT IS NOT PROVED (LAW 51 CANDOR):
  Sections `DDB1`–`DDB5` hold for every compact topological group `G` (including `U(1)`) and
  establish a strong-coupling dressed cold base (`α ≤ 1 / 2`) — NOT ultraviolet asymptotic
  freedom or `(UNB)` by
  themselves. Completing `(UNB)` requires the multi-scale UV renormalization descent of Stages 2–6.
  The four-dimensional continuum Yang–Mills mass gap is not proved here.
  Zero `sorry`, zero added axioms, zero `native_decide` on unbounded claims.
-/
import Aperanton.KoteckyPreissSymanzikDress4D
import Aperanton.OneLinkDobrushinColdWindow4D
import Aperanton.SchurOneLinkRow4D
import Aperanton.FineFibreGaussianShift4D
import Aperanton.GradedBridgeReduction4D
import Aperanton.CompactSimpleGaugeData4D

set_option linter.style.header false
set_option autoImplicit false

open MeasureTheory

namespace Aperanton.DressedDobrushinColdBase4D

noncomputable section

open Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.Peristrophe
open Aperanton.LatticeStressSliceAndWard4D
open Aperanton.LinkForceSchwingerDyson4D
open Aperanton.OneLinkDobrushinColdWindow4D
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.SchurOneLinkRow4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.PolymerSoftBlockAndCovariantWalsh4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieSharpRateAndE8Group4D

/-! ## Section 1 (`DDB1`): `1 × 2` Symanzik Rectangle Boundary & Incidence Geometry -/

/-- Index type of oriented `1 × 2` rectangles `(x, μ, ν)` (`μ ≠ ν`) matching `symanzikRectAction4D`:
    long side `2 e_μ` and short side `e_ν` based at `x : Site4D N` (`12` per site). -/
abbrev Rect1x2_4D (N : Fin 4 → ℕ) : Type :=
  Site4D N × { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 }

/-- The `6` boundary links read by `rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2`. -/
def rectBoundary {N : Fin 4 → ℕ} (r : Rect1x2_4D N) : Finset (Link4D N) :=
  let x := r.1
  let μ := r.2.1.1
  let ν := r.2.1.2
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  {(x, μ), (x_μ, μ), (x_2μ, ν), (x_νμ, μ), (x_ν, μ), (x, ν)}

lemma card_orderedDistinctAxes4D :
    Fintype.card { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 } = 12 := by
  decide

/-- Re-indexing `symanzikRectAction4D` as a single sum over `Rect1x2_4D N`. -/
theorem symanzikRectAction4D_eq_sum_rect1x2 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (U : Link4D N → G) :
    symanzikRectAction4D s U =
      ∑ r : Rect1x2_4D N, s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2) := by
  unfold symanzikRectAction4D
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsig : (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)) =
      ∑ p ∈ Finset.univ.sigma (fun μ : Fin 4 ↦ Finset.univ.erase μ),
        s (rect1x2Holonomy4D U x p.1 p.2) :=
    Finset.sum_sigma' Finset.univ (fun μ : Fin 4 ↦ Finset.univ.erase μ)
      (fun μ ν ↦ s (rect1x2Holonomy4D U x μ ν))
  rw [hsig]
  refine Finset.sum_nbij'
    (fun p : Σ _ : Fin 4, Fin 4 ↦
      if h : p.1 ≠ p.2 then (⟨(p.1, p.2), h⟩ : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 })
      else ⟨(0, 1), by decide⟩)
    (fun q : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 } ↦ ⟨q.1.1, q.1.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun q _ ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ _⟩⟩)
    (fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm
      simp [hne])
    (fun q _ ↦ by
      ext <;> simp [q.2])
    (fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm
      simp [hne])

/-- Updating a link outside `rectBoundary r` leaves `rect1x2Holonomy4D` unchanged. -/
lemma rect1x2Holonomy4D_update_of_not_mem {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) {e : Link4D N} {r : Rect1x2_4D N}
    (h : e ∉ rectBoundary r) (g : G) :
    rect1x2Holonomy4D (Function.update U e g) r.1 r.2.1.1 r.2.1.2 =
      rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2 := by
  unfold rectBoundary at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold rect1x2Holonomy4D
  dsimp only
  rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
    Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4),
    Function.update_of_ne (Ne.symm h5), Function.update_of_ne (Ne.symm h6)]

/-- Every `1 × 2` rectangle boundary has cardinality at most `6` on any torus `N`. -/
lemma card_rectBoundary_le_six {N : Fin 4 → ℕ} (r : Rect1x2_4D N) :
    (rectBoundary r).card ≤ 6 := by
  unfold rectBoundary
  dsimp only
  have c1 := Finset.card_insert_le (r.1, r.2.1.1)
    {(shiftSite4D r.1 r.2.1.1, r.2.1.1),
     (shiftSite4D (shiftSite4D r.1 r.2.1.1) r.2.1.1, r.2.1.2),
     (shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1, r.2.1.1),
     (shiftSite4D r.1 r.2.1.2, r.2.1.1), (r.1, r.2.1.2)}
  have c2 := Finset.card_insert_le (shiftSite4D r.1 r.2.1.1, r.2.1.1)
    {(shiftSite4D (shiftSite4D r.1 r.2.1.1) r.2.1.1, r.2.1.2),
     (shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1, r.2.1.1),
     (shiftSite4D r.1 r.2.1.2, r.2.1.1), (r.1, r.2.1.2)}
  have c3 := Finset.card_insert_le (shiftSite4D (shiftSite4D r.1 r.2.1.1) r.2.1.1, r.2.1.2)
    {(shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1, r.2.1.1),
     (shiftSite4D r.1 r.2.1.2, r.2.1.1), (r.1, r.2.1.2)}
  have c4 := Finset.card_insert_le (shiftSite4D (shiftSite4D r.1 r.2.1.2) r.2.1.1, r.2.1.1)
    {(shiftSite4D r.1 r.2.1.2, r.2.1.1), (r.1, r.2.1.2)}
  have c5 := Finset.card_insert_le (shiftSite4D r.1 r.2.1.2, r.2.1.1) {(r.1, r.2.1.2)}
  rw [Finset.card_singleton] at c5
  omega

lemma zmod_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n), ZMod.val_zero] at hv
  omega

lemma zmod_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h2 : ((2 : ℕ) : ZMod n) = (2 : ZMod n) := Nat.cast_two
  rw [← h2, ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_zero] at hv
  omega

lemma shiftSite4D_eq_add_single {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D x μ = x + Pi.single μ 1 := by
  funext ρ
  by_cases h : ρ = μ
  · subst h; simp [shiftSite4D]
  · simp [shiftSite4D, h]

lemma shiftSite4D_twice {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) :
    shiftSite4D (shiftSite4D x μ) μ = x + Pi.single μ 2 := by
  rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_assoc, ← Pi.single_add]
  norm_num

lemma add_single_ne_self {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4)
    {a : ZMod (N μ)} (ha : a ≠ 0) : x + Pi.single μ a ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp only [Pi.add_apply, Pi.single_eq_same, add_eq_left] at hμ
  exact ha hμ

lemma sub_single_ne_self {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4)
    {a : ZMod (N μ)} (ha : a ≠ 0) : x - Pi.single μ a ≠ x := by
  intro h
  have hμ := congrFun h μ
  simp only [Pi.sub_apply, Pi.single_eq_same, sub_eq_self] at hμ
  exact ha hμ

/-- **DDB1a (`card_rectBoundary_eq_six`):**
    When every torus side satisfies `3 ≤ N μ`, all `6` links of `rectBoundary r` are
    pairwise distinct. -/
theorem card_rectBoundary_eq_six {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (r : Rect1x2_4D N) :
    (rectBoundary r).card = 6 := by
  rcases r with ⟨x, ⟨⟨μ, ν⟩, hne⟩⟩
  have hne' : μ ≠ ν := hne
  have h1μ : (1 : ZMod (N μ)) ≠ 0 := zmod_one_ne_zero (by have := hN3 μ; omega)
  have h2μ : (2 : ZMod (N μ)) ≠ 0 := zmod_two_ne_zero (hN3 μ)
  have h1ν : (1 : ZMod (N ν)) ≠ 0 := zmod_one_ne_zero (by have := hN3 ν; omega)
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  have hx_μ_ν : x_μ ν = x ν := by
    change shiftSite4D x μ ν = x ν
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero]
  have hx_ν_ν : x_ν ν = x ν + 1 := by
    change shiftSite4D x ν ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_same]
  have hx_νμ_ν : x_νμ ν = x ν + 1 := by
    change shiftSite4D x_ν μ ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero, hx_ν_ν]
  have h12 : ((x, μ) : Link4D N) ≠ (x_μ, μ) := fun h ↦ by
    have hs : shiftSite4D x μ = x := (Prod.ext_iff.mp h).1.symm
    rw [shiftSite4D_eq_add_single] at hs
    exact add_single_ne_self x μ h1μ hs
  have h13 : ((x, μ) : Link4D N) ≠ (x_2μ, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h14 : ((x, μ) : Link4D N) ≠ (x_νμ, μ) := fun h ↦ by
    have hs : x ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_νμ_ν, left_eq_add] at hs
    exact h1ν hs
  have h15 : ((x, μ) : Link4D N) ≠ (x_ν, μ) := fun h ↦ by
    have hs : x ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_ν_ν, left_eq_add] at hs
    exact h1ν hs
  have h16 : ((x, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h23 : ((x_μ, μ) : Link4D N) ≠ (x_2μ, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h24 : ((x_μ, μ) : Link4D N) ≠ (x_νμ, μ) := fun h ↦ by
    have hs : x_μ ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_νμ_ν, left_eq_add] at hs
    exact h1ν hs
  have h25 : ((x_μ, μ) : Link4D N) ≠ (x_ν, μ) := fun h ↦ by
    have hs : x_μ ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_ν_ν, left_eq_add] at hs
    exact h1ν hs
  have h26 : ((x_μ, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h34 : ((x_2μ, ν) : Link4D N) ≠ (x_νμ, μ) := fun h ↦ hne'.symm (Prod.ext_iff.mp h).2
  have h35 : ((x_2μ, ν) : Link4D N) ≠ (x_ν, μ) := fun h ↦ hne'.symm (Prod.ext_iff.mp h).2
  have h36 : ((x_2μ, ν) : Link4D N) ≠ (x, ν) := fun h ↦ by
    have hs : shiftSite4D (shiftSite4D x μ) μ = x := (Prod.ext_iff.mp h).1
    rw [shiftSite4D_twice] at hs
    exact add_single_ne_self x μ h2μ hs
  have h45 : ((x_νμ, μ) : Link4D N) ≠ (x_ν, μ) := fun h ↦ by
    have hs : shiftSite4D x_ν μ = x_ν := (Prod.ext_iff.mp h).1
    rw [shiftSite4D_eq_add_single] at hs
    exact add_single_ne_self x_ν μ h1μ hs
  have h46 : ((x_νμ, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h56 : ((x_ν, μ) : Link4D N) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  unfold rectBoundary
  dsimp only
  rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h12, h13, h14, h15, h16⟩),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h23, h24, h25, h26⟩),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h34, h35, h36⟩),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h45, h46⟩),
      Finset.card_insert_of_notMem
        (by simp only [Finset.mem_singleton]; exact h56),
      Finset.card_singleton]

/-- **DDB1b (`card_rectBoundary_eq_five_cube4_two` — Sharpness Witness at Side `2`):**
    On `cube4 2`, `(2 : ZMod 2) = 0`, so `shiftSite4D (shiftSite4D x μ) μ = x` and the two
    short-side
    links `(x_2μ, ν)` and `(x, ν)` coincide, dropping `(rectBoundary r).card` from `6` to `5`. -/
theorem card_rectBoundary_eq_five_cube4_two (r : Rect1x2_4D (cube4 2)) :
    (rectBoundary r).card = 5 := by
  rcases r with ⟨x, ⟨⟨μ, ν⟩, hne⟩⟩
  have hne' : μ ≠ ν := hne
  have h1 : ∀ ρ : Fin 4, (1 : ZMod (cube4 2 ρ)) ≠ 0 := fun ρ ↦
    zmod_one_ne_zero (by change 2 ≤ 2; exact le_rfl)
  have h2zero : (2 : ZMod (cube4 2 μ)) = 0 := by
    change (2 : ZMod 2) = 0
    decide
  have hx2 : shiftSite4D (shiftSite4D x μ) μ = x := by
    rw [shiftSite4D_twice, h2zero, Pi.single_zero, add_zero]
  let x_μ := shiftSite4D x μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  have hx_μ_ν : x_μ ν = x ν := by
    change shiftSite4D x μ ν = x ν
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero]
  have hx_ν_ν : x_ν ν = x ν + 1 := by
    change shiftSite4D x ν ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_same]
  have hx_νμ_ν : x_νμ ν = x ν + 1 := by
    change shiftSite4D x_ν μ ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero, hx_ν_ν]
  have h12 : ((x, μ) : Link4D (cube4 2)) ≠ (x_μ, μ) := fun h ↦ by
    have hs : shiftSite4D x μ = x := (Prod.ext_iff.mp h).1.symm
    rw [shiftSite4D_eq_add_single] at hs
    exact add_single_ne_self x μ (h1 μ) hs
  have h14 : ((x, μ) : Link4D (cube4 2)) ≠ (x_νμ, μ) := fun h ↦ by
    have hs : x ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_νμ_ν, left_eq_add] at hs
    exact h1 ν hs
  have h15 : ((x, μ) : Link4D (cube4 2)) ≠ (x_ν, μ) := fun h ↦ by
    have hs : x ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_ν_ν, left_eq_add] at hs
    exact h1 ν hs
  have h16 : ((x, μ) : Link4D (cube4 2)) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h24 : ((x_μ, μ) : Link4D (cube4 2)) ≠ (x_νμ, μ) := fun h ↦ by
    have hs : x_μ ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_νμ_ν, left_eq_add] at hs
    exact h1 ν hs
  have h25 : ((x_μ, μ) : Link4D (cube4 2)) ≠ (x_ν, μ) := fun h ↦ by
    have hs : x_μ ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_ν_ν, left_eq_add] at hs
    exact h1 ν hs
  have h26 : ((x_μ, μ) : Link4D (cube4 2)) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h45 : ((x_νμ, μ) : Link4D (cube4 2)) ≠ (x_ν, μ) := fun h ↦ by
    have hs : shiftSite4D x_ν μ = x_ν := (Prod.ext_iff.mp h).1
    rw [shiftSite4D_eq_add_single] at hs
    exact add_single_ne_self x_ν μ (h1 μ) hs
  have h46 : ((x_νμ, μ) : Link4D (cube4 2)) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h56 : ((x_ν, μ) : Link4D (cube4 2)) ≠ (x, ν) := fun h ↦ hne' (Prod.ext_iff.mp h).2
  unfold rectBoundary
  dsimp only
  rw [hx2,
    Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h12, h16, h14, h15, h16⟩),
    Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h26, h24, h25, h26⟩),
    Finset.insert_eq_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
    Finset.card_insert_of_notMem
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h45, h46⟩),
    Finset.card_insert_of_notMem
      (by simp only [Finset.mem_singleton]; exact h56),
    Finset.card_singleton]

/-- Explicit parameterization of the `18` (`3 × (4 + 2)`) oriented `1 × 2` rectangles
    incident to `e₀`. -/
private def stapleRectOf {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (idx : { ν : Fin 4 // ν ≠ e₀.2 } × (Fin 4 ⊕ Bool)) : Rect1x2_4D N :=
  match idx.2 with
  | Sum.inl k =>
    let base : Site4D N :=
      match k with
      | ⟨0, _⟩ => e₀.1
      | ⟨1, _⟩ => e₀.1 - Pi.single e₀.2 1
      | ⟨2, _⟩ => e₀.1 - Pi.single idx.1.1 1 - Pi.single e₀.2 1
      | ⟨3, _⟩ => e₀.1 - Pi.single idx.1.1 1
    (base, ⟨(e₀.2, idx.1.1), idx.1.2.symm⟩)
  | Sum.inr b =>
    let base : Site4D N := if b then e₀.1 - Pi.single idx.1.1 2 else e₀.1
    (base, ⟨(idx.1.1, e₀.2), idx.1.2⟩)

private lemma card_other_axes (μ₀ : Fin 4) :
    Fintype.card { ν : Fin 4 // ν ≠ μ₀ } = 3 := by
  fin_cases μ₀ <;> decide

private lemma stapleRectOf_mem {N : Fin 4 → ℕ} (e₀ : Link4D N)
    (idx : { ν : Fin 4 // ν ≠ e₀.2 } × (Fin 4 ⊕ Bool)) :
    e₀ ∈ rectBoundary (stapleRectOf e₀ idx) := by
  rcases e₀ with ⟨x₀, μ₀⟩
  rcases idx with ⟨⟨ν, hν⟩, s⟩
  unfold rectBoundary stapleRectOf
  rcases s with k | b
  · fin_cases k
    · simp
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; left
      refine Prod.ext ?_ rfl
      rw [shiftSite4D_eq_add_single, sub_add_cancel]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; right; left
      refine Prod.ext ?_ rfl
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
      abel_nf
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; right; right; left
      refine Prod.ext ?_ rfl
      rw [shiftSite4D_eq_add_single]
      ext ρ
      by_cases hρν : ρ = ν
      · subst hρν; simp
      · simp [Pi.single_eq_of_ne hρν]
  · cases b
    · simp
    · simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      right; right; left
      refine Prod.ext ?_ rfl
      rw [shiftSite4D_twice, sub_add_cancel]

private lemma exists_stapleRectOf_eq {N : Fin 4 → ℕ} {e₀ : Link4D N} {r : Rect1x2_4D N}
    (hr : e₀ ∈ rectBoundary r) :
    ∃ idx : { ν : Fin 4 // ν ≠ e₀.2 } × (Fin 4 ⊕ Bool), stapleRectOf e₀ idx = r := by
  rcases e₀ with ⟨x₀, α⟩
  rcases r with ⟨x, ⟨⟨μ, ν⟩, hne⟩⟩
  unfold rectBoundary at hr
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(⟨ν, hne.symm⟩, Sum.inl ⟨0, by decide⟩), rfl⟩
  · refine ⟨(⟨ν, hne.symm⟩, Sum.inl ⟨1, by decide⟩), ?_⟩
    refine Prod.ext ?_ rfl
    change x₀ - Pi.single α 1 = x
    rw [hx, shiftSite4D_eq_add_single, add_sub_cancel_right]
  · refine ⟨(⟨μ, hne⟩, Sum.inr true), ?_⟩
    refine Prod.ext ?_ rfl
    change x₀ - Pi.single μ 2 = x
    rw [hx, shiftSite4D_twice, add_sub_cancel_right]
  · refine ⟨(⟨ν, hne.symm⟩, Sum.inl ⟨2, by decide⟩), ?_⟩
    refine Prod.ext ?_ rfl
    change x₀ - Pi.single ν 1 - Pi.single α 1 = x
    rw [hx, shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
    abel_nf
  · refine ⟨(⟨ν, hne.symm⟩, Sum.inl ⟨3, by decide⟩), ?_⟩
    refine Prod.ext ?_ rfl
    change x₀ - Pi.single ν 1 = x
    rw [hx, shiftSite4D_eq_add_single, add_sub_cancel_right]
  · exact ⟨(⟨μ, hne⟩, Sum.inr false), rfl⟩

private lemma stapleRectOf_inl_injective {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN2 : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    {ν₁ ν₂ : { ν : Fin 4 // ν ≠ e₀.2 }} {k₁ k₂ : Fin 4}
    (heq : stapleRectOf e₀ (ν₁, Sum.inl k₁) = stapleRectOf e₀ (ν₂, Sum.inl k₂)) :
    ν₁ = ν₂ ∧ k₁ = k₂ := by
  rcases ν₁ with ⟨ν₁, hν₁⟩
  rcases ν₂ with ⟨ν₂, hν₂⟩
  have haxes : (stapleRectOf e₀ (⟨ν₁, hν₁⟩, Sum.inl k₁)).2.1 =
      (stapleRectOf e₀ (⟨ν₂, hν₂⟩, Sum.inl k₂)).2.1 := congrArg (fun r ↦ r.2.1) heq
  have hbase : (stapleRectOf e₀ (⟨ν₁, hν₁⟩, Sum.inl k₁)).1 =
      (stapleRectOf e₀ (⟨ν₂, hν₂⟩, Sum.inl k₂)).1 := congrArg Prod.fst heq
  dsimp only [stapleRectOf] at haxes
  have hνeq : ν₁ = ν₂ := (Prod.ext_iff.mp haxes).2
  subst hνeq
  refine ⟨rfl, ?_⟩
  have h1μ : (1 : ZMod (N e₀.2)) ≠ 0 := zmod_one_ne_zero (hN2 e₀.2)
  have h1ν : (1 : ZMod (N ν₁)) ≠ 0 := zmod_one_ne_zero (hN2 ν₁)
  have hsingle_μν : (Pi.single e₀.2 1 : Site4D N) ν₁ = 0 := Pi.single_eq_of_ne hν₁ 1
  have hsingle_νμ : (Pi.single ν₁ 1 : Site4D N) e₀.2 = 0 := Pi.single_eq_of_ne hν₁.symm 1
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp only [stapleRectOf] at hbase
  · rfl
  · exfalso; exact sub_single_ne_self e₀.1 e₀.2 h1μ hbase.symm
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν.symm)
  · exfalso; exact sub_single_ne_self e₀.1 ν₁ h1ν hbase.symm
  · exfalso; exact sub_single_ne_self e₀.1 e₀.2 h1μ hbase
  · rfl
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν.symm)
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν.symm)
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν)
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν)
  · rfl
  · exfalso
    have hμ := congrFun hbase e₀.2
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_νμ, sub_zero] at hμ
    exact h1μ (sub_eq_self.mp hμ)
  · exfalso; exact sub_single_ne_self e₀.1 ν₁ h1ν hbase
  · exfalso
    have hν := congrFun hbase ν₁
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_μν, sub_zero] at hν
    exact h1ν (sub_eq_self.mp hν)
  · exfalso
    have hμ := congrFun hbase e₀.2
    simp only [Pi.sub_apply, Pi.single_eq_same, hsingle_νμ, sub_zero] at hμ
    exact h1μ (sub_eq_self.mp hμ.symm)
  · rfl

/-- **DDB1c (`card_filter_rectBoundary_eq_18`):**
    When every torus side satisfies `3 ≤ N μ`, every link `e₀` belongs to exactly `18` oriented
    `1 × 2` rectangles (`12` where `e₀` lies on a length-`2` side + `6` where `e₀` lies on a
    length-`1` side). -/
theorem card_filter_rectBoundary_eq_18 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (e₀ : Link4D N) :
    (Finset.univ.filter (fun r : Rect1x2_4D N ↦ e₀ ∈ rectBoundary r)).card = 18 := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN3 μ; omega
  have hinj : Function.Injective (stapleRectOf e₀) := by
    rintro ⟨ν₁, s₁⟩ ⟨ν₂, s₂⟩ heq
    rcases s₁ with k₁ | b₁ <;> rcases s₂ with k₂ | b₂
    · obtain ⟨rfl, rfl⟩ := stapleRectOf_inl_injective hN2 e₀ heq
      rfl
    · have haxes := congrArg (fun r ↦ r.2.1) heq
      dsimp only [stapleRectOf] at haxes
      exact absurd (Prod.ext_iff.mp haxes).1.symm ν₂.2
    · have haxes := congrArg (fun r ↦ r.2.1) heq
      dsimp only [stapleRectOf] at haxes
      exact absurd (Prod.ext_iff.mp haxes).1 ν₁.2
    · rcases ν₁ with ⟨ν₁, hν₁⟩
      rcases ν₂ with ⟨ν₂, hν₂⟩
      have haxes := congrArg (fun r ↦ r.2.1) heq
      have hbase := congrArg Prod.fst heq
      dsimp only [stapleRectOf] at haxes
      have hνeq : ν₁ = ν₂ := (Prod.ext_iff.mp haxes).1
      subst hνeq
      have h2ν : (2 : ZMod (N ν₁)) ≠ 0 := zmod_two_ne_zero (hN3 ν₁)
      cases b₁ <;> cases b₂ <;> dsimp only [stapleRectOf] at hbase
      · rfl
      · exfalso; exact sub_single_ne_self e₀.1 ν₁ h2ν hbase.symm
      · exfalso; exact sub_single_ne_self e₀.1 ν₁ h2ν hbase
      · rfl
  have himg : Finset.univ.image (stapleRectOf e₀) =
      Finset.univ.filter (fun r : Rect1x2_4D N ↦ e₀ ∈ rectBoundary r) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨idx, h⟩ ↦ h ▸ stapleRectOf_mem e₀ idx, exists_stapleRectOf_eq⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    card_other_axes, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]

/-- **DDB1d (`card_filter_rectBoundary_eq_15_cube4_two` — Sharpness Witness at Side `2`):**
    On `cube4 2`, the `3` short-side pairs `(x₀, ν)` and `(x₀ - 2 e_ν, ν)` collide, reducing the
    link-rectangle incidence count from `18` to `15`. -/
theorem card_filter_rectBoundary_eq_15_cube4_two (e₀ : Link4D (cube4 2)) :
    (Finset.univ.filter (fun r : Rect1x2_4D (cube4 2) ↦ e₀ ∈ rectBoundary r)).card = 15 := by
  let f : { ν : Fin 4 // ν ≠ e₀.2 } × (Fin 4 ⊕ Unit) → Rect1x2_4D (cube4 2) := fun idx ↦
    match idx.2 with
    | Sum.inl k => stapleRectOf e₀ (idx.1, Sum.inl k)
    | Sum.inr () => stapleRectOf e₀ (idx.1, Sum.inr false)
  have h2zero : ∀ ρ : Fin 4, (2 : ZMod (cube4 2 ρ)) = 0 := fun _ ↦ by
    change (2 : ZMod 2) = 0
    decide
  have hN2 : ∀ μ : Fin 4, 2 ≤ cube4 2 μ := fun _ ↦ le_rfl
  have hinj : Function.Injective f := by
    rintro ⟨ν₁, s₁⟩ ⟨ν₂, s₂⟩ heq
    rcases s₁ with k₁ | ⟨⟩ <;> rcases s₂ with k₂ | ⟨⟩
    · dsimp only [f] at heq
      obtain ⟨rfl, rfl⟩ := stapleRectOf_inl_injective hN2 e₀ heq
      rfl
    · have haxes := congrArg (fun r ↦ r.2.1) heq
      dsimp only [f, stapleRectOf] at haxes
      exact absurd (Prod.ext_iff.mp haxes).1.symm ν₂.2
    · have haxes := congrArg (fun r ↦ r.2.1) heq
      dsimp only [f, stapleRectOf] at haxes
      exact absurd (Prod.ext_iff.mp haxes).1 ν₁.2
    · rcases ν₁ with ⟨ν₁, hν₁⟩
      rcases ν₂ with ⟨ν₂, hν₂⟩
      have haxes := congrArg (fun r ↦ r.2.1) heq
      dsimp only [f, stapleRectOf] at haxes
      have hνeq : ν₁ = ν₂ := (Prod.ext_iff.mp haxes).1
      subst hνeq
      rfl
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun r : Rect1x2_4D (cube4 2) ↦ e₀ ∈ rectBoundary r) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ν, k | ⟨⟩⟩, rfl⟩
      · exact stapleRectOf_mem e₀ (ν, Sum.inl k)
      · exact stapleRectOf_mem e₀ (ν, Sum.inr false)
    · intro hr
      obtain ⟨⟨ν, k | b⟩, rfl⟩ := exists_stapleRectOf_eq hr
      · exact ⟨(ν, Sum.inl k), rfl⟩
      · refine ⟨(ν, Sum.inr ()), ?_⟩
        cases b
        · rfl
        · dsimp only [f, stapleRectOf]
          simp [h2zero ν.1]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    card_other_axes, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

/-- Number of oriented `1 × 2` rectangles containing both links `e` and `e'`. -/
def commonRect {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (e e' : Link4D N) : ℕ :=
  (Finset.univ.filter fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r ∧ e' ∈ rectBoundary r).card

/-- **DDB1e (`sum_commonRect_le_90`):**
    When every torus side satisfies `3 ≤ N μ`, summing `commonRect e e'` over all `e' ≠ e` is
    at most
    `18 * 5 = 90`. -/
theorem sum_commonRect_le_90 {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (e : Link4D N) :
    ∑ e' : Link4D N, (if e = e' then 0 else commonRect e e') ≤ 90 := by
  have h1 : ∀ e' : Link4D N, (if e = e' then 0 else commonRect e e') =
      ∑ r : Rect1x2_4D N,
        if e ∈ rectBoundary r ∧ e' ∈ (rectBoundary r).erase e then 1 else 0 := by
    intro e'
    by_cases h : e = e'
    · subst h; simp
    · simp only [h, ↓reduceIte]
      unfold commonRect
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun r _ ↦ if_congr ?_ rfl rfl
      exact and_congr_right fun _ ↦
        ⟨fun h2 ↦ Finset.mem_erase.mpr ⟨Ne.symm h, h2⟩, fun h2 ↦ (Finset.mem_erase.mp h2).2⟩
  rw [Finset.sum_congr rfl fun e' _ ↦ h1 e', Finset.sum_comm]
  have h2 : ∀ r : Rect1x2_4D N,
      (∑ e' : Link4D N,
        if e ∈ rectBoundary r ∧ e' ∈ (rectBoundary r).erase e then 1 else 0) ≤
      if r ∈ Finset.univ.filter (fun r' : Rect1x2_4D N ↦ e ∈ rectBoundary r') then 5 else 0 := by
    intro r
    by_cases hr : e ∈ rectBoundary r
    · have hmem : r ∈ Finset.univ.filter (fun r' : Rect1x2_4D N ↦ e ∈ rectBoundary r') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      have hsum : (∑ e' : Link4D N,
          if e ∈ rectBoundary r ∧ e' ∈ (rectBoundary r).erase e then 1 else 0) =
          ((rectBoundary r).erase e).card := by
        simp only [hr, true_and]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      have h6 := card_rectBoundary_le_six r
      have h5 : (if r ∈ Finset.univ.filter (fun r' : Rect1x2_4D N ↦ e ∈ rectBoundary r')
          then 5 else 0) = 5 := by simp only [hmem, ↓reduceIte]
      rw [hsum, Finset.card_erase_of_mem hr, h5]
      omega
    · have hsum : (∑ e' : Link4D N,
          if e ∈ rectBoundary r ∧ e' ∈ (rectBoundary r).erase e then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun e' _ ↦ by simp only [hr, false_and, ↓reduceIte]
      rw [hsum]
      split_ifs <;> omega
  have hS : (∑ r : Rect1x2_4D N,
      if r ∈ Finset.univ.filter (fun r' : Rect1x2_4D N ↦ e ∈ rectBoundary r') then 5 else 0) =
      (Finset.univ.filter (fun r' : Rect1x2_4D N ↦ e ∈ rectBoundary r')).card * 5 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
  refine le_trans (Finset.sum_le_sum fun r _ ↦ h2 r) (le_of_eq ?_)
  rw [hS, card_filter_rectBoundary_eq_18 hN3 e]


/-! ## Section 2 (`DDB2`): Torus-Independent Finite-Range `r₀` Patch Potentials -/

/-- Index of directed links inside a local hypercube `[0, r₀]^4` (`4 * (r₀ + 1)^4` links). -/
abbrev PatchLinkIdx (r₀ : ℕ) : Type := (Fin 4 → Fin (r₀ + 1)) × Fin 4

/-- Forward shift of `x : Site4D N` by local patch offset `u : Fin 4 → Fin (r₀ + 1)`. -/
def offsetSite4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (x : Site4D N) (u : Fin 4 → Fin (r₀ + 1)) : Site4D N :=
  fun μ ↦ x μ + ((u μ).val : ZMod (N μ))

/-- Local patch configuration of range `r₀` anchored at `x : Site4D N`. -/
def patchAt4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ) {G : Type*}
    (U : Link4D N → G) (x : Site4D N) : PatchLinkIdx r₀ → G :=
  fun p ↦ U (offsetSite4D x p.1, p.2)

/-- Translation-invariant finite-range `r₀` polymer/cluster potential summing `Φ` over all sites. -/
def localPatchAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} {G : Type*}
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) (U : Link4D N → G) : ℝ :=
  ∑ x : Site4D N, Φ (patchAt4D r₀ U x)

@[simp]
lemma localPatchAction4D_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} {G : Type*}
    (U : Link4D N → G) :
    localPatchAction4D (0 : (PatchLinkIdx r₀ → G) → ℝ) U = 0 := by
  simp [localPatchAction4D]

lemma continuous_patchAt4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ)
    {G : Type*} [TopologicalSpace G] (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ patchAt4D r₀ U x) :=
  continuous_pi fun p ↦ continuous_apply (offsetSite4D x p.1, p.2)

lemma continuous_localPatchAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [TopologicalSpace G] {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ) :
    Continuous (localPatchAction4D (N := N) Φ) :=
  continuous_finsetSum _ fun x _ ↦ hΦ.comp (continuous_patchAt4D r₀ x)

lemma patchAt4D_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (r₀ : ℕ)
    {G : Type*} [MeasurableSpace G]
    (x v : Site4D N) (U : Link4D N → G) :
    patchAt4D r₀ (Aperanton.Peristrophe.shiftConfig v U) (x + v) = patchAt4D r₀ U x := by
  funext p
  unfold patchAt4D
  have hoff : offsetSite4D (x + v) p.1 = offsetSite4D x p.1 + v := by
    funext μ
    simp only [offsetSite4D, Pi.add_apply]
    ring
  rw [hoff, Aperanton.Peristrophe.shiftConfig_apply]

theorem localPatchAction4D_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [MeasurableSpace G]
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) (v : Site4D N) (U : Link4D N → G) :
    localPatchAction4D Φ (Aperanton.Peristrophe.shiftConfig v U) = localPatchAction4D Φ U := by
  unfold localPatchAction4D
  exact Fintype.sum_equiv (Equiv.subRight v) _ _ fun x ↦ by
    have h := congrArg Φ (patchAt4D_shiftConfig r₀ (x - v) v U)
    simpa [sub_add_cancel] using h

/-- When `r₀ < N μ` for all `μ`, the patch-to-torus link embedding
    `p ↦ (offsetSite4D x p.1, p.2)` is injective. -/
lemma offsetLink_injective {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hrN : ∀ μ : Fin 4, r₀ < N μ) (x : Site4D N) :
    Function.Injective (fun p : PatchLinkIdx r₀ ↦ ((offsetSite4D x p.1, p.2) : Link4D N)) := by
  rintro ⟨u₁, μ₁⟩ ⟨u₂, μ₂⟩ h
  obtain ⟨hx, rfl⟩ := Prod.ext_iff.mp h
  refine Prod.ext (funext fun μ ↦ ?_) rfl
  have hμ := congrFun hx μ
  simp only [offsetSite4D, add_right_inj] at hμ
  have hv := congrArg ZMod.val hμ
  have hlt1 : (u₁ μ).val < N μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (u₁ μ).isLt) (hrN μ)
  have hlt2 : (u₂ μ).val < N μ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (u₂ μ).isLt) (hrN μ)
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  exact Fin.ext hv

lemma patchAt4D_update_of_forall_ne {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} {G : Type*}
    (ω : Link4D N → G) (x : Site4D N) {e : Link4D N}
    (hne : ∀ p : PatchLinkIdx r₀, (offsetSite4D x p.1, p.2) ≠ e) (g : G) :
    patchAt4D r₀ (Function.update ω e g) x = patchAt4D r₀ ω x := by
  funext p
  unfold patchAt4D
  rw [Function.update_of_ne (hne p)]

lemma patchAt4D_update_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} {G : Type*}
    (hrN : ∀ μ : Fin 4, r₀ < N μ) (ω : Link4D N → G) (x : Site4D N)
    (i : PatchLinkIdx r₀) (g : G) :
    patchAt4D r₀ (Function.update ω (offsetSite4D x i.1, i.2) g) x =
      Function.update (patchAt4D r₀ ω x) i g := by
  funext p
  unfold patchAt4D
  by_cases hpi : p = i
  · subst hpi
    simp
  · rw [Function.update_of_ne hpi, Function.update_of_ne]
    intro heq
    exact hpi (offsetLink_injective hrN x heq)

/-- Pairwise interdependence contribution of a patch potential with coordinate oscillation `d_Φ`. -/
def patchPairOsc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (d_Φ : PatchLinkIdx r₀ → ℝ) (e e' : Link4D N) : ℝ :=
  if e = e' then 0
  else ∑ x : Site4D N, ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
    if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0

lemma patchPairOsc_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (e e' : Link4D N) :
    0 ≤ patchPairOsc d_Φ e e' := by
  unfold patchPairOsc
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hd j, le_rfl]

lemma sum_patchPairOsc_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (e : Link4D N) :
    ∑ e' : Link4D N, patchPairOsc d_Φ e e' ≤
      ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_Φ j := by
  have hle : ∀ e' : Link4D N, patchPairOsc d_Φ e e' ≤
      ∑ x : Site4D N, ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
        if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0 := by
    intro e'
    unfold patchPairOsc
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hd j, le_rfl]
    · exact le_rfl
  refine (Finset.sum_le_sum fun e' _ ↦ hle e').trans ?_
  have hswap :
      (∑ e' : Link4D N, ∑ x : Site4D N, ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
        if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0) =
      ∑ i : PatchLinkIdx r₀, ∑ x : Site4D N, ∑ j : PatchLinkIdx r₀, ∑ e' : Link4D N,
        if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0 := by
    rw [Finset.sum_comm]
    have hx : ∀ x : Site4D N,
        (∑ e' : Link4D N, ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
          if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0) =
        ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀, ∑ e' : Link4D N,
          if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0 := by
      intro x
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl fun x _ ↦ hx x, Finset.sum_comm]
  rw [hswap]
  have h_inner : ∀ (x : Site4D N) (i j : PatchLinkIdx r₀),
      (∑ e' : Link4D N,
        if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0) =
      if (offsetSite4D x i.1, i.2) = e then d_Φ j else 0 := by
    intro x i j
    by_cases hi : (offsetSite4D x i.1, i.2) = e
    · simp only [hi, true_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp [hi]
  simp_rw [h_inner]
  have h_site : ∀ i : PatchLinkIdx r₀,
      (∑ x : Site4D N, ∑ j : PatchLinkIdx r₀,
        if (offsetSite4D x i.1, i.2) = e then d_Φ j else 0) =
      if i.2 = e.2 then ∑ j : PatchLinkIdx r₀, d_Φ j else 0 := by
    intro i
    split_ifs with hμ
    · let x₀ : Site4D N := fun ρ ↦ e.1 ρ - ((i.1 ρ).val : ZMod (N ρ))
      rw [Finset.sum_eq_single x₀]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq : (offsetSite4D x₀ i.1, i.2) = e := by
          refine Prod.ext (funext fun ρ ↦ ?_) hμ
          simp [offsetSite4D, x₀]
        simp only [heq, ↓reduceIte]
      · intro x _ hx
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (offsetSite4D x i.1, i.2) ≠ e := fun heq ↦ hx (by
          funext ρ
          have hρ := congrFun (Prod.ext_iff.mp heq).1 ρ
          simp only [offsetSite4D, x₀] at hρ ⊢
          rw [← hρ, add_sub_cancel_right])
        simp only [hne, ↓reduceIte]
      · intro habs
        exact absurd (Finset.mem_univ x₀) habs
    · refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (offsetSite4D x i.1, i.2) ≠ e := fun heq ↦ hμ (Prod.ext_iff.mp heq).2
      simp only [hne, ↓reduceIte]
  simp_rw [h_site]
  have h_card : (Finset.univ.filter (fun i : PatchLinkIdx r₀ ↦ i.2 = e.2)).card = (r₀ + 1) ^ 4 := by
    have hbij : (Finset.univ.filter (fun i : PatchLinkIdx r₀ ↦ i.2 = e.2)).card =
        (Finset.univ : Finset (Fin 4 → Fin (r₀ + 1))).card :=
      Finset.card_nbij' (fun i ↦ i.1) (fun u ↦ (u, e.2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun i hi ↦ Prod.ext rfl (Finset.mem_filter.mp hi).2.symm)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_card]
  push_cast
  exact le_rfl

/-! ## Section 3 (`DDB3`): Dressed One-Link Interdependence Rows (Tilt & Schur `L²`) -/

/-- Combined one-link interdependence matrix for unit plaquettes (`c_p`), `1 × 2` rectangles
    (`c_r`),
    and local patch potential (`C_loc`). -/
def dressedLinkC {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (c_p c_r : ℝ) (C_loc : Link4D N → Link4D N → ℝ) (e e' : Link4D N) : ℝ :=
  if e = e' then 0
  else c_p * (commonPlaq e e' : ℝ) + c_r * (commonRect e e' : ℝ) + C_loc e e'

lemma dressedLinkC_nonneg {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {c_p c_r : ℝ} (hcp : 0 ≤ c_p) (hcr : 0 ≤ c_r)
    {C_loc : Link4D N → Link4D N → ℝ} (hCloc : ∀ e e', 0 ≤ C_loc e e')
    (e e' : Link4D N) :
    0 ≤ dressedLinkC c_p c_r C_loc e e' := by
  unfold dressedLinkC
  split_ifs
  · exact le_rfl
  · have := hCloc e e'
    positivity

theorem rowsum_dressedLinkC_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ)
    {c_p c_r ε_loc : ℝ} (hcp : 0 ≤ c_p) (hcr : 0 ≤ c_r)
    {C_loc : Link4D N → Link4D N → ℝ}
    (hCloc : ∀ e, ∑ e', (if e = e' then 0 else C_loc e e') ≤ ε_loc)
    (e : Link4D N) :
    ∑ e' : Link4D N, dressedLinkC c_p c_r C_loc e e' ≤ 18 * c_p + 90 * c_r + ε_loc := by
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN3 μ; omega
  have hsplit : ∀ e' : Link4D N, dressedLinkC c_p c_r C_loc e e' =
      c_p * ((if e = e' then 0 else commonPlaq e e' : ℕ) : ℝ) +
      c_r * ((if e = e' then 0 else commonRect e e' : ℕ) : ℝ) +
      (if e = e' then 0 else C_loc e e') := by
    intro e'
    unfold dressedLinkC
    split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum]
  have hp : ((∑ e' : Link4D N, (if e = e' then 0 else commonPlaq e e') : ℕ) : ℝ) ≤ 18 := by
    exact_mod_cast sum_commonPlaq_le hN2 e
  have hr : ((∑ e' : Link4D N, (if e = e' then 0 else commonRect e e') : ℕ) : ℝ) ≤ 90 := by
    exact_mod_cast sum_commonRect_le_90 hN3 e
  have hl := hCloc e
  nlinarith [mul_le_mul_of_nonneg_left hp hcp, mul_le_mul_of_nonneg_left hr hcr]

/-- Boundedness and `Measure.Weight` certificate for `dressedBoltzmann4D s β c_rect K`. -/
theorem dressed_weight {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) {b BK : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {K : (Link4D N → G) → ℝ} (hK : Continuous K) (hKb : ∀ U, |K U| ≤ BK) :
    ∃ m M : ℝ, Measure.Weight (dressedBoltzmann4D s β c_rect K : (Link4D N → G) → ℝ) m M := by
  let Btot : ℝ := |β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b) +
    |c_rect| * ((Fintype.card (Rect1x2_4D N) : ℝ) * b) + BK
  refine ⟨Real.exp (-Btot), Real.exp Btot, ?_⟩
  let ca : ∀ e : Link4D N, Continuous (fun U : Link4D N → G ↦ U e) := fun e ↦ continuous_apply e
  have hcont : Continuous (dressedBoltzmann4D (N := N) s β c_rect K) :=
    (continuous_wilsonBoltzmann4D G hs β).mul
      (Real.continuous_exp.comp
        ((continuous_const.mul
          (by
            have heq : symanzikRectAction4D (N := N) s =
                fun U ↦ ∑ r : Rect1x2_4D N, s (rect1x2Holonomy4D U r.1 r.2.1.1 r.2.1.2) :=
              funext (symanzikRectAction4D_eq_sum_rect1x2 s)
            rw [heq]
            refine continuous_finsetSum _ fun r _ ↦ hs.comp ?_
            unfold rect1x2Holonomy4D
            dsimp only
            exact ((((((ca _).mul (ca _)).mul (ca _)).mul (ca _).inv).mul
              (ca _).inv).mul (ca _).inv))).add hK))
  have hexp_eq : ∀ U : Link4D N → G, dressedBoltzmann4D s β c_rect K U =
      Real.exp (β * plaqSum s U + c_rect * symanzikRectAction4D s U + K U) := by
    intro U
    unfold dressedBoltzmann4D symanzikPolymerTilt
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, add_assoc]
  have habs : ∀ U : Link4D N → G,
      |β * plaqSum s U + c_rect * symanzikRectAction4D s U + K U| ≤ Btot := by
    intro U
    have hp : |β * plaqSum s U| ≤ |β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * b) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_plaqSum_le hb U) (abs_nonneg _)
    have hr_sum : |symanzikRectAction4D s U| ≤ (Fintype.card (Rect1x2_4D N) : ℝ) * b := by
      rw [symanzikRectAction4D_eq_sum_rect1x2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun r _ ↦ hb _).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hr : |c_rect * symanzikRectAction4D s U| ≤
        |c_rect| * ((Fintype.card (Rect1x2_4D N) : ℝ) * b) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hr_sum (abs_nonneg _)
    have hk := hKb U
    have h1 := abs_add_le (β * plaqSum s U + c_rect * symanzikRectAction4D s U) (K U)
    have h2 := abs_add_le (β * plaqSum s U) (c_rect * symanzikRectAction4D s U)
    dsimp [Btot]
    linarith
  exact {
    meas := hcont.measurable
    mpos := Real.exp_pos _
    lo := fun U ↦ by
      rw [hexp_eq U]
      exact Real.exp_le_exp.mpr (neg_le_of_abs_le (habs U))
    hi := fun U ↦ by
      rw [hexp_eq U]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (habs U))
  }

/-- Variation of `symanzikRectAction4D` along `e` under updating `e' ≠ e`: constant +
    `≤ 2 b · commonRect e e'`. -/
lemma abs_rectAction_update_sub_le {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} {b : ℝ} (hb : ∀ g, |s g| ≤ b) {e e' : Link4D N} (hne : e ≠ e')
    (ω : Link4D N → G) (h g : G) :
    |symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) -
        symanzikRectAction4D s (Function.update ω e g) -
      ∑ r : Rect1x2_4D N, (if e' ∈ rectBoundary r ∧ e ∉ rectBoundary r then
        s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
          s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2)
        else 0)| ≤ 2 * b * (commonRect e e' : ℝ) := by
  rw [symanzikRectAction4D_eq_sum_rect1x2, symanzikRectAction4D_eq_sum_rect1x2,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r : Rect1x2_4D N,
      |s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g) r.1 r.2.1.1 r.2.1.2) -
          s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) -
        (if e' ∈ rectBoundary r ∧ e ∉ rectBoundary r then
          s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
            s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2)
          else 0)| ≤
      if e ∈ rectBoundary r ∧ e' ∈ rectBoundary r then 2 * b else 0 := by
    intro r
    by_cases he' : e' ∈ rectBoundary r
    · by_cases he : e ∈ rectBoundary r
      · simp only [he, he', not_true_eq_false, and_false, and_self, ↓reduceIte, sub_zero]
        have h1 := hb
          (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g) r.1 r.2.1.1 r.2.1.2)
        have h2 := hb (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)
        have h3 := abs_sub
          (s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g) r.1 r.2.1.1 r.2.1.2))
          (s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2))
        linarith
      · rw [rect1x2Holonomy4D_update_of_not_mem _ he, rect1x2Holonomy4D_update_of_not_mem _ he]
        simp [he, he']
    · rw [Function.update_comm hne.symm, rect1x2Holonomy4D_update_of_not_mem _ he']
      simp [he']
  refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold commonRect
  exact le_of_eq (mul_comm _ _)

/-- Variation of `localPatchAction4D Φ` along `e` under updating `e' ≠ e`: constant +
    `≤ patchPairOsc d_Φ e e'`. -/
lemma abs_patchAction_update_sub_le {G : Type*} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hrN : ∀ μ : Fin 4, r₀ < N μ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} {d_Φ : PatchLinkIdx r₀ → ℝ}
    (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    {e e' : Link4D N} (hne : e ≠ e') (ω : Link4D N → G) (h g : G) :
    ∃ T_Φ : ℝ, ∀ g' : G,
      |localPatchAction4D Φ (Function.update (Function.update ω e' h) e g') -
          localPatchAction4D Φ (Function.update ω e g') - T_Φ| ≤ patchPairOsc d_Φ e e' := by
  let _ := g
  refine ⟨∑ x : Site4D N,
    if ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e then
      Φ (patchAt4D r₀ (Function.update ω e' h) x) - Φ (patchAt4D r₀ ω x)
    else 0, fun g' ↦ ?_⟩
  unfold localPatchAction4D patchPairOsc
  simp only [hne, ↓reduceIte]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  by_cases hi_ex : ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e
  · obtain ⟨i₀, hi₀⟩ := hi_ex
    split_ifs with hcond
    · exact absurd hi₀ (hcond i₀)
    · rw [sub_zero]
      by_cases hj_ex : ∃ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) = e'
      · obtain ⟨j₀, hj₀⟩ := hj_ex
        have hij : i₀ ≠ j₀ := fun hij_eq ↦ hne (hi₀ ▸ hj₀ ▸ hij_eq ▸ rfl)
        have hp1 : patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x =
            Function.update (Function.update (patchAt4D r₀ ω x) i₀ g') j₀ h := by
          rw [Function.update_comm hne.symm, ← hi₀, ← hj₀,
            patchAt4D_update_eq hrN _ x j₀ h, patchAt4D_update_eq hrN _ x i₀ g']
        have hp2 : patchAt4D r₀ (Function.update ω e g') x =
            Function.update (Function.update (patchAt4D r₀ ω x) i₀ g') j₀ (ω e') := by
          rw [← hi₀, patchAt4D_update_eq hrN _ x i₀ g']
          funext q
          by_cases hqj : q = j₀
          · subst hqj
            rw [Function.update_self, Function.update_of_ne hij.symm, ← hj₀]
            rfl
          · rw [Function.update_of_ne hqj]
        have hbd : |Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g') x) -
            Φ (patchAt4D r₀ (Function.update ω e g') x)| ≤ d_Φ j₀ := by
          rw [hp1, hp2]
          exact hosc j₀ (Function.update (patchAt4D r₀ ω x) i₀ g') h (ω e')
        have hterm_ge : d_Φ j₀ ≤ ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
            if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e'
            then d_Φ j else 0 := by
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i : PatchLinkIdx r₀ ↦ ∑ j : PatchLinkIdx r₀,
              if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ i₀))
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j : PatchLinkIdx r₀ ↦
              if (offsetSite4D x i₀.1, i₀.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0)
            (fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ j₀))
          simp [hi₀, hj₀]
        exact hbd.trans hterm_ge
      · have hj_all : ∀ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) ≠ e' :=
          fun j hj ↦ hj_ex ⟨j, hj⟩
        rw [Function.update_comm hne.symm, patchAt4D_update_of_forall_ne _ x hj_all h,
          sub_self, abs_zero]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs; exacts [hd j, le_rfl]
  · have hi_all : ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e :=
      fun i hi ↦ hi_ex ⟨i, hi⟩
    split_ifs
    rw [patchAt4D_update_of_forall_ne _ x hi_all g',
      patchAt4D_update_of_forall_ne _ x hi_all g', sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs; exacts [hd j, le_rfl]

/-- **DDB3a (`dressed_interdep_tilt`):**
    Universal oscillation-tilt interdependence bound (`DW3`) for `dressedBoltzmann4D` with any real
    couplings `β, c_rect : ℝ` and finite-range patch potential `Φ`. -/
theorem dressed_interdep_tilt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, r₀ < N μ)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ) :
    Measure.Interdep (probHaar G)
      (dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) : (Link4D N → G) → ℝ)
      (dressedLinkC (b * |β|) (b * |c_rect|) (patchPairOsc d_Φ)) := by
  intro e e' hne ω h
  have _ := hN3
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBK : ∀ U : Link4D N → G,
      |localPatchAction4D Φ U| ≤ (Fintype.card (Site4D N) : ℝ) * B_Φ := by
    intro U
    unfold localPatchAction4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ ↦ hΦb _).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨mW, MW, hW⟩ := dressed_weight hs hb β c_rect (continuous_localPatchAction4D hΦ) hBK
  let T_p : ℝ := ∑ p : Plaquette4D N, (if e' ∈ plaqBoundary p ∧ e ∉ plaqBoundary p then
    s (plaquetteHolonomy4D (Function.update ω e' h) p) - s (plaquetteHolonomy4D ω p) else 0)
  let T_r : ℝ := ∑ r : Rect1x2_4D N, (if e' ∈ rectBoundary r ∧ e ∉ rectBoundary r then
    s (rect1x2Holonomy4D (Function.update ω e' h) r.1 r.2.1.1 r.2.1.2) -
      s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2) else 0)
  obtain ⟨T_Φ, hT_Φ⟩ := abs_patchAction_update_sub_le hrN hd hosc hne ω h 1
  let T_tot : ℝ := β * T_p + c_rect * T_r + T_Φ
  let δ : ℝ := 2 * (b * |β| * (commonPlaq e e' : ℝ) +
    b * |c_rect| * (commonRect e e' : ℝ) + patchPairOsc d_Φ e e')
  have hδ : 0 ≤ δ := by
    have := patchPairOsc_nonneg hd e e'
    dsimp [δ]
    positivity
  have hexp_eq : ∀ U : Link4D N → G, dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) U =
      Real.exp (β * plaqSum s U + c_rect * symanzikRectAction4D s U + localPatchAction4D Φ U) := by
    intro U
    unfold dressedBoltzmann4D symanzikPolymerTilt
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, add_assoc]
  have hdiff : ∀ g : G,
      |(β * plaqSum s (Function.update (Function.update ω e' h) e g) +
          c_rect * symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) +
          localPatchAction4D Φ (Function.update (Function.update ω e' h) e g)) -
        (β * plaqSum s (Function.update ω e g) +
          c_rect * symanzikRectAction4D s (Function.update ω e g) +
          localPatchAction4D Φ (Function.update ω e g)) - T_tot| ≤ δ := by
    intro g
    have hp := abs_plaqSum_update_sub_le hb hne ω h g
    have hr := abs_rectAction_update_sub_le hb hne ω h g
    have hφ := hT_Φ g
    have hp' : |β * (plaqSum s (Function.update (Function.update ω e' h) e g) -
        plaqSum s (Function.update ω e g) - T_p)| ≤ |β| * (2 * b * (commonPlaq e e' : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have hr' : |c_rect * (symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) -
        symanzikRectAction4D s (Function.update ω e g) - T_r)| ≤
        |c_rect| * (2 * b * (commonRect e e' : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    have halg :
        (β * plaqSum s (Function.update (Function.update ω e' h) e g) +
          c_rect * symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) +
          localPatchAction4D Φ (Function.update (Function.update ω e' h) e g)) -
        (β * plaqSum s (Function.update ω e g) +
          c_rect * symanzikRectAction4D s (Function.update ω e g) +
          localPatchAction4D Φ (Function.update ω e g)) - T_tot =
        β * (plaqSum s (Function.update (Function.update ω e' h) e g) -
          plaqSum s (Function.update ω e g) - T_p) +
        c_rect * (symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) -
          symanzikRectAction4D s (Function.update ω e g) - T_r) +
        (localPatchAction4D Φ (Function.update (Function.update ω e' h) e g) -
          localPatchAction4D Φ (Function.update ω e g) - T_Φ) := by
      dsimp [T_tot]; ring
    rw [halg]
    have h1 := abs_add_le
      (β * (plaqSum s (Function.update (Function.update ω e' h) e g) -
          plaqSum s (Function.update ω e g) - T_p) +
        c_rect * (symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) -
          symanzikRectAction4D s (Function.update ω e g) - T_r))
      (localPatchAction4D Φ (Function.update (Function.update ω e' h) e g) -
        localPatchAction4D Φ (Function.update ω e g) - T_Φ)
    have h2 := abs_add_le
      (β * (plaqSum s (Function.update (Function.update ω e' h) e g) -
        plaqSum s (Function.update ω e g) - T_p))
      (c_rect * (symanzikRectAction4D s (Function.update (Function.update ω e' h) e g) -
        symanzikRectAction4D s (Function.update ω e g) - T_r))
    have hnn := patchPairOsc_nonneg hd e e'
    dsimp [δ]
    linarith
  have hlo : ∀ g : G, Real.exp T_tot * Real.exp (-δ) *
      dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) (Function.update ω e g) ≤
      dressedBoltzmann4D s β c_rect (localPatchAction4D Φ)
        (Function.update (Function.update ω e' h) e g) := by
    intro g
    have hk := (abs_le.mp (hdiff g)).1
    rw [hexp_eq, hexp_eq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi : ∀ g : G,
      dressedBoltzmann4D s β c_rect (localPatchAction4D Φ)
        (Function.update (Function.update ω e' h) e g) ≤
      Real.exp T_tot * Real.exp δ *
        dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) (Function.update ω e g) := by
    intro g
    have hk := (abs_le.mp (hdiff g)).2
    rw [hexp_eq, hexp_eq, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htv := tv_cond_le_of_ratio (μ := probHaar G) hW e ω (Function.update ω e' h)
    (Real.exp_pos T_tot) hδ hlo hhi
  unfold dressedLinkC
  simp only [hne, ↓reduceIte]
  dsimp [δ] at htv
  linarith

/-- Elementary `L²` triangle inequality on a probability space (`∫ (X + Y)² ≤ (QX + QY)²`). -/
lemma l2_norm_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {BX BY QX QY : ℝ} (hXb : ∀ ω, |X ω| ≤ BX) (hYb : ∀ ω, |Y ω| ≤ BY)
    (hQX : 0 ≤ QX) (hQY : 0 ≤ QY)
    (hX2 : ∫ ω, (X ω) ^ 2 ∂μ ≤ QX ^ 2) (hY2 : ∫ ω, (Y ω) ^ 2 ∂μ ≤ QY ^ 2) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂μ ≤ (QX + QY) ^ 2 := by
  have iX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ :=
    integrable_of_abs_le (hX.pow_const 2) (C := BX ^ 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 2
  have iY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ :=
    integrable_of_abs_le (hY.pow_const 2) (C := BY ^ 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYb ω) 2
  have iXY : Integrable (fun ω ↦ X ω * Y ω) μ :=
    integrable_of_abs_le (hX.mul hY) (C := |BX| * |BY|) fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul ((hXb ω).trans (le_abs_self _)) ((hYb ω).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
  have hcross : ∫ ω, X ω * Y ω ∂μ ≤ QX * QY := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min 1 (ε / (2 * (QX + QY + 1)))
    have hδ : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    let A : ℝ := QX + δ
    let B : ℝ := QY + δ
    have hA : 0 < A := by dsimp [A]; linarith
    have hB : 0 < B := by dsimp [B]; linarith
    have hnonneg : 0 ≤ ∫ ω, (B * X ω - A * Y ω) ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have hexp : (fun ω ↦ (B * X ω - A * Y ω) ^ 2) =
        fun ω ↦ (B ^ 2 * (X ω) ^ 2 + A ^ 2 * (Y ω) ^ 2) - (2 * A * B) * (X ω * Y ω) := by
      funext ω; ring
    have iBX : Integrable (fun ω ↦ B ^ 2 * (X ω) ^ 2) μ := iX2.const_mul (B ^ 2)
    have iAY : Integrable (fun ω ↦ A ^ 2 * (Y ω) ^ 2) μ := iY2.const_mul (A ^ 2)
    have iBXAY : Integrable (fun ω ↦ B ^ 2 * (X ω) ^ 2 + A ^ 2 * (Y ω) ^ 2) μ := iBX.add iAY
    have i2XY : Integrable (fun ω ↦ (2 * A * B) * (X ω * Y ω)) μ := iXY.const_mul (2 * A * B)
    rw [hexp, integral_sub iBXAY i2XY, integral_add iBX iAY,
      integral_const_mul, integral_const_mul, integral_const_mul] at hnonneg
    have hQX_A : QX ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hQX (by dsimp [A]; linarith) 2
    have hQY_B : QY ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hQY (by dsimp [B]; linarith) 2
    have h1 : B ^ 2 * ∫ ω, (X ω) ^ 2 ∂μ ≤ B ^ 2 * A ^ 2 :=
      mul_le_mul_of_nonneg_left (hX2.trans hQX_A) (sq_nonneg B)
    have h2 : A ^ 2 * ∫ ω, (Y ω) ^ 2 ∂μ ≤ A ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_left (hY2.trans hQY_B) (sq_nonneg A)
    have hAB_pos : 0 < 2 * A * B := by positivity
    have hprod_le : ∫ ω, X ω * Y ω ∂μ ≤ A * B := by
      have : (2 * A * B) * ∫ ω, X ω * Y ω ∂μ ≤ (2 * A * B) * (A * B) := by nlinarith
      exact le_of_mul_le_mul_left this hAB_pos
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * (QX + QY + 1)) := min_le_right _ _
    have hmul_δ : δ * (QX + QY + 1) ≤ ε / 2 := by
      have hpos : 0 < 2 * (QX + QY + 1) := by positivity
      have := (le_div_iff₀ hpos).mp hδ2
      linarith
    have hAB_expand : A * B ≤ QX * QY + δ * (QX + QY + 1) := by
      dsimp [A, B]
      nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ.le]
    linarith
  have hsq : (fun ω ↦ (X ω + Y ω) ^ 2) =
      fun ω ↦ ((X ω) ^ 2 + (Y ω) ^ 2) + 2 * (X ω * Y ω) := by
    funext ω; ring
  have iX2Y2 : Integrable (fun ω ↦ (X ω) ^ 2 + (Y ω) ^ 2) μ := iX2.add iY2
  have i2XY' : Integrable (fun ω ↦ 2 * (X ω * Y ω)) μ := iXY.const_mul 2
  rw [hsq, integral_add iX2Y2 i2XY', integral_add iX2 iY2, integral_const_mul]
  nlinarith

/-- `1 × 2` rectangle staple energy along link `e`. -/
def rectStapleEnergy {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (s : G → ℝ) (ω : Link4D N → G) (e : Link4D N) (g : G) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r),
    s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2)

private lemma class_mul_comm {G : Type*} [Group G] {s : G → ℝ}
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (a b : G) : s (a * b) = s (b * a) := by
  simpa [mul_assoc] using (hconj a⁻¹ (a * b)).symm

/-- For `∀ μ, 3 ≤ N μ`, each rectangle `r` containing `e` depends linearly (`s(v * g)`) on
    `g = U(e)`. -/
lemma exists_rectStaple_member {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ}
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {e : Link4D N} {r : Rect1x2_4D N} (hr : e ∈ rectBoundary r) (ω : Link4D N → G) :
    ∃ v : G, ∀ g : G,
      s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) = s (v * g) := by
  rcases r with ⟨x, ⟨⟨μ, ν⟩, hne⟩⟩
  have hne' : μ ≠ ν := hne
  have h1μ : (1 : ZMod (N μ)) ≠ 0 := zmod_one_ne_zero (by have := hN3 μ; omega)
  have h2μ : (2 : ZMod (N μ)) ≠ 0 := zmod_two_ne_zero (hN3 μ)
  have h1ν : (1 : ZMod (N ν)) ≠ 0 := zmod_one_ne_zero (by have := hN3 ν; omega)
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  let e1 : Link4D N := (x, μ)
  let e2 : Link4D N := (x_μ, μ)
  let e3 : Link4D N := (x_2μ, ν)
  let e4 : Link4D N := (x_νμ, μ)
  let e5 : Link4D N := (x_ν, μ)
  let e6 : Link4D N := (x, ν)
  have hx_μ_ν : x_μ ν = x ν := by
    change shiftSite4D x μ ν = x ν
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero]
  have hx_ν_ν : x_ν ν = x ν + 1 := by
    change shiftSite4D x ν ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_same]
  have hx_νμ_ν : x_νμ ν = x ν + 1 := by
    change shiftSite4D x_ν μ ν = x ν + 1
    rw [shiftSite4D_eq_add_single, Pi.add_apply, Pi.single_eq_of_ne hne'.symm, add_zero, hx_ν_ν]
  have h12 : e1 ≠ e2 := fun h ↦ by
    have hs : shiftSite4D x μ = x := (Prod.ext_iff.mp h).1.symm
    rw [shiftSite4D_eq_add_single] at hs; exact add_single_ne_self x μ h1μ hs
  have h13 : e1 ≠ e3 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h14 : e1 ≠ e4 := fun h ↦ by
    have hs : x ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_νμ_ν, left_eq_add] at hs; exact h1ν hs
  have h15 : e1 ≠ e5 := fun h ↦ by
    have hs : x ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_ν_ν, left_eq_add] at hs; exact h1ν hs
  have h16 : e1 ≠ e6 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h23 : e2 ≠ e3 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h24 : e2 ≠ e4 := fun h ↦ by
    have hs : x_μ ν = x_νμ ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_νμ_ν, left_eq_add] at hs; exact h1ν hs
  have h25 : e2 ≠ e5 := fun h ↦ by
    have hs : x_μ ν = x_ν ν := congrFun (Prod.ext_iff.mp h).1 ν
    rw [hx_μ_ν, hx_ν_ν, left_eq_add] at hs; exact h1ν hs
  have h26 : e2 ≠ e6 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h34 : e3 ≠ e4 := fun h ↦ hne'.symm (Prod.ext_iff.mp h).2
  have h35 : e3 ≠ e5 := fun h ↦ hne'.symm (Prod.ext_iff.mp h).2
  have h36 : e3 ≠ e6 := fun h ↦ by
    have hs : shiftSite4D (shiftSite4D x μ) μ = x := (Prod.ext_iff.mp h).1
    rw [shiftSite4D_twice] at hs; exact add_single_ne_self x μ h2μ hs
  have h45 : e4 ≠ e5 := fun h ↦ by
    have hs : shiftSite4D x_ν μ = x_ν := (Prod.ext_iff.mp h).1
    rw [shiftSite4D_eq_add_single] at hs; exact add_single_ne_self x_ν μ h1μ hs
  have h46 : e4 ≠ e6 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  have h56 : e5 ≠ e6 := fun h ↦ hne' (Prod.ext_iff.mp h).2
  let A := ω e1; let B := ω e2; let C := ω e3
  let D := (ω e4)⁻¹; let E := (ω e5)⁻¹; let F := (ω e6)⁻¹
  unfold rectBoundary at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨B * C * D * E * F, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_self, Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm, Function.update_of_ne h15.symm,
      Function.update_of_ne h16.symm]
    change s (g * B * C * D * E * F) = s (B * C * D * E * F * g)
    rw [show g * B * C * D * E * F = g * (B * C * D * E * F) by group]
    exact class_mul_comm hconj g (B * C * D * E * F)
  · refine ⟨C * D * E * F * A, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne h12, Function.update_self, Function.update_of_ne h23.symm,
      Function.update_of_ne h24.symm, Function.update_of_ne h25.symm,
      Function.update_of_ne h26.symm]
    change s (A * g * C * D * E * F) = s (C * D * E * F * A * g)
    rw [show A * g * C * D * E * F = (A * g) * (C * D * E * F) by group,
      class_mul_comm hconj (A * g) (C * D * E * F),
      show C * D * E * F * (A * g) = C * D * E * F * A * g by group]
  · refine ⟨D * E * F * A * B, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne h13, Function.update_of_ne h23, Function.update_self,
      Function.update_of_ne h34.symm, Function.update_of_ne h35.symm,
      Function.update_of_ne h36.symm]
    change s (A * B * g * D * E * F) = s (D * E * F * A * B * g)
    rw [show A * B * g * D * E * F = (A * B * g) * (D * E * F) by group,
      class_mul_comm hconj (A * B * g) (D * E * F),
      show D * E * F * (A * B * g) = D * E * F * A * B * g by group]
  · refine ⟨C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹ * E⁻¹, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne h14, Function.update_of_ne h24, Function.update_of_ne h34,
      Function.update_self, Function.update_of_ne h45.symm, Function.update_of_ne h46.symm]
    change s (A * B * C * g⁻¹ * E * F) = s (C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹ * E⁻¹ * g)
    rw [← hinv (A * B * C * g⁻¹ * E * F),
      show (A * B * C * g⁻¹ * E * F)⁻¹ = (F⁻¹ * E⁻¹ * g) * (C⁻¹ * B⁻¹ * A⁻¹) by group,
      class_mul_comm hconj (F⁻¹ * E⁻¹ * g) (C⁻¹ * B⁻¹ * A⁻¹),
      show C⁻¹ * B⁻¹ * A⁻¹ * (F⁻¹ * E⁻¹ * g) = C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹ * E⁻¹ * g by group]
  · refine ⟨D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne h15, Function.update_of_ne h25, Function.update_of_ne h35,
      Function.update_of_ne h45, Function.update_self, Function.update_of_ne h56.symm]
    change s (A * B * C * D * g⁻¹ * F) = s (D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹ * g)
    rw [← hinv (A * B * C * D * g⁻¹ * F),
      show (A * B * C * D * g⁻¹ * F)⁻¹ = (F⁻¹ * g) * (D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹) by group,
      class_mul_comm hconj (F⁻¹ * g) (D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹),
      show D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹ * (F⁻¹ * g) = D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹ * F⁻¹ * g by group]
  · refine ⟨E⁻¹ * D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹, fun g ↦ ?_⟩
    unfold rect1x2Holonomy4D; dsimp only
    rw [Function.update_of_ne h16, Function.update_of_ne h26, Function.update_of_ne h36,
      Function.update_of_ne h46, Function.update_of_ne h56, Function.update_self]
    change s (A * B * C * D * E * g⁻¹) = s (E⁻¹ * D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹ * g)
    rw [← hinv (A * B * C * D * E * g⁻¹),
      show (A * B * C * D * E * g⁻¹)⁻¹ = g * (E⁻¹ * D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹) by group]
    exact class_mul_comm hconj g (E⁻¹ * D⁻¹ * C⁻¹ * B⁻¹ * A⁻¹)

lemma abs_rectStapleEnergy_le {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ} {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (ω : Link4D N → G) (e : Link4D N) (g : G) :
    |rectStapleEnergy s ω e g| ≤ 18 * b := by
  unfold rectStapleEnergy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ ↦ hb _).trans ?_
  rw [Finset.sum_const, card_filter_rectBoundary_eq_18 hN3 e, nsmul_eq_mul]
  norm_num

lemma continuous_rectStapleEnergy {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    (ω : Link4D N → G) (e : Link4D N) :
    Continuous (fun g : G ↦ rectStapleEnergy s ω e g) := by
  have hex : ∀ r ∈ Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r),
      ∃ v : G, ∀ g : G,
        s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) = s (v * g) :=
    fun r hr ↦ exists_rectStaple_member hN3 hconj hinv (Finset.mem_filter.mp hr).2 ω
  choose! v hv using hex
  have hfun : (fun g : G ↦ rectStapleEnergy s ω e g) = fun g ↦
      ∑ r ∈ Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r), s (v r * g) :=
    funext fun g ↦ Finset.sum_congr rfl fun r hr ↦ hv r hr g
  rw [hfun]
  exact continuous_finsetSum _ fun r _ ↦ hs.comp (continuous_const_mul (v r))

/-- Haar `L²` bound on `rectStapleEnergy` variation when link `e' ≠ e` changes. -/
lemma integral_rectStaple_diff_sq_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN3 : ∀ μ : Fin 4, 3 ≤ N μ)
    {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {σ : ℝ} (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2)
    {e e' : Link4D N} (hne : e ≠ e') (ω : Link4D N → G) (h : G) :
    ∫ g, (rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g) ^ 2
        ∂(probHaar G) ≤ (2 * σ * (commonRect e e' : ℝ)) ^ 2 := by
  let Cset := Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r ∧ e' ∈ rectBoundary r)
  have hex1 : ∀ r ∈ Cset, ∃ v : G, ∀ g : G,
      s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) = s (v * g) :=
    fun r hr ↦ exists_rectStaple_member hN3 hconj hinv (Finset.mem_filter.mp hr).2.1 ω
  have hex2 : ∀ r ∈ Cset, ∃ v' : G, ∀ g : G,
      s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g) r.1 r.2.1.1 r.2.1.2) =
        s (v' * g) :=
    fun r hr ↦ exists_rectStaple_member hN3 hconj hinv (Finset.mem_filter.mp hr).2.1
      (Function.update ω e' h)
  choose! v hv using hex1
  choose! v' hv' using hex2
  have hdiff : ∀ g : G,
      rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g =
        ∑ r ∈ Cset, (s (v' r * g) - s (v r * g)) := by
    intro g
    unfold rectStapleEnergy
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ r ∈ Finset.univ.filter (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r),
        s (rect1x2Holonomy4D (Function.update (Function.update ω e' h) e g) r.1 r.2.1.1 r.2.1.2) -
          s (rect1x2Holonomy4D (Function.update ω e g) r.1 r.2.1.1 r.2.1.2) =
        if e' ∈ rectBoundary r then s (v' r * g) - s (v r * g) else 0 := by
      intro r hr
      have hre := (Finset.mem_filter.mp hr).2
      split_ifs with hr'
      · have hrC : r ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hre, hr'⟩
        rw [hv' r hrC g, hv r hrC g]
      · rw [Function.update_comm hne.symm, rect1x2Holonomy4D_update_of_not_mem _ hr', sub_self]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
  have hn0 : (0 : ℝ) ≤ (commonRect e e' : ℝ) := Nat.cast_nonneg _
  have hcard : (Cset.card : ℝ) = (commonRect e e' : ℝ) := rfl
  have hpt : ∀ g : G,
      (rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g) ^ 2 ≤
      (commonRect e e' : ℝ) * ∑ r ∈ Cset, (2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2) := by
    intro g
    rw [hdiff g]
    have h1 : (∑ r ∈ Cset, (s (v' r * g) - s (v r * g))) ^ 2 ≤
        (Cset.card : ℝ) * ∑ r ∈ Cset, (s (v' r * g) - s (v r * g)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : ∑ r ∈ Cset, (s (v' r * g) - s (v r * g)) ^ 2 ≤
        ∑ r ∈ Cset, (2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2) :=
      Finset.sum_le_sum fun r _ ↦ by nlinarith [sq_nonneg (s (v' r * g) + s (v r * g))]
    rw [hcard] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hn0)
  have hcs : ∀ w : G, Continuous fun g : G ↦ s (w * g) ^ 2 := fun w ↦
    (hs.comp (continuous_const_mul w)).pow 2
  have htr : ∀ w : G, ∫ g, s (w * g) ^ 2 ∂(probHaar G) ≤ σ ^ 2 := fun w ↦ by
    rw [integral_mul_left_eq (F := fun g : G ↦ s g ^ 2) (hs.pow 2) w]
    exact hl2
  have iT : ∀ r ∈ Cset,
      Integrable (fun g : G ↦ 2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2) (probHaar G) :=
    fun r _ ↦ continuous_integrable_probHaar
      ((continuous_const.mul (hcs (v' r))).add (continuous_const.mul (hcs (v r))))
  have hterm : ∀ r ∈ Cset,
      ∫ g, (2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2) ∂(probHaar G) ≤ 4 * σ ^ 2 := by
    intro r _
    have i1 : Integrable (fun g : G ↦ 2 * s (v' r * g) ^ 2) (probHaar G) :=
      continuous_integrable_probHaar (continuous_const.mul (hcs (v' r)))
    have i2 : Integrable (fun g : G ↦ 2 * s (v r * g) ^ 2) (probHaar G) :=
      continuous_integrable_probHaar (continuous_const.mul (hcs (v r)))
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    linarith [htr (v' r), htr (v r)]
  have hint : Integrable (fun g : G ↦
      (rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g) ^ 2)
      (probHaar G) :=
    continuous_integrable_probHaar
      (((continuous_rectStapleEnergy hN3 hs hconj hinv (Function.update ω e' h) e).sub
        (continuous_rectStapleEnergy hN3 hs hconj hinv ω e)).pow 2)
  have hintR : Integrable (fun g : G ↦
      (commonRect e e' : ℝ) * ∑ r ∈ Cset, (2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2))
      (probHaar G) :=
    (integrable_finsetSum _ iT).const_mul _
  have hmono := integral_mono hint hintR hpt
  have hR : ∫ g, (commonRect e e' : ℝ) *
        ∑ r ∈ Cset, (2 * s (v' r * g) ^ 2 + 2 * s (v r * g) ^ 2) ∂(probHaar G) ≤
      (commonRect e e' : ℝ) * ∑ _r ∈ Cset, (4 * σ ^ 2) := by
    rw [integral_const_mul, integral_finsetSum _ iT]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hn0
  have hfin : (commonRect e e' : ℝ) * ∑ _r ∈ Cset, (4 * σ ^ 2) =
      (2 * σ * (commonRect e e' : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  exact (hmono.trans hR).trans hfin.le

/-- **DDB3b (`dressed_interdep_l2_schur`):**
    Schur `L²` interdependence bound for `dressedBoltzmann4D s β c_rect (localPatchAction4D Φ)`:
    replaces supremum `b` (`= d`) inside `18` and `90` with `L²` character norm `σ` (`= 1` for
    every irreducible representation). -/
theorem dressed_interdep_l2_schur
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, r₀ < N μ)
    {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {b σ : ℝ} (hb : ∀ g, |s g| ≤ b) (hσ : 0 ≤ σ)
    (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ) :
    let E_exp := Real.exp (6 * b * |β| + 18 * b * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ)
    Measure.Interdep (probHaar G)
      (dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) : (Link4D N → G) → ℝ)
      (dressedLinkC (E_exp * σ * |β|) (E_exp * σ * |c_rect|)
        (fun e e' ↦ E_exp * patchPairOsc d_Φ e e')) := by
  intro E_exp e e' hne ω h
  have hN2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ by have := hN3 μ; omega
  let patchStaple : (Link4D N → G) → G → ℝ := fun ω₀ g ↦
    ∑ x ∈ Finset.univ.filter
        (fun x : Site4D N ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e),
      Φ (patchAt4D r₀ (Function.update ω₀ e g) x)
  have hcond_eq : ∀ (ω₀ : Link4D N → G) (g : G),
      Measure.cond (probHaar G)
        (dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) : (Link4D N → G) → ℝ) e ω₀ g =
      Real.exp (β * stapleEnergy s ω₀ e g + c_rect * rectStapleEnergy s ω₀ e g + patchStaple ω₀ g) /
        ∫ g', Real.exp (β * stapleEnergy s ω₀ e g' + c_rect * rectStapleEnergy s ω₀ e g' +
          patchStaple ω₀ g') ∂(probHaar G) := by
    intro ω₀ g
    let R_p : ℝ := ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D N ↦ ¬ e ∈ plaqBoundary p),
      s (plaquetteHolonomy4D ω₀ p)
    let R_r : ℝ := ∑ r ∈ Finset.univ.filter (fun r : Rect1x2_4D N ↦ ¬ e ∈ rectBoundary r),
      s (rect1x2Holonomy4D ω₀ r.1 r.2.1.1 r.2.1.2)
    let R_φ : ℝ := ∑ x ∈ Finset.univ.filter
        (fun x : Site4D N ↦ ¬ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e),
      Φ (patchAt4D r₀ ω₀ x)
    have hrect_split : ∀ g' : G, symanzikRectAction4D s (Function.update ω₀ e g') =
        rectStapleEnergy s ω₀ e g' + R_r := by
      intro g'
      rw [symanzikRectAction4D_eq_sum_rect1x2]
      unfold rectStapleEnergy
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Rect1x2_4D N ↦ e ∈ rectBoundary r)]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      exact congrArg s (rect1x2Holonomy4D_update_of_not_mem ω₀ (Finset.mem_filter.mp hr).2 g')
    have hpatch_split : ∀ g' : G, localPatchAction4D Φ (Function.update ω₀ e g') =
        patchStaple ω₀ g' + R_φ := by
      intro g'
      unfold localPatchAction4D
      dsimp [patchStaple, R_φ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : Site4D N ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e)]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne_all : ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e :=
        fun i hi ↦ (Finset.mem_filter.mp hx).2 ⟨i, hi⟩
      rw [patchAt4D_update_of_forall_ne ω₀ x hne_all g']
    have hfact : ∀ g' : G,
        dressedBoltzmann4D s β c_rect (localPatchAction4D Φ) (Function.update ω₀ e g') =
        Real.exp (β * R_p + c_rect * R_r + R_φ) *
          Real.exp (β * stapleEnergy s ω₀ e g' + c_rect * rectStapleEnergy s ω₀ e g' +
            patchStaple ω₀ g') := by
      intro g'
      unfold dressedBoltzmann4D symanzikPolymerTilt
      rw [wilsonBoltzmann4D_eq_exp_plaqSum, Su2OneLinkSharpRow4D.plaqSum_update_eq,
        hrect_split g', hpatch_split g', ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    unfold Measure.cond Measure.zsite
    rw [hfact g]
    simp_rw [hfact]
    rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  let B : ℝ := 6 * b * |β| + 18 * b * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ
  have hpatch_card : (Finset.univ.filter
      (fun x : Site4D N ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e)).card ≤
      (r₀ + 1) ^ 4 := by
    let map_u : (Fin 4 → Fin (r₀ + 1)) → Site4D N := fun u μ ↦ e.1 μ - ((u μ).val : ZMod (N μ))
    have hsub : Finset.univ.filter
        (fun x : Site4D N ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e) ⊆
        Finset.univ.image map_u := by
      intro x hx
      obtain ⟨⟨u, μ⟩, h_eq⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_image.mpr ⟨u, Finset.mem_univ u, funext fun ρ ↦ ?_⟩
      have hρ := congrFun (Prod.ext_iff.mp h_eq).1 ρ
      simp only [offsetSite4D, map_u] at hρ ⊢
      rw [← hρ, add_sub_cancel_right]
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_pi, Fintype.card_fin]
  have hB_bound : ∀ (ω₀ : Link4D N → G) (g : G),
      |β * stapleEnergy s ω₀ e g + c_rect * rectStapleEnergy s ω₀ e g + patchStaple ω₀ g| ≤ B := by
    intro ω₀ g
    have h1 : |β * stapleEnergy s ω₀ e g| ≤ 6 * b * |β| := by
      rw [abs_mul, mul_comm]
      have := mul_le_mul_of_nonneg_right (abs_stapleEnergy_le hN2 hb ω₀ e g) (abs_nonneg β)
      linarith
    have h2 : |c_rect * rectStapleEnergy s ω₀ e g| ≤ 18 * b * |c_rect| := by
      rw [abs_mul, mul_comm]
      have := mul_le_mul_of_nonneg_right (abs_rectStapleEnergy_le hN3 hb ω₀ e g) (abs_nonneg c_rect)
      linarith
    have h3 : |patchStaple ω₀ g| ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ := by
      dsimp [patchStaple]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ hΦb _).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ 1))
      have hcast : ((Finset.univ.filter
          (fun x : Site4D N ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e)).card : ℝ) ≤
          ((r₀ + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpatch_card
      exact mul_le_mul_of_nonneg_right hcast hBΦ0
    have ha1 := abs_add_le (β * stapleEnergy s ω₀ e g + c_rect * rectStapleEnergy s ω₀ e g)
      (patchStaple ω₀ g)
    have ha2 := abs_add_le (β * stapleEnergy s ω₀ e g) (c_rect * rectStapleEnergy s ω₀ e g)
    dsimp [B]; linarith
  have hcont_patch : ∀ ω₀ : Link4D N → G, Continuous (fun g : G ↦ patchStaple ω₀ g) := by
    intro ω₀
    refine continuous_finsetSum _ fun x _ ↦ hΦ.comp (continuous_pi fun q ↦ ?_)
    unfold patchAt4D
    by_cases hqe : (offsetSite4D x q.1, q.2) = e
    · have hfun : (fun g : G ↦ Function.update ω₀ e g (offsetSite4D x q.1, q.2)) = id := by
        funext g; rw [hqe, Function.update_self]; rfl
      rw [hfun]; exact continuous_id
    · have hfun : (fun g : G ↦ Function.update ω₀ e g (offsetSite4D x q.1, q.2)) =
          fun _ ↦ ω₀ (offsetSite4D x q.1, q.2) := by
        funext g; rw [Function.update_of_ne hqe]
      rw [hfun]; exact continuous_const
  let F0 : G → ℝ := fun g ↦
    β * stapleEnergy s ω e g + c_rect * rectStapleEnergy s ω e g + patchStaple ω g
  let F1 : G → ℝ := fun g ↦
    β * stapleEnergy s (Function.update ω e' h) e g +
      c_rect * rectStapleEnergy s (Function.update ω e' h) e g +
      patchStaple (Function.update ω e' h) g
  have hF0m : Measurable F0 :=
    (((continuous_const.mul (continuous_stapleEnergy hN2 hs hconj hinv ω e)).add
      (continuous_const.mul (continuous_rectStapleEnergy hN3 hs hconj hinv ω e))).add
      (hcont_patch ω)).measurable
  have hF1m : Measurable F1 :=
    (((continuous_const.mul
        (continuous_stapleEnergy hN2 hs hconj hinv (Function.update ω e' h) e)).add
      (continuous_const.mul
        (continuous_rectStapleEnergy hN3 hs hconj hinv (Function.update ω e' h) e))).add
      (hcont_patch (Function.update ω e' h))).measurable
  let Δp : G → ℝ := fun g ↦
    β * (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g)
  let Δr : G → ℝ := fun g ↦
    c_rect * (rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g)
  let Δφ : G → ℝ := fun g ↦ patchStaple (Function.update ω e' h) g - patchStaple ω g
  have hΔp_m : Measurable Δp :=
    (continuous_const.mul
      ((continuous_stapleEnergy hN2 hs hconj hinv (Function.update ω e' h) e).sub
        (continuous_stapleEnergy hN2 hs hconj hinv ω e))).measurable
  have hΔr_m : Measurable Δr :=
    (continuous_const.mul
      ((continuous_rectStapleEnergy hN3 hs hconj hinv (Function.update ω e' h) e).sub
        (continuous_rectStapleEnergy hN3 hs hconj hinv ω e))).measurable
  have hΔφ_m : Measurable Δφ :=
    ((hcont_patch (Function.update ω e' h)).sub (hcont_patch ω)).measurable
  let Qp : ℝ := 2 * σ * |β| * (commonPlaq e e' : ℝ)
  let Qr : ℝ := 2 * σ * |c_rect| * (commonRect e e' : ℝ)
  let Qφ : ℝ := patchPairOsc d_Φ e e'
  have hQp : 0 ≤ Qp := by dsimp [Qp]; positivity
  have hQr : 0 ≤ Qr := by dsimp [Qr]; positivity
  have hQφ : 0 ≤ Qφ := patchPairOsc_nonneg hd e e'
  have hl2_p : ∫ g, (Δp g) ^ 2 ∂(probHaar G) ≤ Qp ^ 2 := by
    have h1 := SchurOneLinkRow4D.integral_diff_sq_le hN2 hs hconj hinv hl2 hne ω h
    have hfun : (fun g ↦ (Δp g) ^ 2) =
        fun g ↦ β ^ 2 *
          (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g) ^ 2 := by
      funext g; dsimp [Δp]; ring
    rw [hfun, integral_const_mul]
    calc β ^ 2 *
        ∫ g, (stapleEnergy s (Function.update ω e' h) e g - stapleEnergy s ω e g) ^ 2 ∂(probHaar G)
        ≤ β ^ 2 * (2 * σ * (commonPlaq e e' : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg β)
      _ = Qp ^ 2 := by dsimp [Qp]; rw [← sq_abs β]; ring
  have hl2_r : ∫ g, (Δr g) ^ 2 ∂(probHaar G) ≤ Qr ^ 2 := by
    have h1 := integral_rectStaple_diff_sq_le hN3 hs hconj hinv hl2 hne ω h
    have hfun : (fun g ↦ (Δr g) ^ 2) =
        fun g ↦ c_rect ^ 2 *
          (rectStapleEnergy s (Function.update ω e' h) e g - rectStapleEnergy s ω e g) ^ 2 := by
      funext g; dsimp [Δr]; ring
    rw [hfun, integral_const_mul]
    calc c_rect ^ 2 *
          ∫ g, (rectStapleEnergy s (Function.update ω e' h) e g -
            rectStapleEnergy s ω e g) ^ 2 ∂(probHaar G)
        ≤ c_rect ^ 2 * (2 * σ * (commonRect e e' : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg c_rect)
      _ = Qr ^ 2 := by dsimp [Qr]; rw [← sq_abs c_rect]; ring
  have hΔφ_pt : ∀ g : G, |Δφ g| ≤ Qφ := by
    intro g
    dsimp [Δφ, patchStaple, Qφ]
    unfold patchPairOsc
    simp only [hne, ↓reduceIte]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_filter]
    have hsub_sum : ∀ x : Site4D N,
        (if ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e then
          |Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g) x) -
            Φ (patchAt4D r₀ (Function.update ω e g) x)|
        else 0) ≤
        ∑ i : PatchLinkIdx r₀, ∑ j : PatchLinkIdx r₀,
          if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0 := by
      intro x
      split_ifs with hx
      · obtain ⟨i₀, hi₀⟩ := hx
        by_cases hj_ex : ∃ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) = e'
        · obtain ⟨j₀, hj₀⟩ := hj_ex
          have hij : i₀ ≠ j₀ := fun hij_eq ↦ hne (hi₀ ▸ hj₀ ▸ hij_eq ▸ rfl)
          have hp1 : patchAt4D r₀ (Function.update (Function.update ω e' h) e g) x =
              Function.update (Function.update (patchAt4D r₀ ω x) i₀ g) j₀ h := by
            rw [Function.update_comm hne.symm, ← hi₀, ← hj₀,
              patchAt4D_update_eq hrN _ x j₀ h, patchAt4D_update_eq hrN _ x i₀ g]
          have hp2 : patchAt4D r₀ (Function.update ω e g) x =
              Function.update (Function.update (patchAt4D r₀ ω x) i₀ g) j₀ (ω e') := by
            rw [← hi₀, patchAt4D_update_eq hrN _ x i₀ g]
            funext q
            by_cases hqj : q = j₀
            · subst hqj; rw [Function.update_self, Function.update_of_ne hij.symm, ← hj₀]; rfl
            · rw [Function.update_of_ne hqj]
          have hbd : |Φ (patchAt4D r₀ (Function.update (Function.update ω e' h) e g) x) -
              Φ (patchAt4D r₀ (Function.update ω e g) x)| ≤ d_Φ j₀ := by
            rw [hp1, hp2]; exact hosc j₀ (Function.update (patchAt4D r₀ ω x) i₀ g) h (ω e')
          refine hbd.trans ?_
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun i : PatchLinkIdx r₀ ↦ ∑ j : PatchLinkIdx r₀,
              if (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ i₀))
          refine le_trans ?_ (Finset.single_le_sum
            (f := fun j : PatchLinkIdx r₀ ↦
              if (offsetSite4D x i₀.1, i₀.2) = e ∧ (offsetSite4D x j.1, j.2) = e' then d_Φ j else 0)
            (fun j _ ↦ by split_ifs; exacts [hd j, le_rfl])
            (Finset.mem_univ j₀))
          simp [hi₀, hj₀]
        · have hj_all : ∀ j : PatchLinkIdx r₀, (offsetSite4D x j.1, j.2) ≠ e' :=
            fun j hj ↦ hj_ex ⟨j, hj⟩
          rw [Function.update_comm hne.symm, patchAt4D_update_of_forall_ne _ x hj_all h,
            sub_self, abs_zero]
          exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
            split_ifs; exacts [hd j, le_rfl]
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦ by
          split_ifs; exacts [hd j, le_rfl]
    exact Finset.sum_le_sum fun x _ ↦ hsub_sum x
  have hl2_φ : ∫ g, (Δφ g) ^ 2 ∂(probHaar G) ≤ (2 * Qφ) ^ 2 := by
    have hpt : ∀ g : G, (Δφ g) ^ 2 ≤ (2 * Qφ) ^ 2 := fun g ↦ by
      have h1 : |Δφ g| ≤ 2 * Qφ := (hΔφ_pt g).trans (by linarith)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs] at this
    have hint : Integrable (fun g ↦ (Δφ g) ^ 2) (probHaar G) :=
      integrable_of_abs_le (hΔφ_m.pow_const 2) (C := (2 * Qφ) ^ 2) fun g ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; exact hpt g
    have hmono := integral_mono hint (integrable_const ((2 * Qφ) ^ 2)) hpt
    simpa using hmono
  have hΔp_b : ∀ g : G, |Δp g| ≤ 12 * b * |β| := fun g ↦ by
    dsimp [Δp]; rw [abs_mul]
    have h1 := abs_stapleEnergy_le hN2 hb (Function.update ω e' h) e g
    have h2 := abs_stapleEnergy_le hN2 hb ω e g
    have h3 := abs_sub (stapleEnergy s (Function.update ω e' h) e g) (stapleEnergy s ω e g)
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (abs_nonneg β)]
  have hΔr_b : ∀ g : G, |Δr g| ≤ 36 * b * |c_rect| := fun g ↦ by
    dsimp [Δr]; rw [abs_mul]
    have h1 := abs_rectStapleEnergy_le hN3 hb (Function.update ω e' h) e g
    have h2 := abs_rectStapleEnergy_le hN3 hb ω e g
    have h3 := abs_sub (rectStapleEnergy s (Function.update ω e' h) e g) (rectStapleEnergy s ω e g)
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (abs_nonneg c_rect)]
  have hΔpr_m : Measurable (fun g ↦ Δp g + Δr g) := hΔp_m.add hΔr_m
  have hl2_pr := l2_norm_add_sq_le hΔp_m hΔr_m hΔp_b hΔr_b hQp hQr hl2_p hl2_r
  have hl2_tot := l2_norm_add_sq_le (X := fun g ↦ Δp g + Δr g) (Y := Δφ) hΔpr_m hΔφ_m
    (fun g ↦ (abs_add_le _ _).trans (add_le_add (hΔp_b g) (hΔr_b g)))
    hΔφ_pt (add_nonneg hQp hQr) (by positivity : 0 ≤ 2 * Qφ) hl2_pr hl2_φ
  have hF_diff : (fun g ↦ (F1 g - F0 g) ^ 2) = fun g ↦ ((Δp g + Δr g) + Δφ g) ^ 2 := by
    funext g; dsimp [F0, F1, Δp, Δr, Δφ]; ring
  rw [← hF_diff] at hl2_tot
  have hl1 := SchurOneLinkRow4D.tilt_l1_le_of_l2 (μ := probHaar G)
    hF0m hF1m (hB_bound ω) (hB_bound (Function.update ω e' h))
    (by positivity : 0 ≤ (Qp + Qr) + 2 * Qφ) hl2_tot
  unfold Measure.tv
  simp_rw [hcond_eq ω, hcond_eq (Function.update ω e' h)]
  unfold dressedLinkC
  simp only [hne, ↓reduceIte]
  have hE_eq : Real.exp B = E_exp := rfl
  rw [hE_eq] at hl1
  dsimp [Qp, Qr, Qφ] at hl1
  linarith


/-! ## Section 4 (`DDB4`): Split-Torus Equivalence, Coarse Circle Level & Cut Discrepancy -/

@[simp] lemma boxHalf4D_zero (L : ℕ) : boxHalf4D L 0 = L := rfl
@[simp] lemma boxFull4D_zero (L : ℕ) : boxFull4D L 0 = 2 * L := rfl

/-- Embeds `Site4D (boxHalf4D L)` into the bottom temporal half `0 ≤ t < L` of
    `Site4D (boxFull4D L)`. -/
def embedSite0 (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) : Site4D (boxFull4D L) :=
  Fin.cases (((y 0).val : ℕ) : ZMod (boxFull4D L 0)) (fun i ↦ y i.succ)

/-- Embeds `Site4D (boxHalf4D L)` into the top temporal half `L ≤ t < 2L` of
    `Site4D (boxFull4D L)`. -/
def embedSite1 (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) : Site4D (boxFull4D L) :=
  Fin.cases (((y 0).val + L : ℕ) : ZMod (boxFull4D L 0)) (fun i ↦ y i.succ)

/-- Projects `x : Site4D (boxFull4D L)` (with `(x 0).val < L`) onto `Site4D (boxHalf4D L)`. -/
def projSite0 (L : ℕ) [NeZero L] (x : Site4D (boxFull4D L)) : Site4D (boxHalf4D L) :=
  Fin.cases (((x 0).val : ℕ) : ZMod (boxHalf4D L 0)) (fun i ↦ x i.succ)

/-- Projects `x : Site4D (boxFull4D L)` (with `L ≤ (x 0).val`) onto `Site4D (boxHalf4D L)`. -/
def projSite1 (L : ℕ) [NeZero L] (x : Site4D (boxFull4D L)) : Site4D (boxHalf4D L) :=
  Fin.cases (((x 0).val - L : ℕ) : ZMod (boxHalf4D L 0)) (fun i ↦ x i.succ)

lemma embedSite0_val_zero (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) :
    (embedSite0 L y 0).val = (y 0).val := by
  have hy : (y 0).val < boxHalf4D L 0 := ZMod.val_lt (y 0)
  have hlt : (y 0).val < boxFull4D L 0 := by
    simp only [boxHalf4D_zero, boxFull4D_zero] at hy ⊢; omega
  exact ZMod.val_natCast_of_lt hlt

lemma embedSite1_val_zero (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) :
    (embedSite1 L y 0).val = (y 0).val + L := by
  have hy : (y 0).val < boxHalf4D L 0 := ZMod.val_lt (y 0)
  have hlt : (y 0).val + L < boxFull4D L 0 := by
    simp only [boxHalf4D_zero, boxFull4D_zero] at hy ⊢; omega
  exact ZMod.val_natCast_of_lt hlt

lemma projSite0_val_zero {L : ℕ} [NeZero L] {x : Site4D (boxFull4D L)} (hx : (x 0).val < L) :
    (projSite0 L x 0).val = (x 0).val := by
  have hlt : (x 0).val < boxHalf4D L 0 := hx
  exact ZMod.val_natCast_of_lt hlt

lemma projSite1_val_zero {L : ℕ} [NeZero L] {x : Site4D (boxFull4D L)} (hx : ¬ (x 0).val < L) :
    (projSite1 L x 0).val = (x 0).val - L := by
  have hxf : (x 0).val < boxFull4D L 0 := ZMod.val_lt (x 0)
  have hlt : (x 0).val - L < boxHalf4D L 0 := by
    simp only [boxFull4D_zero, boxHalf4D_zero] at hxf hx ⊢
    omega
  exact ZMod.val_natCast_of_lt hlt

@[simp]
lemma projSite0_embedSite0 (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) :
    projSite0 L (embedSite0 L y) = y := by
  funext μ
  refine Fin.cases ?_ (fun _ ↦ rfl) μ
  change (((embedSite0 L y 0).val : ℕ) : ZMod (boxHalf4D L 0)) = y 0
  rw [embedSite0_val_zero, ZMod.natCast_zmod_val]

@[simp]
lemma projSite1_embedSite1 (L : ℕ) [NeZero L] (y : Site4D (boxHalf4D L)) :
    projSite1 L (embedSite1 L y) = y := by
  funext μ
  refine Fin.cases ?_ (fun _ ↦ rfl) μ
  change (((embedSite1 L y 0).val - L : ℕ) : ZMod (boxHalf4D L 0)) = y 0
  rw [embedSite1_val_zero, Nat.add_sub_cancel, ZMod.natCast_zmod_val]

lemma embedSite0_projSite0 {L : ℕ} [NeZero L] {x : Site4D (boxFull4D L)} (hx : (x 0).val < L) :
    embedSite0 L (projSite0 L x) = x := by
  funext μ
  refine Fin.cases ?_ (fun _ ↦ rfl) μ
  change (((projSite0 L x 0).val : ℕ) : ZMod (boxFull4D L 0)) = x 0
  rw [projSite0_val_zero hx, ZMod.natCast_zmod_val]

lemma embedSite1_projSite1 {L : ℕ} [NeZero L] {x : Site4D (boxFull4D L)} (hx : ¬ (x 0).val < L) :
    embedSite1 L (projSite1 L x) = x := by
  funext μ
  refine Fin.cases ?_ (fun _ ↦ rfl) μ
  change (((projSite1 L x 0).val + L : ℕ) : ZMod (boxFull4D L 0)) = x 0
  rw [projSite1_val_zero hx, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

lemma embedSite0_injective (L : ℕ) [NeZero L] : Function.Injective (embedSite0 L) := by
  intro a b hab
  have := congrArg (projSite0 L) hab
  rwa [projSite0_embedSite0, projSite0_embedSite0] at this

/-- Bijection between two copies of `Site4D (boxHalf4D L)` and `Site4D (boxFull4D L)`. -/
def splitSiteEquiv (L : ℕ) [NeZero L] :
    Site4D (boxHalf4D L) ⊕ Site4D (boxHalf4D L) ≃ Site4D (boxFull4D L) where
  toFun := Sum.elim (embedSite0 L) (embedSite1 L)
  invFun x := if (x 0).val < L then Sum.inl (projSite0 L x) else Sum.inr (projSite1 L x)
  left_inv s := by
    rcases s with y | y
    · dsimp only [Sum.elim_inl]
      have hy : (y 0).val < boxHalf4D L 0 := ZMod.val_lt (y 0)
      have hlt : (embedSite0 L y 0).val < L := by
        rw [embedSite0_val_zero]; exact hy
      simp only [hlt, ↓reduceIte, projSite0_embedSite0]
    · dsimp only [Sum.elim_inr]
      have hge : ¬ (embedSite1 L y 0).val < L := by
        rw [embedSite1_val_zero]; omega
      simp only [hge, ↓reduceIte, projSite1_embedSite1]
  right_inv x := by
    by_cases hlt : (x 0).val < L
    · simp only [hlt, ↓reduceIte, Sum.elim_inl, embedSite0_projSite0 hlt]
    · simp only [hlt, ↓reduceIte, Sum.elim_inr, embedSite1_projSite1 hlt]

/-- Bijection between two copies of `Link4D (boxHalf4D L)` and `Link4D (boxFull4D L)`. -/
def splitLinkEquiv (L : ℕ) [NeZero L] :
    Link4D (boxHalf4D L) ⊕ Link4D (boxHalf4D L) ≃ Link4D (boxFull4D L) :=
  (Equiv.sumProdDistrib (Site4D (boxHalf4D L)) (Site4D (boxHalf4D L)) (Fin 4)).symm.trans
    ((splitSiteEquiv L).prodCongr (Equiv.refl (Fin 4)))

@[simp]
lemma splitLinkEquiv_inl (L : ℕ) [NeZero L] (e : Link4D (boxHalf4D L)) :
    splitLinkEquiv L (Sum.inl e) = (embedSite0 L e.1, e.2) := rfl

@[simp]
lemma splitLinkEquiv_inr (L : ℕ) [NeZero L] (e : Link4D (boxHalf4D L)) :
    splitLinkEquiv L (Sum.inr e) = (embedSite1 L e.1, e.2) := rfl

/-- Measurable configuration equivalence
    `(Link4D (boxHalf4D L) → G)² ≃ᵐ (Link4D (boxFull4D L) → G)`. -/
def splitConfigEquiv (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L] :
    (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ≃ᵐ (Link4D (boxFull4D L) → G) :=
  (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Link4D (boxHalf4D L) ⊕ Link4D (boxHalf4D L) ↦ G)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Link4D (boxFull4D L) ↦ G) (splitLinkEquiv L))

/-- Bottom-half restriction `V ↦ U₀` on `boxHalf4D L`. -/
def halfProj0 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (V : Link4D (boxFull4D L) → G) : Link4D (boxHalf4D L) → G :=
  ((splitConfigEquiv G L).symm V).1

/-- Top-half restriction `V ↦ U₁` on `boxHalf4D L`. -/
def halfProj1 (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (V : Link4D (boxFull4D L) → G) : Link4D (boxHalf4D L) → G :=
  ((splitConfigEquiv G L).symm V).2

lemma halfProj0_apply (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (V : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) :
    halfProj0 G L V e = V (embedSite0 L e.1, e.2) := rfl

lemma halfProj1_apply (G : Type*) [MeasurableSpace G] (L : ℕ) [NeZero L]
    (V : Link4D (boxFull4D L) → G) (e : Link4D (boxHalf4D L)) :
    halfProj1 G L V e = V (embedSite1 L e.1, e.2) := rfl

/-- **DDB4a (`measurePreserving_splitConfigEquiv`):**
    `splitConfigEquiv` is measure-preserving from `(conf (probHaar G))²` on `boxHalf4D L` to
    `conf (probHaar G)` on `boxFull4D L`. -/
theorem measurePreserving_splitConfigEquiv
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (L : ℕ) [NeZero L] :
    MeasurePreserving (splitConfigEquiv G L)
      ((Measure.conf (S := Link4D (boxHalf4D L)) (probHaar G)).prod
        (Measure.conf (S := Link4D (boxHalf4D L)) (probHaar G)))
      (Measure.conf (S := Link4D (boxFull4D L)) (probHaar G)) :=
  (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Link4D (boxFull4D L) ↦ probHaar G) (splitLinkEquiv L)).comp
    (MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Link4D (boxHalf4D L) ⊕ Link4D (boxHalf4D L) ↦ probHaar G))

/-- Product weight on `boxFull4D L` formed from two independent copies of `W_h` on `boxHalf4D L`. -/
def splitWeight {G : Type*} [MeasurableSpace G] {L : ℕ} [NeZero L]
    (W_h : (Link4D (boxHalf4D L) → G) → ℝ) (V : Link4D (boxFull4D L) → G) : ℝ :=
  W_h (halfProj0 G L V) * W_h (halfProj1 G L V)

theorem splitWeight_weight {G : Type*} [Group G] [MeasurableSpace G] {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W_h m M) :
    Measure.Weight (splitWeight W_h) (m * m) (M * M) := by
  have hm0 : Measurable (halfProj0 G L) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (embedSite0 L e.1, e.2)
  have hm1 : Measurable (halfProj1 G L) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (embedSite1 L e.1, e.2)
  exact {
    meas := (hW.meas.comp hm0).mul (hW.meas.comp hm1)
    mpos := mul_pos hW.mpos hW.mpos
    lo := fun V ↦ mul_le_mul (hW.lo (halfProj0 G L V)) (hW.lo (halfProj1 G L V))
      hW.mpos.le (hW.pos (halfProj0 G L V)).le
    hi := fun V ↦ mul_le_mul (hW.hi (halfProj0 G L V)) (hW.hi (halfProj1 G L V))
      (hW.pos (halfProj1 G L V)).le ((hW.pos (halfProj0 G L V)).le.trans (hW.hi (halfProj0 G L V)))
  }

/-- **DDB4b (`gibbs_splitWeight_fst`):**
    Under `splitWeight W_h`, the Gibbs expectation of any first-block observable `g₀ ∘ halfProj0`
    equals `Measure.gibbs (probHaar G) W_h g₀` identically. -/
theorem gibbs_splitWeight_fst
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L]
    {W_h : (Link4D (boxHalf4D L) → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W_h m M)
    {g₀ : (Link4D (boxHalf4D L) → G) → ℝ} {K : ℝ} (hg₀ : Measure.Obs g₀ K) :
    Measure.gibbs (probHaar G) (splitWeight W_h) (fun V ↦ g₀ (halfProj0 G L V)) =
      Measure.gibbs (probHaar G) W_h g₀ := by
  have _ := hg₀
  have hmp := measurePreserving_splitConfigEquiv G L
  have hZpos : 0 < ∫ U, W_h U ∂(Measure.conf (probHaar G)) := Measure.integral_W_pos hW
  let F₁ : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦ W_h U * g₀ U
  have hnum : (∫ V, splitWeight W_h V * g₀ (halfProj0 G L V) ∂(Measure.conf (probHaar G))) =
      (∫ U, F₁ U ∂(Measure.conf (probHaar G))) *
        ∫ U, W_h U ∂(Measure.conf (probHaar G)) := by
    rw [← hmp.integral_comp' (fun V ↦ splitWeight W_h V * g₀ (halfProj0 G L V))]
    have heq : (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
        splitWeight W_h (splitConfigEquiv G L p) * g₀ (halfProj0 G L (splitConfigEquiv G L p))) =
        fun p ↦ F₁ p.1 * W_h p.2 := by
      funext p
      dsimp [F₁]
      unfold splitWeight halfProj0 halfProj1
      rw [MeasurableEquiv.symm_apply_apply]
      ring
    rw [heq]
    exact MeasureTheory.integral_prod_mul (μ := Measure.conf (probHaar G))
      (ν := Measure.conf (probHaar G)) F₁ W_h
  have hden : (∫ V, splitWeight W_h V ∂(Measure.conf (probHaar G))) =
      (∫ U, W_h U ∂(Measure.conf (probHaar G))) *
        ∫ U, W_h U ∂(Measure.conf (probHaar G)) := by
    rw [← hmp.integral_comp' (splitWeight W_h)]
    have heq : (fun p : (Link4D (boxHalf4D L) → G) × (Link4D (boxHalf4D L) → G) ↦
        splitWeight W_h (splitConfigEquiv G L p)) =
        fun p ↦ W_h p.1 * W_h p.2 := by
      funext p
      unfold splitWeight halfProj0 halfProj1
      rw [MeasurableEquiv.symm_apply_apply]
    rw [heq]
    exact MeasureTheory.integral_prod_mul (μ := Measure.conf (probHaar G))
      (ν := Measure.conf (probHaar G)) W_h W_h
  unfold Measure.gibbs
  rw [hnum, hden, mul_div_mul_right _ _ hZpos.ne']

/-! ### Circle Distance on `ZMod n` and `RangeOne` of `dressedLinkC` -/

/-- Cyclic distance on `{0, …, n - 1}`. -/
def torusTimeDist (n a b : ℕ) : ℕ :=
  min (Nat.dist a b) (n - Nat.dist a b)

lemma torusTimeDist_triangle {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    torusTimeDist n a c ≤ torusTimeDist n a b + torusTimeDist n b c := by
  unfold torusTimeDist Nat.dist
  omega

lemma div_dist_le_one_of_dist_le {x y r₀ : ℕ} (hr₀ : 0 < r₀) (h : Nat.dist x y ≤ r₀) :
    Nat.dist (x / r₀) (y / r₀) ≤ 1 := by
  have hxy : x ≤ y + r₀ := by unfold Nat.dist at h; omega
  have hyx : y ≤ x + r₀ := by unfold Nat.dist at h; omega
  have h1 : x / r₀ ≤ y / r₀ + 1 :=
    (Nat.div_le_div_right hxy).trans (by rw [Nat.add_div_right y hr₀])
  have h2 : y / r₀ ≤ x / r₀ + 1 :=
    (Nat.div_le_div_right hyx).trans (by rw [Nat.add_div_right x hr₀])
  unfold Nat.dist
  omega

lemma zmod_val_add_nat_cases {n : ℕ} [NeZero n] (t : ZMod n) {u : ℕ} (hu : u < n) :
    (t + (u : ZMod n)).val = t.val + u ∨ (t + (u : ZMod n)).val + n = t.val + u := by
  have ht : t.val < n := ZMod.val_lt t
  rw [ZMod.val_add, ZMod.val_natCast_of_lt hu]
  rcases Nat.lt_or_ge (t.val + u) n with hlt | hge
  · exact Or.inl (Nat.mod_eq_of_lt hlt)
  · right
    have hsub : (t.val + u) % n = t.val + u - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

lemma torusTimeDist_of_common_base {n : ℕ} [NeZero n] {r₀ : ℕ} (hrn : 2 * r₀ < n)
    (t : ZMod n) {u v : ℕ} (hu : u ≤ r₀) (hv : v ≤ r₀) :
    torusTimeDist n (t + (u : ZMod n)).val (t + (v : ZMod n)).val ≤ r₀ := by
  have ht : t.val < n := ZMod.val_lt t
  have ha := zmod_val_add_nat_cases t (by omega : u < n)
  have hb := zmod_val_add_nat_cases t (by omega : v < n)
  unfold torusTimeDist Nat.dist
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

/-- Coarse circle-distance level on `Link4D (boxFull4D L)` centered at `t₀ = L / 2`. -/
def torusCircleLev (L r₀ : ℕ) (e : Link4D (boxFull4D L)) : ℕ :=
  torusTimeDist (2 * L) (linkTime e) (L / 2) / r₀

lemma offset_of_mem_plaqBoundary {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} {p : Plaquette4D N} (he : e ∈ plaqBoundary p) :
    ∃ u : ℕ, u ≤ 1 ∧ e.1 0 = p.1 0 + (u : ZMod (N 0)) := by
  rcases time_of_mem_plaqBoundary he with h0 | h1
  · exact ⟨0, by omega, by simp [h0]⟩
  · exact ⟨1, le_rfl, by simp [h1]⟩

lemma offset_of_mem_rectBoundary {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {e : Link4D N} {r : Rect1x2_4D N} (he : e ∈ rectBoundary r) :
    ∃ u : ℕ, u ≤ 2 ∧ e.1 0 = r.1 0 + (u : ZMod (N 0)) := by
  rcases r with ⟨x, ⟨⟨μ, ν⟩, hne⟩⟩
  have hne' : μ ≠ ν := hne
  unfold rectBoundary at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by simp⟩
  · rcases shiftSite4D_apply_zero x μ with h | h
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, by omega, by simp [h]⟩
  · by_cases hμ0 : μ = 0
    · subst hμ0
      refine ⟨2, le_rfl, ?_⟩
      change (shiftSite4D (shiftSite4D x 0) 0) 0 = x 0 + ((2 : ℕ) : ZMod (N 0))
      rw [shiftSite4D_twice, Pi.add_apply, Pi.single_eq_same]
      norm_cast
    · refine ⟨0, by omega, ?_⟩
      change (shiftSite4D (shiftSite4D x μ) μ) 0 = x 0 + ((0 : ℕ) : ZMod (N 0))
      rw [shiftSite4D_twice, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hμ0)]
      simp
  · by_cases hμ0 : μ = 0
    · subst hμ0
      have hν0 : ν ≠ 0 := hne'.symm
      refine ⟨1, by omega, ?_⟩
      change (shiftSite4D (shiftSite4D x ν) 0) 0 = x 0 + ((1 : ℕ) : ZMod (N 0))
      rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, Pi.add_apply, Pi.add_apply,
        Pi.single_eq_of_ne (Ne.symm hν0), Pi.single_eq_same, add_zero]
      simp
    · by_cases hν0 : ν = 0
      · subst hν0
        refine ⟨1, by omega, ?_⟩
        change (shiftSite4D (shiftSite4D x 0) μ) 0 = x 0 + ((1 : ℕ) : ZMod (N 0))
        rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, Pi.add_apply, Pi.add_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hμ0), add_zero]
        simp
      · refine ⟨0, by omega, ?_⟩
        change (shiftSite4D (shiftSite4D x ν) μ) 0 = x 0 + ((0 : ℕ) : ZMod (N 0))
        rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, Pi.add_apply, Pi.add_apply,
          Pi.single_eq_of_ne (Ne.symm hν0), Pi.single_eq_of_ne (Ne.symm hμ0)]
        simp
  · rcases shiftSite4D_apply_zero x ν with h | h
    · exact ⟨0, by omega, by simp [h]⟩
    · exact ⟨1, by omega, by simp [h]⟩
  · exact ⟨0, by omega, by simp⟩

/-- **DDB4c (`rangeOne_dressedLinkC_torusCircleLev`):**
    For `2 ≤ r₀` and `6 * r₀ ≤ L`, `dressedLinkC` on `boxFull4D L` has `RangeOne` along
    `torusCircleLev L r₀`. -/
theorem rangeOne_dressedLinkC_torusCircleLev {L r₀ : ℕ} [NeZero L]
    (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L) (c_p c_r : ℝ) (d_Φ : PatchLinkIdx r₀ → ℝ) :
    RangeOne
      (dressedLinkC (N := boxFull4D L) c_p c_r (patchPairOsc d_Φ))
      (torusCircleLev L r₀) := by
  intro e e' hlev
  unfold dressedLinkC
  split_ifs with heq
  · rfl
  · suffices hdist :
        commonPlaq e e' ≠ 0 ∨ commonRect e e' ≠ 0 ∨ patchPairOsc d_Φ e e' ≠ 0 → False by
      have hd1 : commonPlaq e e' = 0 := not_not.mp fun h ↦ hdist (Or.inl h)
      have hd2 : commonRect e e' = 0 := not_not.mp fun h ↦ hdist (Or.inr (Or.inl h))
      have hd3 : patchPairOsc d_Φ e e' = 0 := not_not.mp fun h ↦ hdist (Or.inr (Or.inr h))
      rw [hd1, hd2, hd3]
      simp
    intro hne_any
    have h_pair : torusTimeDist (2 * L) (linkTime e) (linkTime e') ≤ r₀ := by
      have hr2L : 2 * r₀ < boxFull4D L 0 := by simp only [boxFull4D_zero]; omega
      rcases hne_any with hp | hr | hφ
      · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp)
        obtain ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hp_mem).2
        obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hp1
        obtain ⟨v, hv, he'_v⟩ := offset_of_mem_plaqBoundary hp2
        unfold linkTime
        rw [he_u, he'_v]
        exact torusTimeDist_of_common_base hr2L (p.1 0) (by omega) (by omega)
      · obtain ⟨r, hr_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr)
        obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.mp hr_mem).2
        obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hr1
        obtain ⟨v, hv, he'_v⟩ := offset_of_mem_rectBoundary hr2
        unfold linkTime
        rw [he_u, he'_v]
        exact torusTimeDist_of_common_base hr2L (r.1 0) (by omega) (by omega)
      · unfold patchPairOsc at hφ
        simp only [heq, ↓reduceIte] at hφ
        obtain ⟨x, _, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφ
        obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_ne
        obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi_ne
        have hij : (offsetSite4D x i.1, i.2) = e ∧ (offsetSite4D x j.1, j.2) = e' := by
          by_contra hnot
          simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hj_ne
        obtain ⟨he_i, he'_j⟩ := hij
        have he_t : e.1 0 = x 0 + ((i.1 0).val : ZMod (boxFull4D L 0)) := by
          rw [← he_i]; rfl
        have he'_t : e'.1 0 = x 0 + ((j.1 0).val : ZMod (boxFull4D L 0)) := by
          rw [← he'_j]; rfl
        unfold linkTime
        rw [he_t, he'_t]
        exact torusTimeDist_of_common_base hr2L (x 0)
          (Nat.lt_succ_iff.mp (i.1 0).isLt) (Nat.lt_succ_iff.mp (j.1 0).isLt)
    have h_e : linkTime e < 2 * L := ZMod.val_lt (e.1 0)
    have h_e' : linkTime e' < 2 * L := ZMod.val_lt (e'.1 0)
    have h_mid : L / 2 < 2 * L := by omega
    have htri1 := torusTimeDist_triangle h_e h_e' h_mid
    have htri2 := torusTimeDist_triangle h_e' h_e h_mid
    have hsym : torusTimeDist (2 * L) (linkTime e') (linkTime e) =
        torusTimeDist (2 * L) (linkTime e) (linkTime e') := by
      unfold torusTimeDist; rw [Nat.dist_comm]
    rw [hsym] at htri2
    have hndist : Nat.dist (torusTimeDist (2 * L) (linkTime e) (L / 2))
        (torusTimeDist (2 * L) (linkTime e') (L / 2)) ≤ r₀ := by
      unfold Nat.dist; omega
    have hdiv := div_dist_le_one_of_dist_le (by omega : 0 < r₀) hndist
    unfold torusCircleLev at hlev
    unfold Nat.dist at hdiv
    omega

/-! ### No-Wrap Holonomy & Patch Agreement on the Interior Moat `r₀ ≤ t` and `t + r₀ < L` -/

/-- Cut-discrepancy indicator on `Link4D (boxFull4D L)`: `0` inside the interior moat
    `[r₀, L - 1 - r₀]`,
    `1` elsewhere. -/
def cutDiscrep (L r₀ : ℕ) (e : Link4D (boxFull4D L)) : ℝ :=
  if r₀ ≤ linkTime e ∧ linkTime e + r₀ < L then 0 else 1

lemma cutDiscrep_nonneg (L r₀ : ℕ) (e : Link4D (boxFull4D L)) :
    0 ≤ cutDiscrep L r₀ e := by
  unfold cutDiscrep; split_ifs <;> norm_num

lemma shiftSite4D_embedSite0 {L : ℕ} [NeZero L] {y : Site4D (boxHalf4D L)}
    (hy : (y 0).val + 1 < L) (μ : Fin 4) :
    shiftSite4D (embedSite0 L y) μ = embedSite0 L (shiftSite4D y μ) := by
  funext ρ
  refine Fin.cases ?_ (fun i ↦ ?_) ρ
  · by_cases hμ0 : μ = 0
    · subst hμ0
      change shiftSite4D (embedSite0 L y) 0 0 =
        (((shiftSite4D y 0 0).val : ℕ) : ZMod (boxFull4D L 0))
      unfold shiftSite4D
      rw [Function.update_self, Function.update_self]
      have h1L : 1 < boxHalf4D L 0 := by simp only [boxHalf4D_zero]; omega
      have hc := zmod_val_add_nat_cases (y 0) (u := 1) h1L
      have hbh : boxHalf4D L 0 = L := rfl
      have hval : (y 0 + 1).val = (y 0).val + 1 := by
        rw [Nat.cast_one] at hc
        rcases hc with hc | hc <;> omega
      rw [hval]
      change (((y 0).val : ℕ) : ZMod (boxFull4D L 0)) + 1 =
        (((y 0).val + 1 : ℕ) : ZMod (boxFull4D L 0))
      push_cast
      rfl
    · unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hμ0)]
      change embedSite0 L y 0 = (((Function.update y μ (y μ + 1) 0).val : ℕ) : ZMod (boxFull4D L 0))
      rw [Function.update_of_ne (Ne.symm hμ0)]
      rfl
  · unfold shiftSite4D
    by_cases hμ : i.succ = μ
    · subst hμ
      rw [Function.update_self]
      change y i.succ + 1 = Function.update y i.succ (y i.succ + 1) i.succ
      rw [Function.update_self]
    · rw [Function.update_of_ne hμ]
      change y i.succ = Function.update y μ (y μ + 1) i.succ
      rw [Function.update_of_ne hμ]

lemma offsetSite4D_embedSite0 {L r₀ : ℕ} [NeZero L] {y : Site4D (boxHalf4D L)}
    (hy : (y 0).val + r₀ < L) (u : Fin 4 → Fin (r₀ + 1)) :
    offsetSite4D (embedSite0 L y) u = embedSite0 L (offsetSite4D y u) := by
  funext ρ
  refine Fin.cases ?_ (fun _ ↦ rfl) ρ
  have hu : (u 0).val ≤ r₀ := Nat.lt_succ_iff.mp (u 0).isLt
  have hu_lt : (u 0).val < boxHalf4D L 0 := by simp only [boxHalf4D_zero]; omega
  have hbh : boxHalf4D L 0 = L := rfl
  have hc := zmod_val_add_nat_cases (y 0) hu_lt
  have hval : (y 0 + ((u 0).val : ZMod (boxHalf4D L 0))).val = (y 0).val + (u 0).val := by
    rcases hc with hc | hc <;> omega
  change (((y 0).val : ℕ) : ZMod (boxFull4D L 0)) + ((u 0).val : ZMod (boxFull4D L 0)) =
    (((y 0 + ((u 0).val : ZMod (boxHalf4D L 0))).val : ℕ) : ZMod (boxFull4D L 0))
  rw [hval]
  push_cast
  rfl

private lemma plaquetteHolonomy4D_halfProj0 {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} [NeZero L] (V : Link4D (boxFull4D L) → G)
    (p : Plaquette4D (boxHalf4D L)) (hp : (p.1 0).val + 1 < L) :
    plaquetteHolonomy4D (halfProj0 G L V) p =
      plaquetteHolonomy4D V (embedSite0 L p.1, p.2) := by
  unfold plaquetteHolonomy4D
  dsimp only [halfProj0_apply]
  rw [shiftSite4D_embedSite0 hp, shiftSite4D_embedSite0 hp]

lemma rect1x2Holonomy4D_halfProj0 {G : Type*} [Group G] [MeasurableSpace G]
    {L : ℕ} [NeZero L] (V : Link4D (boxFull4D L) → G)
    (r : Rect1x2_4D (boxHalf4D L)) (hr : (r.1 0).val + 2 < L) :
    rect1x2Holonomy4D (halfProj0 G L V) r.1 r.2.1.1 r.2.1.2 =
      rect1x2Holonomy4D V (embedSite0 L r.1) r.2.1.1 r.2.1.2 := by
  have hr1 : (r.1 0).val + 1 < L := by omega
  have h1L : 1 < boxHalf4D L 0 := by simp only [boxHalf4D_zero]; omega
  have hbh : boxHalf4D L 0 = L := rfl
  have hr_μ : ((shiftSite4D r.1 r.2.1.1) 0).val + 1 < L := by
    rcases shiftSite4D_apply_zero r.1 r.2.1.1 with h | h
    · rw [h]; omega
    · rw [h]
      have hc := zmod_val_add_nat_cases (r.1 0) (u := 1) h1L
      rw [Nat.cast_one] at hc
      rcases hc with hc | hc <;> omega
  have hr_ν : ((shiftSite4D r.1 r.2.1.2) 0).val + 1 < L := by
    rcases shiftSite4D_apply_zero r.1 r.2.1.2 with h | h
    · rw [h]; omega
    · rw [h]
      have hc := zmod_val_add_nat_cases (r.1 0) (u := 1) h1L
      rw [Nat.cast_one] at hc
      rcases hc with hc | hc <;> omega
  unfold rect1x2Holonomy4D
  dsimp only [halfProj0_apply]
  rw [shiftSite4D_embedSite0 hr1 r.2.1.1,
    shiftSite4D_embedSite0 hr_μ r.2.1.1,
    shiftSite4D_embedSite0 hr1 r.2.1.2,
    shiftSite4D_embedSite0 hr_ν r.2.1.1]

lemma patchAt4D_halfProj0 {G : Type*} [MeasurableSpace G]
    {L r₀ : ℕ} [NeZero L] (V : Link4D (boxFull4D L) → G)
    (y : Site4D (boxHalf4D L)) (hy : (y 0).val + r₀ < L) :
    patchAt4D r₀ (halfProj0 G L V) y = patchAt4D r₀ V (embedSite0 L y) := by
  funext q
  unfold patchAt4D
  rw [halfProj0_apply, offsetSite4D_embedSite0 hy q.1]

/-- **DDB4d (`discrep_dressed_full_vs_split`):**
    For `2 ≤ r₀` and `6 * r₀ ≤ L`, the single-link conditional laws of `W_full` (dressed Boltzmann
    weight on `boxFull4D L`) and `splitWeight W_half` agree identically (`tv = 0`) on every link `e`
    in the interior moat `r₀ ≤ linkTime e` and `linkTime e + r₀ < L`, and differ by `≤ 1`
    outside. -/
theorem discrep_dressed_full_vs_split
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) :
    let W_h := dressedBoltzmann4D (N := boxHalf4D L) s β c_rect (localPatchAction4D Φ)
    let W_f := dressedBoltzmann4D (N := boxFull4D L) s β c_rect (localPatchAction4D Φ)
    Measure.Discrep (probHaar G) W_f (splitWeight W_h) (cutDiscrep L r₀) := by
  intro W_h W_f e ω
  have hbh : boxHalf4D L 0 = L := rfl
  have hbf : boxFull4D L 0 = 2 * L := rfl
  have hBK_h : ∀ U : Link4D (boxHalf4D L) → G,
      |localPatchAction4D Φ U| ≤ (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * B_Φ := by
    intro U
    unfold localPatchAction4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hΦb _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBK_f : ∀ V : Link4D (boxFull4D L) → G,
      |localPatchAction4D Φ V| ≤ (Fintype.card (Site4D (boxFull4D L)) : ℝ) * B_Φ := by
    intro V
    unfold localPatchAction4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hΦb _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨mh, Mh, hWh⟩ := dressed_weight hs hb β c_rect (continuous_localPatchAction4D hΦ) hBK_h
  obtain ⟨mf, Mf, hWf⟩ := dressed_weight hs hb β c_rect (continuous_localPatchAction4D hΦ) hBK_f
  have hWs := splitWeight_weight hWh
  unfold cutDiscrep
  split_ifs with hmoat
  · suffices hcond : Measure.cond (probHaar G) W_f e ω =
        Measure.cond (probHaar G) (splitWeight W_h) e ω by
      rw [hcond, Measure.tv_self]
    let e_h : Link4D (boxHalf4D L) := (projSite0 L e.1, e.2)
    have he_lt : (e.1 0).val < L := by unfold linkTime at hmoat; omega
    have he_emb : (embedSite0 L e_h.1, e_h.2) = e :=
      Prod.ext (embedSite0_projSite0 he_lt) rfl
    have he_h_val : (e_h.1 0).val = linkTime e := projSite0_val_zero he_lt
    have hinj_emb_link : ∀ a b : Link4D (boxHalf4D L),
        (embedSite0 L a.1, a.2) = (embedSite0 L b.1, b.2) → a = b := by
      intro a b hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
      exact Prod.ext (embedSite0_injective L h1) h2
    have hproj1_const : ∀ g : G, halfProj1 G L (Function.update ω e g) = halfProj1 G L ω := by
      intro g
      funext q
      have hq_ne : (embedSite1 L q.1, q.2) ≠ e := by
        intro hq
        have h0 : (embedSite1 L q.1 0).val = linkTime e :=
          congrArg ZMod.val (congrFun (Prod.ext_iff.mp hq).1 0)
        rw [embedSite1_val_zero] at h0
        omega
      rw [halfProj1_apply, halfProj1_apply, Function.update_of_ne hq_ne]
    have hproj0_upd : ∀ g : G,
        halfProj0 G L (Function.update ω e g) = Function.update (halfProj0 G L ω) e_h g := by
      intro g
      funext q
      rw [halfProj0_apply]
      by_cases hqe : q = e_h
      · subst hqe
        rw [he_emb, Function.update_self, Function.update_self]
      · have hq_ne : (embedSite0 L q.1, q.2) ≠ e := fun h_eq ↦
          hqe (hinj_emb_link q e_h (h_eq.trans he_emb.symm))
        rw [Function.update_of_ne hq_ne, Function.update_of_ne hqe]
        rfl
    -- 1. Plaquette staple equality
    have hplaq_eq : ∀ g : G, stapleEnergy s ω e g = stapleEnergy s (halfProj0 G L ω) e_h g := by
      intro g
      unfold stapleEnergy
      symm
      refine Finset.sum_nbij'
        (fun p : Plaquette4D (boxHalf4D L) ↦ ((embedSite0 L p.1, p.2) : Plaquette4D (boxFull4D L)))
        (fun q : Plaquette4D (boxFull4D L) ↦ ((projSite0 L q.1, q.2) : Plaquette4D (boxHalf4D L)))
        (fun p hp ↦ by
          have hp_mem := (Finset.mem_filter.mp hp).2
          have hp_time : (p.1 0).val + 1 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hp_mem
            have hc := zmod_val_add_nat_cases (p.1 0) (u := u) (by omega : u < boxHalf4D L 0)
            have hp_lt : (p.1 0).val < boxHalf4D L 0 := ZMod.val_lt (p.1 0)
            rw [← he_u, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold plaqBoundary at hp_mem ⊢
          dsimp only at hp_mem ⊢
          rw [shiftSite4D_embedSite0 hp_time p.2.1.1, shiftSite4D_embedSite0 hp_time p.2.1.2]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem ⊢
          rcases hp_mem with h | h | h | h
          · left; rw [← he_emb, h]
          · right; left; rw [← he_emb, h]
          · right; right; left; rw [← he_emb, h]
          · right; right; right; rw [← he_emb, h])
        (fun q hq ↦ by
          have hq_mem := (Finset.mem_filter.mp hq).2
          have hq_lt : (q.1 0).val + 1 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hq_mem
            have hc := zmod_val_add_nat_cases (q.1 0) (u := u) (by omega : u < boxFull4D L 0)
            have hq_bound : (q.1 0).val < boxFull4D L 0 := ZMod.val_lt (q.1 0)
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [← he_u, he_val] at hc
            rcases hc with hc | hc <;> omega
          have hproj_emb : embedSite0 L (projSite0 L q.1) = q.1 :=
            embedSite0_projSite0 (by omega)
          have hp_time : ((projSite0 L q.1) 0).val + 1 < L := by
            rw [projSite0_val_zero (by omega)]; exact hq_lt
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold plaqBoundary at hq_mem ⊢
          dsimp only at hq_mem ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
          rcases hq_mem with h | h | h | h
          · left; apply hinj_emb_link; rw [he_emb, hproj_emb, h]
          · right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hp_time, hproj_emb, h]
          · right; right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hp_time, hproj_emb, h]
          · right; right; right; apply hinj_emb_link; rw [he_emb, hproj_emb, h])
        (fun p _ ↦ Prod.ext (projSite0_embedSite0 L p.1) rfl)
        (fun q hq ↦ by
          have hq_mem := (Finset.mem_filter.mp hq).2
          have hq_lt : (q.1 0).val < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hq_mem
            have hc := zmod_val_add_nat_cases (q.1 0) (u := u) (by omega : u < boxFull4D L 0)
            have hq_bound : (q.1 0).val < boxFull4D L 0 := ZMod.val_lt (q.1 0)
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [← he_u, he_val] at hc
            rcases hc with hc | hc <;> omega
          exact Prod.ext (embedSite0_projSite0 hq_lt) rfl)
        (fun p hp ↦ by
          have hp_mem := (Finset.mem_filter.mp hp).2
          have hp_time : (p.1 0).val + 1 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hp_mem
            have hc := zmod_val_add_nat_cases (p.1 0) (u := u) (by omega : u < boxHalf4D L 0)
            have hp_lt : (p.1 0).val < boxHalf4D L 0 := ZMod.val_lt (p.1 0)
            rw [← he_u, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          rw [← hproj0_upd g, plaquetteHolonomy4D_halfProj0 _ p hp_time])
    -- 2. Rectangle staple equality
    have hrect_eq : ∀ g : G,
        rectStapleEnergy s ω e g = rectStapleEnergy s (halfProj0 G L ω) e_h g := by
      intro g
      unfold rectStapleEnergy
      symm
      refine Finset.sum_nbij'
        (fun r : Rect1x2_4D (boxHalf4D L) ↦ ((embedSite0 L r.1, r.2) : Rect1x2_4D (boxFull4D L)))
        (fun q : Rect1x2_4D (boxFull4D L) ↦ ((projSite0 L q.1, q.2) : Rect1x2_4D (boxHalf4D L)))
        (fun r hr ↦ by
          have hr_mem := (Finset.mem_filter.mp hr).2
          have hr_time : (r.1 0).val + 2 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hr_mem
            have hc := zmod_val_add_nat_cases (r.1 0) (u := u) (by omega : u < boxHalf4D L 0)
            have hr_lt : (r.1 0).val < boxHalf4D L 0 := ZMod.val_lt (r.1 0)
            rw [← he_u, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          have hr1 : (r.1 0).val + 1 < L := by omega
          have hr_μ : ((shiftSite4D r.1 r.2.1.1) 0).val + 1 < L := by
            rcases shiftSite4D_apply_zero r.1 r.2.1.1 with h | h
            · rw [h]; omega
            · rw [h]
              have hc := zmod_val_add_nat_cases (r.1 0) (u := 1) (by omega : 1 < boxHalf4D L 0)
              rw [Nat.cast_one] at hc
              rcases hc with hc | hc <;> omega
          have hr_ν : ((shiftSite4D r.1 r.2.1.2) 0).val + 1 < L := by
            rcases shiftSite4D_apply_zero r.1 r.2.1.2 with h | h
            · rw [h]; omega
            · rw [h]
              have hc := zmod_val_add_nat_cases (r.1 0) (u := 1) (by omega : 1 < boxHalf4D L 0)
              rw [Nat.cast_one] at hc
              rcases hc with hc | hc <;> omega
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold rectBoundary at hr_mem ⊢
          dsimp only at hr_mem ⊢
          rw [shiftSite4D_embedSite0 hr1 r.2.1.1, shiftSite4D_embedSite0 hr_μ r.2.1.1,
            shiftSite4D_embedSite0 hr1 r.2.1.2, shiftSite4D_embedSite0 hr_ν r.2.1.1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem ⊢
          rcases hr_mem with h | h | h | h | h | h
          · left; rw [← he_emb, h]
          · right; left; rw [← he_emb, h]
          · right; right; left; rw [← he_emb, h]
          · right; right; right; left; rw [← he_emb, h]
          · right; right; right; right; left; rw [← he_emb, h]
          · right; right; right; right; right; rw [← he_emb, h])
        (fun q hq ↦ by
          have hq_mem := (Finset.mem_filter.mp hq).2
          have hq_lt : (q.1 0).val + 2 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hq_mem
            have hc := zmod_val_add_nat_cases (q.1 0) (u := u) (by omega : u < boxFull4D L 0)
            have hq_bound : (q.1 0).val < boxFull4D L 0 := ZMod.val_lt (q.1 0)
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [← he_u, he_val] at hc
            rcases hc with hc | hc <;> omega
          have hproj_emb : embedSite0 L (projSite0 L q.1) = q.1 :=
            embedSite0_projSite0 (by omega)
          let r₀_p : Site4D (boxHalf4D L) := projSite0 L q.1
          have hr_time : (r₀_p 0).val + 2 < L := by
            change (projSite0 L q.1 0).val + 2 < L
            rw [projSite0_val_zero (by omega)]
            exact hq_lt
          have hr1 : (r₀_p 0).val + 1 < L := by omega
          have hr_μ : ((shiftSite4D r₀_p q.2.1.1) 0).val + 1 < L := by
            rcases shiftSite4D_apply_zero r₀_p q.2.1.1 with h | h
            · rw [h]; omega
            · rw [h]
              have hc := zmod_val_add_nat_cases (r₀_p 0) (u := 1) (by omega : 1 < boxHalf4D L 0)
              rw [Nat.cast_one] at hc
              rcases hc with hc | hc <;> omega
          have hr_ν : ((shiftSite4D r₀_p q.2.1.2) 0).val + 1 < L := by
            rcases shiftSite4D_apply_zero r₀_p q.2.1.2 with h | h
            · rw [h]; omega
            · rw [h]
              have hc := zmod_val_add_nat_cases (r₀_p 0) (u := 1) (by omega : 1 < boxHalf4D L 0)
              rw [Nat.cast_one] at hc
              rcases hc with hc | hc <;> omega
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          unfold rectBoundary at hq_mem ⊢
          dsimp only at hq_mem ⊢
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
          rcases hq_mem with h | h | h | h | h | h
          · left; apply hinj_emb_link; rw [he_emb, hproj_emb, h]
          · right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hr1, hproj_emb, h]
          · right; right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hr_μ, ← shiftSite4D_embedSite0 hr1, hproj_emb, h]
          · right; right; right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hr_ν, ← shiftSite4D_embedSite0 hr1, hproj_emb, h]
          · right; right; right; right; left; apply hinj_emb_link
            rw [he_emb, ← shiftSite4D_embedSite0 hr1, hproj_emb, h]
          · right; right; right; right; right; apply hinj_emb_link; rw [he_emb, hproj_emb, h])
        (fun r _ ↦ Prod.ext (projSite0_embedSite0 L r.1) rfl)
        (fun q hq ↦ by
          have hq_mem := (Finset.mem_filter.mp hq).2
          have hq_lt : (q.1 0).val < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hq_mem
            have hc := zmod_val_add_nat_cases (q.1 0) (u := u) (by omega : u < boxFull4D L 0)
            have hq_bound : (q.1 0).val < boxFull4D L 0 := ZMod.val_lt (q.1 0)
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [← he_u, he_val] at hc
            rcases hc with hc | hc <;> omega
          exact Prod.ext (embedSite0_projSite0 hq_lt) rfl)
        (fun r hr ↦ by
          have hr_mem := (Finset.mem_filter.mp hr).2
          have hr_time : (r.1 0).val + 2 < L := by
            obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hr_mem
            have hc := zmod_val_add_nat_cases (r.1 0) (u := u) (by omega : u < boxHalf4D L 0)
            have hr_lt : (r.1 0).val < boxHalf4D L 0 := ZMod.val_lt (r.1 0)
            rw [← he_u, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          rw [← hproj0_upd g, rect1x2Holonomy4D_halfProj0 _ r hr_time])
    -- 3. Patch staple equality
    have hpatch_eq : ∀ g : G,
        (∑ x ∈ Finset.univ.filter
            (fun x : Site4D (boxFull4D L) ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e),
          Φ (patchAt4D r₀ (Function.update ω e g) x)) =
        (∑ y ∈ Finset.univ.filter
            (fun y : Site4D (boxHalf4D L) ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) = e_h),
          Φ (patchAt4D r₀ (Function.update (halfProj0 G L ω) e_h g) y)) := by
      intro g
      symm
      refine Finset.sum_nbij'
        (embedSite0 L)
        (projSite0 L)
        (fun y hy ↦ by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hy).2
          have hy_time : (y 0).val + r₀ < L := by
            have hu : (i.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (i.1 0).isLt
            have hc := zmod_val_add_nat_cases (y 0) (by omega : (i.1 0).val < boxHalf4D L 0)
            have hy_lt : (y 0).val < boxHalf4D L 0 := ZMod.val_lt (y 0)
            have hi0 : (offsetSite4D y i.1) 0 = e_h.1 0 := congrFun (Prod.ext_iff.mp hi).1 0
            unfold offsetSite4D at hi0
            rw [hi0, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, i, ?_⟩
          rw [offsetSite4D_embedSite0 hy_time i.1, ← he_emb, ← hi])
        (fun x hx ↦ by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
          have hu : (i.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (i.1 0).isLt
          have hx_lt : (x 0).val + r₀ < L := by
            have hc := zmod_val_add_nat_cases (x 0) (by omega : (i.1 0).val < boxFull4D L 0)
            have hx_bound : (x 0).val < boxFull4D L 0 := ZMod.val_lt (x 0)
            have hi0 : (offsetSite4D x i.1) 0 = e.1 0 := congrFun (Prod.ext_iff.mp hi).1 0
            unfold offsetSite4D at hi0
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [hi0, he_val] at hc
            rcases hc with hc | hc <;> omega
          have hproj_emb : embedSite0 L (projSite0 L x) = x :=
            embedSite0_projSite0 (by omega)
          have hy_time : ((projSite0 L x) 0).val + r₀ < L := by
            rw [projSite0_val_zero (by omega)]; exact hx_lt
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, i, ?_⟩
          apply hinj_emb_link
          rw [he_emb, ← offsetSite4D_embedSite0 hy_time i.1, hproj_emb, hi])
        (fun y _ ↦ projSite0_embedSite0 L y)
        (fun x hx ↦ by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
          have hu : (i.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (i.1 0).isLt
          have hx_lt : (x 0).val < L := by
            have hc := zmod_val_add_nat_cases (x 0) (by omega : (i.1 0).val < boxFull4D L 0)
            have hx_bound : (x 0).val < boxFull4D L 0 := ZMod.val_lt (x 0)
            have hi0 : (offsetSite4D x i.1) 0 = e.1 0 := congrFun (Prod.ext_iff.mp hi).1 0
            unfold offsetSite4D at hi0
            have he_val : (e.1 0).val = linkTime e := rfl
            rw [hi0, he_val] at hc
            rcases hc with hc | hc <;> omega
          exact embedSite0_projSite0 hx_lt)
        (fun y hy ↦ by
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hy).2
          have hy_time : (y 0).val + r₀ < L := by
            have hu : (i.1 0).val ≤ r₀ := Nat.lt_succ_iff.mp (i.1 0).isLt
            have hc := zmod_val_add_nat_cases (y 0) (by omega : (i.1 0).val < boxHalf4D L 0)
            have hy_lt : (y 0).val < boxHalf4D L 0 := ZMod.val_lt (y 0)
            have hi0 : (offsetSite4D y i.1) 0 = e_h.1 0 := congrFun (Prod.ext_iff.mp hi).1 0
            unfold offsetSite4D at hi0
            rw [hi0, he_h_val] at hc
            rcases hc with hc | hc <;> omega
          rw [← hproj0_upd g, patchAt4D_halfProj0 _ y hy_time])
    -- Conclude equality of conditional densities!
    funext g
    let S_loc : G → ℝ := fun g' ↦
      β * stapleEnergy s (halfProj0 G L ω) e_h g' +
      c_rect * rectStapleEnergy s (halfProj0 G L ω) e_h g' +
      ∑ y ∈ Finset.univ.filter
          (fun y : Site4D (boxHalf4D L) ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) = e_h),
        Φ (patchAt4D r₀ (Function.update (halfProj0 G L ω) e_h g') y)
    have hWf_fact : ∃ C_f : ℝ, 0 < C_f ∧
        ∀ g' : G, W_f (Function.update ω e g') = C_f * Real.exp (S_loc g') := by
      let R_p : ℝ := ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D (boxFull4D L) ↦ ¬ e ∈ plaqBoundary p),
        s (plaquetteHolonomy4D ω p)
      let R_r : ℝ := ∑ r ∈ Finset.univ.filter
          (fun r : Rect1x2_4D (boxFull4D L) ↦ ¬ e ∈ rectBoundary r),
        s (rect1x2Holonomy4D ω r.1 r.2.1.1 r.2.1.2)
      let R_φ : ℝ := ∑ x ∈ Finset.univ.filter
          (fun x : Site4D (boxFull4D L) ↦ ¬ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e),
        Φ (patchAt4D r₀ ω x)
      refine ⟨Real.exp (β * R_p + c_rect * R_r + R_φ), Real.exp_pos _, fun g' ↦ ?_⟩
      have hr_sp : symanzikRectAction4D s (Function.update ω e g') =
          rectStapleEnergy s ω e g' + R_r := by
        rw [symanzikRectAction4D_eq_sum_rect1x2]; unfold rectStapleEnergy
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ e ∈ rectBoundary r)]
        congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
        exact congrArg s (rect1x2Holonomy4D_update_of_not_mem ω (Finset.mem_filter.mp hr).2 g')
      have hφ_sp : localPatchAction4D Φ (Function.update ω e g') =
          (∑ x ∈ Finset.univ.filter (fun x ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e),
            Φ (patchAt4D r₀ (Function.update ω e g') x)) + R_φ := by
        unfold localPatchAction4D
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e)]
        congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne_all : ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e :=
          fun i hi ↦ (Finset.mem_filter.mp hx).2 ⟨i, hi⟩
        rw [patchAt4D_update_of_forall_ne ω x hne_all g']
      dsimp [W_f, S_loc]
      unfold dressedBoltzmann4D symanzikPolymerTilt
      rw [wilsonBoltzmann4D_eq_exp_plaqSum, Su2OneLinkSharpRow4D.plaqSum_update_eq,
        hr_sp, hφ_sp, hplaq_eq g', hrect_eq g', hpatch_eq g', ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hWs_fact : ∃ C_s : ℝ, 0 < C_s ∧ ∀ g' : G,
        splitWeight W_h (Function.update ω e g') = C_s * Real.exp (S_loc g') := by
      let ω₀ := halfProj0 G L ω
      let R_p : ℝ := ∑ p ∈ Finset.univ.filter
          (fun p : Plaquette4D (boxHalf4D L) ↦ ¬ e_h ∈ plaqBoundary p),
        s (plaquetteHolonomy4D ω₀ p)
      let R_r : ℝ := ∑ r ∈ Finset.univ.filter
          (fun r : Rect1x2_4D (boxHalf4D L) ↦ ¬ e_h ∈ rectBoundary r),
        s (rect1x2Holonomy4D ω₀ r.1 r.2.1.1 r.2.1.2)
      let R_φ : ℝ := ∑ y ∈ Finset.univ.filter
          (fun y : Site4D (boxHalf4D L) ↦ ¬ ∃ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) = e_h),
        Φ (patchAt4D r₀ ω₀ y)
      refine ⟨W_h (halfProj1 G L ω) * Real.exp (β * R_p + c_rect * R_r + R_φ),
        mul_pos (hWh.pos _) (Real.exp_pos _), fun g' ↦ ?_⟩
      have hr_sp : symanzikRectAction4D s (Function.update ω₀ e_h g') =
          rectStapleEnergy s ω₀ e_h g' + R_r := by
        rw [symanzikRectAction4D_eq_sum_rect1x2]; unfold rectStapleEnergy
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ e_h ∈ rectBoundary r)]
        congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
        exact congrArg s (rect1x2Holonomy4D_update_of_not_mem ω₀ (Finset.mem_filter.mp hr).2 g')
      have hφ_sp : localPatchAction4D Φ (Function.update ω₀ e_h g') =
          (∑ y ∈ Finset.univ.filter
              (fun y ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) = e_h),
            Φ (patchAt4D r₀ (Function.update ω₀ e_h g') y)) + R_φ := by
        unfold localPatchAction4D
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun y ↦ ∃ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) = e_h)]
        congr 1; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hne_all : ∀ i : PatchLinkIdx r₀, (offsetSite4D y i.1, i.2) ≠ e_h :=
          fun i hi ↦ (Finset.mem_filter.mp hy).2 ⟨i, hi⟩
        rw [patchAt4D_update_of_forall_ne ω₀ y hne_all g']
      have hWh0 : W_h (Function.update ω₀ e_h g') =
          Real.exp (β * R_p + c_rect * R_r + R_φ) * Real.exp (S_loc g') := by
        dsimp [W_h, S_loc, ω₀]
        unfold dressedBoltzmann4D symanzikPolymerTilt
        rw [wilsonBoltzmann4D_eq_exp_plaqSum, Su2OneLinkSharpRow4D.plaqSum_update_eq,
          hr_sp, hφ_sp, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      unfold splitWeight
      rw [hproj1_const g', hproj0_upd g', hWh0]
      ring
    obtain ⟨C_f, hCf, hWf_eq⟩ := hWf_fact
    obtain ⟨C_s, hCs, hWs_eq⟩ := hWs_fact
    unfold Measure.cond Measure.zsite
    rw [hWf_eq g, hWs_eq g]
    simp_rw [hWf_eq, hWs_eq]
    rw [integral_const_mul, integral_const_mul,
      mul_div_mul_left _ _ hCf.ne', mul_div_mul_left _ _ hCs.ne']
  · exact Measure.tv_le_one (probHaar G) _ _
      (Measure.cond_nonneg hWf e ω) (Measure.cond_nonneg hWs e ω)
      (Measure.cond_integrable hWf e ω) (Measure.cond_integrable hWs e ω)
      (Measure.cond_integral hWf e ω) (Measure.cond_integral hWs e ω)


/-! ## Section 5 (`DDB5`): Midpoint Site Generator, `comparison_level` Weld & Wrapping Budget -/

lemma continuous_symanzikRectAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) :
    Continuous (symanzikRectAction4D (N := N) s) := by
  unfold symanzikRectAction4D rect1x2Holonomy4D
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
  let x_μ := shiftSite4D x μ
  let x_2μ := shiftSite4D x_μ μ
  let x_ν := shiftSite4D x ν
  let x_νμ := shiftSite4D x_ν μ
  exact ((((((continuous_apply (x, μ)).mul (continuous_apply (x_μ, μ))).mul
    (continuous_apply (x_2μ, ν))).mul
    (continuous_apply (x_νμ, μ)).inv).mul (continuous_apply (x_ν, μ)).inv).mul
    (continuous_apply (x, ν)).inv)

/-- Temporal midpoint site `(L / 2, 0, 0, 0)` on `boxHalf4D L`. -/
def midSiteHalf (L : ℕ) [NeZero L] : Site4D (boxHalf4D L) :=
  Fin.cases (((L / 2 : ℕ) : ZMod (boxHalf4D L 0))) (fun _ ↦ 0)

/-- Temporal midpoint site `(L / 2, 0, 0, 0)` embedded in the bottom half of `boxFull4D L`. -/
def midSiteFull (L : ℕ) [NeZero L] : Site4D (boxFull4D L) :=
  embedSite0 L (midSiteHalf L)

lemma midSiteHalf_val_zero (L : ℕ) [NeZero L] (hL2 : 2 ≤ L) :
    (midSiteHalf L 0).val = L / 2 := by
  have hlt : L / 2 < boxHalf4D L 0 := by simp only [boxHalf4D_zero]; omega
  exact ZMod.val_natCast_of_lt hlt

lemma midSiteFull_val_zero (L : ℕ) [NeZero L] (hL2 : 2 ≤ L) :
    (midSiteFull L 0).val = L / 2 := by
  unfold midSiteFull
  rw [embedSite0_val_zero, midSiteHalf_val_zero L hL2]

/-- Single-site local generator whose sum over `x : Site4D N` equals
    `β * plaqSum s U + c_rect * symanzikRectAction4D s U + localPatchAction4D Φ U`. -/
def dressedSiteTerm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  β * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))) +
  c_rect * (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)) +
  Φ (patchAt4D r₀ U x)

lemma continuous_dressedSiteTerm {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ) (x : Site4D N) :
    Continuous (dressedSiteTerm s β c_rect Φ x) := by
  let ca : ∀ e : Link4D N, Continuous (fun U : Link4D N → G ↦ U e) := fun e ↦ continuous_apply e
  unfold dressedSiteTerm
  refine ((continuous_const.mul ?_).add (continuous_const.mul ?_)).add
    (hΦ.comp (continuous_patchAt4D r₀ x))
  · refine continuous_finsetSum _ fun pq _ ↦ hs.comp ?_
    unfold plaquetteHolonomy4D
    exact (((ca _).mul (ca _)).mul (ca _).inv).mul (ca _).inv
  · refine continuous_finsetSum _ fun μ _ ↦ continuous_finsetSum _ fun ν _ ↦ hs.comp ?_
    unfold rect1x2Holonomy4D
    dsimp only
    exact ((((((ca _).mul (ca _)).mul (ca _)).mul (ca _).inv).mul (ca _).inv).mul (ca _).inv)

lemma sum_dressedSiteTerm_eq {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] (s : G → ℝ) (β c_rect : ℝ)
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) (U : Link4D N → G) :
    (∑ x : Site4D N, dressedSiteTerm s β c_rect Φ x U) =
      c_rect * symanzikRectAction4D s U + (β * plaqSum s U + localPatchAction4D Φ U) := by
  unfold dressedSiteTerm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hp : (∑ x : Site4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      s (plaquetteHolonomy4D U (x, pq))) = plaqSum s U := by
    unfold plaqSum
    exact (Fintype.sum_prod_type (fun p : Plaquette4D N ↦ s (plaquetteHolonomy4D U p))).symm
  have hr : (∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      s (rect1x2Holonomy4D U x μ ν)) = symanzikRectAction4D s U := rfl
  have hφ : (∑ x : Site4D N, Φ (patchAt4D r₀ U x)) = localPatchAction4D Φ U := rfl
  rw [hp, hr, hφ]
  ring

private lemma shiftSite4D_add_right {N : Fin 4 → ℕ} (y v : Site4D N) (μ : Fin 4) :
    shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
  rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single]
  abel_nf

lemma dressedSiteTerm_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] [MeasurableSpace G]
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (x v : Site4D N) (U : Link4D N → G) :
    dressedSiteTerm s β c_rect Φ (x + v) (shiftConfig v U) = dressedSiteTerm s β c_rect Φ x U := by
  unfold dressedSiteTerm
  have hp : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      plaquetteHolonomy4D (shiftConfig v U) (x + v, pq) = plaquetteHolonomy4D U (x, pq) := by
    intro pq
    unfold plaquetteHolonomy4D
    dsimp only
    rw [shiftSite4D_add_right x v pq.1.1, shiftSite4D_add_right x v pq.1.2,
      shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  have hr : ∀ μ ν : Fin 4,
      rect1x2Holonomy4D (shiftConfig v U) (x + v) μ ν = rect1x2Holonomy4D U x μ ν := by
    intro μ ν
    unfold rect1x2Holonomy4D
    dsimp only
    rw [shiftSite4D_add_right x v μ, shiftSite4D_add_right (shiftSite4D x μ) v μ,
      shiftSite4D_add_right x v ν, shiftSite4D_add_right (shiftSite4D x ν) v μ,
      shiftConfig_apply, shiftConfig_apply, shiftConfig_apply,
      shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]
  simp_rw [hp, hr, patchAt4D_shiftConfig r₀ x v U]

lemma dressedSiteTerm_midSiteFull_eq {G : Type*} [Group G] [MeasurableSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    (s : G → ℝ) (β c_rect : ℝ) (Φ : (PatchLinkIdx r₀ → G) → ℝ)
    (V : Link4D (boxFull4D L) → G) :
    dressedSiteTerm s β c_rect Φ (midSiteFull L) V =
      dressedSiteTerm s β c_rect Φ (midSiteHalf L) (halfProj0 G L V) := by
  have hmid : (midSiteHalf L 0).val = L / 2 := midSiteHalf_val_zero L (by omega)
  have ht1 : (midSiteHalf L 0).val + 1 < L := by omega
  have ht2 : (midSiteHalf L 0).val + 2 < L := by omega
  have htr : (midSiteHalf L 0).val + r₀ < L := by omega
  unfold dressedSiteTerm midSiteFull
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun pq _ ↦ congrArg s ?_
      exact (plaquetteHolonomy4D_halfProj0 V (midSiteHalf L, pq) ht1).symm
    · congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν hν ↦ congrArg s ?_
      have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
      exact (rect1x2Holonomy4D_halfProj0 V (midSiteHalf L, ⟨(μ, ν), hne⟩) ht2).symm
  · exact congrArg Φ (patchAt4D_halfProj0 V (midSiteHalf L) htr).symm

/-- Linkwise oscillation bound vector for `dressedSiteTerm s β c_rect Φ x`. -/
def dressedSiteOsc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (b β c_rect : ℝ) (d_Φ : PatchLinkIdx r₀ → ℝ) (x : Site4D N) (e : Link4D N) : ℝ :=
  (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      if e ∈ plaqBoundary (x, pq) then 2 * b * |β| else 0) +
  (∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
      if e ∈ rectBoundary (x, μν) then 2 * b * |c_rect| else 0) +
  (∑ i : PatchLinkIdx r₀, if (offsetSite4D x i.1, i.2) = e then d_Φ i else 0)

lemma dressedSiteTerm_obs {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ) (x : Site4D N) :
    Measure.Obs (dressedSiteTerm s β c_rect Φ x) (6 * b * |β| + 12 * b * |c_rect| + B_Φ) := by
  refine ⟨(continuous_dressedSiteTerm hs β c_rect hΦ x).measurable, fun U ↦ ?_⟩
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hp : |β * ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))| ≤
      6 * b * |β| := by
    rw [abs_mul]
    have hsum : |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D U (x, pq))| ≤ 6 * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hb _).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
      push_cast; linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg β)]
  have hr : |c_rect * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| ≤
      12 * b * |c_rect| := by
    rw [abs_mul]
    have hsum :
        |∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| ≤ 12 * b := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hμ : ∀ μ : Fin 4,
          |∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)| ≤ 3 * b := fun μ ↦ by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hb _).trans ?_)
        have hc : (Finset.univ.erase μ).card = 3 := by fin_cases μ <;> decide
        rw [Finset.sum_const, hc, nsmul_eq_mul]
        push_cast; linarith
      refine (Finset.sum_le_sum fun μ _ ↦ hμ μ).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg c_rect)]
  have hφ := hΦb (patchAt4D r₀ U x)
  unfold dressedSiteTerm
  have h1 := abs_add_le
    (β * ∑ pq, s (plaquetteHolonomy4D U (x, pq)) +
      c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν))
    (Φ (patchAt4D r₀ U x))
  have h2 := abs_add_le
    (β * ∑ pq, s (plaquetteHolonomy4D U (x, pq)))
    (c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν))
  linarith

lemma dressedSiteTerm_oscBound {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    (hrN : ∀ μ : Fin 4, r₀ < N μ)
    {G : Type*} [Group G] {s : G → ℝ} {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ}
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (x : Site4D N) :
    Measure.OscBound (dressedSiteTerm s β c_rect Φ x) (dressedSiteOsc b β c_rect d_Φ x) := by
  intro e ω g g'
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  -- Plaquette difference at `x`
  have hp : |β * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D (Function.update ω e g) (x, pq))) -
      β * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        s (plaquetteHolonomy4D (Function.update ω e g') (x, pq)))| ≤
      ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        if e ∈ plaqBoundary (x, pq) then 2 * b * |β| else 0 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    split_ifs with hmem
    · have h1 := hb (plaquetteHolonomy4D (Function.update ω e g) (x, pq))
      have h2 := hb (plaquetteHolonomy4D (Function.update ω e g') (x, pq))
      have h3 := abs_sub (s (plaquetteHolonomy4D (Function.update ω e g) (x, pq)))
        (s (plaquetteHolonomy4D (Function.update ω e g') (x, pq)))
      nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (abs_nonneg β)]
    · have hnot : ∀ u : G, plaquetteHolonomy4D (Function.update ω e u) (x, pq) =
          plaquetteHolonomy4D ω (x, pq) := by
        intro u
        unfold plaqBoundary at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        obtain ⟨h1, h2, h3, h4⟩ := hmem
        unfold plaquetteHolonomy4D
        dsimp only
        rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
          Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4)]
      rw [hnot g, hnot g', sub_self, abs_zero, mul_zero]
  -- Rectangle difference at `x`
  have hr_reindex : ∀ U : Link4D N → G,
      (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D U x μ ν)) =
      ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 }, s (rect1x2Holonomy4D U x μν.1.1 μν.1.2) := by
    intro U
    rw [Finset.sum_sigma' Finset.univ (fun μ : Fin 4 ↦ Finset.univ.erase μ)]
    refine Finset.sum_nbij'
      (fun p : Σ _ : Fin 4, Fin 4 ↦
        if h : p.1 ≠ p.2 then (⟨(p.1, p.2), h⟩ : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 })
        else ⟨(0, 1), by decide⟩)
      (fun q : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 } ↦ ⟨q.1.1, q.1.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun q _ ↦ Finset.mem_sigma.mpr
        ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨q.2.symm, Finset.mem_univ _⟩⟩)
      (fun p hp_m ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp_m).2).1.symm
        simp [hne])
      (fun q _ ↦ by ext <;> simp [q.2])
      (fun p hp_m ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp_m).2).1.symm
        simp [hne])
  have hr : |c_rect * (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D (Function.update ω e g) x μ ν)) -
      c_rect * (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        s (rect1x2Holonomy4D (Function.update ω e g') x μ ν))| ≤
      ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        if e ∈ rectBoundary (x, μν) then 2 * b * |c_rect| else 0 := by
    rw [hr_reindex, hr_reindex, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg c_rect)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun μν _ ↦ ?_
    split_ifs with hmem
    · have h1 := hb (rect1x2Holonomy4D (Function.update ω e g) x μν.1.1 μν.1.2)
      have h2 := hb (rect1x2Holonomy4D (Function.update ω e g') x μν.1.1 μν.1.2)
      have h3 := abs_sub (s (rect1x2Holonomy4D (Function.update ω e g) x μν.1.1 μν.1.2))
        (s (rect1x2Holonomy4D (Function.update ω e g') x μν.1.1 μν.1.2))
      nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add h1 h2)) (abs_nonneg c_rect)]
    · rw [rect1x2Holonomy4D_update_of_not_mem (r := (x, μν)) ω hmem g,
        rect1x2Holonomy4D_update_of_not_mem (r := (x, μν)) ω hmem g', sub_self, abs_zero, mul_zero]
  -- Patch difference at `x`
  have hφ : |Φ (patchAt4D r₀ (Function.update ω e g) x) -
      Φ (patchAt4D r₀ (Function.update ω e g') x)| ≤
      ∑ i : PatchLinkIdx r₀, if (offsetSite4D x i.1, i.2) = e then d_Φ i else 0 := by
    by_cases hex : ∃ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) = e
    · obtain ⟨i₀, hi₀⟩ := hex
      have hbd : |Φ (patchAt4D r₀ (Function.update ω e g) x) -
          Φ (patchAt4D r₀ (Function.update ω e g') x)| ≤ d_Φ i₀ := by
        rw [← hi₀, patchAt4D_update_eq hrN ω x i₀ g, patchAt4D_update_eq hrN ω x i₀ g']
        exact hosc i₀ (patchAt4D r₀ ω x) g g'
      refine hbd.trans ?_
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i : PatchLinkIdx r₀ ↦ if (offsetSite4D x i.1, i.2) = e then d_Φ i else 0)
        (fun i _ ↦ by split_ifs; exacts [hd i, le_rfl])
        (Finset.mem_univ i₀))
      simp [hi₀]
    · have hall : ∀ i : PatchLinkIdx r₀, (offsetSite4D x i.1, i.2) ≠ e :=
        fun i hi ↦ hex ⟨i, hi⟩
      rw [patchAt4D_update_of_forall_ne ω x hall g,
        patchAt4D_update_of_forall_ne ω x hall g', sub_self, abs_zero]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hd i, le_rfl]
  unfold dressedSiteTerm dressedSiteOsc
  have halg :
      (β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g) (x, pq)) +
        c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g) x μ ν) +
        Φ (patchAt4D r₀ (Function.update ω e g) x)) -
      (β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g') (x, pq)) +
        c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g') x μ ν) +
        Φ (patchAt4D r₀ (Function.update ω e g') x)) =
      (β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g) (x, pq)) -
        β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g') (x, pq))) +
      (c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g) x μ ν) -
        c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g') x μ ν)) +
      (Φ (patchAt4D r₀ (Function.update ω e g) x) -
        Φ (patchAt4D r₀ (Function.update ω e g') x)) := by
    ring
  rw [halg]
  have ha1 := abs_add_le
    ((β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g) (x, pq)) -
        β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g') (x, pq))) +
      (c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g) x μ ν) -
        c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ,
          s (rect1x2Holonomy4D (Function.update ω e g') x μ ν)))
    (Φ (patchAt4D r₀ (Function.update ω e g) x) - Φ (patchAt4D r₀ (Function.update ω e g') x))
  have ha2 := abs_add_le
    (β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g) (x, pq)) -
      β * ∑ pq, s (plaquetteHolonomy4D (Function.update ω e g') (x, pq)))
    (c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D (Function.update ω e g) x μ ν) -
      c_rect * ∑ μ, ∑ ν ∈ Finset.univ.erase μ, s (rect1x2Holonomy4D (Function.update ω e g') x μ ν))
  linarith

lemma sum_dressedSiteOsc_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ}
    {b : ℝ} (hb0 : 0 ≤ b) (β c_rect : ℝ) {d_Φ : PatchLinkIdx r₀ → ℝ} (x : Site4D N) :
    ∑ e : Link4D N, dressedSiteOsc b β c_rect d_Φ x e ≤
      48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i := by
  unfold dressedSiteOsc
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hp : (∑ e : Link4D N, ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      if e ∈ plaqBoundary (x, pq) then 2 * b * |β| else 0) ≤ 48 * b * |β| := by
    rw [Finset.sum_comm]
    have h4 : ∀ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (∑ e : Link4D N, if e ∈ plaqBoundary (x, pq) then 2 * b * |β| else 0) ≤
        4 * (2 * b * |β|) := by
      intro pq
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hc4 : (plaqBoundary (x, pq)).card ≤ 4 := by
        unfold plaqBoundary
        dsimp only
        have c1 := Finset.card_insert_le (x, pq.1.1)
          {(shiftSite4D x pq.1.1, pq.1.2), (shiftSite4D x pq.1.2, pq.1.1), (x, pq.1.2)}
        have c2 := Finset.card_insert_le (shiftSite4D x pq.1.1, pq.1.2)
          {(shiftSite4D x pq.1.2, pq.1.1), (x, pq.1.2)}
        have c3 := Finset.card_insert_le (shiftSite4D x pq.1.2, pq.1.1) {(x, pq.1.2)}
        rw [Finset.card_singleton] at c3
        omega
      have hc4' : ((plaqBoundary (x, pq)).card : ℝ) ≤ 4 := by exact_mod_cast hc4
      exact mul_le_mul_of_nonneg_right hc4' (by positivity)
    refine (Finset.sum_le_sum fun pq _ ↦ h4 pq).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
    push_cast; linarith
  have hr : (∑ e : Link4D N, ∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
      if e ∈ rectBoundary (x, μν) then 2 * b * |c_rect| else 0) ≤ 144 * b * |c_rect| := by
    rw [Finset.sum_comm]
    have h6 : ∀ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
        (∑ e : Link4D N, if e ∈ rectBoundary (x, μν) then 2 * b * |c_rect| else 0) ≤
        6 * (2 * b * |c_rect|) := by
      intro μν
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hc6 : ((rectBoundary (x, μν)).card : ℝ) ≤ 6 := by
        exact_mod_cast card_rectBoundary_le_six (x, μν)
      exact mul_le_mul_of_nonneg_right hc6 (by positivity)
    refine (Finset.sum_le_sum fun μν _ ↦ h6 μν).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_orderedDistinctAxes4D, nsmul_eq_mul]
    push_cast; linarith
  have hφ : (∑ e : Link4D N, ∑ i : PatchLinkIdx r₀,
      if (offsetSite4D x i.1, i.2) = e then d_Φ i else 0) = ∑ i : PatchLinkIdx r₀, d_Φ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

lemma dressedSiteOsc_midSiteFull_eq_zero {L r₀ : ℕ} [NeZero L]
    (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    (b β c_rect : ℝ) (d_Φ : PatchLinkIdx r₀ → ℝ)
    (e : Link4D (boxFull4D L)) (hlev : 1 < torusCircleLev L r₀ e) :
    dressedSiteOsc b β c_rect d_Φ (midSiteFull L) e = 0 := by
  have hr2L : 2 * r₀ < boxFull4D L 0 := by change 2 * r₀ < 2 * L; omega
  have hmid : (midSiteFull L 0).val = L / 2 := midSiteFull_val_zero L (by omega)
  have hrefute : ∀ u : ℕ, u ≤ r₀ →
      e.1 0 = midSiteFull L 0 + (u : ZMod (boxFull4D L 0)) → False := by
    intro u hu he_u
    have hd := torusTimeDist_of_common_base hr2L (midSiteFull L 0) hu (Nat.zero_le r₀)
    have h0 : (midSiteFull L 0 + ((0 : ℕ) : ZMod (boxFull4D L 0))).val = L / 2 := by
      rw [Nat.cast_zero, add_zero, hmid]
    rw [← he_u, h0] at hd
    have hdiv : torusCircleLev L r₀ e ≤ 1 := by
      unfold torusCircleLev linkTime
      exact (Nat.div_le_div_right hd).trans (by rw [Nat.div_self (by omega : 0 < r₀)])
    omega
  unfold dressedSiteOsc
  have hp0 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
      if e ∈ plaqBoundary (midSiteFull L, pq) then 2 * b * |β| else 0) = 0 := by
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    split_ifs with hm
    · obtain ⟨u, hu, he_u⟩ := offset_of_mem_plaqBoundary hm
      exact absurd he_u (hrefute u (by omega))
    · rfl
  have hr0 : (∑ μν : { μν : Fin 4 × Fin 4 // μν.1 ≠ μν.2 },
      if e ∈ rectBoundary (midSiteFull L, μν) then 2 * b * |c_rect| else 0) = 0 := by
    refine Finset.sum_eq_zero fun μν _ ↦ ?_
    split_ifs with hm
    · obtain ⟨u, hu, he_u⟩ := offset_of_mem_rectBoundary hm
      exact absurd he_u (hrefute u (by omega))
    · rfl
  have hφ0 : (∑ i : PatchLinkIdx r₀,
      if (offsetSite4D (midSiteFull L) i.1, i.2) = e then d_Φ i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hm
    · have he_u : e.1 0 = midSiteFull L 0 + ((i.1 0).val : ZMod (boxFull4D L 0)) := by
        rw [← hm]; rfl
      exact absurd he_u (hrefute (i.1 0).val (Nat.lt_succ_iff.mp (i.1 0).isLt))
    · rfl
  rw [hp0, hr0, hφ0, add_zero, add_zero]

lemma cutDiscrep_eq_zero_of_torusCircleLev_lt {L r₀ : ℕ} [NeZero L]
    (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    (e : Link4D (boxFull4D L)) (hlev : torusCircleLev L r₀ e < 1 + (L / (2 * r₀) - 2)) :
    cutDiscrep L r₀ e = 0 := by
  have hm_ge : 3 ≤ L / (2 * r₀) := by
    have : 3 * (2 * r₀) ≤ L := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r₀)).mpr this
  have hmul2 : 2 * ((L / (2 * r₀)) * r₀) ≤ L := by
    calc 2 * ((L / (2 * r₀)) * r₀) = L / (2 * r₀) * (2 * r₀) := by ring
      _ ≤ L := Nat.div_mul_le_self L (2 * r₀)
  have hqr : (L / (2 * r₀)) * r₀ ≤ L / 2 := by omega
  have h1R : 1 + (L / (2 * r₀) - 2) = L / (2 * r₀) - 1 := by omega
  rw [h1R] at hlev
  unfold torusCircleLev at hlev
  have hdist_lt : torusTimeDist (2 * L) (linkTime e) (L / 2) < (L / (2 * r₀) - 1) * r₀ :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < r₀)).mp hlev
  have hrhs_le : (L / (2 * r₀) - 1) * r₀ ≤ L / 2 - r₀ := by
    rw [Nat.sub_mul, one_mul]
    omega
  have htd : torusTimeDist (2 * L) (linkTime e) (L / 2) < L / 2 - r₀ :=
    lt_of_lt_of_le hdist_lt hrhs_le
  have het : linkTime e < 2 * L := ZMod.val_lt (e.1 0)
  have hmoat : r₀ ≤ linkTime e ∧ linkTime e + r₀ < L := by
    unfold torusTimeDist Nat.dist at htd
    omega
  unfold cutDiscrep
  simp only [hmoat, and_self, ↓reduceIte]

lemma sum_cutDiscrep_le {L r₀ : ℕ} [NeZero L] :
    ∑ e : Link4D (boxFull4D L), cutDiscrep L r₀ e ≤ 64 * (L : ℝ) ^ 4 := by
  have h1 : ∀ e : Link4D (boxFull4D L), cutDiscrep L r₀ e ≤ 1 := fun e ↦ by
    unfold cutDiscrep; split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (Link4D (boxFull4D L)) = 64 * L ^ 4 := by
    rw [card_link4D]
    simp [Fin.prod_univ_four, boxFull4D]
    ring
  exact_mod_cast hcard.le

/-! ### Growth Inequality (`13107200 * L ^ 8 ≤ 2 ^ (L / (2 * r₀) - 2)` for `L ≥ 128 * r₀ ^ 2`) -/

private lemma succ_pow16_le_two_mul_pow16 {n : ℕ} (hn : 128 ≤ n) :
    (n + 1) ^ 16 ≤ 2 * n ^ 16 := by
  have hlin : 128 * (n + 1) ≤ 129 * n := by omega
  have hpow : (128 * (n + 1)) ^ 16 ≤ (129 * n) ^ 16 := Nat.pow_le_pow_left hlin 16
  rw [mul_pow, mul_pow] at hpow
  have hnum : (129 : ℕ) ^ 16 ≤ 2 * 128 ^ 16 := by norm_num
  have hstep : 128 ^ 16 * (n + 1) ^ 16 ≤ 128 ^ 16 * (2 * n ^ 16) := by
    calc 128 ^ 16 * (n + 1) ^ 16 ≤ 129 ^ 16 * n ^ 16 := hpow
      _ ≤ (2 * 128 ^ 16) * n ^ 16 := Nat.mul_le_mul_right (n ^ 16) hnum
      _ = 128 ^ 16 * (2 * n ^ 16) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma real_pow16_le_two_pow (k : ℕ) :
    (13107200 : ℝ) * (((k : ℝ) + 129) ^ 16) ≤ (2 : ℝ) ^ (k + 166) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hstep_nat := succ_pow16_le_two_mul_pow16 (n := k + 129) (by omega)
    have hstep : (((k : ℝ) + 129 + 1) ^ 16) ≤ 2 * (((k : ℝ) + 129) ^ 16) := by
      exact_mod_cast hstep_nat
    have heq1 : (((k + 1 : ℕ) : ℝ) + 129) = ((k : ℝ) + 129 + 1) := by push_cast; ring
    have heq2 : (k + 1) + 166 = (k + 166) + 1 := by omega
    rw [heq1, heq2, pow_succ (2 : ℝ) (k + 166)]
    linarith [mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 13107200)]

lemma ddb_tail_bound_le_inv160 {L r₀ : ℕ} (hr₀ : 2 ≤ r₀) (hL : 128 * r₀ ^ 2 ≤ L)
    {D_osc : ℝ} (_hD0 : 0 ≤ D_osc) (hD : D_osc ≤ 20) :
    2048 * (L : ℝ) ^ 8 * D_osc * (1 / 2 : ℝ) ^ (L / (2 * r₀) - 2) ≤ 1 / 160 := by
  let m : ℕ := L / (2 * r₀)
  have hm_64r : 64 * r₀ ≤ m := by
    have h1 : (64 * r₀) * (2 * r₀) ≤ L := by nlinarith
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * r₀)).mpr h1
  have hm_128 : 128 ≤ m := by omega
  have hL_lt : L < (2 * r₀) * (m + 1) :=
    Nat.lt_mul_div_succ L (by positivity : 0 < 2 * r₀)
  have h32L : 32 * L ≤ (m + 1) ^ 2 := by
    have h1 : 32 * L ≤ (64 * r₀) * (m + 1) := by linarith
    have h2 : (64 * r₀) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hm_64r
    nlinarith
  have h32L_real : (32 : ℝ) * (L : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by exact_mod_cast h32L
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_128
  have hm1_eq : ((m : ℝ) + 1) = (k : ℝ) + 129 := by
    have : m + 1 = k + 129 := by omega
    exact_mod_cast this
  have hpow8_real : ((32 : ℝ) ^ 8) * (L : ℝ) ^ 8 ≤ (((k : ℝ) + 129) ^ 16) := by
    have hp : ((32 : ℝ) * (L : ℝ)) ^ 8 ≤ (((m : ℝ) + 1) ^ 2) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h32L_real 8
    rw [mul_pow, hm1_eq, ← pow_mul] at hp
    exact hp
  have hmain_real : (6553600 : ℝ) * (L : ℝ) ^ 8 ≤ (2 : ℝ) ^ (m - 2) := by
    have hm_sub : m - 2 = k + 126 := by omega
    rw [hm_sub]
    have hexp_split : (2 : ℝ) ^ (k + 166) = ((32 : ℝ) ^ 8) * (2 : ℝ) ^ (k + 126) := by
      have h166 : k + 166 = 40 + (k + 126) := by omega
      have h32_8 : (2 : ℝ) ^ 40 = (32 : ℝ) ^ 8 := by norm_num
      rw [h166, pow_add, h32_8]
    have h1 := real_pow16_le_two_pow k
    rw [hexp_split] at h1
    have h32_pos : (0 : ℝ) < (32 : ℝ) ^ 8 := by positivity
    have h2 : ((32 : ℝ) ^ 8) * ((13107200 : ℝ) * (L : ℝ) ^ 8) ≤
        ((32 : ℝ) ^ 8) * (2 : ℝ) ^ (k + 126) := by
      have hmul := mul_le_mul_of_nonneg_left hpow8_real (by norm_num : (0 : ℝ) ≤ 13107200)
      linarith
    have h3 : (13107200 : ℝ) * (L : ℝ) ^ 8 ≤ (2 : ℝ) ^ (k + 126) :=
      le_of_mul_le_mul_left h2 h32_pos
    have hL8_nn : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 2) := by positivity
  have hhalf_pow : ((1 / 2 : ℝ) ^ (m - 2)) = ((2 : ℝ) ^ (m - 2))⁻¹ := by
    rw [one_div, inv_pow]
  change 2048 * (L : ℝ) ^ 8 * D_osc * (1 / 2 : ℝ) ^ (m - 2) ≤ 1 / 160
  rw [hhalf_pow]
  have hD_step : 2048 * (L : ℝ) ^ 8 * D_osc ≤ 40960 * (L : ℝ) ^ 8 := by
    have hL8_nn : (0 : ℝ) ≤ (L : ℝ) ^ 8 := by positivity
    linarith [mul_le_mul_of_nonneg_left hD hL8_nn]
  have hfin : 40960 * (L : ℝ) ^ 8 * ((2 : ℝ) ^ (m - 2))⁻¹ ≤ 1 / 160 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right hD_step (inv_nonneg.mpr hpow_pos.le)).trans hfin

/-! ### Core `DDB5` Theorems -/

private lemma swapDefect4D_at_zero_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (L : ℕ) [NeZero L] :
    swapDefect4D G s 0 L = 0 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  rw [swapDefect4D_of_nonneg G s (le_rfl : (0 : ℝ) ≤ 0) hL]
  have hZ : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)], wilsonPartition4D G s 0 N = 1 := by
    intro N _
    unfold wilsonPartition4D wilsonBoltzmann4D wilsonAction4D
    simp
  rw [hZ (boxHalf4D L), hZ (boxFull4D L), Real.log_one, mul_zero, sub_zero]

/-- **DDB5a (`abs_dressedSwapDefect4D_local_le_of_alpha_half`):**
    Master split-torus + `comparison_level` swap-defect bound for any local dressed action
    `β * plaqSum + c_rect * symanzikRectAction4D + localPatchAction4D Φ` (`2 ≤ r₀`, `6 * r₀ ≤ L`)
    whose linearly scaled weights `t ∈ [0, 1]` on `boxFull4D L` admit `RangeOne` interdependence
    matrices along `torusCircleLev L r₀` with row sum `≤ 1 / 2`. -/
theorem abs_dressedSwapDefect4D_local_le_of_alpha_half
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 6 * r₀ ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (hrow_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ C_t : Link4D (boxFull4D L) → Link4D (boxFull4D L) → ℝ,
        (∀ e e', 0 ≤ C_t e e') ∧
        Measure.Interdep (probHaar G)
          (dressedBoltzmann4D (N := boxFull4D L) s (t * β) (t * c_rect)
            (localPatchAction4D (fun p ↦ t * Φ p))) C_t ∧
        (∀ e, ∑ e', C_t e e' ≤ 1 / 2) ∧
        RangeOne C_t (torusCircleLev L r₀)) :
    let D_osc := 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i
    |dressedSwapDefect4D G s β c_rect L
        (localPatchAction4D (N := boxHalf4D L) Φ)
        (localPatchAction4D (N := boxFull4D L) Φ)| ≤
      2048 * (L : ℝ) ^ 8 * D_osc * (1 / 2 : ℝ) ^ (L / (2 * r₀) - 2) := by
  intro D_osc
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ 1))
  have hrN_full : ∀ μ : Fin 4, r₀ < boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change r₀ < 2 * L <;> omega
  let K'_h : (Link4D (boxHalf4D L) → G) → ℝ := fun U ↦
    β * plaqSum s U + localPatchAction4D Φ U
  let K'_f : (Link4D (boxFull4D L) → G) → ℝ := fun V ↦
    β * plaqSum s V + localPatchAction4D Φ V
  have hplaq_cont : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      Continuous (plaqSum (N := N) s) := by
    intro N _
    let ca : ∀ e : Link4D N, Continuous (fun U : Link4D N → G ↦ U e) := fun e ↦ continuous_apply e
    unfold plaqSum
    refine continuous_finsetSum _ fun p _ ↦ hs.comp ?_
    unfold plaquetteHolonomy4D
    exact (((ca _).mul (ca _)).mul (ca _).inv).mul (ca _).inv
  have hK'h_cont : Continuous K'_h :=
    (continuous_const.mul (hplaq_cont (boxHalf4D L))).add (continuous_localPatchAction4D hΦ)
  have hK'f_cont : Continuous K'_f :=
    (continuous_const.mul (hplaq_cont (boxFull4D L))).add (continuous_localPatchAction4D hΦ)
  -- Identify `dressedSwapDefect4D` at `(β, c_rect, K_loc)` with `(0, c_rect, β * plaqSum + K_loc)`
  have hdef_eq : dressedSwapDefect4D G s β c_rect L
      (localPatchAction4D (N := boxHalf4D L) Φ)
      (localPatchAction4D (N := boxFull4D L) Φ) =
      dressedSwapDefect4D G s 0 c_rect L K'_h K'_f := by
    have hZ_eq : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
        dressedPartition4D G s β c_rect N (localPatchAction4D Φ) =
          dressedPartition4D G s 0 c_rect N (fun U ↦ β * plaqSum s U + localPatchAction4D Φ U) := by
      intro N _
      unfold dressedPartition4D dressedBoltzmann4D symanzikPolymerTilt
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      dsimp only
      rw [wilsonBoltzmann4D_eq_exp_plaqSum, wilsonBoltzmann4D_eq_exp_plaqSum,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    unfold dressedSwapDefect4D
    rw [hZ_eq (boxHalf4D L), hZ_eq (boxFull4D L)]
  rw [hdef_eq]
  have hsub_eq : dressedSwapDefect4D G s 0 c_rect L K'_h K'_f =
      dressedSwapDefect4D G s 0 c_rect L K'_h K'_f - swapDefect4D G s 0 L := by
    rw [swapDefect4D_at_zero_eq_zero G s L, sub_zero]
  rw [hsub_eq]
  refine dressedSwapDefect4D_to_wilson_tilted_le G hs (c_rect := c_rect)
    (le_rfl : (0 : ℝ) ≤ 0) hK'h_cont hK'f_cont ?_
  intro t ht
  let R_h := symanzikPolymerTilt s c_rect K'_h
  let R_f := symanzikPolymerTilt s c_rect K'_f
  have hRh_cont : Continuous R_h :=
    (continuous_const.mul (continuous_symanzikRectAction4D hs)).add hK'h_cont
  have hRf_cont : Continuous R_f :=
    (continuous_const.mul (continuous_symanzikRectAction4D hs)).add hK'f_cont
  have hRh_decomp : ∀ U : Link4D (boxHalf4D L) → G,
      R_h U = (8 * (L : ℝ) ^ 4) * 0 +
        (∑ x : Site4D (boxHalf4D L), dressedSiteTerm s β c_rect Φ x U) + 0 := by
    intro U
    rw [sum_dressedSiteTerm_eq]
    dsimp [R_h, symanzikPolymerTilt, K'_h]
    ring
  have hRf_decomp : ∀ V : Link4D (boxFull4D L) → G,
      R_f V = (16 * (L : ℝ) ^ 4) * 0 +
        (∑ x : Site4D (boxFull4D L), dressedSiteTerm s β c_rect Φ x V) + 0 := by
    intro V
    rw [sum_dressedSiteTerm_eq]
    dsimp [R_f, symanzikPolymerTilt, K'_f]
    ring
  have hRh_inv : ∀ (v : Site4D (boxHalf4D L)) (U : Link4D (boxHalf4D L) → G),
      R_h (shiftConfig v U) = R_h U := by
    intro v U
    have h1 := hRh_decomp (shiftConfig v U)
    have h2 := hRh_decomp U
    have hsum : (∑ x : Site4D (boxHalf4D L), dressedSiteTerm s β c_rect Φ x (shiftConfig v U)) =
        ∑ x : Site4D (boxHalf4D L), dressedSiteTerm s β c_rect Φ x U :=
      Fintype.sum_equiv (Equiv.subRight v) _ _ fun x ↦ by
        simpa [sub_add_cancel] using dressedSiteTerm_shiftConfig s β c_rect Φ (x - v) v U
    linarith
  have hRf_inv : ∀ (v : Site4D (boxFull4D L)) (V : Link4D (boxFull4D L) → G),
      R_f (shiftConfig v V) = R_f V := by
    intro v V
    have h1 := hRf_decomp (shiftConfig v V)
    have h2 := hRf_decomp V
    have hsum : (∑ x : Site4D (boxFull4D L), dressedSiteTerm s β c_rect Φ x (shiftConfig v V)) =
        ∑ x : Site4D (boxFull4D L), dressedSiteTerm s β c_rect Φ x V :=
      Fintype.sum_equiv (Equiv.subRight v) _ _ fun x ↦ by
        simpa [sub_add_cancel] using dressedSiteTerm_shiftConfig s β c_rect Φ (x - v) v V
    linarith
  have hbulk := tilted_bulk_sum_cancels_of_shift_invariant (G := G) (L_c := L) hs 0 t 0
    hRh_cont hRf_cont
    (dressedSiteTerm s β c_rect Φ) (dressedSiteTerm s β c_rect Φ)
    (fun _ ↦ 0) (fun _ ↦ 0)
    (continuous_dressedSiteTerm hs β c_rect hΦ)
    (continuous_dressedSiteTerm hs β c_rect hΦ)
    continuous_const continuous_const
    hRh_decomp hRf_decomp hRh_inv hRf_inv
    (dressedSiteTerm_shiftConfig s β c_rect Φ)
    (dressedSiteTerm_shiftConfig s β c_rect Φ)
  have hzero_h : tiltedExpect4D G s 0 R_h t (fun _ ↦ 0) = 0 := by
    unfold tiltedExpect4D; simp
  have hzero_f : tiltedExpect4D G s 0 R_f t (fun _ ↦ 0) = 0 := by
    unfold tiltedExpect4D; simp
  have hmid_h := (tiltedExpect4D_site_independent hs 0 t hRh_inv
    (dressedSiteTerm_shiftConfig s β c_rect Φ) (midSiteHalf L)).symm
  have hmid_f := (tiltedExpect4D_site_independent hs 0 t hRf_inv
    (dressedSiteTerm_shiftConfig s β c_rect Φ) (midSiteFull L)).symm
  rw [hzero_h, hzero_f, mul_zero, sub_zero, add_zero, hmid_h, hmid_f] at hbulk
  change |2 * tiltedExpect4D G s 0 R_h t R_h - tiltedExpect4D G s 0 R_f t R_f| ≤ _
  rw [hbulk, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16 * (L : ℝ) ^ 4)]
  -- Express `tiltedBoltzmann4D` at `t` as `dressedBoltzmann4D` at `(t * β, t * c_rect, t • Φ)`
  let Φ_t : (PatchLinkIdx r₀ → G) → ℝ := fun p ↦ t * Φ p
  have hΦt_cont : Continuous Φ_t := continuous_const.mul hΦ
  have hΦt_b : ∀ p, |Φ_t p| ≤ B_Φ := fun p ↦ by
    dsimp [Φ_t]
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |Φ p| ≤ 1 * B_Φ := mul_le_mul ht.2 (hΦb p) (abs_nonneg _) zero_le_one
      _ = B_Φ := one_mul _
  let W_ht := dressedBoltzmann4D (N := boxHalf4D L) s (t * β) (t * c_rect) (localPatchAction4D Φ_t)
  let W_ft := dressedBoltzmann4D (N := boxFull4D L) s (t * β) (t * c_rect) (localPatchAction4D Φ_t)
  have hW_ht_eq : tiltedBoltzmann4D G s 0 R_h t = W_ht := by
    funext U
    unfold tiltedBoltzmann4D wilsonAction4D
    dsimp [W_ht, R_h, symanzikPolymerTilt, K'_h, Φ_t]
    unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1; simp; ring
  have hW_ft_eq : tiltedBoltzmann4D G s 0 R_f t = W_ft := by
    funext V
    unfold tiltedBoltzmann4D wilsonAction4D
    dsimp [W_ft, R_f, symanzikPolymerTilt, K'_f, Φ_t]
    unfold dressedBoltzmann4D symanzikPolymerTilt localPatchAction4D
    rw [wilsonBoltzmann4D_eq_exp_plaqSum, ← Real.exp_add, ← Finset.mul_sum]
    congr 1; simp; ring
  have hgibbs_h : tiltedExpect4D G s 0 R_h t (dressedSiteTerm s β c_rect Φ (midSiteHalf L)) =
      Measure.gibbs (probHaar G) W_ht (dressedSiteTerm s β c_rect Φ (midSiteHalf L)) := by
    unfold tiltedExpect4D tiltedPartition4D Measure.gibbs
    rw [hW_ht_eq]
    rfl
  have hgibbs_f : tiltedExpect4D G s 0 R_f t (dressedSiteTerm s β c_rect Φ (midSiteFull L)) =
      Measure.gibbs (probHaar G) W_ft (dressedSiteTerm s β c_rect Φ (midSiteFull L)) := by
    unfold tiltedExpect4D tiltedPartition4D Measure.gibbs
    rw [hW_ft_eq]
    rfl
  have hBK_ht : ∀ U : Link4D (boxHalf4D L) → G,
      |localPatchAction4D Φ_t U| ≤ (Fintype.card (Site4D (boxHalf4D L)) : ℝ) * B_Φ := by
    intro U
    unfold localPatchAction4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hΦt_b _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBK_ft : ∀ V : Link4D (boxFull4D L) → G,
      |localPatchAction4D Φ_t V| ≤ (Fintype.card (Site4D (boxFull4D L)) : ℝ) * B_Φ := by
    intro V
    unfold localPatchAction4D
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦ hΦt_b _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨m_h, M_h, hWh_w⟩ := dressed_weight hs hb (t * β) (t * c_rect)
    (continuous_localPatchAction4D hΦt_cont) hBK_ht
  obtain ⟨m_f, M_f, hWf_w⟩ := dressed_weight hs hb (t * β) (t * c_rect)
    (continuous_localPatchAction4D hΦt_cont) hBK_ft
  have hWs_w := splitWeight_weight hWh_w
  have hobs_h := dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (midSiteHalf L)
  have hobs_f := dressedSiteTerm_obs hs hb β c_rect hΦ hΦb (midSiteFull L)
  have hsplit_eq : Measure.gibbs (probHaar G) (splitWeight W_ht)
        (dressedSiteTerm s β c_rect Φ (midSiteFull L)) =
      Measure.gibbs (probHaar G) W_ht (dressedSiteTerm s β c_rect Φ (midSiteHalf L)) := by
    have hfun : dressedSiteTerm s β c_rect Φ (midSiteFull L) =
        fun V ↦ dressedSiteTerm s β c_rect Φ (midSiteHalf L) (halfProj0 G L V) :=
      funext (dressedSiteTerm_midSiteFull_eq hr₀ hL s β c_rect Φ)
    rw [hfun]
    exact gibbs_splitWeight_fst hWh_w hobs_h
  obtain ⟨C_t, hCt_nn, hCt_int, hCt_row, hCt_r1⟩ := hrow_seg t ht
  have hdisc :=
    discrep_dressed_full_vs_split (L := L) hr₀ hL hs hb (t * β) (t * c_rect) hΦt_cont hΦt_b
  let R : ℕ := L / (2 * r₀) - 2
  have hcomp := Measure.comparison_level (μ := probHaar G)
    hWf_w hWs_w C_t hCt_nn hCt_int (1 / 2) (by norm_num) (by norm_num) hCt_row
    (torusCircleLev L r₀) hCt_r1
    (cutDiscrep L r₀) (cutDiscrep_nonneg L r₀) hdisc
    hobs_f (dressedSiteOsc b β c_rect d_Φ (midSiteFull L))
    (dressedSiteTerm_oscBound hrN_full hb β c_rect hd hosc (midSiteFull L))
    1 R
    (dressedSiteOsc_midSiteFull_eq_zero hr₀ hL b β c_rect d_Φ)
    (cutDiscrep_eq_zero_of_torusCircleLev_lt hr₀ hL)
  rw [hgibbs_h, hgibbs_f, ← hsplit_eq]
  have hsum_b :
      ∑ e : Link4D (boxFull4D L), cutDiscrep L r₀ e ≤ 64 * (L : ℝ) ^ 4 := sum_cutDiscrep_le
  have hsum_b_nn : 0 ≤ ∑ e : Link4D (boxFull4D L), cutDiscrep L r₀ e :=
    Finset.sum_nonneg fun e _ ↦ cutDiscrep_nonneg L r₀ e
  have hsum_d :
      ∑ e : Link4D (boxFull4D L), dressedSiteOsc b β c_rect d_Φ (midSiteFull L) e ≤ D_osc :=
    sum_dressedSiteOsc_le hb0 β c_rect (midSiteFull L)
  have hsum_d_nn :
      0 ≤ ∑ e : Link4D (boxFull4D L), dressedSiteOsc b β c_rect d_Φ (midSiteFull L) e :=
    Finset.sum_nonneg fun e _ ↦ Measure.oscBound_nonneg
      (dressedSiteTerm_oscBound hrN_full hb β c_rect hd hosc (midSiteFull L)) e
  have hD_nn : 0 ≤ D_osc := hsum_d_nn.trans hsum_d
  have hprod_le :
      (∑ e, cutDiscrep L r₀ e) * (∑ e, dressedSiteOsc b β c_rect d_Φ (midSiteFull L) e) *
        (1 / 2 : ℝ) ^ R / (1 - 1 / 2) ≤
      (64 * (L : ℝ) ^ 4) * D_osc * 2 * (1 / 2 : ℝ) ^ R := by
    have hdiv2 : ∀ x : ℝ, x * (1 / 2 : ℝ) ^ R / (1 - 1 / 2) = x * 2 * (1 / 2 : ℝ) ^ R :=
      fun x ↦ by ring
    rw [hdiv2]
    have hbd := mul_le_mul hsum_b hsum_d hsum_d_nn (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd zero_le_two) (by positivity)
  have hstep := hcomp.trans hprod_le
  calc 16 * (L : ℝ) ^ 4 *
        |Measure.gibbs (probHaar G) (splitWeight W_ht)
            (dressedSiteTerm s β c_rect Φ (midSiteFull L)) -
          Measure.gibbs (probHaar G) W_ft (dressedSiteTerm s β c_rect Φ (midSiteFull L))|
      ≤ 16 * (L : ℝ) ^ 4 * ((64 * (L : ℝ) ^ 4) * D_osc * 2 * (1 / 2 : ℝ) ^ R) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2048 * (L : ℝ) ^ 8 * D_osc * (1 / 2 : ℝ) ^ R := by ring

/-- **DDB5b (`abs_dressedSwapDefect4D_local_le_inv160`):**
    Whenever `2 ≤ r₀`, `128 * r₀ ^ 2 ≤ L` (`512 ≤ L` at `r₀ = 2`), and `D_osc ≤ 20`, the local
    dressed swap defect satisfies `|dressedSwapDefect4D ... K_loc| ≤ 1 / 160`. -/
theorem abs_dressedSwapDefect4D_local_le_inv160
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 128 * r₀ ^ 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (hD : 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i ≤ 20)
    (hrow_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ C_t : Link4D (boxFull4D L) → Link4D (boxFull4D L) → ℝ,
        (∀ e e', 0 ≤ C_t e e') ∧
        Measure.Interdep (probHaar G)
          (dressedBoltzmann4D (N := boxFull4D L) s (t * β) (t * c_rect)
            (localPatchAction4D (fun p ↦ t * Φ p))) C_t ∧
        (∀ e, ∑ e', C_t e e' ≤ 1 / 2) ∧
        RangeOne C_t (torusCircleLev L r₀)) :
    |dressedSwapDefect4D G s β c_rect L
        (localPatchAction4D (N := boxHalf4D L) Φ)
        (localPatchAction4D (N := boxFull4D L) Φ)| ≤ 1 / 160 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hD0 : 0 ≤ 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i := by
    have hsum_nn : 0 ≤ ∑ i : PatchLinkIdx r₀, d_Φ i := Finset.sum_nonneg fun i _ ↦ hd i
    positivity
  have hL6 : 6 * r₀ ≤ L := by nlinarith
  exact (abs_dressedSwapDefect4D_local_le_of_alpha_half
      hr₀ hL6 hs hb β c_rect hΦ hΦb hd hosc hrow_seg).trans
    (ddb_tail_bound_le_inv160 hr₀ hL hD0 hD)

/-- **DDB5c (`dressedSwapDefect4D_add_wrap_le`):**
    Adding continuous wrapping polymer remainders `|K_wrap_h| ≤ ε_w` on `boxHalf4D L` and
    `|K_wrap_f| ≤ 2 * ε_w` on `boxFull4D L` shifts `dressedSwapDefect4D` by at most `4 * ε_w`. -/
theorem dressedSwapDefect4D_add_wrap_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L : ℕ} [NeZero L] {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ)
    {K_loc_h K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_loc_f K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ}
    (hKl_h : Continuous K_loc_h) (hKw_h : Continuous K_wrap_h)
    (hKl_f : Continuous K_loc_f) (hKw_f : Continuous K_wrap_f)
    {ε_w : ℝ} (hwh : ∀ U, |K_wrap_h U| ≤ ε_w) (hwf : ∀ V, |K_wrap_f V| ≤ 2 * ε_w) :
    |dressedSwapDefect4D G s β c_rect L (fun U ↦ K_loc_h U + K_wrap_h U)
          (fun V ↦ K_loc_f V + K_wrap_f V) -
        dressedSwapDefect4D G s β c_rect L K_loc_h K_loc_f| ≤ 4 * ε_w := by
  have hlog_shift : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
      (Kl Kw : (Link4D N → G) → ℝ) (hKl : Continuous Kl) (hKw : Continuous Kw)
      (C : ℝ) (hC : ∀ U, |Kw U| ≤ C),
      |Real.log (dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U)) -
          Real.log (dressedPartition4D G s β c_rect N Kl)| ≤ C := by
    intro N _ Kl Kw hKl hKw C hC
    let W0 := dressedBoltzmann4D (N := N) s β c_rect Kl
    let W1 := dressedBoltzmann4D (N := N) s β c_rect (fun U ↦ Kl U + Kw U)
    have hW0_cont : Continuous W0 :=
      (continuous_wilsonBoltzmann4D G hs β).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add hKl))
    have hW1_cont : Continuous W1 :=
      (continuous_wilsonBoltzmann4D G hs β).mul
        (Real.continuous_exp.comp
          ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add (hKl.add hKw)))
    have hW0_int : Integrable W0 (linkHaar4D G N) :=
      hW0_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hW1_int : Integrable W1 (linkHaar4D G N) :=
      hW1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨U_min, _, hU_min⟩ :=
      IsCompact.exists_isMinOn isCompact_univ Set.univ_nonempty hW0_cont.continuousOn
    have hW0_pos_pt : ∀ U : Link4D N → G, 0 < W0 U := fun U ↦
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hZ0_pos : 0 < dressedPartition4D G s β c_rect N Kl := by
      calc (0 : ℝ) < W0 U_min := hW0_pos_pt U_min
        _ = ∫ _ : Link4D N → G, W0 U_min ∂(linkHaar4D G N) := by simp
        _ ≤ ∫ U : Link4D N → G, W0 U ∂(linkHaar4D G N) :=
          integral_mono (integrable_const _) hW0_int fun U ↦ hU_min (Set.mem_univ U)
    have hmul_eq : ∀ U : Link4D N → G, W1 U = W0 U * Real.exp (Kw U) := by
      intro U
      dsimp [W0, W1]
      unfold dressedBoltzmann4D symanzikPolymerTilt
      rw [← add_assoc, Real.exp_add, mul_assoc]
    have hlo_pt : ∀ U : Link4D N → G, Real.exp (-C) * W0 U ≤ W1 U := fun U ↦ by
      rw [hmul_eq U, mul_comm (W0 U)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_of_abs_le (hC U))) (hW0_pos_pt U).le
    have hhi_pt : ∀ U : Link4D N → G, W1 U ≤ Real.exp C * W0 U := fun U ↦ by
      rw [hmul_eq U, mul_comm (W0 U)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC U))) (hW0_pos_pt U).le
    have hZ_lo : Real.exp (-C) * dressedPartition4D G s β c_rect N Kl ≤
        dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U) := by
      calc Real.exp (-C) * ∫ U, W0 U ∂(linkHaar4D G N)
          = ∫ U, Real.exp (-C) * W0 U ∂(linkHaar4D G N) := (integral_const_mul _ _).symm
        _ ≤ ∫ U, W1 U ∂(linkHaar4D G N) := integral_mono (hW0_int.const_mul _) hW1_int hlo_pt
    have hZ_hi : dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U) ≤
        Real.exp C * dressedPartition4D G s β c_rect N Kl := by
      calc ∫ U, W1 U ∂(linkHaar4D G N)
          ≤ ∫ U, Real.exp C * W0 U ∂(linkHaar4D G N) :=
            integral_mono hW1_int (hW0_int.const_mul _) hhi_pt
        _ = Real.exp C * ∫ U, W0 U ∂(linkHaar4D G N) := integral_const_mul _ _
    have hZ1_pos : 0 < dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U) :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZ0_pos) hZ_lo
    have hlog_lo : Real.log (dressedPartition4D G s β c_rect N Kl) - C ≤
        Real.log (dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U)) := by
      have := Real.log_le_log (mul_pos (Real.exp_pos _) hZ0_pos) hZ_lo
      rw [Real.log_mul (Real.exp_pos _).ne' hZ0_pos.ne', Real.log_exp] at this
      linarith
    have hlog_hi : Real.log (dressedPartition4D G s β c_rect N (fun U ↦ Kl U + Kw U)) ≤
        Real.log (dressedPartition4D G s β c_rect N Kl) + C := by
      have := Real.log_le_log hZ1_pos hZ_hi
      rw [Real.log_mul (Real.exp_pos _).ne' hZ0_pos.ne', Real.log_exp] at this
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := hlog_shift (boxHalf4D L) K_loc_h K_wrap_h hKl_h hKw_h ε_w hwh
  have hf := hlog_shift (boxFull4D L) K_loc_f K_wrap_f hKl_f hKw_f (2 * ε_w) hwf
  unfold dressedSwapDefect4D
  obtain ⟨hh1, hh2⟩ := abs_le.mp hh
  obtain ⟨hf1, hf2⟩ := abs_le.mp hf
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **DDB5d (`dressedSwapDefect4D_cold_of_tilt`):**
    Universal oscillation-tilt coldness (`dressedSwapDefect4D ≤ 1 / 80`) for every `2 ≤ r₀` and
    `128 * r₀ ^ 2 ≤ L` (`512 ≤ L` at `r₀ = 2`), with `L`-independent couplings and real `β, c_rect`
    of arbitrary sign. -/
theorem dressedSwapDefect4D_cold_of_tilt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 128 * r₀ ^ 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (hrow : 18 * b * |β| + 90 * b * |c_rect| +
      ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) ≤ 1 / 2)
    {K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ}
    (hKw_h : Continuous K_wrap_h) (hKw_f : Continuous K_wrap_f)
    {ε_w : ℝ} (hεw : ε_w ≤ 1 / 640)
    (hwh : ∀ U, |K_wrap_h U| ≤ ε_w) (hwf : ∀ V, |K_wrap_f V| ≤ 2 * ε_w) :
    dressedSwapDefect4D G s β c_rect L
      (fun U ↦ localPatchAction4D Φ U + K_wrap_h U)
      (fun V ↦ localPatchAction4D Φ V + K_wrap_f V) ≤ 1 / 80 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hd_sum_nn : 0 ≤ ∑ i : PatchLinkIdx r₀, d_Φ i := Finset.sum_nonneg fun i _ ↦ hd i
  have hr4_ge : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4 := by
    have : 1 ≤ (r₀ + 1) ^ 4 := Nat.one_le_pow 4 (r₀ + 1) (by omega)
    exact_mod_cast this
  have hd_le_r4 : (∑ i : PatchLinkIdx r₀, d_Φ i) ≤
      ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) := by
    nlinarith
  have hD : 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i ≤ 20 := by
    nlinarith [mul_nonneg hb0 (abs_nonneg β), mul_nonneg hb0 (abs_nonneg c_rect)]
  have hN3_f : ∀ μ : Fin 4, 3 ≤ boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change 3 ≤ 2 * L <;> nlinarith
  have hrN_f : ∀ μ : Fin 4, r₀ < boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change r₀ < 2 * L <;> nlinarith
  have hL6 : 6 * r₀ ≤ L := by nlinarith
  have hloc := abs_dressedSwapDefect4D_local_le_inv160 hr₀ hL hs hb β c_rect hΦ hΦb hd hosc hD
    (fun t ht ↦ by
      let d_t : PatchLinkIdx r₀ → ℝ := fun i ↦ t * d_Φ i
      have hdt_nn : ∀ i, 0 ≤ d_t i := fun i ↦ mul_nonneg ht.1 (hd i)
      have hdt_osc : Measure.OscBound (fun p ↦ t * Φ p) d_t := fun i ω x y ↦ by
        change |t * Φ (Function.update ω i x) - t * Φ (Function.update ω i y)| ≤ t * d_Φ i
        rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (hosc i ω x y) ht.1
      have hΦt_b : ∀ p, |t * Φ p| ≤ B_Φ := fun p ↦ by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |Φ p| ≤ 1 * B_Φ := mul_le_mul ht.2 (hΦb p) (abs_nonneg _) zero_le_one
          _ = B_Φ := one_mul _
      refine ⟨dressedLinkC (b * |t * β|) (b * |t * c_rect|) (patchPairOsc d_t),
        dressedLinkC_nonneg (by positivity) (by positivity) (patchPairOsc_nonneg hdt_nn),
        dressed_interdep_tilt hN3_f hrN_f hs hb (t * β) (t * c_rect)
          (continuous_const.mul hΦ) hΦt_b hdt_nn hdt_osc,
        fun e ↦ ?_,
        rangeOne_dressedLinkC_torusCircleLev hr₀ hL6 (b * |t * β|) (b * |t * c_rect|) d_t⟩
      have hCloc : ∀ e₀ : Link4D (boxFull4D L),
          ∑ e', (if e₀ = e' then 0 else patchPairOsc d_t e₀ e') ≤
            ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j := by
        intro e₀
        have heq :
            ∀ e', (if e₀ = e' then 0 else patchPairOsc d_t e₀ e') = patchPairOsc d_t e₀ e' := by
          intro e'; unfold patchPairOsc; split_ifs <;> rfl
        simp_rw [heq]
        exact sum_patchPairOsc_le hdt_nn e₀
      refine (rowsum_dressedLinkC_le hN3_f (by positivity) (by positivity) hCloc e).trans ?_
      have htβ : |t * β| ≤ |β| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |β| ≤ 1 * |β| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg β)
          _ = |β| := one_mul _
      have htc : |t * c_rect| ≤ |c_rect| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |c_rect| ≤ 1 * |c_rect| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg c_rect)
          _ = |c_rect| := one_mul _
      have htd_sum : ∑ j : PatchLinkIdx r₀, d_t j ≤ ∑ j : PatchLinkIdx r₀, d_Φ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [d_t]
        calc t * d_Φ j ≤ 1 * d_Φ j := mul_le_mul_of_nonneg_right ht.2 (hd j)
          _ = d_Φ j := one_mul _
      nlinarith [mul_le_mul_of_nonneg_left htβ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hb0),
        mul_le_mul_of_nonneg_left htc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 90) hb0),
        mul_le_mul_of_nonneg_left htd_sum (by positivity : (0 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4)])
  have hwrap := dressedSwapDefect4D_add_wrap_le (L := L) hs β c_rect
    (continuous_localPatchAction4D hΦ) hKw_h (continuous_localPatchAction4D hΦ) hKw_f hwh hwf
  linarith [(abs_le.mp hloc).2, (abs_le.mp hwrap).2]

/-- **DDB5e (`dressedSwapDefect4D_cold_of_schur`):**
    Schur `L²` coldness (`dressedSwapDefect4D ≤ 1 / 80`) for class + inverse-invariant `s` with
    `∫ s² ≤ σ²`, `6 b |β| + 18 b |c_rect| ≤ 2`, and `L`-independent Schur row sum `≤ 1 / 2` across
    all `L ≥ 128 * r₀ ^ 2` (`L ≥ 512` at `r₀ = 2`, uniform in `d`!). -/
theorem dressedSwapDefect4D_cold_of_schur
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L r₀ : ℕ} [NeZero L] (hr₀ : 2 ≤ r₀) (hL : 128 * r₀ ^ 2 ≤ L)
    {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u)
    {b σ : ℝ} (hb : ∀ g, |s g| ≤ b) (hσ : 0 ≤ σ)
    (hl2 : ∫ g, s g ^ 2 ∂(probHaar G) ≤ σ ^ 2)
    (β c_rect : ℝ) {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ)
    {B_Φ : ℝ} (hΦb : ∀ p, |Φ p| ≤ B_Φ)
    {d_Φ : PatchLinkIdx r₀ → ℝ} (hd : ∀ i, 0 ≤ d_Φ i) (hosc : Measure.OscBound Φ d_Φ)
    (hexp_cap : 6 * b * |β| + 18 * b * |c_rect| ≤ 2)
    (hrow : Real.exp (6 * b * |β| + 18 * b * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ) *
      (18 * σ * |β| + 90 * σ * |c_rect| +
        ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i)) ≤ 1 / 2)
    {K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ}
    (hKw_h : Continuous K_wrap_h) (hKw_f : Continuous K_wrap_f)
    {ε_w : ℝ} (hεw : ε_w ≤ 1 / 640)
    (hwh : ∀ U, |K_wrap_h U| ≤ ε_w) (hwf : ∀ V, |K_wrap_f V| ≤ 2 * ε_w) :
    dressedSwapDefect4D G s β c_rect L
      (fun U ↦ localPatchAction4D Φ U + K_wrap_h U)
      (fun V ↦ localPatchAction4D Φ V + K_wrap_f V) ≤ 1 / 80 := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have hBΦ0 : 0 ≤ B_Φ := (abs_nonneg _).trans (hΦb (fun _ ↦ 1))
  have hd_sum_nn : 0 ≤ ∑ i : PatchLinkIdx r₀, d_Φ i := Finset.sum_nonneg fun i _ ↦ hd i
  have hr4_ge : (1 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4 := by
    have : 1 ≤ (r₀ + 1) ^ 4 := Nat.one_le_pow 4 (r₀ + 1) (by omega)
    exact_mod_cast this
  have hexp_ge_one :
      1 ≤ Real.exp (6 * b * |β| + 18 * b * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ) :=
    Real.one_le_exp (by positivity)
  have hlin_half : 18 * σ * |β| + 90 * σ * |c_rect| +
      ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) ≤ 1 / 2 := by
    have hnn : 0 ≤ 18 * σ * |β| + 90 * σ * |c_rect| +
        ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hexp_ge_one hnn]
  have hd_le_half : ∑ i : PatchLinkIdx r₀, d_Φ i ≤ 1 / 2 := by
    nlinarith [mul_nonneg hσ (abs_nonneg β), mul_nonneg hσ (abs_nonneg c_rect)]
  have hD : 48 * b * |β| + 144 * b * |c_rect| + ∑ i : PatchLinkIdx r₀, d_Φ i ≤ 20 := by
    linarith
  have hN3_f : ∀ μ : Fin 4, 3 ≤ boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change 3 ≤ 2 * L <;> nlinarith
  have hrN_f : ∀ μ : Fin 4, r₀ < boxFull4D L μ := fun μ ↦ by
    fin_cases μ <;> change r₀ < 2 * L <;> nlinarith
  have hL6 : 6 * r₀ ≤ L := by nlinarith
  have hloc := abs_dressedSwapDefect4D_local_le_inv160 hr₀ hL hs hb β c_rect hΦ hΦb hd hosc hD
    (fun t ht ↦ by
      let d_t : PatchLinkIdx r₀ → ℝ := fun i ↦ t * d_Φ i
      have hdt_nn : ∀ i, 0 ≤ d_t i := fun i ↦ mul_nonneg ht.1 (hd i)
      have hdt_osc : Measure.OscBound (fun p ↦ t * Φ p) d_t := fun i ω x y ↦ by
        change |t * Φ (Function.update ω i x) - t * Φ (Function.update ω i y)| ≤ t * d_Φ i
        rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (hosc i ω x y) ht.1
      have hΦt_b : ∀ p, |t * Φ p| ≤ t * B_Φ := fun p ↦ by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_mul_of_nonneg_left (hΦb p) ht.1
      let E_t :=
        Real.exp (6 * b * |t * β| + 18 * b * |t * c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (t * B_Φ))
      let C_t := dressedLinkC (N := boxFull4D L) (E_t * σ * |t * β|) (E_t * σ * |t * c_rect|)
        (fun e e' ↦ E_t * patchPairOsc d_t e e')
      have hCt_eq :
        C_t = dressedLinkC (N := boxFull4D L) (E_t * σ * |t * β|) (E_t * σ * |t * c_rect|)
          (patchPairOsc (fun i ↦ E_t * d_t i)) := by
        funext e e'
        unfold C_t dressedLinkC patchPairOsc
        dsimp only
        split_ifs with heq
        · rfl
        · congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
      refine ⟨C_t,
        dressedLinkC_nonneg (by positivity) (by positivity)
          (fun e e' ↦ mul_nonneg (Real.exp_pos _).le (patchPairOsc_nonneg hdt_nn e e')),
        dressed_interdep_l2_schur hN3_f hrN_f hs hconj hinv hb hσ hl2 (t * β) (t * c_rect)
          (continuous_const.mul hΦ) hΦt_b hdt_nn hdt_osc,
        fun e ↦ ?_,
        by
          rw [hCt_eq]
          exact rangeOne_dressedLinkC_torusCircleLev hr₀ hL6
            (E_t * σ * |t * β|) (E_t * σ * |t * c_rect|) (fun i ↦ E_t * d_t i)⟩
      have hCloc : ∀ e₀ : Link4D (boxFull4D L),
          ∑ e', (if e₀ = e' then 0 else E_t * patchPairOsc d_t e₀ e') ≤
            E_t * (((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j) := by
        intro e₀
        have heq : ∀ e', (if e₀ = e' then 0 else E_t * patchPairOsc d_t e₀ e') =
            E_t * patchPairOsc d_t e₀ e' := by
          intro e'; unfold patchPairOsc; split_ifs <;> simp
        simp_rw [heq, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_patchPairOsc_le hdt_nn e₀) (Real.exp_pos _).le
      refine (rowsum_dressedLinkC_le hN3_f (by positivity) (by positivity) hCloc e).trans ?_
      have htβ : |t * β| ≤ |β| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |β| ≤ 1 * |β| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg β)
          _ = |β| := one_mul _
      have htc : |t * c_rect| ≤ |c_rect| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |c_rect| ≤ 1 * |c_rect| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg c_rect)
          _ = |c_rect| := one_mul _
      have htB : t * B_Φ ≤ B_Φ := by
        calc t * B_Φ ≤ 1 * B_Φ := mul_le_mul_of_nonneg_right ht.2 hBΦ0
          _ = B_Φ := one_mul _
      have hE_le :
          E_t ≤ Real.exp (6 * b * |β| + 18 * b * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ) := by
        dsimp [E_t]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left htβ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hb0),
          mul_le_mul_of_nonneg_left htc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hb0),
          mul_le_mul_of_nonneg_left htB (by positivity : (0 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4)]
      have htd_sum : ∑ j : PatchLinkIdx r₀, d_t j ≤ ∑ j : PatchLinkIdx r₀, d_Φ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp [d_t]
        calc t * d_Φ j ≤ 1 * d_Φ j := mul_le_mul_of_nonneg_right ht.2 (hd j)
          _ = d_Φ j := one_mul _
      have hlin_t : 18 * σ * |t * β| + 90 * σ * |t * c_rect| +
          ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j ≤
          18 * σ * |β| + 90 * σ * |c_rect| +
          ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_Φ j := by
        nlinarith [mul_le_mul_of_nonneg_left htβ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hσ),
          mul_le_mul_of_nonneg_left htc (mul_nonneg (by norm_num : (0 : ℝ) ≤ 90) hσ),
          mul_le_mul_of_nonneg_left htd_sum (by positivity : (0 : ℝ) ≤ ((r₀ + 1 : ℕ) : ℝ) ^ 4)]
      have hrewrite : 18 * (E_t * σ * |t * β|) + 90 * (E_t * σ * |t * c_rect|) +
          E_t * (((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j) =
          E_t * (18 * σ * |t * β| + 90 * σ * |t * c_rect| +
            ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j) := by ring
      have hlin_t_nn : 0 ≤ 18 * σ * |t * β| + 90 * σ * |t * c_rect| +
          ((r₀ + 1 : ℕ) : ℝ) ^ 4 * ∑ j : PatchLinkIdx r₀, d_t j := by
        have hsum_nn : 0 ≤ ∑ j : PatchLinkIdx r₀, d_t j := Finset.sum_nonneg fun j _ ↦ hdt_nn j
        positivity
      rw [hrewrite]
      exact (mul_le_mul hE_le hlin_t hlin_t_nn (Real.exp_pos _).le).trans hrow)
  have hwrap := dressedSwapDefect4D_add_wrap_le (L := L) hs β c_rect
    (continuous_localPatchAction4D hΦ) hKw_h (continuous_localPatchAction4D hΦ) hKw_f hwh hwf
  linarith [(abs_le.mp hloc).2, (abs_le.mp hwrap).2]

/-! ## Section 6 (`DDB6`): `GradedBridgeReduction4D` Cold Classes & Landmarks -/

/-- Dressed `(boxHalf4D L, boxFull4D L)` pair inside `GradedBridgeReduction4D.BoxPair G L`. -/
def dressedBoxPair4D
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ) (L : ℕ) [NeZero L]
    {K_half : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L) → G) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full) :
    GradedBridgeReduction4D.BoxPair G L where
  half := dressedBoltzmann4D s β c_rect K_half
  full := dressedBoltzmann4D s β c_rect K_full
  half_cont := (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add hKh))
  full_cont := (continuous_wilsonBoltzmann4D G hs β).mul
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_symanzikRectAction4D hs)).add hKf))

/-- **DDB6a (`pairDefect_dressedBoxPair4D_eq`):**
    `GradedBridgeReduction4D.pairDefect` of `dressedBoxPair4D` equals `dressedSwapDefect4D`
    identically. -/
theorem pairDefect_dressedBoxPair4D_eq
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β c_rect : ℝ) (L : ℕ) [NeZero L]
    {K_half : (Link4D (boxHalf4D L) → G) → ℝ}
    {K_full : (Link4D (boxFull4D L) → G) → ℝ}
    (hKh : Continuous K_half) (hKf : Continuous K_full) :
    GradedBridgeReduction4D.pairDefect G (dressedBoxPair4D hs β c_rect L hKh hKf) =
      dressedSwapDefect4D G s β c_rect L K_half K_full := rfl

/-- Universal oscillation-tilt cold base class $\mathcal{A}_0^{\mathrm{tilt}}(G, d, r_0, L_{\min})$
    inside `Set (GradedBridgeReduction4D.SideTheory G)`. Every Coupling/Polymer radius is
    completely independent of `L`! -/
def DressedTiltColdClass
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (d r₀ L_min : ℕ) : Set (GradedBridgeReduction4D.SideTheory G) :=
  { T | ∃ (s : G → ℝ) (_hs : Continuous s) (β c_rect : ℝ)
        (Φ : (PatchLinkIdx r₀ → G) → ℝ) (_hΦ : Continuous Φ)
        (B_Φ : ℝ) (d_Φ : PatchLinkIdx r₀ → ℝ),
      (∀ g, |s g| ≤ (d : ℝ)) ∧
      (∀ p, |Φ p| ≤ B_Φ) ∧
      (∀ i, 0 ≤ d_Φ i) ∧
      Measure.OscBound Φ d_Φ ∧
      18 * (d : ℝ) * |β| + 90 * (d : ℝ) * |c_rect| +
        ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i) ≤ 1 / 2 ∧
      ∀ (L : ℕ) [NeZero L], L_min ≤ L →
        ∃ (K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ)
          (K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ),
          Continuous K_wrap_h ∧ Continuous K_wrap_f ∧
          (∀ U, |K_wrap_h U| ≤ 1 / 640) ∧
          (∀ V, |K_wrap_f V| ≤ 2 * (1 / 640)) ∧
          GradedBridgeReduction4D.theoryDefect G T L =
            dressedSwapDefect4D G s β c_rect L
              (fun U ↦ localPatchAction4D Φ U + K_wrap_h U)
              (fun V ↦ localPatchAction4D Φ V + K_wrap_f V) }

/-- Schur `L²` cold base class $\mathcal{A}_0^{\mathrm{Schur}}(G, d, r_0, L_{\min})$ inside
    `Set (GradedBridgeReduction4D.SideTheory G)` for class + inverse-invariant characters with
    Haar `L²` norm `≤ 1`. -/
def DressedSchurColdClass
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (d r₀ L_min : ℕ) : Set (GradedBridgeReduction4D.SideTheory G) :=
  { T | ∃ (s : G → ℝ) (_hs : Continuous s) (β c_rect : ℝ)
        (Φ : (PatchLinkIdx r₀ → G) → ℝ) (_hΦ : Continuous Φ)
        (B_Φ : ℝ) (d_Φ : PatchLinkIdx r₀ → ℝ),
      (∀ h u : G, s (h * u * h⁻¹) = s u) ∧
      (∀ u : G, s u⁻¹ = s u) ∧
      (∀ g, |s g| ≤ (d : ℝ)) ∧
      (∫ g, s g ^ 2 ∂(probHaar G) ≤ 1) ∧
      (∀ p, |Φ p| ≤ B_Φ) ∧
      (∀ i, 0 ≤ d_Φ i) ∧
      Measure.OscBound Φ d_Φ ∧
      6 * (d : ℝ) * |β| + 18 * (d : ℝ) * |c_rect| ≤ 2 ∧
      Real.exp (6 * (d : ℝ) * |β| + 18 * (d : ℝ) * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ) *
        (18 * |β| + 90 * |c_rect| +
          ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i)) ≤ 1 / 2 ∧
      ∀ (L : ℕ) [NeZero L], L_min ≤ L →
        ∃ (K_wrap_h : (Link4D (boxHalf4D L) → G) → ℝ)
          (K_wrap_f : (Link4D (boxFull4D L) → G) → ℝ),
          Continuous K_wrap_h ∧ Continuous K_wrap_f ∧
          (∀ U, |K_wrap_h U| ≤ 1 / 640) ∧
          (∀ V, |K_wrap_f V| ≤ 2 * (1 / 640)) ∧
          GradedBridgeReduction4D.theoryDefect G T L =
            dressedSwapDefect4D G s β c_rect L
              (fun U ↦ localPatchAction4D Φ U + K_wrap_h U)
              (fun V ↦ localPatchAction4D Φ V + K_wrap_f V) }

/-- **DDB6b (`coldAt_dressedTiltColdClass`):**
    `DressedTiltColdClass G d r₀ L_min` satisfies `GradedBridgeReduction4D.ColdAt`
    (`theoryDefect ≤ 1 / 80`)
    at every side `L ≥ max L_min (128 * r₀ ^ 2)` (`L ≥ 512` at `r₀ = 2`, `L_min ≤ 512`). -/
theorem coldAt_dressedTiltColdClass
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d r₀ L_min L : ℕ} [NeZero L]
    (hr₀ : 2 ≤ r₀) (hL_dob : 128 * r₀ ^ 2 ≤ L) (hL_min : L_min ≤ L) :
    GradedBridgeReduction4D.ColdAt G (DressedTiltColdClass G d r₀ L_min) L := by
  rintro T ⟨s, hs, β, c_rect, Φ, hΦ, B_Φ, d_Φ, hb, hΦb, hd, hosc, hrow, hT⟩
  obtain ⟨K_wrap_h, K_wrap_f, hKwh, hKwf, hwh, hwf, hdef⟩ := hT L hL_min
  rw [hdef]
  exact dressedSwapDefect4D_cold_of_tilt hr₀ hL_dob hs hb β c_rect hΦ hΦb hd hosc hrow
    hKwh hKwf le_rfl hwh hwf

/-- **DDB6c (`coldAt_dressedSchurColdClass`):**
    `DressedSchurColdClass G d r₀ L_min` satisfies `GradedBridgeReduction4D.ColdAt`
    (`theoryDefect ≤ 1 / 80`)
    at every side `L ≥ max L_min (128 * r₀ ^ 2)` (`L ≥ 512` at `r₀ = 2`, `L_min ≤ 512`). -/
theorem coldAt_dressedSchurColdClass
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d r₀ L_min L : ℕ} [NeZero L]
    (hr₀ : 2 ≤ r₀) (hL_dob : 128 * r₀ ^ 2 ≤ L) (hL_min : L_min ≤ L) :
    GradedBridgeReduction4D.ColdAt G (DressedSchurColdClass G d r₀ L_min) L := by
  rintro T ⟨s, hs, β, c_rect, Φ, hΦ, B_Φ, d_Φ, hconj, hinv, hb, hl2, hΦb, hd, hosc, hcap, hrow, hT⟩
  obtain ⟨K_wrap_h, K_wrap_f, hKwh, hKwf, hwh, hwf, hdef⟩ := hT L hL_min
  rw [hdef]
  have hl2' : ∫ g, s g ^ 2 ∂(probHaar G) ≤ (1 : ℝ) ^ 2 := by simpa using hl2
  have hrow' :
      Real.exp (6 * (d : ℝ) * |β| + 18 * (d : ℝ) * |c_rect| + ((r₀ + 1 : ℕ) : ℝ) ^ 4 * B_Φ) *
      (18 * (1 : ℝ) * |β| + 90 * (1 : ℝ) * |c_rect| +
        ((r₀ + 1 : ℕ) : ℝ) ^ 4 * (∑ i : PatchLinkIdx r₀, d_Φ i)) ≤ 1 / 2 := by
    simpa using hrow
  exact dressedSwapDefect4D_cold_of_schur hr₀ hL_dob hs hconj hinv hb zero_le_one hl2'
    β c_rect hΦ hΦb hd hosc hcap hrow' hKwh hKwf le_rfl hwh hwf

/-- **DDB6d (`wilsonTheory_mem_dressedTiltColdClass`):**
    Every pure single-plaquette `GradedBridgeReduction4D.wilsonTheory G hs β` with `|s| ≤ d` and
    `|β| ≤ 1 / (36 * d)` (in particular `|β| ≤ 1 / (72 * d)`) belongs to
    `DressedTiltColdClass G d r₀ L_min`. -/
theorem wilsonTheory_mem_dressedTiltColdClass
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (r₀ L_min : ℕ) {s : G → ℝ} (hs : Continuous s)
    (hb : ∀ g, |s g| ≤ (d : ℝ)) {β : ℝ} (hβ : (d : ℝ) * |β| ≤ 1 / 36) :
    GradedBridgeReduction4D.wilsonTheory G hs β ∈ DressedTiltColdClass G d r₀ L_min := by
  refine ⟨s, hs, β, 0, 0, continuous_const, 0, 0, hb,
    fun _ ↦ by simp only [Pi.zero_apply, abs_zero, le_refl], fun _ ↦ le_rfl,
    fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, abs_zero, le_refl],
    by simp only [abs_zero, mul_zero, add_zero, Pi.zero_apply, Finset.sum_const_zero]; linarith,
    fun L _ _ ↦ ⟨0, 0, continuous_const, continuous_const,
      fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; norm_num,
      fun _ ↦ by simp only [Pi.zero_apply, abs_zero]; norm_num, ?_⟩⟩
  have hZ : ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      (∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N)) =
      dressedPartition4D G s β 0 N
        (fun U ↦ localPatchAction4D (0 : (PatchLinkIdx r₀ → G) → ℝ) U +
          (0 : (Link4D N → G) → ℝ) U) := by
    intro N _
    unfold dressedPartition4D dressedBoltzmann4D symanzikPolymerTilt
    simp
  unfold GradedBridgeReduction4D.theoryDefect GradedBridgeReduction4D.wilsonTheory
    GradedBridgeReduction4D.wilsonPair GradedBridgeReduction4D.pairDefect dressedSwapDefect4D
  dsimp only
  rw [hZ (boxHalf4D L), hZ (boxFull4D L)]

/-- **DDB6e (`su2_dressed_cold_at_512`):**
    Concrete `SU(2)` (`d = 2`) landmark: for every integer side `512 ≤ L` (even or odd!), every
    real `(β, c_rect)` with `|β| ≤ 1 / 144` and `|c_rect| ≤ 1 / 720` (including negative
    Lüscher–Weisz rectangular coupling `c_rect = -1 / 720`!), and every continuous wrapping
    remainder `|K_wrap_h| ≤ 1 / 640`, `|K_wrap_f| ≤ 1 / 320`, `dressedSwapDefect4D ≤ 1 / 80`. -/
theorem su2_dressed_cold_at_512
    {L : ℕ} [NeZero L] (hL : 512 ≤ L) {β c_rect : ℝ}
    (hβ : |β| ≤ 1 / 144) (hc : |c_rect| ≤ 1 / 720)
    {K_wrap_h : (Link4D (boxHalf4D L) → SU2Group) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → SU2Group) → ℝ}
    (hKwh : Continuous K_wrap_h) (hKwf : Continuous K_wrap_f)
    (hwh : ∀ U, |K_wrap_h U| ≤ 1 / 640) (hwf : ∀ V, |K_wrap_f V| ≤ 1 / 320) :
    dressedSwapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq β c_rect L
      K_wrap_h K_wrap_f ≤ 1 / 80 := by
  have hb : ∀ g : SU2Group, |su2GaugeCarrier.wilsonPlaq g| ≤ (2 : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim SU2Group su2GaugeCarrier.rep g
  have hL' : 128 * 2 ^ 2 ≤ L := by omega
  have hwf' : ∀ V, |K_wrap_f V| ≤ 2 * (1 / 640) := fun V ↦ (hwf V).trans (by norm_num)
  have h := dressedSwapDefect4D_cold_of_tilt (r₀ := 2) le_rfl hL'
    su2GaugeCarrier.continuous_wilsonPlaq hb β c_rect
    (Φ := 0) continuous_const (B_Φ := 0) (fun _ ↦ by simp only [Pi.zero_apply, abs_zero, le_refl])
    (d_Φ := 0) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, abs_zero, le_refl])
    (by simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]; linarith)
    hKwh hKwf le_rfl hwh hwf'
  simpa using h

/-- **DDB6f (`spin4k_dirac_dressed_cold_at_512`):**
    Concrete reducible chiral spinor landmark: for every `2 ≤ k` and `512 ≤ L`, the faithful Dirac
    carrier `spin4kDiracFaithfulCarrier k hk` on `Spin4kGroup k` (`S_+ ⊕ S_-`, dimension
    `2 ^ (2 * k)`)
    is cold (`dressedSwapDefect4D ≤ 1 / 80`) across `|β| ≤ 1 / (72 * 2 ^ (2 * k))`,
    `|c_rect| ≤ 1 / (360 * 2 ^ (2 * k))`, and wrapping remainders `≤ 1 / 640`. -/
theorem spin4k_dirac_dressed_cold_at_512
    (k : ℕ) (hk : 2 ≤ k) {L : ℕ} [NeZero L] (hL : 512 ≤ L) {β c_rect : ℝ}
    (hβ : |β| ≤ 1 / (72 * ((2 ^ (2 * k) : ℕ) : ℝ)))
    (hc : |c_rect| ≤ 1 / (360 * ((2 ^ (2 * k) : ℕ) : ℝ)))
    {K_wrap_h : (Link4D (boxHalf4D L) → Spin4kGroup k) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → Spin4kGroup k) → ℝ}
    (hKwh : Continuous K_wrap_h) (hKwf : Continuous K_wrap_f)
    (hwh : ∀ U, |K_wrap_h U| ≤ 1 / 640) (hwf : ∀ V, |K_wrap_f V| ≤ 1 / 320) :
    dressedSwapDefect4D (Spin4kGroup k) (spin4kDiracFaithfulCarrier k hk).wilsonPlaq
      β c_rect L K_wrap_h K_wrap_f ≤ 1 / 80 := by
  let F := spin4kDiracFaithfulCarrier k hk
  let d : ℕ := 2 ^ (2 * k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq (Spin4kGroup k) F.rep
  have hb : ∀ g : Spin4kGroup k, |F.wilsonPlaq g| ≤ (d : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim (Spin4kGroup k) F.rep g
  have hβ' : (d : ℝ) * |β| ≤ 1 / 72 := by
    have := mul_le_mul_of_nonneg_left hβ hd_pos.le
    have hsimp : (d : ℝ) * (1 / (72 * (d : ℝ))) = 1 / 72 := by
      field_simp [hd_pos.ne']
    rwa [hsimp] at this
  have hc' : (d : ℝ) * |c_rect| ≤ 1 / 360 := by
    have := mul_le_mul_of_nonneg_left hc hd_pos.le
    have hsimp : (d : ℝ) * (1 / (360 * (d : ℝ))) = 1 / 360 := by
      field_simp [hd_pos.ne']
    rwa [hsimp] at this
  have hL' : 128 * 2 ^ 2 ≤ L := by omega
  have hwf' : ∀ V, |K_wrap_f V| ≤ 2 * (1 / 640) := fun V ↦ (hwf V).trans (by norm_num)
  have h := dressedSwapDefect4D_cold_of_tilt (r₀ := 2) le_rfl hL'
    hs hb β c_rect (Φ := 0) continuous_const (B_Φ := 0)
    (fun _ ↦ by simp only [Pi.zero_apply, abs_zero, le_refl])
    (d_Φ := 0) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, abs_zero, le_refl])
    (by simp only [Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]; linarith)
    hKwh hKwf le_rfl hwh hwf'
  simpa using h

/-- **DDB6g (`e8_schur_dressed_cold_at_512`):**
    Concrete `E_8` (`d = 248`) Schur `L²` landmark: for every integer side `512 ≤ L`, every real
    `(β, c_rect)` with `|β| ≤ 1 / 2976` and `|c_rect| ≤ 1 / 8928` (`> 10 ×` wider than supremum
    tilt `1 / 89280` on `c_rect`, and admitting Lüscher–Weisz `c_rect < 0`!), and every continuous
    wrapping remainder `|K_wrap_h| ≤ 1 / 640`, `|K_wrap_f| ≤ 1 / 320`,
    `dressedSwapDefect4D ≤ 1 / 80`. -/
theorem e8_schur_dressed_cold_at_512
    {L : ℕ} [NeZero L] (hL : 512 ≤ L) {β c_rect : ℝ}
    (hβ : |β| ≤ 1 / 2976) (hc : |c_rect| ≤ 1 / 8928)
    {K_wrap_h : (Link4D (boxHalf4D L) → E8CompactGroup) → ℝ}
    {K_wrap_f : (Link4D (boxFull4D L) → E8CompactGroup) → ℝ}
    (hKwh : Continuous K_wrap_h) (hKwf : Continuous K_wrap_f)
    (hwh : ∀ U, |K_wrap_h U| ≤ 1 / 640) (hwf : ∀ V, |K_wrap_f V| ≤ 1 / 320) :
    dressedSwapDefect4D E8CompactGroup e8GaugeCarrier.wilsonPlaq β c_rect L
      K_wrap_h K_wrap_f ≤ 1 / 80 := by
  have hb : ∀ g : E8CompactGroup, |e8GaugeCarrier.wilsonPlaq g| ≤ (248 : ℝ) :=
    fun g ↦ abs_charPlaq_le_dim E8CompactGroup e8GaugeCarrier.rep g
  have hl2 : ∫ g, e8GaugeCarrier.wilsonPlaq g ^ 2 ∂(probHaar E8CompactGroup) ≤ (1 : ℝ) ^ 2 := by
    rw [one_pow]
    exact SecondMomentColdBand4D.carrier_wilsonPlaq_sq_integral_le_one e8GaugeCarrier
  have hexp1 : Real.exp 1 < 3 := by
    linarith [Real.exp_one_lt_d9]
  have hcap1 : 6 * (248 : ℝ) * |β| + 18 * (248 : ℝ) * |c_rect| ≤ 1 := by
    linarith
  have hexp_le : Real.exp (6 * (248 : ℝ) * |β| + 18 * (248 : ℝ) * |c_rect| +
      ((2 + 1 : ℕ) : ℝ) ^ 4 * 0) ≤ 3 := by
    have h1 : Real.exp (6 * (248 : ℝ) * |β| + 18 * (248 : ℝ) * |c_rect| +
        ((2 + 1 : ℕ) : ℝ) ^ 4 * 0) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hlin_le : 18 * (1 : ℝ) * |β| + 90 * (1 : ℝ) * |c_rect| +
      ((2 + 1 : ℕ) : ℝ) ^ 4 * (∑ _i : PatchLinkIdx 2, (0 : ℝ)) ≤ 1 / 62 := by
    simp only [Finset.sum_const_zero, mul_zero, add_zero]
    linarith
  have hrow : Real.exp (6 * (248 : ℝ) * |β| + 18 * (248 : ℝ) * |c_rect| +
      ((2 + 1 : ℕ) : ℝ) ^ 4 * 0) *
      (18 * (1 : ℝ) * |β| + 90 * (1 : ℝ) * |c_rect| +
        ((2 + 1 : ℕ) : ℝ) ^ 4 * (∑ _i : PatchLinkIdx 2, (0 : ℝ))) ≤ 1 / 2 := by
    have hnn : 0 ≤ 18 * (1 : ℝ) * |β| + 90 * (1 : ℝ) * |c_rect| +
        ((2 + 1 : ℕ) : ℝ) ^ 4 * (∑ _i : PatchLinkIdx 2, (0 : ℝ)) := by
      simp only [Finset.sum_const_zero, mul_zero, add_zero]
      positivity
    have hp := mul_le_mul hexp_le hlin_le hnn (by norm_num)
    linarith
  have hL' : 128 * 2 ^ 2 ≤ L := by omega
  have hwf' : ∀ V, |K_wrap_f V| ≤ 2 * (1 / 640) := fun V ↦ (hwf V).trans (by norm_num)
  have h := dressedSwapDefect4D_cold_of_schur (r₀ := 2) le_rfl hL'
    e8GaugeCarrier.continuous_wilsonPlaq e8GaugeCarrier.wilsonPlaq_conj
    e8GaugeCarrier.wilsonPlaq_inv
    hb zero_le_one hl2 β c_rect (Φ := 0) continuous_const (B_Φ := 0) (fun _ ↦ by simp)
    (d_Φ := 0) (fun _ ↦ le_rfl) (fun _ _ _ _ ↦ by simp)
    (by linarith) hrow hKwh hKwf le_rfl hwh hwf'
  simpa using h

end

end Aperanton.DressedDobrushinColdBase4D
