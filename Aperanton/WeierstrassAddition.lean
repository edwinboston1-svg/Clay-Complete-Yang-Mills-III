/-
  Aperanton/WeierstrassAddition.lean -- THE ADDITION LAW OF THE WEIERSTRASS FUNCTION: FOR A PAIR
  OF PERIODS, `z ↦ (℘(z), ℘′(z)/2)`, WITH THE LATTICE SENT TO ZERO, IS A HOMOMORPHISM OF GROUPS
  FROM `ℂ` TO THE POINTS OF `y² = x³ − (g₂/4) x − g₃/4`, AND ITS KERNEL IS THE LATTICE.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 35 (staked alone at `5537c59361` before any line of this file), items WA1 to WA5.  It is
  the deepest statement of the node L1 of the page's 17.4.  The pinned Mathlib holds `℘`, `℘′`,
  their periodicity, analyticity and the differential equation; it holds no addition theorem.

  What is proved (`L : PeriodPair`, `Λ = L.lattice`).
   WA1  `hasDerivAt_derivWeierstrassP`: off `Λ`, `℘′` has the derivative `6 ℘² − g₂/2`.
   WA2  `mem_lattice_of_period`: a number `c` with `℘(s + c) = ℘(s)` near one point is in `Λ`.
   WA3  `sub_mem_lattice_of_eq`: `℘(z) = ℘(w)` and `℘′(z) = ℘′(w)` give `z − w ∈ Λ`;
        `sub_or_add_mem_lattice_of_eq`: `℘(z) = ℘(w)` gives `z − w ∈ Λ` or `z + w ∈ Λ`.
   WA4  `colD_eq_zero`: the points of `u`, `v`, `−u−v` are on a line.
   WA5  `ptL`, `ptL_add`, `ptL_eq_zero_iff`, `ptL_neg`, `ptL_eq_iff`: the homomorphism, its
        kernel, and that the point determines the argument modulo `Λ`.
   Their grounds: `const_of_periodic_removable` (a periodic function analytic off a closed
        discrete set with an analytic extension at each of its points is constant: Liouville),
        `eventually_eq_zero_of_deriv2` (a solution of `h″ = k h` with `h(0) = h′(0) = 0`
        vanishes near `0`, by the order of vanishing), `exists_analytic_ext` (the local
        computation: the pole parts of the determinant cancel).

  The route is derived at the desk (the page's 35); no source was read for it.  Classical:
  `W = 0`; the claim is the build.  NOT proved here: that `ptL` is onto; the maps between the
  curves of two lattices (the rest of L1).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.EvaluationValuation
public import Aperanton.LatticeEisenstein

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Topology
open scoped PeriodPair

namespace Aperanton.WeierstrassAddition

open Aperanton.ReductionOfPoints

noncomputable section

variable (L : PeriodPair)

/-! ## The lattice and its translates: countable, closed, discrete -/

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have h : Countable L.lattice := (L.latticeEquivProd.toEquiv.countable_iff).mpr inferInstance
  exact Set.countable_coe_iff.mp h

lemma countable_shift (c : ℂ) : {s : ℂ | s + c ∈ L.lattice}.Countable := by
  have hsub : {s : ℂ | s + c ∈ L.lattice} ⊆ (fun l : ℂ ↦ l - c) '' (L.lattice : Set ℂ) :=
    fun s hs ↦ ⟨s + c, hs, add_sub_cancel_right s c⟩
  exact ((countable_lattice L).image (fun l : ℂ ↦ l - c)).mono hsub

lemma isClosed_shift (c : ℂ) : IsClosed {s : ℂ | s + c ∈ L.lattice} :=
  L.isClosed_lattice.preimage (continuous_add_const c)

/-- Near a point, away from it, no translate by `c` is in the lattice. -/
lemma eventually_ne_notMem (c p : ℂ) : ∀ᶠ z in 𝓝[≠] p, z + c ∉ L.lattice := by
  have h1 : ∀ᶠ y in 𝓝 (p + c), y ∈ ((L.lattice : Set ℂ) \ {p + c})ᶜ :=
    L.compl_lattice_sdiff_singleton_mem_nhds (p + c)
  have h2 : Tendsto (fun z : ℂ ↦ z + c) (𝓝 p) (𝓝 (p + c)) := (continuous_add_const c).tendsto p
  have h3 : ∀ᶠ z in 𝓝[≠] p, z + c ∈ ((L.lattice : Set ℂ) \ {p + c})ᶜ :=
    (h2.eventually h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, self_mem_nhdsWithin] with z hz hzp hmem
  exact hz ⟨hmem, fun h ↦ hzp (add_right_cancel h)⟩

lemma tendsto_add_nhdsNE (p c : ℂ) : Tendsto (fun u : ℂ ↦ u + c) (𝓝[≠] p) (𝓝[≠] (p + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_add_const c).tendsto p).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun h ↦ hu (add_right_cancel h)

lemma one_lt_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

/-! ## Liouville for a periodic function with removable singularities -/

/-- **A PERIODIC FUNCTION, ANALYTIC OFF A CLOSED COUNTABLE SET WHOSE POINTS ARE ISOLATED IN IT,
WITH AN ANALYTIC EXTENSION AT A LATTICE TRANSLATE OF EACH POINT OF THE SET, IS CONSTANT OFF THE
SET.** -/
theorem const_of_periodic_removable {S : Set ℂ} (hSc : S.Countable) (hScl : IsClosed S)
    (hSd : ∀ p ∈ S, ∀ᶠ z in 𝓝[≠] p, z ∉ S) {F : ℂ → ℂ} (hF : ∀ z ∉ S, AnalyticAt ℂ F z)
    (hext : ∀ p ∈ S, ∃ l ∈ L.lattice, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (p + l) ∧
      ∀ᶠ z in 𝓝[≠] (p + l), F z = g z)
    (hper : ∀ z ∉ S, ∀ l ∈ L.lattice, z + l ∉ S ∧ F (z + l) = F z) :
    ∀ z ∉ S, ∀ w ∉ S, F z = F w := by
  classical
  -- an extension at each point of `S` itself
  have hext' : ∀ p ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ z in 𝓝[≠] p, F z = g z := by
    intro p hp
    obtain ⟨l, hl, g, hg, hgF⟩ := hext p hp
    refine ⟨fun u ↦ g (u + l), ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun u : ℂ ↦ u + l) p := by fun_prop
      exact hg.comp_of_eq h1 rfl
    · filter_upwards [hSd p hp, (tendsto_add_nhdsNE p l).eventually hgF] with u hu hu2
      rw [← (hper u hu l hl).2, hu2]
  choose! g hg hgF using hext'
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℂ → ℂ, Ft = fun z ↦ if z ∈ S then g z z else F z := ⟨_, rfl⟩
  have hFt_off : ∀ z ∉ S, Ft z = F z := by
    intro z hz
    rw [hFt]
    exact ite_eq_right hz
  have hFt_on : ∀ z ∈ S, Ft z = g z z := by
    intro z hz
    rw [hFt]
    exact ite_eq_left hz
  have hdiff : Differentiable ℂ Ft := by
    intro z
    by_cases hz : z ∈ S
    · have h2 : ∀ᶠ y in 𝓝[≠] z, Ft y = g z y := by
        filter_upwards [hSd z hz, hgF z hz] with y hy hyF
        rw [hFt_off y hy, hyF]
      rw [eventually_nhdsWithin_iff] at h2
      have h1 : Ft =ᶠ[𝓝 z] g z := by
        filter_upwards [h2] with y hy
        by_cases hyz : y = z
        · rw [hyz]
          exact hFt_on z hz
        · exact hy hyz
      exact ((hg z hz).differentiableAt).congr_of_eventuallyEq h1
    · have h1 : Ft =ᶠ[𝓝 z] F := by
        filter_upwards [hScl.isOpen_compl.mem_nhds hz] with y hy
        exact hFt_off y hy
      exact ((hF z hz).differentiableAt).congr_of_eventuallyEq h1
  have hdense : Dense Sᶜ := hSc.dense_compl ℂ
  have hperT : ∀ z w, w ∈ L.lattice → Ft (z + w) = Ft z := by
    intro z w hw
    have hc1 : Continuous (fun z ↦ Ft (z + w)) := hdiff.continuous.comp (continuous_add_const w)
    have h := Continuous.ext_on hdense hc1 hdiff.continuous (fun y hy ↦ by
      obtain ⟨h1, h2⟩ := hper y hy w hw
      show Ft (y + w) = Ft y
      rw [hFt_off _ h1, hFt_off _ hy, h2])
    exact congrFun h z
  have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice Ft hdiff.continuous
    hperT).isBounded
  intro z hz w hw
  rw [← hFt_off z hz, ← hFt_off w hw]
  exact hdiff.apply_eq_apply_of_bounded hbdd z w

/-! ## WA1. The second derivative -/

lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z := by
  have h := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at h

/-- `℘` has no limit at a lattice point. -/
lemma not_tendsto_nhds_zero (c : ℂ) : ¬ Tendsto ℘[L] (𝓝[≠] 0) (𝓝 c) := by
  have ho : meromorphicOrderAt ℘[L] 0 < 0 := by
    rw [L.order_weierstrassP 0 (zero_mem _)]
    decide
  have h := tendsto_cobounded_of_meromorphicOrderAt_neg ho
  exact fun hc ↦ hc.not_tendsto (Metric.disjoint_nhds_cobounded c) h

lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((countable_lattice L).isPathConnected_compl_of_one_lt_rank one_lt_rank).isConnected.isPreconnected

/-- `℘′` is not identically zero off the lattice. -/
lemma not_eqOn_derivWeierstrassP_zero : ¬ Set.EqOn ℘'[L] 0 (L.lattice : Set ℂ)ᶜ := by
  intro h0
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hd : DifferentiableOn ℂ ℘[L] (L.lattice : Set ℂ)ᶜ := L.differentiableOn_weierstrassP
  have hd0 : Set.EqOn (deriv ℘[L]) 0 (L.lattice : Set ℂ)ᶜ := by
    rw [L.deriv_weierstrassP]
    exact h0
  have hmem : L.ω₁ / 2 ∈ (L.lattice : Set ℂ)ᶜ := L.ω₁_div_two_notMem_lattice
  have hconst : ∀ y ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] y = ℘[L] (L.ω₁ / 2) := fun y hy ↦
    hopen.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L) hd hd0 hy hmem
  refine not_tendsto_nhds_zero L (℘[L] (L.ω₁ / 2)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_notMem L 0 0] with s hs
  rw [add_zero] at hs
  exact (hconst s hs).symm

/-- **WA1.** Off the lattice, `℘′` has the derivative `6 ℘² − g₂/2`. -/
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hmul : ∀ y ∉ L.lattice, ℘'[L] y * (deriv ℘'[L] y - (6 * ℘[L] y ^ 2 - L.g₂ / 2)) = 0 := by
    intro y hy
    have hEq : (fun x ↦ ℘'[L] x * ℘'[L] x) =ᶠ[𝓝 y]
        fun x ↦ 4 * (℘[L] x * ℘[L] x * ℘[L] x) - L.g₂ * ℘[L] x - L.g₃ := by
      filter_upwards [hopen.mem_nhds hy] with x hx
      have h := L.derivWeierstrassP_sq x hx
      linear_combination h
    have hp := hasDerivAt_weierstrassP L hy
    have hq : HasDerivAt ℘'[L] (deriv ℘'[L] y) y :=
      (L.analyticOnNhd_derivWeierstrassP y hy).differentiableAt.hasDerivAt
    have hd1 : HasDerivAt (fun x ↦ ℘'[L] x * ℘'[L] x)
        (deriv ℘'[L] y * ℘'[L] y + ℘'[L] y * deriv ℘'[L] y) y := hq.mul hq
    have hd2 : HasDerivAt (fun x ↦ 4 * (℘[L] x * ℘[L] x * ℘[L] x) - L.g₂ * ℘[L] x - L.g₃)
        (4 * ((℘'[L] y * ℘[L] y + ℘[L] y * ℘'[L] y) * ℘[L] y + ℘[L] y * ℘[L] y * ℘'[L] y) -
          L.g₂ * ℘'[L] y) y :=
      ((((hp.mul hp).mul hp).const_mul 4).sub (hp.const_mul L.g₂)).sub_const L.g₃
    have hu := (hd2.congr_of_eventuallyEq hEq).unique hd1
    linear_combination -(1 / 2 : ℂ) * hu
  have hQ : AnalyticOnNhd ℂ (fun y ↦ deriv ℘'[L] y - (6 * ℘[L] y ^ 2 - L.g₂ / 2))
      (L.lattice : Set ℂ)ᶜ := by
    intro y hy
    have h1 : AnalyticAt ℂ (deriv ℘'[L]) y := (L.analyticOnNhd_derivWeierstrassP y hy).deriv
    have h2 : AnalyticAt ℂ ℘[L] y := L.analyticOnNhd_weierstrassP y hy
    fun_prop
  have hval : deriv ℘'[L] z - (6 * ℘[L] z ^ 2 - L.g₂ / 2) = 0 := by
    by_contra hne
    have hev : ℘'[L] =ᶠ[𝓝 z] 0 := by
      filter_upwards [(hQ z hz).continuousAt.eventually_ne hne, hopen.mem_nhds hz] with y hy hyΩ
      exact (mul_eq_zero.mp (hmul y hyΩ)).resolve_right hy
    exact not_eqOn_derivWeierstrassP_zero L
      (L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_compl_lattice L) hz hev)
  have hq : HasDerivAt ℘'[L] (deriv ℘'[L] z) z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have he : deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := sub_eq_zero.mp hval
  rwa [he] at hq

/-! ## WA2. No further period -/

/-- **WA2.** A number `c` with `℘(s + c) = ℘(s)` for every `s` near one point outside
`Λ ∪ (Λ − c)` is in the lattice. -/
theorem mem_lattice_of_period {c s₀ : ℂ} (hs₀ : s₀ ∉ L.lattice) (hs₀c : s₀ + c ∉ L.lattice)
    (h : ∀ᶠ s in 𝓝 s₀, ℘[L] (s + c) = ℘[L] s) : c ∈ L.lattice := by
  by_contra hc
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {s : ℂ | s + 0 ∈ L.lattice} ∪ {s : ℂ | s + c ∈ L.lattice} :=
    ⟨_, rfl⟩
  have hScount : S.Countable := by
    rw [hS]
    exact (countable_shift L 0).union (countable_shift L c)
  have hconn : IsPreconnected Sᶜ :=
    (hScount.isPathConnected_compl_of_one_lt_rank one_lt_rank).isConnected.isPreconnected
  have hmemS : ∀ s : ℂ, s ∉ S ↔ (s ∉ L.lattice ∧ s + c ∉ L.lattice) := by
    intro s
    rw [hS]
    simp only [Set.mem_union, Set.mem_ofPred_eq, add_zero, not_or]
  have hf : AnalyticOnNhd ℂ (fun s ↦ ℘[L] (s + c)) Sᶜ := by
    intro s hs
    have h1 : s + c ∉ L.lattice := ((hmemS s).mp hs).2
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ s + c) s := by fun_prop
    exact (L.analyticOnNhd_weierstrassP (s + c) h1).comp_of_eq h2 rfl
  have hg : AnalyticOnNhd ℂ ℘[L] Sᶜ := fun s hs ↦
    L.analyticOnNhd_weierstrassP s ((hmemS s).mp hs).1
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg hconn (z₀ := s₀)
    ((hmemS s₀).mpr ⟨hs₀, hs₀c⟩) h
  have hpunct : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∉ S := by
    filter_upwards [eventually_ne_notMem L 0 0, eventually_ne_notMem L c 0] with s h1 h2
    rw [add_zero] at h1
    exact (hmemS s).mpr ⟨h1, h2⟩
  have hcont : ContinuousAt (fun s ↦ ℘[L] (s + c)) 0 := by
    have h0 : (0 : ℂ) + c ∉ L.lattice := by rwa [zero_add]
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ s + c) 0 := by fun_prop
    exact ((L.analyticOnNhd_weierstrassP ((0 : ℂ) + c) h0).comp_of_eq h2 rfl).continuousAt
  have hlim : Tendsto ℘[L] (𝓝[≠] 0) (𝓝 (℘[L] ((0 : ℂ) + c))) := by
    have h1 : Tendsto (fun s ↦ ℘[L] (s + c)) (𝓝[≠] 0) (𝓝 (℘[L] ((0 : ℂ) + c))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hpunct] with s hs
    exact heq hs
  exact not_tendsto_nhds_zero L _ hlim

/-! ## WA3. The point determines the argument -/

/-- A solution of `h″ = k h` near `0`, analytic, with `h(0) = h′(0) = 0`, vanishes near `0`. -/
theorem eventually_eq_zero_of_deriv2 {h k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hode : deriv (deriv h) =ᶠ[𝓝 0] k * h) (h0 : h 0 = 0) (h1 : deriv h 0 = 0) :
    ∀ᶠ s in 𝓝 0, h s = 0 := by
  rw [← analyticOrderAt_eq_top]
  have hkh : AnalyticAt ℂ (k * h) 0 := hk.mul hh
  have key : ∀ N : ℕ, ((2 * N : ℕ) : ℕ∞) ≤ analyticOrderAt h 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hh]
      intro i hi
      rcases Nat.lt_or_ge i 2 with hi2 | hi2
      · interval_cases i
        · rw [iteratedDeriv_zero]
          exact h0
        · rw [iteratedDeriv_one]
          exact h1
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
        have hj : j < 2 * N := by omega
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hode.iteratedDeriv_eq j]
        have hord : ((2 * N : ℕ) : ℕ∞) ≤ analyticOrderAt (k * h) 0 := by
          rw [analyticOrderAt_mul hk hh]
          exact ih.trans le_add_self
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hkh).mp hord j hj
  by_contra hne
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have h2 := key (m + 1)
  rw [← hm] at h2
  have h3 : 2 * (m + 1) ≤ m := by exact_mod_cast h2
  omega

/-- **WA3.** The point of the curve determines the argument modulo the lattice. -/
theorem sub_mem_lattice_of_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h1 : ℘[L] z = ℘[L] w) (h2 : ℘'[L] z = ℘'[L] w) : z - w ∈ L.lattice := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  -- near `0` both translates stay off the lattice
  have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), z + s ∉ L.lattice ∧ w + s ∉ L.lattice := by
    have hz0 : z + 0 ∈ (L.lattice : Set ℂ)ᶜ := by rwa [add_zero]
    have hw0 : w + 0 ∈ (L.lattice : Set ℂ)ᶜ := by rwa [add_zero]
    have e1 := ((continuous_const_add z).tendsto 0).eventually (hopen.mem_nhds hz0)
    have e2 := ((continuous_const_add w).tendsto 0).eventually (hopen.mem_nhds hw0)
    filter_upwards [e1, e2] with s a1 a2
    exact ⟨a1, a2⟩
  obtain ⟨hf, hfdef⟩ : ∃ hf : ℂ → ℂ, hf = fun s ↦ ℘[L] (z + s) - ℘[L] (w + s) := ⟨_, rfl⟩
  obtain ⟨hf1, hf1def⟩ : ∃ hf1 : ℂ → ℂ, hf1 = fun s ↦ ℘'[L] (z + s) - ℘'[L] (w + s) := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℂ → ℂ, k = fun s ↦ 6 * (℘[L] (z + s) + ℘[L] (w + s)) := ⟨_, rfl⟩
  have hz0 : z + 0 ∉ L.lattice := by rwa [add_zero]
  have hw0 : w + 0 ∉ L.lattice := by rwa [add_zero]
  have han : ∀ {x : ℂ}, x + 0 ∉ L.lattice → AnalyticAt ℂ (fun s ↦ ℘[L] (x + s)) 0 := by
    intro x hx
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ x + s) 0 := by fun_prop
    exact (L.analyticOnNhd_weierstrassP (x + 0) hx).comp_of_eq h2 rfl
  have hA : AnalyticAt ℂ hf 0 := by
    rw [hfdef]
    exact (han hz0).sub (han hw0)
  have hK : AnalyticAt ℂ k 0 := by
    rw [hkdef]
    have a1 := han hz0
    have a2 := han hw0
    fun_prop
  have hd1 : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt hf (hf1 s) s := by
    filter_upwards [hnear] with s hs
    rw [hfdef, hf1def]
    exact (HasDerivAt.comp_const_add z s (hasDerivAt_weierstrassP L hs.1)).sub
      (HasDerivAt.comp_const_add w s (hasDerivAt_weierstrassP L hs.2))
  have hd2 : ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt hf1
      ((6 * ℘[L] (z + s) ^ 2 - L.g₂ / 2) - (6 * ℘[L] (w + s) ^ 2 - L.g₂ / 2)) s := by
    filter_upwards [hnear] with s hs
    rw [hf1def]
    exact (HasDerivAt.comp_const_add z s (hasDerivAt_derivWeierstrassP L hs.1)).sub
      (HasDerivAt.comp_const_add w s (hasDerivAt_derivWeierstrassP L hs.2))
  have he1 : deriv hf =ᶠ[𝓝 0] hf1 := hd1.mono fun s hs ↦ hs.deriv
  have hode : deriv (deriv hf) =ᶠ[𝓝 0] k * hf := by
    have e2 : deriv (deriv hf) =ᶠ[𝓝 0] deriv hf1 := he1.deriv
    refine e2.trans ?_
    filter_upwards [hd2] with s hs
    rw [hs.deriv, hkdef, hfdef]
    show _ = 6 * (℘[L] (z + s) + ℘[L] (w + s)) * (℘[L] (z + s) - ℘[L] (w + s))
    ring
  have hval0 : hf 0 = 0 := by
    rw [hfdef]
    show ℘[L] (z + 0) - ℘[L] (w + 0) = 0
    rw [add_zero, add_zero, h1, sub_self]
  have hval1 : deriv hf 0 = 0 := by
    rw [he1.self_of_nhds, hf1def]
    show ℘'[L] (z + 0) - ℘'[L] (w + 0) = 0
    rw [add_zero, add_zero, h2, sub_self]
  have hzero := eventually_eq_zero_of_deriv2 hA hK hode hval0 hval1
  -- `℘(t + (z − w)) = ℘(t)` for `t` near `w`
  have hper : ∀ᶠ t in 𝓝 w, ℘[L] (t + (z - w)) = ℘[L] t := by
    have ht : Tendsto (fun t : ℂ ↦ t - w) (𝓝 w) (𝓝 0) := by
      have := (continuous_sub_right w).tendsto w
      rwa [sub_self] at this
    filter_upwards [ht.eventually hzero] with t ht0
    rw [hfdef] at ht0
    have ht1 : ℘[L] (z + (t - w)) - ℘[L] (w + (t - w)) = 0 := ht0
    have e1 : t + (z - w) = z + (t - w) := by ring
    have e2 : t = w + (t - w) := by ring
    rw [e1]
    conv_rhs => rw [e2]
    exact sub_eq_zero.mp ht1
  have hwz : w + (z - w) ∉ L.lattice := by
    have : w + (z - w) = z := by ring
    rwa [this]
  exact mem_lattice_of_period L hw hwz hper

/-- At a point of the plane off the lattice whose double is in the lattice, `℘′` vanishes. -/
lemma derivWeierstrassP_eq_zero_of_two_mul_mem {h : ℂ} (h2 : 2 * h ∈ L.lattice) : ℘'[L] h = 0 := by
  have e1 : ℘'[L] h = ℘'[L] (-h) := by
    have : h = -h + (⟨2 * h, h2⟩ : L.lattice) := by
      show h = -h + 2 * h
      ring
    conv_lhs => rw [this]
    exact L.derivWeierstrassP_add_coe (-h) ⟨2 * h, h2⟩
  rw [L.derivWeierstrassP_neg] at e1
  have e3 : (2 : ℂ) * ℘'[L] h = 0 := by linear_combination e1
  exact (mul_eq_zero.mp e3).resolve_left two_ne_zero

/-- **WA3, second form.** Equal values of `℘` give `z − w ∈ Λ` or `z + w ∈ Λ`. -/
theorem sub_or_add_mem_lattice_of_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h1 : ℘[L] z = ℘[L] w) : z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  have hsq : ℘'[L] z ^ 2 = ℘'[L] w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, h1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h2 | h2
  · exact Or.inl (sub_mem_lattice_of_eq L hz hw h1 h2)
  · right
    have hnw : -w ∉ L.lattice := fun hm ↦ hw (by simpa using neg_mem hm)
    have e1 : ℘[L] z = ℘[L] (-w) := by rw [L.weierstrassP_neg, h1]
    have e2 : ℘'[L] z = ℘'[L] (-w) := by rw [L.derivWeierstrassP_neg, h2]
    have := sub_mem_lattice_of_eq L hz hnw e1 e2
    rwa [sub_neg_eq_add] at this

/-! ## WA4. Three points on a line -/

lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = ℘[L - (0 : ℂ)] u + 1 / u ^ 2 := by
  have h := L.weierstrassPExcept_def (0 : L.lattice) u
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  have h0 : (1 : ℂ) / 0 ^ 2 = 0 := by norm_num
  rw [h, h0]
  ring

lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = ℘'[L - (0 : ℂ)] u - 2 / u ^ 3 := by
  have h := L.derivWeierstrassPExcept_def (0 : L.lattice) u
  simp only [ZeroMemClass.coe_zero, sub_zero] at h
  rw [h]
  ring

/-- **The local computation.** With `℘ = P + u⁻²` and `℘′ = Q − 2u⁻³` near `0`, and `a′ = b`,
the pole parts of `℘′ (a − a(0)) + b(0) (℘ − a) − b (a(0) − ℘)` cancel. -/
theorem exists_analytic_ext {P Q a b : ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0)
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hab : deriv a =ᶠ[𝓝 0] b) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      (Q u - 2 / u ^ 3) * (a u - a 0) + b 0 * (P u + 1 / u ^ 2 - a u) -
        b u * (a 0 - P u - 1 / u ^ 2) = g u := by
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ, N = fun u ↦ -2 * (a u - a 0) + b 0 * u + u * b u := ⟨_, rfl⟩
  have hNan : AnalyticAt ℂ N 0 := by
    rw [hN]
    fun_prop
  have hda : ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt a (b u) u := by
    filter_upwards [ha.eventually_analyticAt, hab] with u hu hu2
    have h := hu.differentiableAt.hasDerivAt
    rwa [hu2] at h
  have hdb : ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt b (deriv b u) u := by
    filter_upwards [hb.eventually_analyticAt] with u hu
    exact hu.differentiableAt.hasDerivAt
  have hdN : ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt N (b 0 - b u + u * deriv b u) u := by
    filter_upwards [hda, hdb] with u h1 h2
    rw [hN]
    have h3 : HasDerivAt (fun y : ℂ ↦ -2 * (a y - a 0) + b 0 * y + y * b y)
        (-2 * b u + b 0 * 1 + (1 * b u + u * deriv b u)) u :=
      (((h1.sub_const (a 0)).const_mul (-2)).add ((hasDerivAt_id' u).const_mul (b 0))).add
        ((hasDerivAt_id' u).mul h2)
    exact h3.congr_deriv (by ring)
  have hN0 : N 0 = 0 := by
    rw [hN]
    simp
  have hN1 : deriv N 0 = 0 := by
    rw [hdN.self_of_nhds.deriv]
    ring
  have hN2 : deriv (deriv N) 0 = 0 := by
    have heq : deriv N =ᶠ[𝓝 0] fun u ↦ b 0 - b u + u * deriv b u := hdN.mono fun u h ↦ h.deriv
    rw [heq.deriv_eq]
    have hdb0 : HasDerivAt b (deriv b 0) 0 := hb.differentiableAt.hasDerivAt
    have hddb0 : HasDerivAt (deriv b) (deriv (deriv b) 0) 0 := hb.deriv.differentiableAt.hasDerivAt
    have h4 : HasDerivAt (fun u : ℂ ↦ b 0 - b u + u * deriv b u)
        (0 - deriv b 0 + (1 * deriv b 0 + 0 * deriv (deriv b) 0)) 0 :=
      ((hasDerivAt_const (0 : ℂ) (b 0)).sub hdb0).add ((hasDerivAt_id' (0 : ℂ)).mul hddb0)
    rw [h4.deriv]
    ring
  have h3 : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt N 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hNan]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero]
      exact hN0
    · rw [iteratedDeriv_one]
      exact hN1
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
      exact hN2
  obtain ⟨M, hM, hMN⟩ := (natCast_le_analyticOrderAt hNan).mp h3
  refine ⟨fun u ↦ Q u * (a u - a 0) + b 0 * (P u - a u) - b u * (a 0 - P u) + M u, by fun_prop,
    ?_⟩
  filter_upwards [hMN.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu0
  have hu0' : u ≠ 0 := hu0
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0'
  rw [hN] at hu
  have hu' : -2 * (a u - a 0) + b 0 * u + u * b u = u ^ 3 * M u := by
    have := hu
    simp only [sub_zero, smul_eq_mul] at this
    exact this
  have hM' : M u = (-2 * (a u - a 0) + b 0 * u + u * b u) / u ^ 3 := by
    rw [eq_div_iff hu3, hu']
    ring
  rw [hM']
  field_simp
  ring

/-- The determinant of the points of `u`, `v` and `−u−v`. -/
def colD (v u : ℂ) : ℂ :=
  ℘'[L] u * (℘[L] (u + v) - ℘[L] v) + ℘'[L] v * (℘[L] u - ℘[L] (u + v)) -
    ℘'[L] (u + v) * (℘[L] v - ℘[L] u)

lemma colD_add_coe (v u : ℂ) (l : L.lattice) : colD L v (u + l) = colD L v u := by
  unfold colD
  have e : u + (l : ℂ) + v = u + v + (l : ℂ) := by ring
  rw [e, L.weierstrassP_add_coe, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe,
    L.derivWeierstrassP_add_coe]

lemma colD_swap (v u : ℂ) : colD L u v = -colD L v u := by
  unfold colD
  rw [add_comm v u]
  ring

/-- The translates `u ↦ ℘(u + v)`, `u ↦ ℘′(u + v)` near `0`. -/
lemma analyticAt_shift {v : ℂ} (hv : v ∉ L.lattice) :
    AnalyticAt ℂ (fun u ↦ ℘[L] (u + v)) 0 ∧ AnalyticAt ℂ (fun u ↦ ℘'[L] (u + v)) 0 ∧
      deriv (fun u ↦ ℘[L] (u + v)) =ᶠ[𝓝 0] fun u ↦ ℘'[L] (u + v) := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have h0 : (0 : ℂ) + v ∉ L.lattice := by rwa [zero_add]
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦ s + v) 0 := by fun_prop
  refine ⟨(L.analyticOnNhd_weierstrassP ((0 : ℂ) + v) h0).comp_of_eq h2 rfl,
    (L.analyticOnNhd_derivWeierstrassP ((0 : ℂ) + v) h0).comp_of_eq h2 rfl, ?_⟩
  have hmem : (0 : ℂ) + v ∈ (L.lattice : Set ℂ)ᶜ := h0
  filter_upwards [((continuous_add_const v).tendsto 0).eventually (hopen.mem_nhds hmem)] with u hu
  exact (HasDerivAt.comp_add_const u v (hasDerivAt_weierstrassP L hu)).deriv

/-- The reflected translates `t ↦ ℘(v − t)`, `t ↦ −℘′(v − t)` near `0`. -/
lemma analyticAt_reflect {v : ℂ} (hv : v ∉ L.lattice) :
    AnalyticAt ℂ (fun t ↦ ℘[L] (v - t)) 0 ∧ AnalyticAt ℂ (fun t ↦ -℘'[L] (v - t)) 0 ∧
      deriv (fun t ↦ ℘[L] (v - t)) =ᶠ[𝓝 0] fun t ↦ -℘'[L] (v - t) := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have h0 : v - (0 : ℂ) ∉ L.lattice := by rwa [sub_zero]
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦ v - s) 0 := by fun_prop
  refine ⟨(L.analyticOnNhd_weierstrassP (v - (0 : ℂ)) h0).comp_of_eq h2 rfl,
    ((L.analyticOnNhd_derivWeierstrassP (v - (0 : ℂ)) h0).comp_of_eq h2 rfl).neg, ?_⟩
  have hmem : v - (0 : ℂ) ∈ (L.lattice : Set ℂ)ᶜ := h0
  filter_upwards [((continuous_sub_left v).tendsto 0).eventually (hopen.mem_nhds hmem)] with t ht
  exact (HasDerivAt.comp_const_sub v t (hasDerivAt_weierstrassP L ht)).deriv

/-- The determinant extends analytically across `u = 0`. -/
lemma colD_ext_zero {v : ℂ} (hv : v ∉ L.lattice) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ u in 𝓝[≠] (0 : ℂ), colD L v u = g u := by
  obtain ⟨ha, hb, hab⟩ := analyticAt_shift L hv
  obtain ⟨g, hg, hgE⟩ := exists_analytic_ext (L.analyticAt_weierstrassPExcept (0 : ℂ))
    (L.analyticAt_derivWeierstrassPExcept (0 : ℂ)) ha hb hab
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgE] with u hu
  rw [← hu]
  unfold colD
  rw [derivWeierstrassP_eq_except_zero L u, weierstrassP_eq_except_zero L u]
  show _ = (℘'[L - (0 : ℂ)] u - 2 / u ^ 3) * (℘[L] (u + v) - ℘[L] ((0 : ℂ) + v)) +
    ℘'[L] ((0 : ℂ) + v) * (℘[L - (0 : ℂ)] u + 1 / u ^ 2 - ℘[L] (u + v)) -
    ℘'[L] (u + v) * (℘[L] ((0 : ℂ) + v) - ℘[L - (0 : ℂ)] u - 1 / u ^ 2)
  rw [zero_add]
  ring

/-- The determinant extends analytically across `u = −v`. -/
lemma colD_ext_neg {v : ℂ} (hv : v ∉ L.lattice) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (-v) ∧ ∀ᶠ u in 𝓝[≠] (-v), colD L v u = g u := by
  obtain ⟨ha, hb, hab⟩ := analyticAt_reflect L hv
  obtain ⟨g, hg, hgE⟩ := exists_analytic_ext (L.analyticAt_weierstrassPExcept (0 : ℂ))
    (L.analyticAt_derivWeierstrassPExcept (0 : ℂ)) ha hb hab
  refine ⟨fun u ↦ g (u + v), ?_, ?_⟩
  · have h1 : AnalyticAt ℂ (fun u : ℂ ↦ u + v) (-v) := by fun_prop
    have h2 : AnalyticAt ℂ g (-v + v) := by rwa [neg_add_cancel]
    exact h2.comp_of_eq h1 rfl
  · have ht : Tendsto (fun u : ℂ ↦ u + v) (𝓝[≠] (-v)) (𝓝[≠] 0) := by
      have := tendsto_add_nhdsNE (-v) v
      rwa [neg_add_cancel] at this
    filter_upwards [ht.eventually hgE] with u hu
    rw [← hu]
    unfold colD
    have e1 : ℘[L] u = ℘[L] (v - (u + v)) := by
      rw [← L.weierstrassP_neg]
      congr 1
      ring
    have e2 : ℘'[L] u = -℘'[L] (v - (u + v)) := by
      rw [← L.derivWeierstrassP_neg]
      congr 1
      ring
    rw [derivWeierstrassP_eq_except_zero L (u + v), weierstrassP_eq_except_zero L (u + v), e1, e2]
    show _ = (℘'[L - (0 : ℂ)] (u + v) - 2 / (u + v) ^ 3) *
        (℘[L] (v - (u + v)) - ℘[L] (v - (0 : ℂ))) +
      -℘'[L] (v - (0 : ℂ)) * (℘[L - (0 : ℂ)] (u + v) + 1 / (u + v) ^ 2 - ℘[L] (v - (u + v))) -
      -℘'[L] (v - (u + v)) * (℘[L] (v - (0 : ℂ)) - ℘[L - (0 : ℂ)] (u + v) - 1 / (u + v) ^ 2)
    rw [sub_zero]
    ring

/-- **WA4, the generic case.** For `2v ∉ Λ` the points of `u`, `v`, `−u−v` are on a line. -/
theorem colD_eq_zero_of_two {v u : ℂ} (hv : v ∉ L.lattice) (h2v : 2 * v ∉ L.lattice)
    (hu : u ∉ L.lattice) (huv : u + v ∉ L.lattice) : colD L v u = 0 := by
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {s : ℂ | s + 0 ∈ L.lattice} ∪ {s : ℂ | s + v ∈ L.lattice} :=
    ⟨_, rfl⟩
  have hmemS : ∀ s : ℂ, s ∈ S ↔ (s ∈ L.lattice ∨ s + v ∈ L.lattice) := by
    intro s
    rw [hS]
    simp only [Set.mem_union, Set.mem_ofPred_eq, add_zero]
  have hnmemS : ∀ s : ℂ, s ∉ S ↔ (s ∉ L.lattice ∧ s + v ∉ L.lattice) := by
    intro s
    rw [hmemS, not_or]
  have hScount : S.Countable := by
    rw [hS]
    exact (countable_shift L 0).union (countable_shift L v)
  have hScl : IsClosed S := by
    rw [hS]
    exact (isClosed_shift L 0).union (isClosed_shift L v)
  have hSd : ∀ p ∈ S, ∀ᶠ z in 𝓝[≠] p, z ∉ S := by
    intro p _
    filter_upwards [eventually_ne_notMem L 0 p, eventually_ne_notMem L v p] with z h1 h2
    rw [add_zero] at h1
    exact (hnmemS z).mpr ⟨h1, h2⟩
  have hF : ∀ z ∉ S, AnalyticAt ℂ (colD L v) z := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := (hnmemS z).mp hz
    have h2 : AnalyticAt ℂ (fun s : ℂ ↦ s + v) z := by fun_prop
    have a1 : AnalyticAt ℂ ℘[L] z := L.analyticOnNhd_weierstrassP z hz1
    have a2 : AnalyticAt ℂ ℘'[L] z := L.analyticOnNhd_derivWeierstrassP z hz1
    have a3 : AnalyticAt ℂ (fun s ↦ ℘[L] (s + v)) z :=
      (L.analyticOnNhd_weierstrassP (z + v) hz2).comp_of_eq h2 rfl
    have a4 : AnalyticAt ℂ (fun s ↦ ℘'[L] (s + v)) z :=
      (L.analyticOnNhd_derivWeierstrassP (z + v) hz2).comp_of_eq h2 rfl
    unfold colD
    fun_prop
  have hext : ∀ p ∈ S, ∃ l ∈ L.lattice, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (p + l) ∧
      ∀ᶠ z in 𝓝[≠] (p + l), colD L v z = g z := by
    intro p hp
    rcases (hmemS p).mp hp with hp1 | hp2
    · obtain ⟨g, hg, hgE⟩ := colD_ext_zero L hv
      refine ⟨-p, neg_mem hp1, g, ?_, ?_⟩
      · rwa [add_neg_cancel]
      · rwa [add_neg_cancel]
    · obtain ⟨g, hg, hgE⟩ := colD_ext_neg L hv
      have e : p + -(p + v) = -v := by ring
      refine ⟨-(p + v), neg_mem hp2, g, ?_, ?_⟩
      · rwa [e]
      · rwa [e]
  have hper : ∀ z ∉ S, ∀ l ∈ L.lattice, z + l ∉ S ∧ colD L v (z + l) = colD L v z := by
    intro z hz l hl
    obtain ⟨hz1, hz2⟩ := (hnmemS z).mp hz
    refine ⟨(hnmemS _).mpr ⟨fun hm ↦ hz1 ?_, fun hm ↦ hz2 ?_⟩, colD_add_coe L v z ⟨l, hl⟩⟩
    · have := sub_mem hm hl
      rwa [add_sub_cancel_right] at this
    · have := sub_mem hm hl
      have e : z + l + v - l = z + v := by ring
      rwa [e] at this
  have hconst := const_of_periodic_removable L hScount hScl hSd hF hext hper
  have huS : u ∉ S := (hnmemS u).mpr ⟨hu, huv⟩
  have hvS : v ∉ S := (hnmemS v).mpr ⟨hv, by
    have e : v + v = 2 * v := by ring
    rwa [e]⟩
  rw [hconst u huS v hvS]
  unfold colD
  ring

/-- **WA4.** For `u, v, u + v` off the lattice the points of `u`, `v`, `−u−v` are on a line. -/
theorem colD_eq_zero {v u : ℂ} (hv : v ∉ L.lattice) (hu : u ∉ L.lattice)
    (huv : u + v ∉ L.lattice) : colD L v u = 0 := by
  by_cases h2v : 2 * v ∈ L.lattice
  · by_cases h2u : 2 * u ∈ L.lattice
    · have e1 := derivWeierstrassP_eq_zero_of_two_mul_mem L h2v
      have e2 := derivWeierstrassP_eq_zero_of_two_mul_mem L h2u
      have h2uv : 2 * (u + v) ∈ L.lattice := by
        have := add_mem h2u h2v
        have e : 2 * u + 2 * v = 2 * (u + v) := by ring
        rwa [e] at this
      have e3 := derivWeierstrassP_eq_zero_of_two_mul_mem L h2uv
      unfold colD
      rw [e1, e2, e3]
      ring
    · have hvu : v + u ∉ L.lattice := by rwa [add_comm]
      have h := colD_eq_zero_of_two L hu h2u hv hvu
      rw [colD_swap L v u] at h
      exact neg_eq_zero.mp h
  · exact colD_eq_zero_of_two L hv h2v hu huv

/-! ## WA5. The homomorphism -/

/-- The coefficients of the curve of a pair of periods. -/
def aL : ℂ := -(L.g₂ / 4)

def bL : ℂ := -(L.g₃ / 4)

lemma disc_ne_zero : 4 * aL L ^ 3 + 27 * bL L ^ 2 ≠ 0 := by
  have h := (Aperanton.LatticeEisenstein.exists_tau_jInv L).1
  intro h0
  apply h
  unfold aL bL at h0
  linear_combination -16 * h0

lemma equation_pt {z : ℂ} (hz : z ∉ L.lattice) :
    (short (aL L) (bL L)).Equation (℘[L] z) (℘'[L] z / 2) := by
  rw [equation_short]
  have h := L.derivWeierstrassP_sq z hz
  unfold aL bL
  linear_combination h / 4

lemma nonsingular_pt {z : ℂ} (hz : z ∉ L.lattice) :
    (short (aL L) (bL L)).Nonsingular (℘[L] z) (℘'[L] z / 2) := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp (equation_pt L hz)
  rw [short_Δ]
  exact mul_ne_zero (by norm_num) (disc_ne_zero L)

open Classical in
/-- **The point of `z`**: zero on the lattice, `(℘(z), ℘′(z)/2)` off it. -/
def ptL (z : ℂ) : (short (aL L) (bL L)).Point :=
  if hz : z ∈ L.lattice then 0
  else WeierstrassCurve.Affine.Point.some (℘[L] z) (℘'[L] z / 2) (nonsingular_pt L hz)

lemma ptL_of_mem {z : ℂ} (hz : z ∈ L.lattice) : ptL L z = 0 := by
  unfold ptL
  exact dite_eq_left hz

lemma ptL_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    ptL L z = WeierstrassCurve.Affine.Point.some (℘[L] z) (℘'[L] z / 2) (nonsingular_pt L hz) := by
  unfold ptL
  exact dite_eq_right hz

/-- **WA5, the kernel.** -/
theorem ptL_eq_zero_iff {z : ℂ} : ptL L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    rw [ptL_of_notMem L hz] at h
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h
  · exact ptL_of_mem L

lemma ptL_add_mem (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) : ptL L (z + l) = ptL L z := by
  by_cases hz : z ∈ L.lattice
  · rw [ptL_of_mem L hz, ptL_of_mem L (add_mem hz hl)]
  · have hzl : z + l ∉ L.lattice := fun hm ↦ hz (by
      have := sub_mem hm hl
      rwa [add_sub_cancel_right] at this)
    rw [ptL_of_notMem L hz, ptL_of_notMem L hzl]
    congr 1
    · exact L.weierstrassP_add_coe z ⟨l, hl⟩
    · rw [L.derivWeierstrassP_add_coe z ⟨l, hl⟩]

/-- **WA5, the parity.** -/
theorem ptL_neg (z : ℂ) : ptL L (-z) = -ptL L z := by
  by_cases hz : z ∈ L.lattice
  · rw [ptL_of_mem L hz, ptL_of_mem L (neg_mem hz)]
    rfl
  · have hnz : -z ∉ L.lattice := fun hm ↦ hz (by simpa using neg_mem hm)
    rw [ptL_of_notMem L hz, ptL_of_notMem L hnz, WeierstrassCurve.Affine.Point.neg_some]
    congr 1
    · exact L.weierstrassP_neg z
    · rw [negY_short, L.derivWeierstrassP_neg]
      ring

/-- **WA5, the generic case.** -/
theorem ptL_add_generic {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice)
    (huv : u + v ∉ L.lattice) (hsub : u - v ∉ L.lattice) (h1 : 2 * u + v ∉ L.lattice)
    (h2 : u + 2 * v ∉ L.lattice) : ptL L (u + v) = ptL L u + ptL L v := by
  classical
  rw [ptL_of_notMem L hu, ptL_of_notMem L hv, ptL_of_notMem L huv]
  obtain ⟨x₁, hx₁⟩ : ∃ x : ℂ, x = ℘[L] u := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y : ℂ, y = ℘'[L] u / 2 := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x : ℂ, x = ℘[L] v := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y : ℂ, y = ℘'[L] v / 2 := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x : ℂ, x = ℘[L] (u + v) := ⟨_, rfl⟩
  obtain ⟨y₃, hy₃⟩ : ∃ y : ℂ, y = ℘'[L] (u + v) / 2 := ⟨_, rfl⟩
  have hx12 : x₁ ≠ x₂ := by
    rw [hx₁, hx₂]
    intro h
    rcases sub_or_add_mem_lattice_of_eq L hu hv h with hm | hm
    · exact hsub hm
    · exact huv hm
  have hx31 : x₃ ≠ x₁ := by
    rw [hx₃, hx₁]
    intro h
    rcases sub_or_add_mem_lattice_of_eq L huv hu h with hm | hm
    · have e : u + v - u = v := by ring
      rw [e] at hm
      exact hv hm
    · have e : u + v + u = 2 * u + v := by ring
      rw [e] at hm
      exact h1 hm
  have hx32 : x₃ ≠ x₂ := by
    rw [hx₃, hx₂]
    intro h
    rcases sub_or_add_mem_lattice_of_eq L huv hv h with hm | hm
    · have e : u + v - v = u := by ring
      rw [e] at hm
      exact hu hm
    · have e : u + v + v = u + 2 * v := by ring
      rw [e] at hm
      exact h2 hm
  have E1 : y₁ ^ 2 = x₁ ^ 3 + aL L * x₁ + bL L := by
    rw [hy₁, hx₁]
    exact (equation_short _ _ _ _).mp (equation_pt L hu)
  have E2 : y₂ ^ 2 = x₂ ^ 3 + aL L * x₂ + bL L := by
    rw [hy₂, hx₂]
    exact (equation_short _ _ _ _).mp (equation_pt L hv)
  have E3 : y₃ ^ 2 = x₃ ^ 3 + aL L * x₃ + bL L := by
    rw [hy₃, hx₃]
    exact (equation_short _ _ _ _).mp (equation_pt L huv)
  have hD : y₁ * (x₃ - x₂) + y₂ * (x₁ - x₃) - y₃ * (x₂ - x₁) = 0 := by
    have h := colD_eq_zero L hv hu huv
    unfold colD at h
    rw [hy₁, hy₂, hy₃, hx₁, hx₂, hx₃]
    linear_combination h / 2
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l = (y₁ - y₂) / (x₁ - x₂) := ⟨_, rfl⟩
  have hx12' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have hlm : l * (x₁ - x₂) = y₁ - y₂ := by
    rw [hl]
    field_simp
  have hy2 : y₂ = y₁ - l * (x₁ - x₂) := by linear_combination hlm
  have hy : y₃ = -(l * (x₃ - x₁) + y₁) := by
    have hx21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
    refine mul_left_cancel₀ hx21 ?_
    rw [hy2] at hD
    linear_combination -hD
  have E2' : (y₁ - l * (x₁ - x₂)) ^ 2 = x₂ ^ 3 + aL L * x₂ + bL L := by rw [← hy2]; exact E2
  have E3' : (l * (x₃ - x₁) + y₁) ^ 2 = x₃ ^ 3 + aL L * x₃ + bL L := by
    rw [hy] at E3
    linear_combination E3
  have hA : l ^ 2 * (x₂ - x₁) + 2 * l * y₁ = x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + aL L :=
    mul_left_cancel₀ (sub_ne_zero.mpr hx12.symm) (by linear_combination E2' - E1)
  have hB : l ^ 2 * (x₃ - x₁) + 2 * l * y₁ = x₃ ^ 2 + x₁ * x₃ + x₁ ^ 2 + aL L :=
    mul_left_cancel₀ (sub_ne_zero.mpr hx31) (by linear_combination E3' - E1)
  have hC : (x₃ - x₂) * l ^ 2 = (x₃ - x₂) * (x₁ + x₂ + x₃) := by linear_combination hB - hA
  have hl2 : l ^ 2 = x₁ + x₂ + x₃ := mul_left_cancel₀ (sub_ne_zero.mpr hx32) hC
  have hx : x₃ = l ^ 2 - x₁ - x₂ := by linear_combination -hl2
  have hne : ¬(x₁ = x₂ ∧ y₁ = -y₂) := fun h ↦ hx12 h.1
  have hsum := Aperanton.EvaluationValuation.add_eq_of_slope (aL L) (bL L) l
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) (x₃ := x₃) (y₃ := y₃)
    (by rw [hx₁, hy₁]; exact nonsingular_pt L hu) (by rw [hx₂, hy₂]; exact nonsingular_pt L hv)
    (by rw [hx₃, hy₃]; exact nonsingular_pt L huv) hne (Or.inl ⟨hlm, hx12⟩) hx hy
  subst hx₁ hy₁ hx₂ hy₂ hx₃ hy₃
  exact hsum.symm

lemma countable_affine (α β : ℂ) (hα : α ≠ 0) : {h : ℂ | α * h + β ∈ L.lattice}.Countable := by
  have hsub : {h : ℂ | α * h + β ∈ L.lattice} ⊆
      (fun l : ℂ ↦ (l - β) / α) '' (L.lattice : Set ℂ) := by
    intro h hh
    refine ⟨α * h + β, hh, ?_⟩
    show (α * h + β - β) / α = h
    field_simp
    ring
  exact ((countable_lattice L).image _).mono hsub

/-- **WA5, THE HOMOMORPHISM.** -/
theorem ptL_add (u v : ℂ) : ptL L (u + v) = ptL L u + ptL L v := by
  by_cases hu : u ∈ L.lattice
  · rw [ptL_of_mem L hu, zero_add, add_comm, ptL_add_mem L v hu]
  by_cases hv : v ∈ L.lattice
  · rw [ptL_of_mem L hv, add_zero, ptL_add_mem L u hv]
  by_cases huv : u + v ∈ L.lattice
  · have h1 : ptL L v = -ptL L u := by
      have e : v = -u + (u + v) := by ring
      rw [e, ptL_add_mem L (-u) huv, ptL_neg]
    rw [ptL_of_mem L huv, h1, add_neg_cancel]
  -- a number `h` outside a countable set
  obtain ⟨conds, hconds⟩ : ∃ conds : List (ℂ × ℂ), conds =
      [(-1, u), (1, v), (-2, u - v), (-1, 2 * u + v), (1, u + 2 * v), (-1, 0), (1, u),
        (-1, 2 * u), (-2, u), (1, 0), (-1, v), (1, 2 * v), (2, v)] := ⟨_, rfl⟩
  have hα : ∀ p ∈ conds, p.1 ≠ 0 := by
    intro p hp
    rw [hconds] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hcount : (⋃ p ∈ conds, {h : ℂ | p.1 * h + p.2 ∈ L.lattice}).Countable :=
    (List.finite_toSet conds).countable.biUnion fun p hp ↦ countable_affine L p.1 p.2 (hα p hp)
  obtain ⟨h, hh⟩ := (hcount.dense_compl ℂ).nonempty
  have key : ∀ α β : ℂ, (α, β) ∈ conds → ∀ x : ℂ, x = α * h + β → x ∉ L.lattice := by
    intro α β hm x hx hmem
    apply hh
    rw [hx] at hmem
    exact Set.mem_biUnion hm hmem
  have m : ∀ α β : ℂ, (α, β) ∈
      [((-1 : ℂ), u), (1, v), (-2, u - v), (-1, 2 * u + v), (1, u + 2 * v), (-1, 0), (1, u),
        (-1, 2 * u), (-2, u), (1, 0), (-1, v), (1, 2 * v), (2, v)] → (α, β) ∈ conds := by
    intro α β hm
    rw [hconds]
    exact hm
  -- the three generic sums
  have e1 : ptL L (u + v) = ptL L (u - h) + ptL L (v + h) := by
    have e : u + v = (u - h) + (v + h) := by ring
    have huv' : (u - h) + (v + h) ∉ L.lattice := by rwa [← e]
    rw [e]
    exact ptL_add_generic L
      (key (-1) u (m _ _ (by simp)) _ (by ring))
      (key 1 v (m _ _ (by simp)) _ (by ring))
      huv'
      (key (-2) (u - v) (m _ _ (by simp)) _ (by ring))
      (key (-1) (2 * u + v) (m _ _ (by simp)) _ (by ring))
      (key 1 (u + 2 * v) (m _ _ (by simp)) _ (by ring))
  have e2 : ptL L (u - h) = ptL L u + ptL L (-h) := by
    have e : u - h = u + -h := sub_eq_add_neg u h
    rw [e]
    exact ptL_add_generic L hu
      (key (-1) 0 (m _ _ (by simp)) _ (by ring))
      (key (-1) u (m _ _ (by simp)) _ (by ring))
      (key 1 u (m _ _ (by simp)) _ (by ring))
      (key (-1) (2 * u) (m _ _ (by simp)) _ (by ring))
      (key (-2) u (m _ _ (by simp)) _ (by ring))
  have e3 : ptL L (v + h) = ptL L v + ptL L h :=
    ptL_add_generic L hv
      (key 1 0 (m _ _ (by simp)) _ (by ring))
      (key 1 v (m _ _ (by simp)) _ (by ring))
      (key (-1) v (m _ _ (by simp)) _ (by ring))
      (key 1 (2 * v) (m _ _ (by simp)) _ (by ring))
      (key 2 v (m _ _ (by simp)) _ (by ring))
  rw [e1, e2, e3, ptL_neg]
  abel

/-- **WA5.** The point determines the argument modulo the lattice. -/
theorem ptL_eq_iff {z w : ℂ} : ptL L z = ptL L w ↔ z - w ∈ L.lattice := by
  have h : ptL L (z - w) = ptL L z - ptL L w := by
    rw [sub_eq_add_neg, ptL_add, ptL_neg, ← sub_eq_add_neg]
  rw [← ptL_eq_zero_iff, h, sub_eq_zero]

/-- The homomorphism, bundled. -/
def ptHom : ℂ →+ (short (aL L) (bL L)).Point where
  toFun := ptL L
  map_zero' := ptL_of_mem L (zero_mem _)
  map_add' := ptL_add L

end

end Aperanton.WeierstrassAddition
