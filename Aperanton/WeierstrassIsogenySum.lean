/-
  Aperanton/WeierstrassIsogenySum.lean -- A MAP OF LATTICES AS A FINITE SUM: FOR `λ Λ₁ ⊂ Λ₂`,
  `℘₂(λ z) = λ⁻² Σ (℘₁(z − t) − ℘₁(t))`, THE SUM OVER REPRESENTATIVES `t` OF `λ⁻¹Λ₂/Λ₁`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 37 (staked alone at `1dcc31a04f` before any line of this file), items WI1 to WI3.  It
  is the analytic step of the maps `P_λ` of the node L1 of the page's 17.4.

  The data: `L₁ L₂ : PeriodPair`, `lam : ℂ`, `n : ℕ` with `IsMap L₁ L₂ lam n`: `lam ≠ 0`, `0 < n`,
  `lam Λ₁ ⊂ Λ₂`, and for every `s`, `lam s ∈ Λ₂ → n s ∈ Λ₁`.

  What is proved.
   WI1  `rep`, `rep_inj`, `exists_rep`: the representatives `(i ω₁ + j ω₂)/n`, `(i, j)` in
        `Fin n × Fin n`; two different pairs differ by a number outside `Λ₁`; every `s` with
        `n s ∈ Λ₁` is a representative plus an element of `Λ₁`.  `kerSet`: the pairs with
        `lam · rep ∈ Λ₂`.
   WI2  `IsMap.weierstrassP_mul`: for `lam z ∉ Λ₂`, `℘₂(lam z) = (lam²)⁻¹ · isoSum z`, where
        `isoSum z = Σ_{kerSet} (℘₁(z − rep) − ℘₁(rep))` (Mathlib's `℘` is `0` on the lattice, so
        the pair `(0, 0)` contributes `℘₁(z)`).
   WI3  `IsMap.derivWeierstrassP_mul`: for `lam z ∉ Λ₂`,
        `℘₂′(lam z) · lam = (lam²)⁻¹ · Σ_{kerSet} ℘₁′(z − rep)`.

  The route is derived at the desk (the page's 37): the difference of the two sides of WI2 is
  periodic under `Λ₁`, analytic off `S = {z : lam z ∈ Λ₂}`, and at a representative the two double
  poles cancel as written; `const_of_periodic_removable` of `WeierstrassAddition` makes it
  constant, and the constant is the value at `0` of the extension, which is `0`.
  Classical: `W = 0`; the claim is the build.  NOT proved here: the rational function, the point
  of the twist, its additivity (the next file).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassAddition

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

namespace Aperanton.WeierstrassIsogeny

open Aperanton.WeierstrassAddition

noncomputable section

variable (L₁ L₂ : PeriodPair)

/-! ## WI1. The representatives -/

/-- Two periods are independent over the integers. -/
lemma int_indep (L : PeriodPair) {a b : ℤ} (h : (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂ = 0) :
    a = 0 ∧ b = 0 := by
  have hind := LinearIndependent.pair_iff.mp L.indep (a : ℝ) (b : ℝ)
  have h' : (a : ℝ) • L.ω₁ + (b : ℝ) • L.ω₂ = 0 := by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    exact h
  obtain ⟨h1, h2⟩ := hind h'
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The representative of the pair `(i, j)`: `(i ω₁ + j ω₂)/n`. -/
def rep (n : ℕ) (p : Fin n × Fin n) : ℂ :=
  (((p.1 : ℕ) : ℂ) * L₁.ω₁ + ((p.2 : ℕ) : ℂ) * L₁.ω₂) / (n : ℂ)

/-- **WI1.** Two pairs whose representatives differ by an element of the lattice are equal. -/
lemma rep_inj {n : ℕ} (hn : 0 < n) {p q : Fin n × Fin n}
    (h : rep L₁ n p - rep L₁ n q ∈ L₁.lattice) : p = q := by
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp h
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 : (n : ℂ) * ((c : ℂ) * L₁.ω₁ + (d : ℂ) * L₁.ω₂) =
      (((p.1 : ℕ) : ℂ) * L₁.ω₁ + ((p.2 : ℕ) : ℂ) * L₁.ω₂) -
        (((q.1 : ℕ) : ℂ) * L₁.ω₁ + ((q.2 : ℕ) : ℂ) * L₁.ω₂) := by
    rw [hcd]
    unfold rep
    field_simp
  have key : (((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) - (n : ℤ) * c = 0) ∧
      (((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ) - (n : ℤ) * d = 0) := by
    apply int_indep L₁
    push_cast
    linear_combination -h2
  have hp1 := p.1.isLt
  have hq1 := q.1.isLt
  have hp2 := p.2.isLt
  have hq2 := q.2.isLt
  have e1 : ((p.1 : ℕ) : ℤ) = ((q.1 : ℕ) : ℤ) := by
    have hdvd : (n : ℤ) ∣ ((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ) := ⟨c, by linarith [key.1]⟩
    have habs : |((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)| < (n : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    linarith
  have e2 : ((p.2 : ℕ) : ℤ) = ((q.2 : ℕ) : ℤ) := by
    have hdvd : (n : ℤ) ∣ ((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ) := ⟨d, by linarith [key.2]⟩
    have habs : |((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)| < (n : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast e1)) (Fin.ext (by exact_mod_cast e2))

/-- **WI1.** Every `s` with `n s` in the lattice is a representative plus an element of the
lattice. -/
lemma exists_rep {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : (n : ℂ) * s ∈ L₁.lattice) :
    ∃ p : Fin n × Fin n, s - rep L₁ n p ∈ L₁.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hs
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha0 := Int.emod_nonneg a hnz
  have ha1 := Int.emod_lt_of_pos a hnpos
  have hb0 := Int.emod_nonneg b hnz
  have hb1 := Int.emod_lt_of_pos b hnpos
  have ha : (((a % (n : ℤ)).toNat : ℕ) : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg ha0
  have hb : (((b % (n : ℤ)).toNat : ℕ) : ℤ) = b % (n : ℤ) := Int.toNat_of_nonneg hb0
  refine ⟨(⟨(a % (n : ℤ)).toNat, by omega⟩, ⟨(b % (n : ℤ)).toNat, by omega⟩), ?_⟩
  rw [PeriodPair.mem_lattice]
  refine ⟨a / (n : ℤ), b / (n : ℤ), ?_⟩
  have ca : (((a % (n : ℤ)).toNat : ℕ) : ℂ) = ((a % (n : ℤ) : ℤ) : ℂ) := by
    have h := congrArg (Int.cast : ℤ → ℂ) ha
    rwa [Int.cast_natCast] at h
  have cb : (((b % (n : ℤ)).toNat : ℕ) : ℂ) = ((b % (n : ℤ) : ℤ) : ℂ) := by
    have h := congrArg (Int.cast : ℤ → ℂ) hb
    rwa [Int.cast_natCast] at h
  have hA : (a : ℂ) = (n : ℂ) * ((a / (n : ℤ) : ℤ) : ℂ) + ((a % (n : ℤ) : ℤ) : ℂ) := by
    have h := Int.emod_def a (n : ℤ)
    have h' : a = (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) := by linarith
    exact_mod_cast h'
  have hB : (b : ℂ) = (n : ℂ) * ((b / (n : ℤ) : ℤ) : ℂ) + ((b % (n : ℤ) : ℤ) : ℂ) := by
    have h := Int.emod_def b (n : ℤ)
    have h' : b = (n : ℤ) * (b / (n : ℤ)) + b % (n : ℤ) := by linarith
    exact_mod_cast h'
  have hs' : s = ((a : ℂ) * L₁.ω₁ + (b : ℂ) * L₁.ω₂) / (n : ℂ) := by
    rw [hab]
    field_simp
  show ((a / (n : ℤ) : ℤ) : ℂ) * L₁.ω₁ + ((b / (n : ℤ) : ℤ) : ℂ) * L₁.ω₂ =
    s - ((((a % (n : ℤ)).toNat : ℕ) : ℂ) * L₁.ω₁ + (((b % (n : ℤ)).toNat : ℕ) : ℂ) * L₁.ω₂) /
      (n : ℂ)
  rw [hs', ca, cb, ← sub_div, eq_div_iff hn0]
  linear_combination -L₁.ω₁ * hA - L₁.ω₂ * hB

lemma rep_zero {n : ℕ} (hn : 0 < n) : rep L₁ n (⟨0, hn⟩, ⟨0, hn⟩) = 0 := by
  unfold rep
  simp

/-! ## The kernel and the sum -/

open Classical in
/-- The pairs whose representative is sent into the second lattice. -/
def kerSet (lam : ℂ) (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ lam * rep L₁ n p ∈ L₂.lattice

lemma mem_kerSet {lam : ℂ} {n : ℕ} {p : Fin n × Fin n} :
    p ∈ kerSet L₁ L₂ lam n ↔ lam * rep L₁ n p ∈ L₂.lattice := by
  unfold kerSet
  simp

/-- The sum over the kernel. -/
def isoSum (lam : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ kerSet L₁ L₂ lam n, (℘[L₁] (z - rep L₁ n p) - ℘[L₁] (rep L₁ n p))

/-- **A map of lattices, with the multiple of its dual.** -/
structure IsMap (lam : ℂ) (n : ℕ) : Prop where
  ne : lam ≠ 0
  pos : 0 < n
  map : ∀ z ∈ L₁.lattice, lam * z ∈ L₂.lattice
  dual : ∀ s : ℂ, lam * s ∈ L₂.lattice → (n : ℂ) * s ∈ L₁.lattice

variable {L₁ L₂}

lemma weierstrassPExcept_zero_zero (L : PeriodPair) : ℘[L - (0 : ℂ)] 0 = 0 := by
  unfold PeriodPair.weierstrassPExcept
  simp

/-- Near a point, away from it, `lam z` is not in the lattice. -/
lemma eventually_ne_mul_notMem (L : PeriodPair) {lam : ℂ} (hlam : lam ≠ 0) (p : ℂ) :
    ∀ᶠ z in 𝓝[≠] p, lam * z ∉ L.lattice := by
  have h1 : ∀ᶠ y in 𝓝 (lam * p), y ∈ ((L.lattice : Set ℂ) \ {lam * p})ᶜ :=
    L.compl_lattice_sdiff_singleton_mem_nhds (lam * p)
  have hc : Continuous fun z : ℂ ↦ lam * z := continuous_const.mul continuous_id
  have h2 : Tendsto (fun z : ℂ ↦ lam * z) (𝓝 p) (𝓝 (lam * p)) := hc.tendsto p
  have h3 : ∀ᶠ z in 𝓝[≠] p, lam * z ∈ ((L.lattice : Set ℂ) \ {lam * p})ᶜ :=
    (h2.eventually h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [h3, self_mem_nhdsWithin] with z hz hzp hmem
  exact hz ⟨hmem, fun h ↦ hzp (mul_left_cancel₀ hlam h)⟩

namespace IsMap

variable {lam : ℂ} {n : ℕ} (H : IsMap L₁ L₂ lam n)
include H

/-- A translate by the first lattice stays outside `S`. -/
lemma add_notMem {z l : ℂ} (hz : lam * z ∉ L₂.lattice) (hl : l ∈ L₁.lattice) :
    lam * (z + l) ∉ L₂.lattice := by
  intro hm
  apply hz
  have h1 := sub_mem hm (H.map l hl)
  have e : lam * (z + l) - lam * l = lam * z := by ring
  rwa [e] at h1

/-- Off `S`, no difference with a point of the kernel is in the first lattice. -/
lemma sub_rep_notMem {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ kerSet L₁ L₂ lam n) : z - rep L₁ n p ∉ L₁.lattice := by
  intro hm
  apply hz
  have h1 := add_mem (H.map _ hm) ((mem_kerSet L₁ L₂).mp hp)
  have e : lam * (z - rep L₁ n p) + lam * rep L₁ n p = lam * z := by ring
  rwa [e] at h1

/-- The difference of the two sides of WI2. -/
def diff (lam : ℂ) (n : ℕ) (L₁ L₂ : PeriodPair) (z : ℂ) : ℂ :=
  ℘[L₂] (lam * z) - (lam ^ 2)⁻¹ * isoSum L₁ L₂ lam n z

omit H in
lemma analyticAt_fun_sum {ι : Type*} (N : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ}
    (h : ∀ i ∈ N, AnalyticAt ℂ (f i) c) : AnalyticAt ℂ (fun z ↦ ∑ i ∈ N, f i z) c := by
  have e : (fun z ↦ ∑ i ∈ N, f i z) = ∑ i ∈ N, f i := by
    funext z
    rw [Finset.sum_apply]
  rw [e]
  exact Finset.analyticAt_sum N h

lemma analyticAt_diff {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    AnalyticAt ℂ (diff lam n L₁ L₂) z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ lam * w) z := by fun_prop
  have a1 : AnalyticAt ℂ (fun w ↦ ℘[L₂] (lam * w)) z :=
    (L₂.analyticOnNhd_weierstrassP (lam * z) hz).comp_of_eq h1 rfl
  have a2 : AnalyticAt ℂ (isoSum L₁ L₂ lam n) z := by
    unfold isoSum
    refine analyticAt_fun_sum _ fun p hp ↦ ?_
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w - rep L₁ n p) z := by fun_prop
    have a3 : AnalyticAt ℂ (fun w ↦ ℘[L₁] (w - rep L₁ n p)) z :=
      (L₁.analyticOnNhd_weierstrassP (z - rep L₁ n p) (H.sub_rep_notMem hz hp)).comp_of_eq h2 rfl
    fun_prop
  unfold diff
  fun_prop

lemma diff_add {z l : ℂ} (hl : l ∈ L₁.lattice) :
    diff lam n L₁ L₂ (z + l) = diff lam n L₁ L₂ z := by
  unfold diff isoSum
  have e1 : lam * (z + l) = lam * z + ((⟨lam * l, H.map l hl⟩ : L₂.lattice) : ℂ) := by
    show lam * (z + l) = lam * z + lam * l
    ring
  rw [e1, L₂.weierstrassP_add_coe]
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have e2 : z + l - rep L₁ n p = z - rep L₁ n p + ((⟨l, hl⟩ : L₁.lattice) : ℂ) := by
    show z + l - rep L₁ n p = z - rep L₁ n p + l
    ring
  rw [e2, L₁.weierstrassP_add_coe]

/-- The extension of the difference across a representative of the kernel. -/
def ext (lam : ℂ) (n : ℕ) (L₁ L₂ : PeriodPair) (p₀ : Fin n × Fin n) (z : ℂ) : ℂ :=
  ℘[L₂ - (lam * rep L₁ n p₀)] (lam * z) - 1 / (lam * rep L₁ n p₀) ^ 2 -
    (lam ^ 2)⁻¹ * (℘[L₁ - (0 : ℂ)] (z - rep L₁ n p₀) - ℘[L₁] (rep L₁ n p₀)) -
    (lam ^ 2)⁻¹ * ∑ p ∈ (kerSet L₁ L₂ lam n).erase p₀,
      (℘[L₁] (z - rep L₁ n p) - ℘[L₁] (rep L₁ n p))

lemma analyticAt_ext {p₀ : Fin n × Fin n} (hp₀ : p₀ ∈ kerSet L₁ L₂ lam n) :
    AnalyticAt ℂ (ext lam n L₁ L₂ p₀) (rep L₁ n p₀) := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ lam * w) (rep L₁ n p₀) := by fun_prop
  have a1 : AnalyticAt ℂ (fun w ↦ ℘[L₂ - (lam * rep L₁ n p₀)] (lam * w)) (rep L₁ n p₀) :=
    (L₂.analyticAt_weierstrassPExcept (lam * rep L₁ n p₀)).comp_of_eq h1 rfl
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ w - rep L₁ n p₀) (rep L₁ n p₀) := by fun_prop
  have a2 : AnalyticAt ℂ (fun w ↦ ℘[L₁ - (0 : ℂ)] (w - rep L₁ n p₀)) (rep L₁ n p₀) :=
    (L₁.analyticAt_weierstrassPExcept (0 : ℂ)).comp_of_eq h2 (sub_self _)
  have a3 : AnalyticAt ℂ (fun w ↦ ∑ p ∈ (kerSet L₁ L₂ lam n).erase p₀,
      (℘[L₁] (w - rep L₁ n p) - ℘[L₁] (rep L₁ n p))) (rep L₁ n p₀) := by
    refine analyticAt_fun_sum _ fun p hp ↦ ?_
    have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
    have hnm : rep L₁ n p₀ - rep L₁ n p ∉ L₁.lattice := fun hm ↦ hne (rep_inj L₁ H.pos hm).symm
    have h3 : AnalyticAt ℂ (fun w : ℂ ↦ w - rep L₁ n p) (rep L₁ n p₀) := by fun_prop
    have a4 : AnalyticAt ℂ (fun w ↦ ℘[L₁] (w - rep L₁ n p)) (rep L₁ n p₀) :=
      (L₁.analyticOnNhd_weierstrassP (rep L₁ n p₀ - rep L₁ n p) hnm).comp_of_eq h3 rfl
    fun_prop
  unfold ext
  fun_prop

lemma diff_eq_ext {p₀ : Fin n × Fin n} (hp₀ : p₀ ∈ kerSet L₁ L₂ lam n) {z : ℂ}
    (hz : z ≠ rep L₁ n p₀) : diff lam n L₁ L₂ z = ext lam n L₁ L₂ p₀ z := by
  classical
  have hmem : lam * rep L₁ n p₀ ∈ L₂.lattice := (mem_kerSet L₁ L₂).mp hp₀
  have e1 := L₂.weierstrassPExcept_add ⟨lam * rep L₁ n p₀, hmem⟩ (lam * z)
  have e2 := Finset.add_sum_erase (kerSet L₁ L₂ lam n)
    (fun p ↦ ℘[L₁] (z - rep L₁ n p) - ℘[L₁] (rep L₁ n p)) hp₀
  have e3 := weierstrassP_eq_except_zero L₁ (z - rep L₁ n p₀)
  have hz' : z - rep L₁ n p₀ ≠ 0 := sub_ne_zero.mpr hz
  have hlz : lam * z - lam * rep L₁ n p₀ ≠ 0 := by
    have e : lam * z - lam * rep L₁ n p₀ = lam * (z - rep L₁ n p₀) := by ring
    rw [e]
    exact mul_ne_zero H.ne hz'
  unfold diff ext isoSum
  rw [← e1, ← e2, e3]
  have hl := H.ne
  field_simp
  ring

/-- **WI2.** `℘₂(lam z) = (lam²)⁻¹ Σ (℘₁(z − t) − ℘₁(t))`, the sum over the kernel. -/
theorem weierstrassP_mul {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    ℘[L₂] (lam * z) = (lam ^ 2)⁻¹ * isoSum L₁ L₂ lam n z := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {w : ℂ | lam * w ∈ L₂.lattice} := ⟨_, rfl⟩
  have hmemS : ∀ w : ℂ, w ∈ S ↔ lam * w ∈ L₂.lattice := by
    intro w
    rw [hS]
    rfl
  have hScount : S.Countable := by
    have h := countable_affine L₂ lam 0 H.ne
    rw [hS]
    simpa using h
  have hcm : Continuous fun w : ℂ ↦ lam * w := continuous_const.mul continuous_id
  have hScl : IsClosed S := by
    rw [hS]
    exact L₂.isClosed_lattice.preimage hcm
  have hSd : ∀ p ∈ S, ∀ᶠ w in 𝓝[≠] p, w ∉ S := by
    intro p _
    filter_upwards [eventually_ne_mul_notMem L₂ H.ne p] with w hw
    exact fun hm ↦ hw ((hmemS w).mp hm)
  have hF : ∀ w ∉ S, AnalyticAt ℂ (diff lam n L₁ L₂) w := fun w hw ↦
    H.analyticAt_diff (fun hm ↦ hw ((hmemS w).mpr hm))
  have hext : ∀ p ∈ S, ∃ l ∈ L₁.lattice, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (p + l) ∧
      ∀ᶠ w in 𝓝[≠] (p + l), diff lam n L₁ L₂ w = g w := by
    intro p hp
    obtain ⟨p₀, hp₀⟩ := exists_rep L₁ H.pos (H.dual p ((hmemS p).mp hp))
    have hk : p₀ ∈ kerSet L₁ L₂ lam n := by
      rw [mem_kerSet]
      have h1 := sub_mem ((hmemS p).mp hp) (H.map _ hp₀)
      have e : lam * p - lam * (p - rep L₁ n p₀) = lam * rep L₁ n p₀ := by ring
      rwa [e] at h1
    have e : p + -(p - rep L₁ n p₀) = rep L₁ n p₀ := by ring
    refine ⟨-(p - rep L₁ n p₀), neg_mem hp₀, ext lam n L₁ L₂ p₀, ?_, ?_⟩
    · rw [e]
      exact H.analyticAt_ext hk
    · rw [e]
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact H.diff_eq_ext hk hw
  have hper : ∀ w ∉ S, ∀ l ∈ L₁.lattice, w + l ∉ S ∧
      diff lam n L₁ L₂ (w + l) = diff lam n L₁ L₂ w := by
    intro w hw l hl
    refine ⟨fun hm ↦ ?_, H.diff_add hl⟩
    exact H.add_notMem (fun hm' ↦ hw ((hmemS w).mpr hm')) hl ((hmemS _).mp hm)
  have hconst := const_of_periodic_removable L₁ hScount hScl hSd hF hext hper
  -- the constant is the value at `0` of the extension at the pair `(0, 0)`
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀ : Fin n × Fin n, p₀ = (⟨0, H.pos⟩, ⟨0, H.pos⟩) := ⟨_, rfl⟩
  have hr0 : rep L₁ n p₀ = 0 := by
    rw [hp₀def]
    exact rep_zero L₁ H.pos
  have hk0 : p₀ ∈ kerSet L₁ L₂ lam n := by
    rw [mem_kerSet, hr0, mul_zero]
    exact zero_mem _
  have hg0 : ext lam n L₁ L₂ p₀ 0 = 0 := by
    unfold ext
    rw [hr0, mul_zero, sub_zero, weierstrassPExcept_zero_zero L₂, weierstrassPExcept_zero_zero L₁,
      L₁.weierstrassP_zero]
    have hsum : ∑ p ∈ (kerSet L₁ L₂ lam n).erase p₀,
        (℘[L₁] (0 - rep L₁ n p) - ℘[L₁] (rep L₁ n p)) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [zero_sub, L₁.weierstrassP_neg, sub_self]
    rw [hsum]
    norm_num
  have hzS : z ∉ S := fun hm ↦ hz ((hmemS z).mp hm)
  have hlim1 : Tendsto (diff lam n L₁ L₂) (𝓝[≠] 0) (𝓝 (ext lam n L₁ L₂ p₀ 0)) := by
    have hcont : ContinuousAt (ext lam n L₁ L₂ p₀) 0 := by
      have h := H.analyticAt_ext hk0
      rw [hr0] at h
      exact h.continuousAt
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ rep L₁ n p₀ := by
      rw [hr0]
      exact hw
    exact (H.diff_eq_ext hk0 hw').symm
  have hlim2 : Tendsto (diff lam n L₁ L₂) (𝓝[≠] 0) (𝓝 (diff lam n L₁ L₂ z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_mul_notMem L₂ H.ne 0] with w hw
    exact hconst z hzS w (fun hm ↦ hw ((hmemS w).mp hm))
  have hval := tendsto_nhds_unique hlim2 hlim1
  rw [hg0] at hval
  unfold diff at hval
  exact sub_eq_zero.mp hval

/-- **WI3.** The derivative of WI2. -/
theorem derivWeierstrassP_mul {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    ℘'[L₂] (lam * z) * lam =
      (lam ^ 2)⁻¹ * ∑ p ∈ kerSet L₁ L₂ lam n, ℘'[L₁] (z - rep L₁ n p) := by
  have hcm : Continuous fun w : ℂ ↦ lam * w := continuous_const.mul continuous_id
  have hopen : IsOpen {w : ℂ | lam * w ∉ L₂.lattice} :=
    (L₂.isClosed_lattice.preimage hcm).isOpen_compl
  have hEq : (fun w ↦ ℘[L₂] (lam * w)) =ᶠ[𝓝 z] fun w ↦ (lam ^ 2)⁻¹ * isoSum L₁ L₂ lam n w := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact H.weierstrassP_mul hw
  have hd1 : HasDerivAt (fun w ↦ ℘[L₂] (lam * w)) (℘'[L₂] (lam * z) * lam) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ lam * w) lam z := by
      simpa using (hasDerivAt_id' z).const_mul lam
    exact (hasDerivAt_weierstrassP L₂ hz).comp z h1
  have hd2 : HasDerivAt (fun w ↦ (lam ^ 2)⁻¹ * isoSum L₁ L₂ lam n w)
      ((lam ^ 2)⁻¹ * ∑ p ∈ kerSet L₁ L₂ lam n, ℘'[L₁] (z - rep L₁ n p)) z := by
    refine HasDerivAt.const_mul _ ?_
    unfold isoSum
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    have h2 : HasDerivAt (fun w ↦ ℘[L₁] (w - rep L₁ n p)) (℘'[L₁] (z - rep L₁ n p)) z :=
      HasDerivAt.comp_sub_const z (rep L₁ n p)
        (hasDerivAt_weierstrassP L₁ (H.sub_rep_notMem hz hp))
    exact h2.sub_const _
  exact hd1.unique (hd2.congr_of_eventuallyEq hEq)

end IsMap

end

end Aperanton.WeierstrassIsogeny
