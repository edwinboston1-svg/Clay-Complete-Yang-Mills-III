/-
  Aperanton/WeierstrassIsogenyValues.lean -- A MAP OF LATTICES IN THE COORDINATES OF THE CURVES:
  `℘₂(λ z) = u(℘₁(z))` AND `℘₂′(λ z)/2 = (℘₁′(z)/2) · v(℘₁(z))`, WITH `u` AND `v` FINITE SUMS OF
  FRACTIONS OF POLYNOMIALS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 37 (staked alone at `1dcc31a04f`), item WI4.  It stands on WI2 and WI3
  (`WeierstrassIsogenySum`) and on the addition law (`WeierstrassAddition`).

  What is proved (`H : IsMap L₁ L₂ lam n`, `a₁ = aL L₁`, `b₁ = bL L₁`, `f₁ = X³ + a₁ X + b₁`).
   A    `weierstrassP_add_of_ne`: the chord law in coordinates, read off the homomorphism;
        `two_mul_mem_of_deriv_eq_zero`: a zero of `℘′` off the lattice is a half-period;
        `infinite_image_compl`: `℘` takes infinitely many values off a countable set.
   WI4  `IsMap.weierstrassP_mul_eq_uval`: for `lam z ∉ Λ₂`, `℘₂(lam z) = uval (℘₁ z)`,
        `uval x = (lam²)⁻¹ (x + Σ_{ker'} Nu(x)/Du(x))`, the sum over the classes of the kernel other
        than zero, `Du = (X − e)²`, `Nu = f₁ + f₁(e) − (X + 2e)(X − e)²`, `e = ℘₁` of the class;
        `IsMap.derivWeierstrassP_mul_eq_vval`: `℘₂′(lam z)/2 = (℘₁′(z)/2) · vval (℘₁ z)`,
        `vval x = (lam³)⁻¹ (1 + Σ_{ker'} Nv(x)/Dv(x))`, `Dv = (X − e)³`,
        `Nv = −(f₁ + 3 f₁(e)) + (2X + e)(X − e)² − (X − e)³`.

  The route (the page's 37): the left sides are even and odd in `z`, so the sums of WI2 and WI3
  are half of themselves plus or minus their reflections, and `℘₁(z − t) + ℘₁(z + t)`,
  `℘₁′(z − t) + ℘₁′(z + t)` are given by the chord law; no pairing of a class with its opposite is
  made.  Classical (Vélu's formulas): `W = 0`; the claim is the build.  NOT proved here: the
  point of the twist (the next file).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassIsogenySum

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Topology Polynomial
open scoped PeriodPair

namespace Aperanton.WeierstrassIsogeny

open Aperanton.WeierstrassAddition Aperanton.ReductionOfPoints

noncomputable section

/-! ## A. The chord law in coordinates; zeros of `℘′`; infinitely many values -/

/-- A zero of `℘′` off the lattice is a half-period. -/
theorem two_mul_mem_of_deriv_eq_zero (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (h : ℘'[L] z = 0) : 2 * z ∈ L.lattice := by
  have hnz : -z ∉ L.lattice := fun hm ↦ hz (by simpa using neg_mem hm)
  have e1 : ℘[L] z = ℘[L] (-z) := (L.weierstrassP_neg z).symm
  have e2 : ℘'[L] z = ℘'[L] (-z) := by rw [L.derivWeierstrassP_neg, h, neg_zero]
  have h3 := sub_mem_lattice_of_eq L hz hnz e1 e2
  have e : z - -z = 2 * z := by ring
  rwa [e] at h3

/-- **The chord law in coordinates.** -/
theorem weierstrassP_add_of_ne (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (hzt : z + t ∉ L.lattice) (hne : ℘[L] z ≠ ℘[L] t) :
    ℘[L] (z + t) = ((℘'[L] z / 2 - ℘'[L] t / 2) / (℘[L] z - ℘[L] t)) ^ 2 - ℘[L] z - ℘[L] t ∧
      ℘'[L] (z + t) / 2 = -(((℘'[L] z / 2 - ℘'[L] t / 2) / (℘[L] z - ℘[L] t)) *
        (((℘'[L] z / 2 - ℘'[L] t / 2) / (℘[L] z - ℘[L] t)) ^ 2 - ℘[L] z - ℘[L] t - ℘[L] z) +
          ℘'[L] z / 2) := by
  have h := ptL_add L z t
  rw [ptL_of_notMem L hz, ptL_of_notMem L ht, ptL_of_notMem L hzt,
    WeierstrassCurve.Affine.Point.add_of_X_ne hne, WeierstrassCurve.Affine.Point.some.injEq,
    addX_short, addY_short, WeierstrassCurve.Affine.slope_of_X_ne hne] at h
  exact h

/-- Off a countable set `℘` takes infinitely many values. -/
theorem infinite_image_compl (L : PeriodPair) {B : Set ℂ} (hB : B.Countable) :
    (℘[L] '' Bᶜ).Infinite := by
  intro hfin
  have hfib : ∀ c : ℂ, {w : ℂ | w ∉ L.lattice ∧ ℘[L] w = c}.Countable := by
    intro c
    by_cases hne : ∃ z₀, z₀ ∉ L.lattice ∧ ℘[L] z₀ = c
    · obtain ⟨z₀, hz₀, hc⟩ := hne
      refine ((countable_shift L (-z₀)).union (countable_shift L z₀)).mono ?_
      rintro w ⟨hw, hwc⟩
      rcases sub_or_add_mem_lattice_of_eq L hw hz₀ (hwc.trans hc.symm) with h | h
      · left
        show w + -z₀ ∈ L.lattice
        rwa [← sub_eq_add_neg]
      · right
        exact h
    · have he : {w : ℂ | w ∉ L.lattice ∧ ℘[L] w = c} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw hwc
        exact hne ⟨w, hw, hwc⟩
      rw [he]
      exact Set.countable_empty
  have hcov : Bᶜ ⊆ (L.lattice : Set ℂ) ∪
      ⋃ c ∈ ℘[L] '' Bᶜ, {w : ℂ | w ∉ L.lattice ∧ ℘[L] w = c} := by
    intro w hw
    by_cases hwl : w ∈ L.lattice
    · exact Or.inl hwl
    · exact Or.inr (Set.mem_biUnion (Set.mem_image_of_mem _ hw) ⟨hwl, rfl⟩)
  have hc1 : (Bᶜ).Countable :=
    ((countable_lattice L).union (hfin.countable.biUnion fun c _ ↦ hfib c)).mono hcov
  have hu : (Set.univ : Set ℂ).Countable := by
    have h := hB.union hc1
    rwa [Set.union_compl_self] at h
  exact not_countable_complex hu

/-! ## B. Two identities of fractions -/

lemma uTerm_identity {x e y yt : ℂ} (hd : x - e ≠ 0) :
    (((y + yt) / (x - e)) ^ 2 - x - e) + (((y - yt) / (x - e)) ^ 2 - x - e) - 2 * e =
      2 * ((y ^ 2 + yt ^ 2 - (x + 2 * e) * (x - e) ^ 2) / (x - e) ^ 2) := by
  field_simp
  ring

lemma vTerm_identity {x e y yt : ℂ} (hd : x - e ≠ 0) :
    -(((y + yt) / (x - e)) * (((y + yt) / (x - e)) ^ 2 - x - e - x) + y) +
        -(((y - yt) / (x - e)) * (((y - yt) / (x - e)) ^ 2 - x - e - x) + y) =
      2 * y * ((-(y ^ 2 + 3 * yt ^ 2) + (2 * x + e) * (x - e) ^ 2 - (x - e) ^ 3) / (x - e) ^ 3) := by
  field_simp
  ring

/-! ## C. The cubic and the polynomials of the fractions -/

/-- The cubic of a short curve. -/
def cubic (a b : ℂ) : ℂ[X] := X ^ 3 + C a * X + C b

lemma eval_cubic (a b x : ℂ) : (cubic a b).eval x = x ^ 3 + a * x + b := by
  simp [cubic]

/-- The denominator of the fraction of `u` at the value `e`. -/
def Du (e : ℂ) : ℂ[X] := (X - C e) ^ 2

/-- The numerator of the fraction of `u` at the value `e`, with `c = f(e)`. -/
def Nu (a b e c : ℂ) : ℂ[X] := cubic a b + C c - (X + C (2 * e)) * (X - C e) ^ 2

/-- The denominator of the fraction of `v` at the value `e`. -/
def Dv (e : ℂ) : ℂ[X] := (X - C e) ^ 3

/-- The numerator of the fraction of `v` at the value `e`, with `c = f(e)`. -/
def Nv (a b e c : ℂ) : ℂ[X] :=
  -(cubic a b + C (3 * c)) + (C 2 * X + C e) * (X - C e) ^ 2 - (X - C e) ^ 3

lemma eval_Du (e x : ℂ) : (Du e).eval x = (x - e) ^ 2 := by simp [Du]

lemma eval_Dv (e x : ℂ) : (Dv e).eval x = (x - e) ^ 3 := by simp [Dv]

lemma eval_Nu (a b e c x : ℂ) :
    (Nu a b e c).eval x = (cubic a b).eval x + c - (x + 2 * e) * (x - e) ^ 2 := by
  simp [Nu]

lemma eval_Nv (a b e c x : ℂ) :
    (Nv a b e c).eval x =
      -((cubic a b).eval x + 3 * c) + (2 * x + e) * (x - e) ^ 2 - (x - e) ^ 3 := by
  simp [Nv]

/-! ## D. The two functions of a map -/

variable {L₁ L₂ : PeriodPair} {lam : ℂ} {n : ℕ}

open Classical in
/-- The classes of the kernel other than zero. -/
def ker' (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) : Finset (Fin n × Fin n) :=
  (kerSet L₁ L₂ lam n).filter fun p ↦ rep L₁ n p ∉ L₁.lattice

lemma mem_ker' {p : Fin n × Fin n} :
    p ∈ ker' L₁ L₂ lam n ↔ p ∈ kerSet L₁ L₂ lam n ∧ rep L₁ n p ∉ L₁.lattice := by
  unfold ker'
  simp

/-- The value of `℘₁` at a class. -/
def eU (L₁ : PeriodPair) (n : ℕ) (p : Fin n × Fin n) : ℂ := ℘[L₁] (rep L₁ n p)

/-- The value of the cubic there. -/
def cU (L₁ : PeriodPair) (n : ℕ) (p : Fin n × Fin n) : ℂ :=
  (cubic (aL L₁) (bL L₁)).eval (eU L₁ n p)

/-- **The function `u` of a map.** -/
def uval (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  (lam ^ 2)⁻¹ * (x + ∑ p ∈ ker' L₁ L₂ lam n,
    (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval x / (Du (eU L₁ n p)).eval x)

/-- **The function `v` of a map.** -/
def vval (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) (x : ℂ) : ℂ :=
  (lam ^ 3)⁻¹ * (1 + ∑ p ∈ ker' L₁ L₂ lam n,
    (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval x / (Dv (eU L₁ n p)).eval x)

namespace IsMap

variable (H : IsMap L₁ L₂ lam n)
include H

/-- The sum over the kernel: the class of zero, and the others. -/
lemma sum_kerSet (g : Fin n × Fin n → ℂ) :
    ∑ p ∈ kerSet L₁ L₂ lam n, g p =
      g (⟨0, H.pos⟩, ⟨0, H.pos⟩) + ∑ p ∈ ker' L₁ L₂ lam n, g p := by
  classical
  have hr0 : rep L₁ n (⟨0, H.pos⟩, ⟨0, H.pos⟩) = 0 := rep_zero L₁ H.pos
  have hk0 : ((⟨0, H.pos⟩, ⟨0, H.pos⟩) : Fin n × Fin n) ∈ kerSet L₁ L₂ lam n := by
    rw [mem_kerSet, hr0, mul_zero]
    exact zero_mem _
  have he : (kerSet L₁ L₂ lam n).erase (⟨0, H.pos⟩, ⟨0, H.pos⟩) = ker' L₁ L₂ lam n := by
    ext p
    rw [Finset.mem_erase, mem_ker']
    constructor
    · rintro ⟨hne, hp⟩
      refine ⟨hp, fun hm ↦ hne ?_⟩
      apply rep_inj L₁ H.pos
      rw [hr0, sub_zero]
      exact hm
    · rintro ⟨hp, hnm⟩
      refine ⟨fun heq ↦ hnm ?_, hp⟩
      rw [heq, hr0]
      exact zero_mem _
  rw [← he]
  exact (Finset.add_sum_erase _ g hk0).symm

lemma notMem_lattice {z : ℂ} (hz : lam * z ∉ L₂.lattice) : z ∉ L₁.lattice :=
  fun hm ↦ hz (H.map z hm)

lemma add_rep_notMem {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ kerSet L₁ L₂ lam n) : z + rep L₁ n p ∉ L₁.lattice := by
  intro hm
  apply hz
  have h1 := sub_mem (H.map _ hm) ((mem_kerSet L₁ L₂).mp hp)
  have e : lam * (z + rep L₁ n p) - lam * rep L₁ n p = lam * z := by ring
  rwa [e] at h1

lemma neg_notMem {z : ℂ} (hz : lam * z ∉ L₂.lattice) : lam * -z ∉ L₂.lattice := by
  intro hm
  apply hz
  have h1 := neg_mem hm
  have e : -(lam * -z) = lam * z := by ring
  rwa [e] at h1

/-- Off `S`, `℘₁(z)` is not the value of `℘₁` at a class of the kernel other than zero. -/
lemma weierstrassP_ne_eU {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ ker' L₁ L₂ lam n) : ℘[L₁] z - eU L₁ n p ≠ 0 := by
  obtain ⟨hpk, hpn⟩ := mem_ker'.mp hp
  intro h
  rcases sub_or_add_mem_lattice_of_eq L₁ (H.notMem_lattice hz) hpn (sub_eq_zero.mp h) with hm | hm
  · exact H.sub_rep_notMem hz hpk hm
  · exact H.add_rep_notMem hz hpk hm

/-- The coordinates at a class: the two curve equations and the two chords. -/
lemma chords {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ ker' L₁ L₂ lam n) :
    (cubic (aL L₁) (bL L₁)).eval (℘[L₁] z) = (℘'[L₁] z / 2) ^ 2 ∧
    cU L₁ n p = (℘'[L₁] (rep L₁ n p) / 2) ^ 2 ∧
    ℘[L₁] (z + rep L₁ n p) = ((℘'[L₁] z / 2 - ℘'[L₁] (rep L₁ n p) / 2) /
      (℘[L₁] z - eU L₁ n p)) ^ 2 - ℘[L₁] z - eU L₁ n p ∧
    ℘'[L₁] (z + rep L₁ n p) / 2 = -(((℘'[L₁] z / 2 - ℘'[L₁] (rep L₁ n p) / 2) /
      (℘[L₁] z - eU L₁ n p)) * (((℘'[L₁] z / 2 - ℘'[L₁] (rep L₁ n p) / 2) /
        (℘[L₁] z - eU L₁ n p)) ^ 2 - ℘[L₁] z - eU L₁ n p - ℘[L₁] z) + ℘'[L₁] z / 2) ∧
    ℘[L₁] (z - rep L₁ n p) = ((℘'[L₁] z / 2 + ℘'[L₁] (rep L₁ n p) / 2) /
      (℘[L₁] z - eU L₁ n p)) ^ 2 - ℘[L₁] z - eU L₁ n p ∧
    ℘'[L₁] (z - rep L₁ n p) / 2 = -(((℘'[L₁] z / 2 + ℘'[L₁] (rep L₁ n p) / 2) /
      (℘[L₁] z - eU L₁ n p)) * (((℘'[L₁] z / 2 + ℘'[L₁] (rep L₁ n p) / 2) /
        (℘[L₁] z - eU L₁ n p)) ^ 2 - ℘[L₁] z - eU L₁ n p - ℘[L₁] z) + ℘'[L₁] z / 2) := by
  obtain ⟨hpk, hpn⟩ := mem_ker'.mp hp
  have hzl := H.notMem_lattice hz
  have hd := H.weierstrassP_ne_eU hz hp
  have hne : ℘[L₁] z ≠ ℘[L₁] (rep L₁ n p) := sub_ne_zero.mp hd
  have hnt : -rep L₁ n p ∉ L₁.lattice := fun hm ↦ hpn (by simpa using neg_mem hm)
  have hne' : ℘[L₁] z ≠ ℘[L₁] (-rep L₁ n p) := by rwa [L₁.weierstrassP_neg]
  have hsub : z + -rep L₁ n p ∉ L₁.lattice := by
    rw [← sub_eq_add_neg]
    exact H.sub_rep_notMem hz hpk
  obtain ⟨c1, c2⟩ := weierstrassP_add_of_ne L₁ hzl hpn (H.add_rep_notMem hz hpk) hne
  obtain ⟨c3, c4⟩ := weierstrassP_add_of_ne L₁ hzl hnt hsub hne'
  rw [L₁.weierstrassP_neg, L₁.derivWeierstrassP_neg, ← sub_eq_add_neg] at c3 c4
  have e5 : ℘'[L₁] z / 2 - -℘'[L₁] (rep L₁ n p) / 2 =
      ℘'[L₁] z / 2 + ℘'[L₁] (rep L₁ n p) / 2 := by ring
  rw [e5] at c3 c4
  refine ⟨?_, ?_, c1, c2, c3, c4⟩
  · rw [eval_cubic]
    exact ((equation_short _ _ _ _).mp (equation_pt L₁ hzl)).symm
  · unfold cU
    rw [eval_cubic]
    exact ((equation_short _ _ _ _).mp (equation_pt L₁ hpn)).symm

/-- The term of `u` at a class of the kernel. -/
lemma term_u {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ ker' L₁ L₂ lam n) :
    ℘[L₁] (z - rep L₁ n p) + ℘[L₁] (z + rep L₁ n p) - 2 * ℘[L₁] (rep L₁ n p) =
      2 * ((Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
        (Du (eU L₁ n p)).eval (℘[L₁] z)) := by
  obtain ⟨h1, h2, c1, _, c3, _⟩ := H.chords hz hp
  have hd := H.weierstrassP_ne_eU hz hp
  rw [eval_Nu, eval_Du, h1, h2, c1, c3]
  exact uTerm_identity hd

/-- The term of `v` at a class of the kernel. -/
lemma term_v {z : ℂ} (hz : lam * z ∉ L₂.lattice) {p : Fin n × Fin n}
    (hp : p ∈ ker' L₁ L₂ lam n) :
    ℘'[L₁] (z - rep L₁ n p) + ℘'[L₁] (z + rep L₁ n p) =
      4 * (℘'[L₁] z / 2) * ((Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
        (Dv (eU L₁ n p)).eval (℘[L₁] z)) := by
  obtain ⟨h1, h2, _, c2, _, c4⟩ := H.chords hz hp
  have hd := H.weierstrassP_ne_eU hz hp
  have h3 := vTerm_identity (y := ℘'[L₁] z / 2) (yt := ℘'[L₁] (rep L₁ n p) / 2) hd
  rw [eval_Nv, eval_Dv, h1, h2]
  linear_combination 2 * c2 + 2 * c4 + 2 * h3

/-- **WI4, the abscissa.** `℘₂(lam z) = uval (℘₁ z)`. -/
theorem weierstrassP_mul_eq_uval {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    ℘[L₂] (lam * z) = uval L₁ L₂ lam n (℘[L₁] z) := by
  have h1 := H.weierstrassP_mul hz
  have h2 := H.weierstrassP_mul (H.neg_notMem hz)
  rw [mul_neg, L₂.weierstrassP_neg] at h2
  have hs : isoSum L₁ L₂ lam n z + isoSum L₁ L₂ lam n (-z) =
      2 * ℘[L₁] z + 2 * ∑ p ∈ ker' L₁ L₂ lam n,
        (Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
          (Du (eU L₁ n p)).eval (℘[L₁] z) := by
    unfold isoSum
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ p ∈ kerSet L₁ L₂ lam n,
        (℘[L₁] (z - rep L₁ n p) - ℘[L₁] (rep L₁ n p)) +
          (℘[L₁] (-z - rep L₁ n p) - ℘[L₁] (rep L₁ n p)) =
        ℘[L₁] (z - rep L₁ n p) + ℘[L₁] (z + rep L₁ n p) - 2 * ℘[L₁] (rep L₁ n p) := by
      intro p _
      have e : -z - rep L₁ n p = -(z + rep L₁ n p) := by ring
      rw [e, L₁.weierstrassP_neg]
      ring
    rw [Finset.sum_congr rfl hterm, H.sum_kerSet, rep_zero L₁ H.pos, sub_zero, add_zero,
      L₁.weierstrassP_zero, Finset.sum_congr rfl fun p hp ↦ H.term_u hz hp, ← Finset.mul_sum]
    ring
  unfold uval
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * (lam ^ 2)⁻¹ * hs

/-- **WI4, the ordinate.** `℘₂′(lam z)/2 = (℘₁′(z)/2) · vval (℘₁ z)`. -/
theorem derivWeierstrassP_mul_eq_vval {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    ℘'[L₂] (lam * z) / 2 = ℘'[L₁] z / 2 * vval L₁ L₂ lam n (℘[L₁] z) := by
  have g1 := H.derivWeierstrassP_mul hz
  have g2 := H.derivWeierstrassP_mul (H.neg_notMem hz)
  rw [mul_neg, L₂.derivWeierstrassP_neg] at g2
  have hs : (∑ p ∈ kerSet L₁ L₂ lam n, ℘'[L₁] (z - rep L₁ n p)) -
      (∑ p ∈ kerSet L₁ L₂ lam n, ℘'[L₁] (-z - rep L₁ n p)) =
      2 * ℘'[L₁] z + 4 * (℘'[L₁] z / 2) * ∑ p ∈ ker' L₁ L₂ lam n,
        (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
          (Dv (eU L₁ n p)).eval (℘[L₁] z) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ kerSet L₁ L₂ lam n,
        ℘'[L₁] (z - rep L₁ n p) - ℘'[L₁] (-z - rep L₁ n p) =
          ℘'[L₁] (z - rep L₁ n p) + ℘'[L₁] (z + rep L₁ n p) := by
      intro p _
      have e : -z - rep L₁ n p = -(z + rep L₁ n p) := by ring
      rw [e, L₁.derivWeierstrassP_neg]
      ring
    rw [Finset.sum_congr rfl hterm, H.sum_kerSet, rep_zero L₁ H.pos, sub_zero, add_zero,
      Finset.sum_congr rfl fun p hp ↦ H.term_v hz hp, ← Finset.mul_sum]
    ring
  have key : ℘'[L₂] (lam * z) * lam = (lam ^ 2)⁻¹ * (℘'[L₁] z * (1 + ∑ p ∈ ker' L₁ L₂ lam n,
      (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
        (Dv (eU L₁ n p)).eval (℘[L₁] z))) := by
    linear_combination (1 / 2 : ℂ) * g1 - (1 / 2 : ℂ) * g2 + (1 / 2 : ℂ) * (lam ^ 2)⁻¹ * hs
  have hl := H.ne
  have hP : ℘'[L₂] (lam * z) = (lam ^ 2)⁻¹ * (℘'[L₁] z * (1 + ∑ p ∈ ker' L₁ L₂ lam n,
      (Nv (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)).eval (℘[L₁] z) /
        (Dv (eU L₁ n p)).eval (℘[L₁] z))) / lam := by
    rw [eq_div_iff hl]
    exact key
  unfold vval
  rw [hP]
  field_simp

end IsMap

end

end Aperanton.WeierstrassIsogeny
