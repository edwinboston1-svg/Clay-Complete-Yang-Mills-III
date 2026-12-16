/-
  Aperanton/WeierstrassIsogenyDegree.lean -- THE KERNEL OF A MAP OF LATTICES, A MAP IS DETERMINED BY
  ITS POINT, AND THE DEGREE OF THE POINT IS THE NUMBER OF THE CLASSES OF THE KERNEL; THE INDEX; THE
  DEGREE `p` OF A MULTIPLICATION WITH `ω² − tω + p = 0`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 41 (staked alone at `3bbb0161bd`), items WK, WJ, WD, WX, WC.

  What is proved (`H : IsMap L₁ L₂ lam n`).
   WK  `IsMap.valueAt_point_eq_zero_iff`: for `2z ∉ Λ₁` the value of the point of the map at the
       point of `z` is zero iff `lam z ∈ Λ₂`.
   WJ  `IsMap.point_injective`: two maps with the same point are equal.
   WD  `IsMap.natDegree_uR`: `max (natDegree u.num) (natDegree u.denom) = card kerSet`;
       `IsMap.pointT`, `IsMap.uDeg_pointT`: the point as a point of `TwistDegree.twist`, and its
       `uDeg` is `card kerSet`.
   WX  `card_kerSet_eq_index`: for `ωΛ ⊂ Λ`, `card (kerSet L L ω n)` is the index of `ωΛ` in `Λ`
       of `SingularLatticeIndex`.
   WC  `isMap_of_quadratic`, `uDeg_pointT_of_quadratic`: for `ω² − tω + p = 0`, `0 < p`,
       `t² < 4p`, `ωΛ ⊂ Λ`: `ω` is a map with `n = p` and the degree of its point is `p`.

  The route of WD (the page's 41): a count of a generic fibre.  For `w` off a countable set and
  `c = ℘₂(w)`, the polynomial `num − c·denom` of `u` has the degree of `u`, its roots are exactly
  the `℘₁(w/lam + t)` over the classes `t` of the kernel (a root is a value of `℘₁` because `℘₁`
  is onto), they are distinct, and each is simple (differentiate `Q(℘₁(z)) = denom(℘₁(z))(℘₂(lam z)
  − c)`); over `ℂ` the degree is the number of roots.  Classical: `W = 0`; the claim is the build.
  NOT proved here: the composition of two maps as a composition of points.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassUniformization
public import Aperanton.SingularLatticeIndex
public import Aperanton.L2GoodReduction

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

open Aperanton.WeierstrassAddition Aperanton.ReductionOfPoints Aperanton.EvaluationValuation
  Aperanton.WeierstrassUniformization Aperanton.SingularLatticeIndex

noncomputable section

/-! ## Fractions in lowest terms; two lemmas on polynomials -/

section General

variable {K : Type*} [Field K]

/-- The numerator of a fraction is the fraction times its denominator. -/
lemma num_eq_mul_denom (R : RatFunc K) : emb R.num = R * emb R.denom :=
  (div_eq_iff ((map_ne_zero_iff _ emb_injective).mpr R.denom_ne_zero)).mp
    (RatFunc.num_div_denom R)

/-- Where a fraction is regular, its denominator in lowest terms does not vanish. -/
lemma denom_eval_ne_zero_of_mem (R : RatFunc K) {x : K} (h : R ∈ evalSubring x) :
    R.denom.eval x ≠ 0 := by
  obtain ⟨g, d, hd, e⟩ := (mem_evalSubring x).mp h
  intro h0
  have key : emb (R.num * d) = emb (g * R.denom) := by
    rw [map_mul, map_mul, num_eq_mul_denom R, ← e]
    ring
  have key' := congrArg (Polynomial.eval x) (emb_injective key)
  rw [eval_mul, eval_mul, h0, mul_zero] at key'
  have hn : R.num.eval x = 0 := (mul_eq_zero.mp key').resolve_right hd
  obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom R
  have h1 := congrArg (Polynomial.eval x) hab
  rw [eval_add, eval_mul, eval_mul, hn, h0, mul_zero, mul_zero, add_zero, eval_one] at h1
  exact zero_ne_one h1

/-- The value of a fraction where it is regular: numerator over denominator. -/
lemma evalG_eq_num_div_denom (R : RatFunc K) {x : K} (r : evalSubring x)
    (hr : (r : RatFunc K) = R) : evalG x r = R.num.eval x / R.denom.eval x := by
  have h : R ∈ evalSubring x := hr ▸ r.2
  refine evalG_apply x r (denom_eval_ne_zero_of_mem R h) ?_
  rw [hr]
  exact (num_eq_mul_denom R).symm

/-- The degree of `A − cB` off two values of `c`. -/
lemma natDegree_sub_C_mul {A B : K[X]} (hB : B ≠ 0) {c : K} (hc0 : c ≠ 0)
    (hc1 : c * B.leadingCoeff ≠ A.leadingCoeff) :
    A - C c * B ≠ 0 ∧ (A - C c * B).natDegree = max A.natDegree B.natDegree := by
  have hcB : (C c * B).natDegree = B.natDegree := natDegree_C_mul hc0
  rcases lt_trichotomy A.natDegree B.natDegree with h | h | h
  · have hd : (A - C c * B).natDegree = B.natDegree := by
      rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [hcB]; exact h), hcB]
    refine ⟨?_, by rw [hd, max_eq_right h.le]⟩
    intro h0
    rw [h0, natDegree_zero] at hd
    omega
  · have hcoef : (A - C c * B).coeff B.natDegree ≠ 0 := by
      rw [coeff_sub, coeff_C_mul]
      have e1 : A.coeff B.natDegree = A.leadingCoeff := by
        rw [← h]
        rfl
      have e2 : B.coeff B.natDegree = B.leadingCoeff := rfl
      rw [e1, e2]
      exact sub_ne_zero.mpr (Ne.symm hc1)
    refine ⟨fun h0 ↦ hcoef (by rw [h0, coeff_zero]), ?_⟩
    apply le_antisymm
    · have h1 := natDegree_sub_le A (C c * B)
      rwa [hcB] at h1
    · rw [h, max_self]
      exact le_natDegree_of_ne_zero hcoef
  · have hd : (A - C c * B).natDegree = A.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [hcB]; exact h)
    refine ⟨?_, by rw [hd, max_eq_left h.le]⟩
    intro h0
    rw [h0, natDegree_zero] at hd
    omega

end General

/-- Over `ℂ` a polynomial that is not zero, whose roots are the points of a finite set, each a
simple root, has for degree the number of the points. -/
lemma natDegree_eq_card_of_simple_roots {Q : ℂ[X]} (hQ : Q ≠ 0) {s : Finset ℂ}
    (hroots : ∀ x, Q.IsRoot x ↔ x ∈ s) (hsimple : ∀ x ∈ s, Q.derivative.eval x ≠ 0) :
    Q.natDegree = s.card := by
  classical
  have hmult : ∀ x ∈ s, Q.rootMultiplicity x = 1 := by
    intro x hx
    have h1 : 0 < Q.rootMultiplicity x := (rootMultiplicity_pos hQ).mpr ((hroots x).mpr hx)
    have h2 : ¬ 1 < Q.rootMultiplicity x :=
      fun h ↦ hsimple x hx ((one_lt_rootMultiplicity_iff_isRoot hQ).mp h).2
    omega
  have hroots' : Q.roots = s.val := by
    ext a
    rw [count_roots]
    by_cases ha : a ∈ s
    · rw [hmult a ha, Multiset.count_eq_one_of_mem s.nodup ha]
    · rw [rootMultiplicity_eq_zero (fun h ↦ ha ((hroots a).mp h)),
        Multiset.count_eq_zero_of_notMem ha]
  rw [← IsAlgClosed.card_roots_eq_natDegree, hroots']
  rfl

/-- A countable set of complex numbers is not everything. -/
lemma exists_notMem_of_countable {B : Set ℂ} (hB : B.Countable) : ∃ w : ℂ, w ∉ B := by
  by_contra hall
  apply not_countable_complex
  refine hB.mono fun w _ ↦ ?_
  by_contra hw
  exact hall ⟨w, hw⟩

/-- The fibres of `℘` off the lattice are countable. -/
lemma countable_fibre (L : PeriodPair) (c : ℂ) :
    {w : ℂ | w ∉ L.lattice ∧ ℘[L] w = c}.Countable := by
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

/-- `℘₂(lam z)` has a pole at a point `z₀` with `lam z₀ ∈ Λ₂`. -/
lemma tendsto_weierstrassP_mul_cobounded (L₂ : PeriodPair) {lam : ℂ} (hlam : lam ≠ 0) {z₀ : ℂ}
    (hk : lam * z₀ ∈ L₂.lattice) :
    Tendsto (fun z ↦ ℘[L₂] (lam * z)) (𝓝[≠] z₀) (Bornology.cobounded ℂ) := by
  have ho : meromorphicOrderAt ℘[L₂] (lam * z₀) < 0 := by
    rw [L₂.order_weierstrassP (lam * z₀) hk]
    decide
  have hp := tendsto_cobounded_of_meromorphicOrderAt_neg ho
  have hm : Tendsto (fun z : ℂ ↦ lam * z) (𝓝[≠] z₀) (𝓝[≠] (lam * z₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.mul continuous_id).tendsto z₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun h ↦ hu (mul_left_cancel₀ hlam h)
  exact hp.comp hm

variable {L₁ L₂ : PeriodPair} {lam : ℂ} {n : ℕ}

/-- The fraction `u` is regular, with its value, at an abscissa that is not the value of `℘₁` at
a class of the kernel other than zero. -/
lemma exists_uR {x₀ : ℂ} (hx : ∀ p ∈ ker' L₁ L₂ lam n, x₀ - eU L₁ n p ≠ 0) :
    ∃ r : evalSubring x₀, (r : RatFunc ℂ) = uR L₁ L₂ lam n ∧
      evalG x₀ r = uval L₁ L₂ lam n x₀ := by
  obtain ⟨ru, hru, hvu⟩ := exists_sum_div (ker' L₁ L₂ lam n)
    (fun p ↦ Nu (aL L₁) (bL L₁) (eU L₁ n p) (cU L₁ n p)) (fun p ↦ Du (eU L₁ n p)) x₀
    (fun p hp ↦ by
      show (Du (eU L₁ n p)).eval x₀ ≠ 0
      rw [eval_Du]
      exact pow_ne_zero 2 (hx p hp))
  refine ⟨polyE x₀ (C (lam ^ 2)⁻¹) * (polyE x₀ X + ru), ?_, ?_⟩
  · unfold uR
    rw [← hru]
    rfl
  · rw [map_mul, map_add, evalG_polyE, evalG_polyE, hvu, eval_C, eval_X]
    rfl

/-- The polynomial of the fibre of `u` over `c`: numerator minus `c` times denominator. -/
def fibrePoly (L₁ L₂ : PeriodPair) (lam : ℂ) (n : ℕ) (c : ℂ) : ℂ[X] :=
  (uR L₁ L₂ lam n).num - C c * (uR L₁ L₂ lam n).denom

lemma eval_fibrePoly (c x : ℂ) :
    (fibrePoly L₁ L₂ lam n c).eval x =
      (uR L₁ L₂ lam n).num.eval x - c * (uR L₁ L₂ lam n).denom.eval x := by
  unfold fibrePoly
  rw [eval_sub, eval_mul, eval_C]

namespace IsMap

variable (H : IsMap L₁ L₂ lam n)
include H

/-- **WK, the kernel.** The value of the point of a map at the point of `z` is zero exactly when
`lam z` is in the second lattice. -/
theorem valueAt_point_eq_zero_iff {z : ℂ} (hz : 2 * z ∉ L₁.lattice) :
    valueAt L₁ L₂ hz H.point = 0 ↔ lam * z ∈ L₂.lattice := by
  rw [H.valueAt_point hz, ptL_eq_zero_iff]

/-- **WJ, a map is determined by its point.** -/
theorem point_injective {mu : ℂ} {m : ℕ} (H' : IsMap L₁ L₂ mu m) (h : H.point = H'.point) :
    lam = mu := by
  by_contra hne
  have hB : ({z : ℂ | 2 * z + 0 ∈ L₁.lattice} ∪
      {z : ℂ | (lam - mu) * z + 0 ∈ L₂.lattice}).Countable :=
    (countable_affine L₁ 2 0 two_ne_zero).union
      (countable_affine L₂ (lam - mu) 0 (sub_ne_zero.mpr hne))
  obtain ⟨z, hz⟩ := exists_notMem_of_countable hB
  have hz2 : 2 * z ∉ L₁.lattice := fun hm ↦ hz (Or.inl (by
    show 2 * z + 0 ∈ L₁.lattice
    rwa [add_zero]))
  have hv : ptL L₂ (lam * z) = ptL L₂ (mu * z) := by
    rw [← H.valueAt_point hz2, ← H'.valueAt_point hz2, h]
  have hm := (ptL_eq_iff L₂).mp hv
  apply hz
  right
  show (lam - mu) * z + 0 ∈ L₂.lattice
  rw [add_zero, sub_mul]
  exact hm

/-- Where `lam z ∉ Λ₂` the denominator of `u` does not vanish at `℘₁(z)`, and its numerator
there is the denominator times `℘₂(lam z)`. -/
lemma num_eval {z : ℂ} (hz : lam * z ∉ L₂.lattice) :
    (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) ≠ 0 ∧
      (uR L₁ L₂ lam n).num.eval (℘[L₁] z) =
        (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) * ℘[L₂] (lam * z) := by
  obtain ⟨r, hr, hv⟩ := exists_uR (x₀ := ℘[L₁] z) fun p hp ↦ H.weierstrassP_ne_eU hz hp
  have hmem : uR L₁ L₂ lam n ∈ evalSubring (℘[L₁] z) := hr ▸ r.2
  have hd := denom_eval_ne_zero_of_mem _ hmem
  have hval := evalG_eq_num_div_denom (uR L₁ L₂ lam n) r hr
  rw [hv, ← H.weierstrassP_mul_eq_uval hz] at hval
  refine ⟨hd, ?_⟩
  rw [hval]
  field_simp

/-- At a point of the kernel off the first lattice the fraction `u` is not regular (the
half-periods included): `℘₂(lam z)` has a pole there. -/
theorem uR_notMem {z₀ : ℂ} (hz₀ : z₀ ∉ L₁.lattice) (hk : lam * z₀ ∈ L₂.lattice) :
    uR L₁ L₂ lam n ∉ evalSubring (℘[L₁] z₀) := by
  intro hmem
  have hd := denom_eval_ne_zero_of_mem _ hmem
  have hcont : ContinuousAt ℘[L₁] z₀ := (hasDerivAt_weierstrassP L₁ hz₀).continuousAt
  have hcd : ContinuousAt (fun z ↦ (uR L₁ L₂ lam n).denom.eval (℘[L₁] z)) z₀ :=
    ((uR L₁ L₂ lam n).denom.continuousAt (a := ℘[L₁] z₀)).comp hcont
  have hcn : ContinuousAt (fun z ↦ (uR L₁ L₂ lam n).num.eval (℘[L₁] z)) z₀ :=
    ((uR L₁ L₂ lam n).num.continuousAt (a := ℘[L₁] z₀)).comp hcont
  have key : ∀ᶠ z in 𝓝[≠] z₀, (uR L₁ L₂ lam n).num.eval (℘[L₁] z) /
      (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) = ℘[L₂] (lam * z) := by
    filter_upwards [eventually_ne_mul_notMem L₂ H.ne z₀] with z h1
    obtain ⟨h2, h3⟩ := H.num_eval h1
    rw [h3]
    field_simp
  have hlim := ((hcn.tendsto.div hcd.tendsto hd).mono_left nhdsWithin_le_nhds).congr' key
  exact hlim.not_tendsto (Metric.disjoint_nhds_cobounded _)
    (tendsto_weierstrassP_mul_cobounded L₂ H.ne hk)

/-- The points of the fibre: `lam (w/lam + t) = w + lam t`. -/
lemma mul_fibre (w : ℂ) (p : Fin n × Fin n) :
    lam * (w / lam + rep L₁ n p) = w + lam * rep L₁ n p := by
  have hl := H.ne
  field_simp

/-- A generic point for the count of a fibre. -/
lemma exists_generic (c₁ : ℂ) :
    ∃ w : ℂ, 2 * w ∉ L₂.lattice ∧
      (∀ p q : Fin n × Fin n, 2 / lam * w + (rep L₁ n p + rep L₁ n q) ∉ L₁.lattice) ∧
      ℘[L₂] w ≠ 0 ∧ ℘[L₂] w ≠ c₁ := by
  have hα : (2 : ℂ) / lam ≠ 0 := div_ne_zero two_ne_zero H.ne
  have hB : ((({w : ℂ | 2 * w + 0 ∈ L₂.lattice} ∪
      ⋃ p : Fin n × Fin n, ⋃ q : Fin n × Fin n,
        {w : ℂ | 2 / lam * w + (rep L₁ n p + rep L₁ n q) ∈ L₁.lattice}) ∪
      {w : ℂ | w ∉ L₂.lattice ∧ ℘[L₂] w = 0}) ∪
      {w : ℂ | w ∉ L₂.lattice ∧ ℘[L₂] w = c₁}).Countable :=
    (((countable_affine L₂ 2 0 two_ne_zero).union
      (Set.countable_iUnion fun p ↦ Set.countable_iUnion fun q ↦
        countable_affine L₁ (2 / lam) (rep L₁ n p + rep L₁ n q) hα)).union
      (countable_fibre L₂ 0)).union (countable_fibre L₂ c₁)
  obtain ⟨w, hw⟩ := exists_notMem_of_countable hB
  have h1 : 2 * w ∉ L₂.lattice := fun h ↦ hw (Or.inl (Or.inl (Or.inl (by
    show 2 * w + 0 ∈ L₂.lattice
    rwa [add_zero]))))
  have hwl : w ∉ L₂.lattice := notMem_of_two_mul L₂ h1
  refine ⟨w, h1, ?_, ?_, ?_⟩
  · intro p q h
    exact hw (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, h⟩⟩))))
  · intro h
    exact hw (Or.inl (Or.inr ⟨hwl, h⟩))
  · intro h
    exact hw (Or.inr ⟨hwl, h⟩)

/-- **WD, the degree of the fraction `u` of a map** is the number of the classes of its kernel. -/
theorem natDegree_uR :
    max (uR L₁ L₂ lam n).num.natDegree (uR L₁ L₂ lam n).denom.natDegree =
      (kerSet L₁ L₂ lam n).card := by
  classical
  obtain ⟨w, hw2, hgen, hc0, hc1⟩ := H.exists_generic (uR L₁ L₂ lam n).num.leadingCoeff
  have hwl : w ∉ L₂.lattice := notMem_of_two_mul L₂ hw2
  have hlc : ℘[L₂] w * (uR L₁ L₂ lam n).denom.leadingCoeff ≠
      (uR L₁ L₂ lam n).num.leadingCoeff := by
    rw [(RatFunc.monic_denom _).leadingCoeff, mul_one]
    exact hc1
  obtain ⟨hQ0, hQdeg⟩ :=
    natDegree_sub_C_mul (RatFunc.denom_ne_zero (uR L₁ L₂ lam n)) hc0 hlc
  have hQ0' : fibrePoly L₁ L₂ lam n (℘[L₂] w) ≠ 0 := hQ0
  have hQdeg' : (fibrePoly L₁ L₂ lam n (℘[L₂] w)).natDegree =
      max (uR L₁ L₂ lam n).num.natDegree (uR L₁ L₂ lam n).denom.natDegree := hQdeg
  rw [← hQdeg']
  have hz : ∀ p ∈ kerSet L₁ L₂ lam n, lam * (w / lam + rep L₁ n p) ∉ L₂.lattice := by
    intro p hp hm
    apply hwl
    rw [H.mul_fibre] at hm
    have h2 := sub_mem hm ((mem_kerSet L₁ L₂).mp hp)
    rwa [add_sub_cancel_right] at h2
  have hval : ∀ p ∈ kerSet L₁ L₂ lam n,
      ℘[L₂] (lam * (w / lam + rep L₁ n p)) = ℘[L₂] w := by
    intro p hp
    rw [H.mul_fibre]
    exact L₂.weierstrassP_add_coe w ⟨_, (mem_kerSet L₁ L₂).mp hp⟩
  have hder : ∀ p ∈ kerSet L₁ L₂ lam n,
      ℘'[L₂] (lam * (w / lam + rep L₁ n p)) = ℘'[L₂] w := by
    intro p hp
    rw [H.mul_fibre]
    exact L₂.derivWeierstrassP_add_coe w ⟨_, (mem_kerSet L₁ L₂).mp hp⟩
  -- a point `z'` with `lam z' − w ∈ Λ₂` has the abscissa of a point of the fibre
  have hcls : ∀ z' : ℂ, lam * z' - w ∈ L₂.lattice →
      ∃ p ∈ kerSet L₁ L₂ lam n, ℘[L₁] z' = ℘[L₁] (w / lam + rep L₁ n p) := by
    intro z' hz'
    have hs : lam * (z' - w / lam) ∈ L₂.lattice := by
      have e : lam * (z' - w / lam) = lam * z' - w := by
        have hl := H.ne
        field_simp
      rwa [e]
    obtain ⟨p, hp⟩ := exists_rep L₁ H.pos (H.dual _ hs)
    have hpk : p ∈ kerSet L₁ L₂ lam n := by
      rw [mem_kerSet]
      have h3 := sub_mem hs (H.map _ hp)
      have e : lam * (z' - w / lam) - lam * (z' - w / lam - rep L₁ n p) =
          lam * rep L₁ n p := by ring
      rwa [e] at h3
    refine ⟨p, hpk, ?_⟩
    have hper : ℘[L₁] (w / lam + rep L₁ n p + (z' - w / lam - rep L₁ n p)) =
        ℘[L₁] (w / lam + rep L₁ n p) := L₁.weierstrassP_add_coe _ ⟨_, hp⟩
    have e2 : w / lam + rep L₁ n p + (z' - w / lam - rep L₁ n p) = z' := by ring
    rwa [e2] at hper
  have hroots : ∀ x : ℂ, (fibrePoly L₁ L₂ lam n (℘[L₂] w)).IsRoot x ↔
      x ∈ (kerSet L₁ L₂ lam n).image fun p ↦ ℘[L₁] (w / lam + rep L₁ n p) := by
    intro x
    constructor
    · intro hx
      have hx' : (uR L₁ L₂ lam n).num.eval x = ℘[L₂] w * (uR L₁ L₂ lam n).denom.eval x := by
        have h := hx
        rw [IsRoot.def, eval_fibrePoly] at h
        exact sub_eq_zero.mp h
      have hden : (uR L₁ L₂ lam n).denom.eval x ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hx'
        obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom (uR L₁ L₂ lam n)
        have h1 := congrArg (Polynomial.eval x) hab
        rw [eval_add, eval_mul, eval_mul, hx', h0, mul_zero, mul_zero, add_zero, eval_one] at h1
        exact zero_ne_one h1
      obtain ⟨z, hzl, rfl⟩ := exists_weierstrassP_eq L₁ x
      have hmem := mem_evalSubring_of_denom (uR L₁ L₂ lam n) hden
      have hlz : lam * z ∉ L₂.lattice := fun hk ↦ H.uR_notMem hzl hk hmem
      obtain ⟨_, h3⟩ := H.num_eval hlz
      have hPw : ℘[L₂] (lam * z) = ℘[L₂] w := by
        have h4 : (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) * ℘[L₂] (lam * z) =
            (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) * ℘[L₂] w := by
          rw [← h3, hx', mul_comm]
        exact mul_left_cancel₀ hden h4
      rcases sub_or_add_mem_lattice_of_eq L₂ hlz hwl hPw with h5 | h5
      · obtain ⟨p, hp, he⟩ := hcls z h5
        exact Finset.mem_image.mpr ⟨p, hp, he.symm⟩
      · have h6 : lam * (-z) - w ∈ L₂.lattice := by
          have h7 := neg_mem h5
          have e : -(lam * z + w) = lam * (-z) - w := by ring
          rwa [e] at h7
        obtain ⟨p, hp, he⟩ := hcls (-z) h6
        rw [L₁.weierstrassP_neg] at he
        exact Finset.mem_image.mpr ⟨p, hp, he.symm⟩
    · intro hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [IsRoot.def, eval_fibrePoly, (H.num_eval (hz p hp)).2, hval p hp]
      ring
  have hsimple : ∀ x ∈ (kerSet L₁ L₂ lam n).image fun p ↦ ℘[L₁] (w / lam + rep L₁ n p),
      (fibrePoly L₁ L₂ lam n (℘[L₂] w)).derivative.eval x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hzp := hz p hp
    have hzl := H.notMem_lattice hzp
    have hP1 := hasDerivAt_weierstrassP L₁ hzl
    have hQ : HasDerivAt (fun z ↦ (fibrePoly L₁ L₂ lam n (℘[L₂] w)).eval (℘[L₁] z))
        ((fibrePoly L₁ L₂ lam n (℘[L₂] w)).derivative.eval (℘[L₁] (w / lam + rep L₁ n p)) *
          ℘'[L₁] (w / lam + rep L₁ n p)) (w / lam + rep L₁ n p) :=
      (Polynomial.hasDerivAt _ _).comp _ hP1
    have hD : HasDerivAt (fun z ↦ (uR L₁ L₂ lam n).denom.eval (℘[L₁] z))
        ((uR L₁ L₂ lam n).denom.derivative.eval (℘[L₁] (w / lam + rep L₁ n p)) *
          ℘'[L₁] (w / lam + rep L₁ n p)) (w / lam + rep L₁ n p) :=
      (Polynomial.hasDerivAt _ _).comp _ hP1
    have hm : HasDerivAt (fun z : ℂ ↦ lam * z) lam (w / lam + rep L₁ n p) := by
      simpa using (hasDerivAt_id (w / lam + rep L₁ n p)).const_mul lam
    have hP2 : HasDerivAt (fun z ↦ ℘[L₂] (lam * z))
        (℘'[L₂] (lam * (w / lam + rep L₁ n p)) * lam) (w / lam + rep L₁ n p) :=
      (hasDerivAt_weierstrassP L₂ hzp).comp _ hm
    have hprod := hD.mul (hP2.sub_const (℘[L₂] w))
    have hopen : IsOpen {z : ℂ | lam * z ∉ L₂.lattice} :=
      L₂.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have hEq : (fun z ↦ (fibrePoly L₁ L₂ lam n (℘[L₂] w)).eval (℘[L₁] z)) =ᶠ[𝓝 (w / lam + rep L₁ n p)]
        fun z ↦ (uR L₁ L₂ lam n).denom.eval (℘[L₁] z) * (℘[L₂] (lam * z) - ℘[L₂] w) := by
      filter_upwards [hopen.mem_nhds hzp] with z hz'
      rw [eval_fibrePoly, (H.num_eval hz').2]
      ring
    have h := hQ.unique (hprod.congr_of_eventuallyEq hEq)
    rw [hval p hp, sub_self, mul_zero, zero_add] at h
    intro h0
    rw [h0, zero_mul] at h
    have hd := (H.num_eval hzp).1
    have hw' : ℘'[L₂] (lam * (w / lam + rep L₁ n p)) ≠ 0 := by
      rw [hder p hp]
      intro h8
      exact half_deriv_ne_zero L₂ hw2 (by rw [h8, zero_div])
    exact mul_ne_zero hd (mul_ne_zero hw' H.ne) h.symm
  rw [natDegree_eq_card_of_simple_roots hQ0' hroots hsimple]
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  have hpk : p ∈ kerSet L₁ L₂ lam n := hp
  have hqk : q ∈ kerSet L₁ L₂ lam n := hq
  have hzp := H.notMem_lattice (hz p hpk)
  have hzq := H.notMem_lattice (hz q hqk)
  rcases sub_or_add_mem_lattice_of_eq L₁ hzp hzq hpq with h9 | h9
  · apply rep_inj L₁ H.pos
    have e : w / lam + rep L₁ n p - (w / lam + rep L₁ n q) = rep L₁ n p - rep L₁ n q := by
      ring
    rwa [e] at h9
  · exfalso
    apply hgen p q
    have e : w / lam + rep L₁ n p + (w / lam + rep L₁ n q) =
        2 / lam * w + (rep L₁ n p + rep L₁ n q) := by ring
    rwa [e] at h9

/-- **The point of a map, as a point of the twist of `TwistDegree`**: the same two coordinates. -/
def pointT : (Aperanton.TwistDegree.twist (aL L₂) (bL L₂) (cubicL L₁)).Point :=
  WeierstrassCurve.Affine.Point.some (xP L₁ L₂ lam n) (yP L₁ L₂ lam n)
    (twistL_eq_twist L₁ L₂ ▸ H.nonsingular_point)

/-- **WD, the degree of the point of a map** is the number of the classes of its kernel. -/
theorem uDeg_pointT :
    Aperanton.TwistDegree.uDeg (aL L₂) (bL L₂) (cubicL L₁) H.pointT =
      (kerSet L₁ L₂ lam n).card := by
  have hf : cubicL L₁ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_cubicL_ne_zero L₁
    intro h
    rw [h, eval_zero] at hx₀
    exact hx₀ rfl
  have e : xP L₁ L₂ lam n / emb (cubicL L₁) = uR L₁ L₂ lam n := by
    unfold xP
    exact mul_div_cancel_right₀ _ ((map_ne_zero_iff _ emb_injective).mpr hf)
  rw [← H.natDegree_uR, ← e]
  rfl

end IsMap

/-! ## WX. The number of the classes of the kernel of a multiplication is the index -/

/-- The class of `ω t` in `Λ/ωΛ`, for a class `t` of the kernel. -/
def kerToQuot (L : PeriodPair) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) (n : ℕ)
    (p : {p // p ∈ kerSet L L ω n}) :
    L.lattice ⧸ (LinearMap.range (mulLin L hω)).toAddSubgroup :=
  QuotientAddGroup.mk ⟨ω * rep L n p.1, (mem_kerSet L L).mp p.2⟩

/-- **WX.** For `ωΛ ⊂ Λ` the number of the classes of the kernel of `ω` is the index of `ωΛ` in
`Λ`. -/
theorem card_kerSet_eq_index (L : PeriodPair) {ω : ℂ}
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {n : ℕ} (H : IsMap L L ω n) :
    (kerSet L L ω n).card = (LinearMap.range (mulLin L hω)).toAddSubgroup.index := by
  classical
  have hmemS : ∀ l : L.lattice, l ∈ (LinearMap.range (mulLin L hω)).toAddSubgroup ↔
      ∃ l' : L.lattice, ω * (l' : ℂ) = (l : ℂ) := by
    intro l
    rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    constructor
    · rintro ⟨l', rfl⟩
      exact ⟨l', rfl⟩
    · rintro ⟨l', h⟩
      exact ⟨l', Subtype.ext h⟩
  have hinj : Function.Injective (kerToQuot L hω n) := by
    intro p q hpq
    unfold kerToQuot at hpq
    have h1 := QuotientAddGroup.eq.mp hpq
    obtain ⟨l', hl'⟩ := (hmemS _).mp h1
    have e : (l' : ℂ) = rep L n q.1 - rep L n p.1 := by
      apply mul_left_cancel₀ H.ne
      rw [hl']
      show -(ω * rep L n p.1) + ω * rep L n q.1 = _
      ring
    apply Subtype.ext
    refine (rep_inj L H.pos ?_).symm
    rw [← e]
    exact l'.2
  have hsurj : Function.Surjective (kerToQuot L hω n) := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H l =>
      have hne := H.ne
      have e0 : ω * ((l : ℂ) / ω) = (l : ℂ) := by field_simp
      have hs : ω * ((l : ℂ) / ω) ∈ L.lattice := by
        rw [e0]
        exact l.2
      obtain ⟨p, hp⟩ := exists_rep L H.pos (H.dual _ hs)
      have hd : ω * ((l : ℂ) / ω - rep L n p) ∈ L.lattice := hω _ hp
      have hpk : p ∈ kerSet L L ω n := by
        rw [mem_kerSet]
        have h3 := sub_mem hs hd
        have e : ω * ((l : ℂ) / ω) - ω * ((l : ℂ) / ω - rep L n p) = ω * rep L n p := by ring
        rwa [e] at h3
      refine ⟨⟨p, hpk⟩, ?_⟩
      unfold kerToQuot
      apply QuotientAddGroup.eq.mpr
      rw [hmemS]
      refine ⟨⟨(l : ℂ) / ω - rep L n p, hp⟩, ?_⟩
      show ω * ((l : ℂ) / ω - rep L n p) = -(ω * rep L n p) + (l : ℂ)
      rw [mul_sub, e0]
      ring
  have h1 : Nat.card {p // p ∈ kerSet L L ω n} =
      Nat.card (L.lattice ⧸ (LinearMap.range (mulLin L hω)).toAddSubgroup) :=
    Nat.card_congr (Equiv.ofBijective (kerToQuot L hω n) ⟨hinj, hsurj⟩)
  rw [AddSubgroup.index, ← h1, Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ## WC. The degree `p` -/

/-- **WC.** A multiplication with `ω² − tω + p = 0`, `0 < p`, is a map with `n = p`: the dual is
`t − ω`. -/
theorem isMap_of_quadratic (L : PeriodPair) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)
    {t : ℤ} {p : ℕ} (hp : 0 < p) (hq : ω ^ 2 - t * ω + p = 0) : IsMap L L ω p where
  ne := by
    intro h0
    rw [h0] at hq
    have h1 : (p : ℂ) = 0 := by simpa using hq
    exact hp.ne' (Nat.cast_eq_zero.mp h1)
  pos := hp
  map := hω
  dual := fun s hs ↦ by
    have e : (p : ℂ) * s = (t : ℂ) * (ω * s) - ω * (ω * s) := by linear_combination s * hq
    rw [e]
    refine sub_mem ?_ (hω _ hs)
    rw [← zsmul_eq_mul]
    exact zsmul_mem hs t

/-- **WC, the degree `p`.** For `ωΛ ⊂ Λ` with `ω² − tω + p = 0`, `0 < p`, `t² < 4p`: the degree
of the point of `ω` is `p`. -/
theorem uDeg_pointT_of_quadratic (L : PeriodPair) {ω : ℂ}
    (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice) {t : ℤ} {p : ℕ} (hp : 0 < p)
    (hlt : t ^ 2 < 4 * (p : ℤ)) (hq : ω ^ 2 - t * ω + p = 0) :
    Aperanton.TwistDegree.uDeg (aL L) (bL L) (cubicL L)
      (isMap_of_quadratic L hω hp hq).pointT = p := by
  have H := isMap_of_quadratic L hω hp hq
  rw [(isMap_of_quadratic L hω hp hq).uDeg_pointT, card_kerSet_eq_index L hω H]
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₂_mem_lattice)
  rw [index_range_mulLin L hω H.ne hab hcd]
  have hdet := det_eq_normSq L hab hcd
  rw [(Aperanton.L2GoodReduction.normSq_eq_of_quadratic_neg_disc hlt hq).1] at hdet
  have hdet' : a * d - b * c = (p : ℤ) := by exact_mod_cast hdet
  rw [hdet']
  exact Int.natAbs_natCast p

end

end Aperanton.WeierstrassIsogeny
