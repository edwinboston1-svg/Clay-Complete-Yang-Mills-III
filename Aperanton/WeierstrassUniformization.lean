/-
  Aperanton/WeierstrassUniformization.lean -- `℘` IS ONTO, AND THE POINTS OF THE CURVE OF A LATTICE
  ARE `ℂ/Λ`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 41 (staked alone at `3bbb0161bd`), items WS1 and WS2.

  What is proved (`L : PeriodPair`, `Λ = L.lattice`, the curve `y² = x³ + a x + b` with
  `a = −g₂/4`, `b = −g₃/4` of `WeierstrassAddition`).
   WS1  `exists_weierstrassP_eq`: for every `c : ℂ` there is `z ∉ Λ` with `℘(z) = c`.
   WS2  `ptL_surjective`: every point of the curve is the point of some `z`;
        `ker_ptHom`: the kernel of `ptHom` is the lattice;
        `uniformization : ℂ ⧸ Λ ≃+ points`, with `uniformization_mk`.

  The route (the page's 41): were `c` not a value, `1/(℘ − c)` would be analytic off `Λ`,
  periodic, and equal near `0` to `z²/(1 + z²(℘[L − 0](z) − c))`, analytic at `0`; by
  `const_of_periodic_removable` it would be constant off `Λ`, and `℘` takes infinitely many
  values.  Classical (the uniformization of the curve of a lattice): `W = 0`; the claim is the
  build.  NOT proved here: that every curve over `ℂ` is the curve of a lattice.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.WeierstrassIsogeny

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

namespace Aperanton.WeierstrassUniformization

open Aperanton.WeierstrassAddition Aperanton.WeierstrassIsogeny Aperanton.ReductionOfPoints

noncomputable section

variable (L : PeriodPair)

/-- **WS1. `℘` is onto.** Every complex number is a value of `℘` off the lattice. -/
theorem exists_weierstrassP_eq (c : ℂ) : ∃ z, z ∉ L.lattice ∧ ℘[L] z = c := by
  by_contra hno
  have hne : ∀ z, z ∉ L.lattice → ℘[L] z - c ≠ 0 :=
    fun z hz h ↦ hno ⟨z, hz, sub_eq_zero.mp h⟩
  have hSd : ∀ p ∈ (L.lattice : Set ℂ), ∀ᶠ z in 𝓝[≠] p, z ∉ (L.lattice : Set ℂ) := by
    intro p _
    have h := eventually_ne_notMem L 0 p
    filter_upwards [h] with z hz
    rwa [add_zero] at hz
  have hF : ∀ z ∉ (L.lattice : Set ℂ), AnalyticAt ℂ (fun z ↦ (℘[L] z - c)⁻¹) z := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun z ↦ ℘[L] z - c) z :=
      (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    exact h1.inv (hne z hz)
  have hext : ∀ p ∈ (L.lattice : Set ℂ), ∃ l ∈ L.lattice, ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g (p + l) ∧ ∀ᶠ z in 𝓝[≠] (p + l), (℘[L] z - c)⁻¹ = g z := by
    intro p hp
    have e : p + -p = 0 := add_neg_cancel p
    refine ⟨-p, neg_mem hp, fun u ↦ u ^ 2 / (1 + u ^ 2 * (℘[L - (0 : ℂ)] u - c)), ?_, ?_⟩
    · rw [e]
      have h2 : AnalyticAt ℂ ℘[L - (0 : ℂ)] 0 := L.analyticAt_weierstrassPExcept (0 : ℂ)
      have h3 : AnalyticAt ℂ (fun u : ℂ ↦ u ^ 2) 0 := by fun_prop
      have h1 : AnalyticAt ℂ (fun u : ℂ ↦ 1 + u ^ 2 * (℘[L - (0 : ℂ)] u - c)) 0 :=
        analyticAt_const.add (h3.mul (h2.sub analyticAt_const))
      refine h3.div h1 ?_
      show (1 : ℂ) + 0 ^ 2 * (℘[L - (0 : ℂ)] 0 - c) ≠ 0
      norm_num
    · rw [e]
      have h := eventually_ne_notMem L 0 0
      filter_upwards [h, self_mem_nhdsWithin] with u hu hu0
      have hu' : u ∉ L.lattice := by rwa [add_zero] at hu
      have hu0' : u ≠ 0 := hu0
      have hd := hne u hu'
      have hw := weierstrassP_eq_except_zero L u
      have hD : 1 + u ^ 2 * (℘[L - (0 : ℂ)] u - c) = u ^ 2 * (℘[L] u - c) := by
        rw [hw]
        field_simp
        ring
      rw [hD]
      field_simp
  have hper : ∀ z ∉ (L.lattice : Set ℂ), ∀ l ∈ L.lattice,
      z + l ∉ (L.lattice : Set ℂ) ∧ (℘[L] (z + l) - c)⁻¹ = (℘[L] z - c)⁻¹ := by
    intro z hz l hl
    refine ⟨fun h ↦ hz ?_, ?_⟩
    · have h2 := sub_mem h hl
      rwa [add_sub_cancel_right] at h2
    · have e : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
      rw [e]
  have hconst := const_of_periodic_removable L (countable_lattice L) L.isClosed_lattice hSd hF
    hext hper
  apply infinite_image_compl L (countable_lattice L)
  refine (Set.finite_singleton (℘[L] (L.ω₁ / 2))).subset ?_
  rintro x ⟨z, hz, rfl⟩
  have h := hconst z hz (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice
  exact Set.mem_singleton_iff.mpr (sub_left_injective (inv_injective h))

/-- **WS2. Every point of the curve of a lattice is the point of some `z`.** -/
theorem ptL_surjective : Function.Surjective (ptL L) := by
  intro P
  cases P with
  | zero => exact ⟨0, ptL_of_mem L (zero_mem _)⟩
  | some x y h =>
    obtain ⟨z, hz, hx⟩ := exists_weierstrassP_eq L x
    have heq := (equation_short _ _ _ _).mp h.1
    have hz2 := (equation_short _ _ _ _).mp (equation_pt L hz)
    rw [hx] at hz2
    have hsq : (℘'[L] z / 2) ^ 2 = y ^ 2 := by rw [hz2, heq]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h1 | h1
    · refine ⟨z, ?_⟩
      rw [ptL_of_notMem L hz, WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx, h1⟩
    · refine ⟨-z, ?_⟩
      have hnz : -z ∉ L.lattice := fun hm ↦ hz (by simpa using neg_mem hm)
      rw [ptL_of_notMem L hnz, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨by rw [L.weierstrassP_neg, hx], ?_⟩
      rw [L.derivWeierstrassP_neg]
      linear_combination (-1 : ℂ) * h1

/-- The kernel of the homomorphism `z ↦` the point of `z` is the lattice. -/
theorem ker_ptHom : (ptHom L).ker = L.lattice.toAddSubgroup := by
  ext z
  rw [AddMonoidHom.mem_ker]
  exact ptL_eq_zero_iff L

/-- **WS2, the uniformization.** `ℂ/Λ` is the group of the points of the curve of `Λ`. -/
def uniformization : ℂ ⧸ L.lattice.toAddSubgroup ≃+ (short (aL L) (bL L)).Point :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_ptHom L).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ptHom L) (ptL_surjective L))

theorem uniformization_mk (z : ℂ) :
    uniformization L (QuotientAddGroup.mk z) = ptL L z := rfl

end

end Aperanton.WeierstrassUniformization
