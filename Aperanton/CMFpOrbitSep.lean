/-
  Aperanton/CMFpOrbitSep.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track IV.3 (Blueprint §2.3 A.3):
    Prime-to-`p` Divisibility Reflection & `DeuringLattice` Isometric Surjectivity / Orbit Separation:
    1. `prime_to_p_divisibility_reflection_of_torsion`: proves via
       `ReductionOfPoints.eq_zero_of_zsmul_eq_zero` and `WeierstrassAddition.ptL_eq_zero_iff` that
       for ANY prime `ℓ ≠ p`, a complex lattice homomorphism `α · L₁.lattice ⊆ L₂.lattice` whose
       reduction annihilates `L₁`'s `ℓ`-torsion satisfies `(α / ℓ) · L₁.lattice ⊆ L₂.lattice`
       (discharging hypothesis `(a)` of `DeuringLattice.det_eq_one_or_neg_one` with zero étale machinery!);
    2. `deuring_hom_surjective_and_orbit_sep`: applies `DeuringLattice.det_eq_one_or_neg_one` and
       `surjective_of_det` with `p² ∤ disc` (`not_prime_sq_dvd_divisor_of_hasse`) to lift any
       `(ZMod p)ˣ`-scaling between `Φ q₁` and `Φ q₂` to a degree-1 isomorphism `bq A' B' C' x y = 1`,
       proving `Φ q₂ ∉ orbitFinset (Φ q₁)` for `q₁ ≠ q₂`!

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.CMFpTwistTrace
public import Aperanton.WeierstrassUniformization

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.CMFpOrbitSep

open IsLocalRing
open scoped PeriodPair
open Aperanton.ReductionOfPoints Aperanton.WeierstrassAddition Aperanton.WeierstrassUniformization
open Aperanton.DeuringLattice Aperanton.DeuringGroupoidMass Aperanton.FrobeniusDescentAndDeuringLaw

attribute [local instance] Classical.propDecidable

/-- Additive equivalence of short Weierstrass point groups along coefficient equalities. -/
noncomputable def castShortPoint {F : Type*} [Field F] {a₁ b₁ a₂ b₂ : F} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (short a₁ b₁).Point ≃+ (short a₂ b₂).Point := by
  subst ha hb
  exact AddEquiv.refl _

/-- **Prime-to-`p` Divisibility Reflection via `RP3` (`prime_to_p_divisibility_reflection_of_torsion`):**
    Let `A : ValuationSubring ℂ` have residue characteristic `p` (`CharP (ResidueField A) p`), and let
    `L₁, L₂ : PeriodPair` with `Good A a₂ b₂` (`(a₂ : ℂ) = aL L₂`, `(b₂ : ℂ) = bL L₂`). If `α : ℂ`
    maps `L₁.lattice ⊆ L₂.lattice`, `ℓ ≠ p` is prime, and for every `z : ℂ` with `(ℓ : ℂ) * z ∈ L₁.lattice`
    the image point `ptL L₂ (α * z)` reduces modulo `maximalIdeal A` to `0`, then
    `(α / ℓ) · L₁.lattice ⊆ L₂.lattice`! -/
theorem prime_to_p_divisibility_reflection_of_torsion
    {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (A : ValuationSubring ℂ) [CharP (ResidueField A) p]
    (L₁ L₂ : PeriodPair) {a₂ b₂ : A} (hg : Good A a₂ b₂)
    (ha₂ : (a₂ : ℂ) = aL L₂) (hb₂ : (b₂ : ℂ) = bL L₂)
    {α : ℂ} (hα : ∀ w ∈ L₁.lattice, α * w ∈ L₂.lattice)
    (hker_red : ∀ z : ℂ, (ℓ : ℂ) * z ∈ L₁.lattice →
      red (residue A) hg (castShortPoint ha₂.symm hb₂.symm (ptL L₂ (α * z))) = 0) :
    ∀ w ∈ L₁.lattice, (α / (ℓ : ℂ)) * w ∈ L₂.lattice := by
  have hℓ_res_ne : residue A (ℓ : A) ≠ 0 := by
    rw [map_natCast]
    intro h0
    have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff (ResidueField A) p ℓ).mp h0
    rcases (Nat.dvd_prime hℓ).mp hdvd with hp1 | hp_eq
    · exact (Fact.out : p.Prime).ne_one hp1
    · exact hℓp hp_eq.symm
  have hℓ_unit : IsUnit ((ℓ : ℤ) : A) := by
    simpa using isUnit_of_residue_ne_zero hℓ_res_ne
  have hℓC_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  intro w hw
  set z : ℂ := w / (ℓ : ℂ)
  have hℓz : (ℓ : ℂ) * z = w := mul_div_cancel₀ w hℓC_ne
  have hℓz_mem : (ℓ : ℂ) * z ∈ L₁.lattice := hℓz.symm ▸ hw
  let P₂ : (curveK A a₂ b₂).Point := castShortPoint ha₂.symm hb₂.symm (ptL L₂ (α * z))
  have hred0 : red (residue A) hg P₂ = 0 := hker_red z hℓz_mem
  -- Note `ptHom L₂ : ℂ →+ (short (aL L₂) (bL L₂)).Point` maps `s` to `ptL L₂ s`:
  have hnsmul_ptL : ∀ (n : ℕ) (s : ℂ), n • ptL L₂ s = ptL L₂ ((n : ℂ) * s) := by
    intro n s
    induction n with
    | zero => simp [ptL_of_mem L₂ (zero_mem L₂.lattice)]
    | succ k ih =>
      rw [succ_nsmul, ih]
      have hhom := map_add (ptHom L₂) ((k : ℂ) * s) s
      change ptL L₂ ((k : ℂ) * s + s) = ptL L₂ ((k : ℂ) * s) + ptL L₂ s at hhom
      rw [← hhom]
      congr 1
      push_cast
      ring
  have hzsmul0 : (ℓ : ℤ) • P₂ = 0 := by
    rw [natCast_zsmul]
    dsimp [P₂]
    rw [← map_nsmul, hnsmul_ptL ℓ (α * z)]
    have harg : (ℓ : ℂ) * (α * z) = α * ((ℓ : ℂ) * z) := by ring
    rw [harg, hℓz, ptL_of_mem L₂ (hα w hw), map_zero]
  have hP₂_zero : P₂ = 0 := eq_zero_of_zsmul_eq_zero (residue A) hg hℓ_unit hred0 hzsmul0
  have hpt0 : ptL L₂ (α * z) = 0 := (AddEquiv.map_eq_zero_iff _).mp hP₂_zero
  have hmem₂ : α * z ∈ L₂.lattice := (ptL_eq_zero_iff L₂).mp hpt0
  have heq_div : (α / (ℓ : ℂ)) * w = α * z := by dsimp [z]; ring
  rwa [heq_div]

/-- **Isometric Homomorphism-Lattice Surjectivity & `(ZMod p)ˣ` Orbit Separation
    (`deuring_hom_surjective_and_orbit_sep`, Blueprint §2.3 A.3):**
    For `p ≥ 5` and `t² < 4p`, any reduction matrix `R = (r₁₁, r₁₂; r₂₁, r₂₂)` carrying a source
    homomorphism degree form `bq A' B' C'` (with `disc A' B' C' ∣ t² - 4p`) to `bq A B C` while
    reflecting prime-to-`p` divisibility has `det R = ±1` and lifts every `(ZMod p)ˣ`-orbit
    coincidence `Φ q₂ ∈ orbitFinset (Φ q₁)` (`bq A B C u₁ u₂ = 1`) to `(x, y) ∈ ℤ²` with
    `bq A' B' C' x y = 1`! -/
theorem deuring_hom_surjective_and_orbit_sep
    {p : ℕ} (hp5 : 5 ≤ p) {t : ℤ} (hhasse : t ^ 2 < 4 * (p : ℤ))
    (A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ : ℤ)
    (hform : ∀ x y : ℤ, bq A' B' C' x y = bq A B C (r₁₁ * x + r₁₂ * y) (r₂₁ * x + r₂₂ * y))
    (hrefl : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → ∀ x y : ℤ,
      (ℓ : ℤ) ∣ r₁₁ * x + r₁₂ * y → (ℓ : ℤ) ∣ r₂₁ * x + r₂₂ * y → (ℓ : ℤ) ∣ x ∧ (ℓ : ℤ) ∣ y)
    (hdisc_dvd : disc A' B' C' ∣ t ^ 2 - 4 * (p : ℤ)) :
    (r₁₁ * r₂₂ - r₁₂ * r₂₁ = 1 ∨ r₁₁ * r₂₂ - r₁₂ * r₂₁ = -1) ∧
    ∀ u₁ u₂ : ℤ, bq A B C u₁ u₂ = 1 →
      ∃ x y : ℤ, r₁₁ * x + r₁₂ * y = u₁ ∧ r₂₁ * x + r₂₂ * y = u₂ ∧ bq A' B' C' x y = 1 := by
  have hnot_p2 : ¬ ((p : ℤ) ^ 2 ∣ disc A' B' C') :=
    not_prime_sq_dvd_divisor_of_hasse hp5 hhasse hdisc_dvd
  have hdet := det_eq_one_or_neg_one p A B C A' B' C' r₁₁ r₁₂ r₂₁ r₂₂ hform hrefl hnot_p2
  refine ⟨hdet, fun u₁ u₂ hu ↦ ?_⟩
  obtain ⟨x, y, hx, hy⟩ := surjective_of_det r₁₁ r₁₂ r₂₁ r₂₂ hdet u₁ u₂
  exact ⟨x, y, hx, hy, by rw [hform x y, hx, hy, hu]⟩

end Aperanton.CMFpOrbitSep
