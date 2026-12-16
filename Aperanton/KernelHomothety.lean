/-
  Aperanton/KernelHomothety.lean -- THE COMPARISON OF KERNELS AND THE HOMOTHETY: IF THE MAP OF THE
  REDUCED POINTS OF A MAP `λ : L₁ → L₂` IS AN INJECTIVE ADDITIVE MAP AFTER THE MAP OF THE REDUCED
  POINTS OF A MULTIPLICATION `μ` OF `L₁`, AND THE TWO DUAL MULTIPLES ARE UNITS AT THE PLACE, THEN
  `μ z ∈ L₁ ↔ λ z ∈ L₂`, AND `L₂ = (λ/μ) L₁`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 41 (staked before this module, commit 0ae73c9c93).  Seat iii-6f, 2026-11-17.  It is (e)
  of the route 51.3 of the Langlands page, as a statement of its own, on `redMap` of seat bb5b99c7
  (`MapsOfTwoCurves`) and `eq_zero_of_zsmul_eq_zero` (`ReductionOfPoints`).

    KH0 `eq_zero_of_redSp_eq_zero`: a point with reduction zero killed by an integer that is a
        unit of `A` is zero.
    KH1 `mem_lattice_of_redSp_eq_zero`: if `n·w ∈ L`, `n` a unit of `A`, and the reduction of the
        point of `w` is zero, then `w ∈ L`.
    KH2 `mul_mem_iff_of_redMap_eq`: `μ z ∈ L₁ ↔ λ z ∈ L₂`.
    KH3 `mem_iff_div_mul_mem`: `w ∈ L₁ ↔ (λ/μ) w ∈ L₂`.
    KH4 `mem_iff_of_redMap_eq_same`: with `λ = μ`, `w ∈ L₁ ↔ w ∈ L₂`.

  WHAT THIS IS NOT.  The equality `redMap H = σ ∘ redMap H′` for two reduced forms is a hypothesis
  here; it is the assembly's.  `DeuringLiftAt p t` is not proved for any `p`, `t`.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.MapsOfTwoCurves

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

open Polynomial IsLocalRing
open scoped PeriodPair

namespace Aperanton.KernelHomothety

open Aperanton.ReductionOfPoints Aperanton.ReductionOfValues Aperanton.WeierstrassAddition
  Aperanton.WeierstrassIsogeny Aperanton.ReductionOfLatticeMaps Aperanton.MapsOfTwoCurves

noncomputable section

open Classical in
/-- **KH0.** A point with reduction zero that an integer unit of `A` kills is zero. -/
theorem eq_zero_of_redSp_eq_zero {K : Type*} [Field K] (A : ValuationSubring K) {a b : A}
    (hg : Good A a b) {aK bK : K} (ha : (a : K) = aK) (hb : (b : K) = bK) {n : ℤ}
    (hn : IsUnit (n : A)) {P : (short aK bK).Point} (hP : redSp A hg ha hb P = 0)
    (hz : n • P = 0) : P = 0 := by
  subst ha hb
  exact eq_zero_of_zsmul_eq_zero (residue A) hg hn hP hz

open Classical in
/-- **KH1.** If `n·w` is in the lattice for an integer `n` that is a unit of `A`, and the
reduction of the point of `w` is zero, then `w` is in the lattice. -/
theorem mem_lattice_of_redSp_eq_zero (A : ValuationSubring ℂ) {a b : A} (hg : Good A a b)
    (L : PeriodPair) (ha : (a : ℂ) = aL L) (hb : (b : ℂ) = bL L) {n : ℤ} (hn : IsUnit (n : A))
    {w : ℂ} (hnw : (n : ℂ) * w ∈ L.lattice) (hred : redSp A hg ha hb (ptL L w) = 0) :
    w ∈ L.lattice := by
  have e : n • ptL L w = ptL L ((n : ℂ) * w) := by
    have h := map_zsmul (ptHom L) n w
    rw [zsmul_eq_mul] at h
    exact h.symm
  have h1 : n • ptL L w = 0 := by rw [e, ptL_of_mem L hnw]
  exact (ptL_eq_zero_iff L).mp (eq_zero_of_redSp_eq_zero A hg ha hb hn hred h1)

variable (A : ValuationSubring ℂ) [IsAlgClosed (ResidueField A)] {a₁ b₁ a₂ b₂ : A}

open Classical in
/-- **KH2. THE COMPARISON OF KERNELS.** -/
theorem mul_mem_iff_of_redMap_eq (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam mu : ℂ} {n m : ℕ} (H : IsMap L₁ L₂ lam n)
    (H' : IsMap L₁ L₁ mu m) (hn : IsUnit (((n : ℤ) : A))) (hm : IsUnit (((m : ℤ) : A)))
    (σ : (short (residue A a₁) (residue A b₁)).Point →+
      (short (residue A a₂) (residue A b₂)).Point)
    (hσ : Function.Injective σ)
    (hcomp : ∀ P, redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H P =
      σ (redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' P)) (z : ℂ) :
    mu * z ∈ L₁.lattice ↔ lam * z ∈ L₂.lattice := by
  constructor
  · intro hz
    have hmz : (m : ℂ) * z ∈ L₁.lattice := H'.dual z hz
    refine mem_lattice_of_redSp_eq_zero A hg₂ L₂ ha₂ hb₂ hm (w := lam * z) ?_ ?_
    · have h := H.map _ hmz
      have e : (((m : ℤ) : ℂ)) * (lam * z) = lam * ((m : ℂ) * z) := by push_cast; ring
      rw [e]
      exact h
    · rw [← redMap_apply A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H z, hcomp,
        redMap_apply A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' z, ptL_of_mem L₁ hz, map_zero, map_zero]
  · intro hz
    have hnz : (n : ℂ) * z ∈ L₁.lattice := H.dual z hz
    refine mem_lattice_of_redSp_eq_zero A hg₁ L₁ ha₁ hb₁ hn (w := mu * z) ?_ ?_
    · have h := H'.map _ hnz
      have e : (((n : ℤ) : ℂ)) * (mu * z) = mu * ((n : ℂ) * z) := by push_cast; ring
      rw [e]
      exact h
    · apply hσ
      rw [map_zero, ← redMap_apply A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' z, ← hcomp,
        redMap_apply A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H z, ptL_of_mem L₂ hz, map_zero]

open Classical in
/-- **KH3. THE HOMOTHETY.** The second lattice is the first times `λ/μ`. -/
theorem mem_iff_div_mul_mem (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂) (L₁ L₂ : PeriodPair)
    (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁) (ha₂ : (a₂ : ℂ) = aL L₂)
    (hb₂ : (b₂ : ℂ) = bL L₂) {lam mu : ℂ} {n m : ℕ} (H : IsMap L₁ L₂ lam n)
    (H' : IsMap L₁ L₁ mu m) (hn : IsUnit (((n : ℤ) : A))) (hm : IsUnit (((m : ℤ) : A)))
    (σ : (short (residue A a₁) (residue A b₁)).Point →+
      (short (residue A a₂) (residue A b₂)).Point)
    (hσ : Function.Injective σ)
    (hcomp : ∀ P, redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H P =
      σ (redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' P)) (w : ℂ) :
    w ∈ L₁.lattice ↔ lam / mu * w ∈ L₂.lattice := by
  have hmu : mu ≠ 0 := H'.ne
  have h := mul_mem_iff_of_redMap_eq A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H H' hn hm σ hσ hcomp
    (w / mu)
  have e1 : mu * (w / mu) = w := by field_simp
  have e2 : lam * (w / mu) = lam / mu * w := by field_simp
  rw [e1, e2] at h
  exact h

open Classical in
/-- **KH4.** With the same multiplier on both sides the two lattices are equal. -/
theorem mem_iff_of_redMap_eq_same (hg₁ : Good A a₁ b₁) (hg₂ : Good A a₂ b₂)
    (L₁ L₂ : PeriodPair) (ha₁ : (a₁ : ℂ) = aL L₁) (hb₁ : (b₁ : ℂ) = bL L₁)
    (ha₂ : (a₂ : ℂ) = aL L₂) (hb₂ : (b₂ : ℂ) = bL L₂) {lam : ℂ} {n m : ℕ}
    (H : IsMap L₁ L₂ lam n) (H' : IsMap L₁ L₁ lam m) (hn : IsUnit (((n : ℤ) : A)))
    (hm : IsUnit (((m : ℤ) : A)))
    (σ : (short (residue A a₁) (residue A b₁)).Point →+
      (short (residue A a₂) (residue A b₂)).Point)
    (hσ : Function.Injective σ)
    (hcomp : ∀ P, redMap A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H P =
      σ (redMap A hg₁ hg₁ L₁ L₁ ha₁ hb₁ ha₁ hb₁ H' P)) (w : ℂ) :
    w ∈ L₁.lattice ↔ w ∈ L₂.lattice := by
  have h := mem_iff_div_mul_mem A hg₁ hg₂ L₁ L₂ ha₁ hb₁ ha₂ hb₂ H H' hn hm σ hσ hcomp w
  rw [div_self H.ne, one_mul] at h
  exact h

end

end Aperanton.KernelHomothety

#print axioms Aperanton.KernelHomothety.mem_lattice_of_redSp_eq_zero
#print axioms Aperanton.KernelHomothety.mul_mem_iff_of_redMap_eq
#print axioms Aperanton.KernelHomothety.mem_iff_div_mul_mem
#print axioms Aperanton.KernelHomothety.mem_iff_of_redMap_eq_same
