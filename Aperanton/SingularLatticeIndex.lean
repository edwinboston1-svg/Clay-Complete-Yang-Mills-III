/-
  Aperanton/SingularLatticeIndex.lean

  THE LATTICE FORM OF L2 IN ITS INDEX FORM: THE INDEX OF `ωΛ` IN `Λ` IS THE NORM OF `ω`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 24.5 (the fourteenth stake), the node BR2-c.  Staked at af726aad06 before this file existed.  Seat iii-6f,
  2026-11-17.

  WHAT THIS FILE PROVES.
    `det_eq_normSq`: for a pair of periods and `ω` with `ω·ω₁ = aω₁ + bω₂`, `ω·ω₂ = cω₁ + dω₂`, `a, b, c, d`
        integers: `ad − bc = ω·ω̄`.
    `index_range_mulLin`: for `ω ≠ 0` the index of `ωΛ` in `Λ` is `|ad − bc|` (Mathlib's
        `Submodule.natAbs_det_basis_change` on the basis `(ω₁, ω₂)` and its image).
    BR2-c `isIntegral_jInv_of_index`: for a pair of periods with lattice `Λ` and `ω` with `ω·Λ ⊆ Λ` and
        `[Λ : ωΛ] = p`, `p` prime: `1728·g₂³/(g₂³ − 27g₃²)` is integral over `ℤ`.

  WHAT IT DOES NOT PROVE.  L1; anything of L5; the scaling to good reduction; a multiplication of composite
  index.  Classical, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.SingularLattice

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.SingularLatticeIndex

open Module
open Aperanton.LatticeEisenstein Aperanton.SingularLattice

noncomputable section

variable (L : PeriodPair) {ω : ℂ} (hω : ∀ z ∈ L.lattice, ω * z ∈ L.lattice)

/-- Multiplication by `ω` on the lattice. -/
def mulLin : L.lattice →ₗ[ℤ] L.lattice where
  toFun l := ⟨ω * (l : ℂ), hω l l.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp [mul_add]
  map_smul' n x := by
    apply Subtype.ext
    simp [mul_left_comm]

theorem coe_mulLin (l : L.lattice) : ((mulLin L hω l : L.lattice) : ℂ) = ω * (l : ℂ) := rfl

theorem mulLin_injective (hω0 : ω ≠ 0) : Function.Injective (mulLin L hω) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun l : L.lattice => (l : ℂ)) hxy
  simp only [coe_mulLin] at h
  exact mul_left_cancel₀ hω0 h

/-! ### The determinant is the norm -/

theorem det_eq_normSq {a b c d : ℤ} (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = ω * L.ω₁)
    (hcd : (c : ℂ) * L.ω₁ + d * L.ω₂ = ω * L.ω₂) : (a : ℝ) * d - b * c = Complex.normSq ω := by
  have h1 := ω₁_ne_zero L
  have hy := im_ratio_ne_zero L
  have h2 : L.ω₂ = L.ω₂ / L.ω₁ * L.ω₁ := by field_simp
  generalize L.ω₂ / L.ω₁ = t at hy h2
  have e1 : ω = a + b * t := by
    apply mul_right_cancel₀ h1
    rw [h2] at hab
    linear_combination (-1 : ℂ) * hab
  have e2 : ω * t = c + d * t := by
    apply mul_right_cancel₀ h1
    rw [h2] at hcd
    linear_combination (-1 : ℂ) * hcd
  have key : ((a : ℂ) + b * t) * t = c + d * t := by rw [← e1]; exact e2
  have hre := congrArg Complex.re key
  have him := congrArg Complex.im key
  rw [e1, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im] at hre him ⊢
  have hE2 : (a : ℝ) + 2 * b * t.re - d = 0 := by
    apply mul_left_cancel₀ hy
    linear_combination him
  linear_combination (b : ℝ) * hre - ((a : ℝ) + b * t.re) * hE2

/-! ### The index is the determinant -/

theorem index_range_mulLin (hω0 : ω ≠ 0) {a b c d : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = ω * L.ω₁) (hcd : (c : ℂ) * L.ω₁ + d * L.ω₂ = ω * L.ω₂) :
    (LinearMap.range (mulLin L hω)).toAddSubgroup.index = (a * d - b * c).natAbs := by
  have hinj := mulLin_injective L hω hω0
  let bI : Basis (Fin 2) ℤ (LinearMap.range (mulLin L hω)) :=
    L.latticeBasis.map (LinearEquiv.ofInjective (mulLin L hω) hinj)
  have hcard := Submodule.natAbs_det_basis_change L.latticeBasis (LinearMap.range (mulLin L hω)) bI
  have hidx : (LinearMap.range (mulLin L hω)).toAddSubgroup.index
      = Nat.card (L.lattice ⧸ LinearMap.range (mulLin L hω)) := rfl
  have hv : ∀ j, ((bI j : LinearMap.range (mulLin L hω)) : L.lattice)
      = mulLin L hω (L.latticeBasis j) := fun j => by simp [bI]
  have hf0 : mulLin L hω (L.latticeBasis 0) = a • L.latticeBasis 0 + b • L.latticeBasis 1 := by
    apply Subtype.ext
    rw [coe_mulLin]
    simp only [Submodule.coe_add, Submodule.coe_smul, PeriodPair.latticeBasis_zero,
      PeriodPair.latticeBasis_one, zsmul_eq_mul]
    exact hab.symm
  have hf1 : mulLin L hω (L.latticeBasis 1) = c • L.latticeBasis 0 + d • L.latticeBasis 1 := by
    apply Subtype.ext
    rw [coe_mulLin]
    simp only [Submodule.coe_add, Submodule.coe_smul, PeriodPair.latticeBasis_zero,
      PeriodPair.latticeBasis_one, zsmul_eq_mul]
    exact hcd.symm
  have r00 : L.latticeBasis.repr (mulLin L hω (L.latticeBasis 0)) 0 = a := by rw [hf0]; simp
  have r10 : L.latticeBasis.repr (mulLin L hω (L.latticeBasis 0)) 1 = b := by rw [hf0]; simp
  have r01 : L.latticeBasis.repr (mulLin L hω (L.latticeBasis 1)) 0 = c := by rw [hf1]; simp
  have r11 : L.latticeBasis.repr (mulLin L hω (L.latticeBasis 1)) 1 = d := by rw [hf1]; simp
  rw [hidx, ← hcard]
  congr 1
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Function.comp_apply, hv]
  rw [r00, r11, r01, r10]
  ring

/-! ### BR2-c. The index form -/

/-- **L2, the lattice form in its index form.**  For a pair of periods with lattice `Λ` and `ω` with `ω·Λ ⊆ Λ`,
if the index of `ωΛ` in `Λ` is a prime, the invariant `1728·g₂³/(g₂³ − 27g₃²)` is integral over `ℤ`. -/
theorem isIntegral_jInv_of_index {p : ℕ} [hp : Fact p.Prime]
    (hidx : (LinearMap.range (mulLin L hω)).toAddSubgroup.index = p) :
    IsIntegral ℤ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hω _ L.ω₂_mem_lattice)
  have hdet := det_eq_normSq L hab hcd
  by_cases hω0 : ω = 0
  · exfalso
    subst hω0
    have hz : mulLin L hω = 0 := by
      ext l
      simp [coe_mulLin]
    have hinf : Infinite L.lattice := (Equiv.infinite_iff L.latticeEquivProd.toEquiv).mpr inferInstance
    have h0 : (⊥ : Submodule ℤ L.lattice).toAddSubgroup.index = 0 := by
      rw [Submodule.bot_toAddSubgroup, AddSubgroup.index_bot]
      exact Nat.card_eq_zero_of_infinite
    rw [hz, LinearMap.range_zero, h0] at hidx
    exact hp.out.ne_zero hidx.symm
  · have hi := index_range_mulLin L hω hω0 hab hcd
    rw [hidx] at hi
    have hnn : (0 : ℝ) ≤ (a : ℝ) * d - b * c := by
      rw [hdet]
      exact Complex.normSq_nonneg ω
    have hnnZ : (0 : ℤ) ≤ a * d - b * c := by exact_mod_cast hnn
    have habs : ((a * d - b * c).natAbs : ℤ) = a * d - b * c := Int.natAbs_of_nonneg hnnZ
    have hN : Complex.normSq ω = p := by
      rw [← hdet]
      have h3 : ((p : ℤ) : ℝ) = ((a * d - b * c : ℤ) : ℝ) := by rw [← habs, ← hi]
      push_cast at h3
      linarith
    exact isIntegral_jInv_of_mul L hω hN

end

end Aperanton.SingularLatticeIndex

#print axioms Aperanton.SingularLatticeIndex.det_eq_normSq
#print axioms Aperanton.SingularLatticeIndex.index_range_mulLin
#print axioms Aperanton.SingularLatticeIndex.isIntegral_jInv_of_index
