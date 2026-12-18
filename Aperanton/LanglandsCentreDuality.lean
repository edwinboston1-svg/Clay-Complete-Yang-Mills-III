/-
  Aperanton/LanglandsCentreDuality.lean

  THE CENTRE OF A GROUP AND THE FUNDAMENTAL GROUP OF ITS DUAL: THE PAIRING `x · M⁻¹ y` IS PERFECT.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 5.2, staked at a7ebebb313 before this file existed.  Seat iii-6f, 2026-11-16.

  `M` is an integer square matrix on a finite index type with `det M ≠ 0`; `pairQ M x y = x · (M⁻¹ y)` in `ℚ`;
  `colLattice M = M · ℤ^ι`; `QmodZ = ℚ / ℤ`.

  WHAT THIS FILE PROVES.
    D1  `pairQ_mulVec_right`, `pairQ_mulVec_left`: `pairQ M x (M w) = x · w` and `pairQ M (Mᵀ w) y = w · y`.
    D2  `pairQ_integral_left_iff`: the pairing of `x` with every `y` is an integer iff `x` is in `colLattice Mᵀ`.
    D3  `pairQ_integral_right_iff`: the pairing of every `x` with `y` is an integer iff `y` is in `colLattice M`.
        (`Aperanton.AntiphonaMasseySatake.cartan_root_datum_kottwitz_pairing` holds D2 only.)
    D4  `charHom_surjective`: every additive map `ℤ^ι / colLattice M → ℚ / ℤ` is `y ↦ [pairQ M x y]` for some `x`.
    D5  `centreDualEquiv`: the additive equivalence `ℤ^ι / colLattice Mᵀ ≃+ (ℤ^ι / colLattice M →+ ℚ / ℤ)`,
        `[x] ↦ ([y] ↦ [pairQ M x y])` (`centreDualEquiv_apply`).

  WHAT IT IS FOR.  For a root datum with `Q ⊆ X` of matrix `M` (the roots in a basis of the characters), `ℤ^ι / colLattice M`
  is `X / Q`, the character group of the centre, and `ℤ^ι / colLattice Mᵀ` is `P^∨ / X^∨`, the quotient that is the
  fundamental group of the dual group.  D5 says the second is the character group of the first.  The statement on the
  tree's own structure `RootDatumQuotient` is in `Aperanton/LanglandsCentreDualityRootDatum.lean`.

  WHAT IT DOES NOT.  No group scheme, no torus and no representation is defined here: the statement is about the two
  lattice quotients a root datum hands over.  Classical linear algebra, W = 0: the claim is the build.
-/
module

public import Mathlib

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

@[expose] public section

namespace Aperanton.CentreDuality

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## The rational pairing -/

/-- An integer vector read in `ℚ`. -/
def castVec (x : ι → ℤ) : ι → ℚ := fun i => (x i : ℚ)

/-- An integer matrix read in `ℚ`. -/
def castMat (M : Matrix ι ι ℤ) : Matrix ι ι ℚ := M.map (Int.castRingHom ℚ)

omit [Fintype ι] [DecidableEq ι] in
theorem castVec_injective : Function.Injective (castVec : (ι → ℤ) → ι → ℚ) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

omit [Fintype ι] [DecidableEq ι] in
theorem castVec_add (x y : ι → ℤ) : castVec (x + y) = castVec x + castVec y := by
  funext i
  simp [castVec]

omit [Fintype ι] [DecidableEq ι] in
theorem castVec_zsmul (n : ℤ) (y : ι → ℤ) : castVec (n • y) = (n : ℚ) • castVec y := by
  funext i
  simp [castVec]

omit [Fintype ι] in
theorem castVec_single (j : ι) : castVec (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℚ) := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [castVec]
  · simp [castVec, hk]

omit [DecidableEq ι] in
theorem castVec_dotProduct (x w : ι → ℤ) : castVec x ⬝ᵥ castVec w = ((x ⬝ᵥ w : ℤ) : ℚ) := by
  simp [castVec, dotProduct]

theorem castMat_det (M : Matrix ι ι ℤ) : (castMat M).det = (M.det : ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) M).symm

omit [DecidableEq ι] in
theorem castMat_mulVec (M : Matrix ι ι ℤ) (w : ι → ℤ) :
    castVec (M *ᵥ w) = castMat M *ᵥ castVec w := by
  funext i
  simp [castVec, castMat, Matrix.mulVec, dotProduct]

omit [Fintype ι] [DecidableEq ι] in
theorem castMat_transpose (M : Matrix ι ι ℤ) : castMat Mᵀ = (castMat M)ᵀ := rfl

theorem isUnit_castMat_det {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) : IsUnit (castMat M).det := by
  rw [castMat_det]
  exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hM)

theorem castMat_mul_inv {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) : castMat M * (castMat M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_castMat_det hM)

theorem castMat_inv_mul {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) : (castMat M)⁻¹ * castMat M = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_castMat_det hM)

/-- The rational pairing `x · (M⁻¹ y)`. -/
noncomputable def pairQ (M : Matrix ι ι ℤ) (x y : ι → ℤ) : ℚ :=
  castVec x ⬝ᵥ ((castMat M)⁻¹ *ᵥ castVec y)

theorem pairQ_add_left (M : Matrix ι ι ℤ) (x x' y : ι → ℤ) :
    pairQ M (x + x') y = pairQ M x y + pairQ M x' y := by
  unfold pairQ
  rw [castVec_add, add_dotProduct]

theorem pairQ_add_right (M : Matrix ι ι ℤ) (x y y' : ι → ℤ) :
    pairQ M x (y + y') = pairQ M x y + pairQ M x y' := by
  unfold pairQ
  rw [castVec_add, Matrix.mulVec_add, dotProduct_add]

theorem pairQ_zsmul_right (M : Matrix ι ι ℤ) (x : ι → ℤ) (n : ℤ) (y : ι → ℤ) :
    pairQ M x (n • y) = n * pairQ M x y := by
  unfold pairQ
  rw [castVec_zsmul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- **D1, right.** Against a vector of the column lattice the pairing is the integer `x · w`. -/
theorem pairQ_mulVec_right {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (x w : ι → ℤ) :
    pairQ M x (M *ᵥ w) = ((x ⬝ᵥ w : ℤ) : ℚ) := by
  unfold pairQ
  rw [castMat_mulVec, Matrix.mulVec_mulVec, castMat_inv_mul hM, Matrix.one_mulVec, castVec_dotProduct]

/-- **D1, left.** A vector of the column lattice of the transpose pairs to the integer `w · y`. -/
theorem pairQ_mulVec_left {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (w y : ι → ℤ) :
    pairQ M (Mᵀ *ᵥ w) y = ((w ⬝ᵥ y : ℤ) : ℚ) := by
  unfold pairQ
  rw [castMat_mulVec, castMat_transpose, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, castMat_mul_inv hM, Matrix.one_mulVec, castVec_dotProduct]

theorem pairQ_single_right (M : Matrix ι ι ℤ) (x : ι → ℤ) (j : ι) :
    pairQ M x (Pi.single j 1) = (castVec x ᵥ* (castMat M)⁻¹) j := by
  unfold pairQ
  rw [castVec_single, Matrix.dotProduct_mulVec, dotProduct_single, mul_one]

theorem pairQ_single_left (M : Matrix ι ι ℤ) (i : ι) (y : ι → ℤ) :
    pairQ M (Pi.single i 1) y = ((castMat M)⁻¹ *ᵥ castVec y) i := by
  unfold pairQ
  rw [castVec_single, single_dotProduct, one_mul]

/-- **D2 (the left criterion).** -/
theorem pairQ_integral_left_iff {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (x : ι → ℤ) :
    (∀ y : ι → ℤ, ∃ k : ℤ, pairQ M x y = (k : ℚ)) ↔ ∃ w : ι → ℤ, Mᵀ *ᵥ w = x := by
  constructor
  · intro h
    choose w hw using fun j => h (Pi.single j 1)
    have hvec : castVec x ᵥ* (castMat M)⁻¹ = castVec w := by
      funext j
      rw [← pairQ_single_right, hw j]
      rfl
    refine ⟨w, castVec_injective ?_⟩
    rw [castMat_mulVec, castMat_transpose, Matrix.mulVec_transpose, ← hvec, Matrix.vecMul_vecMul,
      castMat_inv_mul hM, Matrix.vecMul_one]
  · rintro ⟨w, rfl⟩ y
    exact ⟨w ⬝ᵥ y, pairQ_mulVec_left hM w y⟩

/-- **D3 (the right criterion).** -/
theorem pairQ_integral_right_iff {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (y : ι → ℤ) :
    (∀ x : ι → ℤ, ∃ k : ℤ, pairQ M x y = (k : ℚ)) ↔ ∃ w : ι → ℤ, M *ᵥ w = y := by
  constructor
  · intro h
    choose w hw using fun i => h (Pi.single i 1)
    have hvec : (castMat M)⁻¹ *ᵥ castVec y = castVec w := by
      funext i
      rw [← pairQ_single_left, hw i]
      rfl
    refine ⟨w, castVec_injective ?_⟩
    rw [castMat_mulVec, ← hvec, Matrix.mulVec_mulVec, castMat_mul_inv hM, Matrix.one_mulVec]
  · rintro ⟨w, rfl⟩ x
    exact ⟨x ⬝ᵥ w, pairQ_mulVec_right hM x w⟩

/-! ## The two lattice quotients and `ℚ / ℤ` -/

/-- The column lattice `M · ℤ^ι`. -/
def colLattice (M : Matrix ι ι ℤ) : AddSubgroup (ι → ℤ) := (Matrix.mulVecLin M).toAddMonoidHom.range

omit [DecidableEq ι] in
theorem mem_colLattice {M : Matrix ι ι ℤ} {y : ι → ℤ} :
    y ∈ colLattice M ↔ ∃ w : ι → ℤ, M *ᵥ w = y := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, hw⟩

/-- `ℚ / ℤ`. -/
abbrev QmodZ : Type := ℚ ⧸ (Int.castAddHom ℚ).range

/-- The class of a rational number in `ℚ / ℤ`. -/
def toQZ : ℚ →+ QmodZ := QuotientAddGroup.mk' (Int.castAddHom ℚ).range

theorem toQZ_eq_zero_iff (q : ℚ) : toQZ q = 0 ↔ ∃ k : ℤ, q = (k : ℚ) := by
  rw [toQZ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

/-- `y ↦ [pairQ M x y]` as an additive map into `ℚ / ℤ`. -/
noncomputable def pairRight (M : Matrix ι ι ℤ) (x : ι → ℤ) : (ι → ℤ) →+ QmodZ :=
  AddMonoidHom.mk' (fun y => toQZ (pairQ M x y)) (fun y y' => by rw [pairQ_add_right, map_add])

theorem pairRight_apply (M : Matrix ι ι ℤ) (x y : ι → ℤ) : pairRight M x y = toQZ (pairQ M x y) := rfl

theorem colLattice_le_ker {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (x : ι → ℤ) :
    colLattice M ≤ (pairRight M x).ker := by
  intro y hy
  obtain ⟨w, rfl⟩ := mem_colLattice.mp hy
  rw [AddMonoidHom.mem_ker, pairRight_apply, toQZ_eq_zero_iff]
  exact ⟨x ⬝ᵥ w, pairQ_mulVec_right hM x w⟩

/-- The character of `ℤ^ι / colLattice M` attached to `x`. -/
noncomputable def charOf (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (x : ι → ℤ) :
    (ι → ℤ) ⧸ colLattice M →+ QmodZ :=
  QuotientAddGroup.lift (colLattice M) (pairRight M x) (colLattice_le_ker hM x)

theorem charOf_mk (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (x y : ι → ℤ) :
    charOf M hM x (QuotientAddGroup.mk y) = toQZ (pairQ M x y) := rfl

/-- `x ↦ charOf x` as an additive map. -/
noncomputable def charHom (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    (ι → ℤ) →+ ((ι → ℤ) ⧸ colLattice M →+ QmodZ) :=
  AddMonoidHom.mk' (charOf M hM) (fun x x' => by
    refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
    rw [AddMonoidHom.add_apply, charOf_mk, charOf_mk, charOf_mk, pairQ_add_left, map_add])

theorem charHom_apply (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (x : ι → ℤ) :
    charHom M hM x = charOf M hM x := rfl

/-- The kernel of `x ↦ charOf x` is the column lattice of the transpose: this is D2. -/
theorem charHom_ker (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) : (charHom M hM).ker = colLattice Mᵀ := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_colLattice, ← pairQ_integral_left_iff hM, charHom_apply]
  constructor
  · intro h y
    have hy : charOf M hM x (QuotientAddGroup.mk y) = 0 := by
      rw [h]
      rfl
    rw [charOf_mk, toQZ_eq_zero_iff] at hy
    exact hy
  · intro h
    refine AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_
    rw [charOf_mk, AddMonoidHom.zero_apply, toQZ_eq_zero_iff]
    exact h y

/-- **D4.** Every character of `ℤ^ι / colLattice M` is the pairing with some `x`. -/
theorem charHom_surjective (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    Function.Surjective (charHom M hM) := by
  intro ψ
  let g : (ι → ℤ) →+ QmodZ := ψ.comp (QuotientAddGroup.mk' (colLattice M))
  have hr : ∀ j : ι, ∃ r : ℚ, toQZ r = g (Pi.single j 1) := fun j =>
    QuotientAddGroup.mk_surjective (g (Pi.single j 1))
  choose r hr using hr
  have hg : ∀ y : ι → ℤ, g y = toQZ (castVec y ⬝ᵥ r) := by
    intro y
    have hy : y = ∑ j, y j • (Pi.single j (1 : ℤ) : ι → ℤ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hdot : castVec y ⬝ᵥ r = ∑ j, y j • r j := by
      simp [dotProduct, castVec, zsmul_eq_mul]
    rw [hdot, map_sum]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, hr j]
  have hint : ∀ k : ι, ∃ n : ℤ, (r ᵥ* castMat M) k = (n : ℚ) := by
    intro k
    have hmem : M *ᵥ Pi.single k 1 ∈ colLattice M := mem_colLattice.mpr ⟨_, rfl⟩
    have h0 : g (M *ᵥ Pi.single k 1) = 0 := by
      change ψ (QuotientAddGroup.mk (M *ᵥ Pi.single k 1)) = 0
      rw [(QuotientAddGroup.eq_zero_iff _).mpr hmem, map_zero]
    rw [hg, toQZ_eq_zero_iff, castMat_mulVec, castVec_single, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_single, mul_one] at h0
    exact h0
  choose x hx using hint
  have hxv : castVec x = r ᵥ* castMat M := funext fun k => (hx k).symm
  refine ⟨x, AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun y => ?_⟩
  have hpair : pairQ M x y = castVec y ⬝ᵥ r := by
    unfold pairQ
    rw [hxv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, castMat_mul_inv hM, Matrix.one_mulVec,
      dotProduct_comm]
  rw [charHom_apply, charOf_mk, hpair, ← hg]
  rfl

/-- **D5.** The quotient by the column lattice of the transpose is the character group of the quotient by the
column lattice: `[x] ↦ ([y] ↦ [x · M⁻¹ y])`. -/
noncomputable def centreDualEquiv (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    ((ι → ℤ) ⧸ colLattice Mᵀ) ≃+ ((ι → ℤ) ⧸ colLattice M →+ QmodZ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (charHom_ker M hM).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (charHom M hM) (charHom_surjective M hM))

theorem centreDualEquiv_apply (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (x y : ι → ℤ) :
    centreDualEquiv M hM (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = toQZ (pairQ M x y) := rfl

end Aperanton.CentreDuality

#print axioms Aperanton.CentreDuality.pairQ_mulVec_right
#print axioms Aperanton.CentreDuality.pairQ_mulVec_left
#print axioms Aperanton.CentreDuality.pairQ_integral_left_iff
#print axioms Aperanton.CentreDuality.pairQ_integral_right_iff
#print axioms Aperanton.CentreDuality.charHom_ker
#print axioms Aperanton.CentreDuality.charHom_surjective
#print axioms Aperanton.CentreDuality.centreDualEquiv
#print axioms Aperanton.CentreDuality.centreDualEquiv_apply
