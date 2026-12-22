/-
  Aperanton/LanglandsCentreDualityRootDatum.lean

  THE DUALITY OF `Aperanton/LanglandsCentreDuality.lean` ON THE TREE'S STRUCTURE `RootDatumQuotient`.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 5.2, item D6, staked at a7ebebb313 before this file existed.  Seat iii-6f, 2026-11-16.

  `Aperanton.AntiphonaMasseySatake.RootDatumQuotient r` holds three integer matrices with `cartan = mPi1 * mChar`,
  `|det mPi1|` the order of the fundamental group and `|det mChar|` the order of the centre, and its `langlandsDual`
  transposes the three.  `cartan_root_datum_kottwitz_pairing` proves the integrality criterion of `kottwitzPairQ` in
  its FIRST argument.

  WHAT THIS FILE ADDS.
    `kottwitzPairQ_eq_pairQ`: the tree's pairing is `pairQ` of `mPi1`.
    `kottwitzPairQ_integral_right_iff`: the criterion in the SECOND argument (D3), which the tree lacked.
    `centreCharactersDual` (D6): `ℤ^r / colLattice (langlandsDual D).mPi1` is the character group of
        `ℤ^r / colLattice D.mChar`.  The first is the quotient whose order the structure calls `|π₁|` of the dual, the
        second the quotient whose order it calls `|Z|` of the group: the centre of a group and the fundamental group
        of its dual, as an isomorphism and not as an equality of two orders.
    `pi1CharactersDual`: the same with the two roles exchanged.

    THE DUAL PAIR `B r`, `C r` (page DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md, G1-b, staked at 9837918ba0):
    `spinDatum r`, `adjointSpDatum r`, `spDatum r`, `adjointSoDatum r` on Mathlib's `CartanMatrix.B r`, `CartanMatrix.C r`
        (the determinants are `LanglandsDualBionAsymmetry.B_det`, `C_det`).
    `spinDatum_langlandsDual`, `spDatum_langlandsDual`: the dual of the simply connected datum of type `B r` is the
        adjoint datum of type `C r`, and the dual of the simply connected datum of type `C r` is the adjoint datum of
        type `B r`.  `spinDatum_dual_orders`: fundamental group of order `1` and centre of order `2` on one side,
        fundamental group of order `2` and centre of order `1` on the other.
    `dualPair_asymmetry`: at every rank `r ≥ 3` the two data of the pair have Cartan matrices that are transposes of
        one another, of one determinant `2`, and the dual Coxeter number of `B r` is the larger while the determinant
        of the edge Gram of its extended diagram is the smaller.

  WHAT IT DOES NOT.  The structure holds matrices and no group; nothing here builds a group from them.
-/
import Aperanton.AntiphonaMasseySatake
import Aperanton.LanglandsCentreDuality
import Aperanton.LanglandsDualBionAsymmetry

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

namespace Aperanton.CentreDuality

open Matrix
open Aperanton.AntiphonaMasseySatake

variable {r : ℕ}

theorem mPi1_det_ne_zero (D : RootDatumQuotient r) : D.mPi1.det ≠ 0 :=
  Int.natAbs_ne_zero.mp D.hpi1_pos.ne'

theorem mChar_det_ne_zero (D : RootDatumQuotient r) : D.mChar.det ≠ 0 :=
  Int.natAbs_ne_zero.mp D.hchar_pos.ne'

/-- The tree's rational pairing is `pairQ` of the matrix `mPi1`. -/
theorem kottwitzPairQ_eq_pairQ (D : RootDatumQuotient r) (u v : Fin r → ℤ) :
    kottwitzPairQ D u v = pairQ D.mPi1 u v := rfl

/-- **D3 on the tree's pairing.** The criterion in the second argument. -/
theorem kottwitzPairQ_integral_right_iff (D : RootDatumQuotient r) (v : Fin r → ℤ) :
    (∀ u : Fin r → ℤ, ∃ n : ℤ, kottwitzPairQ D u v = (n : ℚ)) ↔ ∃ w : Fin r → ℤ, D.mPi1 *ᵥ w = v :=
  pairQ_integral_right_iff (mPi1_det_ne_zero D) v

/-- **D6.** The quotient the structure counts as the fundamental group of the dual is the character group of the
quotient it counts as the characters of the centre. -/
noncomputable def centreCharactersDual (D : RootDatumQuotient r) :
    ((Fin r → ℤ) ⧸ colLattice D.langlandsDual.mPi1) ≃+ ((Fin r → ℤ) ⧸ colLattice D.mChar →+ QmodZ) :=
  centreDualEquiv D.mChar (mChar_det_ne_zero D)

theorem centreCharactersDual_apply (D : RootDatumQuotient r) (x y : Fin r → ℤ) :
    centreCharactersDual D (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = toQZ (pairQ D.mChar x y) := rfl

/-- The same with the two roles exchanged: the quotient counted as the characters of the centre of the dual is the
character group of the quotient counted as the fundamental group. -/
noncomputable def pi1CharactersDual (D : RootDatumQuotient r) :
    ((Fin r → ℤ) ⧸ colLattice D.langlandsDual.mChar) ≃+ ((Fin r → ℤ) ⧸ colLattice D.mPi1 →+ QmodZ) :=
  centreDualEquiv D.mPi1 (mPi1_det_ne_zero D)

theorem pi1CharactersDual_apply (D : RootDatumQuotient r) (x y : Fin r → ℤ) :
    pi1CharactersDual D (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) = toQZ (kottwitzPairQ D x y) := rfl

/-! ## The dual pair `B r`, `C r` -/

open Aperanton.LanglandsDualBionAsymmetry Aperanton.AllCompactSimpleLieGroups

/-- The root datum of the simply connected group of type `B r`: the fundamental group is trivial
and the characters are the whole lattice of the weights. -/
def spinDatum (r : ℕ) (hr : 1 ≤ r) : RootDatumQuotient r where
  cartan := CartanMatrix.B r
  mPi1 := 1
  mChar := CartanMatrix.B r
  hfactor := (Matrix.one_mul _).symm
  hpi1_pos := by rw [Matrix.det_one]; decide
  hchar_pos := by rw [B_det r hr]; decide

/-- The root datum of the adjoint group of type `C r`. -/
def adjointSpDatum (r : ℕ) (hr : 1 ≤ r) : RootDatumQuotient r where
  cartan := CartanMatrix.C r
  mPi1 := CartanMatrix.C r
  mChar := 1
  hfactor := (Matrix.mul_one _).symm
  hpi1_pos := by rw [C_det r hr]; decide
  hchar_pos := by rw [Matrix.det_one]; decide

/-- The root datum of the simply connected group of type `C r`. -/
def spDatum (r : ℕ) (hr : 1 ≤ r) : RootDatumQuotient r where
  cartan := CartanMatrix.C r
  mPi1 := 1
  mChar := CartanMatrix.C r
  hfactor := (Matrix.one_mul _).symm
  hpi1_pos := by rw [Matrix.det_one]; decide
  hchar_pos := by rw [C_det r hr]; decide

/-- The root datum of the adjoint group of type `B r`. -/
def adjointSoDatum (r : ℕ) (hr : 1 ≤ r) : RootDatumQuotient r where
  cartan := CartanMatrix.B r
  mPi1 := CartanMatrix.B r
  mChar := 1
  hfactor := (Matrix.mul_one _).symm
  hpi1_pos := by rw [B_det r hr]; decide
  hchar_pos := by rw [Matrix.det_one]; decide

theorem rootDatumQuotient_ext {D E : RootDatumQuotient r} (h1 : D.cartan = E.cartan)
    (h2 : D.mPi1 = E.mPi1) (h3 : D.mChar = E.mChar) : D = E := by
  cases D
  cases E
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- **THE DUAL OF THE SIMPLY CONNECTED GROUP OF TYPE `B r` IS THE ADJOINT GROUP OF TYPE `C r`.** -/
theorem spinDatum_langlandsDual (r : ℕ) (hr : 1 ≤ r) :
    (spinDatum r hr).langlandsDual = adjointSpDatum r hr :=
  rootDatumQuotient_ext (CartanMatrix.B_transpose r) (CartanMatrix.B_transpose r)
    Matrix.transpose_one

/-- **The dual of the simply connected group of type `C r` is the adjoint group of type `B r`.** -/
theorem spDatum_langlandsDual (r : ℕ) (hr : 1 ≤ r) :
    (spDatum r hr).langlandsDual = adjointSoDatum r hr :=
  rootDatumQuotient_ext (CartanMatrix.C_transpose r) (CartanMatrix.C_transpose r)
    Matrix.transpose_one

/-- The orders: the simply connected datum of type `B r` has fundamental group of order `1` and
centre of order `2`; its dual has fundamental group of order `2` and centre of order `1`. -/
theorem spinDatum_dual_orders (r : ℕ) (hr : 1 ≤ r) :
    (spinDatum r hr).mPi1.det.natAbs = 1 ∧ (spinDatum r hr).mChar.det.natAbs = 2 ∧
      (spinDatum r hr).langlandsDual.mPi1.det.natAbs = 2 ∧
      (spinDatum r hr).langlandsDual.mChar.det.natAbs = 1 := by
  rw [spinDatum_langlandsDual]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : Matrix (Fin r) (Fin r) ℤ).det.natAbs = 1
    rw [Matrix.det_one]
    rfl
  · change (CartanMatrix.B r).det.natAbs = 2
    rw [B_det r hr]
    rfl
  · change (CartanMatrix.C r).det.natAbs = 2
    rw [C_det r hr]
    rfl
  · change (1 : Matrix (Fin r) (Fin r) ℤ).det.natAbs = 1
    rw [Matrix.det_one]
    rfl

/-- **THE ASYMMETRY OF THE DUAL PAIR.** At every rank `r = n + 3`: the simply connected datum of
type `B r` and its dual have Cartan matrices that are transposes of one another, of one
determinant; the dual Coxeter number of `B r` is the larger, and the determinant `4 (2r - 1)²` of
the edge Gram of its extended diagram is smaller than the `2 ^ r (r + 1)²` of `C r`. -/
theorem dualPair_asymmetry (n : ℕ) :
    (spinDatum (n + 3) (by omega)).langlandsDual.cartan = (spinDatum (n + 3) (by omega)).cartanᵀ ∧
      (spinDatum (n + 3) (by omega)).langlandsDual.cartan = CartanMatrix.C (n + 3) ∧
      (spinDatum (n + 3) (by omega)).cartan.det =
        (spinDatum (n + 3) (by omega)).langlandsDual.cartan.det ∧
      (CompactSimpleRootType.typeC (n + 3)).dualCoxeter <
        (CompactSimpleRootType.typeB (n + 3)).dualCoxeter ∧
      4 * (2 * ((n : ℤ) + 3) - 1) ^ 2 < 2 ^ (n + 3) * (((n : ℤ) + 3) + 1) ^ 2 := by
  refine ⟨rfl, CartanMatrix.B_transpose (n + 3), ?_, (bion_asymmetry n).1, (bion_asymmetry n).2⟩
  change (CartanMatrix.B (n + 3)).det = ((CartanMatrix.B (n + 3))ᵀ).det
  rw [Matrix.det_transpose]

end Aperanton.CentreDuality

#print axioms Aperanton.CentreDuality.spinDatum_langlandsDual
#print axioms Aperanton.CentreDuality.spDatum_langlandsDual
#print axioms Aperanton.CentreDuality.spinDatum_dual_orders
#print axioms Aperanton.CentreDuality.dualPair_asymmetry
#print axioms Aperanton.CentreDuality.kottwitzPairQ_eq_pairQ
#print axioms Aperanton.CentreDuality.kottwitzPairQ_integral_right_iff
#print axioms Aperanton.CentreDuality.centreCharactersDual
#print axioms Aperanton.CentreDuality.centreCharactersDual_apply
#print axioms Aperanton.CentreDuality.pi1CharactersDual
#print axioms Aperanton.CentreDuality.pi1CharactersDual_apply
