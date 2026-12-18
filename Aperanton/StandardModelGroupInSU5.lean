/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Mathlib
import Aperanton.F4Spin9DoorOnThe26

/-!
# The group of the Standard Model: `SU(3) × SU(2) × U(1)` modulo six, inside `SU(5)`, inside
# the groups of the deleted nodes of `F₄` and `E₈`, and inside the compact group `F₄`

Page: `DOCS/III-HEXAPYLON-THE-SIX-GATES-PREREGISTRATION.md`, Gate 3 (G3-c), staked at `9837918ba0`
before this file existed; Addendum II (G3-d), staked at `e839ee7be7` before Part 5 existed;
Addendum VII (G3-e), staked at `57d77fb969` before Part 6 existed.

The map `(A, B, z) ↦ diag (z² A, z⁻³ B)` is a homomorphism of groups from `SU(3) × SU(2) × U(1)`
to `SU(5)`. Its kernel is the cyclic group of order six `{(z⁻² · 1, z³ · 1, z) : z⁶ = 1}` and its
range is the subgroup of the block-diagonal matrices. The quotient by the six is therefore that
subgroup, as a group: the statement the tree held on the central characters
(`Spin10ChiralUnification`, the kernel of order six inside `ℤ/3 × ℤ/2 × ℤ/6`) is here a statement
about the groups themselves, on Mathlib's `Matrix.specialUnitaryGroup` and `Circle`.

## What this file proves
* Part 1. `smul_mem_unitaryGroup`, `fromBlocks_mem_unitaryGroup_iff`: a unitary matrix times a
  scalar of modulus one is unitary; a block-diagonal matrix is unitary exactly when its blocks are.
* Part 2. `smHom`: the homomorphism.
* Part 3. `mem_ker_iff`, `pow_six_of_mem_ker`, `kerEquiv` (the kernel is the group of the sixth
  roots of unity of the circle), `card_ker` (`6`), `isCyclic_ker`.
* Part 4. `mem_range_iff` (the range is the set of the matrices of `SU(5)` whose two off-diagonal
  blocks vanish: every such matrix has a sixth root of the determinant of its first block),
  `blockDiagonal`, `smQuotientEquiv`: the quotient of `SU(3) × SU(2) × U(1)` by the kernel is the
  block-diagonal subgroup `S(U(3) × U(2))`.

* Part 5 (page, Addendum II, G3-d). `f4Hom`, `e8Hom`: the homomorphisms
  `(A, B, z) ↦ (A, diag (z B, z⁻²))` into `SU(3) × SU(3)` and
  `(A, B, z) ↦ (A, B, diag (z, z, z, z, z, z⁻⁵))` into `SU(3) × SU(2) × SU(6)`. `glueF4`, `glueE8`:
  the diagonal third roots of unity `(w, w)` and the sixth roots of unity `(u⁻², u³, u)`, normal
  subgroups. `f4Hom_mem_glue_iff`, `e8Hom_mem_glue_iff`: the elements carried into them are
  exactly the kernel of `smHom`. `smIntoF4`, `smIntoE8`, `smIntoF4_injective`,
  `smIntoE8_injective`, `standardModel_in_deletedNodeGroups`: THE GROUP OF THE STANDARD MODEL HAS
  AN INJECTIVE HOMOMORPHISM INTO `(SU(3) × SU(3)) / μ₃` AND INTO `(SU(3) × SU(2) × SU(6)) / μ₆`, the
  groups whose diagrams and lattice indices root 1377 reads off the extended diagrams of `F₄`
  (node of mark `3`: two copies of `A₂`, index `3`) and `E₈` (node of mark `6`:
  `A₂ + A₁ + A₅`, index `6`).

* Part 6 (page, Addendum VII, G3-e). THE GROUP OF THE STANDARD MODEL INSIDE THE COMPACT GROUP
  `F₄` OF THE LIBRARY, IN THE CENTRALISER OF AN ELEMENT OF ORDER THREE. The library's `F₄` is the
  centraliser of `𝔤₂` in its `E₈ = 𝔰𝔬(16) ⊕ S₊`; it holds the `𝔰𝔬(9)` of the indices `7..15`,
  and its 26 is written in the basis of that `𝔰𝔬(9)`: nine vectors, one fixed vector, sixteen
  spinors. The group sits in `Spin(9)`: `(U(3) × SU(2)) / ±1 ⊂ (Spin(6) × Spin(3)) / ±1`.
  - `exists_skewHermitian_exp_eq`: every unitary matrix is the exponential of a skew-Hermitian
    matrix (the logarithm of the functional calculus on a finite spectrum).
    `exists_exp_mul_exp_of_mem_specialUnitaryGroup` (G3-e1): every element of `SU(n)` is a
    product of two exponentials of skew-Hermitian matrices of trace zero.
  - The tables: twelve generators of `𝔲(3) ⊕ 𝔰𝔲(2)` as signed pairs of generators of `𝔰𝔬(9)`
    (`genPairs`), and a change of basis `wAll` of the 26 with entries in `{0, ±1, ±i}` (`wVr`, …,
    `wQi`). THE NINE MAJORANA MATRICES ARE SIGNED PERMUTATIONS OF THE SIXTEEN (`majPerm`,
    `majSign`, `maj9Int_eq_sperm`), so their commutators are read in closed form (`sperm_mul`,
    `comm9`, `maj9Int_comm`) and four times the matrix of a generator on the 26 is `g4Tab`
    (`g4_eq_tab`). The certificates, each closed by `decide +kernel` over the integers:
    `maj9Int_eq_sperm`, `cert_u3`, `cert_su2` (each generator carries each block of columns into
    itself, by the matrix of the generator), `cert_unitary` (`W Wᴴ = 2`).
  - `rep_xU3_mul`, `rep_xSU2_mul`: for a skew-Hermitian `X` of size three the matrix of `xU3 X`
    on the 26 is, in the basis `wAll`, the blocks `X`, `(X - tr X / 2) ⊗ 1`, `tr X / 2`, their
    conjugates, and `0`; for a skew-Hermitian `Y` of size two and of trace zero the matrix of
    `xSU2 Y` is `0`, `1 ⊗ Y`, `Y`, their conjugates, and `Y ⊗ 1 + 1 ⊗ Ȳ`.
  - `exp_rep_xU3`, `exp_rep_xU3_scalar`, `exp_rep_xSU2`: the exponentials of those matrices are
    the matrices `psiMat` of the triples `(exp X, 1, 1)`, `(1, 1, e^{iθ})`, `(1, exp Y, 1)`:
    the blocks `z² A`, `(z̄ A) ⊗ B`, `z³ B`, their conjugates, and `B ⊗ B̄`.
  - `exists_f4_psiMat`, `smF4` (G3-e3): the matrix of every triple of `SU(3) × SU(2) × U(1)` is
    the matrix of an element of `F4CompactGroup`, and `smF4` is the homomorphism.
    `dmat_eq_one_iff_mem_ker`, `smF4_ker`: its kernel is the kernel of `smHom`, the six.
    `smQuotientIntoF4`, `blockDiagonalIntoF4`, `blockDiagonalIntoF4_injective`: the block-diagonal
    subgroup `S(U(3) × U(2))` of `SU(5)` has an injective homomorphism into `F4CompactGroup`.
  - `sigmaF4`, `orderOf_sigmaF4`, `smF4_range_le_centralizer` (G3-e4), `standardModel_in_F4`:
    the image of `(1, 1, e^{2πi/3})` has order three, is in the image, and the image lies in its
    centraliser.

## What it does not prove
That the centraliser of `sigmaF4` in `F4CompactGroup` is the image of `(SU(3) × SU(3)) / μ₃`,
or that the subalgebra it fixes has dimension sixteen (the model of the page reads sixteen; the
polynomial of `ad` of the generator on the 52 and two ranks would prove it). The same for
`E8CompactGroup` and an element of order six: the library holds that group, and no statement of
this file is about it. No representation of matter is in this file.
-/

set_option autoImplicit false

namespace Aperanton.StandardModelQuotient

open Matrix
open scoped ComplexConjugate

/-! ## Part 1. Scalars of modulus one and block-diagonal unitary matrices -/

theorem coe_conj_mul (c : Circle) : conj (c : ℂ) * (c : ℂ) = 1 := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- A unitary matrix times a scalar of modulus one is unitary. -/
theorem smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (c : Circle)
    {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    (c : ℂ) • A ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hA ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, Complex.star_def, coe_conj_mul,
    one_smul]

/-- A block-diagonal matrix is unitary exactly when its two blocks are. -/
theorem fromBlocks_mem_unitaryGroup_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {P : Matrix n n ℂ} {Q : Matrix m m ℂ} :
    Matrix.fromBlocks P 0 0 Q ∈ Matrix.unitaryGroup (n ⊕ m) ℂ ↔
      P ∈ Matrix.unitaryGroup n ℂ ∧ Q ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.mem_unitaryGroup_iff', Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp [Matrix.star_eq_conjTranspose]

/-! ## Part 2. The homomorphism -/

/-- `SU(3)`. -/
abbrev SU3 : Type := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- `SU(2)`. -/
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- `SU(5)`, on the index `3 + 2`. -/
abbrev SU5 : Type := Matrix.specialUnitaryGroup (Fin 3 ⊕ Fin 2) ℂ

/-- The block-diagonal matrix of two blocks and two scalars. -/
def blockMatrix {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) (u w : Circle) :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  Matrix.fromBlocks ((u : ℂ) • A) 0 0 ((w : ℂ) • B)

theorem blockMatrix_mem {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup n ℂ) (hB : B ∈ Matrix.specialUnitaryGroup m ℂ)
    {u w : Circle} (huw : u ^ Fintype.card n * w ^ Fintype.card m = 1) :
    blockMatrix A B u w ∈ Matrix.specialUnitaryGroup (n ⊕ m) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hA hB ⊢
  refine ⟨fromBlocks_mem_unitaryGroup_iff.mpr
    ⟨smul_mem_unitaryGroup u hA.1, smul_mem_unitaryGroup w hB.1⟩, ?_⟩
  rw [blockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, hA.2, hB.2,
    mul_one, mul_one, ← Circle.coe_pow, ← Circle.coe_pow, ← Circle.coe_mul, huw, Circle.coe_one]

theorem blockMatrix_mul {n m : Type*} [Fintype n] [Fintype m] (A A' : Matrix n n ℂ)
    (B B' : Matrix m m ℂ) (u u' w w' : Circle) :
    blockMatrix A B u w * blockMatrix A' B' u' w' =
      blockMatrix (A * A') (B * B') (u * u') (w * w') := by
  simp only [blockMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Circle.coe_mul, smul_zero]
  rw [mul_comm (u' : ℂ) u, mul_comm (w' : ℂ) w]

theorem blockMatrix_one {n m : Type*} [DecidableEq n] [DecidableEq m] :
    blockMatrix (1 : Matrix n n ℂ) (1 : Matrix m m ℂ) 1 1 = 1 := by
  simp [blockMatrix, Matrix.fromBlocks_one]

/-- **The homomorphism of the Standard Model**:
`(A, B, z) ↦ diag (z² A, z⁻³ B)`, from `SU(3) × SU(2) × U(1)` to `SU(5)`. -/
noncomputable def smHom : SU3 × SU2 × Circle →* SU5 where
  toFun g := ⟨blockMatrix g.1.1 g.2.1.1 (g.2.2 ^ 2) (g.2.2⁻¹ ^ 3), blockMatrix_mem g.1.2 g.2.1.2 (by
    rw [Fintype.card_fin, Fintype.card_fin]
    group)⟩
  map_one' := by
    apply Subtype.ext
    change blockMatrix 1 1 (1 ^ 2) ((1 : Circle)⁻¹ ^ 3) = 1
    rw [one_pow, inv_one, one_pow, blockMatrix_one]
  map_mul' g g' := by
    apply Subtype.ext
    change blockMatrix (g.1.1 * g'.1.1) (g.2.1.1 * g'.2.1.1) ((g.2.2 * g'.2.2) ^ 2)
      ((g.2.2 * g'.2.2)⁻¹ ^ 3) = blockMatrix g.1.1 g.2.1.1 (g.2.2 ^ 2) (g.2.2⁻¹ ^ 3) *
        blockMatrix g'.1.1 g'.2.1.1 (g'.2.2 ^ 2) (g'.2.2⁻¹ ^ 3)
    rw [blockMatrix_mul, mul_pow, mul_inv, mul_pow]

theorem smHom_coe (g : SU3 × SU2 × Circle) :
    (smHom g).1 = blockMatrix g.1.1 g.2.1.1 (g.2.2 ^ 2) (g.2.2⁻¹ ^ 3) := rfl

/-! ## Part 3. The kernel: the sixth roots of unity -/

theorem coe_smul_smul {n : Type*} (u v : Circle) (M : Matrix n n ℂ) :
    (u : ℂ) • ((v : ℂ) • M) = ((u * v : Circle) : ℂ) • M := by
  rw [smul_smul, Circle.coe_mul]

/-- A scalar of modulus one carries a matrix to one exactly when the matrix is the inverse
scalar. -/
theorem smul_eq_one_iff {n : Type*} [DecidableEq n] (u : Circle) (A : Matrix n n ℂ) :
    (u : ℂ) • A = 1 ↔ A = ((u⁻¹ : Circle) : ℂ) • (1 : Matrix n n ℂ) := by
  constructor
  · intro h
    rw [← h, coe_smul_smul, inv_mul_cancel, Circle.coe_one, one_smul]
  · intro h
    rw [h, coe_smul_smul, mul_inv_cancel, Circle.coe_one, one_smul]

theorem mem_ker_iff (g : SU3 × SU2 × Circle) :
    g ∈ smHom.ker ↔
      g.1.1 = ((g.2.2⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∧
        g.2.1.1 = ((g.2.2 ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, smHom_coe]
  change blockMatrix _ _ _ _ = (1 : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℂ) ↔ _
  rw [blockMatrix, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, smul_eq_one_iff,
    smul_eq_one_iff, inv_pow, inv_pow, inv_inv]
  simp

/-- The scalar matrix of a scalar of modulus one. -/
theorem scalar_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n] (c : Circle)
    (hc : c ^ Fintype.card n = 1) :
    (c : ℂ) • (1 : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup c (one_mem _), ?_⟩
  rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Circle.coe_pow, hc, Circle.coe_one]

/-- In the kernel the phase is a sixth root of unity. -/
theorem pow_six_of_mem_ker {g : SU3 × SU2 × Circle} (hg : g ∈ smHom.ker) : g.2.2 ^ 6 = 1 := by
  have hA := (mem_ker_iff g).mp hg
  have hdet : (g.1.1 : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
    ((Matrix.mem_specialUnitaryGroup_iff).mp g.1.2).2
  rw [hA.1, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Circle.coe_pow] at hdet
  have h1 : (g.2.2⁻¹ ^ 2) ^ 3 = (1 : Circle) := Circle.ext (by rw [hdet, Circle.coe_one])
  have h2 : (g.2.2⁻¹ ^ 2) ^ 3 = (g.2.2 ^ 6)⁻¹ := by group
  rw [h2, inv_eq_one] at h1
  exact h1

/-- The phase of an element of the kernel, a sixth root of unity. -/
noncomputable def kerPhase : smHom.ker →* rootsOfUnity 6 Circle :=
  (toUnits.toMonoidHom.comp ((MonoidHom.snd SU2 Circle).comp
    ((MonoidHom.snd SU3 (SU2 × Circle)).comp smHom.ker.subtype))).codRestrict
      (rootsOfUnity 6 Circle) (fun k => by
        rw [mem_rootsOfUnity]
        change (toUnits k.1.2.2) ^ 6 = 1
        rw [← map_pow, pow_six_of_mem_ker k.2, map_one])

theorem kerPhase_coe (k : smHom.ker) : ((kerPhase k : Circleˣ) : Circle) = k.1.2.2 := rfl

theorem kerPhase_injective : Function.Injective kerPhase := by
  intro k k' h
  have hz : k.1.2.2 = k'.1.2.2 := by
    rw [← kerPhase_coe, ← kerPhase_coe, h]
  have hk := (mem_ker_iff k.1).mp k.2
  have hk' := (mem_ker_iff k'.1).mp k'.2
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [hk.1, hk'.1, hz]
  · apply Prod.ext
    · apply Subtype.ext
      rw [hk.2, hk'.2, hz]
    · exact hz

theorem kerPhase_surjective : Function.Surjective kerPhase := by
  intro ζ
  have hζ : ((ζ : Circleˣ) : Circle) ^ 6 = 1 := by
    have h := (mem_rootsOfUnity 6 (ζ : Circleˣ)).mp ζ.2
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  set z : Circle := ((ζ : Circleˣ) : Circle) with hz
  have hA : ((z⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 3) ℂ :=
    scalar_mem_specialUnitaryGroup _ (by
      rw [Fintype.card_fin]
      have h2 : (z⁻¹ ^ 2) ^ 3 = (z ^ 6)⁻¹ := by group
      rw [h2, hζ, inv_one])
  have hB : ((z ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    scalar_mem_specialUnitaryGroup _ (by
      rw [Fintype.card_fin]
      have h2 : (z ^ 3) ^ 2 = z ^ 6 := by group
      rw [h2, hζ])
  refine ⟨⟨(⟨_, hA⟩, ⟨_, hB⟩, z), (mem_ker_iff _).mpr ⟨rfl, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rfl

/-- **The kernel is the group of the sixth roots of unity.** -/
noncomputable def kerEquiv : smHom.ker ≃* rootsOfUnity 6 Circle :=
  MulEquiv.ofBijective kerPhase ⟨kerPhase_injective, kerPhase_surjective⟩

/-- **The kernel has six elements.** -/
theorem card_ker : Nat.card smHom.ker = 6 := by
  rw [Nat.card_congr (kerEquiv.trans (rootsOfUnityCircleEquiv 6)).toEquiv,
    Complex.card_rootsOfUnity]

/-- **The kernel is cyclic.** -/
theorem isCyclic_ker : IsCyclic smHom.ker :=
  isCyclic_of_surjective (kerEquiv.trans (rootsOfUnityCircleEquiv 6)).symm
    (kerEquiv.trans (rootsOfUnityCircleEquiv 6)).symm.surjective

/-! ## Part 4. The range: the block-diagonal subgroup -/

theorem mem_range_iff (U : SU5) :
    U ∈ smHom.range ↔ U.1.toBlocks₁₂ = 0 ∧ U.1.toBlocks₂₁ = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [smHom_coe, blockMatrix]
    exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  · rintro ⟨h12, h21⟩
    set P := U.1.toBlocks₁₁ with hP
    set Q := U.1.toBlocks₂₂ with hQ
    have hU : U.1 = Matrix.fromBlocks P 0 0 Q := by
      rw [← Matrix.fromBlocks_toBlocks U.1, h12, h21]
    have hmem := (Matrix.mem_specialUnitaryGroup_iff).mp U.2
    rw [hU] at hmem
    obtain ⟨hPu, hQu⟩ := fromBlocks_mem_unitaryGroup_iff.mp hmem.1
    have hdet : P.det * Q.det = 1 := by
      have h := hmem.2
      rwa [Matrix.det_fromBlocks_zero₂₁] at h
    have hnorm : ‖P.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hPu)
    let d : Circle := ⟨P.det, mem_sphere_zero_iff_norm.2 hnorm⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective d
    set z : Circle := Circle.exp (θ / 6) with hz
    have hz6 : z ^ 6 = d := by
      rw [hz, ← Circle.exp_nsmul, ← hθ]
      congr 1
      rw [nsmul_eq_mul]
      push_cast
      ring
    have hPdet : P.det = ((z ^ 6 : Circle) : ℂ) := by rw [hz6]
    have hQdet : Q.det = (((z ^ 6)⁻¹ : Circle) : ℂ) := by
      rw [Circle.coe_inv, ← hPdet]
      exact eq_inv_of_mul_eq_one_right hdet
    have hA : ((z⁻¹ ^ 2 : Circle) : ℂ) • P ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨smul_mem_unitaryGroup _ hPu, ?_⟩
      rw [Matrix.det_smul, Fintype.card_fin, hPdet, ← Circle.coe_pow, ← Circle.coe_mul]
      have h2 : (z⁻¹ ^ 2) ^ 3 * z ^ 6 = (1 : Circle) := by group
      rw [h2, Circle.coe_one]
    have hB : ((z ^ 3 : Circle) : ℂ) • Q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨smul_mem_unitaryGroup _ hQu, ?_⟩
      rw [Matrix.det_smul, Fintype.card_fin, hQdet, ← Circle.coe_pow, ← Circle.coe_mul]
      have h2 : (z ^ 3) ^ 2 * (z ^ 6)⁻¹ = (1 : Circle) := by group
      rw [h2, Circle.coe_one]
    refine ⟨(⟨_, hA⟩, ⟨_, hB⟩, z), ?_⟩
    apply Subtype.ext
    rw [smHom_coe, hU, blockMatrix]
    change Matrix.fromBlocks (((z ^ 2 : Circle) : ℂ) • (((z⁻¹ ^ 2 : Circle) : ℂ) • P)) 0 0
      (((z⁻¹ ^ 3 : Circle) : ℂ) • (((z ^ 3 : Circle) : ℂ) • Q)) = _
    rw [coe_smul_smul, coe_smul_smul]
    have h1 : z ^ 2 * z⁻¹ ^ 2 = (1 : Circle) := by group
    have h2 : z⁻¹ ^ 3 * z ^ 3 = (1 : Circle) := by group
    rw [h1, h2, Circle.coe_one, one_smul, one_smul]

/-- **The block-diagonal subgroup `S(U(3) × U(2))` of `SU(5)`**: the matrices of `SU(5)` whose two
off-diagonal blocks vanish. It is a subgroup because it is the range of the homomorphism. -/
noncomputable def blockDiagonal : Subgroup SU5 :=
  smHom.range.copy {U | U.1.toBlocks₁₂ = 0 ∧ U.1.toBlocks₂₁ = 0}
    (Set.ext fun U => (mem_range_iff U).symm)

theorem mem_blockDiagonal (U : SU5) :
    U ∈ blockDiagonal ↔ U.1.toBlocks₁₂ = 0 ∧ U.1.toBlocks₂₁ = 0 := Iff.rfl

theorem blockDiagonal_eq_range : blockDiagonal = smHom.range := Subgroup.copy_eq _ _ _

/-- **THE GROUP OF THE STANDARD MODEL**: the quotient of `SU(3) × SU(2) × U(1)` by the kernel, a
cyclic group of order six, is the block-diagonal subgroup `S(U(3) × U(2))` of `SU(5)`. -/
noncomputable def smQuotientEquiv : (SU3 × SU2 × Circle) ⧸ smHom.ker ≃* blockDiagonal :=
  (QuotientGroup.quotientKerEquivRange smHom).trans
    (MulEquiv.subgroupCongr blockDiagonal_eq_range.symm)

/-! ## Part 5. The same quotient inside the groups of the deleted nodes of `F₄` and `E₈` -/

/-- `SU(3)` on the index `2 + 1`. -/
abbrev SU3' : Type := Matrix.specialUnitaryGroup (Fin 2 ⊕ Fin 1) ℂ

/-- `SU(6)` on the index `5 + 1`. -/
abbrev SU6 : Type := Matrix.specialUnitaryGroup (Fin 5 ⊕ Fin 1) ℂ

/-- A scalar matrix commutes with every matrix. -/
theorem smul_one_mul_comm {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (M : Matrix n n ℂ) :
    M * (c • (1 : Matrix n n ℂ)) = (c • (1 : Matrix n n ℂ)) * M := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- Two scalar matrices on a nonempty index are equal exactly when the scalars are. -/
theorem smul_one_injective {n : Type*} [DecidableEq n] [Nonempty n] {u w : Circle}
    (h : (u : ℂ) • (1 : Matrix n n ℂ) = (w : ℂ) • (1 : Matrix n n ℂ)) : u = w := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have h2 := congrFun (congrFun h i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h2
  exact Circle.ext h2

/-- The block matrix of two scalar blocks is a scalar exactly when the two scalars are it. -/
theorem blockMatrix_one_eq_smul_iff {n m : Type*} [DecidableEq n] [DecidableEq m] [Nonempty n]
    [Nonempty m] (u w c : Circle) :
    blockMatrix (1 : Matrix n n ℂ) (1 : Matrix m m ℂ) u w = (c : ℂ) • 1 ↔ u = c ∧ w = c := by
  rw [blockMatrix, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  simp only [smul_zero, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨smul_one_injective h1, smul_one_injective h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- **The homomorphism into the group of the deleted node of mark `3` of `F₄`**, before the
quotient: `(A, B, z) ↦ (A, diag (z B, z⁻²))`, from `SU(3) × SU(2) × U(1)` to `SU(3) × SU(3)`. -/
noncomputable def f4Hom : SU3 × SU2 × Circle →* SU3 × SU3' where
  toFun g := (g.1, ⟨blockMatrix g.2.1.1 (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2 (g.2.2⁻¹ ^ 2),
    blockMatrix_mem g.2.1.2 (one_mem _) (by
      rw [Fintype.card_fin, Fintype.card_fin]
      group)⟩)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change blockMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
        ((1 : Circle)⁻¹ ^ 2) = 1
      rw [inv_one, one_pow, blockMatrix_one]
  map_mul' g g' := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change blockMatrix (g.2.1.1 * g'.2.1.1) (1 : Matrix (Fin 1) (Fin 1) ℂ) (g.2.2 * g'.2.2)
        ((g.2.2 * g'.2.2)⁻¹ ^ 2) = blockMatrix g.2.1.1 1 g.2.2 (g.2.2⁻¹ ^ 2) *
          blockMatrix g'.2.1.1 1 g'.2.2 (g'.2.2⁻¹ ^ 2)
      rw [blockMatrix_mul, mul_one, mul_inv, mul_pow]

/-- **The homomorphism into the group of the deleted node of mark `6` of `E₈`**, before the
quotient: `(A, B, z) ↦ (A, B, diag (z, z, z, z, z, z⁻⁵))`. -/
noncomputable def e8Hom : SU3 × SU2 × Circle →* SU3 × SU2 × SU6 where
  toFun g := (g.1, g.2.1, ⟨blockMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ)
    (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2 (g.2.2⁻¹ ^ 5),
    blockMatrix_mem (one_mem _) (one_mem _) (by
      rw [Fintype.card_fin, Fintype.card_fin]
      group)⟩)
  map_one' := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Subtype.ext
    change blockMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
      ((1 : Circle)⁻¹ ^ 5) = 1
    rw [inv_one, one_pow, blockMatrix_one]
  map_mul' g g' := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Subtype.ext
    change blockMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (g.2.2 * g'.2.2) ((g.2.2 * g'.2.2)⁻¹ ^ 5) = blockMatrix 1 1 g.2.2 (g.2.2⁻¹ ^ 5) *
        blockMatrix 1 1 g'.2.2 (g'.2.2⁻¹ ^ 5)
    rw [blockMatrix_mul, mul_one, mul_one, mul_inv, mul_pow]

/-- The scalar element of a special unitary group. -/
noncomputable def scalarSU (n : Type*) [Fintype n] [DecidableEq n] (c : Circle)
    (hc : c ^ Fintype.card n = 1) : Matrix.specialUnitaryGroup n ℂ :=
  ⟨(c : ℂ) • 1, scalar_mem_specialUnitaryGroup c hc⟩

/-- **The third roots of unity of `SU(3) × SU(3)`, on the diagonal**: the pairs `(w, w)`. -/
def glueF4 : Subgroup (SU3 × SU3') where
  carrier := {h | ∃ w : Circle, w ^ 3 = 1 ∧ h.1.1 = (w : ℂ) • 1 ∧ h.2.1 = (w : ℂ) • 1}
  one_mem' := ⟨1, one_pow 3, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨w, hw, ha1, ha2⟩ ⟨v, hv, hb1, hb2⟩
    refine ⟨w * v, by rw [mul_pow, hw, hv, one_mul], ?_, ?_⟩
    · change a.1.1 * b.1.1 = _
      rw [ha1, hb1, Matrix.smul_mul, Matrix.one_mul, smul_smul, Circle.coe_mul]
    · change a.2.1 * b.2.1 = _
      rw [ha2, hb2, Matrix.smul_mul, Matrix.one_mul, smul_smul, Circle.coe_mul]
  inv_mem' := by
    rintro a ⟨w, hw, ha1, ha2⟩
    have hw' : w⁻¹ ^ 3 = 1 := by rw [inv_pow, hw, inv_one]
    have hinv : a⁻¹ = (scalarSU (Fin 3) w⁻¹ (by rw [Fintype.card_fin]; exact hw'),
        scalarSU (Fin 2 ⊕ Fin 1) w⁻¹ (by simpa using hw')) := by
      apply inv_eq_of_mul_eq_one_right
      apply Prod.ext
      · apply Subtype.ext
        change a.1.1 * ((w⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1
        rw [ha1, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul, mul_inv_cancel, Circle.coe_one,
          one_smul]
      · apply Subtype.ext
        change a.2.1 * ((w⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ) = 1
        rw [ha2, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul, mul_inv_cancel, Circle.coe_one,
          one_smul]
    rw [hinv]
    exact ⟨w⁻¹, hw', rfl, rfl⟩

instance glueF4_normal : glueF4.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨w, hw, hn1, hn2⟩ := hn
  have hcomm : g * n = n * g := by
    apply Prod.ext
    · apply Subtype.ext
      change g.1.1 * n.1.1 = n.1.1 * g.1.1
      rw [hn1, smul_one_mul_comm]
    · apply Subtype.ext
      change g.2.1 * n.2.1 = n.2.1 * g.2.1
      rw [hn2, smul_one_mul_comm]
  rw [hcomm, mul_inv_cancel_right]
  exact ⟨w, hw, hn1, hn2⟩

/-- **The sixth roots of unity of `SU(3) × SU(2) × SU(6)`**: the triples `(u⁻², u³, u)`. -/
def glueE8 : Subgroup (SU3 × SU2 × SU6) where
  carrier := {h | ∃ u : Circle, u ^ 6 = 1 ∧ h.1.1 = ((u⁻¹ ^ 2 : Circle) : ℂ) • 1 ∧
    h.2.1.1 = ((u ^ 3 : Circle) : ℂ) • 1 ∧ h.2.2.1 = (u : ℂ) • 1}
  one_mem' := ⟨1, one_pow 6, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ha1, ha2, ha3⟩ ⟨v, hv, hb1, hb2, hb3⟩
    refine ⟨u * v, by rw [mul_pow, hu, hv, one_mul], ?_, ?_, ?_⟩
    · change a.1.1 * b.1.1 = _
      rw [ha1, hb1, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul, mul_inv, mul_pow]
    · change a.2.1.1 * b.2.1.1 = _
      rw [ha2, hb2, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul, mul_pow]
    · change a.2.2.1 * b.2.2.1 = _
      rw [ha3, hb3, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul]
  inv_mem' := by
    rintro a ⟨u, hu, ha1, ha2, ha3⟩
    have hu' : u⁻¹ ^ 6 = 1 := by rw [inv_pow, hu, inv_one]
    have h3 : ((u⁻¹)⁻¹ ^ 2) ^ 3 = (1 : Circle) := by
      rw [inv_inv, ← pow_mul]
      exact hu
    have h2 : (u⁻¹ ^ 3) ^ 2 = (1 : Circle) := by
      rw [← pow_mul]
      exact hu'
    have hinv : a⁻¹ = (scalarSU (Fin 3) ((u⁻¹)⁻¹ ^ 2) (by rw [Fintype.card_fin]; exact h3),
        scalarSU (Fin 2) (u⁻¹ ^ 3) (by rw [Fintype.card_fin]; exact h2),
        scalarSU (Fin 5 ⊕ Fin 1) u⁻¹ (by simpa using hu')) := by
      apply inv_eq_of_mul_eq_one_right
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Subtype.ext
        change a.1.1 * (((u⁻¹)⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1
        rw [ha1, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul]
        have h : u⁻¹ ^ 2 * (u⁻¹)⁻¹ ^ 2 = (1 : Circle) := by group
        rw [h, Circle.coe_one, one_smul]
      · apply Subtype.ext
        change a.2.1.1 * ((u⁻¹ ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
        rw [ha2, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul]
        have h : u ^ 3 * u⁻¹ ^ 3 = (1 : Circle) := by group
        rw [h, Circle.coe_one, one_smul]
      · apply Subtype.ext
        change a.2.2.1 * ((u⁻¹ : Circle) : ℂ) • (1 : Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) ℂ) = 1
        rw [ha3, Matrix.smul_mul, Matrix.one_mul, coe_smul_smul, mul_inv_cancel, Circle.coe_one,
          one_smul]
    rw [hinv]
    exact ⟨u⁻¹, hu', rfl, rfl, rfl⟩

instance glueE8_normal : glueE8.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨u, hu, hn1, hn2, hn3⟩ := hn
  have hcomm : g * n = n * g := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext
      change g.1.1 * n.1.1 = n.1.1 * g.1.1
      rw [hn1, smul_one_mul_comm]
    · apply Subtype.ext
      change g.2.1.1 * n.2.1.1 = n.2.1.1 * g.2.1.1
      rw [hn2, smul_one_mul_comm]
    · apply Subtype.ext
      change g.2.2.1 * n.2.2.1 = n.2.2.1 * g.2.2.1
      rw [hn3, smul_one_mul_comm]
  rw [hcomm, mul_inv_cancel_right]
  exact ⟨u, hu, hn1, hn2, hn3⟩

/-- **G3-d1: the elements that `f4Hom` carries into the diagonal third roots of unity are the
kernel of `smHom`.** -/
theorem f4Hom_mem_glue_iff (g : SU3 × SU2 × Circle) : f4Hom g ∈ glueF4 ↔ g ∈ smHom.ker := by
  rw [mem_ker_iff]
  constructor
  · rintro ⟨w, -, hA, hB⟩
    change blockMatrix g.2.1.1 (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2 (g.2.2⁻¹ ^ 2) = (w : ℂ) • 1
      at hB
    change g.1.1 = (w : ℂ) • 1 at hA
    rw [blockMatrix, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj] at hB
    obtain ⟨hB1, -, -, hB2⟩ := hB
    have hw : g.2.2⁻¹ ^ 2 = w := smul_one_injective hB2
    have hBs : g.2.1.1 = ((g.2.2⁻¹ ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h : ((g.2.2⁻¹ : Circle) : ℂ) • ((g.2.2 : ℂ) • (g.2.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((g.2.2⁻¹ : Circle) : ℂ) • ((w : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hB1]
      rw [coe_smul_smul, coe_smul_smul, inv_mul_cancel, Circle.coe_one, one_smul, ← hw] at h
      rw [h, ← pow_succ']
    have hdet : (g.2.1.1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      ((Matrix.mem_specialUnitaryGroup_iff).mp g.2.1.2).2
    rw [hBs, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Circle.coe_pow]
      at hdet
    have h6 : g.2.2 ^ 6 = 1 := by
      have h1 : (g.2.2⁻¹ ^ 3) ^ 2 = (1 : Circle) := Circle.ext (by rw [hdet, Circle.coe_one])
      have h2 : (g.2.2⁻¹ ^ 3) ^ 2 = (g.2.2 ^ 6)⁻¹ := by group
      rw [h2, inv_eq_one] at h1
      exact h1
    refine ⟨by rw [hA, hw], ?_⟩
    rw [hBs]
    congr 2
    have h3 : g.2.2⁻¹ ^ 3 * g.2.2 ^ 6 = g.2.2 ^ 3 := by group
    rw [← h3, h6, mul_one]
  · rintro ⟨hA, hB⟩
    have h6 : g.2.2 ^ 6 = 1 := pow_six_of_mem_ker ((mem_ker_iff g).mpr ⟨hA, hB⟩)
    refine ⟨g.2.2⁻¹ ^ 2, ?_, hA, ?_⟩
    · have h : (g.2.2⁻¹ ^ 2) ^ 3 = (g.2.2 ^ 6)⁻¹ := by group
      rw [h, h6, inv_one]
    · change blockMatrix g.2.1.1 (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2 (g.2.2⁻¹ ^ 2) = _
      rw [hB, blockMatrix, coe_smul_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      have h4 : g.2.2 * g.2.2 ^ 3 = g.2.2⁻¹ ^ 2 := by
        have h : g.2.2 * g.2.2 ^ 3 = g.2.2⁻¹ ^ 2 * g.2.2 ^ 6 := by group
        rw [h, h6, mul_one]
      rw [h4]
      simp only [smul_zero]

/-- **G3-d2: the elements that `e8Hom` carries into the sixth roots of unity are the kernel of
`smHom`.** -/
theorem e8Hom_mem_glue_iff (g : SU3 × SU2 × Circle) : e8Hom g ∈ glueE8 ↔ g ∈ smHom.ker := by
  constructor
  · rintro ⟨u, -, hA, hB, hC⟩
    change g.1.1 = ((u⁻¹ ^ 2 : Circle) : ℂ) • 1 at hA
    change g.2.1.1 = ((u ^ 3 : Circle) : ℂ) • 1 at hB
    change blockMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2
      (g.2.2⁻¹ ^ 5) = (u : ℂ) • 1 at hC
    obtain ⟨hz, -⟩ := (blockMatrix_one_eq_smul_iff _ _ _).mp hC
    rw [mem_ker_iff, hz]
    exact ⟨hA, hB⟩
  · intro hg
    have h6 : g.2.2 ^ 6 = 1 := pow_six_of_mem_ker hg
    obtain ⟨hA, hB⟩ := (mem_ker_iff g).mp hg
    refine ⟨g.2.2, h6, hA, hB, ?_⟩
    change blockMatrix (1 : Matrix (Fin 5) (Fin 5) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) g.2.2
      (g.2.2⁻¹ ^ 5) = _
    refine (blockMatrix_one_eq_smul_iff _ _ _).mpr ⟨rfl, ?_⟩
    have h : g.2.2⁻¹ ^ 5 = g.2.2 * (g.2.2 ^ 6)⁻¹ := by group
    rw [h, h6, inv_one, mul_one]

/-- The quotient by the six into the group of the deleted node of mark `3` of `F₄`. -/
noncomputable def smIntoF4 : (SU3 × SU2 × Circle) ⧸ smHom.ker →* (SU3 × SU3') ⧸ glueF4 :=
  QuotientGroup.map smHom.ker glueF4 f4Hom
    (show smHom.ker ≤ glueF4.comap f4Hom from fun g hg ↦ (f4Hom_mem_glue_iff g).mpr hg)

/-- The quotient by the six into the group of the deleted node of mark `6` of `E₈`. -/
noncomputable def smIntoE8 : (SU3 × SU2 × Circle) ⧸ smHom.ker →* (SU3 × SU2 × SU6) ⧸ glueE8 :=
  QuotientGroup.map smHom.ker glueE8 e8Hom
    (show smHom.ker ≤ glueE8.comap e8Hom from fun g hg ↦ (e8Hom_mem_glue_iff g).mpr hg)

theorem smIntoF4_injective : Function.Injective smIntoF4 := by
  rw [injective_iff_map_eq_one]
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro h
    rw [smIntoF4, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at h
    exact (QuotientGroup.eq_one_iff g).mpr ((f4Hom_mem_glue_iff g).mp h)

theorem smIntoE8_injective : Function.Injective smIntoE8 := by
  rw [injective_iff_map_eq_one]
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    intro h
    rw [smIntoE8, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at h
    exact (QuotientGroup.eq_one_iff g).mpr ((e8Hom_mem_glue_iff g).mp h)

/-- **G3-d: THE GROUP OF THE STANDARD MODEL INSIDE THE GROUPS OF THE DELETED NODES OF `F₄` AND
`E₈`.** The block-diagonal subgroup `S(U(3) × U(2))` of `SU(5)`, which is the quotient of
`SU(3) × SU(2) × U(1)` by the six, has an injective homomorphism into `(SU(3) × SU(3)) / μ₃` and an
injective homomorphism into `(SU(3) × SU(2) × SU(6)) / μ₆`. -/
theorem standardModel_in_deletedNodeGroups :
    (∃ f : blockDiagonal →* (SU3 × SU3') ⧸ glueF4, Function.Injective f) ∧
      ∃ f : blockDiagonal →* (SU3 × SU2 × SU6) ⧸ glueE8, Function.Injective f :=
  ⟨⟨smIntoF4.comp smQuotientEquiv.symm.toMonoidHom,
      smIntoF4_injective.comp smQuotientEquiv.symm.injective⟩,
    ⟨smIntoE8.comp smQuotientEquiv.symm.toMonoidHom,
      smIntoE8_injective.comp smQuotientEquiv.symm.injective⟩⟩

/-! ## Part 6. The same quotient inside the compact group `F₄` of the library -/

noncomputable section F4

open Aperanton.ExceptionalCompactLieGroups4D
open scoped Kronecker

/-! ### Matrices of Gaussian integers -/

/-- The complex matrix `R + i I` of two integer matrices. -/
def gz {m n : Type*} (R I : Matrix m n ℤ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ ((R i j : ℤ) : ℂ) + Complex.I * ((I i j : ℤ) : ℂ)

theorem gz_apply {m n : Type*} (R I : Matrix m n ℤ) (i : m) (j : n) :
    gz R I i j = ((R i j : ℤ) : ℂ) + Complex.I * ((I i j : ℤ) : ℂ) := rfl

theorem gz_mul {l m n : Type*} [Fintype m] (R₁ I₁ : Matrix l m ℤ) (R₂ I₂ : Matrix m n ℤ) :
    gz R₁ I₁ * gz R₂ I₂ = gz (R₁ * R₂ - I₁ * I₂) (R₁ * I₂ + I₁ * R₂) := by
  ext i j
  have h : ∀ k,
      ((R₁ i k : ℂ) + Complex.I * (I₁ i k : ℂ)) * ((R₂ k j : ℂ) + Complex.I * (I₂ k j : ℂ))
      = ((R₁ i k : ℂ) * (R₂ k j : ℂ) - (I₁ i k : ℂ) * (I₂ k j : ℂ))
        + Complex.I * ((R₁ i k : ℂ) * (I₂ k j : ℂ) + (I₁ i k : ℂ) * (R₂ k j : ℂ)) := fun k ↦ by
    linear_combination ((I₁ i k : ℂ) * (I₂ k j : ℂ)) * Complex.I_mul_I
  simp only [gz_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, h, Int.cast_sum,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_add]

theorem gz_zero_right {m n : Type*} (R : Matrix m n ℤ) :
    gz R 0 = R.map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [gz_apply]

theorem gz_map_conj {m n : Type*} (R I : Matrix m n ℤ) :
    (gz R I).map (starRingEnd ℂ) = gz R (-I) := by
  ext i j; simp [gz_apply]

theorem gz_conjTranspose {m n : Type*} (R I : Matrix m n ℤ) : (gz R I)ᴴ = gz Rᵀ (-Iᵀ) := by
  ext i j; simp [gz_apply, Matrix.conjTranspose_apply]

theorem gz_add {m n : Type*} (R I R' I' : Matrix m n ℤ) :
    gz R I + gz R' I' = gz (R + R') (I + I') := by
  ext i j; simp [gz_apply]; ring

theorem gz_one {n : Type*} [DecidableEq n] : gz (1 : Matrix n n ℤ) 0 = 1 := by
  ext i j
  simp only [gz_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem gz_zero {m n : Type*} : gz (0 : Matrix m n ℤ) 0 = 0 := by
  ext i j; simp [gz_apply]

theorem gz_smul_one {n : Type*} [DecidableEq n] (a b : ℤ) :
    gz (a • (1 : Matrix n n ℤ)) (b • 1) = ((a : ℂ) + Complex.I * (b : ℂ)) • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [gz_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem gz_sub_smul_one {n : Type*} [DecidableEq n] (R I : Matrix n n ℤ) (a b : ℤ) :
    gz (R - a • 1) (I - b • 1) = gz R I - ((a : ℂ) + Complex.I * (b : ℂ)) • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [gz_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem gz_kronecker_one {m n : Type*} [DecidableEq n] (R I : Matrix m m ℤ) :
    gz (R ⊗ₖ (1 : Matrix n n ℤ)) (I ⊗ₖ (1 : Matrix n n ℤ)) = gz R I ⊗ₖ (1 : Matrix n n ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l <;> simp [gz_apply, Matrix.kroneckerMap_apply, h]

theorem gz_one_kronecker {m n : Type*} [DecidableEq m] (R I : Matrix n n ℤ) :
    gz ((1 : Matrix m m ℤ) ⊗ₖ R) ((1 : Matrix m m ℤ) ⊗ₖ I) = (1 : Matrix m m ℂ) ⊗ₖ gz R I := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : i = j <;> simp [gz_apply, Matrix.kroneckerMap_apply, h]

/-- `G (R + i I) = (R + i I) (A + i B)`, in integers, row by row. -/
def Intertwines {n : Type*} [Fintype n] (G : Matrix (Fin 26) (Fin 26) ℤ)
    (R I : Matrix (Fin 26) n ℤ) (A B : Matrix n n ℤ) : Prop :=
  (∀ i : Fin 26, (fun j ↦ (G * R) i j) = fun j ↦ (R * A - I * B) i j) ∧
    ∀ i : Fin 26, (fun j ↦ (G * I) i j) = fun j ↦ (R * B + I * A) i j

instance {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix (Fin 26) (Fin 26) ℤ)
    (R I : Matrix (Fin 26) n ℤ) (A B : Matrix n n ℤ) : Decidable (Intertwines G R I A B) := by
  unfold Intertwines; infer_instance

theorem Intertwines.gz_mul_eq {n : Type*} [Fintype n] {G : Matrix (Fin 26) (Fin 26) ℤ}
    {R I : Matrix (Fin 26) n ℤ} {A B : Matrix n n ℤ} (h : Intertwines G R I A B) :
    G.map (Int.cast : ℤ → ℂ) * gz R I = gz R I * gz A B := by
  have h1 : G * R = R * A - I * B := Matrix.ext fun i j ↦ congrFun (h.1 i) j
  have h2 : G * I = R * B + I * A := Matrix.ext fun i j ↦ congrFun (h.2 i) j
  rw [← gz_zero_right, gz_mul, gz_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero, add_zero, h1, h2]

/-! ### The conjugation by a matrix `W` with `Wᴴ W = 2` and `W Wᴴ = 2` -/

section Conj

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- `m ↦ (1/2) W m Wᴴ`. -/
def conjBy (W : Matrix (Fin n) κ ℂ) (m : Matrix κ κ ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2⁻¹ : ℂ) • (W * m * Wᴴ)

variable {W : Matrix (Fin n) κ ℂ}

theorem conjBy_mul (h1 : Wᴴ * W = (2 : ℂ) • (1 : Matrix κ κ ℂ)) (a b : Matrix κ κ ℂ) :
    conjBy W (a * b) = conjBy W a * conjBy W b := by
  have h : W * a * Wᴴ * (W * b * Wᴴ) = (2 : ℂ) • (W * (a * b) * Wᴴ) := by
    calc W * a * Wᴴ * (W * b * Wᴴ) = W * a * (Wᴴ * W) * (b * Wᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (2 : ℂ) • (W * (a * b) * Wᴴ) := by
          rw [h1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  unfold conjBy
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  norm_num

theorem conjBy_one (h2 : W * Wᴴ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    conjBy W 1 = 1 := by
  unfold conjBy; rw [Matrix.mul_one, h2, smul_smul]; norm_num

omit [DecidableEq κ] in
theorem conjBy_add (a b : Matrix κ κ ℂ) : conjBy W (a + b) = conjBy W a + conjBy W b := by
  unfold conjBy; rw [Matrix.mul_add, Matrix.add_mul, smul_add]

omit [DecidableEq κ] in
theorem conjBy_zero : conjBy W (0 : Matrix κ κ ℂ) = 0 := by
  unfold conjBy; simp

theorem conjBy_mul_self (h1 : Wᴴ * W = (2 : ℂ) • (1 : Matrix κ κ ℂ)) (m : Matrix κ κ ℂ) :
    conjBy W m * W = W * m := by
  unfold conjBy
  rw [Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

omit [DecidableEq κ] in
theorem eq_conjBy_of_mul_eq (h2 : W * Wᴴ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
    {M : Matrix (Fin n) (Fin n) ℂ} {m : Matrix κ κ ℂ} (h : M * W = W * m) : M = conjBy W m := by
  unfold conjBy
  rw [← h, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

theorem conjBy_injective (h1 : Wᴴ * W = (2 : ℂ) • (1 : Matrix κ κ ℂ)) :
    Function.Injective (conjBy W) := by
  intro a b hab
  have h : ∀ m : Matrix κ κ ℂ, Wᴴ * conjBy W m * W = (2 : ℂ) • m := fun m ↦ by
    rw [Matrix.mul_assoc, conjBy_mul_self h1, ← Matrix.mul_assoc, h1, Matrix.smul_mul,
      Matrix.one_mul]
  have h' := h a
  rw [hab, h b] at h'
  exact (smul_right_injective _ (two_ne_zero' ℂ)) h'.symm

end Conj

/-! ### Exponentials of blocks -/

section Exp

open scoped Matrix.Norms.Operator in
private theorem conjBy_exp_aux {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {W : Matrix (Fin n) κ ℂ} (h1 : Wᴴ * W = (2 : ℂ) • (1 : Matrix κ κ ℂ))
    (h2 : W * Wᴴ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (m : Matrix κ κ ℂ) :
    conjBy W (NormedSpace.exp m) = NormedSpace.exp (conjBy W m) := by
  let f : Matrix κ κ ℂ →+* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := conjBy W
      map_one' := conjBy_one h2
      map_mul' := conjBy_mul h1
      map_zero' := conjBy_zero
      map_add' := conjBy_add }
  have hf : Continuous f := by
    change Continuous fun m : Matrix κ κ ℂ ↦ (2⁻¹ : ℂ) • (W * m * Wᴴ)
    fun_prop
  exact NormedSpace.map_exp f hf m

/-- The conjugation commutes with the exponential. -/
theorem conjBy_exp {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {W : Matrix (Fin n) κ ℂ} (h1 : Wᴴ * W = (2 : ℂ) • (1 : Matrix κ κ ℂ))
    (h2 : W * Wᴴ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (m : Matrix κ κ ℂ) :
    conjBy W (NormedSpace.exp m) = NormedSpace.exp (conjBy W m) :=
  conjBy_exp_aux h1 h2 m

open scoped Matrix.Norms.Operator in
private theorem exp_fromBlocks_diag_aux {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (a : Matrix α α ℂ) (d : Matrix β β ℂ) :
    NormedSpace.exp (fromBlocks a 0 0 d)
      = fromBlocks (NormedSpace.exp a) 0 0 (NormedSpace.exp d) := by
  let f : Matrix α α ℂ × Matrix β β ℂ →+* Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    { toFun := fun p ↦ fromBlocks p.1 0 0 p.2
      map_one' := fromBlocks_one
      map_mul' := fun p q ↦ by simp [fromBlocks_multiply]
      map_zero' := by simp
      map_add' := fun p q ↦ by simp [fromBlocks_add] }
  have hf : Continuous f := by
    change Continuous fun p : Matrix α α ℂ × Matrix β β ℂ ↦ fromBlocks p.1 0 0 p.2
    fun_prop
  have h := NormedSpace.map_exp f hf (a, d)
  have he : NormedSpace.exp (a, d) = (NormedSpace.exp a, NormedSpace.exp d) :=
    Prod.ext (Prod.fst_exp _) (Prod.snd_exp _)
  exact h.symm.trans (congrArg f he)

/-- The exponential of a block-diagonal matrix. -/
theorem exp_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (a : Matrix α α ℂ) (d : Matrix β β ℂ) :
    NormedSpace.exp (fromBlocks a 0 0 d)
      = fromBlocks (NormedSpace.exp a) 0 0 (NormedSpace.exp d) :=
  exp_fromBlocks_diag_aux a d

open scoped Matrix.Norms.Operator in
private theorem exp_kronecker_one_aux {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : Matrix α α ℂ) :
    NormedSpace.exp (X ⊗ₖ (1 : Matrix β β ℂ)) = NormedSpace.exp X ⊗ₖ (1 : Matrix β β ℂ) := by
  let f : Matrix α α ℂ →+* Matrix (α × β) (α × β) ℂ :=
    { toFun := fun X ↦ X ⊗ₖ (1 : Matrix β β ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun X Y ↦ Matrix.add_kronecker _ _ _ }
  have hf : Continuous f := by
    change Continuous fun X : Matrix α α ℂ ↦ X ⊗ₖ (1 : Matrix β β ℂ)
    exact continuous_matrix fun i j ↦ (continuous_id.matrix_elem i.1 j.1).mul continuous_const
  exact (NormedSpace.map_exp f hf X).symm

/-- `exp (X ⊗ 1) = exp X ⊗ 1`. -/
theorem exp_kronecker_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (X : Matrix α α ℂ) :
    NormedSpace.exp (X ⊗ₖ (1 : Matrix β β ℂ)) = NormedSpace.exp X ⊗ₖ (1 : Matrix β β ℂ) :=
  exp_kronecker_one_aux X

open scoped Matrix.Norms.Operator in
private theorem exp_one_kronecker_aux {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (Y : Matrix β β ℂ) :
    NormedSpace.exp ((1 : Matrix α α ℂ) ⊗ₖ Y) = (1 : Matrix α α ℂ) ⊗ₖ NormedSpace.exp Y := by
  let f : Matrix β β ℂ →+* Matrix (α × β) (α × β) ℂ :=
    { toFun := fun Y ↦ (1 : Matrix α α ℂ) ⊗ₖ Y
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun X Y ↦ by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun X Y ↦ Matrix.kronecker_add _ _ _ }
  have hf : Continuous f := by
    change Continuous fun Y : Matrix β β ℂ ↦ (1 : Matrix α α ℂ) ⊗ₖ Y
    exact continuous_matrix fun i j ↦ continuous_const.mul (continuous_id.matrix_elem i.2 j.2)
  exact (NormedSpace.map_exp f hf Y).symm

/-- `exp (1 ⊗ Y) = 1 ⊗ exp Y`. -/
theorem exp_one_kronecker {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (Y : Matrix β β ℂ) :
    NormedSpace.exp ((1 : Matrix α α ℂ) ⊗ₖ Y) = (1 : Matrix α α ℂ) ⊗ₖ NormedSpace.exp Y :=
  exp_one_kronecker_aux Y

/-- The exponential commutes with the conjugation of the entries. -/
theorem exp_map_conj {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    NormedSpace.exp (X.map (starRingEnd ℂ)) = (NormedSpace.exp X).map (starRingEnd ℂ) := by
  have h : ∀ M : Matrix α α ℂ, M.map (starRingEnd ℂ) = (Mᴴ)ᵀ := fun M ↦ by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [h, Matrix.exp_transpose, Matrix.exp_conjTranspose, ← h]

/-- The exponential of a scalar matrix. -/
theorem exp_smul_one {α : Type*} [Fintype α] [DecidableEq α] (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix α α ℂ)) = Complex.exp c • (1 : Matrix α α ℂ) := by
  have h : c • (1 : Matrix α α ℂ) = Matrix.diagonal fun _ ↦ c := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, Matrix.exp_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- The exponential of a matrix less a scalar. -/
theorem exp_sub_smul_one {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) (c : ℂ) :
    NormedSpace.exp (X - c • (1 : Matrix α α ℂ)) = Complex.exp (-c) • NormedSpace.exp X := by
  have hc : Commute X ((-c) • (1 : Matrix α α ℂ)) := by
    rw [Commute, SemiconjBy]; simp
  rw [sub_eq_add_neg, ← neg_smul, Matrix.exp_add_of_commute _ _ hc, exp_smul_one]
  simp

end Exp

/-! ### Unitary matrices as exponentials -/

section L2

open scoped Matrix.Norms.L2Operator

private theorem exists_skewHermitian_exp_eq_aux {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∃ L : Matrix n n ℂ, Lᴴ = -L ∧ NormedSpace.exp L = U := by
  have hN : IsStarNormal U := by
    constructor
    have h1 : star U * U = 1 := (Unitary.mem_iff.mp hU).1
    have h2 : U * star U = 1 := (Unitary.mem_iff.mp hU).2
    rw [Commute, SemiconjBy, h1, h2]
  have hfin : (spectrum ℂ U).Finite := Matrix.finite_spectrum U
  have hcont : ∀ f : ℂ → ℂ, ContinuousOn f (spectrum ℂ U) := fun f ↦ hfin.continuousOn f
  have hsph : spectrum ℂ U ⊆ Metric.sphere 0 1 := spectrum.subset_circle_of_unitary hU
  refine ⟨cfc (fun z : ℂ ↦ Complex.log z) U, ?_, ?_⟩
  · change star (cfc (fun z : ℂ ↦ Complex.log z) U) = _
    rw [← cfc_star, ← cfc_neg]
    refine cfc_congr fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using hsph hz
    change (starRingEnd ℂ) (Complex.log z) = -Complex.log z
    apply Complex.ext
    · simp [Complex.log_re, hz1]
    · simp
  · have hL : IsStarNormal (cfc (fun z : ℂ ↦ Complex.log z) U) := cfc_predicate _ _
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := cfc (fun z : ℂ ↦ Complex.log z) U) hL,
      ← cfc_comp Complex.exp (fun z : ℂ ↦ Complex.log z) U hN
        ((hfin.image _).continuousOn _) (hcont _)]
    conv_rhs => rw [← cfc_id ℂ U hN]
    refine cfc_congr fun z hz ↦ ?_
    have hz1 : ‖z‖ = 1 := by simpa using hsph hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz1
    simp [Complex.exp_log hz0]

end L2

/-- **Every unitary matrix is the exponential of a skew-Hermitian matrix**: the logarithm of the
functional calculus, continuous on a finite spectrum. -/
theorem exists_skewHermitian_exp_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ∃ L : Matrix n n ℂ, Lᴴ = -L ∧ NormedSpace.exp L = U :=
  exists_skewHermitian_exp_eq_aux U hU

/-- **G3-e1.** Every element of `SU(n)` is a product of two exponentials of skew-Hermitian
matrices of trace zero. -/
theorem exists_exp_mul_exp_of_mem_specialUnitaryGroup {n : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    ∃ X Y : Matrix (Fin n) (Fin n) ℂ, Xᴴ = -X ∧ X.trace = 0 ∧ Yᴴ = -Y ∧ Y.trace = 0 ∧
      U = NormedSpace.exp X * NormedSpace.exp Y := by
  obtain ⟨hUu, hUd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  obtain ⟨L, hL, hLU⟩ := exists_skewHermitian_exp_eq U hUu
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  set c : ℂ := L.trace / n with hc
  have htr : (starRingEnd ℂ) L.trace = -L.trace := by
    have h := congrArg Matrix.trace hL
    rwa [Matrix.trace_conjTranspose, Matrix.trace_neg] at h
  have hcc : (starRingEnd ℂ) c = -c := by
    rw [hc, map_div₀, htr, Complex.conj_natCast, neg_div]
  have hXtr : (L - c • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hc, smul_eq_mul]
    field_simp
    ring
  have hX : NormedSpace.exp (L - c • (1 : Matrix (Fin n) (Fin n) ℂ))
      = Complex.exp (-c) • NormedSpace.exp L := exp_sub_smul_one L c
  have hpow : Complex.exp c ^ n = 1 := by
    have h1 : NormedSpace.exp L
        = Complex.exp c • NormedSpace.exp (L - c • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [hX, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    have h2 := congrArg Matrix.det h1
    rw [hLU, hUd, Matrix.det_smul, Fintype.card_fin, det_exp_eq_one_of_trace_eq_zero hXtr,
      mul_one] at h2
    exact h2.symm
  have hexp0 : Complex.exp (c - n * c) = Complex.exp c := by
    rw [Complex.exp_sub, Complex.exp_nat_mul, hpow, div_one]
  refine ⟨L - c • 1, Matrix.diagonal fun j : Fin n ↦ if j = 0 then c - n * c else c,
    ?_, hXtr, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hL]
    change -L - (starRingEnd ℂ) c • (1 : Matrix (Fin n) (Fin n) ℂ) = _
    rw [hcc, neg_smul]; abel
  · have hstar : (star fun j : Fin n ↦ if j = 0 then c - n * c else c)
        = fun j ↦ -(if j = 0 then c - n * c else c) := by
      funext j
      change (starRingEnd ℂ) (if j = 0 then c - n * c else c) = -(if j = 0 then c - n * c else c)
      split_ifs
      · rw [map_sub, map_mul, hcc, Complex.conj_natCast]; ring
      · exact hcc
    rw [Matrix.diagonal_conjTranspose, hstar]
    exact (Matrix.diagonal_neg _).symm
  · rw [Matrix.trace_diagonal]
    have h : ∀ j : Fin n, (if j = 0 then c - n * c else c) = c - if j = 0 then n * c else 0 :=
      fun j ↦ by split_ifs <;> simp
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, sub_self]
  · have hY : NormedSpace.exp (Matrix.diagonal fun j : Fin n ↦ if j = 0 then c - n * c else c)
        = Complex.exp c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.exp_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, hi, hexp0]
        · simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, hi]
      · simp [hij]
    rw [hX, hY, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_smul, hLU]

/-! ### The tables and their certificates -/

/-- A sparse integer matrix: the sum of the values of the list at the keys of a row and of a
column. -/
def sparseInt {m n : Type*} (r : m → ℕ) (c : n → ℕ) (l : List (ℕ × ℕ × ℤ)) : Matrix m n ℤ :=
  Matrix.of fun i j ↦ ((l.filter fun t ↦ t.1 == r i && t.2.1 == c j).map fun t ↦ t.2.2).sum

/-- The key of a column of a Kronecker block. -/
def pairKey {n : ℕ} (c : Fin n × Fin 2) : ℕ := 2 * c.1.val + c.2.val

/-- The twelve generators, as signed pairs `(p, q, c)`: the element `∑ c • f4Spin9Gen p q`. The
first nine are the images of `i E_jj`, `E_jk - E_kj`, `i (E_jk + E_kj)` of `𝔲(3)`; the last three of
`i σ_z`, `i σ_y`, `i σ_x` of `𝔰𝔲(2)`. -/
def genPairs : Fin 12 → List (Fin 9 × Fin 9 × ℤ) :=
  ![[(0, 5, -1)],
    [(1, 4, 1)],
    [(2, 3, 1)],
    [(0, 1, 1), (4, 5, 1)],
    [(0, 2, 1), (3, 5, 1)],
    [(1, 2, 1), (3, 4, -1)],
    [(0, 4, 1), (1, 5, -1)],
    [(0, 3, 1), (2, 5, -1)],
    [(1, 3, 1), (2, 4, 1)],
    [(6, 7, -2)],
    [(7, 8, -2)],
    [(6, 8, 2)]]

/-- The real parts of the columns of the three vectors `v - i J v` of the six of `𝔰𝔬(6)`. -/
def wVr : Matrix (Fin 26) (Fin 3) ℤ := sparseInt Fin.val Fin.val [(0, 0, 1), (2, 1, 1), (3, 2, 1)]

/-- The imaginary parts of the columns of the three vectors `v - i J v` of the six of `𝔰𝔬(6)`. -/
def wVi : Matrix (Fin 26) (Fin 3) ℤ := sparseInt Fin.val Fin.val [(4, 2, 1), (5, 1, 1), (6, 0, -1)]

/-- The real parts of the columns of the six spinors of `ℂ³ ⊗ ℂ²`. -/
def wSr : Matrix (Fin 26) (Fin 3 × Fin 2) ℤ := sparseInt Fin.val pairKey [(12, 0, 1), (13, 1, 1),
  (14, 2, 1), (15, 3, 1), (16, 4, 1), (17, 5, 1)]

/-- The imaginary parts of the columns of the six spinors of `ℂ³ ⊗ ℂ²`. -/
def wSi : Matrix (Fin 26) (Fin 3 × Fin 2) ℤ := sparseInt Fin.val pairKey [(18, 4, 1), (19, 5, 1),
  (20, 2, 1), (21, 3, 1), (22, 0, -1), (23, 1, -1)]

/-- The real parts of the columns of the two spinors of the line. -/
def wLr : Matrix (Fin 26) (Fin 2) ℤ := sparseInt Fin.val Fin.val [(10, 0, 1), (11, 1, 1)]

/-- The imaginary parts of the columns of the two spinors of the line. -/
def wLi : Matrix (Fin 26) (Fin 2) ℤ := sparseInt Fin.val Fin.val [(24, 0, 1), (25, 1, 1)]

/-- The real parts of the columns of the four vectors of `j6Elem` and the three of `𝔰𝔬(3)`. -/
def wQr : Matrix (Fin 26) (Fin 2 × Fin 2) ℤ := sparseInt Fin.val pairKey [(1, 0, 1), (1, 3, 1),
  (7, 1, -1), (7, 2, 1)]

/-- The imaginary parts of the columns of the four vectors of `j6Elem` and the three of `𝔰𝔬(3)`. -/
def wQi : Matrix (Fin 26) (Fin 2 × Fin 2) ℤ := sparseInt Fin.val pairKey [(8, 1, 1), (8, 2, 1),
  (9, 0, 1), (9, 3, -1)]

/-- The real parts of four times the nine generators of `𝔲(3)`. -/
def uGenRe : Fin 9 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 4, 0; -4, 0, 0; 0, 0, 0],
    !![0, 0, 4; 0, 0, 0; -4, 0, 0],
    !![0, 0, 0; 0, 0, 4; 0, -4, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0]]

/-- The imaginary parts of four times the nine generators of `𝔲(3)`. -/
def uGenIm : Fin 9 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![4, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 4, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 4],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 0],
    !![0, 4, 0; 4, 0, 0; 0, 0, 0],
    !![0, 0, 4; 0, 0, 0; 4, 0, 0],
    !![0, 0, 0; 0, 0, 4; 0, 4, 0]]

/-- The real parts of four times the three generators of `𝔰𝔲(2)`. -/
def yGenRe : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 0; 0, 0],
    !![0, 4; -4, 0],
    !![0, 0; 0, 0]]

/-- The imaginary parts of four times the three generators of `𝔰𝔲(2)`. -/
def yGenIm : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![4, 0; 0, -4],
    !![0, 0; 0, 0],
    !![0, 4; 4, 0]]

/-- The generator of index `e`, an element of `𝔣₄`. -/
noncomputable def xGen (e : Fin 12) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ((genPairs e).map fun t ↦ (t.2.2 : ℝ) • f4Spin9Gen t.1 t.2.1).sum

/-- A signed permutation matrix: the row `i` holds `s i` in the column `π i`. -/
def sperm {n : ℕ} (π : Fin n → Fin n) (s : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if j = π i then s i else 0

/-- The product of two signed permutation matrices is the signed permutation matrix of the
composed permutation. -/
theorem sperm_mul {n : ℕ} (π ρ : Fin n → Fin n) (s t : Fin n → ℤ) :
    sperm π s * sperm ρ t = sperm (ρ ∘ π) fun i ↦ s i * t (π i) := by
  ext i j
  simp only [sperm, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (π i) (fun k _ hk ↦ by simp [hk])
    fun h ↦ absurd (Finset.mem_univ _) h]
  simp only [↓reduceIte]
  split_ifs <;> simp

/-- The nine Majorana matrices are signed permutations of the sixteen: the column of the entry of
each row. -/
def majPerm : Fin 9 → Fin 16 → Fin 16 :=
  ![![3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12],
    ![5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10],
    ![7, 6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8],
    ![9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6],
    ![11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4],
    ![13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2],
    ![15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

/-- The nine Majorana matrices are signed permutations of the sixteen: the entry of each row. -/
def majSign : Fin 9 → Fin 16 → ℤ :=
  ![![-1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1],
    ![-1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1],
    ![-1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1],
    ![-1, 1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1],
    ![-1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1],
    ![-1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1],
    ![-1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]

/-- The Majorana matrices of the library, which builds them from the octonions, are the signed
permutations of the tables. -/
theorem maj9Int_eq_sperm (p : Fin 9) :
    E8JacobiAndCompactKilling4D.maj9Int p = sperm (majPerm p) (majSign p) := by
  have h : ∀ i : Fin 16, (fun j ↦ E8JacobiAndCompactKilling4D.maj9Int p i j)
      = fun j ↦ sperm (majPerm p) (majSign p) i j := by
    fin_cases p <;> decide +kernel
  exact Matrix.ext fun i j ↦ congrFun (h i) j

/-- The commutator of two Majorana matrices, from the tables. -/
def comm9 (p q : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  sperm (majPerm q ∘ majPerm p) (fun i ↦ majSign p i * majSign q (majPerm p i))
    - sperm (majPerm p ∘ majPerm q) fun i ↦ majSign q i * majSign p (majPerm q i)

/-- The commutator of two Majorana matrices of the library is the matrix of the tables. -/
theorem maj9Int_comm (p q : Fin 9) :
    E8JacobiAndCompactKilling4D.maj9Int p * E8JacobiAndCompactKilling4D.maj9Int q
      - E8JacobiAndCompactKilling4D.maj9Int q * E8JacobiAndCompactKilling4D.maj9Int p
      = comm9 p q := by
  rw [maj9Int_eq_sperm p, maj9Int_eq_sperm q, sperm_mul, sperm_mul, comm9]

/-- Four times the matrix of the generator of index `e` on the 26, from the matrices of the
generators of `𝔰𝔬(9)`. -/
def g4 (e : Fin 12) : Matrix (Fin 26) (Fin 26) ℤ :=
  ((genPairs e).map fun t ↦ t.2.2 • f4Spin9Int t.1 t.2.1).sum

/-- The matrix `g4 e`, with the commutators of the Majorana matrices read from the tables. -/
def g4Tab (e : Fin 12) : Matrix (Fin 26) (Fin 26) ℤ :=
  ((genPairs e).map fun t ↦ t.2.2 • f4Spin9IntOf (comm9 t.1 t.2.1) t.1 t.2.1).sum

/-- The two are one matrix: the commutators are those of the tables. -/
theorem g4_eq_tab (e : Fin 12) : g4 e = g4Tab e := by
  simp only [g4, g4Tab, f4Spin9Int, maj9Int_comm]

/-- Half the trace of four times a generator of `𝔲(3)`: real and imaginary parts. -/
def uTrRe (e : Fin 9) : ℤ := (uGenRe e).trace / 2
def uTrIm (e : Fin 9) : ℤ := (uGenIm e).trace / 2

theorem cert_u3_V : ∀ e : Fin 9,
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wVr wVi (uGenRe e) (uGenIm e) := by
  decide +kernel

theorem cert_u3_S : ∀ e : Fin 9,
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wSr wSi
      ((uGenRe e - uTrRe e • 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ))
      ((uGenIm e - uTrIm e • 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  decide +kernel

theorem cert_u3_L : ∀ e : Fin 9,
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wLr wLi (uTrRe e • 1) (uTrIm e • 1) := by
  decide +kernel

theorem cert_u3_Q : ∀ e : Fin 9,
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wQr wQi 0 0 := by
  decide +kernel

theorem cert_u3_tr : ∀ e : Fin 9,
    2 * uTrRe e = (uGenRe e).trace ∧ 2 * uTrIm e = (uGenIm e).trace := by
  decide +kernel

/-- Each generator of `𝔲(3)` carries each block of columns of the change of basis into itself, by
the matrix of the generator on that block. -/
theorem cert_u3 : ∀ e : Fin 9,
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wVr wVi (uGenRe e) (uGenIm e) ∧
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wSr wSi
      ((uGenRe e - uTrRe e • 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ))
      ((uGenIm e - uTrIm e • 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) ∧
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wLr wLi (uTrRe e • 1) (uTrIm e • 1) ∧
    Intertwines (g4Tab (Fin.castLE (by decide) e)) wQr wQi 0 0 ∧
    2 * uTrRe e = (uGenRe e).trace ∧ 2 * uTrIm e = (uGenIm e).trace :=
  fun e ↦ ⟨cert_u3_V e, cert_u3_S e, cert_u3_L e, cert_u3_Q e, cert_u3_tr e⟩

/-- Each generator of `𝔰𝔲(2)` carries each block of columns of the change of basis into itself, by
the matrix of the generator on that block. -/
theorem cert_su2 : ∀ e : Fin 3,
    Intertwines (g4Tab (Fin.natAdd 9 e)) wVr wVi 0 0 ∧
    Intertwines (g4Tab (Fin.natAdd 9 e)) wSr wSi
      ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ yGenRe e) ((1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ yGenIm e) ∧
    Intertwines (g4Tab (Fin.natAdd 9 e)) wLr wLi (yGenRe e) (yGenIm e) ∧
    Intertwines (g4Tab (Fin.natAdd 9 e)) wQr wQi
      (yGenRe e ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) + (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ yGenRe e)
      (yGenIm e ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)
        + (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ (-yGenIm e)) := by
  decide +kernel

/-- The change of basis is unitary up to the factor two: `W Wᴴ = 2`. -/
theorem cert_unitary :
    (∀ i : Fin 26, (fun j ↦ (2 • (wVr * wVrᵀ + wVi * wViᵀ + wSr * wSrᵀ + wSi * wSiᵀ
        + wLr * wLrᵀ + wLi * wLiᵀ) + wQr * wQrᵀ + wQi * wQiᵀ : Matrix (Fin 26) (Fin 26) ℤ) i j)
      = fun j ↦ (2 : Matrix (Fin 26) (Fin 26) ℤ) i j) ∧
    ∀ i : Fin 26, (fun j ↦ (wQi * wQrᵀ - wQr * wQiᵀ : Matrix (Fin 26) (Fin 26) ℤ) i j)
      = fun j ↦ (0 : Matrix (Fin 26) (Fin 26) ℤ) i j := by
  decide +kernel

/-! ### The change of basis of the 26 and the blocks -/

/-- The index of the eleven columns of the blocks `V`, `S`, `L`. -/
abbrev IdxH : Type := Fin 3 ⊕ ((Fin 3 × Fin 2) ⊕ Fin 2)

/-- The index of the twenty-six columns. -/
abbrev IdxW : Type := (IdxH ⊕ IdxH) ⊕ (Fin 2 × Fin 2)

/-- The three columns of the block `V`. -/
def wV : Matrix (Fin 26) (Fin 3) ℂ := gz wVr wVi

/-- The six columns of the block `S`. -/
def wS : Matrix (Fin 26) (Fin 3 × Fin 2) ℂ := gz wSr wSi

/-- The two columns of the block `L`. -/
def wL : Matrix (Fin 26) (Fin 2) ℂ := gz wLr wLi

/-- The four columns of the block `Q`. -/
def wQ : Matrix (Fin 26) (Fin 2 × Fin 2) ℂ := gz wQr wQi

/-- The eleven columns of `V`, `S`, `L`. -/
def wH : Matrix (Fin 26) IdxH ℂ := fromCols wV (fromCols wS wL)

/-- The change of basis: the eleven columns, their conjugates, the four of `Q`. -/
def wAll : Matrix (Fin 26) IdxW ℂ := fromCols (fromCols wH (wH.map (starRingEnd ℂ))) wQ

/-- The block-diagonal matrix of three blocks. -/
def blkH (a : Matrix (Fin 3) (Fin 3) ℂ) (b : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (c : Matrix (Fin 2) (Fin 2) ℂ) : Matrix IdxH IdxH ℂ :=
  fromBlocks a 0 0 (fromBlocks b 0 0 c)

/-- The block-diagonal matrix: three blocks, their conjugates, and the block of `Q`. -/
def blk (a : Matrix (Fin 3) (Fin 3) ℂ) (b : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (c : Matrix (Fin 2) (Fin 2) ℂ) (q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix IdxW IdxW ℂ :=
  fromBlocks (fromBlocks (blkH a b c) 0 0 ((blkH a b c).map (starRingEnd ℂ))) 0 0 q

theorem blkH_mul (a a' : Matrix (Fin 3) (Fin 3) ℂ)
    (b b' : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (c c' : Matrix (Fin 2) (Fin 2) ℂ) :
    blkH a b c * blkH a' b' c' = blkH (a * a') (b * b') (c * c') := by
  simp [blkH, fromBlocks_multiply]

theorem blk_mul (a a' : Matrix (Fin 3) (Fin 3) ℂ)
    (b b' : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (c c' : Matrix (Fin 2) (Fin 2) ℂ)
    (q q' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    blk a b c q * blk a' b' c' q' = blk (a * a') (b * b') (c * c') (q * q') := by
  unfold blk
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, blkH_mul, ← Matrix.map_mul]

theorem blkH_one : blkH 1 1 1 = 1 := by
  simp [blkH, fromBlocks_one]

theorem blk_one : blk 1 1 1 1 = 1 := by
  simp [blk, blkH_one, fromBlocks_one]

theorem exp_blkH (a : Matrix (Fin 3) (Fin 3) ℂ) (b : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (c : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (blkH a b c)
      = blkH (NormedSpace.exp a) (NormedSpace.exp b) (NormedSpace.exp c) := by
  simp only [blkH, exp_fromBlocks_diag]

theorem exp_blk (a : Matrix (Fin 3) (Fin 3) ℂ) (b : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)
    (c : Matrix (Fin 2) (Fin 2) ℂ) (q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    NormedSpace.exp (blk a b c q)
      = blk (NormedSpace.exp a) (NormedSpace.exp b) (NormedSpace.exp c) (NormedSpace.exp q) := by
  simp only [blk, exp_fromBlocks_diag, exp_map_conj, exp_blkH]

theorem blk_injective {a a' : Matrix (Fin 3) (Fin 3) ℂ}
    {b b' : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ} {c c' : Matrix (Fin 2) (Fin 2) ℂ}
    {q q' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : blk a b c q = blk a' b' c' q') :
    a = a' ∧ b = b' ∧ c = c' ∧ q = q' := by
  simp only [blk, blkH, fromBlocks_inj] at h
  exact ⟨h.1.1.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.2.2, h.2.2.2⟩

/-- A real matrix that carries each block of columns into itself is carried by the change of
basis to the block-diagonal matrix. -/
theorem mul_wAll {M : Matrix (Fin 26) (Fin 26) ℂ} (hM : M.map (starRingEnd ℂ) = M)
    {a : Matrix (Fin 3) (Fin 3) ℂ} {b : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ}
    {c : Matrix (Fin 2) (Fin 2) ℂ} {q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hV : M * wV = wV * a) (hS : M * wS = wS * b) (hL : M * wL = wL * c)
    (hQ : M * wQ = wQ * q) : M * wAll = wAll * blk a b c q := by
  have hH : M * wH = wH * blkH a b c := by
    simp only [wH, blkH, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
      add_zero, zero_add, hV, hS, hL]
  have hHc : M * wH.map (starRingEnd ℂ)
      = wH.map (starRingEnd ℂ) * (blkH a b c).map (starRingEnd ℂ) := by
    rw [← Matrix.map_mul, ← hH, Matrix.map_mul, hM]
  simp only [wAll, blk, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, zero_add, hH, hHc, hQ]

theorem gz_mul_conjTranspose_add {n : Type*} [Fintype n] (R I : Matrix (Fin 26) n ℤ) :
    gz R I * (gz R I)ᴴ + (gz R I).map (starRingEnd ℂ) * ((gz R I).map (starRingEnd ℂ))ᴴ
      = gz (2 • (R * Rᵀ + I * Iᵀ)) 0 := by
  rw [gz_map_conj, gz_conjTranspose, gz_conjTranspose, gz_mul, gz_mul, gz_add]
  congr 1
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_neg, neg_neg, sub_neg_eq_add,
      two_smul]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_neg, neg_neg]
    abel

/-- **The change of basis is unitary up to the factor two**: `W Wᴴ = 2`. -/
theorem wAll_mul_conjTranspose : wAll * wAllᴴ = (2 : ℂ) • (1 : Matrix (Fin 26) (Fin 26) ℂ) := by
  have hc := cert_unitary
  have h1 : 2 • (wVr * wVrᵀ + wVi * wViᵀ + wSr * wSrᵀ + wSi * wSiᵀ + wLr * wLrᵀ + wLi * wLiᵀ)
      + wQr * wQrᵀ + wQi * wQiᵀ = (2 : Matrix (Fin 26) (Fin 26) ℤ) :=
    Matrix.ext fun i j ↦ congrFun (hc.1 i) j
  have h2 : wQi * wQrᵀ - wQr * wQiᵀ = (0 : Matrix (Fin 26) (Fin 26) ℤ) :=
    Matrix.ext fun i j ↦ congrFun (hc.2 i) j
  have hV : wV = gz wVr wVi := rfl
  have hS : wS = gz wSr wSi := rfl
  have hL : wL = gz wLr wLi := rfl
  have hQ : wQ = gz wQr wQi := rfl
  have eQ : wQ * wQᴴ = gz (wQr * wQrᵀ + wQi * wQiᵀ) 0 := by
    rw [hQ, gz_conjTranspose, gz_mul]
    congr 1
    · simp only [Matrix.mul_neg, sub_neg_eq_add]
    · rw [← h2]; simp only [Matrix.mul_neg]; abel
  have e : wAll * wAllᴴ
      = (wV * wVᴴ + wV.map (starRingEnd ℂ) * (wV.map (starRingEnd ℂ))ᴴ)
        + (wS * wSᴴ + wS.map (starRingEnd ℂ) * (wS.map (starRingEnd ℂ))ᴴ)
        + (wL * wLᴴ + wL.map (starRingEnd ℂ) * (wL.map (starRingEnd ℂ))ᴴ) + wQ * wQᴴ := by
    simp only [wAll, wH, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromRows, Matrix.fromCols_map]
    abel
  rw [e, eQ, hV, hS, hL, gz_mul_conjTranspose_add, gz_mul_conjTranspose_add,
    gz_mul_conjTranspose_add, gz_add, gz_add, gz_add]
  have h3 : 2 • (wVr * wVrᵀ + wVi * wViᵀ) + 2 • (wSr * wSrᵀ + wSi * wSiᵀ)
      + 2 • (wLr * wLrᵀ + wLi * wLiᵀ) + (wQr * wQrᵀ + wQi * wQiᵀ)
      = (2 : ℤ) • (1 : Matrix (Fin 26) (Fin 26) ℤ) := by
    have h22 : ((2 : ℤ) • (1 : Matrix (Fin 26) (Fin 26) ℤ)) = 2 := by
      ext i j; simp [Matrix.one_apply, Matrix.ofNat_apply]
    rw [h22, ← h1]
    simp only [smul_add]; abel
  rw [h3, show ((0 : Matrix (Fin 26) (Fin 26) ℤ) + 0 + 0 + 0) = (0 : ℤ) • 1 from by simp,
    gz_smul_one]
  simp

/-- `Wᴴ W = 2`. -/
theorem wAll_conjTranspose_mul : wAllᴴ * wAll = (2 : ℂ) • (1 : Matrix IdxW IdxW ℂ) := by
  have e : Fin 26 ≃ IdxW := Fintype.equivOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod])
  have h : ((2⁻¹ : ℂ) • wAll) * wAllᴴ = 1 := by
    rw [Matrix.smul_mul, wAll_mul_conjTranspose, smul_smul]; norm_num
  have h' := (Matrix.mul_eq_one_comm_of_equiv e).mp h
  rw [Matrix.mul_smul] at h'
  calc wAllᴴ * wAll = (2 : ℂ) • ((2⁻¹ : ℂ) • (wAllᴴ * wAll)) := by rw [smul_smul]; norm_num
    _ = (2 : ℂ) • 1 := by rw [h']

/-! ### The twelve generators on the blocks -/

theorem genPairs_ne : ∀ e : Fin 12, ∀ t ∈ genPairs e, t.1 ≠ t.2.1 := by decide

theorem map_intCast_smul {m n : Type*} (c : ℤ) (N : Matrix m n ℤ) :
    (c • N).map (Int.cast : ℤ → ℂ) = (c : ℂ) • N.map (Int.cast : ℤ → ℂ) := by
  ext i j; simp

theorem four_smul_rep_list_sum (l : List (Fin 9 × Fin 9 × ℤ)) (hl : ∀ t ∈ l, t.1 ≠ t.2.1) :
    (4 : ℂ) • f4Rep26 ((l.map fun t ↦ (t.2.2 : ℝ) • f4Spin9Gen t.1 t.2.1).sum)
      = ((l.map fun t ↦ t.2.2 • f4Spin9Int t.1 t.2.1).sum).map (Int.cast : ℤ → ℂ) := by
  induction l with
  | nil => ext i j; simp
  | cons t l ih =>
    have ht : t.1 ≠ t.2.1 := hl t (List.mem_cons_self ..)
    have hl' : ∀ s ∈ l, s.1 ≠ s.2.1 := fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, smul_add, ih hl',
      map_smul, ← Complex.coe_smul, smul_comm, f4Rep26_spin9Gen _ _ ht]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Complex.ofReal_intCast]

theorem four_smul_rep_xGen (e : Fin 12) :
    (4 : ℂ) • f4Rep26 (xGen e) = (g4Tab e).map (Int.cast : ℤ → ℂ) := by
  rw [← g4_eq_tab]
  exact four_smul_rep_list_sum _ (genPairs_ne e)

theorem rep_xGen_mul {n : Type*} [Fintype n] {R I : Matrix (Fin 26) n ℤ} {A B : Matrix n n ℤ}
    (e : Fin 12) (h : Intertwines (g4Tab e) R I A B) :
    f4Rep26 (xGen e) * gz R I = gz R I * ((4 : ℂ)⁻¹ • gz A B) := by
  have h4 : f4Rep26 (xGen e) = (4 : ℂ)⁻¹ • (g4Tab e).map (Int.cast : ℤ → ℂ) := by
    rw [← four_smul_rep_xGen, smul_smul]; norm_num
  rw [h4, Matrix.smul_mul, h.gz_mul_eq, Matrix.mul_smul]

theorem gz_trace {n : Type*} [Fintype n] (R I : Matrix n n ℤ) :
    (gz R I).trace = (R.trace : ℂ) + Complex.I * (I.trace : ℂ) := by
  simp [Matrix.trace, gz_apply, Finset.sum_add_distrib, Finset.mul_sum]

/-- The nine generators of `𝔲(3)`: `i E_jj`, `E_jk - E_kj`, `i (E_jk + E_kj)`. -/
def uGen (e : Fin 9) : Matrix (Fin 3) (Fin 3) ℂ := (4 : ℂ)⁻¹ • gz (uGenRe e) (uGenIm e)

/-- The three generators of `𝔰𝔲(2)`: `i σ_z`, `i σ_y`, `i σ_x`. -/
def yGen (e : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ)⁻¹ • gz (yGenRe e) (yGenIm e)

/-- The block `S` of a matrix of `𝔲(3)`: `(X - (tr X / 2)) ⊗ 1`. -/
def bS (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  (X - (X.trace / 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The block `L` of a matrix of `𝔲(3)`: the scalar `tr X / 2`. -/
def bL (X : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (X.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The block `S` of a matrix of `𝔰𝔲(2)`: `1 ⊗ Y`. -/
def cS (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ Y

/-- The block `Q` of a matrix of `𝔰𝔲(2)`: `Y ⊗ 1 + 1 ⊗ Ȳ`. -/
def cQ (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y.map (starRingEnd ℂ)

theorem rep_xGen_u3 (e : Fin 9) :
    f4Rep26 (xGen (Fin.castLE (by decide) e)) * wV = wV * uGen e ∧
    f4Rep26 (xGen (Fin.castLE (by decide) e)) * wS = wS * bS (uGen e) ∧
    f4Rep26 (xGen (Fin.castLE (by decide) e)) * wL = wL * bL (uGen e) ∧
    f4Rep26 (xGen (Fin.castLE (by decide) e)) * wQ
      = wQ * (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  obtain ⟨hV, hS, hL, hQ, h5, h6⟩ := cert_u3 e
  have htr : (uGen e).trace / 2 = (4 : ℂ)⁻¹ * ((uTrRe e : ℂ) + Complex.I * (uTrIm e : ℂ)) := by
    have h5' : ((uGenRe e).trace : ℂ) = 2 * (uTrRe e : ℂ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h5.symm
    have h6' : ((uGenIm e).trace : ℂ) = 2 * (uTrIm e : ℂ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h6.symm
    rw [uGen, Matrix.trace_smul, gz_trace, smul_eq_mul, h5', h6']; ring
  refine ⟨rep_xGen_mul _ hV, ?_, ?_, ?_⟩
  · have h := rep_xGen_mul _ hS
    rw [gz_kronecker_one, gz_sub_smul_one] at h
    rw [show wS = gz wSr wSi from rfl, h, bS, htr, uGen, ← Matrix.smul_kronecker, smul_sub,
      smul_smul]
  · have h := rep_xGen_mul _ hL
    rw [gz_smul_one] at h
    rw [show wL = gz wLr wLi from rfl, h, bL, htr, smul_smul]
  · have h := rep_xGen_mul _ hQ
    rw [gz_zero, smul_zero] at h
    exact h

theorem map_conj_smul_real {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    ((r : ℂ) • M).map (starRingEnd ℂ) = (r : ℂ) • M.map (starRingEnd ℂ) := by
  ext i j; simp

theorem rep_xGen_su2 (e : Fin 3) :
    f4Rep26 (xGen (Fin.natAdd 9 e)) * wV = wV * (0 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    f4Rep26 (xGen (Fin.natAdd 9 e)) * wS = wS * cS (yGen e) ∧
    f4Rep26 (xGen (Fin.natAdd 9 e)) * wL = wL * yGen e ∧
    f4Rep26 (xGen (Fin.natAdd 9 e)) * wQ = wQ * cQ (yGen e) := by
  obtain ⟨hV, hS, hL, hQ⟩ := cert_su2 e
  refine ⟨?_, ?_, rep_xGen_mul _ hL, ?_⟩
  · have h := rep_xGen_mul _ hV
    rw [gz_zero, smul_zero] at h
    exact h
  · have h := rep_xGen_mul _ hS
    rw [gz_one_kronecker] at h
    rw [show wS = gz wSr wSi from rfl, h, cS, yGen, Matrix.kronecker_smul]
  · have h := rep_xGen_mul _ hQ
    rw [← gz_add, gz_kronecker_one, gz_one_kronecker, ← gz_map_conj] at h
    have h4 : ((4 : ℂ)⁻¹ • gz (yGenRe e) (yGenIm e)).map (starRingEnd ℂ)
        = (4 : ℂ)⁻¹ • (gz (yGenRe e) (yGenIm e)).map (starRingEnd ℂ) := by
      have := map_conj_smul_real (4 : ℝ)⁻¹ (gz (yGenRe e) (yGenIm e))
      simpa using this
    rw [show wQ = gz wQr wQi from rfl, h, cQ, yGen, h4, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_add]

/-! ### All of `𝔲(3)` and of `𝔰𝔲(2)` on the blocks -/

theorem sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- The coordinates of a matrix of `𝔲(3)` on the nine generators. -/
def cU (X : Matrix (Fin 3) (Fin 3) ℂ) : Fin 9 → ℝ :=
  ![(X 0 0).im, (X 1 1).im, (X 2 2).im, (X 0 1).re, (X 0 2).re, (X 1 2).re,
    (X 0 1).im, (X 0 2).im, (X 1 2).im]

/-- The coordinates of a matrix of `𝔰𝔲(2)` on the three generators. -/
def cY (Y : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ := ![(Y 0 0).im, (Y 0 1).re, (Y 0 1).im]

/-- The element of `𝔣₄` of a matrix of `𝔲(3)`. -/
def xU3 (X : Matrix (Fin 3) (Fin 3) ℂ) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ∑ e : Fin 9, cU X e • xGen (Fin.castLE (by decide) e)

/-- The element of `𝔣₄` of a matrix of `𝔰𝔲(2)`. -/
def xSU2 (Y : Matrix (Fin 2) (Fin 2) ℂ) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ∑ e : Fin 3, cY Y e • xGen (Fin.natAdd 9 e)

theorem skew_entries {n : Type*} {X : Matrix n n ℂ} (hX : Xᴴ = -X) (i j : n) :
    (X j i).re = -(X i j).re ∧ (X j i).im = (X i j).im := by
  have h : (starRingEnd ℂ) (X j i) = -X i j := by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.conjTranspose_apply] using this
  constructor
  · have := congrArg Complex.re h; simpa using this
  · have := congrArg Complex.im h; simp at this; linarith

/-- A skew-Hermitian matrix of size three is the combination of the nine generators with its
coordinates. -/
theorem sum_cU_smul_uGen {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : Xᴴ = -X) :
    ∑ e : Fin 9, (cU X e : ℂ) • uGen e = X := by
  have h00 := skew_entries hX 0 0
  have h11 := skew_entries hX 1 1
  have h22 := skew_entries hX 2 2
  have h01 := skew_entries hX 0 1
  have h02 := skew_entries hX 0 2
  have h12 := skew_entries hX 1 2
  rw [sum_univ_nine]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [cU, uGen, gz_apply, uGenRe, uGenIm] <;> linarith [h00.1, h11.1, h22.1, h01.1, h01.2,
        h02.1, h02.2, h12.1, h12.2])

/-- A skew-Hermitian matrix of size two and of trace zero is the combination of the three
generators with its coordinates. -/
theorem sum_cY_smul_yGen {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Yᴴ = -Y) (htr : Y.trace = 0) :
    ∑ e : Fin 3, (cY Y e : ℂ) • yGen e = Y := by
  have h00 := skew_entries hY 0 0
  have h01 := skew_entries hY 0 1
  have h11 : Y 1 1 = -Y 0 0 := by
    rw [Matrix.trace_fin_two] at htr; linear_combination htr
  rw [Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [cY, yGen, gz_apply, yGenRe, yGenIm, h11] <;> linarith [h00.1, h01.1, h01.2])

theorem bS_add (X Y : Matrix (Fin 3) (Fin 3) ℂ) : bS (X + Y) = bS X + bS Y := by
  unfold bS
  rw [← Matrix.add_kronecker, Matrix.trace_add, add_div, add_smul]
  congr 1; abel

theorem bS_smul (c : ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) : bS (c • X) = c • bS X := by
  unfold bS
  rw [← Matrix.smul_kronecker, Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul, mul_div_assoc]

theorem bL_add (X Y : Matrix (Fin 3) (Fin 3) ℂ) : bL (X + Y) = bL X + bL Y := by
  unfold bL; rw [Matrix.trace_add, add_div, add_smul]

theorem bL_smul (c : ℂ) (X : Matrix (Fin 3) (Fin 3) ℂ) : bL (c • X) = c • bL X := by
  unfold bL; rw [Matrix.trace_smul, smul_smul, smul_eq_mul, mul_div_assoc]

theorem cS_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) : cS (X + Y) = cS X + cS Y := by
  unfold cS; rw [Matrix.kronecker_add]

theorem cS_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) : cS (c • X) = c • cS X := by
  unfold cS; rw [Matrix.kronecker_smul]

theorem cQ_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) : cQ (X + Y) = cQ X + cQ Y := by
  unfold cQ
  rw [Matrix.add_kronecker, Matrix.map_add _ (map_add _), Matrix.kronecker_add]
  abel

theorem cQ_smul_real (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    cQ ((r : ℂ) • X) = (r : ℂ) • cQ X := by
  unfold cQ
  rw [map_conj_smul_real, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_add]

theorem map_sum_smul {M N ι : Type*} [AddCommMonoid M] [Module ℂ M] [AddCommMonoid N]
    [Module ℂ N] (f : M → N) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) (x : M), f (c • x) = c • f x) (s : Finset ι) (c : ι → ℂ) (u : ι → M) :
    f (∑ e ∈ s, c e • u e) = ∑ e ∈ s, c e • f (u e) := by
  have h := map_sum (IsLinearMap.mk' f ⟨hadd, hsmul⟩) (fun e ↦ c e • u e) s
  exact h.trans (Finset.sum_congr rfl fun e _ ↦ hsmul _ _)

theorem rep_xU3 (X : Matrix (Fin 3) (Fin 3) ℂ) :
    f4Rep26 (xU3 X) = ∑ e : Fin 9, (cU X e : ℂ) • f4Rep26 (xGen (Fin.castLE (by decide) e)) := by
  simp only [xU3, map_sum, map_smul]
  exact Finset.sum_congr rfl fun e _ ↦ (Complex.coe_smul _ _).symm

theorem rep_xSU2 (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    f4Rep26 (xSU2 Y) = ∑ e : Fin 3, (cY Y e : ℂ) • f4Rep26 (xGen (Fin.natAdd 9 e)) := by
  simp only [xSU2, map_sum, map_smul]
  exact Finset.sum_congr rfl fun e _ ↦ (Complex.coe_smul _ _).symm

/-- **The blocks of `𝔲(3)`.** For a skew-Hermitian `X` of size three, the matrix of `xU3 X` on the
26 carries the columns of `V` by `X`, those of `S` by `(X - tr X / 2) ⊗ 1`, those of `L` by
`tr X / 2`, and kills those of `Q`. -/
theorem rep_xU3_mul {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : Xᴴ = -X) :
    f4Rep26 (xU3 X) * wV = wV * X ∧ f4Rep26 (xU3 X) * wS = wS * bS X ∧
    f4Rep26 (xU3 X) * wL = wL * bL X ∧
    f4Rep26 (xU3 X) * wQ = wQ * (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have hsum := sum_cU_smul_uGen hX
  have hbS : ∑ e : Fin 9, (cU X e : ℂ) • bS (uGen e) = bS X := by
    conv_rhs => rw [← hsum]
    exact (map_sum_smul bS bS_add bS_smul _ _ _).symm
  have hbL : ∑ e : Fin 9, (cU X e : ℂ) • bL (uGen e) = bL X := by
    conv_rhs => rw [← hsum]
    exact (map_sum_smul bL bL_add bL_smul _ _ _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rep_xU3, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_u3 _).1, ← Matrix.mul_smul, ← Matrix.mul_sum, hsum]
  · rw [rep_xU3, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_u3 _).2.1, ← Matrix.mul_smul, ← Matrix.mul_sum, hbS]
  · rw [rep_xU3, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_u3 _).2.2.1, ← Matrix.mul_smul, ← Matrix.mul_sum, hbL]
  · rw [rep_xU3, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_u3 _).2.2.2, Matrix.mul_zero, smul_zero,
      Finset.sum_const_zero]

/-- **The blocks of `𝔰𝔲(2)`.** For a skew-Hermitian `Y` of size two and of trace zero, the matrix
of `xSU2 Y` on the 26 kills the columns of `V`, carries those of `S` by `1 ⊗ Y`, those of `L` by
`Y`, those of `Q` by `Y ⊗ 1 + 1 ⊗ Ȳ`. -/
theorem rep_xSU2_mul {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Yᴴ = -Y) (htr : Y.trace = 0) :
    f4Rep26 (xSU2 Y) * wV = wV * (0 : Matrix (Fin 3) (Fin 3) ℂ) ∧
    f4Rep26 (xSU2 Y) * wS = wS * cS Y ∧ f4Rep26 (xSU2 Y) * wL = wL * Y ∧
    f4Rep26 (xSU2 Y) * wQ = wQ * cQ Y := by
  have hsum := sum_cY_smul_yGen hY htr
  have hcS : ∑ e : Fin 3, (cY Y e : ℂ) • cS (yGen e) = cS Y := by
    conv_rhs => rw [← hsum]
    exact (map_sum_smul cS cS_add cS_smul _ _ _).symm
  have hcQ : ∑ e : Fin 3, (cY Y e : ℂ) • cQ (yGen e) = cQ Y := by
    conv_rhs => rw [← hsum]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, cQ_add, cQ_add, cQ_smul_real, cQ_smul_real,
      cQ_smul_real]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rep_xSU2, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_su2 _).1, Matrix.mul_zero, smul_zero,
      Finset.sum_const_zero]
  · rw [rep_xSU2, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_su2 _).2.1, ← Matrix.mul_smul, ← Matrix.mul_sum, hcS]
  · rw [rep_xSU2, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_su2 _).2.2.1, ← Matrix.mul_smul, ← Matrix.mul_sum, hsum]
  · rw [rep_xSU2, Matrix.sum_mul]
    simp only [Matrix.smul_mul, (rep_xGen_su2 _).2.2.2, ← Matrix.mul_smul, ← Matrix.mul_sum, hcQ]

theorem rep_xU3_eq {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : Xᴴ = -X) :
    f4Rep26 (xU3 X) = conjBy wAll (blk X (bS X) (bL X) 0) := by
  obtain ⟨hV, hS, hL, hQ⟩ := rep_xU3_mul hX
  exact eq_conjBy_of_mul_eq wAll_mul_conjTranspose (mul_wAll (f4Rep26_map_conj _) hV hS hL hQ)

theorem rep_xSU2_eq {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Yᴴ = -Y) (htr : Y.trace = 0) :
    f4Rep26 (xSU2 Y) = conjBy wAll (blk 0 (cS Y) Y (cQ Y)) := by
  obtain ⟨hV, hS, hL, hQ⟩ := rep_xSU2_mul hY htr
  exact eq_conjBy_of_mul_eq wAll_mul_conjTranspose (mul_wAll (f4Rep26_map_conj _) hV hS hL hQ)

/-! ### The matrices of the group on the 26 -/

/-- The block-diagonal matrix of a triple: `z² A`, `(z̄ A) ⊗ B`, `z³ B`, their conjugates, and
`B ⊗ B̄`. -/
def dmat (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix IdxW IdxW ℂ :=
  blk (z ^ 2 • A) (((starRingEnd ℂ) z • A) ⊗ₖ B) (z ^ 3 • B) (B ⊗ₖ B.map (starRingEnd ℂ))

theorem dmat_mul (A A' : Matrix (Fin 3) (Fin 3) ℂ) (B B' : Matrix (Fin 2) (Fin 2) ℂ) (z z' : ℂ) :
    dmat A B z * dmat A' B' z' = dmat (A * A') (B * B') (z * z') := by
  unfold dmat
  rw [blk_mul]
  congr 1
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_pow]
  · rw [← Matrix.mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_pow]
  · rw [← Matrix.mul_kronecker_mul, Matrix.map_mul]

theorem dmat_one : dmat 1 1 1 = 1 := by
  unfold dmat
  rw [← blk_one]
  simp

/-- The matrix on the 26 of a triple. -/
def psiMat (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 26) (Fin 26) ℂ :=
  conjBy wAll (dmat A B z)

theorem psiMat_mul (A A' : Matrix (Fin 3) (Fin 3) ℂ) (B B' : Matrix (Fin 2) (Fin 2) ℂ)
    (z z' : ℂ) : psiMat A B z * psiMat A' B' z' = psiMat (A * A') (B * B') (z * z') := by
  unfold psiMat
  rw [← conjBy_mul wAll_conjTranspose_mul, dmat_mul]

theorem psiMat_one : psiMat 1 1 1 = 1 := by
  unfold psiMat
  rw [dmat_one, conjBy_one wAll_mul_conjTranspose]

theorem psiMat_eq_one_iff (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    psiMat A B z = 1 ↔ dmat A B z = 1 := by
  unfold psiMat
  constructor
  · intro h
    rw [← conjBy_one wAll_mul_conjTranspose] at h
    exact conjBy_injective wAll_conjTranspose_mul h
  · intro h
    rw [h, conjBy_one wAll_mul_conjTranspose]

/-- **Colour.** The exponential of the matrix on the 26 of a skew-Hermitian `X` of trace zero is
the matrix of the triple `(exp X, 1, 1)`. -/
theorem exp_rep_xU3 {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : Xᴴ = -X) (htr : X.trace = 0) :
    NormedSpace.exp (f4Rep26 (xU3 X)) = psiMat (NormedSpace.exp X) 1 1 := by
  have hbS : bS X = X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold bS; rw [htr, zero_div, zero_smul, sub_zero]
  have hbL : bL X = 0 := by unfold bL; rw [htr, zero_div, zero_smul]
  rw [rep_xU3_eq hX, ← conjBy_exp wAll_conjTranspose_mul wAll_mul_conjTranspose, exp_blk, hbS,
    hbL, exp_kronecker_one, NormedSpace.exp_zero, NormedSpace.exp_zero]
  unfold psiMat dmat
  simp

/-- **Hypercharge.** The exponential of the matrix on the 26 of the scalar `2 i θ` of `𝔲(3)` is
the matrix of the triple `(1, 1, e^{iθ})`. -/
theorem exp_rep_xU3_scalar (θ : ℝ) :
    NormedSpace.exp (f4Rep26 (xU3 ((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ))))
      = psiMat 1 1 (Complex.exp (θ * Complex.I)) := by
  have hX : ((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ
      = -((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, ← neg_smul]
    congr 1
    simp
  have htr : ((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).trace / 2
      = 3 * θ * Complex.I := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; ring
  have hbS : bS ((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      = ((-(θ * Complex.I)) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
        ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold bS; rw [htr, ← sub_smul]; congr 2; ring
  have hbL : bL ((2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
      = (3 * θ * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    unfold bL; rw [htr]
  have hconj : (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [← Complex.exp_conj]; congr 1; simp
  have e1 : Complex.exp (2 * θ * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
      = Complex.exp (θ * Complex.I) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have e3 : Complex.exp (3 * θ * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      = Complex.exp (θ * Complex.I) ^ 3 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have e4 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ).map (starRingEnd ℂ)
      = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    simp
  rw [rep_xU3_eq hX, ← conjBy_exp wAll_conjTranspose_mul wAll_mul_conjTranspose, exp_blk, hbS,
    hbL, exp_kronecker_one, exp_smul_one, exp_smul_one, exp_smul_one, NormedSpace.exp_zero, e1,
    e3]
  unfold psiMat dmat
  rw [hconj, e4]

/-- **Weak isospin.** The exponential of the matrix on the 26 of a skew-Hermitian `Y` of size two
and of trace zero is the matrix of the triple `(1, exp Y, 1)`. -/
theorem exp_rep_xSU2 {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Yᴴ = -Y) (htr : Y.trace = 0) :
    NormedSpace.exp (f4Rep26 (xSU2 Y)) = psiMat 1 (NormedSpace.exp Y) 1 := by
  have hcomm : Commute (Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Y.map (starRingEnd ℂ)) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hQ : NormedSpace.exp (cQ Y)
      = NormedSpace.exp Y ⊗ₖ (NormedSpace.exp Y).map (starRingEnd ℂ) := by
    unfold cQ
    rw [Matrix.exp_add_of_commute _ _ hcomm, exp_kronecker_one, exp_one_kronecker, exp_map_conj,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [rep_xSU2_eq hY htr, ← conjBy_exp wAll_conjTranspose_mul wAll_mul_conjTranspose, exp_blk,
    hQ, NormedSpace.exp_zero]
  unfold psiMat dmat cS
  rw [exp_one_kronecker]
  simp

/-! ### The homomorphism into `F4CompactGroup` -/

/-- **Every matrix of a triple is the matrix of an element of `F4CompactGroup`.** -/
theorem exists_f4_psiMat (A : SU3) (B : SU2) (z : Circle) :
    ∃ g : F4CompactGroup, (g.1.1 : Matrix (Fin 26) (Fin 26) ℂ) = psiMat A.1 B.1 z := by
  obtain ⟨X₁, X₂, hX₁, hX₁t, hX₂, hX₂t, hA⟩ :=
    exists_exp_mul_exp_of_mem_specialUnitaryGroup A.2
  obtain ⟨Y₁, Y₂, hY₁, hY₁t, hY₂, hY₂t, hB⟩ :=
    exists_exp_mul_exp_of_mem_specialUnitaryGroup B.2
  have hz : (z : ℂ) = Complex.exp (Complex.arg (z : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h.symm
  obtain ⟨g₁, hg₁⟩ := exists_f4CompactGroup_exp (xU3 X₁)
  obtain ⟨g₂, hg₂⟩ := exists_f4CompactGroup_exp (xU3 X₂)
  obtain ⟨g₃, hg₃⟩ := exists_f4CompactGroup_exp (xSU2 Y₁)
  obtain ⟨g₄, hg₄⟩ := exists_f4CompactGroup_exp (xSU2 Y₂)
  obtain ⟨g₅, hg₅⟩ := exists_f4CompactGroup_exp
    (xU3 ((2 * Complex.arg (z : ℂ) * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ)))
  refine ⟨g₁ * g₂ * g₃ * g₄ * g₅, ?_⟩
  change g₁.1.1 * g₂.1.1 * g₃.1.1 * g₄.1.1 * g₅.1.1 = _
  rw [hg₁, hg₂, hg₃, hg₄, hg₅, exp_rep_xU3 hX₁ hX₁t, exp_rep_xU3 hX₂ hX₂t,
    exp_rep_xSU2 hY₁ hY₁t, exp_rep_xSU2 hY₂ hY₂t, exp_rep_xU3_scalar, psiMat_mul, psiMat_mul,
    psiMat_mul, psiMat_mul, ← hA, ← hz]
  simp only [mul_one, one_mul, ← hB]

/-- **G3-e3. The homomorphism `SU(3) × SU(2) × U(1) → F4CompactGroup`.** -/
def smF4 : SU3 × SU2 × Circle →* F4CompactGroup where
  toFun g := Classical.choose (exists_f4_psiMat g.1 g.2.1 g.2.2)
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    rw [Classical.choose_spec (exists_f4_psiMat (1 : SU3 × SU2 × Circle).1 _ _)]
    exact psiMat_one
  map_mul' g g' := by
    apply Subtype.ext; apply Subtype.ext
    change (Classical.choose (exists_f4_psiMat (g * g').1 (g * g').2.1 (g * g').2.2)).1.1
      = (Classical.choose (exists_f4_psiMat g.1 g.2.1 g.2.2)).1.1
        * (Classical.choose (exists_f4_psiMat g'.1 g'.2.1 g'.2.2)).1.1
    rw [Classical.choose_spec (exists_f4_psiMat _ _ _),
      Classical.choose_spec (exists_f4_psiMat _ _ _),
      Classical.choose_spec (exists_f4_psiMat _ _ _), psiMat_mul]
    rfl

theorem smF4_coe (g : SU3 × SU2 × Circle) :
    ((smF4 g).1.1 : Matrix (Fin 26) (Fin 26) ℂ) = psiMat g.1.1 g.2.1.1 g.2.2 :=
  Classical.choose_spec (exists_f4_psiMat g.1 g.2.1 g.2.2)

theorem smF4_eq_one_iff (g : SU3 × SU2 × Circle) :
    smF4 g = 1 ↔ dmat g.1.1 g.2.1.1 g.2.2 = 1 := by
  rw [← psiMat_eq_one_iff, ← smF4_coe]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply Subtype.ext; apply Subtype.ext; exact h

/-! ### The kernel is the six, and the element of order three -/

theorem map_conj_smul_one {n : Type*} [DecidableEq n] (c : ℂ) :
    (c • (1 : Matrix n n ℂ)).map (starRingEnd ℂ) = (starRingEnd ℂ) c • (1 : Matrix n n ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem smul_one_kronecker_smul_one (a b : ℂ) :
    (a • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ (b • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (a * b) • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]

theorem smul_one_kronecker_smul_one' (a b : ℂ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ (b • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      = (a * b) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]

/-- **The kernel.** The block-diagonal matrix of a triple is one exactly on the kernel of
`smHom`: the six elements `(z⁻², z³, z)`, `z⁶ = 1`. -/
theorem dmat_eq_one_iff_mem_ker (g : SU3 × SU2 × Circle) :
    dmat g.1.1 g.2.1.1 g.2.2 = 1 ↔ g ∈ smHom.ker := by
  obtain ⟨A, B, z⟩ := g
  have hz0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hc : (starRingEnd ℂ) (z : ℂ) * z = 1 := coe_conj_mul z
  have hconj : (starRingEnd ℂ) (z : ℂ) = (z : ℂ)⁻¹ := eq_inv_of_mul_eq_one_left hc
  rw [mem_ker_iff]
  change dmat A.1 B.1 z = 1 ↔ A.1 = ((z⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    ∧ B.1 = ((z ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [Circle.coe_pow, Circle.coe_pow, Circle.coe_inv]
  constructor
  · intro h
    rw [← blk_one] at h
    obtain ⟨hV, hS, hL, -⟩ := blk_injective h
    have hA : A.1 = ((z : ℂ)⁻¹ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      have := congrArg (fun M ↦ ((z : ℂ)⁻¹ ^ 2) • M) hV
      simp only [smul_smul] at this
      rw [← this]
      have h1 : (z : ℂ)⁻¹ ^ 2 * (z : ℂ) ^ 2 = 1 := by field_simp
      rw [h1, one_smul]
    have hB : B.1 = ((z : ℂ)⁻¹ ^ 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have := congrArg (fun M ↦ ((z : ℂ)⁻¹ ^ 3) • M) hL
      simp only [smul_smul] at this
      rw [← this]
      have h1 : (z : ℂ)⁻¹ ^ 3 * (z : ℂ) ^ 3 = 1 := by field_simp
      rw [h1, one_smul]
    have h6 : (z : ℂ) ^ 6 = 1 := by
      rw [hA, hB, smul_smul, smul_one_kronecker_smul_one, hconj] at hS
      have h00 := congrFun (congrFun hS (0, 0)) (0, 0)
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      field_simp at h00
      exact h00.symm
    refine ⟨hA, ?_⟩
    rw [hB]
    congr 1
    field_simp
    linear_combination -h6
  · rintro ⟨hA, hB⟩
    have h6 : (z : ℂ) ^ 6 = 1 := by
      have hg : ((A, B, z) : SU3 × SU2 × Circle) ∈ smHom.ker := by
        rw [mem_ker_iff]
        change A.1 = ((z⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
          ∧ B.1 = ((z ^ 3 : Circle) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        rw [Circle.coe_pow, Circle.coe_pow, Circle.coe_inv]
        exact ⟨hA, hB⟩
      have := congrArg (fun c : Circle ↦ (c : ℂ)) (pow_six_of_mem_ker hg)
      simpa using this
    unfold dmat
    rw [hA, hB, ← blk_one, map_conj_smul_one, smul_smul, smul_smul, smul_smul,
      smul_one_kronecker_smul_one, smul_one_kronecker_smul_one', map_pow, hconj]
    have e1 : (z : ℂ) ^ 2 * (z : ℂ)⁻¹ ^ 2 = 1 := by field_simp
    have e2 : (z : ℂ)⁻¹ * (z : ℂ)⁻¹ ^ 2 * (z : ℂ) ^ 3 = 1 := by field_simp
    have e3 : (z : ℂ) ^ 3 * (z : ℂ) ^ 3 = 1 := by rw [← h6]; ring
    have e4 : (z : ℂ) ^ 3 * (z : ℂ)⁻¹ ^ 3 = 1 := by field_simp
    rw [e1, e2, e3, e4, one_smul, one_smul, one_smul, one_smul]

/-- The kernel of the homomorphism into `F4CompactGroup` is the kernel of `smHom`. -/
theorem smF4_ker : smF4.ker = smHom.ker := by
  ext g
  rw [MonoidHom.mem_ker, smF4_eq_one_iff, dmat_eq_one_iff_mem_ker]

/-- The quotient by the six, into `F4CompactGroup`. -/
def smQuotientIntoF4 : (SU3 × SU2 × Circle) ⧸ smHom.ker →* F4CompactGroup :=
  QuotientGroup.lift smHom.ker smF4 fun g hg ↦ by
    rw [← smF4_ker] at hg
    exact hg

theorem smQuotientIntoF4_injective : Function.Injective smQuotientIntoF4 := by
  rw [injective_iff_map_eq_one]
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    intro h
    have hg : g ∈ smF4.ker := h
    rw [smF4_ker] at hg
    exact (QuotientGroup.eq_one_iff g).mpr hg

/-- **G3-e3.** The block-diagonal subgroup `S(U(3) × U(2))` of `SU(5)`, into `F4CompactGroup`. -/
def blockDiagonalIntoF4 : blockDiagonal →* F4CompactGroup :=
  smQuotientIntoF4.comp smQuotientEquiv.symm.toMonoidHom

theorem blockDiagonalIntoF4_injective : Function.Injective blockDiagonalIntoF4 :=
  smQuotientIntoF4_injective.comp smQuotientEquiv.symm.injective

/-- The element of order three of the circle. -/
def omega3 : Circle := Circle.exp (2 * Real.pi / 3)

theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  unfold omega3
  have h : ((3 : ℕ) : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi := by push_cast; ring
  rw [← Circle.exp_natCast_mul, h, Circle.exp_two_pi]

theorem omega3_ne_one : omega3 ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3 : (3 : ℝ) * n = 1 := by
    field_simp at hn
    linarith
  have h3' : (3 : ℤ) * n = 1 := by exact_mod_cast h3
  omega

/-- The image of the hypercharge element of order three. -/
def sigmaF4 : F4CompactGroup := smF4 (1, 1, omega3)

theorem sigmaF4_pow_three : sigmaF4 ^ 3 = 1 := by
  have h : ((1, 1, omega3) : SU3 × SU2 × Circle) ^ 3 = 1 := by
    rw [Prod.pow_mk, Prod.pow_mk, one_pow, one_pow, omega3_pow_three]; rfl
  unfold sigmaF4
  rw [← map_pow, h, map_one]

theorem sigmaF4_ne_one : sigmaF4 ≠ 1 := by
  intro h
  have hk : ((1, 1, omega3) : SU3 × SU2 × Circle) ∈ smHom.ker := by
    rw [← smF4_ker]; exact h
  have h1 := ((mem_ker_iff _).mp hk).1
  have h00 := congrFun (congrFun h1 0) 0
  have hc : ((omega3⁻¹ ^ 2 : Circle) : ℂ) = 1 := by
    have : ((1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 1 := by
      change (1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 1; simp
    change ((1 : SU3) : Matrix (Fin 3) (Fin 3) ℂ) 0 0
      = (((omega3⁻¹ ^ 2 : Circle) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 0 at h00
    rw [this] at h00
    simpa using h00.symm
  have h2 : omega3⁻¹ ^ 2 = 1 := Circle.ext hc
  have h2' : omega3 ^ 2 = 1 := by rw [inv_pow, inv_eq_one] at h2; exact h2
  have : omega3 = 1 := by
    calc omega3 = omega3 ^ 3 * (omega3 ^ 2)⁻¹ := by group
      _ = 1 := by rw [omega3_pow_three, h2', inv_one, mul_one]
  exact omega3_ne_one this

/-- **G3-e4.** The image of `(1, 1, ω)` is an element of order three. -/
theorem orderOf_sigmaF4 : orderOf sigmaF4 = 3 :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  orderOf_eq_prime sigmaF4_pow_three sigmaF4_ne_one

/-- **G3-e4.** The image of the homomorphism lies in the centraliser of the element of order
three. -/
theorem smF4_range_le_centralizer : smF4.range ≤ Subgroup.centralizer {sigmaF4} := by
  rintro _ ⟨g, rfl⟩
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  unfold sigmaF4
  rw [← map_mul, ← map_mul]
  congr 1
  ext : 1
  · simp
  · ext : 1
    · simp
    · exact mul_comm _ _

theorem blockDiagonalIntoF4_range : blockDiagonalIntoF4.range = smF4.range := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (smQuotientEquiv.symm b)
    refine ⟨g, ?_⟩
    change smF4 g = smQuotientIntoF4 (smQuotientEquiv.symm b)
    rw [← hg]; rfl
  · rintro ⟨g, rfl⟩
    refine ⟨smQuotientEquiv (QuotientGroup.mk g), ?_⟩
    change smQuotientIntoF4 (smQuotientEquiv.symm (smQuotientEquiv (QuotientGroup.mk g))) = smF4 g
    rw [MulEquiv.symm_apply_apply]; rfl

/-- **G3-e. THE GROUP OF THE STANDARD MODEL INSIDE THE COMPACT GROUP `F₄`.** The block-diagonal
subgroup `S(U(3) × U(2))` of `SU(5)`, which is the quotient of `SU(3) × SU(2) × U(1)` by the six,
has an injective homomorphism into `F4CompactGroup`; the image holds an element of order three,
the image of the hypercharge `(1, 1, e^{2πi/3})`, and lies in its centraliser. -/
theorem standardModel_in_F4 :
    Function.Injective blockDiagonalIntoF4 ∧ orderOf sigmaF4 = 3 ∧
      sigmaF4 ∈ blockDiagonalIntoF4.range ∧
      blockDiagonalIntoF4.range ≤ Subgroup.centralizer {sigmaF4} := by
  refine ⟨blockDiagonalIntoF4_injective, orderOf_sigmaF4, ?_, ?_⟩
  · rw [blockDiagonalIntoF4_range]; exact ⟨_, rfl⟩
  · rw [blockDiagonalIntoF4_range]; exact smF4_range_le_centralizer

end F4

end Aperanton.StandardModelQuotient
