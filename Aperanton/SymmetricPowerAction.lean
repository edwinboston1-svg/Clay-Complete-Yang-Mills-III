/-
  Aperanton/SymmetricPowerAction.lean

  THE ACTION OF `M₂(ℤ)` ON THE POLYNOMIALS OF DEGREE AT MOST `m`, AT EVERY `m`: THE SYMMETRIC POWER OF A TWO BY
  TWO MATRIX, THE REPRESENTATION OF THE GROUP RING `Rp`, AND THE SLASH ACTION OF THE WEIGHT `−m` ON FUNCTIONS.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 69, items SA1 to SA4, staked at 524425b4d3 before this file existed.  Seat bb5b99c7, 2026-11-17.

  WHAT THIS FILE PROVES.
    SA1  `symMat m a b c d`, the matrix on `Fin (m + 1) → R` whose column `j` is the coefficients of
         `(aX + bY)^(m-j) (cX + dY)^j`; `sym_evalHomog`:
         `evalHomog m (symMat m a b c d *ᵥ v) X Y = evalHomog m v (aX + bY) (cX + dY)`; `symMat_map`.
    SA2  Over an infinite integral domain: `evalHomog_injective`; `symMat_mul` (the product, in the other order);
         `symMat_one`; `symMat_neg` for `m` even.
    SA3  `matOfZ m M`, `matRp m ξ` over `ℚ` for `M : Mat2Z`, `ξ : Rp`; `matOfZ_mul`, `matOfZ_matI`, and for `m`
         even `matOfZ_neg`, `matOfZ_norm`, `matRp_lAct_mul`, `matRp_rAct_mul`.
    SA4  `slashM m f M z = (cz + d)^m f((az + b)/(cz + d))`, `slashRp m f ξ`, `evalPoly m v z = Σ_j v_j z^(m-j)`;
         `slashM_evalPoly`, `slashRp_evalPoly`: `slashRp m (evalPoly m v) ξ z = evalPoly m (matRpC m ξ *ᵥ v) z` on the
         upper half plane; for `m` even `slashM_neg`, `slashM_norm`, `slashRp_lAct`, `slashRp_rAct`; `slashM_mul`.

  The weight-twelve modules `PopaZagierAlgebra` and `EichlerSelbergTwelve` (desk agy-r2) hold these objects at
  `m = 10` (`sym10Mat`, `matOfZ`, `matRp`, `slashM10`, `slashRp`, `evalPoly10C`); this file follows their proofs
  with the weight as a parameter.  Three of their proofs are by expansion at the size eleven and are replaced:
  the injectivity of `evalHomog` (here by a polynomial with infinitely many roots), the sign (here by
  `(-1)^m = 1`), the unit.  What names no weight there is used as it is: `Mat2Z`, `CanonMat`, `Rp`, `actEquiv`,
  `mulLinStep`, `evalHomogN`, `evalHomogN_mulLinStep`, `denom_ne_zero_of_det_pos`, `moebius_mem_UHP_of_det_pos`.

  NOT IN THIS FILE: the trace of `symMat m`, the Hecke operator on the period vector, the trace formula.

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.EichlerSelbergTwelve

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.SymmetricPowerAction

open Finset Matrix
open Aperanton.PopaZagierCones
open Aperanton.PopaZagierAlgebra (mulLinStep evalHomogN evalHomogN_mulLinStep)
open Aperanton.EichlerBridgeTwelve (UHP)
open Aperanton.EichlerSelbergTwelve (denom_ne_zero_of_det_pos moebius_mem_UHP_of_det_pos)

/-! ### A. SA1: the symmetric power of a two by two matrix -/

section Ring

variable {R : Type*} [CommRing R]

theorem mulLinStep_support' (p q : R) (m : ℕ) (f : ℕ → R) (hf : ∀ i : ℕ, m < i → f i = 0) :
    ∀ i : ℕ, m + 1 < i → mulLinStep p q f i = 0 := by
  intro i hi
  cases i with
  | zero => omega
  | succ k =>
    simp only [mulLinStep]
    rw [hf (k + 1) (by omega), hf k (by omega)]
    ring

theorem iter_mulLinStep_eval' (p q : R) :
    ∀ (k m : ℕ) (f : ℕ → R), (∀ i : ℕ, m < i → f i = 0) → ∀ X Y : R,
      (∀ i : ℕ, m + k < i → ((mulLinStep p q)^[k] f) i = 0) ∧
      evalHomogN (m + k) ((mulLinStep p q)^[k] f) X Y =
        (p * X + q * Y) ^ k * evalHomogN m f X Y
  | 0, m, f, hf, X, Y => by
    simp only [Function.iterate_zero, id_eq, Nat.add_zero, pow_zero]
    exact ⟨hf, by ring⟩
  | k + 1, m, f, hf, X, Y => by
    obtain ⟨hsupp, hev⟩ := iter_mulLinStep_eval' p q k m f hf X Y
    rw [Function.iterate_succ_apply', show m + (k + 1) = (m + k) + 1 by omega]
    refine ⟨mulLinStep_support' p q (m + k) _ hsupp, ?_⟩
    rw [evalHomogN_mulLinStep p q (m + k) _ hsupp X Y, hev, pow_succ']
    ring

/-- The coefficients of `(aX + bY)^(m-j) (cX + dY)^j`. -/
def symCol (m : ℕ) (a b c d : R) (j : ℕ) : ℕ → R :=
  (mulLinStep c d)^[j] ((mulLinStep a b)^[m - j] (fun i ↦ if i = 0 then 1 else 0))

/-- **SA1.** The matrix of `(a, b; c, d)` on the polynomials of degree at most `m`, the highest power of `X`
first: its column `j` is the coefficients of `(aX + bY)^(m-j) (cX + dY)^j`. -/
def symMat (m : ℕ) (a b c d : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦ symCol m a b c d j.val i.val

/-- The homogeneous polynomial `Σ_i v_i X^(m-i) Y^i`. -/
def evalHomog (m : ℕ) (v : Fin (m + 1) → R) (X Y : R) : R :=
  ∑ i : Fin (m + 1), v i * X ^ (m - i.val) * Y ^ i.val

theorem symCol_eval (m : ℕ) (a b c d : R) (j : Fin (m + 1)) (X Y : R) :
    ∑ i : Fin (m + 1), symCol m a b c d j.val i.val * X ^ (m - i.val) * Y ^ i.val =
      (a * X + b * Y) ^ (m - j.val) * (c * X + d * Y) ^ j.val := by
  have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hf0 : ∀ i : ℕ, 0 < i → (if i = 0 then (1 : R) else 0) = 0 := by
    intro i hi
    simp [Nat.ne_of_gt hi]
  obtain ⟨hsupp1, hev1⟩ := iter_mulLinStep_eval' a b (m - j.val) 0 _ hf0 X Y
  obtain ⟨_, hev2⟩ := iter_mulLinStep_eval' c d j.val (0 + (m - j.val)) _ hsupp1 X Y
  have hm : 0 + (m - j.val) + j.val = m := by omega
  have hsum_eq : (∑ i : Fin (m + 1), symCol m a b c d j.val i.val * X ^ (m - i.val) * Y ^ i.val) =
      evalHomogN (0 + (m - j.val) + j.val) (symCol m a b c d j.val) X Y := by
    rw [hm]
    unfold evalHomogN
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ symCol m a b c d j.val i * X ^ (m - i) * Y ^ i) (m + 1)]
  have hev0 : evalHomogN 0 (fun i : ℕ ↦ if i = 0 then (1 : R) else 0) X Y = 1 := by
    simp [evalHomogN]
  rw [hsum_eq]
  unfold symCol
  rw [hev2, hev1, hev0]
  ring

/-- **SA1.** The matrix `symMat m a b c d` is the substitution `(X, Y) ↦ (aX + bY, cX + dY)`. -/
theorem sym_evalHomog (m : ℕ) (a b c d : R) (v : Fin (m + 1) → R) (X Y : R) :
    evalHomog m ((symMat m a b c d).mulVec v) X Y =
      evalHomog m v (a * X + b * Y) (c * X + d * Y) := by
  unfold evalHomog symMat
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∑ x : Fin (m + 1), symCol m a b c d j.val x.val * v j * X ^ (m - x.val) * Y ^ x.val) =
      v j * ∑ x : Fin (m + 1), symCol m a b c d j.val x.val * X ^ (m - x.val) * Y ^ x.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, symCol_eval m a b c d j]
  ring

theorem evalHomog_neg (m : ℕ) (hm : Even m) (v : Fin (m + 1) → R) (X Y : R) :
    evalHomog m v (-X) (-Y) = evalHomog m v X Y := by
  unfold evalHomog
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have h1 : (-1 : R) ^ (m - i.val) * (-1) ^ i.val = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi, hm.neg_one_pow]
  rw [neg_pow X, neg_pow Y]
  linear_combination (v i * X ^ (m - i.val) * Y ^ i.val) * h1

theorem mulLinStep_map {S : Type*} [CommRing S] (φ : R →+* S) (p q : R) (f : ℕ → R) (i : ℕ) :
    φ (mulLinStep p q f i) = mulLinStep (φ p) (φ q) (fun n ↦ φ (f n)) i := by
  cases i with
  | zero => simp [mulLinStep]
  | succ k => simp [mulLinStep]

theorem iterate_mulLinStep_map {S : Type*} [CommRing S] (φ : R →+* S) (p q : R) :
    ∀ (k : ℕ) (f : ℕ → R) (i : ℕ),
      φ (((mulLinStep p q)^[k] f) i) = ((mulLinStep (φ p) (φ q))^[k] (fun n ↦ φ (f n))) i
  | 0, _, _ => rfl
  | k + 1, f, i => by
    have hfun : (fun n ↦ φ (((mulLinStep p q)^[k] f) n)) =
        (mulLinStep (φ p) (φ q))^[k] (fun n ↦ φ (f n)) :=
      funext fun n ↦ iterate_mulLinStep_map φ p q k f n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mulLinStep_map, hfun]

/-- The symmetric power commutes with a homomorphism of rings. -/
theorem symMat_map {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (a b c d : R) :
    (symMat m a b c d).map φ = symMat m (φ a) (φ b) (φ c) (φ d) := by
  ext i j
  have h0 : (fun n : ℕ ↦ φ (if n = 0 then (1 : R) else 0)) = fun n : ℕ ↦ if n = 0 then (1 : S) else 0 := by
    funext n
    split_ifs <;> simp
  have h1 : (fun n ↦ φ (((mulLinStep a b)^[m - j.val] (fun i ↦ if i = 0 then (1 : R) else 0)) n)) =
      (mulLinStep (φ a) (φ b))^[m - j.val] (fun i ↦ if i = 0 then (1 : S) else 0) := by
    funext n
    rw [iterate_mulLinStep_map, h0]
  change φ (symCol m a b c d j.val i.val) = symCol m (φ a) (φ b) (φ c) (φ d) j.val i.val
  unfold symCol
  rw [iterate_mulLinStep_map, h1]

end Ring

/-! ### B. SA2: over an infinite integral domain -/

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [Infinite K]

/-- **SA2.** A vector is fixed by its homogeneous polynomial. -/
theorem evalHomog_injective (m : ℕ) {v w : Fin (m + 1) → K}
    (h : ∀ X Y : K, evalHomog m v X Y = evalHomog m w X Y) : v = w := by
  have hP : (∑ i : Fin (m + 1), Polynomial.monomial i.val (v i - w i) : Polynomial K) = 0 := by
    refine Polynomial.funext fun y ↦ ?_
    have hy := h 1 y
    unfold evalHomog at hy
    simp only [one_pow, mul_one] at hy
    have hsub : ∑ i : Fin (m + 1), (v i - w i) * y ^ i.val =
        ∑ i : Fin (m + 1), v i * y ^ i.val - ∑ i : Fin (m + 1), w i * y ^ i.val := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    rw [hsub, hy, sub_self]
  funext j
  have hc := congrArg (fun Q : Polynomial K ↦ Q.coeff j.val) hP
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single j] at hc
  · rw [Aperanton.HeckeSatake.ifPos rfl] at hc
    exact sub_eq_zero.mp hc
  · intro i _ hij
    have hne : i.val ≠ j.val := fun hval ↦ hij (Fin.ext hval)
    rw [Aperanton.HeckeSatake.ifNeg hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **SA2.** The symmetric power of a product is the product of the symmetric powers, in the other order. -/
theorem symMat_mul (m : ℕ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    symMat m (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) =
      symMat m a₂ b₂ c₂ d₂ * symMat m a₁ b₁ c₁ d₁ := by
  apply Matrix.ext_of_mulVec_single
  intro k
  apply evalHomog_injective
  intro X Y
  rw [← Matrix.mulVec_mulVec, sym_evalHomog, sym_evalHomog, sym_evalHomog]
  congr 1 <;> ring

/-- **SA2.** The symmetric power of the unit matrix. -/
theorem symMat_one (m : ℕ) : symMat m (1 : K) 0 0 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  apply evalHomog_injective
  intro X Y
  rw [sym_evalHomog, Matrix.one_mulVec]
  congr 1 <;> ring

/-- **SA2.** At an even `m` the symmetric power does not see the sign of the matrix. -/
theorem symMat_neg (m : ℕ) (hm : Even m) (a b c d : K) :
    symMat m (-a) (-b) (-c) (-d) = symMat m a b c d := by
  apply Matrix.ext_of_mulVec_single
  intro k
  apply evalHomog_injective
  intro X Y
  have e1 : -a * X + -b * Y = -(a * X + b * Y) := by ring
  have e2 : -c * X + -d * Y = -(c * X + d * Y) := by ring
  rw [sym_evalHomog, sym_evalHomog, e1, e2]
  exact evalHomog_neg m hm _ _ _

end Domain

/-! ### C. SA3: integer matrices and the group ring, over `ℚ` -/

/-- The matrix of `M : Mat2Z` on `Fin (m + 1) → ℚ`. -/
def matOfZ (m : ℕ) (M : Mat2Z) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  symMat m (M.a : ℚ) (M.b : ℚ) (M.c : ℚ) (M.d : ℚ)

theorem matOfZ_neg (m : ℕ) (hm : Even m) (M : Mat2Z) : matOfZ m M.neg = matOfZ m M := by
  unfold matOfZ Mat2Z.neg
  dsimp only
  rw [Int.cast_neg, Int.cast_neg, Int.cast_neg, Int.cast_neg]
  exact symMat_neg m hm _ _ _ _

theorem matOfZ_norm (m : ℕ) (hm : Even m) (M : Mat2Z) : matOfZ m M.norm = matOfZ m M := by
  unfold Mat2Z.norm
  split_ifs
  · rfl
  · exact matOfZ_neg m hm M

theorem matOfZ_mul (m : ℕ) (M₁ M₂ : Mat2Z) :
    matOfZ m (M₁.mul M₂) = matOfZ m M₂ * matOfZ m M₁ := by
  unfold matOfZ Mat2Z.mul
  dsimp only
  push_cast
  exact symMat_mul m _ _ _ _ _ _ _ _

theorem matOfZ_matI (m : ℕ) : matOfZ m matI = 1 := by
  unfold matOfZ matI
  dsimp only
  rw [Int.cast_one, Int.cast_zero]
  exact symMat_one m

/-- The representation of the group ring `Rp` on `Fin (m + 1) → ℚ` (contravariant: a right action). -/
noncomputable def matRp (m : ℕ) (ξ : Rp) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  ξ.sum fun M c ↦ c • matOfZ m M.1

theorem matRp_add (m : ℕ) (ξ η : Rp) : matRp m (ξ + η) = matRp m ξ + matRp m η := by
  unfold matRp
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])

theorem matRp_neg (m : ℕ) (ξ : Rp) : matRp m (-ξ) = -matRp m ξ := by
  unfold matRp
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by simp

theorem matRp_sub (m : ℕ) (ξ η : Rp) : matRp m (ξ - η) = matRp m ξ - matRp m η := by
  rw [sub_eq_add_neg, matRp_add, matRp_neg, sub_eq_add_neg]

theorem matRp_single (m : ℕ) (M : CanonMat) (c : ℚ) :
    matRp m (Finsupp.single M c) = c • matOfZ m M.1 := by
  unfold matRp
  rw [Finsupp.sum_single_index (by simp)]

/-- **SA3.** A left action of `Rp` is a multiplication on the right. -/
theorem matRp_lAct_mul (m : ℕ) (hm : Even m) (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (he : ∀ M : CanonMat, (e M).1 = (G.mul M.1).norm) (ξ : Rp) :
    matRp m (actEquiv e ξ) = matRp m ξ * matOfZ m G := by
  unfold matRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ c • matOfZ m M.1) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  unfold Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, matOfZ_norm m hm, matOfZ_mul, smul_mul_assoc]

/-- **SA3.** A right action of `Rp` is a multiplication on the left. -/
theorem matRp_rAct_mul (m : ℕ) (hm : Even m) (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (he : ∀ M : CanonMat, (e M).1 = (M.1.mul G).norm) (ξ : Rp) :
    matRp m (actEquiv e ξ) = matOfZ m G * matRp m ξ := by
  unfold matRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ c • matOfZ m M.1) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [add_smul])]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, matOfZ_norm m hm, matOfZ_mul, mul_smul_comm]

/-! ### D. SA4: the slash action of the weight `−m` on functions, and the polynomials -/

/-- The matrix of `M` over `ℂ`. -/
noncomputable def matOfZC (m : ℕ) (M : Mat2Z) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (matOfZ m M).map (Rat.castHom ℂ)

/-- The representation of `Rp` over `ℂ`. -/
noncomputable def matRpC (m : ℕ) (ξ : Rp) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (matRp m ξ).map (Rat.castHom ℂ)

theorem matOfZC_eq_symMat (m : ℕ) (M : Mat2Z) :
    matOfZC m M = symMat m (M.a : ℂ) (M.b : ℂ) (M.c : ℂ) (M.d : ℂ) := by
  unfold matOfZC matOfZ
  rw [symMat_map]
  simp

/-- The polynomial `Σ_j v_j z^(m-j)`. -/
def evalPoly (m : ℕ) (v : Fin (m + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin (m + 1), v j * z ^ (m - j.val)

/-- The slash action of the weight `−m`: `(f | M)(z) = (cz + d)^m f((az + b)/(cz + d))`. -/
noncomputable def slashM (m : ℕ) (f : ℂ → ℂ) (M : Mat2Z) (z : ℂ) : ℂ :=
  ((M.c : ℂ) * z + (M.d : ℂ)) ^ m *
    f (((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ)))

theorem slashM_neg (m : ℕ) (hm : Even m) (f : ℂ → ℂ) (M : Mat2Z) (z : ℂ) :
    slashM m f M.neg z = slashM m f M z := by
  unfold slashM Mat2Z.neg
  dsimp only
  rw [Int.cast_neg, Int.cast_neg, Int.cast_neg, Int.cast_neg]
  have h1 : -(M.c : ℂ) * z + -(M.d : ℂ) = -((M.c : ℂ) * z + (M.d : ℂ)) := by ring
  have h2 : -(M.a : ℂ) * z + -(M.b : ℂ) = -((M.a : ℂ) * z + (M.b : ℂ)) := by ring
  rw [h1, h2, hm.neg_pow, neg_div_neg_eq]

theorem slashM_norm (m : ℕ) (hm : Even m) (f : ℂ → ℂ) (M : Mat2Z) (z : ℂ) :
    slashM m f M.norm z = slashM m f M z := by
  unfold Mat2Z.norm
  split_ifs
  · rfl
  · exact slashM_neg m hm f M z

theorem slashM_mul (m : ℕ) (f : ℂ → ℂ) {M₁ M₂ : Mat2Z} (hd₂ : 0 < M₂.det)
    {z : ℂ} (hz : z ∈ UHP) :
    slashM m (fun w ↦ slashM m f M₁ w) M₂ z = slashM m f (M₁.mul M₂) z := by
  have hden₂ : (M₂.c : ℂ) * z + (M₂.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd₂ hz
  unfold slashM Mat2Z.mul
  dsimp only
  push_cast
  set w₂ := (M₂.c : ℂ) * z + (M₂.d : ℂ) with hw₂
  set u₂ := (M₂.a : ℂ) * z + (M₂.b : ℂ) with hu₂
  have hw_div : w₂ * (u₂ / w₂) = u₂ := mul_div_cancel₀ u₂ hden₂
  have hprod_den : w₂ * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) =
      ((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ)) := by
    calc w₂ * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ))
        = (M₁.c : ℂ) * (w₂ * (u₂ / w₂)) + w₂ * (M₁.d : ℂ) := by ring
      _ = (M₁.c : ℂ) * u₂ + w₂ * (M₁.d : ℂ) := by rw [hw_div]
      _ = _ := by rw [hu₂, hw₂]; ring
  have hprod_num : w₂ * ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ)) =
      ((M₁.a : ℂ) * (M₂.a : ℂ) + (M₁.b : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.a : ℂ) * (M₂.b : ℂ) + (M₁.b : ℂ) * (M₂.d : ℂ)) := by
    calc w₂ * ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ))
        = (M₁.a : ℂ) * (w₂ * (u₂ / w₂)) + w₂ * (M₁.b : ℂ) := by ring
      _ = (M₁.a : ℂ) * u₂ + w₂ * (M₁.b : ℂ) := by rw [hw_div]
      _ = _ := by rw [hu₂, hw₂]; ring
  have harg : ((M₁.a : ℂ) * (u₂ / w₂) + (M₁.b : ℂ)) / ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) =
      (((M₁.a : ℂ) * (M₂.a : ℂ) + (M₁.b : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.a : ℂ) * (M₂.b : ℂ) + (M₁.b : ℂ) * (M₂.d : ℂ))) /
      (((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ))) := by
    rw [← hprod_num, ← hprod_den, mul_div_mul_left _ _ hden₂]
  have hpow : w₂ ^ m * ((M₁.c : ℂ) * (u₂ / w₂) + (M₁.d : ℂ)) ^ m =
      (((M₁.c : ℂ) * (M₂.a : ℂ) + (M₁.d : ℂ) * (M₂.c : ℂ)) * z +
        ((M₁.c : ℂ) * (M₂.b : ℂ) + (M₁.d : ℂ) * (M₂.d : ℂ))) ^ m := by
    rw [← mul_pow, hprod_den]
  rw [← mul_assoc, hpow, harg]

/-- **SA4.** The slash action on a polynomial is the matrix on its coefficients. -/
theorem slashM_evalPoly (m : ℕ) (v : Fin (m + 1) → ℂ) {M : Mat2Z} (hd : 0 < M.det) {z : ℂ}
    (hz : z ∈ UHP) :
    slashM m (evalPoly m v) M z = evalPoly m ((matOfZC m M).mulVec v) z := by
  have hden : (M.c : ℂ) * z + (M.d : ℂ) ≠ 0 := denom_ne_zero_of_det_pos hd hz
  have hev_z1 : ∀ w : Fin (m + 1) → ℂ, evalPoly m w z = evalHomog m w z 1 := by
    intro w
    unfold evalPoly evalHomog
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]
  rw [hev_z1 ((matOfZC m M).mulVec v), matOfZC_eq_symMat, sym_evalHomog]
  unfold slashM evalPoly evalHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
  have hsplit : ((M.c : ℂ) * z + (M.d : ℂ)) ^ m =
      ((M.c : ℂ) * z + (M.d : ℂ)) ^ (m - j.val) * ((M.c : ℂ) * z + (M.d : ℂ)) ^ j.val := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hdiv_pow : ((M.c : ℂ) * z + (M.d : ℂ)) ^ (m - j.val) *
      ((((M.a : ℂ) * z + (M.b : ℂ)) / ((M.c : ℂ) * z + (M.d : ℂ))) ^ (m - j.val)) =
      ((M.a : ℂ) * z + (M.b : ℂ)) ^ (m - j.val) := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hden)]
  rw [hsplit, mul_one, mul_one]
  linear_combination (v j * ((M.c : ℂ) * z + (M.d : ℂ)) ^ j.val) * hdiv_pow

/-- The slash action, extended to the group ring `Rp`. -/
noncomputable def slashRp (m : ℕ) (f : ℂ → ℂ) (ξ : Rp) (z : ℂ) : ℂ :=
  ξ.sum fun M c ↦ (c : ℂ) * slashM m f M.1 z

theorem slashRp_add (m : ℕ) (f : ℂ → ℂ) (ξ η : Rp) (z : ℂ) :
    slashRp m f (ξ + η) z = slashRp m f ξ z + slashRp m f η z := by
  unfold slashRp
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem slashRp_neg (m : ℕ) (f : ℂ → ℂ) (ξ : Rp) (z : ℂ) :
    slashRp m f (-ξ) z = -slashRp m f ξ z := by
  unfold slashRp
  rw [Finsupp.sum_neg_index (fun _ ↦ by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun M _ ↦ by push_cast; ring

theorem slashRp_sub (m : ℕ) (f : ℂ → ℂ) (ξ η : Rp) (z : ℂ) :
    slashRp m f (ξ - η) z = slashRp m f ξ z - slashRp m f η z := by
  rw [sub_eq_add_neg, slashRp_add, slashRp_neg, sub_eq_add_neg]

theorem slashRp_single (m : ℕ) (f : ℂ → ℂ) (M : CanonMat) (c : ℚ) (z : ℂ) :
    slashRp m f (Finsupp.single M c) z = (c : ℂ) * slashM m f M.1 z := by
  unfold slashRp
  rw [Finsupp.sum_single_index (by simp)]

/-- **SA4.** A left action of `Rp`, read on functions. -/
theorem slashRp_lAct (m : ℕ) (hm : Even m) (f : ℂ → ℂ) (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (he : ∀ M : CanonMat, (e M).1 = (G.mul M.1).norm) (ξ : Rp) {z : ℂ} (hz : z ∈ UHP) :
    slashRp m f (actEquiv e ξ) z = slashRp m (fun w ↦ slashM m f G w) ξ z := by
  unfold slashRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ (c : ℂ) * slashM m f M.1 z) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, slashM_norm m hm, ← slashM_mul m f M.2.1 hz]

/-- **SA4.** A right action of `Rp`, read on functions. -/
theorem slashRp_rAct (m : ℕ) (hm : Even m) (f : ℂ → ℂ) (e : CanonMat ≃ CanonMat) (G : Mat2Z)
    (hdG : G.det = 1) (he : ∀ M : CanonMat, (e M).1 = (M.1.mul G).norm) (ξ : Rp) {z : ℂ}
    (hz : z ∈ UHP) :
    slashRp m f (actEquiv e ξ) z = slashM m (fun w ↦ slashRp m f ξ w) G z := by
  unfold slashRp actEquiv
  change (Finsupp.mapDomain e ξ).sum (fun M c ↦ (c : ℂ) * slashM m f M.1 z) = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
  unfold Finsupp.sum
  have hG : slashM m (fun w ↦ ∑ x ∈ ξ.support, (ξ x : ℂ) * slashM m f x.1 w) G z =
      ∑ x ∈ ξ.support, (ξ x : ℂ) * (((G.c : ℂ) * z + (G.d : ℂ)) ^ m *
        slashM m f x.1 (((G.a : ℂ) * z + (G.b : ℂ)) / ((G.c : ℂ) * z + (G.d : ℂ)))) := by
    unfold slashM
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hG]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  dsimp only
  rw [he M, slashM_norm m hm, ← slashM_mul m f (by omega) hz]
  rfl

/-- **SA4.** The slash action of the group ring on a polynomial is the representation on its coefficients. -/
theorem slashRp_evalPoly (m : ℕ) (v : Fin (m + 1) → ℂ) (ξ : Rp) {z : ℂ} (hz : z ∈ UHP) :
    slashRp m (evalPoly m v) ξ z = evalPoly m ((matRpC m ξ).mulVec v) z := by
  unfold slashRp matRpC matRp Finsupp.sum
  have h1 : ∀ M ∈ ξ.support,
      (ξ M : ℂ) * slashM m (evalPoly m v) M.1 z =
      ∑ j : Fin (m + 1), ((ξ M : ℂ) * ((matOfZC m M.1).mulVec v j)) * z ^ (m - j.val) := by
    intro M _
    rw [slashM_evalPoly m v M.2.1 hz]
    unfold evalPoly
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold evalPoly
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
  unfold matOfZC
  simp only [Matrix.map_apply, eq_ratCast]
  ring

end Aperanton.SymmetricPowerAction
