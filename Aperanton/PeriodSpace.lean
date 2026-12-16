/-
  Aperanton/PeriodSpace.lean

  THE PERIOD SPACE `W_m = ker (1 + S) ⊓ ker (1 + U + U²)` IN THE POLYNOMIALS OF DEGREE AT MOST `m`: THE TWO KERNELS
  SPAN, ITS DIMENSION IS `2 dim S_{m+2} + 1`, AND AN OPERATOR THAT EXCHANGES THE TWO KERNELS HAS THE SAME TRACE ON
  `W_m` AS ON THE WHOLE SPACE.

  Page: DOCS/III-THE-LANGLANDS-KERNEL-THE-HECKE-ALGEBRA-AT-A-PRIME-THE-SATAKE-TRANSFORM-IN-RANK-ONE-AND-THE-CENTRE-DUALITY.md,
  section 73, module B, items PS1 to PS4, staked at dc3c981876 before this file existed.  Seat bb5b99c7,
  2026-11-18.  They are the nodes (N1c), (N1d) of the route of 63.3.

  WHAT THIS FILE PROVES.
    PS1  `trace_restrict_inf_of_swap`: over a field, in finite dimension, if `A ⊔ B = ⊤`, `T A ⊆ B`, `T B ⊆ A`,
         then the trace of `T` on `A ⊓ B` is the trace of `T`.  Under it `trace_of_exact`: the trace along a
         short exact sequence.
    PS2  `kerS_sup_kerU`: for `m` even, `m ≥ 1`, `ker (1 + S) ⊔ ker (1 + U + U²) = ⊤` in `Fin (m + 1) → ℂ`.
    PS3  `finrank_periodSpace`: for `m` even, `m ≥ 2`,
         `finrank (periodSpace m) = 2 * finrank (cuspFormSubmodule 𝒮ℒ (m + 2)) + 1`.
    PS4  `pzTtilde_swap`, `trace_pzTtilde_periodSpace`: for `m` even, `m ≥ 1`, `matRpC m (pzTtilde p)` exchanges
         the two kernels, and its trace on `periodSpace m` is `Matrix.trace (matRpC m (pzTtilde p))`.

  THE ROAD.  PS1: `(a, b) ↦ (T b, T a)` on `A × B` has the trace zero; `(a, b) ↦ a + b` is onto `V`, its kernel
  is `{(w, -w)}`, on which the swap is `-T`.  PS2: `T = S U` on `V` (at an even `m`), so the range of `1 - T` lies
  in the sum; the matrix of `T` is lower triangular with ones on the diagonal and `m - j` under it; `(1 - S) e_m =
  e_m - e_0`.  PS3: `(1 - S)/2` and `((1 - U) + (1 - U²))/3` are projections on the two kernels, the trace of a
  projection is the dimension of its range, the traces of `S`, `U`, `U²` are `heckeSeq 0 1 m`, `heckeSeq 1 1 m`,
  `heckeSeq (-1) 1 m` (`SymmetricPowerTrace`), of the periods 4, 6, 3; against Mathlib's `dimension_level_one` in
  the six classes of `m` modulo 12.  PS4: property (B) of Popa and Zagier (`pz_thm4a_propB`, desk agy-r2).

  Textbook mathematics, W = 0: the claim is the build.
-/
module

public import Mathlib
public import Aperanton.SymmetricPowerTrace

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false

@[expose] public section

namespace Aperanton.PeriodSpace

open UpperHalfPlane ModularForm Matrix Filter
open scoped MatrixGroups Manifold Topology
open Aperanton.HeckeSatake
open Aperanton.PopaZagierCones
open Aperanton.PopaZagierAlgebra (mulLinStep)
open Aperanton.SymmetricPowerAction Aperanton.SymmetricPowerTrace

/-! ### A. PS1: the trace along a short exact sequence, and the swap -/

section LinearAlgebra

variable {K : Type*} [Field K]

section Exact

variable {W E V : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The trace along a short exact sequence `0 → W → E → V → 0` with compatible endomorphisms. -/
theorem trace_of_exact (j : W →ₗ[K] E) (φ : E →ₗ[K] V) (hj : Function.Injective j)
    (hφ : Function.Surjective φ) (hφj : ∀ w, φ (j w) = 0) (hex : ∀ x, φ x = 0 → ∃ w, j w = x)
    (TW : W →ₗ[K] W) (T' : E →ₗ[K] E) (T : V →ₗ[K] V)
    (h1 : ∀ w, T' (j w) = j (TW w)) (h2 : ∀ x, φ (T' x) = T (φ x)) :
    LinearMap.trace K E T' = LinearMap.trace K W TW + LinearMap.trace K V T := by
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective φ (LinearMap.range_eq_top.mpr hφ)
  obtain ⟨r₀, hr₀⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  have hσ' : ∀ v, φ (σ v) = v := fun v ↦ LinearMap.congr_fun hσ v
  have hr₀' : ∀ w, r₀ (j w) = w := fun w ↦ LinearMap.congr_fun hr₀ w
  have hjr : ∀ x, j (r₀ (x - σ (φ x))) = x - σ (φ x) := by
    intro x
    have h0 : φ (x - σ (φ x)) = 0 := by rw [map_sub, hσ', sub_self]
    obtain ⟨w, hw⟩ := hex _ h0
    rw [← hw, hr₀']
  have hsplit : T' = (T' ∘ₗ j) ∘ₗ (r₀ ∘ₗ (LinearMap.id - σ ∘ₗ φ)) + (T' ∘ₗ σ) ∘ₗ φ := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hjr, ← map_add, sub_add_cancel]
  have e1 : (r₀ ∘ₗ (LinearMap.id - σ ∘ₗ φ)) ∘ₗ (T' ∘ₗ j) = TW := by
    ext w
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [h1, hφj, map_zero, sub_zero, hr₀']
  have e2 : φ ∘ₗ (T' ∘ₗ σ) = T := by
    ext v
    simp only [LinearMap.comp_apply]
    rw [h2, hσ']
  conv_lhs => rw [hsplit]
  rw [map_add, LinearMap.trace_comp_comm', e1, LinearMap.trace_comp_comm', e2]

end Exact

section Swap

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (T : V →ₗ[K] V) (A B : Submodule K V)

/-- `(a, b) ↦ (T b, T a)` on `A × B`, for an operator that exchanges `A` and `B`. -/
def swapMap (hA : ∀ v ∈ A, T v ∈ B) (hB : ∀ v ∈ B, T v ∈ A) : (A × B) →ₗ[K] (A × B) :=
  (LinearMap.inl K A B ∘ₗ T.restrict hB) ∘ₗ LinearMap.snd K A B +
    (LinearMap.inr K A B ∘ₗ T.restrict hA) ∘ₗ LinearMap.fst K A B

omit [FiniteDimensional K V] in
theorem swapMap_apply (hA : ∀ v ∈ A, T v ∈ B) (hB : ∀ v ∈ B, T v ∈ A) (x : A × B) :
    swapMap T A B hA hB x = (T.restrict hB x.2, T.restrict hA x.1) := by
  unfold swapMap
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- `(a, b) ↦ a + b`. -/
def sumMap : (A × B) →ₗ[K] V := A.subtype.coprod B.subtype

omit [FiniteDimensional K V] in
theorem sumMap_apply (x : A × B) : sumMap A B x = (x.1 : V) + (x.2 : V) := by
  unfold sumMap
  rw [LinearMap.coprod_apply, Submodule.subtype_apply, Submodule.subtype_apply]

/-- `w ↦ (w, -w)`. -/
def diagMap : ↥(A ⊓ B) →ₗ[K] (A × B) :=
  LinearMap.inl K A B ∘ₗ Submodule.inclusion inf_le_left -
    LinearMap.inr K A B ∘ₗ Submodule.inclusion inf_le_right

omit [FiniteDimensional K V] in
theorem diagMap_apply (w : ↥(A ⊓ B)) :
    diagMap A B w = (Submodule.inclusion inf_le_left w, -Submodule.inclusion inf_le_right w) := by
  unfold diagMap
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, Prod.mk_sub_mk, sub_zero, zero_sub]

/-- **PS1.** An operator that exchanges two subspaces whose sum is the whole space has the same trace on
their intersection as on the whole space. -/
theorem trace_restrict_inf_of_swap (hAB : A ⊔ B = ⊤) (hA : ∀ v ∈ A, T v ∈ B)
    (hB : ∀ v ∈ B, T v ∈ A) (hW : ∀ v ∈ A ⊓ B, T v ∈ A ⊓ B) :
    LinearMap.trace K ↥(A ⊓ B) (T.restrict hW) = LinearMap.trace K V T := by
  have ha : LinearMap.trace K (A × B)
      ((LinearMap.inl K A B ∘ₗ T.restrict hB) ∘ₗ LinearMap.snd K A B) = 0 := by
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, LinearMap.snd_comp_inl,
      LinearMap.zero_comp, map_zero]
  have hb : LinearMap.trace K (A × B)
      ((LinearMap.inr K A B ∘ₗ T.restrict hA) ∘ₗ LinearMap.fst K A B) = 0 := by
    rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, LinearMap.fst_comp_inr,
      LinearMap.zero_comp, map_zero]
  have h0 : LinearMap.trace K (A × B) (swapMap T A B hA hB) = 0 := by
    unfold swapMap
    rw [map_add, ha, hb, add_zero]
  have hj : Function.Injective (diagMap A B) := by
    intro w₁ w₂ h
    have h' := congrArg Prod.fst h
    rw [diagMap_apply, diagMap_apply] at h'
    exact Submodule.inclusion_injective _ h'
  have hφ : Function.Surjective (sumMap A B) := by
    rw [← LinearMap.range_eq_top]
    unfold sumMap
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype, hAB]
  have hφj : ∀ w, sumMap A B (diagMap A B w) = 0 := by
    intro w
    rw [sumMap_apply, diagMap_apply]
    change (w : V) + -(w : V) = 0
    exact add_neg_cancel _
  have hex : ∀ x, sumMap A B x = 0 → ∃ w, diagMap A B w = x := by
    intro x hx
    rw [sumMap_apply] at hx
    have hx2 : (x.1 : V) = -(x.2 : V) := eq_neg_of_add_eq_zero_left hx
    have hmemB : (x.1 : V) ∈ B := by
      rw [hx2]
      exact B.neg_mem x.2.2
    refine ⟨⟨(x.1 : V), Submodule.mem_inf.mpr ⟨x.1.2, hmemB⟩⟩, ?_⟩
    rw [diagMap_apply]
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change -(x.1 : V) = (x.2 : V)
    rw [hx2, neg_neg]
  have h1 : ∀ w, swapMap T A B hA hB (diagMap A B w) = diagMap A B ((-(T.restrict hW)) w) := by
    intro w
    rw [swapMap_apply, diagMap_apply, diagMap_apply]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change T (-(w : V)) = -(T (w : V))
      rw [map_neg]
    · change T (w : V) = -(-(T (w : V)))
      rw [neg_neg]
  have h2 : ∀ x, sumMap A B (swapMap T A B hA hB x) = T (sumMap A B x) := by
    intro x
    rw [sumMap_apply, swapMap_apply, sumMap_apply, map_add]
    exact add_comm _ _
  have key := trace_of_exact (diagMap A B) (sumMap A B) hj hφ hφj hex (-(T.restrict hW))
    (swapMap T A B hA hB) T h1 h2
  rw [h0, map_neg] at key
  exact neg_add_eq_zero.mp key.symm

omit [FiniteDimensional K V] in
/-- An operator that exchanges `A` and `B` sends `A ⊓ B` into itself. -/
theorem inf_mapsTo_of_swap (hA : ∀ v ∈ A, T v ∈ B) (hB : ∀ v ∈ B, T v ∈ A) :
    ∀ v ∈ A ⊓ B, T v ∈ A ⊓ B := fun v hv ↦
  Submodule.mem_inf.mpr ⟨hB v (Submodule.mem_inf.mp hv).2, hA v (Submodule.mem_inf.mp hv).1⟩

/-- **PS1, as staked.** -/
theorem trace_inf_of_swap (hAB : A ⊔ B = ⊤) (hA : ∀ v ∈ A, T v ∈ B) (hB : ∀ v ∈ B, T v ∈ A) :
    LinearMap.trace K ↥(A ⊓ B) (T.restrict (inf_mapsTo_of_swap T A B hA hB)) =
      LinearMap.trace K V T :=
  trace_restrict_inf_of_swap T A B hAB hA hB (inf_mapsTo_of_swap T A B hA hB)

end Swap

end LinearAlgebra

/-! ### B. Two identities of matrices -/

section MatrixIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem one_add_mul_one_sub {S : Matrix n n ℂ} (hS : S * S = 1) : (1 + S) * (1 - S) = 0 := by
  have e : (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
  rw [e, hS, sub_self]

theorem cube_kernel {U : Matrix n n ℂ} (hU : U * U * U = 1) :
    (1 + U + U * U) * (1 - U) = 0 := by
  have e : (1 + U + U * U) * (1 - U) = 1 - U * U * U := by noncomm_ring
  rw [e, hU, sub_self]

theorem cube_kernel_sq {U : Matrix n n ℂ} (hU : U * U * U = 1) :
    (1 + U + U * U) * (1 - U * U) = 0 := by
  have e : (1 + U + U * U) * (1 - U * U) = 1 + U - U * U * U - U * U * U * U := by noncomm_ring
  rw [e, hU]
  noncomm_ring

end MatrixIdentities

/-! ### C. The matrices over `ℂ`, and the two kernels -/

section Complex

/-- The step by `X` alone does nothing. -/
theorem mulLinStep_one_zero {R : Type*} [CommRing R] (f : ℕ → R) : mulLinStep (1 : R) 0 f = f := by
  funext i
  cases i with
  | zero => simp [mulLinStep]
  | succ i => simp [mulLinStep]

/-- The last column of the symmetric power of a matrix `(a, b; 1, 0)`. -/
theorem symMat_last_col {R : Type*} [CommRing R] (m : ℕ) (a b : R) (i : Fin (m + 1)) :
    symMat m a b 1 0 i (Fin.last m) = if i.val = 0 then 1 else 0 := by
  change symCol m a b 1 0 (Fin.last m).val i.val = _
  unfold symCol
  rw [Fin.val_last, Nat.sub_self, Function.iterate_zero, id_eq,
    Function.iterate_fixed (mulLinStep_one_zero _)]

variable (m : ℕ)

/-- The passage of a rational matrix to `ℂ`, a homomorphism of rings. -/
noncomputable def castM :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ →+* Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  (Rat.castHom ℂ).mapMatrix

theorem matOfZC_eq_castM (M : Mat2Z) : matOfZC m M = castM m (matOfZ m M) := rfl

theorem matRpC_eq_castM (ξ : Rp) : matRpC m ξ = castM m (matRp m ξ) := rfl

theorem matOfZ_T (hm : Even m) : matOfZ m matT = matOfZ m matS * matOfZ m matU := by
  rw [← matOfZ_mul]
  have h : matU.mul matS = matT.neg := by decide
  rw [h, matOfZ_neg m hm]

theorem matOfZC_S_sq (hm : Even m) : matOfZC m matS * matOfZC m matS = 1 := by
  rw [matOfZC_eq_castM, ← map_mul, matOfZ_S_sq m hm, map_one]

theorem matOfZC_U_sq : matOfZC m matU2 = matOfZC m matU * matOfZC m matU := by
  rw [matOfZC_eq_castM, matOfZC_eq_castM, ← map_mul, ← matOfZ_U_sq]

theorem matOfZC_U_cube (hm : Even m) :
    matOfZC m matU * matOfZC m matU * matOfZC m matU = 1 := by
  rw [matOfZC_eq_castM, ← map_mul, ← map_mul, matOfZ_U_cube m hm, map_one]

theorem matOfZC_T (hm : Even m) : matOfZC m matT = matOfZC m matS * matOfZC m matU := by
  rw [matOfZC_eq_castM, matOfZC_eq_castM, matOfZC_eq_castM, ← map_mul, matOfZ_T m hm]

theorem matOfZC_T_eq_symMat : matOfZC m matT = symMat m (1 : ℂ) 1 0 1 := by
  rw [matOfZC_eq_symMat]
  simp [matT]

theorem matOfZC_S_eq_symMat : matOfZC m matS = symMat m (0 : ℂ) (-1) 1 0 := by
  rw [matOfZC_eq_symMat]
  simp [matS]

/-- The trace of an integer matrix on `Fin (m + 1) → ℂ`. -/
theorem trace_matOfZC (M : Mat2Z) :
    Matrix.trace (matOfZC m M) = ((heckeSeq (M.tr : ℚ) (M.det : ℚ) m : ℚ) : ℂ) := by
  simp only [matOfZC, trace_map_ringHom, matOfZ_trace, eq_ratCast]

/-- `ker (1 + S)`. -/
noncomputable def kerS : Submodule ℂ (Fin (m + 1) → ℂ) :=
  LinearMap.ker (Matrix.toLin' (1 + matOfZC m matS))

/-- `ker (1 + U + U²)`. -/
noncomputable def kerU : Submodule ℂ (Fin (m + 1) → ℂ) :=
  LinearMap.ker (Matrix.toLin' (1 + matOfZC m matU + matOfZC m matU2))

/-- The period space `W_m`. -/
noncomputable def periodSpace : Submodule ℂ (Fin (m + 1) → ℂ) := kerS m ⊓ kerU m

theorem mem_kerS {v : Fin (m + 1) → ℂ} : v ∈ kerS m ↔ (1 + matOfZC m matS) *ᵥ v = 0 := by
  unfold kerS
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]

theorem mem_kerU {v : Fin (m + 1) → ℂ} :
    v ∈ kerU m ↔ (1 + matOfZC m matU + matOfZC m matU2) *ᵥ v = 0 := by
  unfold kerU
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]

theorem mem_periodSpace {v : Fin (m + 1) → ℂ} : v ∈ periodSpace m ↔ v ∈ kerS m ∧ v ∈ kerU m :=
  Submodule.mem_inf

theorem one_sub_S_mem_kerS (hm : Even m) (w : Fin (m + 1) → ℂ) :
    (1 - matOfZC m matS) *ᵥ w ∈ kerS m := by
  rw [mem_kerS, Matrix.mulVec_mulVec, one_add_mul_one_sub (matOfZC_S_sq m hm), Matrix.zero_mulVec]

theorem one_sub_U_mem_kerU (hm : Even m) (w : Fin (m + 1) → ℂ) :
    (1 - matOfZC m matU) *ᵥ w ∈ kerU m := by
  rw [mem_kerU, Matrix.mulVec_mulVec, matOfZC_U_sq, cube_kernel (matOfZC_U_cube m hm),
    Matrix.zero_mulVec]

theorem one_sub_U2_mem_kerU (hm : Even m) (w : Fin (m + 1) → ℂ) :
    (1 - matOfZC m matU2) *ᵥ w ∈ kerU m := by
  rw [mem_kerU, Matrix.mulVec_mulVec, matOfZC_U_sq, cube_kernel_sq (matOfZC_U_cube m hm),
    Matrix.zero_mulVec]

/-! ### D. PS2: the two kernels span -/

/-- The range of `1 - T` lies in the sum of the two kernels. -/
theorem one_sub_T_mem (hm : Even m) (v : Fin (m + 1) → ℂ) :
    (1 - matOfZC m matT) *ᵥ v ∈ kerS m ⊔ kerU m := by
  have hdecomp : (1 - matOfZC m matT) *ᵥ v =
      ((1 - matOfZC m matS) *ᵥ v - (1 - matOfZC m matS) *ᵥ ((1 - matOfZC m matU) *ᵥ v)) +
        (1 - matOfZC m matU) *ᵥ v := by
    rw [matOfZC_T m hm, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← Matrix.add_mulVec]
    congr 1
    noncomm_ring
  rw [hdecomp]
  exact Submodule.add_mem_sup
    ((kerS m).sub_mem (one_sub_S_mem_kerS m hm v) (one_sub_S_mem_kerS m hm _))
    (one_sub_U_mem_kerU m hm v)

/-- A vector that vanishes at every index `i` with `i + n ≤ m` lies in the sum of the two kernels. -/
theorem mem_sup_of_support (hm : Even m) :
    ∀ n : ℕ, n ≤ m → ∀ v : Fin (m + 1) → ℂ, (∀ i : Fin (m + 1), i.val + n < m + 1 → v i = 0) →
      v ∈ kerS m ⊔ kerU m
  | 0, _, v, hv => by
    have h0 : v = 0 := funext fun i ↦ hv i (by have := i.isLt; omega)
    rw [h0]
    exact Submodule.zero_mem _
  | n + 1, hn, v, hv => by
    obtain ⟨j, hjv⟩ : ∃ j : Fin (m + 1), j.val = m - n := ⟨⟨m - n, by omega⟩, rfl⟩
    obtain ⟨j', hj'v⟩ : ∃ j' : Fin (m + 1), j'.val = m - n - 1 := ⟨⟨m - n - 1, by omega⟩, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Fin (m + 1) → ℂ, w = (1 - matOfZC m matT) *ᵥ Pi.single j' 1 :=
      ⟨_, rfl⟩
    have hwmem : w ∈ kerS m ⊔ kerU m := by
      rw [hw]
      exact one_sub_T_mem m hm _
    have hwi : ∀ i : Fin (m + 1), w i = (if i = j' then 1 else 0) -
        (if j'.val ≤ i.val then (((m - j'.val).choose (i.val - j'.val) : ℕ) : ℂ) else 0) := by
      intro i
      rw [hw, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.sub_apply, Matrix.one_apply,
        matOfZC_T_eq_symMat, symMat_unipotent_apply]
    have hw_low : ∀ i : Fin (m + 1), i.val < m - n → w i = 0 := by
      intro i hi
      rw [hwi i]
      by_cases hij : i = j'
      · subst hij
        simp
      · have hne : i.val ≠ j'.val := fun h ↦ hij (Fin.ext h)
        have h2 : ¬ j'.val ≤ i.val := by omega
        rw [ifNeg hij, ifNeg h2, sub_self]
    have hw_j : w j = -((n : ℂ) + 1) := by
      rw [hwi j]
      have hne : j ≠ j' := fun h ↦ by
        have h' := congrArg Fin.val h
        omega
      have h3 : j'.val ≤ j.val := by omega
      have e1 : m - j'.val = n + 1 := by omega
      have e2 : j.val - j'.val = 1 := by omega
      rw [ifNeg hne, ifPos h3, e1, e2, Nat.choose_one_right]
      push_cast
      ring
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = v j / ((n : ℂ) + 1) := ⟨_, rfl⟩
    have hcancel : c * -((n : ℂ) + 1) = -v j := by
      rw [hc, mul_neg, div_mul_cancel₀ _ hn1]
    have hv' : ∀ i : Fin (m + 1), i.val + n < m + 1 → (v + c • w) i = 0 := by
      intro i hi
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i.val < m - n
      · rw [hv i (by omega), hw_low i hij, mul_zero, add_zero]
      · have hij2 : i = j := Fin.ext (by omega)
        rw [hij2, hw_j, hcancel, add_neg_cancel]
    have hmem' := mem_sup_of_support hm n (by omega) (v + c • w) hv'
    have hv_eq : v = (v + c • w) - c • w := by rw [add_sub_cancel_right]
    rw [hv_eq]
    exact Submodule.sub_mem _ hmem' (Submodule.smul_mem _ c hwmem)

/-- **PS2.** For `m` even, `m ≥ 1`, the two kernels span the space. -/
theorem kerS_sup_kerU (hm : Even m) (hm1 : 1 ≤ m) : kerS m ⊔ kerU m = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hem : (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ) ∈ kerS m ⊔ kerU m := by
    apply mem_sup_of_support m hm m le_rfl
    intro i hi
    have hne : i ≠ Fin.last m := by
      intro h
      have h' := congrArg Fin.val h
      rw [Fin.val_last] at h'
      omega
    rw [Pi.single_apply, ifNeg hne]
  have he0 : (Pi.single 0 1 : Fin (m + 1) → ℂ) ∈ kerS m ⊔ kerU m := by
    have hS : matOfZC m matS *ᵥ (Pi.single (Fin.last m) 1) = Pi.single 0 1 := by
      rw [Matrix.mulVec_single_one]
      funext i
      rw [Matrix.col_apply, matOfZC_S_eq_symMat, symMat_last_col, Pi.single_apply]
      by_cases hi : i = 0
      · have hi' : i.val = 0 := congrArg Fin.val hi
        rw [ifPos hi, ifPos hi']
      · have hi' : ¬ i.val = 0 := fun h ↦ hi (Fin.ext h)
        rw [ifNeg hi, ifNeg hi']
    have h1 : (1 - matOfZC m matS) *ᵥ (Pi.single (Fin.last m) 1) ∈ kerS m ⊔ kerU m :=
      Submodule.mem_sup_left (one_sub_S_mem_kerS m hm _)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hS] at h1
    have h2 := Submodule.sub_mem _ hem h1
    rwa [sub_sub_cancel] at h2
  have hrest : v - v 0 • (Pi.single 0 1 : Fin (m + 1) → ℂ) ∈ kerS m ⊔ kerU m := by
    apply mem_sup_of_support m hm m le_rfl
    intro i hi
    have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hi0]
    simp
  have h3 := Submodule.add_mem _ hrest (Submodule.smul_mem _ (v 0) he0)
  rwa [sub_add_cancel] at h3

/-! ### E. PS3: the dimension of the period space -/

theorem mem_kerS_iff {v : Fin (m + 1) → ℂ} : v ∈ kerS m ↔ matOfZC m matS *ᵥ v = -v := by
  rw [mem_kerS, Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_right h
  · intro h
    rw [h, add_neg_cancel]

/-- `(1 - S)/2` is a projection on `ker (1 + S)`. -/
theorem isProj_kerS (hm : Even m) :
    LinearMap.IsProj (kerS m) (Matrix.toLin' ((1 / 2 : ℂ) • (1 - matOfZC m matS))) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Matrix.toLin'_apply, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (one_sub_S_mem_kerS m hm x)
  · rw [mem_kerS_iff] at hx
    rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hx]
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring

/-- `((1 - U) + (1 - U²))/3` is a projection on `ker (1 + U + U²)`. -/
theorem isProj_kerU (hm : Even m) :
    LinearMap.IsProj (kerU m)
      (Matrix.toLin' ((1 / 3 : ℂ) • ((1 - matOfZC m matU) + (1 - matOfZC m matU2)))) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.add_mulVec]
    exact Submodule.smul_mem _ _
      (Submodule.add_mem _ (one_sub_U_mem_kerU m hm x) (one_sub_U2_mem_kerU m hm x))
  · rw [mem_kerU, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at hx
    rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    have hxi := congrFun hx i
    simp only [Pi.add_apply, Pi.zero_apply] at hxi
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-1 / 3 : ℂ) * hxi

theorem finrank_kerS (hm : Even m) :
    (Module.finrank ℂ (kerS m) : ℂ) =
      (1 / 2 : ℂ) * ((m : ℂ) + 1 - ((heckeSeq (0 : ℚ) 1 m : ℚ) : ℂ)) := by
  have h1 : matS.tr = 0 := by decide
  have h2 : matS.det = 1 := by decide
  rw [← (isProj_kerS m hm).trace, Matrix.trace_toLin'_eq, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_one, trace_matOfZC, smul_eq_mul, h1, h2]
  simp

theorem finrank_kerU (hm : Even m) :
    (Module.finrank ℂ (kerU m) : ℂ) =
      (1 / 3 : ℂ) * (((m : ℂ) + 1 - ((heckeSeq (1 : ℚ) 1 m : ℚ) : ℂ)) +
        ((m : ℂ) + 1 - ((heckeSeq (-1 : ℚ) 1 m : ℚ) : ℂ))) := by
  have h1 : matU.tr = 1 := by decide
  have h2 : matU.det = 1 := by decide
  have h3 : matU2.tr = -1 := by decide
  have h4 : matU2.det = 1 := by decide
  rw [← (isProj_kerU m hm).trace, Matrix.trace_toLin'_eq, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, trace_matOfZC, trace_matOfZC,
    smul_eq_mul, h1, h2, h3, h4]
  simp

theorem finrank_periodSpace_add (hm : Even m) (hm1 : 1 ≤ m) :
    Module.finrank ℂ (periodSpace m) + (m + 1) =
      Module.finrank ℂ (kerS m) + Module.finrank ℂ (kerU m) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (kerS m) (kerU m)
  rw [kerS_sup_kerU m hm hm1, finrank_top, Module.finrank_fin_fun] at h
  unfold periodSpace
  omega

end Complex

/-! ### F. The three sequences of traces: their periods -/

section Periods

variable {R : Type*} [CommRing R]

theorem heckeSeq_zero_one_add_four (n : ℕ) : heckeSeq (0 : R) 1 (n + 4) = heckeSeq 0 1 n := by
  show heckeSeq (0 : R) 1 (n + 2 + 2) = heckeSeq 0 1 n
  rw [heckeSeq_succ_succ (0 : R) 1 (n + 2), heckeSeq_succ_succ (0 : R) 1 n]
  ring

theorem heckeSeq_one_one_add_three (n : ℕ) : heckeSeq (1 : R) 1 (n + 3) = -heckeSeq 1 1 n := by
  show heckeSeq (1 : R) 1 (n + 1 + 2) = -heckeSeq 1 1 n
  rw [heckeSeq_succ_succ (1 : R) 1 (n + 1), heckeSeq_succ_succ (1 : R) 1 n]
  ring

theorem heckeSeq_neg_one_one_add_three (n : ℕ) :
    heckeSeq (-1 : R) 1 (n + 3) = heckeSeq (-1) 1 n := by
  show heckeSeq (-1 : R) 1 (n + 1 + 2) = heckeSeq (-1) 1 n
  rw [heckeSeq_succ_succ (-1 : R) 1 (n + 1), heckeSeq_succ_succ (-1 : R) 1 n]
  ring

theorem heckeSeq_zero_one_add_twelve (n : ℕ) : heckeSeq (0 : R) 1 (n + 12) = heckeSeq 0 1 n := by
  show heckeSeq (0 : R) 1 (n + 4 + 4 + 4) = heckeSeq 0 1 n
  rw [heckeSeq_zero_one_add_four, heckeSeq_zero_one_add_four, heckeSeq_zero_one_add_four]

theorem heckeSeq_one_one_add_twelve (n : ℕ) : heckeSeq (1 : R) 1 (n + 12) = heckeSeq 1 1 n := by
  show heckeSeq (1 : R) 1 (n + 3 + 3 + 3 + 3) = heckeSeq 1 1 n
  rw [heckeSeq_one_one_add_three, heckeSeq_one_one_add_three, heckeSeq_one_one_add_three,
    heckeSeq_one_one_add_three, neg_neg, neg_neg]

theorem heckeSeq_neg_one_one_add_twelve (n : ℕ) :
    heckeSeq (-1 : R) 1 (n + 12) = heckeSeq (-1) 1 n := by
  show heckeSeq (-1 : R) 1 (n + 3 + 3 + 3 + 3) = heckeSeq (-1) 1 n
  rw [heckeSeq_neg_one_one_add_three, heckeSeq_neg_one_one_add_three,
    heckeSeq_neg_one_one_add_three, heckeSeq_neg_one_one_add_three]

theorem heckeSeq_period_twelve (t : R) (h : ∀ n : ℕ, heckeSeq t 1 (n + 12) = heckeSeq t 1 n)
    (q r : ℕ) : heckeSeq t 1 (12 * q + r) = heckeSeq t 1 r := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
    have e : 12 * (q + 1) + r = (12 * q + r) + 12 := by ring
    rw [e, h, ih]

end Periods

/-! ### G. PS3, the count -/

section Dimension

variable (m : ℕ)

/-- The dimensions of the two kernels at `m = 12 q + r`, from the values of the three traces at `r`. -/
theorem finrank_kers_of_values (hm : Even m) (q r : ℕ) (hmr : m = 12 * q + r) (s u u2 : ℚ)
    (ca cb : ℕ) (hs : heckeSeq (0 : ℚ) 1 r = s) (hu : heckeSeq (1 : ℚ) 1 r = u)
    (hu2 : heckeSeq (-1 : ℚ) 1 r = u2) (hca : (2 : ℚ) * ca = r + 1 - s)
    (hcb : (3 : ℚ) * cb = 2 * (r + 1) - u - u2) :
    Module.finrank ℂ (kerS m) = 6 * q + ca ∧ Module.finrank ℂ (kerU m) = 8 * q + cb := by
  subst hmr
  have hca' : (2 : ℂ) * (ca : ℂ) = (r : ℂ) + 1 - ((s : ℚ) : ℂ) := by exact_mod_cast hca
  have hcb' : (3 : ℂ) * (cb : ℂ) = 2 * ((r : ℂ) + 1) - ((u : ℚ) : ℂ) - ((u2 : ℚ) : ℂ) := by
    exact_mod_cast hcb
  constructor
  · apply Nat.cast_injective (R := ℂ)
    rw [finrank_kerS _ hm, heckeSeq_period_twelve _ heckeSeq_zero_one_add_twelve, hs]
    push_cast
    linear_combination (-1 / 2 : ℂ) * hca'
  · apply Nat.cast_injective (R := ℂ)
    rw [finrank_kerU _ hm, heckeSeq_period_twelve _ heckeSeq_one_one_add_twelve,
      heckeSeq_period_twelve _ heckeSeq_neg_one_one_add_twelve, hu, hu2]
    push_cast
    linear_combination (-1 / 3 : ℂ) * hcb'

/-- The modular forms of an even weight `k ≥ 3` and level one: one more dimension than the cusp forms. -/
theorem finrank_modularForm_eq (k : ℕ) (hk : 3 ≤ k) (hk2 : Even k) :
    Module.finrank ℂ (ModularForm 𝒮ℒ (k : ℤ)) =
      1 + Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ (k : ℤ)) := by
  have h := ModularForm.rank_eq_one_add_rank_cuspForm hk hk2
  rw [(CuspForm.equivCuspFormSubmodule 𝒮ℒ (k : ℤ)).rank_eq, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank] at h
  exact_mod_cast h

/-- Mathlib's dimension formula at level one, read on `finrank`. -/
theorem finrank_modularForm_levelOne (k : ℕ) (hk2 : Even k) :
    (k % 12 = 2 → Module.finrank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = k / 12) ∧
    (k % 12 ≠ 2 → Module.finrank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = k / 12 + 1) := by
  have h := ModularForm.dimension_level_one k hk2
  constructor
  · intro hk
    have hmod : k ≡ 2 [MOD 12] := hk
    rw [ifPos hmod] at h
    exact Module.finrank_eq_of_rank_eq h
  · intro hk
    have hmod : ¬ k ≡ 2 [MOD 12] := hk
    rw [ifNeg hmod] at h
    exact Module.finrank_eq_of_rank_eq h

/-- **PS3.** For `m` even, `m ≥ 2`, the period space has the dimension `2 dim S_{m+2} + 1`. -/
theorem finrank_periodSpace (hm : Even m) (hm2 : 2 ≤ m) :
    Module.finrank ℂ (periodSpace m) =
      2 * Module.finrank ℂ (cuspFormSubmodule 𝒮ℒ ((m + 2 : ℕ) : ℤ)) + 1 := by
  obtain ⟨q, r, hr, hmr⟩ : ∃ q r : ℕ, r < 12 ∧ m = 12 * q + r :=
    ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 12).symm⟩
  have hr2 : r % 2 = 0 := by
    have h := Nat.even_iff.mp hm
    omega
  have hF1 := finrank_periodSpace_add m hm (by omega)
  have hF4 := finrank_modularForm_eq (m + 2) (by omega) (hm.add even_two)
  obtain ⟨hF5a, hF5b⟩ := finrank_modularForm_levelOne (m + 2) (hm.add even_two)
  have hcases : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 0 hmr 1 1 1 0 0
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5a (by omega)
    omega
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 2 hmr (-1) 0 0 2 2
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5b (by omega)
    omega
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 4 hmr 1 (-1) (-1) 2 4
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5b (by omega)
    omega
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 6 hmr (-1) 1 1 4 4
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5b (by omega)
    omega
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 8 hmr 1 0 0 4 6
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5b (by omega)
    omega
  · obtain ⟨ha, hb⟩ := finrank_kers_of_values m hm q 10 hmr (-1) (-1) (-1) 6 8
      (by norm_num [heckeSeq]) (by norm_num [heckeSeq]) (by norm_num [heckeSeq])
      (by norm_num) (by norm_num)
    have hM := hF5b (by omega)
    omega

end Dimension

/-! ### H. PS4: the element `pzTtilde p` -/

section PopaZagier

variable (m : ℕ)

/-- **PS4.** At an even `m`, `pzTtilde p` exchanges the two kernels: property (B). -/
theorem pzTtilde_swap (hm : Even m) {p : ℕ} (hp : 0 < p) :
    (∀ v ∈ kerS m, Matrix.toLin' (matRpC m (pzTtilde p)) v ∈ kerU m) ∧
    (∀ v ∈ kerU m, Matrix.toLin' (matRpC m (pzTtilde p)) v ∈ kerS m) := by
  obtain ⟨⟨ηS, hS⟩, ⟨ηU, hU⟩⟩ := pz_thm4a_propB hp
  have hST : (1 + matOfZ m matS) * matRp m (pzTtilde p) =
      matRp m ηS * (1 + matOfZ m matU + matOfZ m matU2) := by
    have h := congrArg (matRp m) hS
    rw [matRp_add, matRp_rS m hm, matRp_add, matRp_add, matRp_lU m hm, matRp_lU2 m hm] at h
    rw [Matrix.add_mul, Matrix.one_mul, h, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
  have hUT : (1 + matOfZ m matU + matOfZ m matU2) * matRp m (pzTtilde p) =
      matRp m ηU * (1 + matOfZ m matS) := by
    have h := congrArg (matRp m) hU
    rw [matRp_add, matRp_add, matRp_rU m hm, matRp_rU2 m hm, matRp_add, matRp_lS m hm] at h
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, h, Matrix.mul_add, Matrix.mul_one]
  have hSTC : (1 + matOfZC m matS) * matRpC m (pzTtilde p) =
      matRpC m ηS * (1 + matOfZC m matU + matOfZC m matU2) := by
    have h := congrArg (castM m) hST
    rw [map_mul, map_mul, map_add, map_add, map_add, map_one] at h
    exact h
  have hUTC : (1 + matOfZC m matU + matOfZC m matU2) * matRpC m (pzTtilde p) =
      matRpC m ηU * (1 + matOfZC m matS) := by
    have h := congrArg (castM m) hUT
    rw [map_mul, map_mul, map_add, map_add, map_add, map_one] at h
    exact h
  constructor
  · intro v hv
    rw [mem_kerS] at hv
    rw [mem_kerU, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hUTC, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  · intro v hv
    rw [mem_kerU] at hv
    rw [mem_kerS, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hSTC, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]

theorem pzTtilde_mapsTo_periodSpace (hm : Even m) {p : ℕ} (hp : 0 < p) :
    ∀ v ∈ periodSpace m, Matrix.toLin' (matRpC m (pzTtilde p)) v ∈ periodSpace m := by
  intro v hv
  obtain ⟨h1, h2⟩ := pzTtilde_swap m hm hp
  exact Submodule.mem_inf.mpr
    ⟨h2 v (Submodule.mem_inf.mp hv).2, h1 v (Submodule.mem_inf.mp hv).1⟩

/-- **PS4.** For `m` even, `m ≥ 1`, the trace of `pzTtilde p` on the period space is its trace on the
polynomials of degree at most `m`. -/
theorem trace_pzTtilde_periodSpace (hm : Even m) (hm1 : 1 ≤ m) {p : ℕ} (hp : 0 < p) :
    LinearMap.trace ℂ (periodSpace m)
      ((Matrix.toLin' (matRpC m (pzTtilde p))).restrict (pzTtilde_mapsTo_periodSpace m hm hp)) =
      Matrix.trace (matRpC m (pzTtilde p)) := by
  obtain ⟨h1, h2⟩ := pzTtilde_swap m hm hp
  have h := trace_restrict_inf_of_swap (Matrix.toLin' (matRpC m (pzTtilde p))) (kerS m) (kerU m)
    (kerS_sup_kerU m hm hm1) h1 h2 (pzTtilde_mapsTo_periodSpace m hm hp)
  rw [Matrix.trace_toLin'_eq] at h
  exact h

end PopaZagier

end Aperanton.PeriodSpace
