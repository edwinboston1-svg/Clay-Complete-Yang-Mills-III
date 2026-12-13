/-
  Aperanton/OffDiagSpaceRot4D.lean -- THE ROTATIONS OF THE SPACE ON THE DATUM: THE SUBGROUP OF THE
  POINCARE GROUP THAT FIXES THE TIME AXIS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 43
  (staked alone, `fe48e93af0`, before any line of this file).

  The invariance is the family's: `SpaceRotInv S M` says the family does not change when a test
  function is composed with the rotation `M ∈ O(3)` of the space (time axis fixed).  For a family
  with `EuclideanFields` it is the field `o4` at the rotations that fix the time axis.  Nothing
  here is about a rotation on a lattice.

  What is proved.
   R1  `spaceO4` (`spaceO4_one`, `spaceO4_mul`), `rotVec_zero`, `rotVec_succ`, `rotVec_spaceVec`,
       `rotVec_timeVec`, `timeRefl_rotVec`.
   R2  `pair_rot_eq`, `pairVal_rot`, `kern_rot`, `form_rotLin`.
   R3  `rotOp` with `rotOp_embed`, `norm_rotOp`, `rotOp_vacuum`, `rotOp_one`, `rotOp_mul`,
       `rotOp_commute_semigroup`, `rotOp_commute_evolve`, `rotOp_commute_realTime`.
   R4  `rotOp_spaceOp`.
   R5  `osE3`, `E3Laws`, `offDiag_e3Laws`.
   R6  `carrier_cube_e3_ball`.
   N⁵  `coin_rotOp_eq_one`.
  The live side (Y⁵) is the module `OffDiagSpaceRotControl4D`.

  NOT proved: any boost; the continuity of `M ↦ rotOp M ψ` (the target asks continuity in the
  translations only); the three hypotheses of A3 on the lattice.  The four-dimensional continuum
  gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSSeparable4D
import Aperanton.LorentzForwardTube4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory
open scoped Classical

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D

noncomputable section

/-- The orthogonal group of the space. -/
abbrev O3 : Type := Matrix.orthogonalGroup (Fin 3) ℝ

/-! ## R1. The rotations of the space inside `O(4)` -/

/-- The element of `O(4)` that is `1` on the time axis and `M` on the space. -/
def spaceO4 (M : O3) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨blockSO3Mat M.1, by
    have hM : M.1 * M.1.transpose = 1 := by
      have h := M.2
      rwa [Matrix.mem_orthogonalGroup_iff] at h
    rw [Matrix.mem_orthogonalGroup_iff, blockSO3Mat_transpose, ← blockSO3Mat_mul, hM,
      blockSO3Mat_one]⟩

lemma spaceO4_val (M : O3) : (spaceO4 M).1 = blockSO3Mat M.1 := rfl

theorem spaceO4_one : spaceO4 1 = 1 := Subtype.ext blockSO3Mat_one

theorem spaceO4_mul (M₁ M₂ : O3) : spaceO4 (M₁ * M₂) = spaceO4 M₁ * spaceO4 M₂ :=
  Subtype.ext (blockSO3Mat_mul M₁.1 M₂.1)

lemma o4Equiv4_one (v : Spacetime4) : o4Equiv4 1 v = v := by
  show Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) v = v
  exact Matrix.one_mulVec v

lemma o4Equiv4_mul (A B : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    o4Equiv4 (A * B) v = o4Equiv4 A (o4Equiv4 B v) := by
  show Matrix.mulVec (A.1 * B.1) v = Matrix.mulVec A.1 (Matrix.mulVec B.1 v)
  rw [Matrix.mulVec_mulVec]

/-- **R1: A ROTATION OF THE SPACE KEEPS THE TIME COORDINATE.** -/
lemma rotVec_zero (M : O3) (v : Spacetime4) : o4Equiv4 (spaceO4 M) v 0 = v 0 := by
  show Matrix.mulVec (blockSO3Mat M.1) v 0 = v 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **R1: ON THE SPACE IT IS `M`.** -/
lemma rotVec_succ (M : O3) (v : Spacetime4) (k : Fin 3) :
    o4Equiv4 (spaceO4 M) v k.succ = ∑ j : Fin 3, M.1 k j * v j.succ := by
  show Matrix.mulVec (blockSO3Mat M.1) v k.succ = ∑ j : Fin 3, M.1 k j * v j.succ
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **R1: IT CARRIES THE VECTOR `s` OF THE SPACE TO `M s`.** -/
lemma rotVec_spaceVec (M : O3) (s : Fin 3 → ℝ) :
    o4Equiv4 (spaceO4 M) (spaceVec s) = spaceVec (Matrix.mulVec M.1 s) := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rw [rotVec_zero, spaceVec_time, spaceVec_time]
  · rw [rotVec_succ, spaceVec_succ]
    show ∑ j : Fin 3, M.1 k j * spaceVec s j.succ = ∑ j : Fin 3, M.1 k j * s j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spaceVec_succ]

/-- **R1: IT FIXES THE VECTORS OF THE TIME AXIS.** -/
lemma rotVec_timeVec (M : O3) (t : ℝ) : o4Equiv4 (spaceO4 M) (timeVec t) = timeVec t := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rw [rotVec_zero]
  · rw [rotVec_succ]
    have h0 : ∀ j : Fin 3, timeVec t j.succ = 0 := fun j ↦ by
      unfold timeVec
      rw [ite_eq_right (Fin.succ_ne_zero j)]
    rw [h0 k]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h0 j, mul_zero]

/-- **R1: IT COMMUTES WITH THE REFLECTION OF THE TIME.** -/
lemma timeRefl_rotVec (M : O3) (v : Spacetime4) :
    timeReflEquiv4 (o4Equiv4 (spaceO4 M) v) = o4Equiv4 (spaceO4 M) (timeReflEquiv4 v) := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rw [timeRefl_apply, ite_eq_left rfl, rotVec_zero, rotVec_zero, timeRefl_apply, ite_eq_left rfl]
  · rw [timeRefl_apply, ite_eq_right (Fin.succ_ne_zero k), rotVec_succ, rotVec_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [timeRefl_apply, ite_eq_right (Fin.succ_ne_zero j)]

lemma spaceO4_inv_mul (M : O3) (v : Spacetime4) :
    o4Equiv4 (spaceO4 M⁻¹) (o4Equiv4 (spaceO4 M) v) = v := by
  rw [← o4Equiv4_mul, ← spaceO4_mul, inv_mul_cancel, spaceO4_one, o4Equiv4_one]

/-! ## The rotation of a one-point function -/

/-- The rotated function `f(M⁻¹ ·)`. -/
def rotFn (M : O3) (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (o4Equiv4 (spaceO4 M⁻¹)) f

lemma rotFn_apply (M : O3) (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    rotFn M f v = f (o4Equiv4 (spaceO4 M⁻¹) v) := rfl

lemma rotFn_one (f : SchwartzMap Spacetime4 ℂ) : rotFn 1 f = f := by
  ext v
  rw [rotFn_apply, inv_one, spaceO4_one, o4Equiv4_one]

lemma rotFn_mul (M₁ M₂ : O3) (f : SchwartzMap Spacetime4 ℂ) :
    rotFn (M₁ * M₂) f = rotFn M₁ (rotFn M₂ f) := by
  ext v
  rw [rotFn_apply, rotFn_apply, rotFn_apply, mul_inv_rev, spaceO4_mul, o4Equiv4_mul]

lemma rotFn_shiftFn (M : O3) (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    rotFn M (shiftFn t f) = shiftFn t (rotFn M f) := by
  ext v
  rw [rotFn_apply, shiftFn_apply, shiftFn_apply, rotFn_apply,
    map_sub (o4Equiv4 (spaceO4 M⁻¹)), rotVec_timeVec]

lemma rotFn_transFn (M : O3) (s : Fin 3 → ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    rotFn M (transFn (spaceVec s) f) = transFn (spaceVec (Matrix.mulVec M.1 s)) (rotFn M f) := by
  ext v
  rw [rotFn_apply, transFn_apply, transFn_apply, rotFn_apply,
    map_sub (o4Equiv4 (spaceO4 M⁻¹)), rotVec_spaceVec]
  have e : Matrix.mulVec (M⁻¹ : O3).1 (Matrix.mulVec M.1 s) = s := by
    rw [Matrix.mulVec_mulVec]
    have h : (M⁻¹ : O3).1 * M.1 = 1 := congrArg Subtype.val (inv_mul_cancel M)
    rw [h, Matrix.one_mulVec]
  rw [e]

lemma reflFn_rotFn (M : O3) (f : SchwartzMap Spacetime4 ℂ) :
    reflFn (rotFn M f) = rotFn M (reflFn f) := by
  ext v
  rw [reflFn_apply, rotFn_apply, rotFn_apply, reflFn_apply, timeRefl_rotVec]

/-- The integral of a rotated test function is its integral. -/
lemma integral_rotFn (M : O3) (f : SchwartzMap Spacetime4 ℂ) :
    ∫ v : Spacetime4, rotFn M f v = ∫ v : Spacetime4, f v :=
  MeasurePreserving.integral_comp'
    (f := (o4Equiv4 (spaceO4 M⁻¹)).toHomeomorph.toMeasurableEquiv)
    (Aperanton.Peristrophe.measurePreserving_o4Equiv4 (spaceO4 M⁻¹)) (fun v ↦ f v)

/-! ## The rotated generator -/

/-- The generator with every function rotated by `M`.  The slabs of the times and the radius do
not move. -/
@[reducible] def PChain.rot (M : O3) (P : PChain) : PChain :=
  ⟨P.r, fun k ↦ rotFn M (P.f k), P.toChain.tLow, P.toChain.tHigh, P.toChain.R, P.toChain.hR,
    fun k v ↦ P.toChain.hReal k (o4Equiv4 (spaceO4 M⁻¹) v),
    fun k v hv ↦ by
      have h := P.toChain.hBdd k (o4Equiv4 (spaceO4 M⁻¹) v) hv
      rwa [euclidNormSq4_o4Equiv4] at h,
    fun k v hv ↦ by
      have h := P.toChain.hSlab k (o4Equiv4 (spaceO4 M⁻¹) v) hv
      rwa [rotVec_zero] at h,
    P.toChain.hPos, P.toChain.hLowHigh, P.toChain.hOrder⟩

theorem PChain.rot_one (P : PChain) : P.rot 1 = P := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ rotFn_one (f k))

theorem PChain.rot_mul (M₁ M₂ : O3) (P : PChain) : P.rot (M₁ * M₂) = (P.rot M₂).rot M₁ := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ rotFn_mul M₁ M₂ (f k))

theorem PChain.rot_shift (M : O3) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    (P.shift t ht).rot M = (P.rot M).shift t ht := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ rotFn_shiftFn M t (f k))

theorem PChain.rot_strans (M : O3) (s : Fin 3 → ℝ) (P : PChain) :
    (P.strans s).rot M = (P.rot M).strans (Matrix.mulVec M.1 s) := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ rotFn_transFn M s (f k))

theorem vac_rot (M : O3) : vac.rot M = vac :=
  PChain.eq_of_f (funext fun k ↦ Fin.elim0 k)

/-! ## R2. The reflected product of two rotated generators -/

/-- **R2: THE REFLECTED PRODUCT OF TWO GENERATORS ROTATED BY `M` IS THE REFLECTED PRODUCT COMPOSED
WITH `M⁻¹` AT EVERY POINT.**  A rotation of the space commutes with the reflection of the time. -/
theorem pair_rot_eq (M : O3) (P Q : PChain) :
    timeOrderedOSPairOffDiag (P.rot M).toChain (Q.rot M).toChain =
      offDiagO4N (P.r + Q.r) (spaceO4 M⁻¹)
        (timeOrderedOSPairOffDiag P.toChain Q.toChain) := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply (P.rot M).toChain (Q.rot M).toChain x).trans ?_
  refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain
    (fun k ↦ o4Equiv4 (spaceO4 M⁻¹) (x k))).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun
      (osPairFactors_left (P.rot M).toChain (Q.rot M).toChain i) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
    show reflFn (rotFn M (P.f (Fin.rev i))) (x (Fin.castAdd Q.r i)) =
      reflFn (P.f (Fin.rev i)) (o4Equiv4 (spaceO4 M⁻¹) (x (Fin.castAdd Q.r i)))
    rw [reflFn_rotFn, rotFn_apply]
  · refine (DFunLike.congr_fun
      (osPairFactors_right (P.rot M).toChain (Q.rot M).toChain j) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
    rfl

/-- The family is invariant under the rotation `M` of the space. -/
def SpaceRotInv (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (M : O3) : Prop :=
  ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n), S n (offDiagO4N n (spaceO4 M) F) = S n F

/-- The invariance under the rotations of the space is a part of the invariance under `O(4)`. -/
theorem spaceRotInv_of_o4 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) (M : O3) : SpaceRotInv S M :=
  fun n F ↦ ho4 n (spaceO4 M) F

section Rot

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

theorem pairVal_rot {M : O3} (hinv : SpaceRotInv S M⁻¹) (P Q : PChain) :
    pairVal S (P.rot M) (Q.rot M) = pairVal S P Q := by
  unfold pairVal
  rw [pair_rot_eq M P Q]
  exact hinv _ _

theorem kern_rot {M : O3} (hinv : SpaceRotInv S M⁻¹) (P Q : PChain) :
    kern S (P.rot M) (Q.rot M) = kern S P Q := by
  unfold kern
  rw [pairVal_rot hinv P Q, pairVal_rot hinv Q P]

/-- The rotation of the space on the finite real combinations of the generators. -/
def rotLin (M : O3) : (PChain →₀ ℝ) →ₗ[ℝ] (PChain →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (PChain.rot M)

theorem rotLin_apply (M : O3) (x : PChain →₀ ℝ) :
    rotLin M x = Finsupp.mapDomain (PChain.rot M) x := rfl

/-- **R2: THE FORM IS INVARIANT UNDER THE ROTATION OF THE GENERATORS.** -/
theorem form_rotLin {M : O3} (hinv : SpaceRotInv S M⁻¹) (x y : PChain →₀ ℝ) :
    form S (rotLin M x) (rotLin M y) = form S x y :=
  form_mapDomain_both S (PChain.rot M) (fun P Q ↦ kern_rot hinv P Q) x y

theorem rotLin_one (x : PChain →₀ ℝ) : rotLin 1 x = x := by
  have h : PChain.rot 1 = id := funext fun P ↦ P.rot_one
  rw [rotLin_apply, h, Finsupp.mapDomain_id]

theorem rotLin_mul (M₁ M₂ : O3) (x : PChain →₀ ℝ) :
    rotLin (M₁ * M₂) x = rotLin M₁ (rotLin M₂ x) := by
  have h : PChain.rot (M₁ * M₂) = PChain.rot M₁ ∘ PChain.rot M₂ :=
    funext fun P ↦ P.rot_mul M₁ M₂
  rw [rotLin_apply, rotLin_apply, rotLin_apply, h, Finsupp.mapDomain_comp]

theorem rotLin_vac (M : O3) : rotLin M (Finsupp.single vac 1) = Finsupp.single vac 1 := by
  rw [rotLin_apply, Finsupp.mapDomain_single, vac_rot]

theorem rotLin_shiftLin (M : O3) {t : ℝ} (ht : 0 ≤ t) (x : PChain →₀ ℝ) :
    rotLin M (shiftLin t x) = shiftLin t (rotLin M x) := by
  have h : PChain.rot M ∘ shiftT t = shiftT t ∘ PChain.rot M := funext fun P ↦ by
    rw [Function.comp_apply, Function.comp_apply, shiftT_of_nonneg ht, shiftT_of_nonneg ht,
      PChain.rot_shift]
  rw [rotLin_apply, shiftLin_apply, rotLin_apply, shiftLin_apply,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h]

theorem rotLin_stransLin (M : O3) (s : Fin 3 → ℝ) (x : PChain →₀ ℝ) :
    rotLin M (stransLin s x) = stransLin (Matrix.mulVec M.1 s) (rotLin M x) := by
  have h : PChain.rot M ∘ PChain.strans s =
      PChain.strans (Matrix.mulVec M.1 s) ∘ PChain.rot M :=
    funext fun P ↦ P.rot_strans M s
  rw [rotLin_apply, stransLin_apply, rotLin_apply, stransLin_apply,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h]

/-! ## R3. The operator of a rotation -/

variable (hS : OffDiagOSHyp S)

/-- **R3: THE OPERATOR OF THE ROTATION `M` OF THE SPACE** on the Hilbert space of the datum of a
family with the four properties that is invariant under `M⁻¹`. -/
def rotOp (M : O3) (hinv : SpaceRotInv S M⁻¹) :
    OSHilbert (osDataOfOffDiag hS) →L[ℝ] OSHilbert (osDataOfOffDiag hS) :=
  osSymmOp (osDataOfOffDiag hS) (rotLin M) (fun x y ↦ form_rotLin hinv x y)

theorem rotOp_embed (M : O3) (hinv : SpaceRotInv S M⁻¹) (x : PChain →₀ ℝ) :
    rotOp hS M hinv (osEmbed (osDataOfOffDiag hS) x) =
      osEmbed (osDataOfOffDiag hS) (rotLin M x) :=
  osSymmOp_embed _ _ _ x

theorem norm_rotOp (M : O3) (hinv : SpaceRotInv S M⁻¹) (ψ : OSHilbert (osDataOfOffDiag hS)) :
    ‖rotOp hS M hinv ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

theorem rotOp_vacuum (M : O3) (hinv : SpaceRotInv S M⁻¹) :
    rotOp hS M hinv (osVacuum (osDataOfOffDiag hS)) = osVacuum (osDataOfOffDiag hS) :=
  osSymmOp_vacuum _ _ _ (rotLin_vac M)

theorem rotOp_one (hinv : SpaceRotInv S (1 : O3)⁻¹) : rotOp hS 1 hinv = 1 := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [rotOp_embed, rotLin_one]
  rfl

theorem rotOp_mul (M₁ M₂ : O3) (h₁ : SpaceRotInv S M₁⁻¹) (h₂ : SpaceRotInv S M₂⁻¹)
    (h₁₂ : SpaceRotInv S (M₁ * M₂)⁻¹) :
    rotOp hS (M₁ * M₂) h₁₂ = rotOp hS M₁ h₁ * rotOp hS M₂ h₂ := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [rotOp_embed, rotLin_mul]
  show _ = rotOp hS M₁ h₁ (rotOp hS M₂ h₂ (osEmbed (osDataOfOffDiag hS) x))
  rw [rotOp_embed, rotOp_embed]

theorem rotOp_commute_semigroup (M : O3) (hinv : SpaceRotInv S M⁻¹) {t : ℝ} (ht : 0 ≤ t) :
    rotOp hS M hinv * osSemigroup (osDataOfOffDiag hS) t =
      osSemigroup (osDataOfOffDiag hS) t * rotOp hS M hinv :=
  osSymmOp_semigroup _ _ _ (fun {t} ht x ↦ rotLin_shiftLin M ht x) ht

theorem rotOp_commute_evolve (M : O3) (hinv : SpaceRotInv S M⁻¹) {z : ℂ} (hz : 0 ≤ z.re) :
    Cx.map (rotOp hS M hinv) * osEvolve (osDataOfOffDiag hS) z =
      osEvolve (osDataOfOffDiag hS) z * Cx.map (rotOp hS M hinv) :=
  osSymmOp_commute_osEvolve _ _ _ (fun {t} ht x ↦ rotLin_shiftLin M ht x) hz

theorem rotOp_commute_realTime (M : O3) (hinv : SpaceRotInv S M⁻¹) (t : ℝ) :
    Cx.map (rotOp hS M hinv) * osRealTime (osDataOfOffDiag hS) t =
      osRealTime (osDataOfOffDiag hS) t * Cx.map (rotOp hS M hinv) :=
  osSymmOp_commute_osRealTime _ _ _ (fun {t} ht x ↦ rotLin_shiftLin M ht x) t

/-- **R4: A ROTATION CARRIES THE TRANSLATION BY `s` TO THE TRANSLATION BY `M s`.** -/
theorem rotOp_spaceOp (M : O3) (hinv : SpaceRotInv S M⁻¹) (s : Fin 3 → ℝ) :
    rotOp hS M hinv * spaceOp hS s = spaceOp hS (Matrix.mulVec M.1 s) * rotOp hS M hinv := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  show rotOp hS M hinv (spaceOp hS s (osEmbed (osDataOfOffDiag hS) x)) =
    spaceOp hS (Matrix.mulVec M.1 s) (rotOp hS M hinv (osEmbed (osDataOfOffDiag hS) x))
  rw [spaceOp_embed, rotOp_embed, rotOp_embed, spaceOp_embed, rotLin_stransLin]

/-- **A ROTATION THAT DOES NOT MOVE THE KERNEL IS THE IDENTITY OPERATOR.** -/
theorem rotOp_eq_one_of_kern (M : O3) (hinv : SpaceRotInv S M⁻¹)
    (hk : ∀ P Q : PChain, kern S P (Q.rot M) = kern S P Q) : rotOp hS M hinv = 1 := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [rotOp_embed]
  show osEmbed (osDataOfOffDiag hS) (rotLin M x) = osEmbed (osDataOfOffDiag hS) x
  have hfx : form S x (rotLin M x) = form S x x := by
    rw [rotLin_apply, form_mapDomain_right, form_apply]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [hk P Q]
  have hn : ‖osEmbed (osDataOfOffDiag hS) (rotLin M x - x)‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq]
    show form S (rotLin M x - x) (rotLin M x - x) = 0
    have h1 := form_rotLin hinv x x
    have h2 := form_symm S (rotLin M x) x
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hz : osEmbed (osDataOfOffDiag hS) (rotLin M x - x) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-! ## R5. The representation of `ℝ⁴ ⋊ O(3)` -/

/-- The operator of the time `t`, the vector `s` of the space and the rotation `M`, on the
complexified space: `e^{itH}·V(s)·R(M)`. -/
def osE3 (hrot : ∀ M : O3, SpaceRotInv S M) (t : ℝ) (s : Fin 3 → ℝ) (M : O3) :
    OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) :=
  osST (osDataOfOffDiag hS) (spaceOp hS) t s * Cx.map (rotOp hS M (hrot M⁻¹))

/-- **THE LAWS OF A UNITARY REPRESENTATION OF `ℝ⁴ ⋊ O(3)`**, the subgroup of the Poincaré group that
fixes the time axis, on the complexified space of the datum. -/
structure E3Laws (U : ℝ → (Fin 3 → ℝ) → O3 →
    (OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS))) : Prop where
  one : U 0 0 1 = 1
  mul : ∀ (t t' : ℝ) (s s' : Fin 3 → ℝ) (M M' : O3),
    U t s M * U t' s' M' = U (t + t') (s + Matrix.mulVec M.1 s') (M * M')
  norm : ∀ (t : ℝ) (s : Fin 3 → ℝ) (M : O3) (x : OSHilbertC (osDataOfOffDiag hS)),
    ‖U t s M x‖ = ‖x‖
  vacuum : ∀ (t : ℝ) (s : Fin 3 → ℝ) (M : O3),
    U t s M (osVacuumC (osDataOfOffDiag hS)) = osVacuumC (osDataOfOffDiag hS)
  trans : ∀ (t : ℝ) (s : Fin 3 → ℝ), U t s 1 = osST (osDataOfOffDiag hS) (spaceOp hS) t s

/-- **R5: FOR A FAMILY WITH THE FOUR PROPERTIES THAT IS INVARIANT UNDER THE ROTATIONS OF THE SPACE,
`e^{itH}·V(s)·R(M)` IS A UNITARY REPRESENTATION OF `ℝ⁴ ⋊ O(3)`.** -/
theorem offDiag_e3Laws (hrot : ∀ M : O3, SpaceRotInv S M) : E3Laws hS (osE3 hS hrot) := by
  have hL := offDiag_spaceTimeLaws hS
  have hone : ∀ h : SpaceRotInv S (1 : O3)⁻¹, Cx.map (rotOp hS 1 h) = 1 := fun h ↦ by
    rw [rotOp_one, Cx.map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold osE3
    rw [hL.zero, hone, one_mul]
  · intro t t' s s' M M'
    unfold osE3
    have hmul : Cx.map (rotOp hS (M * M') (hrot (M * M')⁻¹)) =
        Cx.map (rotOp hS M (hrot M⁻¹)) * Cx.map (rotOp hS M' (hrot M'⁻¹)) := by
      rw [rotOp_mul hS M M' (hrot M⁻¹) (hrot M'⁻¹) (hrot (M * M')⁻¹), Cx.map_mul]
    have hcomm : Cx.map (rotOp hS M (hrot M⁻¹)) * osST (osDataOfOffDiag hS) (spaceOp hS) t' s' =
        osST (osDataOfOffDiag hS) (spaceOp hS) t' (Matrix.mulVec M.1 s') *
          Cx.map (rotOp hS M (hrot M⁻¹)) := by
      unfold osST
      calc Cx.map (rotOp hS M (hrot M⁻¹)) *
            (osRealTime (osDataOfOffDiag hS) t' * Cx.map (spaceOp hS s'))
          = (Cx.map (rotOp hS M (hrot M⁻¹)) * osRealTime (osDataOfOffDiag hS) t') *
              Cx.map (spaceOp hS s') := by rw [mul_assoc]
        _ = (osRealTime (osDataOfOffDiag hS) t' * Cx.map (rotOp hS M (hrot M⁻¹))) *
              Cx.map (spaceOp hS s') := by rw [rotOp_commute_realTime]
        _ = osRealTime (osDataOfOffDiag hS) t' *
              (Cx.map (rotOp hS M (hrot M⁻¹)) * Cx.map (spaceOp hS s')) := by rw [mul_assoc]
        _ = osRealTime (osDataOfOffDiag hS) t' *
              (Cx.map (spaceOp hS (Matrix.mulVec M.1 s')) * Cx.map (rotOp hS M (hrot M⁻¹))) := by
            rw [← Cx.map_mul, rotOp_spaceOp, Cx.map_mul]
        _ = osRealTime (osDataOfOffDiag hS) t' * Cx.map (spaceOp hS (Matrix.mulVec M.1 s')) *
              Cx.map (rotOp hS M (hrot M⁻¹)) := by rw [mul_assoc]
    rw [hmul, hL.add]
    calc osST (osDataOfOffDiag hS) (spaceOp hS) t s * Cx.map (rotOp hS M (hrot M⁻¹)) *
          (osST (osDataOfOffDiag hS) (spaceOp hS) t' s' * Cx.map (rotOp hS M' (hrot M'⁻¹)))
        = osST (osDataOfOffDiag hS) (spaceOp hS) t s *
            ((Cx.map (rotOp hS M (hrot M⁻¹)) * osST (osDataOfOffDiag hS) (spaceOp hS) t' s') *
              Cx.map (rotOp hS M' (hrot M'⁻¹))) := by simp only [mul_assoc]
      _ = osST (osDataOfOffDiag hS) (spaceOp hS) t s *
            ((osST (osDataOfOffDiag hS) (spaceOp hS) t' (Matrix.mulVec M.1 s') *
              Cx.map (rotOp hS M (hrot M⁻¹))) * Cx.map (rotOp hS M' (hrot M'⁻¹))) := by
          rw [hcomm]
      _ = osST (osDataOfOffDiag hS) (spaceOp hS) t s *
            osST (osDataOfOffDiag hS) (spaceOp hS) t' (Matrix.mulVec M.1 s') *
            (Cx.map (rotOp hS M (hrot M⁻¹)) * Cx.map (rotOp hS M' (hrot M'⁻¹))) := by
          simp only [mul_assoc]
  · intro t s M x
    unfold osE3
    show ‖osST (osDataOfOffDiag hS) (spaceOp hS) t s (Cx.map (rotOp hS M (hrot M⁻¹)) x)‖ = ‖x‖
    rw [hL.norm]
    exact Cx_norm_map_of_norm (norm_rotOp hS M (hrot M⁻¹)) x
  · intro t s M
    unfold osE3
    show osST (osDataOfOffDiag hS) (spaceOp hS) t s
      (Cx.map (rotOp hS M (hrot M⁻¹)) (osVacuumC (osDataOfOffDiag hS))) =
        osVacuumC (osDataOfOffDiag hS)
    have h : Cx.map (rotOp hS M (hrot M⁻¹)) (osVacuumC (osDataOfOffDiag hS)) =
        osVacuumC (osDataOfOffDiag hS) := by
      show Cx.map (rotOp hS M (hrot M⁻¹)) (Cx.ofReal (osVacuum (osDataOfOffDiag hS))) =
        Cx.ofReal (osVacuum (osDataOfOffDiag hS))
      rw [Cx.map_ofReal, rotOp_vacuum]
    rw [h, hL.vacuum]
  · intro t s
    unfold osE3
    rw [hone, mul_one]

end Rot

/-! ## N⁵. The dead side: the fair sign reads the identity at every rotation -/

lemma chainRe_rot (M : O3) (P : PChain) : chainRe (P.rot M) = chainRe P := by
  show (∏ i : Fin P.r, ∫ v : Spacetime4, rotFn M (P.f i) v).re =
    (∏ i : Fin P.r, ∫ v : Spacetime4, P.f i v).re
  rw [Finset.prod_congr rfl fun i _ ↦ integral_rotFn M (P.f i)]

/-- The fair sign is invariant under every rotation of the space. -/
theorem coin_spaceRotInv (M : O3) : SpaceRotInv modelS M :=
  spaceRotInv_of_o4 modelS_o4 M

/-- **N⁵: THE FAIR SIGN HAS THE IDENTITY AT EVERY ROTATION OF THE SPACE.**  Its kernel reads a
generator through the integrals of its functions, and a rotation keeps an integral. -/
theorem coin_rotOp_eq_one (M : O3) : rotOp coin_osHyp M (coin_spaceRotInv M⁻¹) = 1 := by
  refine rotOp_eq_one_of_kern coin_osHyp M (coin_spaceRotInv M⁻¹) fun P Q ↦ ?_
  rw [weight_kern coin_hSW P (Q.rot M), weight_kern coin_hSW P Q, chainRe_rot]

/-! ## R6. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **R6 (page section 43): THE SUBGROUP OF THE POINCARÉ GROUP THAT FIXES THE TIME AXIS, ON A3'S
LIMIT.**  On the hypotheses of A3 and nothing more, on A3's one subsequence: the limit is invariant
under the rotations of the space (a part of the `o4` of its `EuclideanFields`), and
`e^{itH}·V(s)·R(M)` is a unitary representation of `ℝ⁴ ⋊ O(3)` on the complexified space of its
datum, fixing the vacuum.  No boost.  None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_e3_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k
            (schwartzO4N k
              (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
              F.1) -
          latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          (∃ hrot : ∀ M : O3, SpaceRotInv S M, E3Laws hS (osE3 hS hrot)) ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  have hrotS : ∀ M : O3, SpaceRotInv S M := fun M ↦ spaceRotInv_of_o4 hEuc.2.2.2.2.1 M
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ⟨hrotS, offDiag_e3Laws hS hrotS⟩, hψ⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.spaceO4_mul
#print axioms Aperanton.OffDiagOSDatum.rotVec_spaceVec
#print axioms Aperanton.OffDiagOSDatum.timeRefl_rotVec
#print axioms Aperanton.OffDiagOSDatum.pair_rot_eq
#print axioms Aperanton.OffDiagOSDatum.form_rotLin
#print axioms Aperanton.OffDiagOSDatum.rotOp_mul
#print axioms Aperanton.OffDiagOSDatum.rotOp_commute_realTime
#print axioms Aperanton.OffDiagOSDatum.rotOp_spaceOp
#print axioms Aperanton.OffDiagOSDatum.offDiag_e3Laws
#print axioms Aperanton.OffDiagOSDatum.coin_rotOp_eq_one
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_e3_ball
