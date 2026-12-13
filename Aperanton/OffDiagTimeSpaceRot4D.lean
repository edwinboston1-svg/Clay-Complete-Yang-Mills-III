/-
  Aperanton/OffDiagTimeSpaceRot4D.lean -- THE ROTATIONS THAT MIX THE TIME WITH THE SPACE ACT ON
  THE GENERATORS: ADMISSIBLE AT SMALL ANGLES, THE PAIR IDENTITY AT EVERY ORDER, A SYMMETRIC
  RELATION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 47
  (staked alone, `08a54b715f`, before any line of this file was elaborated), rows R1 to R7 and R9.

  `o4Fn A f = f ∘ A⁻¹`.  A generator `P` is admissible at `A` (`P.O4Adm A`) when the functions
  `o4Fn A (P.f k)` are again in ordered slabs of positive times inside one ball.  `P.o4 A` is the
  generator with those functions when `P` is admissible at `A`, and the vacuum otherwise.
  `TimeRev A` says `Θ A = A⁻¹ Θ`.

  What is proved.
   R1  `PChain.o4_one`, `PChain.o4Adm_o4_iff`, `PChain.o4_o4`: the action on the generators.
   R2  `PChain.exists_o4Adm_rot01`: every generator is admissible at the planar rotations near
       the identity.  `bump_not_o4Adm_quarter`: the bump on the time axis is not admissible at
       the quarter turn.
   R3  `pair_o4_eq`: the reflected product of two moved generators is the reflected product
       composed with `A⁻¹`, at every order.
   R4  `pairVal_o4`: its value, for a family invariant under `O(4)` at every order.
   R5  `kern_o4_symm`: the symmetric relation.  `rot01_timeRev`: the planar rotation is reversed
       by the reflection of the time.
   R6  `form_o4Lin`, `norm_embed_o4Lin_le`, `embed_o4Lin_eq_zero`: the form of a moved
       combination, the bound of its vector, and the null vectors, with the hypothesis at `A A`.
   R7  `o4Fn_transFn`, `PChain.o4_translate`: the translations.
   Added after the stake, not a row of it: `exists_o4Adm_sq_rot01`, the hypotheses of R6 are met
       at the planar rotations near the identity.
   R9  `O4LocalSym`, `offDiag_o4LocalSym`, `carrier_cube_o4LocalSym_ball`: the record, and the
       record for A3's limit.

  NOT proved: any operator on the Hilbert space; a boost; a continuation of an angle; anything
  about a lattice.  The relation is symmetric and not isometric.  No field of the target.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpShellMass4D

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
open scoped Classical FourierTransform ComplexConjugate

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.LorentzForwardTube4D Aperanton.BochnerUnitary
open Aperanton.StripMoment
open Aperanton.ContinuumO4Restoration4D (rot01Orthogonal rot01Matrix)

noncomputable section

/-! ## The rotated function -/

/-- **THE ROTATED FUNCTION** `f ∘ A⁻¹`. -/
def o4Fn (A : Matrix.orthogonalGroup (Fin 4) ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (o4Equiv4 A⁻¹) f

lemma o4Fn_apply (A : Matrix.orthogonalGroup (Fin 4) ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (v : Spacetime4) : o4Fn A f v = f (o4Equiv4 A⁻¹ v) := rfl

lemma o4_inv_apply (A : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    o4Equiv4 A⁻¹ (o4Equiv4 A v) = v := by
  rw [← o4Equiv4_mul, inv_mul_cancel, o4Equiv4_one]

lemma o4_apply_inv (A : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    o4Equiv4 A (o4Equiv4 A⁻¹ v) = v := by
  rw [← o4Equiv4_mul, mul_inv_cancel, o4Equiv4_one]

lemma o4Fn_one (f : SchwartzMap Spacetime4 ℂ) : o4Fn 1 f = f := by
  ext v
  rw [o4Fn_apply, inv_one, o4Equiv4_one]

lemma o4Fn_mul (B A : Matrix.orthogonalGroup (Fin 4) ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    o4Fn B (o4Fn A f) = o4Fn (B * A) f := by
  ext v
  rw [o4Fn_apply, o4Fn_apply, o4Fn_apply, mul_inv_rev, o4Equiv4_mul]

/-- **R7, THE FUNCTIONS**: a rotation carries the translate by `b` to the translate by `A b`. -/
lemma o4Fn_transFn (A : Matrix.orthogonalGroup (Fin 4) ℝ) (b : Spacetime4)
    (f : SchwartzMap Spacetime4 ℂ) :
    o4Fn A (transFn b f) = transFn (o4Equiv4 A b) (o4Fn A f) := by
  ext v
  rw [o4Fn_apply, transFn_apply, transFn_apply, o4Fn_apply, map_sub (o4Equiv4 A⁻¹),
    o4_inv_apply]

/-- The reflection of a rotated function: if `Θ A = B Θ`, the reflection of `f ∘ B⁻¹` is the
reflection of `f` composed with `A⁻¹`. -/
lemma reflFn_o4Fn {A B : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hAB : ∀ v : Spacetime4, timeReflEquiv4 (o4Equiv4 A v) = o4Equiv4 B (timeReflEquiv4 v))
    (f : SchwartzMap Spacetime4 ℂ) (x : Spacetime4) :
    reflFn (o4Fn B f) x = reflFn f (o4Equiv4 A⁻¹ x) := by
  rw [reflFn_apply, reflFn_apply, o4Fn_apply]
  have h := hAB (o4Equiv4 A⁻¹ x)
  rw [o4_apply_inv] at h
  rw [h, o4_inv_apply]

/-! ## R1. The action on the generators -/

/-- **`P` IS ADMISSIBLE AT `A`**: the rotated functions are again in ordered slabs of positive
times inside one ball. -/
def PChain.O4Adm (P : PChain) (A : Matrix.orthogonalGroup (Fin 4) ℝ) : Prop :=
  ∃ (tLow tHigh : Fin P.r → ℝ) (R : ℝ), SlabBounds (fun k ↦ o4Fn A (P.f k)) tLow tHigh R

/-- **THE GENERATOR MOVED BY `A`**: the generator with the rotated functions when `P` is
admissible at `A`, and the vacuum otherwise. -/
def PChain.o4 (P : PChain) (A : Matrix.orthogonalGroup (Fin 4) ℝ) : PChain :=
  if h : P.O4Adm A then ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ else vac

lemma PChain.o4_of {P : PChain} {A : Matrix.orthogonalGroup (Fin 4) ℝ} (h : P.O4Adm A) :
    P.o4 A = ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ := dite_eq_left h

lemma PChain.o4_not {P : PChain} {A : Matrix.orthogonalGroup (Fin 4) ℝ} (h : ¬ P.O4Adm A) :
    P.o4 A = vac := dite_eq_right h

/-- Every generator is admissible at the identity. -/
theorem PChain.o4Adm_one (P : PChain) : P.O4Adm 1 := by
  have e : (fun k : Fin P.r ↦ o4Fn 1 (P.f k)) = P.f := funext fun k ↦ o4Fn_one (P.f k)
  unfold PChain.O4Adm
  rw [e]
  exact P.hex

/-- **R1: THE IDENTITY MOVES NOTHING.** -/
theorem PChain.o4_one (P : PChain) : P.o4 1 = P := by
  cases P with
  | mk r f hex =>
    rw [PChain.o4_of (PChain.o4Adm_one _)]
    exact PChain.eq_of_f (funext fun k ↦ o4Fn_one (f k))

lemma PChain.o4Adm_mk_iff {P : PChain} {A B : Matrix.orthogonalGroup (Fin 4) ℝ}
    (h : P.O4Adm A) :
    PChain.O4Adm ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ B ↔ P.O4Adm (B * A) := by
  have e : (fun k : Fin P.r ↦ o4Fn B (o4Fn A (P.f k))) = fun k ↦ o4Fn (B * A) (P.f k) :=
    funext fun k ↦ o4Fn_mul B A (P.f k)
  show (∃ (tLow tHigh : Fin P.r → ℝ) (R : ℝ),
      SlabBounds (fun k ↦ o4Fn B (o4Fn A (P.f k))) tLow tHigh R) ↔
    ∃ (tLow tHigh : Fin P.r → ℝ) (R : ℝ),
      SlabBounds (fun k ↦ o4Fn (B * A) (P.f k)) tLow tHigh R
  rw [e]

/-- **R1: THE MOVED GENERATOR IS ADMISSIBLE AT `B` EXACTLY WHEN THE GENERATOR IS ADMISSIBLE AT
`B A`.** -/
theorem PChain.o4Adm_o4_iff {P : PChain} {A B : Matrix.orthogonalGroup (Fin 4) ℝ}
    (h : P.O4Adm A) : (P.o4 A).O4Adm B ↔ P.O4Adm (B * A) := by
  rw [PChain.o4_of h]
  exact PChain.o4Adm_mk_iff h

/-- **R1: THE COMPOSITION.**  For `P` admissible at `A`, moving by `A` and then by `B` is moving
by `B A`; when `P` is not admissible at `B A` both sides are the vacuum. -/
theorem PChain.o4_o4 {P : PChain} {A : Matrix.orthogonalGroup (Fin 4) ℝ}
    (B : Matrix.orthogonalGroup (Fin 4) ℝ) (h : P.O4Adm A) :
    (P.o4 A).o4 B = P.o4 (B * A) := by
  have key : ∀ P' : PChain, P' = ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ →
      P'.o4 B = P.o4 (B * A) := by
    intro P' hP'
    subst hP'
    by_cases hB : P.O4Adm (B * A)
    · have hB' : PChain.O4Adm ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ B :=
        (PChain.o4Adm_mk_iff h).mpr hB
      rw [PChain.o4_of hB, PChain.o4_of hB']
      exact PChain.eq_of_f (funext fun k ↦ o4Fn_mul B A (P.f k))
    · have hB' : ¬ PChain.O4Adm ⟨P.r, fun k ↦ o4Fn A (P.f k), h⟩ B := fun h' ↦
        hB ((PChain.o4Adm_mk_iff h).mp h')
      rw [PChain.o4_not hB, PChain.o4_not hB']
  exact key _ (PChain.o4_of h)

/-! ## R7. The translations -/

/-- **R7: THE GENERATOR MOVED BY A TRANSLATION AND THEN BY `A` IS THE GENERATOR MOVED BY `A` AND
THEN BY THE ROTATED TRANSLATION.**  `A(t e₀ + y) = t′ e₀ + y′` with `t, t′ ≥ 0`. -/
theorem PChain.o4_translate {P : PChain} {A : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hP : P.O4Adm A) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (y y' : Fin 3 → ℝ)
    (hA : o4Equiv4 A (timeVec t + spaceVec y) = timeVec t' + spaceVec y') :
    ((P.shift t ht).strans y).o4 A = ((P.o4 A).shift t' ht').strans y' := by
  have hfun : ∀ k : Fin P.r, o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k))) =
      transFn (spaceVec y') (shiftFn t' (o4Fn A (P.f k))) := by
    intro k
    show o4Fn A (transFn (spaceVec y) (transFn (timeVec t) (P.f k))) =
      transFn (spaceVec y') (transFn (timeVec t') (o4Fn A (P.f k)))
    rw [← transFn_add, o4Fn_transFn, add_comm (spaceVec y) (timeVec t), hA,
      add_comm (timeVec t') (spaceVec y'), transFn_add]
  have hadm : ((P.shift t ht).strans y).O4Adm A := by
    have e : (fun k : Fin P.r ↦ o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k)))) =
        fun k ↦ transFn (spaceVec y') (shiftFn t' (o4Fn A (P.f k))) := funext hfun
    show ∃ (tLow tHigh : Fin P.r → ℝ) (R : ℝ),
      SlabBounds (fun k ↦ o4Fn A (transFn (spaceVec y) (shiftFn t (P.f k)))) tLow tHigh R
    rw [e]
    exact (((⟨P.r, fun k ↦ o4Fn A (P.f k), hP⟩ : PChain).shift t' ht').strans y').hex
  rw [PChain.o4_of hadm, PChain.o4_of hP]
  exact PChain.eq_of_f (funext hfun)

/-! ## R3. The pair identity at every order -/

/-- **R3: THE REFLECTED PRODUCT OF TWO MOVED GENERATORS IS THE REFLECTED PRODUCT COMPOSED WITH
`A⁻¹` AT EVERY POINT**, when `Θ A = B Θ`, the first generator is moved by `B` and the second by
`A`.  Every order. -/
theorem pair_o4_eq {A B : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hAB : ∀ v : Spacetime4, timeReflEquiv4 (o4Equiv4 A v) = o4Equiv4 B (timeReflEquiv4 v))
    {P Q : PChain} (hP : P.O4Adm B) (hQ : Q.O4Adm A) :
    timeOrderedOSPairOffDiag (⟨P.r, fun k ↦ o4Fn B (P.f k), hP⟩ : PChain).toChain
        (⟨Q.r, fun k ↦ o4Fn A (Q.f k), hQ⟩ : PChain).toChain =
      offDiagO4N (P.r + Q.r) A⁻¹ (timeOrderedOSPairOffDiag P.toChain Q.toChain) := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply
    (⟨P.r, fun k ↦ o4Fn B (P.f k), hP⟩ : PChain).toChain
    (⟨Q.r, fun k ↦ o4Fn A (Q.f k), hQ⟩ : PChain).toChain x).trans ?_
  refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain
    (fun k ↦ o4Equiv4 A⁻¹ (x k))).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun
      (osPairFactors_left (⟨P.r, fun k ↦ o4Fn B (P.f k), hP⟩ : PChain).toChain
        (⟨Q.r, fun k ↦ o4Fn A (Q.f k), hQ⟩ : PChain).toChain i) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
    show reflFn (o4Fn B (P.f (Fin.rev i))) (x (Fin.castAdd Q.r i)) =
      reflFn (P.f (Fin.rev i)) (o4Equiv4 A⁻¹ (x (Fin.castAdd Q.r i)))
    exact reflFn_o4Fn hAB _ _
  · refine (DFunLike.congr_fun
      (osPairFactors_right (⟨P.r, fun k ↦ o4Fn B (P.f k), hP⟩ : PChain).toChain
        (⟨Q.r, fun k ↦ o4Fn A (Q.f k), hQ⟩ : PChain).toChain j) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
    rfl

/-! ## R4 and R5. The value and the symmetric relation -/

/-- **`A` IS REVERSED BY THE REFLECTION OF THE TIME**: `Θ A = A⁻¹ Θ`. -/
def TimeRev (A : Matrix.orthogonalGroup (Fin 4) ℝ) : Prop :=
  ∀ v : Spacetime4, timeReflEquiv4 (o4Equiv4 A v) = o4Equiv4 A⁻¹ (timeReflEquiv4 v)

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **R4: THE VALUE ON TWO MOVED GENERATORS IS THE VALUE ON THE GENERATORS**, for a family
invariant under `O(4)` at every order. -/
theorem pairVal_o4
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A B : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hAB : ∀ v : Spacetime4, timeReflEquiv4 (o4Equiv4 A v) = o4Equiv4 B (timeReflEquiv4 v))
    {P Q : PChain} (hP : P.O4Adm B) (hQ : Q.O4Adm A) :
    pairVal S (P.o4 B) (Q.o4 A) = pairVal S P Q := by
  rw [PChain.o4_of hP, PChain.o4_of hQ]
  unfold pairVal
  rw [pair_o4_eq hAB hP hQ]
  exact ho4 _ _ _

/-- The value, in the symmetric form: moving the first generator by `A` is moving the second. -/
theorem pairVal_o4_symm
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A)
    {P Q : PChain} (hP : P.O4Adm A) (hQ : Q.O4Adm A) :
    pairVal S (P.o4 A) Q = pairVal S P (Q.o4 A) := by
  have hP' : (P.o4 A).O4Adm A⁻¹ := by
    rw [PChain.o4Adm_o4_iff hP, inv_mul_cancel]
    exact P.o4Adm_one
  have h := pairVal_o4 ho4 hA hP' hQ
  rw [PChain.o4_o4 A⁻¹ hP, inv_mul_cancel, PChain.o4_one] at h
  exact h.symm

/-- **R5: THE SYMMETRIC RELATION.**  For a family invariant under `O(4)` at every order and `A`
reversed by the reflection of the time: `kern S (A·P) Q = kern S P (A·Q)`. -/
theorem kern_o4_symm
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A)
    {P Q : PChain} (hP : P.O4Adm A) (hQ : Q.O4Adm A) :
    kern S (P.o4 A) Q = kern S P (Q.o4 A) := by
  unfold kern
  rw [pairVal_o4_symm ho4 hA hP hQ, ← pairVal_o4_symm ho4 hA hQ hP]

/-! ## R6. The form and the null vectors -/

/-- The form of two combinations moved by maps of the generators is the double sum of the
kernels over the two supports. -/
theorem form_mapDomain_mapDomain (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (τ σ : PChain → PChain) (x y : PChain →₀ ℝ) :
    form S (Finsupp.mapDomain τ x) (Finsupp.mapDomain σ y) =
      ∑ P ∈ x.support, ∑ Q ∈ y.support, x P * y Q * kern S (τ P) (σ Q) := by
  have hx : Finsupp.mapDomain τ x = ∑ P ∈ x.support, Finsupp.single (τ P) (x P) := rfl
  have hy : Finsupp.mapDomain σ y = ∑ Q ∈ y.support, Finsupp.single (σ Q) (y Q) := rfl
  rw [hx, hy]
  have h1 : form S (∑ P ∈ x.support, Finsupp.single (τ P) (x P)) =
      ∑ P ∈ x.support, form S (Finsupp.single (τ P) (x P)) := map_sum (form S) _ _
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have h2 : form S (Finsupp.single (τ P) (x P))
        (∑ Q ∈ y.support, Finsupp.single (σ Q) (y Q)) =
      ∑ Q ∈ y.support, form S (Finsupp.single (τ P) (x P)) (Finsupp.single (σ Q) (y Q)) :=
    map_sum (form S (Finsupp.single (τ P) (x P))) _ _
  rw [h2]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  exact form_single S (τ P) (σ Q) (x P) (y Q)

/-- The map of the finite real combinations: every generator moved by `A`. -/
def o4Lin (A : Matrix.orthogonalGroup (Fin 4) ℝ) : (PChain →₀ ℝ) →ₗ[ℝ] (PChain →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (fun P : PChain ↦ P.o4 A)

theorem o4Lin_apply (A : Matrix.orthogonalGroup (Fin 4) ℝ) (x : PChain →₀ ℝ) :
    o4Lin A x = Finsupp.mapDomain (fun P : PChain ↦ P.o4 A) x := rfl

/-- **R6: THE FORM OF A MOVED COMBINATION.**  For a combination whose every generator is
admissible at `A` and at `A A`: `form (A·x) (A·x) = form x (A A·x)`. -/
theorem form_o4Lin
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A) (x : PChain →₀ ℝ)
    (hx : ∀ P ∈ x.support, P.O4Adm A ∧ P.O4Adm (A * A)) :
    form S (o4Lin A x) (o4Lin A x) = form S x (o4Lin (A * A) x) := by
  rw [o4Lin_apply, o4Lin_apply, form_mapDomain_mapDomain, form_mapDomain_right]
  refine Finset.sum_congr rfl fun P hP ↦ Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hQ1 : (Q.o4 A).O4Adm A := (PChain.o4Adm_o4_iff (hx Q hQ).1).mpr (hx Q hQ).2
  show x P * x Q * kern S (P.o4 A) (Q.o4 A) = x P * x Q * kern S P (Q.o4 (A * A))
  rw [kern_o4_symm ho4 hA (hx P hP).1 hQ1, PChain.o4_o4 A (hx Q hQ).1]

variable (hS : OffDiagOSHyp S)

/-- **R6: THE SQUARE OF THE NORM OF THE MOVED VECTOR IS A PAIRING WITH THE VECTOR MOVED TWICE.** -/
theorem norm_sq_embed_o4Lin
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A) (x : PChain →₀ ℝ)
    (hx : ∀ P ∈ x.support, P.O4Adm A ∧ P.O4Adm (A * A)) :
    ‖osEmbed (osDataOfOffDiag hS) (o4Lin A x)‖ ^ 2 =
      inner ℝ (osEmbed (osDataOfOffDiag hS) x)
        (osEmbed (osDataOfOffDiag hS) (o4Lin (A * A) x)) := by
  rw [osEmbed_norm_sq, osEmbed_inner]
  exact form_o4Lin ho4 hA x hx

/-- **R6: THE BOUND.**  `‖v_{A·x}‖² ≤ ‖v_x‖ ‖v_{AA·x}‖`. -/
theorem norm_embed_o4Lin_le
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A) (x : PChain →₀ ℝ)
    (hx : ∀ P ∈ x.support, P.O4Adm A ∧ P.O4Adm (A * A)) :
    ‖osEmbed (osDataOfOffDiag hS) (o4Lin A x)‖ ^ 2 ≤
      ‖osEmbed (osDataOfOffDiag hS) x‖ * ‖osEmbed (osDataOfOffDiag hS) (o4Lin (A * A) x)‖ := by
  rw [norm_sq_embed_o4Lin hS ho4 hA x hx]
  exact real_inner_le_norm _ _

/-- **R6: THE NULL VECTORS.**  If the vector of `x` is `0`, the vector of `A·x` is `0`. -/
theorem embed_o4Lin_eq_zero
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {A : Matrix.orthogonalGroup (Fin 4) ℝ} (hA : TimeRev A) (x : PChain →₀ ℝ)
    (hx : ∀ P ∈ x.support, P.O4Adm A ∧ P.O4Adm (A * A))
    (h0 : osEmbed (osDataOfOffDiag hS) x = 0) :
    osEmbed (osDataOfOffDiag hS) (o4Lin A x) = 0 := by
  have h := norm_embed_o4Lin_le hS ho4 hA x hx
  rw [h0, norm_zero, zero_mul] at h
  have h2 : ‖osEmbed (osDataOfOffDiag hS) (o4Lin A x)‖ ^ 2 = 0 := le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)

end Family

/-! ## R5 and R2. The planar rotation -/

lemma rot01_apply_zero (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Spacetime4) :
    o4Equiv4 (rot01Orthogonal c s h) v 0 = c * v 0 - s * v 1 := by
  show Matrix.mulVec (rot01Matrix c s) v 0 = c * v 0 - s * v 1
  simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma rot01_apply_one (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Spacetime4) :
    o4Equiv4 (rot01Orthogonal c s h) v 1 = s * v 0 + c * v 1 := by
  show Matrix.mulVec (rot01Matrix c s) v 1 = s * v 0 + c * v 1
  simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma rot01_apply_two (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Spacetime4) :
    o4Equiv4 (rot01Orthogonal c s h) v 2 = v 2 := by
  show Matrix.mulVec (rot01Matrix c s) v 2 = v 2
  simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma rot01_apply_three (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Spacetime4) :
    o4Equiv4 (rot01Orthogonal c s h) v 3 = v 3 := by
  show Matrix.mulVec (rot01Matrix c s) v 3 = v 3
  simp [rot01Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The inverse of the planar rotation `(c, s)` is the planar rotation `(c, −s)`. -/
lemma rot01_inv (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (rot01Orthogonal c s h)⁻¹ = rot01Orthogonal c (-s) (by rw [neg_sq]; exact h) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01Orthogonal, rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [h]

lemma timeRefl_zero (v : Spacetime4) : timeReflEquiv4 v 0 = -v 0 := by
  rw [timeRefl_apply, ite_eq_left rfl]

lemma timeRefl_one (v : Spacetime4) : timeReflEquiv4 v 1 = v 1 := by
  rw [timeRefl_apply, ite_eq_right (by decide : ¬ (1 : Fin 4) = 0)]

lemma timeRefl_two (v : Spacetime4) : timeReflEquiv4 v 2 = v 2 := by
  rw [timeRefl_apply, ite_eq_right (by decide : ¬ (2 : Fin 4) = 0)]

lemma timeRefl_three (v : Spacetime4) : timeReflEquiv4 v 3 = v 3 := by
  rw [timeRefl_apply, ite_eq_right (by decide : ¬ (3 : Fin 4) = 0)]

lemma fin4_cases' (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> decide

/-- **R5: THE PLANAR ROTATION IS REVERSED BY THE REFLECTION OF THE TIME.** -/
theorem rot01_timeRev (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : TimeRev (rot01Orthogonal c s h) := by
  intro v
  rw [rot01_inv]
  funext μ
  rcases fin4_cases' μ with rfl | rfl | rfl | rfl
  · rw [timeRefl_zero, rot01_apply_zero, rot01_apply_zero, timeRefl_zero, timeRefl_one]
    ring
  · rw [timeRefl_one, rot01_apply_one, rot01_apply_one, timeRefl_zero, timeRefl_one]
    ring
  · rw [timeRefl_two, rot01_apply_two, rot01_apply_two, timeRefl_two]
  · rw [timeRefl_three, rot01_apply_three, rot01_apply_three, timeRefl_three]

/-- **R2: EVERY GENERATOR IS ADMISSIBLE AT THE PLANAR ROTATIONS NEAR THE IDENTITY.**  With `R` a
radius of its supports and `m > 0` below every lower time and every gap, `η = m / (2R)`
serves: the rotated supports move in the time by at most `(|1 − c| + |s|) R`.  The lower bound
`m` is section 42's `exists_pos_le_of_finite`, as in `exists_class`. -/
theorem PChain.exists_o4Adm_rot01 (P : PChain) :
    ∃ η : ℝ, 0 < η ∧ ∀ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1),
      |1 - c| + |s| < η → P.O4Adm (rot01Orthogonal c s h) := by
  obtain ⟨tLow, tHigh, R, hR, hReal, hBdd, hSlab, hPos, hLH, hOrd⟩ := P.hex
  obtain ⟨m₁, hm₁, hm₁le⟩ := exists_pos_le_of_finite (Finset.univ : Finset (Fin P.r)) tLow
    (fun k _ ↦ hPos k)
  obtain ⟨m₂, hm₂, hm₂le⟩ := exists_pos_le_of_finite
    (Finset.univ.filter (fun p : Fin P.r × Fin P.r ↦ p.1 < p.2))
    (fun p ↦ tLow p.2 - tHigh p.1)
    (fun p hp ↦ sub_pos.mpr (hOrd p.1 p.2 (Finset.mem_filter.mp hp).2))
  have hm : 0 < min m₁ m₂ := lt_min hm₁ hm₂
  have h2R : (0 : ℝ) < 2 * R := by linarith
  refine ⟨min m₁ m₂ / (2 * R), div_pos hm h2R, fun c s h hcs ↦ ?_⟩
  have hδ0 : 0 ≤ (|1 - c| + |s|) * R :=
    mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hR.le
  have h2δ : 2 * ((|1 - c| + |s|) * R) < min m₁ m₂ := by
    have h1 := (lt_div_iff₀ h2R).mp hcs
    nlinarith [h1]
  refine ⟨fun k ↦ tLow k - (|1 - c| + |s|) * R, fun k ↦ tHigh k + (|1 - c| + |s|) * R, R, hR,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k v
    exact hReal k _
  · intro k v hv
    have hb := hBdd k (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) hv
    rwa [euclidNormSq4_o4Equiv4] at hb
  · intro k v hv
    have hsl := hSlab k (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) hv
    have hb := hBdd k (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) hv
    rw [euclidNormSq4_eq] at hb
    have hv0 : v 0 = c * (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) 0 -
        s * (o4Equiv4 (rot01Orthogonal c s h)⁻¹ v) 1 := by
      rw [← rot01_apply_zero c s h, o4_apply_inv]
    generalize o4Equiv4 (rot01Orthogonal c s h)⁻¹ v = w at hsl hb hv0
    have hw0 : |w 0| ≤ R := by
      have h0 : (w 0) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have h1 := sq_le_sq.mp h0
      rwa [abs_of_pos hR] at h1
    have hw1 : |w 1| ≤ R := by
      have h0 : (w 1) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
      have h1 := sq_le_sq.mp h0
      rwa [abs_of_pos hR] at h1
    have ha : |(1 - c) * w 0| ≤ |1 - c| * R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hw0 (abs_nonneg _)
    have hb' : |s * w 1| ≤ |s| * R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hw1 (abs_nonneg _)
    have ha1 := le_abs_self ((1 - c) * w 0)
    have ha2 := neg_abs_le ((1 - c) * w 0)
    have hb1 := le_abs_self (s * w 1)
    have hb2 := neg_abs_le (s * w 1)
    have e : v 0 = w 0 - (1 - c) * w 0 - s * w 1 := by
      rw [hv0]
      ring
    constructor
    · show tLow k - (|1 - c| + |s|) * R ≤ v 0
      rw [e]
      nlinarith [hsl.1]
    · show v 0 ≤ tHigh k + (|1 - c| + |s|) * R
      rw [e]
      nlinarith [hsl.2]
  · intro k
    have h1 : min m₁ m₂ ≤ tLow k := (min_le_left _ _).trans (hm₁le k (Finset.mem_univ k))
    show 0 < tLow k - (|1 - c| + |s|) * R
    linarith
  · intro k
    show tLow k - (|1 - c| + |s|) * R ≤ tHigh k + (|1 - c| + |s|) * R
    linarith [hLH k]
  · intro i j hij
    have h1 : min m₁ m₂ ≤ tLow j - tHigh i :=
      (min_le_right _ _).trans
        (hm₂le (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
    show tHigh i + (|1 - c| + |s|) * R < tLow j - (|1 - c| + |s|) * R
    linarith

/-- **R2, THE OTHER SIDE: THE BUMP ON THE TIME AXIS IS NOT ADMISSIBLE AT THE QUARTER TURN.**  The
quarter turn carries its centre to a point at the time `0`, where the rotated bump is not `0`. -/
theorem bump_not_o4Adm_quarter {ε t : ℝ} (hε : 0 < ε) (ht : ε < t) :
    ¬ (bumpGen ε (ctr t 0)).O4Adm (rot01Orthogonal 0 1 (by norm_num)) := by
  rw [bumpGen_of hε (ctr t 0) ht]
  rintro ⟨tLow, tHigh, R, hR, hReal, hBdd, hSlab, hPos, -, -⟩
  have hq : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hval : o4Fn (rot01Orthogonal 0 1 hq) (radialBump ε hε (ctr t 0))
      (o4Equiv4 (rot01Orthogonal 0 1 hq) (ctr t 0)) ≠ 0 := by
    rw [o4Fn_apply, o4_inv_apply]
    intro h0
    have hpos := radialRaw_re_center_pos hε (ctr t 0)
    have h0' : radialRaw ε (ctr t 0) (ctr t 0) = 0 := h0
    rw [h0', Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hs := (hSlab (0 : Fin 1) (o4Equiv4 (rot01Orthogonal 0 1 hq) (ctr t 0)) hval).1
  have hp := hPos (0 : Fin 1)
  have h1 : (ctr t (0 : Fin 3 → ℝ)) 1 = 0 := rfl
  rw [rot01_apply_zero, h1] at hs
  linarith

/-- **THE HYPOTHESES OF R6 ARE MET NEAR THE IDENTITY** (added after the stake; not a row of it).
For every finite combination there is `η > 0` such that every one of its generators is admissible
at the planar rotation `(c, s)` and at its square whenever `|1 − c| + |s| < η`.  The square is
the planar rotation `(c² − s², 2cs)`, and `|1 − (c² − s²)| + |2cs| ≤ 4|s|`. -/
theorem exists_o4Adm_sq_rot01 (x : PChain →₀ ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1), |1 - c| + |s| < η →
      ∀ P ∈ x.support, P.O4Adm (rot01Orthogonal c s h) ∧
        P.O4Adm (rot01Orthogonal c s h * rot01Orthogonal c s h) := by
  choose η hη hadm using fun P : PChain ↦ P.exists_o4Adm_rot01
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_of_finite x.support η (fun P _ ↦ hη P)
  refine ⟨m / 4, by positivity, fun c s h hcs P hP ↦ ⟨?_, ?_⟩⟩
  · have h1 := hmle P hP
    exact hadm P c s h (by linarith)
  · rw [Aperanton.ContinuumO4Restoration4D.rot01Orthogonal_mul c s c s h h]
    refine hadm P _ _ _ ?_
    have h1 := hmle P hP
    have hsn : 0 ≤ |s| := abs_nonneg s
    have han : 0 ≤ |1 - c| := abs_nonneg (1 - c)
    have hs1 : |s| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg c, sq_nonneg (s + 1)],
        by nlinarith [sq_nonneg c, sq_nonneg (s - 1)]⟩
    have hc1 : |c| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg s, sq_nonneg (c + 1)],
        by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]⟩
    have e1 : 1 - (c * c - s * s) = 2 * (s * s) := by linear_combination (-1 : ℝ) * h
    have e2 : s * c + c * s = 2 * (c * s) := by ring
    rw [e1, e2, abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    have p1 := mul_le_mul_of_nonneg_left hs1 hsn
    have p2 := mul_le_mul_of_nonneg_right hc1 hsn
    linarith

/-! ## R9. The record, and the record for A3's limit -/

/-- **THE RECORD OF R4, R5 AND R6**: the value on two moved generators, the symmetric relation,
and the form of a moved combination. -/
structure O4LocalSym (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop where
  value : ∀ {A B : Matrix.orthogonalGroup (Fin 4) ℝ},
    (∀ v : Spacetime4, timeReflEquiv4 (o4Equiv4 A v) = o4Equiv4 B (timeReflEquiv4 v)) →
    ∀ {P Q : PChain}, P.O4Adm B → Q.O4Adm A → pairVal S (P.o4 B) (Q.o4 A) = pairVal S P Q
  symm : ∀ {A : Matrix.orthogonalGroup (Fin 4) ℝ}, TimeRev A →
    ∀ {P Q : PChain}, P.O4Adm A → Q.O4Adm A → kern S (P.o4 A) Q = kern S P (Q.o4 A)
  formEq : ∀ {A : Matrix.orthogonalGroup (Fin 4) ℝ}, TimeRev A → ∀ x : PChain →₀ ℝ,
    (∀ P ∈ x.support, P.O4Adm A ∧ P.O4Adm (A * A)) →
    form S (o4Lin A x) (o4Lin A x) = form S x (o4Lin (A * A) x)

/-- **R9: A FAMILY INVARIANT UNDER `O(4)` AT EVERY ORDER HAS THE RECORD.** -/
theorem offDiag_o4LocalSym {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) : O4LocalSym S :=
  ⟨fun {A B} hAB {P Q} hP hQ ↦ pairVal_o4 ho4 hAB hP hQ,
    fun {A} hA {P Q} hP hQ ↦ kern_o4_symm ho4 hA hP hQ,
    fun {A} hA x hx ↦ form_o4Lin ho4 hA x hx⟩

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **R9: THE RECORD FOR A3'S LIMIT.**  On the hypotheses of A3 and nothing more, on A3's one
subsequence: the limit has `O4LocalSym`.  The limit is invariant under `O(4)` at every order by
its field `o4`.  None of the three hypotheses on the lattice is proved. -/
theorem carrier_cube_o4LocalSym_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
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
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧ O4LocalSym S := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, ψ, hperp, hne⟩ :=
    carrier_cube_euclidean_gap_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, offDiag_o4LocalSym hEuc.2.2.2.2.1⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.PChain.o4_one
#print axioms Aperanton.OffDiagOSDatum.PChain.o4Adm_o4_iff
#print axioms Aperanton.OffDiagOSDatum.PChain.o4_o4
#print axioms Aperanton.OffDiagOSDatum.PChain.o4_translate
#print axioms Aperanton.OffDiagOSDatum.pair_o4_eq
#print axioms Aperanton.OffDiagOSDatum.pairVal_o4
#print axioms Aperanton.OffDiagOSDatum.kern_o4_symm
#print axioms Aperanton.OffDiagOSDatum.form_o4Lin
#print axioms Aperanton.OffDiagOSDatum.norm_embed_o4Lin_le
#print axioms Aperanton.OffDiagOSDatum.embed_o4Lin_eq_zero
#print axioms Aperanton.OffDiagOSDatum.rot01_timeRev
#print axioms Aperanton.OffDiagOSDatum.PChain.exists_o4Adm_rot01
#print axioms Aperanton.OffDiagOSDatum.bump_not_o4Adm_quarter
#print axioms Aperanton.OffDiagOSDatum.offDiag_o4LocalSym
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_o4LocalSym_ball
#print axioms Aperanton.OffDiagOSDatum.exists_o4Adm_sq_rot01
