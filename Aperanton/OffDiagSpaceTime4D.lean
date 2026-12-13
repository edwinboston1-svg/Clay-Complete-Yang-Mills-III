/-
  Aperanton/OffDiagSpaceTime4D.lean -- THE TRANSLATIONS OF THE SPACE ON THE DATUM OF THE
  OFF-DIAGONAL FAMILY, AND ONE STRONGLY CONTINUOUS UNITARY REPRESENTATION OF `ℝ × ℝ³` THAT FIXES
  THE VACUUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 38
  (stake `035c57265c`, alone, before this file).

  The pieces are the datum of section 29 (`OffDiagOSDatum4D`), its real time (`OffDiagRealTime4D`,
  section 37), lane A7's `osSymmOp` (`OSRealTimeSymmetries`) and lane B3's `L¹` continuity of the
  translation of a Schwartz function.  The box datum of one rung (`SliceSpaceTimeGroup4D`) is not
  used and not touched: the object here is the datum a limit of the lattice carries.

  What is proved, for every family `S` with the four properties, `D` its datum.
   X1  `pair_strans_eq`, `pairVal_strans`, `kern_strans`: the value on the reflected product of
       two generators translated by one vector of the space is the value on the reflected product.
   X2  `spaceOp hS s`, the operator of the translation of the space by `s` on `OSHilbert D`:
       `spaceOp_zero`, `spaceOp_add`, `norm_spaceOp`, `spaceOp_vacuum`,
       `spaceOp_commute_realTime`.
   X3  `pairVal_strans_right_tendsto`, `kern_strans_right_tendsto`,
       `form_stransLin_right_tendsto`, `spaceOp_tendsto_zero`, `continuous_spaceOp_apply`: the
       strong continuity, from the `L¹` bound on the one shell.
   X4  for EVERY datum with `hcont` and every family `V` with the laws `OSSpaceRep`:
       `osSpaceTimeLaws`, the laws `OSSpaceTimeLaws` of `osST D V t s = osRealTime D t *
       Cx.map (V s)`: a representation of `ℝ × ℝ³` by isometries, each invertible, jointly
       strongly continuous, fixing the vacuum, with `U(t, 0)` the real time.
       `offDiag_spaceRep`, `offDiag_spaceTimeLaws`: for the datum of the family.
   X5  `carrier_cube_spaceTime_ball`: on the hypotheses of A3 and nothing more.
   N′  `spaceOp_eq_one_of_kern`, `coin_spaceOp_eq_one`: the fair sign reads the identity.

  The other side of the instrument is NOT here: no family of this module has a translation of the
  space that moves a vector.  The page names one, to be built under its own stake.

  NOT proved: the rotations of the space; a boost; the joint spectrum of the energy and the
  momenta; separability of the space; the Wightman distributions, the tube in the space variables,
  locality.  The three hypotheses of A3 on the lattice are not proved.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagRealTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime

noncomputable section

/-! ## The vectors of the space -/

/-- The vector of the space with the three coordinates `s`, at the time `0`. -/
def spaceVec (s : Fin 3 → ℝ) : Spacetime4 := Fin.cases 0 s

lemma spaceVec_time (s : Fin 3 → ℝ) : spaceVec s 0 = 0 := rfl

lemma spaceVec_succ (s : Fin 3 → ℝ) (k : Fin 3) : spaceVec s k.succ = s k := rfl

lemma spaceVec_zero : spaceVec 0 = 0 := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rfl
  · rfl

lemma spaceVec_add (s s' : Fin 3 → ℝ) : spaceVec (s + s') = spaceVec s + spaceVec s' := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · show (0 : ℝ) = 0 + 0
    rw [add_zero]
  · rfl

lemma continuous_spaceVec : Continuous spaceVec := by
  refine continuous_pi fun μ ↦ ?_
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · have h : (fun s : Fin 3 → ℝ ↦ spaceVec s 0) = fun _ ↦ (0 : ℝ) := funext fun s ↦ rfl
    rw [h]
    exact continuous_const
  · have h : (fun s : Fin 3 → ℝ ↦ spaceVec s k.succ) = fun s ↦ s k := funext fun s ↦ rfl
    rw [h]
    exact continuous_apply k

/-- The time reflection fixes a vector of the space. -/
lemma timeRefl_sub_spaceVec (v : Spacetime4) (s : Fin 3 → ℝ) :
    timeReflEquiv4 (v - spaceVec s) = timeReflEquiv4 v - spaceVec s := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · show -(v 0 - spaceVec s 0) = -v 0 - spaceVec s 0
    rw [spaceVec_time, sub_zero, sub_zero]
  · rfl

/-! ## The translate of a one-point function -/

/-- The translate `f(· − a)` of a one-point test function. -/
def transFn (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compSubConstCLM ℂ a f

lemma transFn_apply (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    transFn a f v = f (v - a) := rfl

lemma transFn_zero (f : SchwartzMap Spacetime4 ℂ) : transFn 0 f = f := by
  ext v
  rw [transFn_apply, sub_zero]

lemma transFn_add (a b : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) :
    transFn (a + b) f = transFn a (transFn b f) := by
  ext v
  rw [transFn_apply, transFn_apply, transFn_apply, sub_sub]

lemma transFn_spaceVec_zero (f : SchwartzMap Spacetime4 ℂ) : transFn (spaceVec 0) f = f := by
  rw [spaceVec_zero]
  exact transFn_zero f

lemma transFn_spaceVec_add (s s' : Fin 3 → ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    transFn (spaceVec (s + s')) f = transFn (spaceVec s) (transFn (spaceVec s') f) := by
  rw [spaceVec_add]
  exact transFn_add _ _ f

lemma transFn_shiftFn_comm (a : Spacetime4) (t : ℝ) (f : SchwartzMap Spacetime4 ℂ) :
    transFn a (shiftFn t f) = shiftFn t (transFn a f) := by
  ext v
  rw [transFn_apply, shiftFn_apply, shiftFn_apply, transFn_apply, sub_right_comm]

/-- The integral of a translate of a test function is its integral. -/
lemma integral_transFn (a : Spacetime4) (f : SchwartzMap Spacetime4 ℂ) :
    ∫ v : Spacetime4, transFn a f v = ∫ v : Spacetime4, f v :=
  integral_sub_right_eq_self (μ := (volume : Measure Spacetime4)) (fun v : Spacetime4 ↦ f v) a

lemma transFn_bdd {f : SchwartzMap Spacetime4 ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (a : Spacetime4) :
    ∀ v : Spacetime4, transFn a f v ≠ 0 →
      euclidNormSq4 v ≤ (2 * (R + 1 + euclidNormSq4 a)) ^ 2 := by
  intro v hv
  have h : euclidNormSq4 (v - a) ≤ R ^ 2 := hf (v - a) hv
  have h2 := euclidNormSq4_le_two v a
  have hA := euclidNormSq4_nonneg' a
  nlinarith [sq_nonneg R, sq_nonneg (euclidNormSq4 a), mul_nonneg hR.le hA]

/-! ## The generator translated by a vector of the space -/

/-- The generator with every function translated by the vector `spaceVec s` of the space.  The
slabs of the times do not move. -/
@[reducible] def PChain.strans (s : Fin 3 → ℝ) (P : PChain) : PChain :=
  ⟨P.r, fun k ↦ transFn (spaceVec s) (P.f k),
    P.toChain.tLow, P.toChain.tHigh, 2 * (P.toChain.R + 1 + euclidNormSq4 (spaceVec s)),
    by
      have h1 := P.toChain.hR
      have h2 := euclidNormSq4_nonneg' (spaceVec s)
      linarith,
    fun k v ↦ P.toChain.hReal k (v - spaceVec s),
    fun k ↦ transFn_bdd P.toChain.hR (P.toChain.hBdd k) (spaceVec s),
    fun k v hv ↦ by
      have hs := P.toChain.hSlab k (v - spaceVec s) hv
      have e0 : (v - spaceVec s) 0 = v 0 := by
        show v 0 - spaceVec s 0 = v 0
        rw [spaceVec_time, sub_zero]
      rw [e0] at hs
      exact hs,
    P.toChain.hPos, P.toChain.hLowHigh, P.toChain.hOrder⟩

theorem PChain.strans_zero (P : PChain) : P.strans 0 = P := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ transFn_spaceVec_zero (f k))

theorem PChain.strans_add (s s' : Fin 3 → ℝ) (P : PChain) :
    P.strans (s + s') = (P.strans s').strans s := by
  cases P with
  | mk r f hex => exact PChain.eq_of_f (funext fun k ↦ transFn_spaceVec_add s s' (f k))

theorem PChain.strans_shift (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (P : PChain) :
    (P.shift t ht).strans s = (P.strans s).shift t ht := by
  cases P with
  | mk r f hex =>
    exact PChain.eq_of_f (funext fun k ↦ transFn_shiftFn_comm (spaceVec s) t (f k))

theorem vac_strans (s : Fin 3 → ℝ) : vac.strans s = vac :=
  PChain.eq_of_f (funext fun k ↦ Fin.elim0 k)

/-! ## X1. The reflected product of two translated generators -/

/-- **X1: THE REFLECTED PRODUCT OF TWO GENERATORS TRANSLATED BY ONE VECTOR OF THE SPACE IS THE
TRANSLATE OF THE REFLECTED PRODUCT.**  The time reflection fixes a vector of the space. -/
theorem pair_strans_eq (s : Fin 3 → ℝ) (P Q : PChain) :
    timeOrderedOSPairOffDiag (P.strans s).toChain (Q.strans s).toChain =
      offDiagShiftN (P.r + Q.r) (spaceVec s)
        (timeOrderedOSPairOffDiag P.toChain Q.toChain) := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply (P.strans s).toChain (Q.strans s).toChain x).trans ?_
  refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain
    (fun k ↦ x k - spaceVec s)).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun
      (osPairFactors_left (P.strans s).toChain (Q.strans s).toChain i) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
    show reflFn (transFn (spaceVec s) (P.f (Fin.rev i))) (x (Fin.castAdd Q.r i)) =
      reflFn (P.f (Fin.rev i)) (x (Fin.castAdd Q.r i) - spaceVec s)
    rw [reflFn_apply, reflFn_apply, transFn_apply, timeRefl_sub_spaceVec]
  · refine (DFunLike.congr_fun
      (osPairFactors_right (P.strans s).toChain (Q.strans s).toChain j) _).trans ?_
    refine Eq.trans ?_
      (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
    rfl

theorem pairVal_strans {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (s : Fin 3 → ℝ) (P Q : PChain) :
    pairVal S (P.strans s) (Q.strans s) = pairVal S P Q := by
  unfold pairVal
  rw [pair_strans_eq s P Q]
  exact hS.shift _ _ _

theorem kern_strans {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (s : Fin 3 → ℝ) (P Q : PChain) :
    kern S (P.strans s) (Q.strans s) = kern S P Q := by
  unfold kern
  rw [pairVal_strans hS s P Q, pairVal_strans hS s Q P]

/-! ## X2. The linear map on the combinations and the operator on the Hilbert space -/

/-- A map of the generators that keeps the kernel keeps the form. -/
theorem form_mapDomain_both (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (τ : PChain → PChain) (hτ : ∀ P Q : PChain, kern S (τ P) (τ Q) = kern S P Q)
    (x y : PChain →₀ ℝ) :
    form S (Finsupp.mapDomain τ x) (Finsupp.mapDomain τ y) = form S x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, h₁, h₂]
  | single P a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      simp only [Finsupp.mapDomain_add, map_add, h₁, h₂]
    | single Q b =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, form_single, form_single, hτ]

/-- The translation of the space on the finite real combinations of the generators. -/
def stransLin (s : Fin 3 → ℝ) : (PChain →₀ ℝ) →ₗ[ℝ] (PChain →₀ ℝ) :=
  Finsupp.lmapDomain ℝ ℝ (PChain.strans s)

theorem stransLin_apply (s : Fin 3 → ℝ) (x : PChain →₀ ℝ) :
    stransLin s x = Finsupp.mapDomain (PChain.strans s) x := rfl

theorem form_stransLin {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (s : Fin 3 → ℝ) (x y : PChain →₀ ℝ) :
    form S (stransLin s x) (stransLin s y) = form S x y :=
  form_mapDomain_both S (PChain.strans s) (fun P Q ↦ kern_strans hS s P Q) x y

theorem stransLin_zero (x : PChain →₀ ℝ) : stransLin 0 x = x := by
  have h : PChain.strans 0 = id := funext fun P ↦ P.strans_zero
  rw [stransLin_apply, h, Finsupp.mapDomain_id]

theorem stransLin_add (s s' : Fin 3 → ℝ) (x : PChain →₀ ℝ) :
    stransLin (s + s') x = stransLin s (stransLin s' x) := by
  have h : PChain.strans (s + s') = PChain.strans s ∘ PChain.strans s' :=
    funext fun P ↦ P.strans_add s s'
  rw [stransLin_apply, stransLin_apply, stransLin_apply, h, Finsupp.mapDomain_comp]

theorem stransLin_vac (s : Fin 3 → ℝ) :
    stransLin s (Finsupp.single vac 1) = Finsupp.single vac 1 := by
  rw [stransLin_apply, Finsupp.mapDomain_single, vac_strans]

theorem stransLin_shiftLin (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : PChain →₀ ℝ) :
    stransLin s (shiftLin t x) = shiftLin t (stransLin s x) := by
  have h : PChain.strans s ∘ shiftT t = shiftT t ∘ PChain.strans s := funext fun P ↦ by
    rw [Function.comp_apply, Function.comp_apply, shiftT_of_nonneg ht, shiftT_of_nonneg ht,
      PChain.strans_shift]
  rw [stransLin_apply, shiftLin_apply, stransLin_apply, shiftLin_apply,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, h]

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two bounded operators of the Hilbert space of a datum that agree on the embedded vectors are
equal. -/
theorem os_clm_ext (D : OSData E) {A B : OSHilbert D →L[ℝ] OSHilbert D}
    (h : ∀ x : E, A (osEmbed D x) = B (osEmbed D x)) : A = B := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  refine UniformSpace.Completion.induction_on ψ (isClosed_eq A.continuous B.continuous)
    (fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact h x

/-- The complexification of an isometry is an isometry. -/
theorem Cx_norm_map_of_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT : ∀ ψ : H, ‖T ψ‖ = ‖ψ‖) (x : Cx H) : ‖Cx.map T x‖ = ‖x‖ := by
  have h : ‖Cx.map T x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Cx.norm_sq, Cx.norm_sq]
    show ‖T x.re‖ ^ 2 + ‖T x.im‖ ^ 2 = _
    rw [hT, hT]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- **THE LAWS OF A FAMILY OF REAL OPERATORS THAT REPRESENTS THE TRANSLATIONS OF THE SPACE** on the
Hilbert space of a datum. -/
structure OSSpaceRep (D : OSData E) (V : (Fin 3 → ℝ) → (OSHilbert D →L[ℝ] OSHilbert D)) :
    Prop where
  zero : V 0 = 1
  add : ∀ s s' : Fin 3 → ℝ, V (s + s') = V s * V s'
  norm : ∀ (s : Fin 3 → ℝ) (ψ : OSHilbert D), ‖V s ψ‖ = ‖ψ‖
  vacuum : ∀ s : Fin 3 → ℝ, V s (osVacuum D) = osVacuum D
  cont : ∀ ψ : OSHilbert D, Continuous fun s : Fin 3 → ℝ ↦ V s ψ
  comm : ∀ (s : Fin 3 → ℝ) (t : ℝ),
    Cx.map (V s) * osRealTime D t = osRealTime D t * Cx.map (V s)

/-- The operator of the translation by the time `t` and the vector `s` of the space, on the
complexified space. -/
def osST (D : OSData E) (V : (Fin 3 → ℝ) → (OSHilbert D →L[ℝ] OSHilbert D)) (t : ℝ)
    (s : Fin 3 → ℝ) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  osRealTime D t * Cx.map (V s)

theorem osST_apply (D : OSData E) (V : (Fin 3 → ℝ) → (OSHilbert D →L[ℝ] OSHilbert D)) (t : ℝ)
    (s : Fin 3 → ℝ) (x : OSHilbertC D) :
    osST D V t s x = osRealTime D t (Cx.map (V s) x) := rfl

/-- **THE LAWS OF A REPRESENTATION OF THE TRANSLATIONS OF SPACE AND TIME** on the complexified
space of a datum: a representation of the group `ℝ × ℝ³` by isometries, each invertible, jointly
strongly continuous, fixing the vacuum, whose restriction to the time is the real time. -/
structure OSSpaceTimeLaws (D : OSData E)
    (U : ℝ → (Fin 3 → ℝ) → (OSHilbertC D →L[ℂ] OSHilbertC D)) : Prop where
  zero : U 0 0 = 1
  add : ∀ (t t' : ℝ) (s s' : Fin 3 → ℝ), U (t + t') (s + s') = U t s * U t' s'
  norm : ∀ (t : ℝ) (s : Fin 3 → ℝ) (x : OSHilbertC D), ‖U t s x‖ = ‖x‖
  mul_neg : ∀ (t : ℝ) (s : Fin 3 → ℝ), U t s * U (-t) (-s) = 1
  neg_mul : ∀ (t : ℝ) (s : Fin 3 → ℝ), U (-t) (-s) * U t s = 1
  vacuum : ∀ (t : ℝ) (s : Fin 3 → ℝ), U t s (osVacuumC D) = osVacuumC D
  cont : ∀ x : OSHilbertC D, Continuous fun p : ℝ × (Fin 3 → ℝ) ↦ U p.1 p.2 x
  time : ∀ t : ℝ, U t 0 = osRealTime D t

/-- The complexified operators of a strongly continuous family are strongly continuous. -/
theorem continuous_cxmap_apply {D : OSData E}
    {V : (Fin 3 → ℝ) → (OSHilbert D →L[ℝ] OSHilbert D)}
    (hc : ∀ ψ : OSHilbert D, Continuous fun s : Fin 3 → ℝ ↦ V s ψ) (x : OSHilbertC D) :
    Continuous fun s : Fin 3 → ℝ ↦ Cx.map (V s) x := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 := (hc x.re).tendsto s₀
  have h2 := (hc x.im).tendsto s₀
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  show Tendsto (fun s : Fin 3 → ℝ ↦ Cx.map (V s) x) (𝓝 s₀) (𝓝 (Cx.map (V s₀) x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_) hsum
  exact Cx.norm_le_re_add_im (Cx.map (V s) x - Cx.map (V s₀) x)

/-- **X4: FOR EVERY DATUM WITH `hcont` AND EVERY FAMILY WITH THE LAWS OF THE TRANSLATIONS OF THE
SPACE, THE REAL TIME AND THE COMPLEXIFIED FAMILY ARE ONE REPRESENTATION OF `ℝ × ℝ³`.** -/
theorem osSpaceTimeLaws (D : OSData E)
    (hcont : ∀ x : E, Tendsto (fun ε : ℝ ↦ D.S x (D.shift ε x)) (𝓝[>] (0 : ℝ)) (𝓝 (D.S x x)))
    {V : (Fin 3 → ℝ) → (OSHilbert D →L[ℝ] OSHilbert D)} (hV : OSSpaceRep D V) :
    OSSpaceTimeLaws D (osST D V) := by
  have hzero : osST D V 0 0 = 1 := by
    unfold osST
    rw [osRealTime_zero D hcont, hV.zero, Cx.map_one, one_mul]
  have hadd : ∀ (t t' : ℝ) (s s' : Fin 3 → ℝ),
      osST D V (t + t') (s + s') = osST D V t s * osST D V t' s' := by
    intro t t' s s'
    unfold osST
    rw [osRealTime_add, hV.add, Cx.map_mul]
    calc osRealTime D t * osRealTime D t' * (Cx.map (V s) * Cx.map (V s'))
        = osRealTime D t * ((osRealTime D t' * Cx.map (V s)) * Cx.map (V s')) := by
          simp only [mul_assoc]
      _ = osRealTime D t * ((Cx.map (V s) * osRealTime D t') * Cx.map (V s')) := by
          rw [hV.comm]
      _ = osRealTime D t * Cx.map (V s) * (osRealTime D t' * Cx.map (V s')) := by
          simp only [mul_assoc]
  refine ⟨hzero, hadd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t s x
    rw [osST_apply, norm_osRealTime_apply, osRealTime_zero D hcont]
    show ‖Cx.map (V s) x‖ = ‖x‖
    exact Cx_norm_map_of_norm (hV.norm s) x
  · intro t s
    rw [← hadd, add_neg_cancel, add_neg_cancel, hzero]
  · intro t s
    rw [← hadd, neg_add_cancel, neg_add_cancel, hzero]
  · intro t s
    rw [osST_apply]
    have h : Cx.map (V s) (osVacuumC D) = osVacuumC D := by
      show Cx.map (V s) (Cx.ofReal (osVacuum D)) = Cx.ofReal (osVacuum D)
      rw [Cx.map_ofReal, hV.vacuum]
    rw [h, osRealTime_vacuum]
  · intro x
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, s₀⟩
    have hW := continuous_cxmap_apply hV.cont x
    have hU := continuous_osRealTime_apply D (Cx.map (V s₀) x)
    have h1 : Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦
        ‖Cx.map (V p.2) x - Cx.map (V s₀) x‖) (𝓝 (t₀, s₀)) (𝓝 0) := by
      have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
          ‖Cx.map (V p.2) x - Cx.map (V s₀) x‖ :=
        ((hW.comp continuous_snd).sub continuous_const).norm
      have h := hc.tendsto (t₀, s₀)
      simpa using h
    have h2 : Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦
        ‖osRealTime D p.1 (Cx.map (V s₀) x) - osRealTime D t₀ (Cx.map (V s₀) x)‖)
        (𝓝 (t₀, s₀)) (𝓝 0) := by
      have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
          ‖osRealTime D p.1 (Cx.map (V s₀) x) - osRealTime D t₀ (Cx.map (V s₀) x)‖ :=
        ((hU.comp continuous_fst).sub continuous_const).norm
      have h := hc.tendsto (t₀, s₀)
      simpa using h
    have hsum := h1.add h2
    rw [add_zero] at hsum
    show Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦ osST D V p.1 p.2 x) (𝓝 (t₀, s₀))
      (𝓝 (osST D V t₀ s₀ x))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun p ↦ norm_nonneg _) (fun p ↦ ?_) hsum
    have e : osST D V p.1 p.2 x - osST D V t₀ s₀ x =
        osRealTime D p.1 (Cx.map (V p.2) x - Cx.map (V s₀) x) +
          (osRealTime D p.1 (Cx.map (V s₀) x) - osRealTime D t₀ (Cx.map (V s₀) x)) := by
      rw [osST_apply, osST_apply, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    have hle := ContinuousLinearMap.le_opNorm (osRealTime D p.1)
      (Cx.map (V p.2) x - Cx.map (V s₀) x)
    have h1le := norm_osRealTime_le D p.1
    have hmul := mul_le_mul_of_nonneg_right h1le
      (norm_nonneg (Cx.map (V p.2) x - Cx.map (V s₀) x))
    rw [one_mul] at hmul
    exact hle.trans hmul
  · intro t
    unfold osST
    rw [hV.zero, Cx.map_one, mul_one]

end General

/-- **X2: THE OPERATOR OF THE TRANSLATION OF THE SPACE BY `s`** on the Hilbert space of the datum
of a family with the four properties. -/
def spaceOp {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)
    (s : Fin 3 → ℝ) :
    OSHilbert (osDataOfOffDiag hS) →L[ℝ] OSHilbert (osDataOfOffDiag hS) :=
  osSymmOp (osDataOfOffDiag hS) (stransLin s) (fun x y ↦ form_stransLin hS s x y)

section Space

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

theorem spaceOp_embed (s : Fin 3 → ℝ) (x : PChain →₀ ℝ) :
    spaceOp hS s (osEmbed (osDataOfOffDiag hS) x) =
      osEmbed (osDataOfOffDiag hS) (stransLin s x) :=
  osSymmOp_embed _ _ _ x

theorem spaceOp_zero : spaceOp hS 0 = 1 := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [spaceOp_embed, stransLin_zero]
  rfl

theorem spaceOp_add (s s' : Fin 3 → ℝ) :
    spaceOp hS (s + s') = spaceOp hS s * spaceOp hS s' := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [spaceOp_embed, stransLin_add]
  show _ = spaceOp hS s (spaceOp hS s' (osEmbed (osDataOfOffDiag hS) x))
  rw [spaceOp_embed, spaceOp_embed]

theorem norm_spaceOp (s : Fin 3 → ℝ) (ψ : OSHilbert (osDataOfOffDiag hS)) :
    ‖spaceOp hS s ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

theorem spaceOp_vacuum (s : Fin 3 → ℝ) :
    spaceOp hS s (osVacuum (osDataOfOffDiag hS)) = osVacuum (osDataOfOffDiag hS) :=
  osSymmOp_vacuum _ _ _ (stransLin_vac s)

theorem spaceOp_commute_semigroup (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    spaceOp hS s * osSemigroup (osDataOfOffDiag hS) t =
      osSemigroup (osDataOfOffDiag hS) t * spaceOp hS s :=
  osSymmOp_semigroup _ _ _ (fun {t} ht x ↦ stransLin_shiftLin s ht x) ht

theorem spaceOp_commute_realTime (s : Fin 3 → ℝ) (t : ℝ) :
    Cx.map (spaceOp hS s) * osRealTime (osDataOfOffDiag hS) t =
      osRealTime (osDataOfOffDiag hS) t * Cx.map (spaceOp hS s) :=
  osSymmOp_commute_osRealTime _ _ _ (fun {t} ht x ↦ stransLin_shiftLin s ht x) t

theorem lipschitz_spaceOp (s : Fin 3 → ℝ) : LipschitzWith 1 (spaceOp hS s) := by
  refine LipschitzWith.of_dist_le_mul fun φ ψ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub, norm_spaceOp]

end Space

/-! ## X3. The strong continuity -/

/-- The translation of the slots of `Q` by a vector of the space. -/
def sslotVec (P Q : PChain) (s : Fin 3 → ℝ) : SpacetimeN (P.r + Q.r) :=
  Fin.append (fun _ : Fin P.r ↦ (0 : Spacetime4)) (fun _ : Fin Q.r ↦ spaceVec s)

lemma sslotVec_left (P Q : PChain) (s : Fin 3 → ℝ) (i : Fin P.r) :
    sslotVec P Q s (Fin.castAdd Q.r i) = 0 := by
  unfold sslotVec
  rw [Fin.append_left]

lemma sslotVec_right (P Q : PChain) (s : Fin 3 → ℝ) (j : Fin Q.r) :
    sslotVec P Q s (Fin.natAdd P.r j) = spaceVec s := by
  unfold sslotVec
  rw [Fin.append_right]

lemma sslotVec_time (P Q : PChain) (s : Fin 3 → ℝ) (l : Fin (P.r + Q.r)) :
    sslotVec P Q s l 0 = 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · rw [sslotVec_left]
    rfl
  · rw [sslotVec_right]
    rfl

lemma sslotVec_zero (P Q : PChain) : sslotVec P Q 0 = 0 := by
  funext l
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · rw [sslotVec_left]
    rfl
  · rw [sslotVec_right, spaceVec_zero]
    rfl

lemma continuous_sslotVec (P Q : PChain) : Continuous fun s : Fin 3 → ℝ ↦ sslotVec P Q s := by
  refine continuous_pi fun l ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) l
  · have h : (fun s : Fin 3 → ℝ ↦ sslotVec P Q s (Fin.castAdd Q.r i)) =
        fun _ ↦ (0 : Spacetime4) := funext fun s ↦ sslotVec_left P Q s i
    rw [h]
    exact continuous_const
  · have h : (fun s : Fin 3 → ℝ ↦ sslotVec P Q s (Fin.natAdd P.r j)) = fun s ↦ spaceVec s :=
      funext fun s ↦ sslotVec_right P Q s j
    rw [h]
    exact continuous_spaceVec

/-- The reflected product of `P` with the translated `Q` is the reflected product of `P` with `Q`,
translated in the slots of `Q`. -/
theorem pair_strans_right_apply (P Q : PChain) (s : Fin 3 → ℝ)
    (x : SpacetimeN (P.r + Q.r)) :
    (timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain).1 x =
      (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - sslotVec P Q s) := by
  refine (timeOrderedOSPairOffDiag_apply P.toChain (Q.strans s).toChain x).trans ?_
  refine Eq.trans ?_
    (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain (x - sslotVec P Q s)).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun (osPairFactors_left P.toChain (Q.strans s).toChain i) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_left P.toChain Q.toChain i) _).symm
    have e : (x - sslotVec P Q s) (Fin.castAdd Q.r i) = x (Fin.castAdd Q.r i) := by
      show x (Fin.castAdd Q.r i) - sslotVec P Q s (Fin.castAdd Q.r i) = x (Fin.castAdd Q.r i)
      rw [sslotVec_left, sub_zero]
    exact (congrArg (fun v : Spacetime4 ↦ reflFn (P.f (Fin.rev i)) v) e).symm
  · refine (DFunLike.congr_fun (osPairFactors_right P.toChain (Q.strans s).toChain j) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_right P.toChain Q.toChain j) _).symm
    have e : (x - sslotVec P Q s) (Fin.natAdd P.r j) = x (Fin.natAdd P.r j) - spaceVec s := by
      show x (Fin.natAdd P.r j) - sslotVec P Q s (Fin.natAdd P.r j) =
        x (Fin.natAdd P.r j) - spaceVec s
      rw [sslotVec_right]
    exact (congrArg (fun v : Spacetime4 ↦ Q.f j v) e).symm

/-- **THE SUPPORT STAYS IN THE ONE SHELL**: a translation of the space moves no time. -/
theorem pair_strans_right_shell (P Q : PChain) (s : Fin 3 → ℝ)
    (x : SpacetimeN (P.r + Q.r))
    (hx : (timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain).1 x ≠ 0) :
    x ∈ offDiagShell4D (P.r + Q.r) (osPairSep P.toChain Q.toChain) := by
  rw [pair_strans_right_apply] at hx
  have hfac : ∀ l : Fin (P.r + Q.r),
      osPairFactors P.toChain Q.toChain l ((x - sslotVec P Q s) l) ≠ 0 := by
    intro l h0
    apply hx
    refine (timeOrderedOSPairOffDiag_apply P.toChain Q.toChain (x - sslotVec P Q s)).trans ?_
    exact Finset.prod_eq_zero (Finset.mem_univ l) h0
  have htime : ∀ l : Fin (P.r + Q.r), (x - sslotVec P Q s) l 0 = x l 0 := by
    intro l
    show x l 0 - sslotVec P Q s l 0 = x l 0
    rw [sslotVec_time, sub_zero]
  have hgap : ∀ l₁ l₂ : Fin (P.r + Q.r), l₁ < l₂ →
      osPairSep P.toChain Q.toChain ≤ x l₂ 0 - x l₁ 0 := by
    intro l₁ l₂ hlt
    have h1 := (osPairFactors_slab P.toChain Q.toChain l₁ _ (hfac l₁)).2
    have h2 := (osPairFactors_slab P.toChain Q.toChain l₂ _ (hfac l₂)).1
    have hsep := osPairSep_le_gap P.toChain Q.toChain hlt
    rw [htime l₁] at h1
    rw [htime l₂] at h2
    linarith
  have hpos := (osPairSep_pos P.toChain Q.toChain).le
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := hgap i j hlt
    have hsq : osPairSep P.toChain Q.toChain ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  · have h := hgap j i hgt
    have hsq : osPairSep P.toChain Q.toChain ^ 2 ≤ (x i 0 - x j 0) ^ 2 := by nlinarith
    exact hsq.trans (Finset.single_le_sum (f := fun μ : Fin 4 ↦ (x i μ - x j μ) ^ 2)
      (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0))

/-- **X3: THE VALUE ON THE REFLECTED PRODUCT IS CONTINUOUS IN THE TRANSLATION OF THE SECOND
GENERATOR BY A VECTOR OF THE SPACE, AT ZERO.** -/
theorem pairVal_strans_right_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (P Q : PChain) :
    Tendsto (fun s : Fin 3 → ℝ ↦ pairVal S P (Q.strans s)) (𝓝 0) (𝓝 (pairVal S P Q)) := by
  obtain ⟨B, hB0, hB⟩ := hS.l1 (P.r + Q.r) (osPairSep_pos P.toChain Q.toChain)
  have hL1 := Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub (P.r + Q.r)
    (timeOrderedOSPairOffDiag P.toChain Q.toChain).1
  have hslot : Tendsto (fun s : Fin 3 → ℝ ↦ sslotVec P Q s) (𝓝 0) (𝓝 0) := by
    have h := (continuous_sslotVec P Q).tendsto 0
    rw [sslotVec_zero] at h
    exact h
  have hmod : Tendsto (fun s : Fin 3 → ℝ ↦ B * ∫ x : SpacetimeN (P.r + Q.r),
      ‖(timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - sslotVec P Q s) -
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x‖) (𝓝 0) (𝓝 0) := by
    have h := (hL1.comp hslot).const_mul B
    rw [mul_zero] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_) hmod
  have hsub : pairVal S P (Q.strans s) - pairVal S P Q =
      S (P.r + Q.r)
        ((timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))) := by
    rw [map_sub]
    rfl
  rw [hsub]
  have hval : ∀ x : SpacetimeN (P.r + Q.r),
      ((timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))).1 x =
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 (x - sslotVec P Q s) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x := by
    intro x
    show (timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain).1 x -
        (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x = _
    rw [pair_strans_right_apply P Q s x]
  have hshell : ∀ x : SpacetimeN (P.r + Q.r),
      ((timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r)) -
          (timeOrderedOSPairOffDiag P.toChain Q.toChain :
            OffDiagSchwartzSubmodule (P.r + Q.r))).1 x ≠ 0 →
        x ∈ offDiagShell4D (P.r + Q.r) (osPairSep P.toChain Q.toChain) := by
    intro x hx
    by_cases h1 : (timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain).1 x = 0
    · have h2 : (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x ≠ 0 := by
        intro h0
        apply hx
        show (timeOrderedOSPairOffDiag P.toChain (Q.strans s).toChain).1 x -
            (timeOrderedOSPairOffDiag P.toChain Q.toChain).1 x = 0
        rw [h1, h0, sub_zero]
      have h3 : (timeOrderedOSPairOffDiag P.toChain (Q.strans 0).toChain).1 x ≠ 0 := by
        rw [pair_strans_right_apply P Q 0 x, sslotVec_zero, sub_zero]
        exact h2
      exact pair_strans_right_shell P Q 0 x h3
    · exact pair_strans_right_shell P Q s x h1
  refine (hB _ hshell).trans (le_of_eq ?_)
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ congrArg norm (hval x))

theorem kern_strans_right_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (P Q : PChain) :
    Tendsto (fun s : Fin 3 → ℝ ↦ kern S P (Q.strans s)) (𝓝 0) (𝓝 (kern S P Q)) := by
  have h1 := pairVal_strans_right_tendsto hS P Q
  have h2 : Tendsto (fun s : Fin 3 → ℝ ↦ pairVal S (Q.strans s) P) (𝓝 0)
      (𝓝 (pairVal S Q P)) := by
    have hneg : Tendsto (fun s : Fin 3 → ℝ ↦ -s) (𝓝 0) (𝓝 0) := by
      have h := (continuous_neg : Continuous fun s : Fin 3 → ℝ ↦ -s).tendsto 0
      rw [neg_zero] at h
      exact h
    refine ((pairVal_strans_right_tendsto hS Q P).comp hneg).congr fun s ↦ ?_
    show pairVal S Q (P.strans (-s)) = pairVal S (Q.strans s) P
    have h := pairVal_strans hS (-s) (Q.strans s) P
    have e : (Q.strans s).strans (-s) = Q := by
      rw [← PChain.strans_add, neg_add_cancel, PChain.strans_zero]
    rw [e] at h
    exact h
  unfold kern
  exact (((Complex.continuous_re.tendsto _).comp h1).add
    ((Complex.continuous_re.tendsto _).comp h2)).div_const 2

theorem form_stransLin_right_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) (x : PChain →₀ ℝ) :
    Tendsto (fun s : Fin 3 → ℝ ↦ form S x (stransLin s x)) (𝓝 0) (𝓝 (form S x x)) := by
  have hL : ∀ s : Fin 3 → ℝ, form S x (stransLin s x) =
      ∑ P ∈ x.support, ∑ Q ∈ x.support, x P * x Q * kern S P (Q.strans s) := fun s ↦ by
    rw [stransLin_apply, form_mapDomain_right]
  refine Tendsto.congr (fun s ↦ (hL s).symm) ?_
  rw [form_apply]
  refine tendsto_finsetSum _ fun P _ ↦ tendsto_finsetSum _ fun Q _ ↦ ?_
  exact (kern_strans_right_tendsto hS P Q).const_mul (x P * x Q)

section SpaceCont

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (hS : OffDiagOSHyp S)

/-- The translations of the space are strongly continuous at zero. -/
theorem spaceOp_tendsto_zero (ψ : OSHilbert (osDataOfOffDiag hS)) :
    Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp hS s ψ) (𝓝 0) (𝓝 ψ) := by
  have heq : Equicontinuous
      (fun (s : Fin 3 → ℝ) (ψ : OSHilbert (osDataOfOffDiag hS)) ↦ spaceOp hS s ψ) :=
    (LipschitzWith.uniformEquicontinuous _ 1 (fun s ↦ lipschitz_spaceOp hS s)).equicontinuous
  have hclosed : IsClosed {ψ : OSHilbert (osDataOfOffDiag hS) |
      Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp hS s ψ) (𝓝 0) (𝓝 ψ)} :=
    heq.isClosed_setOfPred_tendsto continuous_id
  refine UniformSpace.Completion.induction_on ψ hclosed (fun q ↦ ?_)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  show Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp hS s (osEmbed (osDataOfOffDiag hS) x)) (𝓝 0)
    (𝓝 (osEmbed (osDataOfOffDiag hS) x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_sq_tendsto_zero (fun s ↦ norm_nonneg _) ?_
  have hg : Tendsto (fun s : Fin 3 → ℝ ↦ 2 * (form S x x - form S x (stransLin s x)))
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : Fin 3 → ℝ ↦ form S x x - form S x (stransLin s x)) (𝓝 0)
        (𝓝 (form S x x - form S x x)) :=
      tendsto_const_nhds.sub (form_stransLin_right_tendsto hS x)
    have h2 := h1.const_mul 2
    rw [sub_self, mul_zero] at h2
    exact h2
  refine hg.congr fun s ↦ ?_
  rw [spaceOp_embed, ← map_sub (osEmbed (osDataOfOffDiag hS)), osEmbed_norm_sq]
  show 2 * (form S x x - form S x (stransLin s x)) =
    form S (stransLin s x - x) (stransLin s x - x)
  have h1 := form_stransLin hS s x x
  have h2 := form_symm S (stransLin s x) x
  simp only [map_sub, LinearMap.sub_apply]
  linarith

/-- **X3: THE TRANSLATIONS OF THE SPACE ARE STRONGLY CONTINUOUS.** -/
theorem continuous_spaceOp_apply (ψ : OSHilbert (osDataOfOffDiag hS)) :
    Continuous fun s : Fin 3 → ℝ ↦ spaceOp hS s ψ := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h0 := spaceOp_tendsto_zero hS (spaceOp hS s₀ ψ)
  have hsub : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    have hc : Continuous fun s : Fin 3 → ℝ ↦ s - s₀ := continuous_id.sub continuous_const
    have h : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 (s₀ - s₀)) := hc.tendsto s₀
    rw [sub_self] at h
    exact h
  show Tendsto (fun s : Fin 3 → ℝ ↦ spaceOp hS s ψ) (𝓝 s₀) (𝓝 (spaceOp hS s₀ ψ))
  refine (h0.comp hsub).congr fun s ↦ ?_
  show spaceOp hS (s - s₀) (spaceOp hS s₀ ψ) = spaceOp hS s ψ
  have h := spaceOp_add hS (s - s₀) s₀
  rw [sub_add_cancel] at h
  rw [h]
  rfl

/-- **X2 AND X3 AS ONE RECORD**: the translations of the space on the datum of a family with the
four properties. -/
theorem offDiag_spaceRep : OSSpaceRep (osDataOfOffDiag hS) (spaceOp hS) where
  zero := spaceOp_zero hS
  add := spaceOp_add hS
  norm := norm_spaceOp hS
  vacuum := spaceOp_vacuum hS
  cont := continuous_spaceOp_apply hS
  comm := spaceOp_commute_realTime hS

/-- **X4 FOR THE DATUM OF A FAMILY WITH THE FOUR PROPERTIES**: the translations of space and time
act on the complexification of its Hilbert space by one strongly continuous unitary representation
of `ℝ × ℝ³` that fixes the vacuum.  No gap is asked and no continuity is assumed. -/
theorem offDiag_spaceTimeLaws :
    OSSpaceTimeLaws (osDataOfOffDiag hS) (osST (osDataOfOffDiag hS) (spaceOp hS)) :=
  osSpaceTimeLaws (osDataOfOffDiag hS) (offDiag_hcont hS) (offDiag_spaceRep hS)

/-- **N′, FOR EVERY FAMILY**: if a translation of the space of the second generator keeps the
kernel, its operator is the identity. -/
theorem spaceOp_eq_one_of_kern (s : Fin 3 → ℝ)
    (hk : ∀ P Q : PChain, kern S P (Q.strans s) = kern S P Q) : spaceOp hS s = 1 := by
  refine os_clm_ext (osDataOfOffDiag hS) fun x ↦ ?_
  rw [spaceOp_embed]
  show osEmbed (osDataOfOffDiag hS) (stransLin s x) = osEmbed (osDataOfOffDiag hS) x
  have hfx : form S x (stransLin s x) = form S x x := by
    rw [stransLin_apply, form_mapDomain_right, form_apply]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [hk P Q]
  have hn : ‖osEmbed (osDataOfOffDiag hS) (stransLin s x - x)‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq]
    show form S (stransLin s x - x) (stransLin s x - x) = 0
    have h1 := form_stransLin hS s x x
    have h2 := form_symm S (stransLin s x) x
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have hz : osEmbed (osDataOfOffDiag hS) (stransLin s x - x) = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hn)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

end SpaceCont

/-! ## N′. The fair sign reads the identity -/

lemma chainRe_strans (s : Fin 3 → ℝ) (P : PChain) : chainRe (P.strans s) = chainRe P := by
  show (∏ i : Fin P.r, ∫ v : Spacetime4, transFn (spaceVec s) (P.f i) v).re =
    (∏ i : Fin P.r, ∫ v : Spacetime4, P.f i v).re
  rw [Finset.prod_congr rfl fun i _ ↦ integral_transFn (spaceVec s) (P.f i)]

/-- **N′: THE FAIR SIGN HAS THE IDENTITY AT EVERY TRANSLATION OF THE SPACE.**  Its kernel does not
read the space. -/
theorem coin_spaceOp_eq_one (s : Fin 3 → ℝ) : spaceOp coin_osHyp s = 1 := by
  refine spaceOp_eq_one_of_kern coin_osHyp s fun P Q ↦ ?_
  rw [weight_kern coin_hSW P (Q.strans s), weight_kern coin_hSW P Q, chainRe_strans]

/-! ## X5. On the hypotheses of A3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **X5 (page section 38): THE TRANSLATIONS OF SPACE AND TIME ON A3'S LIMIT.**  On the hypotheses
of A3 and nothing more, the one subsequence of A3 carries, beside the conclusions of T5, one
strongly continuous unitary representation of `ℝ × ℝ³` on the complexification of the Hilbert space
of its datum, fixing the vacuum, whose restriction to the time is the real time.  None of the three
hypotheses on the lattice is proved. -/
theorem carrier_cube_spaceTime_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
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
          (∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) ∧
          OSRealTimeLaws (osDataOfOffDiag hS) ∧
          (∀ x : OSHilbertC (osDataOfOffDiag hS),
            inner ℂ (osVacuumC (osDataOfOffDiag hS)) x = 0 → ∀ z : ℂ, 0 < z.re →
              ‖osEvolve (osDataOfOffDiag hS) z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖) ∧
          OSSpaceTimeLaws (osDataOfOffDiag hS) (osST (osDataOfOffDiag hS) (spaceOp hS)) := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ, hRT, hEv⟩ :=
    carrier_cube_realTime_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hgap
  exact ⟨ν, hν, S, hconv, hEuc, hS, hgapD, hψ, hRT, hEv, offDiag_spaceTimeLaws hS⟩

end Lattice

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.pair_strans_eq
#print axioms Aperanton.OffDiagOSDatum.pairVal_strans
#print axioms Aperanton.OffDiagOSDatum.kern_strans
#print axioms Aperanton.OffDiagOSDatum.form_mapDomain_both
#print axioms Aperanton.OffDiagOSDatum.form_stransLin
#print axioms Aperanton.OffDiagOSDatum.os_clm_ext
#print axioms Aperanton.OffDiagOSDatum.osSpaceTimeLaws
#print axioms Aperanton.OffDiagOSDatum.spaceOp_zero
#print axioms Aperanton.OffDiagOSDatum.spaceOp_add
#print axioms Aperanton.OffDiagOSDatum.norm_spaceOp
#print axioms Aperanton.OffDiagOSDatum.spaceOp_vacuum
#print axioms Aperanton.OffDiagOSDatum.spaceOp_commute_semigroup
#print axioms Aperanton.OffDiagOSDatum.spaceOp_commute_realTime
#print axioms Aperanton.OffDiagOSDatum.pair_strans_right_apply
#print axioms Aperanton.OffDiagOSDatum.pair_strans_right_shell
#print axioms Aperanton.OffDiagOSDatum.pairVal_strans_right_tendsto
#print axioms Aperanton.OffDiagOSDatum.kern_strans_right_tendsto
#print axioms Aperanton.OffDiagOSDatum.form_stransLin_right_tendsto
#print axioms Aperanton.OffDiagOSDatum.spaceOp_tendsto_zero
#print axioms Aperanton.OffDiagOSDatum.continuous_spaceOp_apply
#print axioms Aperanton.OffDiagOSDatum.offDiag_spaceRep
#print axioms Aperanton.OffDiagOSDatum.offDiag_spaceTimeLaws
#print axioms Aperanton.OffDiagOSDatum.spaceOp_eq_one_of_kern
#print axioms Aperanton.OffDiagOSDatum.coin_spaceOp_eq_one
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_spaceTime_ball
