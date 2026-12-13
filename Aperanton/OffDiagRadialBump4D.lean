/-
  Aperanton/OffDiagRadialBump4D.lean -- THE RADIAL BUMPS: A ROTATION OF `O(4)` CARRIES A RADIAL
  BUMP TO A RADIAL BUMP, SO THE INVARIANCE OF THE TWO-POINT FUNCTIONAL IS AN IDENTITY BETWEEN
  KERNELS OF GENERATORS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 45
  (staked alone, `12a2c435a0`, before any line of this file), rows B1 to B4.

  `bumpGen ε c` is the one-point generator of the radial bump of radius `ε` at the centre `c`
  (the vacuum when `0 < ε < c₀` fails).  `ctr t y` is the point of time `t` and of the space `y`.
  The invariance is the family's, at the order 2 only: `O4Inv2 S`.

  What is proved.
   B1  `bumpGen_strans`, `bumpGen_shift`: the translate of the generator by a vector of the space,
       by a time `≥ 0`, is the generator at the translated centre.
   B2  `exists_o4_map`: two vectors of one Euclidean length are carried one to the other by an
       element of `Matrix.orthogonalGroup (Fin 4) ℝ` (a reflection, `houseMat`).
   B3  `pair_bump_o4`, `pairVal_bump_o4`: for a family invariant under `O(4)` at the order 2, the
       value on the reflected product of the bumps at `a`, `b` is the value on that of the bumps at
       `ΘQΘa`, `Qb`.
   B4  `kern_bump_rot`, `inner_bump_rot`: with `u` the vector of the bump at `t₁e₀`,
       `⟪u, A^τ V(y) u⟫ = ⟪u, A^{ρ} V(0) u⟫`, `ρ = √((τ + 2t₁)² + ‖y‖²) − 2t₁`.

  NOT proved here: the cone, the shell (rows C1, C2); nothing about a lattice; nothing is taken
  from lane B4's folder, and no statement is made about a rotation on a lattice.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagEuclideanForm4D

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

noncomputable section

/-! ## The centres -/

/-- The point of time `t` and of the space `y`. -/
def ctr (t : ℝ) (y : Fin 3 → ℝ) : Spacetime4 := Fin.cases t y

lemma ctr_zero (t : ℝ) (y : Fin 3 → ℝ) : ctr t y 0 = t := rfl

lemma ctr_succ (t : ℝ) (y : Fin 3 → ℝ) (k : Fin 3) : ctr t y k.succ = y k := rfl

lemma timeVec_succ (t : ℝ) (k : Fin 3) : timeVec t k.succ = 0 := by
  unfold timeVec
  rw [ite_eq_right (Fin.succ_ne_zero k)]

lemma timeVec_time (t : ℝ) : timeVec t 0 = t := by
  unfold timeVec
  simp

lemma ctr_add_timeVec (t s : ℝ) (y : Fin 3 → ℝ) : ctr t y + timeVec s = ctr (t + s) y := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · show t + timeVec s 0 = t + s
    rw [timeVec_time]
  · show y k + timeVec s k.succ = y k
    rw [timeVec_succ, add_zero]

lemma ctr_add_spaceVec (t : ℝ) (y s : Fin 3 → ℝ) : ctr t y + spaceVec s = ctr t (y + s) := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · show t + spaceVec s 0 = t
    rw [spaceVec_time, add_zero]
  · rfl

lemma timeRefl_ctr (t : ℝ) (y : Fin 3 → ℝ) : timeReflEquiv4 (ctr t y) = ctr (-t) y := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rfl
  · rw [timeRefl_apply, ite_eq_right (Fin.succ_ne_zero k)]
    rfl

lemma neg_ctr (t : ℝ) (y : Fin 3 → ℝ) : -ctr t y = ctr (-t) (-y) := by
  funext μ
  refine Fin.cases ?_ (fun k ↦ ?_) μ
  · rfl
  · rfl

/-- The squared length of a vector of the space. -/
def spNormSq (y : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, (y k) ^ 2

lemma spNormSq_nonneg (y : Fin 3 → ℝ) : 0 ≤ spNormSq y :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg _

lemma spNormSq_zero : spNormSq 0 = 0 := by
  unfold spNormSq
  simp

lemma spNormSq_half (y : Fin 3 → ℝ) : spNormSq ((1 / 2 : ℝ) • y) = spNormSq y / 4 := by
  unfold spNormSq
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

lemma euclidNormSq4_ctr (t : ℝ) (y : Fin 3 → ℝ) :
    euclidNormSq4 (ctr t y) = t ^ 2 + spNormSq y := by
  unfold euclidNormSq4 spNormSq
  rw [Fin.sum_univ_succ]
  rfl

lemma euclidNormSq4_timeRefl (v : Spacetime4) :
    euclidNormSq4 (timeReflEquiv4 v) = euclidNormSq4 v := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  have h0 : timeReflEquiv4 v 0 = -v 0 := rfl
  have h1 : timeReflEquiv4 v 1 = v 1 := rfl
  have h2 : timeReflEquiv4 v 2 = v 2 := rfl
  have h3 : timeReflEquiv4 v 3 = v 3 := rfl
  rw [h0, h1, h2, h3]
  ring

/-! ## The radial bump -/

/-- The radial bump of radius `ε` at the centre `c`, as a function. -/
def radialRaw (ε : ℝ) (c v : Spacetime4) : ℂ :=
  ((Real.smoothTransition ((ε ^ 2 - euclidNormSq4 (v - c)) / ε ^ 2) : ℝ) : ℂ)

lemma radialRaw_im (ε : ℝ) (c v : Spacetime4) : (radialRaw ε c v).im = 0 := Complex.ofReal_im _

lemma lt_of_radialRaw_ne_zero {ε : ℝ} {c v : Spacetime4} (h : radialRaw ε c v ≠ 0) :
    euclidNormSq4 (v - c) < ε ^ 2 := by
  by_contra hge
  apply h
  unfold radialRaw
  rw [Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hge]) (sq_nonneg ε)

lemma abs_coord_lt_of_radialRaw_ne_zero {ε : ℝ} (hε : 0 < ε) {c v : Spacetime4}
    (h : radialRaw ε c v ≠ 0) (μ : Fin 4) : |v μ - c μ| < ε := by
  have h1 := lt_of_radialRaw_ne_zero h
  have h2 : (v μ - c μ) ^ 2 ≤ euclidNormSq4 (v - c) :=
    Finset.single_le_sum (f := fun ν : Fin 4 ↦ ((v - c) ν) ^ 2) (fun ν _ ↦ sq_nonneg _)
      (Finset.mem_univ μ)
  exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt h2 h1) hε.le

lemma radialRaw_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    HasCompactSupport (radialRaw ε c) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ε) ?_
  intro v hv
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_pi_le_iff hε.le]
  intro μ
  rw [Real.dist_eq]
  exact (abs_coord_lt_of_radialRaw_ne_zero hε hv μ).le

lemma radialRaw_contDiff (ε : ℝ) (c : Spacetime4) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (radialRaw ε c) := by
  have hN : ContDiff ℝ (↑(⊤ : ℕ∞)) fun v : Spacetime4 ↦ euclidNormSq4 (v - c) := by
    show ContDiff ℝ (↑(⊤ : ℕ∞)) fun v : Spacetime4 ↦ ∑ μ : Fin 4, ((v - c) μ) ^ 2
    refine ContDiff.sum fun μ _ ↦ ?_
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff).sub
      contDiff_const).pow 2
  exact Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hN).div_const _))

/-- The radial bump of radius `ε` at the centre `c`, a Schwartz function. -/
def radialBump (ε : ℝ) (hε : 0 < ε) (c : Spacetime4) : SchwartzMap Spacetime4 ℂ :=
  (radialRaw_hasCompactSupport hε c).toSchwartzMap (radialRaw_contDiff ε c)

lemma radialBump_apply (ε : ℝ) (hε : 0 < ε) (c v : Spacetime4) :
    radialBump ε hε c v = radialRaw ε c v := rfl

lemma radialBump_bdd {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 →
      euclidNormSq4 v ≤ (2 * (ε + 1 + euclidNormSq4 c)) ^ 2 := by
  intro v hv
  have h1 : euclidNormSq4 (v - c) < ε ^ 2 := lt_of_radialRaw_ne_zero hv
  have h2 := euclidNormSq4_le_two v c
  have h3 := euclidNormSq4_nonneg c
  nlinarith [sq_nonneg ε, sq_nonneg (euclidNormSq4 c), mul_nonneg hε.le h3]

lemma radialBump_pos {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) :
    ∀ v : Spacetime4, radialBump ε hε c v ≠ 0 → c 0 - ε ≤ v 0 := by
  intro v hv
  have h := abs_coord_lt_of_radialRaw_ne_zero hε hv 0
  have h2 := (abs_lt.mp h).1
  linarith

/-- The one-point generator of an admissible radial bump. -/
@[reducible] def bumpAdm (ε : ℝ) (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) : PChain :=
  onePoint (2 * (ε + 1 + euclidNormSq4 c))
    (by
      have h := euclidNormSq4_nonneg c
      linarith)
    (c 0 - ε) (sub_pos.mpr hc) (radialBump ε hε c) (fun v ↦ radialRaw_im ε c v)
    (radialBump_bdd hε c) (radialBump_pos hε c)

/-- **THE ONE-POINT GENERATOR OF THE RADIAL BUMP** of radius `ε` at the centre `c`; the vacuum when
the bump is not admissible (`0 < ε < c₀` fails). -/
def bumpGen (ε : ℝ) (c : Spacetime4) : PChain :=
  if h : 0 < ε ∧ ε < c 0 then bumpAdm ε h.1 c h.2 else vac

lemma bumpGen_of {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) :
    bumpGen ε c = bumpAdm ε hε c hc := dite_eq_left ⟨hε, hc⟩

/-! ## B1. The translates of the generator -/

/-- **B1, THE SPACE**: the translate of the generator by a vector of the space is the generator at
the translated centre. -/
theorem bumpGen_strans {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) (s : Fin 3 → ℝ) :
    (bumpGen ε c).strans s = bumpGen ε (c + spaceVec s) := by
  have hc' : ε < (c + spaceVec s) 0 := by
    show ε < c 0 + spaceVec s 0
    rw [spaceVec_time, add_zero]
    exact hc
  rw [bumpGen_of hε c hc, bumpGen_of hε (c + spaceVec s) hc']
  refine PChain.eq_of_f (funext fun _ ↦ ?_)
  ext v
  show radialRaw ε c (v - spaceVec s) = radialRaw ε (c + spaceVec s) v
  unfold radialRaw
  rw [sub_sub, add_comm (spaceVec s) c]

/-- **B1, THE TIME**: the translate of the generator by a time `t ≥ 0` is the generator at the
translated centre. -/
theorem bumpGen_shift {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) {t : ℝ} (ht : 0 ≤ t) :
    (bumpGen ε c).shift t ht = bumpGen ε (c + timeVec t) := by
  have hc' : ε < (c + timeVec t) 0 := by
    show ε < c 0 + timeVec t 0
    rw [timeVec_time]
    linarith
  rw [bumpGen_of hε c hc, bumpGen_of hε (c + timeVec t) hc']
  refine PChain.eq_of_f (funext fun _ ↦ ?_)
  ext v
  show radialRaw ε c (v - timeVec t) = radialRaw ε (c + timeVec t) v
  unfold radialRaw
  rw [sub_sub, add_comm (timeVec t) c]

/-! ## B2. A reflection of `O(4)` that carries a vector to another of the same length -/

/-- The matrix of the reflection in the hyperplane orthogonal to `w`. -/
def houseMat (w : Spacetime4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - 2 / euclidNormSq4 w * (w i * w j)

lemma houseMat_apply (w : Spacetime4) (i j : Fin 4) :
    houseMat w i j = (if i = j then (1 : ℝ) else 0) - 2 / euclidNormSq4 w * (w i * w j) := rfl

lemma houseMat_transpose (w : Spacetime4) : (houseMat w).transpose = houseMat w := by
  ext i j
  rw [Matrix.transpose_apply, houseMat_apply, houseMat_apply]
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

lemma houseMat_mul_self {w : Spacetime4} (hw : euclidNormSq4 w ≠ 0) :
    houseMat w * houseMat w = 1 := by
  have hN := euclidNormSq4_eq w
  rw [hN] at hw
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  simp only [houseMat_apply, hN]
  fin_cases i <;> fin_cases k <;> simp <;> field_simp <;> ring

lemma houseMat_mem {w : Spacetime4} (hw : euclidNormSq4 w ≠ 0) :
    houseMat w ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, houseMat_transpose, houseMat_mul_self hw]

lemma houseMat_mulVec (w v : Spacetime4) (i : Fin 4) :
    Matrix.mulVec (houseMat w) v i =
      v i - 2 / euclidNormSq4 w * (w i * (w 0 * v 0 + w 1 * v 1 + w 2 * v 2 + w 3 * v 3)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, houseMat_apply]
  fin_cases i <;> simp <;> ring

/-- **B2: THE REFLECTION.**  Two vectors of one Euclidean length are carried one to the other by an
element of the orthogonal group. -/
theorem exists_o4_map {a b : Spacetime4} (h : euclidNormSq4 a = euclidNormSq4 b) :
    ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ, o4Equiv4 Q a = b := by
  by_cases hab : a = b
  · exact ⟨1, by rw [hab]; exact o4Equiv4_one b⟩
  · have hw : euclidNormSq4 (a - b) ≠ 0 := fun h0 ↦
      hab (sub_eq_zero.mp ((euclidNormSq4_eq_zero_iff (a - b)).mp h0))
    refine ⟨⟨houseMat (a - b), houseMat_mem hw⟩, ?_⟩
    funext i
    show Matrix.mulVec (houseMat (a - b)) a i = b i
    rw [houseMat_mulVec]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (a - b) 0 * a 0 + (a - b) 1 * a 1 + (a - b) 2 * a 2
        + (a - b) 3 * a 3 := ⟨_, rfl⟩
    have hN : euclidNormSq4 (a - b) = 2 * D := by
      have ha := euclidNormSq4_eq a
      have hb := euclidNormSq4_eq b
      have hd := euclidNormSq4_eq (a - b)
      rw [hD]
      simp only [Pi.sub_apply] at hd ⊢
      linear_combination hd - hb - h + ha
    have hD0 : D ≠ 0 := by
      intro h0
      apply hw
      rw [hN, h0, mul_zero]
    rw [← hD, hN]
    have e : 2 / (2 * D) * ((a - b) i * D) = (a - b) i := by
      field_simp
    rw [e]
    show a i - (a i - b i) = b i
    ring

/-! ## B3. `O(4)` on the centres -/

lemma radialRaw_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (ε : ℝ) (b v : Spacetime4) :
    radialRaw ε b v = radialRaw ε (o4Equiv4 Q b) (o4Equiv4 Q v) := by
  unfold radialRaw
  rw [← map_sub (o4Equiv4 Q), euclidNormSq4_o4Equiv4]

lemma radialRaw_refl_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (ε : ℝ) (a v : Spacetime4) :
    radialRaw ε a (timeReflEquiv4 v) =
      radialRaw ε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a)))
        (timeReflEquiv4 (o4Equiv4 Q v)) := by
  unfold radialRaw
  have h : euclidNormSq4 (timeReflEquiv4 (o4Equiv4 Q v)
      - timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) = euclidNormSq4 (timeReflEquiv4 v - a) := by
    rw [← map_sub timeReflEquiv4, euclidNormSq4_timeRefl, ← map_sub (o4Equiv4 Q),
      euclidNormSq4_o4Equiv4, ← euclidNormSq4_timeRefl (v - timeReflEquiv4 a),
      map_sub timeReflEquiv4, timeRefl_timeRefl]
  rw [h]

/-- **B3, ON THE TEST FUNCTIONS**: the reflected product of the bumps at `a`, `b` is the reflected
product of the bumps at `ΘQΘa`, `Qb`, composed with `Q` at both points. -/
theorem pair_bump_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {ε : ℝ} (hε : 0 < ε)
    (a b : Spacetime4) (ha : ε < a 0) (hb : ε < b 0)
    (ha' : ε < (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) 0) (hb' : ε < (o4Equiv4 Q b) 0) :
    timeOrderedOSPairOffDiag (bumpAdm ε hε a ha).toChain (bumpAdm ε hε b hb).toChain =
      offDiagO4N ((bumpAdm ε hε a ha).r + (bumpAdm ε hε b hb).r) Q
        (timeOrderedOSPairOffDiag
          (bumpAdm ε hε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) ha').toChain
          (bumpAdm ε hε (o4Equiv4 Q b) hb').toChain) := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply (bumpAdm ε hε a ha).toChain
    (bumpAdm ε hε b hb).toChain x).trans ?_
  refine Eq.trans ?_ (timeOrderedOSPairOffDiag_apply
    (bumpAdm ε hε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) ha').toChain
    (bumpAdm ε hε (o4Equiv4 Q b) hb').toChain (fun k ↦ o4Equiv4 Q (x k))).symm
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine (DFunLike.congr_fun (osPairFactors_left (bumpAdm ε hε a ha).toChain
      (bumpAdm ε hε b hb).toChain i) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_left
      (bumpAdm ε hε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) ha').toChain
      (bumpAdm ε hε (o4Equiv4 Q b) hb').toChain i) _).symm
    show reflFn (radialBump ε hε a) _ =
      reflFn (radialBump ε hε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a)))) (o4Equiv4 Q _)
    rw [reflFn_apply, reflFn_apply]
    exact radialRaw_refl_o4 Q ε a _
  · refine (DFunLike.congr_fun (osPairFactors_right (bumpAdm ε hε a ha).toChain
      (bumpAdm ε hε b hb).toChain j) _).trans ?_
    refine Eq.trans ?_ (DFunLike.congr_fun (osPairFactors_right
      (bumpAdm ε hε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) ha').toChain
      (bumpAdm ε hε (o4Equiv4 Q b) hb').toChain j) _).symm
    show radialBump ε hε b _ = radialBump ε hε (o4Equiv4 Q b) (o4Equiv4 Q _)
    exact radialRaw_o4 Q ε b _

/-- The family is invariant under `O(4)` at the order 2. -/
def O4Inv2 (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop :=
  ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
    S 2 (offDiagO4N 2 R F) = S 2 F

/-- The invariance at the order 2 is a part of the invariance under `O(4)` at every order. -/
theorem o4Inv2_of_o4 {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) : O4Inv2 S :=
  fun R F ↦ ho4 2 R F

section Family

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- **B3: `O(4)` ON THE CENTRES.**  For a family invariant under `O(4)` at the order 2, every `Q`
and centres `a`, `b` such that `a`, `b`, `ΘQΘa`, `Qb` are admissible: the value of the family on
the reflected product of the bumps at `a` and `b` is its value on that of the bumps at `ΘQΘa` and
`Qb`. -/
theorem pairVal_bump_o4 (hinv : O4Inv2 S) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {ε : ℝ}
    (hε : 0 < ε) (a b : Spacetime4) (ha : ε < a 0) (hb : ε < b 0)
    (ha' : ε < (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))) 0) (hb' : ε < (o4Equiv4 Q b) 0) :
    pairVal S (bumpGen ε a) (bumpGen ε b) =
      pairVal S (bumpGen ε (timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a))))
        (bumpGen ε (o4Equiv4 Q b)) := by
  rw [bumpGen_of hε a ha, bumpGen_of hε b hb, bumpGen_of hε _ ha', bumpGen_of hε _ hb']
  unfold pairVal
  rw [pair_bump_o4 Q hε a b ha hb ha' hb']
  exact hinv Q _

/-- The value on the reflected product of two bumps whose centres are exchanged by the reflection
of the time and the central symmetry, is the value on the bump of the time axis at their
distance from the origin. -/
theorem pairVal_bump_axis (hinv : O4Inv2 S) {ε : ℝ} (hε : 0 < ε) {a b c₀ : Spacetime4}
    (ha : ε < a 0) (hb : ε < b 0) (hc : ε < c₀ 0) (hab : timeReflEquiv4 a = -b)
    (hc0 : timeReflEquiv4 c₀ = -c₀) (hn : euclidNormSq4 b = euclidNormSq4 c₀) :
    pairVal S (bumpGen ε a) (bumpGen ε b) = pairVal S (bumpGen ε c₀) (bumpGen ε c₀) := by
  obtain ⟨Q, hQ⟩ := exists_o4_map hn
  have h1 : timeReflEquiv4 (o4Equiv4 Q (timeReflEquiv4 a)) = c₀ := by
    rw [hab, map_neg, hQ, map_neg, hc0, neg_neg]
  have h := pairVal_bump_o4 hinv Q hε a b ha hb (by rw [h1]; exact hc) (by rw [hQ]; exact hc)
  rw [h1, hQ] at h
  exact h

theorem kern_bump_axis (hinv : O4Inv2 S) {ε : ℝ} (hε : 0 < ε) {a b c₀ : Spacetime4}
    (ha : ε < a 0) (hb : ε < b 0) (hc : ε < c₀ 0) (hab : timeReflEquiv4 a = -b)
    (hc0 : timeReflEquiv4 c₀ = -c₀) (hn : euclidNormSq4 b = euclidNormSq4 c₀) :
    kern S (bumpGen ε a) (bumpGen ε b) = kern S (bumpGen ε c₀) (bumpGen ε c₀) := by
  have hba : timeReflEquiv4 b = -a := by
    have h := congrArg timeReflEquiv4 hab
    rw [timeRefl_timeRefl, map_neg] at h
    rw [h, neg_neg]
  have hna : euclidNormSq4 a = euclidNormSq4 c₀ := by
    rw [← hn, ← euclidNormSq4_timeRefl a, hab, euclidNormSq4_neg]
  unfold kern
  rw [pairVal_bump_axis hinv hε ha hb hc hab hc0 hn,
    pairVal_bump_axis hinv hε hb ha hc hba hc0 hna]

/-! ## B4. The rotation identity -/

/-- The kernel of the bump of the time axis with a translate of itself is the kernel of the two
bumps placed symmetrically. -/
theorem kern_bump_split (hS : OffDiagOSHyp S) {ε t₁ τ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁)
    (hτ : 0 ≤ τ) (y : Fin 3 → ℝ) :
    kern S (bumpGen ε (ctr t₁ 0)) (bumpGen ε (ctr (t₁ + τ) y)) =
      kern S (bumpGen ε (ctr (t₁ + τ / 2) (-((1 / 2 : ℝ) • y))))
        (bumpGen ε (ctr (t₁ + τ / 2) ((1 / 2 : ℝ) • y))) := by
  have hh : ε < t₁ + τ / 2 := by linarith
  have hτ2 : 0 ≤ τ / 2 := by linarith
  have e1 := kern_strans hS ((1 / 2 : ℝ) • y)
    (bumpGen ε (ctr (t₁ + τ / 2) (-((1 / 2 : ℝ) • y))))
    (bumpGen ε (ctr (t₁ + τ / 2) ((1 / 2 : ℝ) • y)))
  have z1 : -((1 / 2 : ℝ) • y) + (1 / 2 : ℝ) • y = 0 := neg_add_cancel _
  have z2 : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by
    rw [← add_smul]
    norm_num
  rw [bumpGen_strans hε (ctr (t₁ + τ / 2) (-((1 / 2 : ℝ) • y))) hh,
    bumpGen_strans hε (ctr (t₁ + τ / 2) ((1 / 2 : ℝ) • y)) hh, ctr_add_spaceVec,
    ctr_add_spaceVec, z1, z2] at e1
  have e2 := kern_shiftT hS (τ / 2) (bumpGen ε (ctr t₁ 0)) (bumpGen ε (ctr (t₁ + τ / 2) y))
  have z3 : t₁ + τ / 2 + τ / 2 = t₁ + τ := by ring
  rw [shiftT_of_nonneg hτ2, shiftT_of_nonneg hτ2, bumpGen_shift hε (ctr t₁ 0) ht₁ hτ2,
    bumpGen_shift hε (ctr (t₁ + τ / 2) y) hh hτ2, ctr_add_timeVec, ctr_add_timeVec, z3] at e2
  rw [← e2, e1]

/-- **B4, ON THE KERNELS: THE ROTATION IDENTITY.** -/
theorem kern_bump_rot (hS : OffDiagOSHyp S) (hinv : O4Inv2 S) {ε t₁ τ : ℝ} (hε : 0 < ε)
    (ht₁ : ε < t₁) (hτ : 0 ≤ τ) (y : Fin 3 → ℝ) :
    kern S (bumpGen ε (ctr t₁ 0)) (bumpGen ε (ctr (t₁ + τ) y)) =
      kern S (bumpGen ε (ctr t₁ 0))
        (bumpGen ε (ctr (t₁ + (Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁)) 0)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) := ⟨_, rfl⟩
  have hy := spNormSq_nonneg y
  have hr2 : r ^ 2 = (τ + 2 * t₁) ^ 2 + spNormSq y := by
    rw [hr]
    exact Real.sq_sqrt (by positivity)
  have hbase : 0 ≤ τ + 2 * t₁ := by linarith
  have hrge : τ + 2 * t₁ ≤ r := by
    rw [hr, ← Real.sqrt_sq hbase]
    exact Real.sqrt_le_sqrt (by
      rw [Real.sqrt_sq hbase]
      linarith)
  have hτ' : 0 ≤ r - 2 * t₁ := by linarith
  rw [← hr, kern_bump_split hS hε ht₁ hτ y, kern_bump_split hS hε ht₁ hτ' 0]
  have c0 : ctr (t₁ + (r - 2 * t₁) / 2) (-((1 / 2 : ℝ) • (0 : Fin 3 → ℝ))) = ctr (r / 2) 0 := by
    rw [smul_zero, neg_zero]
    congr 1
    ring
  have c0' : ctr (t₁ + (r - 2 * t₁) / 2) ((1 / 2 : ℝ) • (0 : Fin 3 → ℝ)) = ctr (r / 2) 0 := by
    rw [smul_zero]
    congr 1
    ring
  rw [c0, c0']
  refine kern_bump_axis hinv hε (a := ctr (t₁ + τ / 2) (-((1 / 2 : ℝ) • y)))
    (b := ctr (t₁ + τ / 2) ((1 / 2 : ℝ) • y)) (c₀ := ctr (r / 2) 0) ?_ ?_ ?_ ?_ ?_ ?_
  · show ε < t₁ + τ / 2
    linarith
  · show ε < t₁ + τ / 2
    linarith
  · show ε < r / 2
    linarith
  · rw [timeRefl_ctr, neg_ctr]
  · rw [timeRefl_ctr, neg_ctr, neg_zero]
  · rw [euclidNormSq4_ctr, euclidNormSq4_ctr, spNormSq_half, spNormSq_zero]
    linear_combination (-(1 / 4 : ℝ)) * hr2

/-! ## The vectors of the bumps in the Hilbert space of the datum -/

variable (hS : OffDiagOSHyp S)

/-- The vector of the bump at the centre `c`. -/
def bumpVec (ε : ℝ) (c : Spacetime4) : OSHilbert (osDataOfOffDiag hS) :=
  osEmbed (osDataOfOffDiag hS) (Finsupp.single (bumpGen ε c) 1)

lemma inner_bumpVec (ε : ℝ) (c c' : Spacetime4) :
    inner ℝ (bumpVec hS ε c) (bumpVec hS ε c') = kern S (bumpGen ε c) (bumpGen ε c') := by
  unfold bumpVec
  rw [osEmbed_inner]
  show form S (Finsupp.single (bumpGen ε c) 1) (Finsupp.single (bumpGen ε c') 1) = _
  rw [form_single]
  ring

lemma osSemigroup_bumpVec {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    osSemigroup (osDataOfOffDiag hS) τ (bumpVec hS ε c) = bumpVec hS ε (c + timeVec τ) := by
  unfold bumpVec
  rw [osSemigroup_embed _ hτ]
  show osEmbed (osDataOfOffDiag hS) (shiftLin τ (Finsupp.single (bumpGen ε c) 1)) = _
  rw [shiftLin_apply, Finsupp.mapDomain_single, shiftT_of_nonneg hτ, bumpGen_shift hε c hc hτ]

lemma spaceOp_bumpVec {ε : ℝ} (hε : 0 < ε) (c : Spacetime4) (hc : ε < c 0) (s : Fin 3 → ℝ) :
    spaceOp hS s (bumpVec hS ε c) = bumpVec hS ε (c + spaceVec s) := by
  unfold bumpVec
  rw [spaceOp_embed, stransLin_apply, Finsupp.mapDomain_single, bumpGen_strans hε c hc s]

/-- The matrix element of `e^{-τH}` times a translation of the space, in the vector of the bump of
the time axis, is a kernel of two bumps. -/
theorem inner_bump_eq_kern {ε t₁ τ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (hτ : 0 ≤ τ)
    (y : Fin 3 → ℝ) :
    inner ℂ (Cx.ofReal (bumpVec hS ε (ctr t₁ 0)))
        (Cx.map (osSemigroup (osDataOfOffDiag hS) τ)
          (Cx.map (spaceOp hS y) (Cx.ofReal (bumpVec hS ε (ctr t₁ 0))))) =
      ((kern S (bumpGen ε (ctr t₁ 0)) (bumpGen ε (ctr (t₁ + τ) y)) : ℝ) : ℂ) := by
  have z : (0 : Fin 3 → ℝ) + y = y := zero_add y
  rw [Cx.map_ofReal, Cx.map_ofReal, Cx.inner_ofReal, spaceOp_bumpVec hS hε (ctr t₁ 0) ht₁ y,
    ctr_add_spaceVec, z, osSemigroup_bumpVec hS hε (ctr t₁ y) ht₁ hτ, ctr_add_timeVec,
    inner_bumpVec]

/-- **B4: THE ROTATION IDENTITY.**  With `u` the vector of the bump at `t₁e₀` and
`Ψ(τ, y) = ⟪u, A^τ V(y) u⟫` (`τ ≥ 0`, `y ∈ ℝ³`):
`Ψ(τ, y) = Ψ(√((τ + 2t₁)² + ‖y‖²) − 2t₁, 0)`. -/
theorem inner_bump_rot (hinv : O4Inv2 S) {ε t₁ τ : ℝ} (hε : 0 < ε) (ht₁ : ε < t₁) (hτ : 0 ≤ τ)
    (y : Fin 3 → ℝ) :
    inner ℂ (Cx.ofReal (bumpVec hS ε (ctr t₁ 0)))
        (Cx.map (osSemigroup (osDataOfOffDiag hS) τ)
          (Cx.map (spaceOp hS y) (Cx.ofReal (bumpVec hS ε (ctr t₁ 0))))) =
      inner ℂ (Cx.ofReal (bumpVec hS ε (ctr t₁ 0)))
        (Cx.map (osSemigroup (osDataOfOffDiag hS)
            (Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁))
          (Cx.map (spaceOp hS 0) (Cx.ofReal (bumpVec hS ε (ctr t₁ 0))))) := by
  have hy := spNormSq_nonneg y
  have hbase : 0 ≤ τ + 2 * t₁ := by linarith
  have hrge : τ + 2 * t₁ ≤ Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) := by
    rw [← Real.sqrt_sq hbase]
    exact Real.sqrt_le_sqrt (by
      rw [Real.sqrt_sq hbase]
      linarith)
  have hτ' : 0 ≤ Real.sqrt ((τ + 2 * t₁) ^ 2 + spNormSq y) - 2 * t₁ := by linarith
  rw [inner_bump_eq_kern hS hε ht₁ hτ y, inner_bump_eq_kern hS hε ht₁ hτ' 0,
    kern_bump_rot hS hinv hε ht₁ hτ y]

end Family

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.bumpGen_strans
#print axioms Aperanton.OffDiagOSDatum.bumpGen_shift
#print axioms Aperanton.OffDiagOSDatum.exists_o4_map
#print axioms Aperanton.OffDiagOSDatum.pair_bump_o4
#print axioms Aperanton.OffDiagOSDatum.pairVal_bump_o4
#print axioms Aperanton.OffDiagOSDatum.kern_bump_rot
#print axioms Aperanton.OffDiagOSDatum.inner_bump_rot
