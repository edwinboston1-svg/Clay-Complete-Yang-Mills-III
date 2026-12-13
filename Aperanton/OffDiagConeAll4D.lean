/-
  Aperanton/OffDiagConeAll4D.lean -- THE CONE AND THE SHELL FOR EVERY VECTOR OF THE DATUM OF A
  FAMILY WITH THE FOUR PROPERTIES AND THE INVARIANCE UNDER `O(4)`, AND THE TARGET'S TWO SPECTRAL
  STATEMENTS WITH THEIR TRUE SETS FOR EVERY PAIR OF VECTORS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4
  (staked alone, before any line of this file), row C6, on row C4 as section 55 holds it.

  `μ_u = momentumMeasure (offDiag_spaceTimeLaws hS) u`; `u⊥ = perpC u`; `spDot β q = β·q⃗`.

  What is proved.
   `null_of_exp_bound`: with no datum, a finite measure and a function `h` with
       `∫ e^{-λ h} dμ ≤ K` for every `λ > 0` give no mass to `{h < 0}`.
   `mol_null_halfspace`, `mol_perp_null_halfspace`: the half-spaces along the first axis for the
       mollified vectors (row C4).
   `mem_closed_of_mol`: a closed subspace that holds the mollified vectors is the whole space.
   `exists_o3_map`: two vectors of the space of one length are carried one to the other by an
       element of `O(3)`.
   `momentumMeasure_rot`: the measure of a rotated vector is the rotated measure.
   `null_halfspace_all`, `perp_null_halfspace_all`: for every `‖β‖ < 1` and every vector `u`,
       `μ_u{q₀ - β·q⃗ < 0} = 0` and, with the gap `Δ`, `μ_{u⊥}{q₀ - β·q⃗ < √(1 - ‖β‖²) Δ} = 0`.
   C6  `cone_all`: `μ_u` gives no mass to the complement of `ClosedForwardCone4D`, for every `u`.
       `shell_all`: with the gap `Δ`, for every `u` with `⟪Ω, u⟫ = 0`, `μ_u` gives no mass to the
       complement of `PositiveMassShell4D Δ`.
       `spec_perp_all`, `spec_all_all`: the statements of the target's `hFourier_spec_perp` and
       `hFourier_spec_all`, with `PositiveMassShell4D Δ` and `VacuumOrMassShell4D Δ`, for every
       pair of vectors.  `offDiag_fullSpectrum`: all of it as one structure.

  NOT proved here: the form (O5) of section 51.3; rows U0 to U4; anything about a lattice (the
  hypotheses of A3 stay hypotheses).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBoostMoment4D
import Aperanton.OffDiagBumpSector4D
import Aperanton.OffDiagSpaceRot4D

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
open scoped ComplexConjugate

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.SymmetricJet Aperanton.PolarPoint Aperanton.StripMoment
open Aperanton.LorentzForwardTube4D

noncomputable section

/-! ## A. A function with bounded exponential moments is not negative (no datum) -/

/-- **NO MASS WHERE THE FUNCTION IS NEGATIVE.**  A finite measure `μ` and a function `h` with
`∫ e^{-λ h} dμ ≤ K` for every `λ > 0` give no mass to `{h < 0}`. -/
theorem null_of_exp_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {h : Ω → ℝ} {K : ℝ}
    (hb : ∀ lam : ℝ, 0 < lam → Integrable (fun ω ↦ Real.exp (-(lam * h ω))) μ ∧
      ∫ ω, Real.exp (-(lam * h ω)) ∂μ ≤ K) : μ {ω | h ω < 0} = 0 := by
  have hle : ∀ δ : ℝ, 0 < δ → μ {ω | h ω ≤ -δ} = 0 := by
    intro δ hδ
    have hm : μ.real {ω | h ω ≤ -δ} = 0 := by
      refine eq_zero_of_forall_mul_le (K := K / δ) measureReal_nonneg fun lam hlam ↦ ?_
      obtain ⟨hi, hK⟩ := hb lam hlam
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (Eventually.of_forall fun ω ↦ (Real.exp_pos (-(lam * h ω))).le) hi (Real.exp (lam * δ))
      have hsub : {ω | h ω ≤ -δ} ⊆ {ω | Real.exp (lam * δ) ≤ Real.exp (-(lam * h ω))} := by
        intro ω hω
        have hω' : h ω ≤ -δ := hω
        show Real.exp (lam * δ) ≤ Real.exp (-(lam * h ω))
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hω' hlam.le]
      have hmono := measureReal_mono (μ := μ) hsub
      have h1 : lam * δ ≤ Real.exp (lam * δ) := by
        have := Real.add_one_le_exp (lam * δ)
        linarith
      rw [le_div_iff₀ hδ]
      calc lam * μ.real {ω | h ω ≤ -δ} * δ
          = (lam * δ) * μ.real {ω | h ω ≤ -δ} := by ring
        _ ≤ Real.exp (lam * δ) * μ.real {ω | h ω ≤ -δ} :=
            mul_le_mul_of_nonneg_right h1 measureReal_nonneg
        _ ≤ Real.exp (lam * δ) *
              μ.real {ω | Real.exp (lam * δ) ≤ Real.exp (-(lam * h ω))} :=
            mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
        _ ≤ ∫ ω, Real.exp (-(lam * h ω)) ∂μ := hmk
        _ ≤ K := hK
    rw [measureReal_def] at hm
    exact ((ENNReal.toReal_eq_zero_iff _).mp hm).resolve_right (measure_ne_top μ _)
  have hsub : {ω | h ω < 0} ⊆ ⋃ n : ℕ, {ω | h ω ≤ -(1 / ((n : ℝ) + 1))} := by
    intro ω hω
    have hω' : h ω < 0 := hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hω')
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    show h ω ≤ -(1 / ((n : ℝ) + 1))
    linarith
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hle _ (by positivity))

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-! ## B. The half-spaces along the first axis, for the mollified vectors -/

lemma abs_mul_lt_of_abs_lt_one {lam β : ℝ} (hlam : 0 < lam) (hβ : |β| < 1) :
    |lam * β| < lam := by
  rw [abs_mul, abs_of_pos hlam]
  nlinarith [abs_nonneg β]

/-- **THE HALF-SPACES ALONG THE FIRST AXIS, FOR A MOLLIFIED VECTOR** (row C4). -/
theorem mol_null_halfspace (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) {β : ℝ} (hβ : |β| < 1) :
    momentumMeasure (offDiag_spaceTimeLaws hS)
      (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)
      {q : Spacetime4 | q 0 - β * q 1 < 0} = 0 := by
  refine null_of_exp_bound _ (h := fun q : Spacetime4 ↦ q 0 - β * q 1)
    (K := ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2) fun lam hlam ↦ ?_
  have hs := abs_mul_lt_of_abs_lt_one hlam hβ
  obtain ⟨hi, -⟩ := moment_eq hS ho4 x hk hr hs
  have hle := moment_le hS ho4 x hk hr hs
  have e : ∀ q : Spacetime4, Real.exp (-(lam * (q 0 - β * q 1))) =
      Real.exp (-(lam * q 0)) * Real.exp (lam * β * q 1) := by
    intro q
    rw [← Real.exp_add]
    congr 1
    ring
  exact ⟨hi.congr (Eventually.of_forall fun q ↦ (e q).symm),
    (integral_congr_ae (Eventually.of_forall e)).le.trans hle⟩

/-- **THE HALF-SPACES ALONG THE FIRST AXIS WITH THE GAP, FOR THE PART OF A MOLLIFIED VECTOR
ORTHOGONAL TO THE VACUUM** (row C4). -/
theorem mol_perp_null_halfspace (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (x : RotGen) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < x.δ) {β : ℝ} (hβ : |β| < 1)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    momentumMeasure (offDiag_spaceTimeLaws hS)
      (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))
      {q : Spacetime4 | q 0 - β * q 1 - Real.sqrt (1 - β ^ 2) * Δ < 0} = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (1 - β ^ 2) := ⟨_, rfl⟩
  rw [← hc]
  have hβ2 : 0 ≤ 1 - β ^ 2 := by
    obtain ⟨b1, b2⟩ := abs_lt.mp hβ
    nlinarith
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - β ^ 2 := by
    rw [hc]
    exact Real.sq_sqrt hβ2
  refine null_of_exp_bound _ (h := fun q : Spacetime4 ↦ q 0 - β * q 1 - c * Δ)
    (K := ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2) fun lam hlam ↦ ?_
  have hs := abs_mul_lt_of_abs_lt_one hlam hβ
  obtain ⟨hi, hle⟩ := moment_perp_le hS ho4 x hk hr hs hgap
  have hρ : rhoR lam (lam * β) = lam * c := by
    unfold rhoR
    have e : lam ^ 2 - (lam * β) ^ 2 = (lam * c) ^ 2 := by
      rw [mul_pow, mul_pow, hc2]
      ring
    rw [e, Real.sqrt_sq (mul_nonneg hlam.le hc0)]
  rw [hρ] at hle
  have e : ∀ q : Spacetime4, Real.exp (-(lam * (q 0 - β * q 1 - c * Δ))) =
      Real.exp (-(lam * q 0)) * Real.exp (lam * β * q 1) * Real.exp (lam * (c * Δ)) := by
    intro q
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hone : Real.exp (-(Δ * (lam * c))) * Real.exp (lam * (c * Δ)) = 1 := by
    rw [← Real.exp_add]
    have e0 : -(Δ * (lam * c)) + lam * (c * Δ) = 0 := by ring
    rw [e0, Real.exp_zero]
  have hint : ∫ q : Spacetime4, Real.exp (-(lam * (q 0 - β * q 1 - c * Δ)))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
          (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0))) =
      (∫ q : Spacetime4, Real.exp (-(lam * q 0)) * Real.exp (lam * β * q 1)
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
            (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)))) *
        Real.exp (lam * (c * Δ)) := by
    rw [integral_congr_ae (Eventually.of_forall e), integral_mul_const]
  refine ⟨(hi.mul_const _).congr (Eventually.of_forall fun q ↦ (e q).symm), hint.le.trans ?_⟩
  calc (∫ q : Spacetime4, Real.exp (-(lam * q 0)) * Real.exp (lam * β * q 1)
          ∂(momentumMeasure (offDiag_spaceTimeLaws hS)
            (perpC (mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0)))) *
        Real.exp (lam * (c * Δ))
      ≤ (Real.exp (-(Δ * (lam * c))) *
          ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2) *
        Real.exp (lam * (c * Δ)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = (Real.exp (-(Δ * (lam * c))) * Real.exp (lam * (c * Δ))) *
          ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2 := by ring
    _ = ‖mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0‖ ^ 2 := by rw [hone, one_mul]

/-! ## C. From the mollified vectors to every vector -/

/-- **A CLOSED SUBSPACE THAT HOLDS THE MOLLIFIED VECTORS IS THE WHOLE SPACE.** -/
theorem mem_closed_of_mol (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (N : Submodule ℂ (OSHilbertC (osDataOfOffDiag hS)))
    (hN : IsClosed (N : Set (OSHilbertC (osDataOfOffDiag hS))))
    (hmol : ∀ (x : RotGen) (r : ℝ) (k : ℝ → ℝ), IsKer r k → r < x.δ →
      mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0 ∈ N)
    (u : OSHilbertC (osDataOfOffDiag hS)) : u ∈ N := by
  have hSC := datum_sumCurves hS ho4
  have hcurve : ∀ x : RotGen, curveV hS x 0 ∈ N := by
    intro x
    have hcl : curveV hS x 0 ∈ closure (N : Set (OSHilbertC (osDataOfOffDiag hS))) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, k, hr0, hrδ, hk, hle⟩ := exists_ker_approx (hSC.integrable_wc x)
        (continuousAt_cutIcc_zero x.hδ (hSC.cont x)) x.hδ (half_pos hε)
      have hw0 : wc (curveV hS) (fun x : RotGen ↦ x.δ) x 0 = curveV hS x 0 :=
        wc_of_abs_le (v := curveV hS) (δ := fun x : RotGen ↦ x.δ) (x := x)
          (by rw [abs_zero]; exact x.hδ.le)
      rw [hw0] at hle
      refine ⟨mol (wc (curveV hS) (fun x : RotGen ↦ x.δ) x) k 0, hmol x r k hk hrδ, ?_⟩
      rw [dist_comm, dist_eq_norm]
      linarith
    rw [hN.closure_eq] at hcl
    exact hcl
  have hspan : ((Submodule.span ℂ (Set.range fun x : RotGen ↦ curveV hS x 0) :
      Submodule ℂ (OSHilbertC (osDataOfOffDiag hS))) :
        Set (OSHilbertC (osDataOfOffDiag hS))) ⊆ N := by
    intro z hz
    have hle : Submodule.span ℂ (Set.range fun x : RotGen ↦ curveV hS x 0) ≤ N :=
      Submodule.span_le.mpr (by
        rintro _ ⟨x, rfl⟩
        exact hcurve x)
    exact hle hz
  exact hN.closure_subset_iff.mpr hspan (hSC.dense u)

/-! ## D. A reflection of `O(3)` that carries a vector of the space to another of its length -/

lemma spNormSq_eq (w : Fin 3 → ℝ) : spNormSq w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  unfold spNormSq
  rw [Fin.sum_univ_three]

/-- The matrix of the reflection of the space in the plane orthogonal to `w`. -/
def houseMat3 (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - 2 / spNormSq w * (w i * w j)

lemma houseMat3_apply (w : Fin 3 → ℝ) (i j : Fin 3) :
    houseMat3 w i j = (if i = j then (1 : ℝ) else 0) - 2 / spNormSq w * (w i * w j) := rfl

lemma houseMat3_transpose (w : Fin 3 → ℝ) : (houseMat3 w).transpose = houseMat3 w := by
  ext i j
  rw [Matrix.transpose_apply, houseMat3_apply, houseMat3_apply]
  by_cases h : i = j
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

lemma houseMat3_mul_self {w : Fin 3 → ℝ} (hw : spNormSq w ≠ 0) :
    houseMat3 w * houseMat3 w = 1 := by
  have hN := spNormSq_eq w
  rw [hN] at hw
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  simp only [houseMat3_apply, hN]
  fin_cases i <;> fin_cases k <;> simp <;> field_simp <;> ring

lemma houseMat3_mem {w : Fin 3 → ℝ} (hw : spNormSq w ≠ 0) :
    houseMat3 w ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, houseMat3_transpose, houseMat3_mul_self hw]

lemma houseMat3_mulVec (w v : Fin 3 → ℝ) (i : Fin 3) :
    Matrix.mulVec (houseMat3 w) v i =
      v i - 2 / spNormSq w * (w i * (w 0 * v 0 + w 1 * v 1 + w 2 * v 2)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, houseMat3_apply]
  fin_cases i <;> simp <;> ring

lemma eq_of_spNormSq_sub_eq_zero {a b : Fin 3 → ℝ} (h : spNormSq (a - b) = 0) : a = b := by
  funext i
  have hs : ∑ k : Fin 3, (a - b) k ^ 2 = 0 := h
  have hle : (a - b) i ^ 2 ≤ ∑ k : Fin 3, (a - b) k ^ 2 :=
    Finset.single_le_sum (f := fun k : Fin 3 ↦ (a - b) k ^ 2) (fun k _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  rw [hs] at hle
  have h0 : (a - b) i ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  have h1 : a i - b i = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
  exact sub_eq_zero.mp h1

/-- **THE REFLECTION OF THE SPACE.**  Two vectors of the space of one length are carried one to
the other by an element of `O(3)`. -/
theorem exists_o3_map {a b : Fin 3 → ℝ} (h : spNormSq a = spNormSq b) :
    ∃ M : O3, Matrix.mulVec M.1 a = b := by
  by_cases hab : a = b
  · refine ⟨1, ?_⟩
    rw [hab]
    exact Matrix.one_mulVec b
  · have hw : spNormSq (a - b) ≠ 0 := fun h0 ↦ hab (eq_of_spNormSq_sub_eq_zero h0)
    refine ⟨⟨houseMat3 (a - b), houseMat3_mem hw⟩, ?_⟩
    funext i
    show Matrix.mulVec (houseMat3 (a - b)) a i = b i
    rw [houseMat3_mulVec]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (a - b) 0 * a 0 + (a - b) 1 * a 1 + (a - b) 2 * a 2 :=
      ⟨_, rfl⟩
    have hN : spNormSq (a - b) = 2 * D := by
      have ha := spNormSq_eq a
      have hb := spNormSq_eq b
      have hd := spNormSq_eq (a - b)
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

/-! ## E. The measure of a rotated vector is the rotated measure -/

/-- The rotation of the space on a vector of spacetime. -/
def rotV (M : O3) (v : Spacetime4) : Spacetime4 := o4Equiv4 (spaceO4 M) v

lemma rotV_zero (M : O3) (v : Spacetime4) : rotV M v 0 = v 0 := rotVec_zero M v

lemma measurable_rotV (M : O3) : Measurable (rotV M) :=
  (o4Equiv4 (spaceO4 M)).continuous.measurable

lemma rotV_inv (M : O3) (v : Spacetime4) : rotV M (rotV M⁻¹ v) = v := by
  unfold rotV
  rw [← o4Equiv4_mul, ← spaceO4_mul, mul_inv_cancel, spaceO4_one, o4Equiv4_one]

lemma rotV_inv' (M : O3) (v : Spacetime4) : rotV M⁻¹ (rotV M v) = v := spaceO4_inv_mul M v

lemma spacePart_rotV (M : O3) (x : Spacetime4) :
    spacePart (rotV M x) = Matrix.mulVec M.1 (spacePart x) := by
  funext k
  show o4Equiv4 (spaceO4 M) x k.succ = Matrix.mulVec M.1 (spacePart x) k
  rw [rotVec_succ]
  rfl

/-- The Euclidean product of two vectors of spacetime. -/
def dot4 (a b : Spacetime4) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

lemma dot4_eq (a b : Spacetime4) :
    dot4 a b = (euclidNormSq4 (a + b) - euclidNormSq4 a - euclidNormSq4 b) / 2 := by
  rw [euclidNormSq4_eq (a + b), euclidNormSq4_eq a, euclidNormSq4_eq b]
  unfold dot4
  simp only [Pi.add_apply]
  ring

lemma dot4_o4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (a b : Spacetime4) :
    dot4 (o4Equiv4 Q a) (o4Equiv4 Q b) = dot4 a b := by
  rw [dot4_eq, dot4_eq a b, ← map_add, euclidNormSq4_o4Equiv4, euclidNormSq4_o4Equiv4,
    euclidNormSq4_o4Equiv4]

lemma minkowski_eq_dot4 (q x : Spacetime4) :
    minkowskiInner4 q x = 2 * (q 0 * x 0) - dot4 q x := by
  unfold minkowskiInner4 dot4
  ring

/-- A rotation of the space on the momentum is its inverse on the point. -/
lemma minkowski_rotV (M : O3) (q x : Spacetime4) :
    minkowskiInner4 (rotV M q) x = minkowskiInner4 q (rotV M⁻¹ x) := by
  have h : dot4 (rotV M q) x = dot4 q (rotV M⁻¹ x) := by
    have h1 := dot4_o4 (spaceO4 M) q (rotV M⁻¹ x)
    have h2 : o4Equiv4 (spaceO4 M) (rotV M⁻¹ x) = x := rotV_inv M x
    rw [h2] at h1
    exact h1
  rw [minkowski_eq_dot4, minkowski_eq_dot4, rotV_zero, rotV_zero, h]

/-- The product with the three momenta is kept by a rotation of the space. -/
lemma spDot_rot (M : O3) (a : Fin 3 → ℝ) (q : Spacetime4) :
    spDot (Matrix.mulVec M.1 a) (rotV M q) = spDot a q := by
  have h1 := minkowski_spaceVec (rotV M q) (Matrix.mulVec M.1 a)
  have h2 := minkowski_spaceVec q a
  have h3 := minkowski_rotV M q (spaceVec (Matrix.mulVec M.1 a))
  have h4 : rotV M⁻¹ (spaceVec (Matrix.mulVec M.1 a)) = spaceVec a := by
    rw [← rotVec_spaceVec M a]
    exact rotV_inv' M (spaceVec a)
  rw [h4] at h3
  linarith

section Rot

variable (hS : OffDiagOSHyp S)

/-- A rotation of the space carries the translation by `(t, s)` to the translation by
`(t, M s)`. -/
lemma rot_osST (M : O3) (hinv : SpaceRotInv S M⁻¹) (t : ℝ) (s : Fin 3 → ℝ)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    Cx.map (rotOp hS M hinv) (osST (osDataOfOffDiag hS) (spaceOp hS) t s u) =
      osST (osDataOfOffDiag hS) (spaceOp hS) t (Matrix.mulVec M.1 s)
        (Cx.map (rotOp hS M hinv) u) := by
  have h1 := rotOp_commute_realTime hS M hinv t
  have h2 := congrArg Cx.map (rotOp_spaceOp hS M hinv s)
  rw [Cx.map_mul, Cx.map_mul] at h2
  have e1 : Cx.map (rotOp hS M hinv)
      (osRealTime (osDataOfOffDiag hS) t (Cx.map (spaceOp hS s) u)) =
      osRealTime (osDataOfOffDiag hS) t
        (Cx.map (rotOp hS M hinv) (Cx.map (spaceOp hS s) u)) :=
    congrArg (fun T : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) ↦
      T (Cx.map (spaceOp hS s) u)) h1
  have e2 : Cx.map (rotOp hS M hinv) (Cx.map (spaceOp hS s) u) =
      Cx.map (spaceOp hS (Matrix.mulVec M.1 s)) (Cx.map (rotOp hS M hinv) u) :=
    congrArg (fun T : OSHilbertC (osDataOfOffDiag hS) →L[ℂ] OSHilbertC (osDataOfOffDiag hS) ↦
      T u) h2
  rw [osST_apply, osST_apply, e1, e2]

/-- The complexified rotation keeps inner products. -/
lemma inner_rot (M : O3) (hinv : SpaceRotInv S M⁻¹)
    (a b : OSHilbertC (osDataOfOffDiag hS)) :
    inner ℂ (Cx.map (rotOp hS M hinv) a) (Cx.map (rotOp hS M hinv) b) = inner ℂ a b :=
  (LinearMap.norm_map_iff_inner_map_map (Cx.map (rotOp hS M hinv))).mp
    (fun z ↦ Cx_norm_map_of_norm (norm_rotOp hS M hinv) z) a b

lemma rot_vacuumC (M : O3) (hinv : SpaceRotInv S M⁻¹) :
    Cx.map (rotOp hS M hinv) (osVacuumC (osDataOfOffDiag hS)) =
      osVacuumC (osDataOfOffDiag hS) := by
  show Cx.map (rotOp hS M hinv) (Cx.ofReal (osVacuum (osDataOfOffDiag hS))) =
    Cx.ofReal (osVacuum (osDataOfOffDiag hS))
  rw [Cx.map_ofReal, rotOp_vacuum]

/-- The part orthogonal to the vacuum of a rotated vector is the rotated part. -/
lemma perpC_rot (M : O3) (hinv : SpaceRotInv S M⁻¹) (u : OSHilbertC (osDataOfOffDiag hS)) :
    perpC (Cx.map (rotOp hS M hinv) u) = Cx.map (rotOp hS M hinv) (perpC u) := by
  have hin := inner_rot hS M hinv (osVacuumC (osDataOfOffDiag hS)) u
  rw [rot_vacuumC hS M hinv] at hin
  unfold perpC
  rw [hin, map_sub, map_smul, rot_vacuumC hS M hinv]

/-- A rotation followed by the rotation of the inverse is the identity. -/
lemma rot_rot_inv (hrot : ∀ M : O3, SpaceRotInv S M) (M : O3)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    Cx.map (rotOp hS M (hrot M⁻¹)) (Cx.map (rotOp hS M⁻¹ (hrot (M⁻¹)⁻¹)) u) = u := by
  have key : ∀ (N : O3) (hN1 : N = 1) (h : SpaceRotInv S N⁻¹), rotOp hS N h = 1 := by
    intro N hN1 h
    subst hN1
    exact rotOp_one hS h
  have h := rotOp_mul hS M M⁻¹ (hrot M⁻¹) (hrot (M⁻¹)⁻¹) (hrot (M * M⁻¹)⁻¹)
  rw [key (M * M⁻¹) (mul_inv_cancel M) _] at h
  have h2 := congrArg Cx.map h
  rw [Cx.map_one, Cx.map_mul] at h2
  exact (congrArg (fun T : OSHilbertC (osDataOfOffDiag hS) →L[ℂ]
    OSHilbertC (osDataOfOffDiag hS) ↦ T u) h2).symm

/-- **THE MEASURE OF A ROTATED VECTOR IS THE ROTATED MEASURE.** -/
theorem momentumMeasure_rot (M : O3) (hinv : SpaceRotInv S M⁻¹)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.map (rotOp hS M hinv) u) =
      (momentumMeasure (offDiag_spaceTimeLaws hS) u).map (rotV M) := by
  have hfin : IsFiniteMeasure ((momentumMeasure (offDiag_spaceTimeLaws hS) u).map (rotV M)) :=
    Measure.isFiniteMeasure_map _ _
  refine momentumMeasure_unique (offDiag_spaceTimeLaws hS) _ fun x ↦ ?_
  have hc : Continuous fun q : Spacetime4 ↦
      Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) := continuous_mPhase x
  have e : ∀ q : Spacetime4,
      Complex.exp (Complex.I * ((minkowskiInner4 (rotV M q) x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((minkowskiInner4 q (rotV M⁻¹ x) : ℝ) : ℂ)) := fun q ↦ by
    rw [minkowski_rotV]
  have hcov : Cx.map (rotOp hS M hinv)
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (rotV M⁻¹ x) u) =
      stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (Cx.map (rotOp hS M hinv) u) := by
    show Cx.map (rotOp hS M hinv) (osST (osDataOfOffDiag hS) (spaceOp hS)
        (-(rotV M⁻¹ x 0)) (spacePart (rotV M⁻¹ x)) u) =
      osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x)
        (Cx.map (rotOp hS M hinv) u)
    rw [rot_osST, ← spacePart_rotV, rotV_inv, rotV_zero]
  rw [integral_map (measurable_rotV M).aemeasurable hc.aestronglyMeasurable,
    integral_congr_ae (Eventually.of_forall e),
    ← momentumMeasure_spec (offDiag_spaceTimeLaws hS) u (rotV M⁻¹ x), ← hcov]
  exact inner_rot hS M hinv u _

/-- The half-space of the direction `M a`, for a rotated vector, is the half-space of the direction
`a` for the vector. -/
lemma null_rot (M : O3) (hinv : SpaceRotInv S M⁻¹) (a : Fin 3 → ℝ) (c : ℝ)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (Cx.map (rotOp hS M hinv) u)
        {q : Spacetime4 | q 0 - spDot (Matrix.mulVec M.1 a) q < c} =
      momentumMeasure (offDiag_spaceTimeLaws hS) u {q : Spacetime4 | q 0 - spDot a q < c} := by
  have hmeas : MeasurableSet {q : Spacetime4 | q 0 - spDot (Matrix.mulVec M.1 a) q < c} :=
    measurableSet_lt ((measurable_pi_apply 0).sub (continuous_spDot _).measurable)
      measurable_const
  rw [momentumMeasure_rot, Measure.map_apply (measurable_rotV M) hmeas]
  congr 1
  ext q
  show rotV M q 0 - spDot (Matrix.mulVec M.1 a) (rotV M q) < c ↔ q 0 - spDot a q < c
  rw [rotV_zero, spDot_rot]

end Rot

/-! ## F. Every direction, and every vector -/

/-- The half-space along the first axis, for every vector. -/
theorem null_halfspace_e1 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {b : ℝ} (hb : |b| < 1) (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u
      {q : Spacetime4 | q 0 - spDot (sinVec b) q < 0} = 0 := by
  have hset : {q : Spacetime4 | q 0 - spDot (sinVec b) q < 0} =
      {q : Spacetime4 | q 0 - b * q 1 < 0} := by
    ext q
    show q 0 - spDot (sinVec b) q < 0 ↔ q 0 - b * q 1 < 0
    rw [spDot_sinVec]
  rw [hset]
  exact mem_closed_of_mol hS ho4
    (nullSub (offDiag_spaceTimeLaws hS) {q : Spacetime4 | q 0 - b * q 1 < 0})
    (isClosed_nullSub (offDiag_spaceTimeLaws hS) _)
    (fun x r k hk hr ↦ mol_null_halfspace hS ho4 x hk hr hb) u

/-- The half-space along the first axis with the gap, for the part orthogonal to the vacuum of
every vector. -/
theorem perp_null_halfspace_e1 (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {b : ℝ} (hb : |b| < 1) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (perpC u)
      {q : Spacetime4 | q 0 - spDot (sinVec b) q < Real.sqrt (1 - b ^ 2) * Δ} = 0 := by
  have hset : {q : Spacetime4 | q 0 - spDot (sinVec b) q < Real.sqrt (1 - b ^ 2) * Δ} =
      {q : Spacetime4 | q 0 - b * q 1 - Real.sqrt (1 - b ^ 2) * Δ < 0} := by
    ext q
    show q 0 - spDot (sinVec b) q < Real.sqrt (1 - b ^ 2) * Δ ↔
      q 0 - b * q 1 - Real.sqrt (1 - b ^ 2) * Δ < 0
    rw [spDot_sinVec]
    constructor <;> intro h <;> linarith
  rw [hset]
  have hmem := mem_closed_of_mol hS ho4
    ((nullSub (offDiag_spaceTimeLaws hS)
      {q : Spacetime4 | q 0 - b * q 1 - Real.sqrt (1 - b ^ 2) * Δ < 0}).comap
        (perpLin (osDataOfOffDiag hS)))
    ((isClosed_nullSub (offDiag_spaceTimeLaws hS) _).preimage
      (continuous_perpC (osDataOfOffDiag hS)))
    (fun x r k hk hr ↦ mol_perp_null_halfspace hS ho4 x hk hr hb hgap) u
  exact hmem

lemma spNormSq_sinVec (b : ℝ) : spNormSq (sinVec b) = b ^ 2 := by
  rw [spNormSq_eq, sinVec0, sinVec1, sinVec2]
  ring

/-- **EVERY DIRECTION: THE HALF-SPACES, FOR EVERY VECTOR.** -/
theorem null_halfspace_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {β : Fin 3 → ℝ} (hβ : spNormSq β < 1) (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u
      {q : Spacetime4 | q 0 - spDot β q < 0} = 0 := by
  have hrot : ∀ M : O3, SpaceRotInv S M := spaceRotInv_of_o4 ho4
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt (spNormSq β) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    exact Real.sqrt_nonneg _
  have hb2 : b ^ 2 = spNormSq β := by
    rw [hbdef]
    exact Real.sq_sqrt (spNormSq_nonneg β)
  have hb1 : |b| < 1 := by
    rw [abs_of_nonneg hb0]
    nlinarith
  obtain ⟨M, hM⟩ := exists_o3_map (a := sinVec b) (b := β) (by rw [spNormSq_sinVec, hb2])
  have h := null_rot hS M (hrot M⁻¹) (sinVec b) 0
    (Cx.map (rotOp hS M⁻¹ (hrot (M⁻¹)⁻¹)) u)
  rw [rot_rot_inv hS hrot M u, hM] at h
  rw [h]
  exact null_halfspace_e1 hS ho4 hb1 _

/-- **EVERY DIRECTION, WITH THE GAP: THE HALF-SPACES, FOR THE PART ORTHOGONAL TO THE VACUUM OF EVERY
VECTOR.** -/
theorem perp_null_halfspace_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {β : Fin 3 → ℝ} (hβ : spNormSq β < 1) {Δ : ℝ}
    (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (perpC u)
      {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} = 0 := by
  have hrot : ∀ M : O3, SpaceRotInv S M := spaceRotInv_of_o4 ho4
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt (spNormSq β) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    exact Real.sqrt_nonneg _
  have hb2 : b ^ 2 = spNormSq β := by
    rw [hbdef]
    exact Real.sq_sqrt (spNormSq_nonneg β)
  have hb1 : |b| < 1 := by
    rw [abs_of_nonneg hb0]
    nlinarith
  obtain ⟨M, hM⟩ := exists_o3_map (a := sinVec b) (b := β) (by rw [spNormSq_sinVec, hb2])
  have h := null_rot hS M (hrot M⁻¹) (sinVec b) (Real.sqrt (1 - spNormSq β) * Δ)
    (perpC (Cx.map (rotOp hS M⁻¹ (hrot (M⁻¹)⁻¹)) u))
  rw [← perpC_rot hS M (hrot M⁻¹), rot_rot_inv hS hrot M u, hM] at h
  rw [h, ← hb2]
  exact perp_null_halfspace_e1 hS ho4 hb1 hgap _

/-! ## C6. The cone and the shell, for every vector -/

/-- **C6: THE CONE, FOR EVERY VECTOR.**  The measure of every vector of the datum of a family with
the four properties and the invariance under `O(4)` gives no mass to the complement of the closed
forward cone. -/
theorem cone_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u (ClosedForwardCone4D)ᶜ = 0 := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Fin 3 → ℝ)
  have hcount : (s ∩ {β : Fin 3 → ℝ | spNormSq β < 1}).Countable :=
    hsc.mono Set.inter_subset_left
  have hsub : (ClosedForwardCone4D)ᶜ ⊆ ⋃ β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1},
      {q : Spacetime4 | q 0 - spDot β q < 0} := by
    intro q hq
    by_contra hno
    refine hq (mem_closedCone_of_forall fun β₀ hβ₀ ↦ ?_)
    by_contra hlt
    have hq₀ : q 0 - spDot β₀ q < 0 := by linarith [not_le.mp hlt]
    have hopen : IsOpen ({β : Fin 3 → ℝ | spNormSq β < 1} ∩
        {β : Fin 3 → ℝ | q 0 - spDot β q < 0}) :=
      (isOpen_lt continuous_spNormSq continuous_const).inter
        (isOpen_lt (continuous_const.sub (continuous_spDot_left q)) continuous_const)
    obtain ⟨β, hβV, hβs⟩ := hsd.inter_open_nonempty _ hopen ⟨β₀, hβ₀, hq₀⟩
    exact hno (Set.mem_biUnion (⟨hβs, hβV.1⟩ : β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1})
      hβV.2)
  refine measure_mono_null hsub ((measure_biUnion_null_iff hcount).mpr fun β hβ ↦ ?_)
  exact null_halfspace_all hS ho4 hβ.2 u

/-- The shell, for the part orthogonal to the vacuum of every vector. -/
theorem perp_shell_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (u : OSHilbertC (osDataOfOffDiag hS)) :
    momentumMeasure (offDiag_spaceTimeLaws hS) (perpC u) (PositiveMassShell4D Δ)ᶜ = 0 := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (Fin 3 → ℝ)
  have hcount : (s ∩ {β : Fin 3 → ℝ | spNormSq β < 1}).Countable :=
    hsc.mono Set.inter_subset_left
  have hsub : (PositiveMassShell4D Δ)ᶜ ⊆ ⋃ β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1},
      {q : Spacetime4 | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ} := by
    intro q hq
    by_contra hno
    refine hq (mem_shell_of_forall hgap.1 fun β₀ hβ₀ ↦ ?_)
    by_contra hlt
    have hq₀ : q 0 - spDot β₀ q < Real.sqrt (1 - spNormSq β₀) * Δ := not_le.mp hlt
    have hopen : IsOpen ({β : Fin 3 → ℝ | spNormSq β < 1} ∩
        {β : Fin 3 → ℝ | q 0 - spDot β q < Real.sqrt (1 - spNormSq β) * Δ}) :=
      (isOpen_lt continuous_spNormSq continuous_const).inter
        (isOpen_lt (continuous_const.sub (continuous_spDot_left q))
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_spNormSq)).mul
            continuous_const))
    obtain ⟨β, hβV, hβs⟩ := hsd.inter_open_nonempty _ hopen ⟨β₀, hβ₀, hq₀⟩
    exact hno (Set.mem_biUnion (⟨hβs, hβV.1⟩ : β ∈ s ∩ {β : Fin 3 → ℝ | spNormSq β < 1})
      hβV.2)
  refine measure_mono_null hsub ((measure_biUnion_null_iff hcount).mpr fun β hβ ↦ ?_)
  exact perp_null_halfspace_all hS ho4 hβ.2 hgap u

/-- **C6: THE SHELL, FOR EVERY VECTOR ORTHOGONAL TO THE VACUUM.** -/
theorem shell_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (u : OSHilbertC (osDataOfOffDiag hS))
    (hu : inner ℂ (osVacuumC (osDataOfOffDiag hS)) u = 0) :
    momentumMeasure (offDiag_spaceTimeLaws hS) u (PositiveMassShell4D Δ)ᶜ = 0 := by
  have h := perp_shell_all hS ho4 hgap u
  rwa [perpC_of_inner_eq_zero hu] at h

/-! ## The target's two spectral statements, for every pair of vectors -/

/-- **THE STATEMENT OF THE TARGET'S `hFourier_spec_perp`, WITH ITS SET, FOR EVERY PAIR OF
VECTORS.** -/
theorem spec_perp_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ)
    (hψ0 : inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0)
    (hf : ∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) :
    ∫ x : Spacetime4, f x *
      inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
  have hd : ∀ w : OSHilbertC (osDataOfOffDiag hS),
      inner ℂ (osVacuumC (osDataOfOffDiag hS)) w = 0 →
      ∫ x : Spacetime4, f x *
        inner ℂ w (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x w) = 0 := fun w hw0 ↦
    diag_eq_zero_of_null (offDiag_spaceTimeLaws hS) w f (shell_all hS ho4 hgap w hw0) hf
  have hφ0 : inner ℂ (osVacuumC (osDataOfOffDiag hS)) (perpC φ) = 0 := inner_vac_perpC φ
  have hvac : ∀ x : Spacetime4, inner ℂ (osVacuumC (osDataOfOffDiag hS))
      (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
    intro x
    have h := inner_stOp (offDiag_spaceTimeLaws hS) x (osVacuumC (osDataOfOffDiag hS)) ψ
    rw [stOp_vacuum (offDiag_spaceTimeLaws hS) x, hψ0] at h
    exact h
  have hsplit : φ = perpC φ + inner ℂ (osVacuumC (osDataOfOffDiag hS)) φ •
      osVacuumC (osDataOfOffDiag hS) := by
    unfold perpC
    exact (sub_add_cancel _ _).symm
  have hred : ∀ x : Spacetime4,
      f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) =
        f x * inner ℂ (perpC φ) (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [inner_add_left, inner_smul_left, hvac x, mul_zero, add_zero]
  rw [integral_congr_ae (Eventually.of_forall hred)]
  refine pairing_eq_zero_of_diag (offDiag_spaceTimeLaws hS) f (perpC φ) ψ
    (hd _ ?_) (hd _ ?_) (hd _ ?_) (hd _ ?_)
  · rw [inner_add_right, hφ0, hψ0, add_zero]
  · rw [inner_sub_right, hφ0, hψ0, sub_zero]
  · rw [inner_add_right, inner_smul_right, hφ0, hψ0, mul_zero, add_zero]
  · rw [inner_sub_right, inner_smul_right, hφ0, hψ0, mul_zero, sub_zero]

/-- **THE STATEMENT OF THE TARGET'S `hFourier_spec_all`, WITH ITS SET, FOR EVERY PAIR OF
VECTORS.** -/
theorem spec_all_all (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ)
    (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) :
    ∫ x : Spacetime4, f x *
      inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) = 0 := by
  have h1 := spec_perp_all hS ho4 hgap φ (perpC ψ) f (inner_vac_perpC ψ)
    (fun p hp ↦ hf p (Or.inr hp))
  have hf0 : ∫ x : Spacetime4, f x = 0 := by
    have h := hf 0 (Or.inl rfl)
    have e : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
      unfold minkowskiFourier
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      show f x * Complex.exp (Complex.I * ((minkowskiInner4 0 x : ℝ) : ℂ)) = f x
      rw [minkowskiInner4_left_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [← e]
    exact h
  have hsplit : ψ = perpC ψ + inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ •
      osVacuumC (osDataOfOffDiag hS) := by
    unfold perpC
    exact (sub_add_cancel _ _).symm
  have hpt : ∀ x : Spacetime4,
      f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x ψ) =
        f x * inner ℂ φ (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) x (perpC ψ)) +
          f x * (inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ *
            inner ℂ φ (osVacuumC (osDataOfOffDiag hS))) := by
    intro x
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, stOp_vacuum (offDiag_spaceTimeLaws hS) x, inner_add_right,
      inner_smul_right, mul_add]
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (integrable_mul_inner_stOp (offDiag_spaceTimeLaws hS) f φ (perpC ψ))
      ((f.integrable (μ := volume)).mul_const _), h1, integral_mul_const, hf0, zero_mul,
    add_zero]

/-- **THE SPECTRUM OF THE DATUM**: the cone and the shell for every vector, and the two statements
of the target's shape with their true sets for every pair of vectors. -/
structure FullSpectrum (hS : OffDiagOSHyp S) (Δ : ℝ) : Prop where
  cone : ∀ u : OSHilbertC (osDataOfOffDiag hS),
    momentumMeasure (offDiag_spaceTimeLaws hS) u (ClosedForwardCone4D)ᶜ = 0
  shell : ∀ u : OSHilbertC (osDataOfOffDiag hS),
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) u = 0 →
      momentumMeasure (offDiag_spaceTimeLaws hS) u (PositiveMassShell4D Δ)ᶜ = 0
  perp : ∀ (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ),
    inner ℂ (osVacuumC (osDataOfOffDiag hS)) ψ = 0 →
      (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
        ∫ x : Spacetime4, f x * inner ℂ φ
          (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0
  all : ∀ (φ ψ : OSHilbertC (osDataOfOffDiag hS)) (f : SchwartzMap Spacetime4 ℂ),
    (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
      ∫ x : Spacetime4, f x * inner ℂ φ
        (osST (osDataOfOffDiag hS) (spaceOp hS) (-(x 0)) (spacePart x) ψ) = 0

/-- **C6 FOR THE DATUM OF EVERY FAMILY WITH THE FOUR PROPERTIES, THE INVARIANCE UNDER `O(4)` AT
EVERY ORDER AND THE GAP `Δ`.** -/
theorem offDiag_fullSpectrum (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {Δ : ℝ} (hgap : Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ) :
    FullSpectrum hS Δ :=
  ⟨cone_all hS ho4, shell_all hS ho4 hgap,
    fun φ ψ f hψ0 hf ↦ spec_perp_all hS ho4 hgap φ ψ f hψ0 hf,
    fun φ ψ f hf ↦ spec_all_all hS ho4 hgap φ ψ f hf⟩

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.null_of_exp_bound
#print axioms Aperanton.OffDiagBoostCurves.mem_closed_of_mol
#print axioms Aperanton.OffDiagBoostCurves.exists_o3_map
#print axioms Aperanton.OffDiagBoostCurves.momentumMeasure_rot
#print axioms Aperanton.OffDiagBoostCurves.null_halfspace_all
#print axioms Aperanton.OffDiagBoostCurves.cone_all
#print axioms Aperanton.OffDiagBoostCurves.shell_all
#print axioms Aperanton.OffDiagBoostCurves.spec_perp_all
#print axioms Aperanton.OffDiagBoostCurves.spec_all_all
#print axioms Aperanton.OffDiagBoostCurves.offDiag_fullSpectrum
