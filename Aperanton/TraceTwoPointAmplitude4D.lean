/-
  Aperanton/TraceTwoPointAmplitude4D.lean -- THE AMPLITUDE OF THE CONNECTED CORRELATION AT SHORT
  DISTANCE IS `3 · dim 𝔤 / π⁴`: THE TENSOR COUNT OF DIMENSION FOUR IS `24`, AND THE ONE-LOOP
  COEFFICIENT CANCELS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 23
  (staked before this module, commit 813b1b3c4d); predictions Q1 to Q5.

  Q1.  `wickNorm_of_orthogonal`: for a real square matrix `I` with `Iᵀ I = 1` the squared norm of
       its two-by-two minors over all four indices is `2 d² − 2 d`; `wickNorm_four`: `24` at `d = 4`.
  Q2.  `inversion_orthogonal`, `inversion_apply_self`: the inversion `1 − (2/|x|²) x xᵀ` of a vector
       with `|x|² ≠ 0` is orthogonal and sends the vector to its negative.
  Q3.  `runningCouplingSq_hasDerivAt`: `g²(ℓ) = 1/(2 b₀ ℓ)` has the derivative `−2 b₀ (g²)²`;
       `anomalyCoeff_running`: the anomaly coefficient `−b₀ g²/2` at it is `−1/(4ℓ)`.
  Q4.  `trace_amplitude`: `48 · dim 𝔤 · (anomaly coefficient)² = 3 · dim 𝔤 / ℓ²` at every valid
       type, at `b₀ = beta0Coeff h^∨`; `anomalyCoeff_blind`: the same for every `b₀ ≠ 0`;
       `traceAmplitudeNum_table`: `9, 24, 42, 156, 234, 399, 744`.
  Q5.  `gauge_doubling`: `gauge (2r) / gauge r → 2⁸` as `r → 0⁺`, `gauge r = r⁸ log²(1/r)`.

  The technique is classical: Wick contraction of the free curvature, the trace anomaly, one-loop
  running.  The module derives the value on the tree's own types (`lieDim`, `dualCoxeter`,
  `oneLoopBetaNum`, `beta0Coeff`).

  WHAT THIS IS NOT.  A limit.  No lattice correlation is shown to converge here, and statement (1)
  of the open list is not closed by this module.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.AllCompactSimpleLieGroups
import Aperanton.BalabanUVMultiscale

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.TraceAmplitude

open Filter Topology Set
open Aperanton.AllCompactSimpleLieGroups Aperanton.BalabanUVMultiscale

/-! ## Q1. The tensor count -/

section Wick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two-by-two minors of `I`: the tensor of the two-point function of the free curvature. -/
def wickTensor (I : Matrix ι ι ℝ) (μ ν ρ σ : ι) : ℝ := I μ ρ * I ν σ - I μ σ * I ν ρ

/-- The squared norm of the minors over all four indices. -/
def wickNorm (I : Matrix ι ι ℝ) : ℝ := ∑ μ, ∑ ν, ∑ ρ, ∑ σ, wickTensor I μ ν ρ σ ^ 2

lemma sum_mul_sum' {α β : Type*} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ i, ∑ j, f i * g j = (∑ i, f i) * (∑ j, g j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

lemma gram_entry (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) (ρ σ : ι) :
    ∑ μ, I μ ρ * I μ σ = if ρ = σ then 1 else 0 := by
  have h2 := congrFun (congrFun h ρ) σ
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simpa [Matrix.transpose_apply] using h2

lemma sum_sq_entries (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) :
    ∑ μ, ∑ ρ, I μ ρ * I μ ρ = (Fintype.card ι : ℝ) := by
  rw [Finset.sum_comm]
  have e : ∀ ρ : ι, ∑ μ, I μ ρ * I μ ρ = 1 := by
    intro ρ
    rw [gram_entry I h ρ ρ]
    simp
  rw [Finset.sum_congr rfl fun ρ _ ↦ e ρ]
  simp

lemma wick_T1 (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (I μ ρ * I μ ρ) * (I ν σ * I ν σ) =
      (Fintype.card ι : ℝ) * Fintype.card ι := by
  calc ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (I μ ρ * I μ ρ) * (I ν σ * I ν σ)
      = ∑ μ, ∑ ν, (∑ ρ, I μ ρ * I μ ρ) * (∑ σ, I ν σ * I ν σ) :=
        Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
          sum_mul_sum' (fun ρ ↦ I μ ρ * I μ ρ) (fun σ ↦ I ν σ * I ν σ)
    _ = (∑ μ, ∑ ρ, I μ ρ * I μ ρ) * (∑ ν, ∑ σ, I ν σ * I ν σ) :=
        sum_mul_sum' (fun μ ↦ ∑ ρ, I μ ρ * I μ ρ) (fun ν ↦ ∑ σ, I ν σ * I ν σ)
    _ = (Fintype.card ι : ℝ) * Fintype.card ι := by rw [sum_sq_entries I h]

lemma wick_T2 (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (I μ σ * I μ σ) * (I ν ρ * I ν ρ) =
      (Fintype.card ι : ℝ) * Fintype.card ι := by
  calc ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (I μ σ * I μ σ) * (I ν ρ * I ν ρ)
      = ∑ μ, ∑ ν, (∑ σ, I μ σ * I μ σ) * (∑ ρ, I ν ρ * I ν ρ) :=
        Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
          Finset.sum_comm.trans
            (sum_mul_sum' (fun σ ↦ I μ σ * I μ σ) (fun ρ ↦ I ν ρ * I ν ρ))
    _ = (∑ μ, ∑ σ, I μ σ * I μ σ) * (∑ ν, ∑ ρ, I ν ρ * I ν ρ) :=
        sum_mul_sum' (fun μ ↦ ∑ σ, I μ σ * I μ σ) (fun ν ↦ ∑ ρ, I ν ρ * I ν ρ)
    _ = (Fintype.card ι : ℝ) * Fintype.card ι := by rw [sum_sq_entries I h]

omit [DecidableEq ι] in
lemma sum4_reorder (f : ι → ι → ι → ι → ℝ) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, f μ ν ρ σ = ∑ ρ, ∑ σ, ∑ μ, ∑ ν, f μ ν ρ σ := by
  calc ∑ μ, ∑ ν, ∑ ρ, ∑ σ, f μ ν ρ σ
      = ∑ μ, ∑ ρ, ∑ ν, ∑ σ, f μ ν ρ σ := Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
    _ = ∑ ρ, ∑ μ, ∑ ν, ∑ σ, f μ ν ρ σ := Finset.sum_comm
    _ = ∑ ρ, ∑ μ, ∑ σ, ∑ ν, f μ ν ρ σ :=
        Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
    _ = ∑ ρ, ∑ σ, ∑ μ, ∑ ν, f μ ν ρ σ := Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_comm

lemma wick_T3 (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) :
    ∑ μ, ∑ ν, ∑ ρ, ∑ σ, (2 * (I μ ρ * I μ σ)) * (I ν σ * I ν ρ) =
      2 * (Fintype.card ι : ℝ) := by
  rw [sum4_reorder fun μ ν ρ σ ↦ (2 * (I μ ρ * I μ σ)) * (I ν σ * I ν ρ)]
  have inner : ∀ ρ σ : ι, ∑ μ, ∑ ν, (2 * (I μ ρ * I μ σ)) * (I ν σ * I ν ρ) =
      (2 * (if ρ = σ then (1 : ℝ) else 0)) * (if σ = ρ then 1 else 0) := by
    intro ρ σ
    rw [sum_mul_sum' (fun μ ↦ 2 * (I μ ρ * I μ σ)) (fun ν ↦ I ν σ * I ν ρ), ← Finset.mul_sum,
      gram_entry I h ρ σ, gram_entry I h σ ρ]
  have row : ∀ ρ : ι, ∑ σ, ∑ μ, ∑ ν, (2 * (I μ ρ * I μ σ)) * (I ν σ * I ν ρ) = 2 := by
    intro ρ
    rw [Finset.sum_congr rfl fun σ _ ↦ inner ρ σ, Finset.sum_eq_single ρ]
    · norm_num
    · intro σ _ hσ
      simp [hσ]
    · intro hρ
      exact absurd (Finset.mem_univ ρ) hρ
  rw [Finset.sum_congr rfl fun ρ _ ↦ row ρ]
  simp
  ring

/-- **THE TENSOR COUNT.**  The squared norm of the two-by-two minors of an orthogonal matrix of
size `d` is `2 d² − 2 d`. -/
theorem wickNorm_of_orthogonal (I : Matrix ι ι ℝ) (h : I.transpose * I = 1) :
    wickNorm I = 2 * (Fintype.card ι : ℝ) ^ 2 - 2 * Fintype.card ι := by
  have e : ∀ μ ν ρ σ : ι, wickTensor I μ ν ρ σ ^ 2 =
      (I μ ρ * I μ ρ) * (I ν σ * I ν σ) + (I μ σ * I μ σ) * (I ν ρ * I ν ρ)
        - (2 * (I μ ρ * I μ σ)) * (I ν σ * I ν ρ) := by
    intro μ ν ρ σ
    unfold wickTensor
    ring
  unfold wickNorm
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [wick_T1 I h, wick_T2 I h, wick_T3 I h]
  ring

/-- **IN DIMENSION FOUR THE COUNT IS `24`.** -/
theorem wickNorm_four (I : Matrix (Fin 4) (Fin 4) ℝ) (h : I.transpose * I = 1) :
    wickNorm I = 24 := by
  rw [wickNorm_of_orthogonal I h, Fintype.card_fin]
  norm_num

/-! ## Q2. The inversion -/

/-- The squared length of a vector. -/
def normSq (x : ι → ℝ) : ℝ := ∑ i, x i * x i

/-- The inversion `1 − (2/|x|²) x xᵀ`. -/
noncomputable def inversion (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (if i = j then 1 else 0) - 2 / normSq x * (x i * x j)

/-- **THE INVERSION IS ORTHOGONAL.** -/
theorem inversion_orthogonal (x : ι → ℝ) (hx : normSq x ≠ 0) :
    (inversion x).transpose * inversion x = 1 := by
  ext ρ σ
  rw [Matrix.mul_apply, Matrix.one_apply]
  have key : ∀ μ : ι, (inversion x).transpose ρ μ * inversion x μ σ =
      (if μ = ρ then (if μ = σ then (1 : ℝ) else 0) else 0)
        - (if μ = ρ then 2 / normSq x * (x μ * x σ) else 0)
        - (if μ = σ then 2 / normSq x * (x μ * x ρ) else 0)
        + (2 / normSq x) ^ 2 * (x ρ * x σ) * (x μ * x μ) := by
    intro μ
    simp only [Matrix.transpose_apply, inversion]
    split_ifs <;> ring
  have s1 : ∑ μ, (if μ = ρ then (if μ = σ then (1 : ℝ) else 0) else 0) =
      if ρ = σ then 1 else 0 := by simp
  have s2 : ∑ μ, (if μ = ρ then 2 / normSq x * (x μ * x σ) else 0) =
      2 / normSq x * (x ρ * x σ) := by simp
  have s3 : ∑ μ, (if μ = σ then 2 / normSq x * (x μ * x ρ) else 0) =
      2 / normSq x * (x σ * x ρ) := by simp
  have s4 : ∑ μ, (2 / normSq x) ^ 2 * (x ρ * x σ) * (x μ * x μ) =
      (2 / normSq x) ^ 2 * (x ρ * x σ) * normSq x := by
    rw [← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun μ _ ↦ key μ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, s1, s2, s3, s4]
  field_simp
  ring

/-- **THE COUNT DOES NOT SEE THE DIRECTION**: the tensor count of the inversion of every vector
with `|x|² ≠ 0` is `2 d² − 2 d`.  The leading coefficient of the two-point function of the free
curvature is the same in every direction of the separation. -/
theorem wickNorm_inversion (x : ι → ℝ) (hx : normSq x ≠ 0) :
    wickNorm (inversion x) = 2 * (Fintype.card ι : ℝ) ^ 2 - 2 * Fintype.card ι :=
  wickNorm_of_orthogonal (inversion x) (inversion_orthogonal x hx)

/-- **THE INVERSION SENDS THE VECTOR TO ITS NEGATIVE.** -/
theorem inversion_apply_self (x : ι → ℝ) (hx : normSq x ≠ 0) (i : ι) :
    ∑ j, inversion x i j * x j = -x i := by
  have key : ∀ j : ι, inversion x i j * x j =
      (if i = j then x j else 0) - 2 / normSq x * x i * (x j * x j) := by
    intro j
    simp only [inversion]
    split_ifs <;> ring
  have s1 : ∑ j, (if i = j then x j else 0) = x i := by simp
  have s2 : ∑ j, 2 / normSq x * x i * (x j * x j) = 2 / normSq x * x i * normSq x := by
    rw [← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_sub_distrib, s1, s2]
  field_simp
  ring

end Wick

/-! ## Q3. One-loop running and the anomaly coefficient -/

/-- One-loop running: `g²(ℓ) = 1/(2 b₀ ℓ)`, `ℓ` the logarithm of the scale. -/
noncomputable def runningCouplingSq (b₀ ℓ : ℝ) : ℝ := 1 / (2 * b₀ * ℓ)

/-- The coefficient `β(g)/(2g)` of the trace anomaly at `β(g) = −b₀ g³`, as a function of `g²`. -/
noncomputable def anomalyCoeff (b₀ gsq : ℝ) : ℝ := -(b₀ * gsq) / 2

/-- **ONE-LOOP RUNNING SOLVES ITS EQUATION**: `d(g²)/dℓ = −2 b₀ (g²)²`. -/
theorem runningCouplingSq_hasDerivAt {b₀ ℓ : ℝ} (hb : b₀ ≠ 0) (hℓ : ℓ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ runningCouplingSq b₀ t) (-2 * b₀ * runningCouplingSq b₀ ℓ ^ 2) ℓ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * b₀ * t) (2 * b₀) ℓ := by
    simpa using (hasDerivAt_id ℓ).const_mul (2 * b₀)
  have hne : 2 * b₀ * ℓ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hℓ
  have h2 := h1.inv hne
  have e1 : (fun t : ℝ ↦ runningCouplingSq b₀ t) = fun t : ℝ ↦ (2 * b₀ * t)⁻¹ := by
    funext t
    unfold runningCouplingSq
    rw [one_div]
  have e2 : -2 * b₀ * runningCouplingSq b₀ ℓ ^ 2 = -(2 * b₀) / (2 * b₀ * ℓ) ^ 2 := by
    unfold runningCouplingSq
    field_simp
  rw [e1, e2]
  exact h2

/-- **THE ONE-LOOP COEFFICIENT CANCELS**: the anomaly coefficient at one-loop running is
`−1/(4ℓ)`. -/
theorem anomalyCoeff_running {b₀ ℓ : ℝ} (hb : b₀ ≠ 0) (hℓ : ℓ ≠ 0) :
    anomalyCoeff b₀ (runningCouplingSq b₀ ℓ) = -1 / (4 * ℓ) := by
  unfold anomalyCoeff runningCouplingSq
  field_simp
  ring

/-- The anomaly coefficient at one-loop running does not see the one-loop coefficient. -/
theorem anomalyCoeff_blind {b₀ b₀' ℓ : ℝ} (hb : b₀ ≠ 0) (hb' : b₀' ≠ 0) (hℓ : ℓ ≠ 0) :
    anomalyCoeff b₀ (runningCouplingSq b₀ ℓ) = anomalyCoeff b₀' (runningCouplingSq b₀' ℓ) := by
  rw [anomalyCoeff_running hb hℓ, anomalyCoeff_running hb' hℓ]

/-! ## Q4. The amplitude on the simple types -/

/-- The coefficient of the connected two-point function of the square of the free curvature:
two contractions, the tensor count `24`, one copy per colour. -/
noncomputable def freeCurvatureSqCoeff (R : CompactSimpleRootType) : ℝ := 48 * (R.lieDim : ℝ)

/-- The numerator `3 · dim 𝔤` of the amplitude `3 · dim 𝔤 / π⁴`. -/
def traceAmplitudeNum (R : CompactSimpleRootType) : ℕ := 3 * R.lieDim

/-- The one-loop coefficient of the type, `11 h^∨ / (48 π²)`. -/
noncomputable def betaZero (R : CompactSimpleRootType) : ℝ := beta0Coeff R.dualCoxeter

theorem betaZero_eq (R : CompactSimpleRootType) :
    betaZero R = (R.oneLoopBetaNum : ℝ) / (48 * Real.pi ^ 2) := by
  unfold betaZero beta0Coeff CompactSimpleRootType.oneLoopBetaNum
  push_cast
  ring

theorem dualCoxeter_pos (R : CompactSimpleRootType) (hR : R.isValid) : 0 < R.dualCoxeter := by
  cases R with
  | typeA r =>
    change 0 < r + 1
    omega
  | typeB r =>
    change 2 ≤ r at hR
    change 0 < 2 * r - 1
    omega
  | typeC r =>
    change 0 < r + 1
    omega
  | typeD r =>
    change 4 ≤ r at hR
    change 0 < 2 * r - 2
    omega
  | typeG2 => decide
  | typeF4 => decide
  | typeE6 => decide
  | typeE7 => decide
  | typeE8 => decide

theorem betaZero_pos (R : CompactSimpleRootType) (hR : R.isValid) : 0 < betaZero R := by
  have h : (0 : ℝ) < (R.dualCoxeter : ℝ) := by exact_mod_cast dualCoxeter_pos R hR
  unfold betaZero beta0Coeff
  exact div_pos (mul_pos (by norm_num) h) (by positivity)

/-- The free coefficient is two contractions of the tensor count of dimension four. -/
theorem freeCurvatureSqCoeff_eq_wick (R : CompactSimpleRootType)
    (I : Matrix (Fin 4) (Fin 4) ℝ) (h : I.transpose * I = 1) :
    freeCurvatureSqCoeff R = 2 * wickNorm I * (R.lieDim : ℝ) := by
  rw [wickNorm_four I h]
  unfold freeCurvatureSqCoeff
  ring

/-- **THE AMPLITUDE.**  At every valid type, at its own one-loop coefficient: the free coefficient
times the square of the anomaly coefficient is `3 · dim 𝔤 / ℓ²`. -/
theorem trace_amplitude (R : CompactSimpleRootType) (hR : R.isValid) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    freeCurvatureSqCoeff R *
        anomalyCoeff (betaZero R) (runningCouplingSq (betaZero R) ℓ) ^ 2 =
      (traceAmplitudeNum R : ℝ) / ℓ ^ 2 := by
  rw [anomalyCoeff_running (betaZero_pos R hR).ne' hℓ]
  unfold freeCurvatureSqCoeff traceAmplitudeNum
  push_cast
  field_simp
  ring

/-- The numbers `3 · dim 𝔤` at `A₁, A₂, G₂, F₄, E₆, E₇, E₈`. -/
theorem traceAmplitudeNum_table :
    traceAmplitudeNum (.typeA 1) = 9 ∧ traceAmplitudeNum (.typeA 2) = 24 ∧
      traceAmplitudeNum .typeG2 = 42 ∧ traceAmplitudeNum .typeF4 = 156 ∧
      traceAmplitudeNum .typeE6 = 234 ∧ traceAmplitudeNum .typeE7 = 399 ∧
      traceAmplitudeNum .typeE8 = 744 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The values against each other -/

/-- **THE TWO-LOOP EXPONENT IS `51/121` AT EVERY VALID TYPE**: `b₁ / (2 b₀²)` on the tree's own
two coefficients.  It sees neither the group nor `π`. -/
theorem twoLoop_exponent (R : CompactSimpleRootType) (hR : R.isValid) :
    beta1Coeff R.dualCoxeter / (2 * betaZero R ^ 2) = 51 / 121 := by
  have h : (0 : ℝ) < (R.dualCoxeter : ℝ) := by exact_mod_cast dualCoxeter_pos R hR
  have hne : (R.dualCoxeter : ℝ) ≠ 0 := h.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold betaZero beta1Coeff beta0Coeff
  field_simp
  ring

/-- The slope of the coupling against the logarithm of the scale, in the normalisation of the
tree's doubling step `8 · beta0Coeff · log 2`. -/
noncomputable def runningSlope (R : CompactSimpleRootType) : ℝ := 8 * betaZero R

/-- **IN THE UNITS OF THE COUPLING THE AMPLITUDE SEES THE ONE-LOOP INTEGER SQUARED**: the
amplitude times the square of the slope is `(11 h^∨)² · dim 𝔤 / (12 π⁸)`. -/
theorem amplitude_mul_slope_sq (R : CompactSimpleRootType) :
    (traceAmplitudeNum R : ℝ) / Real.pi ^ 4 * runningSlope R ^ 2 =
      (R.oneLoopBetaNum : ℝ) ^ 2 * (R.lieDim : ℝ) / (12 * Real.pi ^ 8) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  unfold runningSlope traceAmplitudeNum
  rw [betaZero_eq]
  push_cast
  field_simp
  ring

/-- At `SU(2)` that number is a perfect square: `(11/π⁴)²`. -/
theorem amplitude_mul_slope_sq_su2 :
    (traceAmplitudeNum (.typeA 1) : ℝ) / Real.pi ^ 4 * runningSlope (.typeA 1) ^ 2 =
      (11 / Real.pi ^ 4) ^ 2 := by
  have h1 : (CompactSimpleRootType.typeA 1).oneLoopBetaNum = 22 := rfl
  have h2 : (CompactSimpleRootType.typeA 1).lieDim = 3 := rfl
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [amplitude_mul_slope_sq, h1, h2]
  push_cast
  field_simp
  ring

/-- The tensor count as a count of planes: `2 d (d − 1) = 4 · C(d, 2)`. -/
theorem minor_count_eq (d : ℕ) : 2 * d * (d - 1) = 4 * d.choose 2 := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self d
  have e : 2 * d * (d - 1) = 2 * (d * (d - 1)) := by ring
  rw [e, hk]
  omega

/-- **THE TENSOR COUNT IS THE FACE COUNT OF THE CELL EXACTLY IN DIMENSION FOUR.**  The cell of
dimension `d` has `C(d, 2) · 2^(d − 2)` two-dimensional faces; the tensor count is `4 · C(d, 2)`. -/
theorem minor_count_eq_face_count_iff {d : ℕ} (hd : 2 ≤ d) :
    2 * d * (d - 1) = d.choose 2 * 2 ^ (d - 2) ↔ d = 4 := by
  rw [minor_count_eq]
  have hpos : 0 < d.choose 2 := Nat.choose_pos hd
  constructor
  · intro h
    have h1 : d.choose 2 * 4 = d.choose 2 * 2 ^ (d - 2) := by
      rw [← h]
      ring
    have h2 : 4 = 2 ^ (d - 2) := Nat.eq_of_mul_eq_mul_left hpos h1
    have h3 : (2 : ℕ) ^ (d - 2) = 2 ^ 2 := h2.symm.trans (by norm_num)
    have h4 : d - 2 = 2 := Nat.pow_right_injective (le_refl 2) h3
    omega
  · rintro rfl
    decide

/-! ## Q5. The gauge at a doubled distance -/

/-- The gauge of the short-distance law: `r⁸ log²(1/r)`. -/
noncomputable def gauge (r : ℝ) : ℝ := r ^ 8 * Real.log (1 / r) ^ 2

/-- **AT A DOUBLED DISTANCE THE GAUGE GAINS `2⁸`.** -/
theorem gauge_doubling :
    Tendsto (fun r : ℝ ↦ gauge (2 * r) / gauge r) (𝓝[>] 0) (𝓝 256) := by
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (𝓝[>] 0) atTop := by
    have e : (fun r : ℝ ↦ Real.log (1 / r)) = fun r : ℝ ↦ Real.log r⁻¹ := by
      funext r
      rw [one_div]
    rw [e]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun r : ℝ ↦ Real.log 2 / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun r : ℝ ↦ 256 * (1 - Real.log 2 / Real.log (1 / r)) ^ 2) (𝓝[>] 0)
      (𝓝 (256 * (1 - 0) ^ 2)) := ((tendsto_const_nhds.sub h1).pow 2).const_mul 256
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      256 * (1 - Real.log 2 / Real.log (1 / r)) ^ 2 = gauge (2 * r) / gauge r := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with r hr0 hr1
    have hrpos : 0 < r := hr0
    have hrlt : r < 1 / 2 := hr1
    have hone : 1 < 1 / r := by
      rw [lt_div_iff₀ hrpos]
      linarith
    have hL : 0 < Real.log (1 / r) := Real.log_pos hone
    have e1 : Real.log (1 / (2 * r)) = Real.log (1 / r) - Real.log 2 := by
      have e0 : 1 / (2 * r) = 1 / r / 2 := by
        field_simp
      rw [e0, Real.log_div (by positivity) (by norm_num)]
    unfold gauge
    rw [e1]
    have hr0' : r ≠ 0 := hrpos.ne'
    have hL' : Real.log (1 / r) ≠ 0 := hL.ne'
    field_simp
    ring
  have h3 := h2.congr' hev
  have e256 : (256 : ℝ) * (1 - 0) ^ 2 = 256 := by norm_num
  rw [e256] at h3
  exact h3

/-! ## The deficit of the doubling ratio is the running coupling -/

lemma tendsto_log_one_div :
    Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (𝓝[>] 0) atTop := by
  have e : (fun r : ℝ ↦ Real.log (1 / r)) = fun r : ℝ ↦ Real.log r⁻¹ := by
    funext r
    rw [one_div]
  rw [e]
  exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- The doubling ratio of the gauge in closed form, below one half. -/
lemma gauge_ratio_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    gauge (2 * r) / gauge r = 256 * (1 - Real.log 2 / Real.log (1 / r)) ^ 2 := by
  have hone : 1 < 1 / r := by
    rw [lt_div_iff₀ hr0]
    linarith
  have hL : 0 < Real.log (1 / r) := Real.log_pos hone
  have e1 : Real.log (1 / (2 * r)) = Real.log (1 / r) - Real.log 2 := by
    have e0 : 1 / (2 * r) = 1 / r / 2 := by
      field_simp
    rw [e0, Real.log_div (by positivity) (by norm_num)]
  unfold gauge
  rw [e1]
  have hr0' : r ≠ 0 := hr0.ne'
  have hL' : Real.log (1 / r) ≠ 0 := hL.ne'
  field_simp
  ring

/-- **THE DOUBLING RATIO STAYS BELOW `2⁸`**: the logarithm of the gauge is seen at every scale. -/
theorem gauge_doubling_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    gauge (2 * r) / gauge r < 256 := by
  rw [gauge_ratio_eq hr0 hr1]
  have h2 : (2 : ℝ) < 1 / r := by
    rw [lt_div_iff₀ hr0]
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log 2 < Real.log (1 / r) := Real.log_lt_log (by norm_num) h2
  have hLpos : 0 < Real.log (1 / r) := lt_trans hl2 hL
  have ht0 : 0 < Real.log 2 / Real.log (1 / r) := div_pos hl2 hLpos
  have ht1 : Real.log 2 / Real.log (1 / r) < 1 := (div_lt_one hLpos).mpr hL
  nlinarith [mul_pos ht0 (show (0 : ℝ) < 2 - Real.log 2 / Real.log (1 / r) by linarith)]

/-- **THE DEFICIT TIMES THE LOGARITHM TENDS TO `2⁹ ln 2`**: `2⁸` minus the doubling ratio is, to
leading order, `2⁹ ln 2` over the logarithm of the scale, which is the running coupling up to the
one-loop slope. -/
theorem gauge_doubling_deficit :
    Tendsto (fun r : ℝ ↦ (256 - gauge (2 * r) / gauge r) * Real.log (1 / r)) (𝓝[>] 0)
      (𝓝 (512 * Real.log 2)) := by
  have h1 : Tendsto (fun r : ℝ ↦ Real.log 2 / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_one_div
  have h2 : Tendsto
      (fun r : ℝ ↦ 512 * Real.log 2 - 256 * Real.log 2 * (Real.log 2 / Real.log (1 / r)))
      (𝓝[>] 0) (𝓝 (512 * Real.log 2 - 256 * Real.log 2 * 0)) :=
    tendsto_const_nhds.sub (h1.const_mul (256 * Real.log 2))
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      512 * Real.log 2 - 256 * Real.log 2 * (Real.log 2 / Real.log (1 / r)) =
        (256 - gauge (2 * r) / gauge r) * Real.log (1 / r) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with r hr0 hr1
    have hrpos : 0 < r := hr0
    have hrlt : r < 1 / 2 := hr1
    rw [gauge_ratio_eq hrpos hrlt]
    have hone : 1 < 1 / r := by
      rw [lt_div_iff₀ hrpos]
      linarith
    have hL' : Real.log (1 / r) ≠ 0 := (Real.log_pos hone).ne'
    field_simp
    ring
  have h3 := h2.congr' hev
  have e : 512 * Real.log 2 - 256 * Real.log 2 * 0 = 512 * Real.log 2 := by ring
  rw [e] at h3
  exact h3

end Aperanton.TraceAmplitude

#print axioms Aperanton.TraceAmplitude.wickNorm_of_orthogonal
#print axioms Aperanton.TraceAmplitude.wickNorm_four
#print axioms Aperanton.TraceAmplitude.inversion_orthogonal
#print axioms Aperanton.TraceAmplitude.inversion_apply_self
#print axioms Aperanton.TraceAmplitude.runningCouplingSq_hasDerivAt
#print axioms Aperanton.TraceAmplitude.anomalyCoeff_running
#print axioms Aperanton.TraceAmplitude.anomalyCoeff_blind
#print axioms Aperanton.TraceAmplitude.trace_amplitude
#print axioms Aperanton.TraceAmplitude.traceAmplitudeNum_table
#print axioms Aperanton.TraceAmplitude.gauge_doubling
#print axioms Aperanton.TraceAmplitude.twoLoop_exponent
#print axioms Aperanton.TraceAmplitude.amplitude_mul_slope_sq
#print axioms Aperanton.TraceAmplitude.amplitude_mul_slope_sq_su2
#print axioms Aperanton.TraceAmplitude.minor_count_eq
#print axioms Aperanton.TraceAmplitude.minor_count_eq_face_count_iff
#print axioms Aperanton.TraceAmplitude.wickNorm_inversion
#print axioms Aperanton.TraceAmplitude.gauge_doubling_lt
#print axioms Aperanton.TraceAmplitude.gauge_doubling_deficit
