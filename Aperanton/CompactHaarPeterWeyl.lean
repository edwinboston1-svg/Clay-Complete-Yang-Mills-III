/-
  Aperanton/CompactHaarPeterWeyl.lean — ΑΝΑΣΥΣΤΑΣΙΣ (`anasystasis` / `ansy_`), Pillar II:
    Zero-Sorry Lean 4 Mechanization of Normalized Haar Measure on Compact Topological Groups,
    Compact Unimodularity (Left, Right, Inversion, and Conjugation Invariance),
    Continuous Unitary Schur Matrix-Coefficient and Character Orthogonality,
    Pointwise Limit Closure of Positive-Definite Kernels, Continuous Compact-Group
    Exponential Wilson Link Kernel Positive-Definiteness (Discharging `Schur.lean` Line 11),
    and Explicit `SU(2) ≅ S³` Weyl Character Orthonormality.

  Serves: `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`,
          `STDLIB/scripts/anasystasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.Unitary

/-!
# Compact-Group Haar Measure, Unitary Schur Orthogonality, and Wilson Positivity

Mechanizes Pillar II of `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Matrix intervalIntegral ComplexConjugate
open scoped ENNReal

namespace Aperanton

noncomputable section

/-! ## Section 1. Normalized Haar Measure & Unimodularity on Compact Topological Groups -/

section CompactHaar

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The canonical normalized probability Haar measure on a compact topological group `G`,
    scaled so that the positive compact `⊤ = Set.univ` has measure `1`. -/
def probHaar : Measure G :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

@[simp]
theorem probHaar_univ : probHaar G Set.univ = 1 := by
  change Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
    ((⊤ : TopologicalSpace.PositiveCompacts G) : Set G) = 1
  exact Measure.haarMeasure_self

instance instIsHaarMeasureProbHaar : Measure.IsHaarMeasure (probHaar G) := by
  unfold probHaar
  infer_instance

instance instIsMulLeftInvariantProbHaar : Measure.IsMulLeftInvariant (probHaar G) := by
  unfold probHaar
  infer_instance

instance instIsProbabilityMeasureProbHaar : IsProbabilityMeasure (probHaar G) :=
  ⟨probHaar_univ G⟩

/-- Any left-invariant probability measure on a compact topological group equals `probHaar G`. -/
theorem eq_probHaar_of_isMulLeftInvariant_prob (μ : Measure G)
    [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ] :
    μ = probHaar G := by
  have hsmul : μ = Measure.haarScalarFactor μ (probHaar G) • probHaar G :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μ (probHaar G)
  have huniv : μ Set.univ = (Measure.haarScalarFactor μ (probHaar G) • probHaar G) Set.univ :=
    congrArg (fun ν : Measure G ↦ ν Set.univ) hsmul
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
  have hc1 : Measure.haarScalarFactor μ (probHaar G) = 1 :=
    ENNReal.coe_eq_one.mp huniv.symm
  rw [hsmul, hc1, one_smul]

/-- Left-multiplication invariance of `probHaar G`. -/
theorem probHaar_mul_left (a : G) :
    Measure.map (fun g : G ↦ a * g) (probHaar G) = probHaar G :=
  map_mul_left_eq_self (probHaar G) a

/-- **Compact Unimodularity (`probHaar_mul_right`):**
    Every compact topological group is unimodular: `probHaar G` is right-translation invariant. -/
theorem probHaar_mul_right (h : G) :
    Measure.map (fun g : G ↦ g * h) (probHaar G) = probHaar G := by
  set μR : Measure G := Measure.map (fun g : G ↦ g * h) (probHaar G)
  have hmR : Measurable (fun g : G ↦ g * h) := measurable_mul_const h
  have hprobR : IsProbabilityMeasure μR :=
    ⟨by rw [Measure.map_apply hmR MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleftR : Measure.IsMulLeftInvariant μR := ⟨fun a ↦ by
    dsimp only [μR]
    rw [Measure.map_map (measurable_const_mul a) hmR]
    have hcomm : (fun x : G ↦ a * x) ∘ (fun g : G ↦ g * h) =
        (fun x : G ↦ x * h) ∘ (fun g : G ↦ a * g) := by
      ext g
      simp [mul_assoc]
    rw [hcomm, ← Measure.map_map hmR (measurable_const_mul a), probHaar_mul_left G a]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob G _ _ _ _ _ _ μR hleftR hprobR

instance instIsMulRightInvariantProbHaar : Measure.IsMulRightInvariant (probHaar G) where
  map_mul_right_eq_self := probHaar_mul_right G

/-- **Inversion Invariance (`probHaar_inv`):**
    `probHaar G` is invariant under group inversion `g ↦ g⁻¹`. -/
theorem probHaar_inv :
    Measure.map Inv.inv (probHaar G) = probHaar G := by
  set μI : Measure G := Measure.map Inv.inv (probHaar G)
  have hmI : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  have hprobI : IsProbabilityMeasure μI :=
    ⟨by rw [Measure.map_apply hmI MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleftI : Measure.IsMulLeftInvariant μI := ⟨fun a ↦ by
    dsimp only [μI]
    rw [Measure.map_map (measurable_const_mul a) hmI]
    have hcomm : (fun x : G ↦ a * x) ∘ (Inv.inv : G → G) =
        (Inv.inv : G → G) ∘ (fun g : G ↦ g * a⁻¹) := by
      ext g
      simp [_root_.mul_inv_rev]
    rw [hcomm, ← Measure.map_map hmI (measurable_mul_const a⁻¹), probHaar_mul_right G a⁻¹]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob G _ _ _ _ _ _ μI hleftI hprobI

instance instIsInvInvariantProbHaar : Measure.IsInvInvariant (probHaar G) where
  inv_eq_self := probHaar_inv G

/-- **Conjugation Invariance (`probHaar_conj`):**
    `probHaar G` is invariant under inner automorphisms `g ↦ h * g * h⁻¹`. -/
theorem probHaar_conj (h : G) :
    Measure.map (fun g : G ↦ h * g * h⁻¹) (probHaar G) = probHaar G := by
  have hcomp : (fun g : G ↦ h * g * h⁻¹) =
      (fun x : G ↦ x * h⁻¹) ∘ (fun g : G ↦ h * g) := by
    ext g
    simp
  rw [hcomp, ← Measure.map_map (measurable_mul_const h⁻¹) (measurable_const_mul h),
    probHaar_mul_left G h, probHaar_mul_right G h⁻¹]

end CompactHaar

/-! ## Section 2. Continuous Unitary Representations & Schur Orthogonality -/

/-- Continuous finite-dimensional unitary representation `ρ : G → U(d)`. -/
structure ContUnitaryRep (G : Type*) [Group G] [TopologicalSpace G] (d : ℕ) where
  ρ : G → Matrix (Fin d) (Fin d) ℂ
  ρ_one : ρ 1 = 1
  ρ_mul : ∀ g h : G, ρ (g * h) = ρ g * ρ h
  ρ_unitary : ∀ g : G, ρ g * (ρ g)ᴴ = 1
  ρ_cont : ∀ i j : Fin d, Continuous (fun g : G ↦ ρ g i j)

/-- Matrix unit `E_{jl}` with `1` at `(j, l)` and `0` elsewhere. -/
def matUnit {d₁ d₂ : ℕ} (j : Fin d₁) (l : Fin d₂) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  Matrix.of fun a b ↦ if a = j ∧ b = l then 1 else 0

namespace ContUnitaryRep

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

theorem ρ_conjTranspose_mul (R : ContUnitaryRep G d) (g : G) :
    (R.ρ g)ᴴ * R.ρ g = 1 :=
  mul_eq_one_comm.mp (R.ρ_unitary g)

theorem ρ_inv (R : ContUnitaryRep G d) (g : G) :
    R.ρ g⁻¹ = (R.ρ g)ᴴ := by
  have h1 : R.ρ g⁻¹ * R.ρ g = 1 := by
    rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one]
  calc R.ρ g⁻¹
      = R.ρ g⁻¹ * (R.ρ g * (R.ρ g)ᴴ) := by rw [R.ρ_unitary g, Matrix.mul_one]
    _ = (R.ρ g⁻¹ * R.ρ g) * (R.ρ g)ᴴ := by rw [← Matrix.mul_assoc]
    _ = (R.ρ g)ᴴ := by rw [h1, Matrix.one_mul]

/-- The character `χ_R(g) = tr(ρ(g))` of a continuous unitary representation. -/
def char (R : ContUnitaryRep G d) (g : G) : ℂ :=
  (R.ρ g).trace

theorem continuous_char (R : ContUnitaryRep G d) : Continuous R.char := by
  unfold char Matrix.trace Matrix.diag
  exact continuous_finsetSum _ fun i _ ↦ R.ρ_cont i i

/-- Scalar-commutant Schur irreducibility: every equivariant endomorphism is scalar. -/
def IsSchurIrreducible (R : ContUnitaryRep G d) : Prop :=
  ∀ M : Matrix (Fin d) (Fin d) ℂ, (∀ h : G, R.ρ h * M = M * R.ρ h) → ∃ c : ℂ, M = c • 1

end ContUnitaryRep

section RepHelpers

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma continuous_sandwich_entry {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (X : Matrix (Fin d₁) (Fin d₂) ℂ) (i : Fin d₁) (l : Fin d₂) :
    Continuous (fun g : G ↦ (R.ρ g * X * (S.ρ g)ᴴ) i l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ fun q _ ↦ ?_
  refine Continuous.mul ?_ (Complex.continuous_conj.comp (S.ρ_cont l q))
  refine continuous_finsetSum _ fun p _ ↦ ?_
  exact (R.ρ_cont i p).mul continuous_const

lemma sandwich_matUnit_apply {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (i j : Fin d₁) (k l : Fin d₂) (g : G) :
    (R.ρ g * matUnit j l * (S.ρ g)ᴴ) i k = R.ρ g i j * conj (S.ρ g k l) := by
  simp only [matUnit, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
  have hinner : ∀ b : Fin d₂,
      (∑ a : Fin d₁, R.ρ g i a * (if a = j ∧ b = l then (1 : ℂ) else 0)) =
        if b = l then R.ρ g i j else 0 := by
    intro b
    by_cases hbl : b = l
    · subst hbl
      simp
    · simp [hbl]
  simp_rw [hinner]
  simp

end RepHelpers

section SchurOrthogonality

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma continuous_integrable_probHaar {E : Type*} [NormedAddCommGroup E]
    {f : G → E} (hf : Continuous f) : Integrable f (probHaar G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Entrywise Haar average `∫_G ρ(g) X σ(g)ᴴ dμ(g)`, producing an intertwiner `ρ → σ`. -/
def haarIntertwiner {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (X : Matrix (Fin d₁) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  fun i l ↦ ∫ g : G, (R.ρ g * X * (S.ρ g)ᴴ) i l ∂(probHaar G)

lemma haarIntertwiner_apply {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (X : Matrix (Fin d₁) (Fin d₂) ℂ) (i : Fin d₁) (l : Fin d₂) :
    haarIntertwiner R S X i l = ∫ g : G, (R.ρ g * X * (S.ρ g)ᴴ) i l ∂(probHaar G) :=
  rfl

/-- `haarIntertwiner R S X` intertwines `R` and `S`: `R.ρ h * M = M * S.ρ h` for all `h : G`. -/
theorem haarIntertwiner_intertwines {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (X : Matrix (Fin d₁) (Fin d₂) ℂ) (h : G) :
    R.ρ h * haarIntertwiner R S X = haarIntertwiner R S X * S.ρ h := by
  suffices hconj : R.ρ h * haarIntertwiner R S X * (S.ρ h)ᴴ = haarIntertwiner R S X by
    calc R.ρ h * haarIntertwiner R S X
        = (R.ρ h * haarIntertwiner R S X) * 1 := (Matrix.mul_one _).symm
      _ = (R.ρ h * haarIntertwiner R S X) * ((S.ρ h)ᴴ * S.ρ h) := by
            rw [S.ρ_conjTranspose_mul h]
      _ = (R.ρ h * haarIntertwiner R S X * (S.ρ h)ᴴ) * S.ρ h := by
            rw [← Matrix.mul_assoc]
      _ = haarIntertwiner R S X * S.ρ h := by rw [hconj]
  ext i l
  change (∑ q : Fin d₂,
      (∑ p : Fin d₁, R.ρ h i p * haarIntertwiner R S X p q) * (S.ρ h)ᴴ q l) =
    haarIntertwiner R S X i l
  simp only [haarIntertwiner_apply]
  have step1 : (∑ q : Fin d₂, (∑ p : Fin d₁,
        R.ρ h i p * ∫ g : G, (R.ρ g * X * (S.ρ g)ᴴ) p q ∂(probHaar G)) * (S.ρ h)ᴴ q l) =
      ∫ g : G, (∑ q : Fin d₂, (∑ p : Fin d₁,
        R.ρ h i p * (R.ρ g * X * (S.ρ g)ᴴ) p q) * (S.ρ h)ᴴ q l) ∂(probHaar G) := by
    have hq_int : ∀ q : Fin d₂, Integrable (fun g : G ↦
        (∑ p : Fin d₁, R.ρ h i p * (R.ρ g * X * (S.ρ g)ᴴ) p q) *
          (S.ρ h)ᴴ q l) (probHaar G) := by
      intro q
      refine Integrable.mul_const ?_ _
      refine integrable_finsetSum _ fun p _ ↦ ?_
      exact (continuous_integrable_probHaar (continuous_sandwich_entry R S X p q)).const_mul _
    symm
    rw [integral_finsetSum Finset.univ (f := fun q g ↦
      (∑ p : Fin d₁, R.ρ h i p * (R.ρ g * X * (S.ρ g)ᴴ) p q) * (S.ρ h)ᴴ q l)
      (fun q _ ↦ hq_int q)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [MeasureTheory.integral_mul_const]
    congr 1
    rw [integral_finsetSum Finset.univ (f := fun p g ↦
      R.ρ h i p * (R.ρ g * X * (S.ρ g)ᴴ) p q) (fun p _ ↦
      (continuous_integrable_probHaar (continuous_sandwich_entry R S X p q)).const_mul _)]
    exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
  rw [step1]
  have hmat : ∀ g : G, (∑ q : Fin d₂, (∑ p : Fin d₁,
        R.ρ h i p * (R.ρ g * X * (S.ρ g)ᴴ) p q) * (S.ρ h)ᴴ q l) =
      (R.ρ (h * g) * X * (S.ρ (h * g))ᴴ) i l := by
    intro g
    have hassoc : R.ρ h * (R.ρ g * X * (S.ρ g)ᴴ) * (S.ρ h)ᴴ =
        R.ρ (h * g) * X * (S.ρ (h * g))ᴴ := by
      rw [R.ρ_mul, S.ρ_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simpa only [Matrix.mul_apply] using congrFun (congrFun hassoc i) l
  simp_rw [hmat]
  exact integral_mul_left_eq_self (fun g : G ↦ (R.ρ g * X * (S.ρ g)ᴴ) i l) h

/-- **Schur Matrix-Coefficient Orthogonality (`schur_matrix_coeff_orthog`):**
    If every intertwiner `S → R` vanishes, cross matrix-coefficient Haar integrals vanish. -/
theorem schur_matrix_coeff_orthog {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (hno_inter : ∀ M : Matrix (Fin d₁) (Fin d₂) ℂ,
      (∀ h : G, R.ρ h * M = M * S.ρ h) → M = 0)
    (i j : Fin d₁) (k l : Fin d₂) :
    ∫ g : G, R.ρ g i j * conj (S.ρ g k l) ∂(probHaar G) = 0 := by
  have hzero : haarIntertwiner R S (matUnit j l) = 0 :=
    hno_inter _ (haarIntertwiner_intertwines R S (matUnit j l))
  have hentry := congrFun (congrFun hzero i) k
  simp only [haarIntertwiner_apply, Matrix.zero_apply, sandwich_matUnit_apply] at hentry
  exact hentry

/-- **Schur Character Orthogonality (`schur_character_orthog`):**
    Intertwiner-disjoint continuous unitary representations have orthogonal characters. -/
theorem schur_character_orthog {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (hno_inter : ∀ M : Matrix (Fin d₁) (Fin d₂) ℂ,
      (∀ h : G, R.ρ h * M = M * S.ρ h) → M = 0) :
    ∫ g : G, R.char g * conj (S.char g) ∂(probHaar G) = 0 := by
  have expand : ∀ g : G, R.char g * conj (S.char g) =
      ∑ i : Fin d₁, ∑ k : Fin d₂, R.ρ g i i * conj (S.ρ g k k) := by
    intro g
    simp only [ContUnitaryRep.char, Matrix.trace, Matrix.diag, map_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [expand]
  rw [integral_finsetSum Finset.univ (f := fun i g ↦
    ∑ k : Fin d₂, R.ρ g i i * conj (S.ρ g k k)) (fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ continuous_integrable_probHaar
      ((R.ρ_cont i i).mul (Complex.continuous_conj.comp (S.ρ_cont k k))))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (f := fun k g ↦ R.ρ g i i * conj (S.ρ g k k))
    (fun k _ ↦ continuous_integrable_probHaar
      ((R.ρ_cont i i).mul (Complex.continuous_conj.comp (S.ρ_cont k k))))]
  exact Finset.sum_eq_zero fun k _ ↦ schur_matrix_coeff_orthog R S hno_inter i i k k

lemma haarIntertwiner_trace {d : ℕ} (R : ContUnitaryRep G d) (X : Matrix (Fin d) (Fin d) ℂ) :
    (haarIntertwiner R R X).trace = X.trace := by
  change (∑ i : Fin d, haarIntertwiner R R X i i) = X.trace
  simp only [haarIntertwiner_apply]
  rw [← integral_finsetSum Finset.univ (f := fun i g ↦ (R.ρ g * X * (R.ρ g)ᴴ) i i)
    (fun i _ ↦ continuous_integrable_probHaar (continuous_sandwich_entry R R X i i))]
  have htr : ∀ g : G, (∑ i : Fin d, (R.ρ g * X * (R.ρ g)ᴴ) i i) = X.trace := by
    intro g
    change (R.ρ g * X * (R.ρ g)ᴴ).trace = X.trace
    rw [Matrix.trace_mul_comm (R.ρ g * X) (R.ρ g)ᴴ, ← Matrix.mul_assoc,
      R.ρ_conjTranspose_mul g, Matrix.one_mul]
  simp_rw [htr]
  simp

/-- **Schur Self Matrix-Coefficient Orthogonality (`schur_self_matrix_coeff`):**
    For a Schur-irreducible unitary representation `R : G → U(d)` (`d > 0`),
    `∫_G ρ(g)_{ij} conj(ρ(g)_{kl}) dμ(g) = (1 / d) δ_{ik} δ_{jl}`. -/
theorem schur_self_matrix_coeff {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (i j k l : Fin d) :
    ∫ g : G, R.ρ g i j * conj (R.ρ g k l) ∂(probHaar G) =
      if i = k ∧ j = l then (1 : ℂ) / (d : ℂ) else 0 := by
  obtain ⟨c, hc⟩ := hirr (haarIntertwiner R R (matUnit j l))
    (haarIntertwiner_intertwines R R (matUnit j l))
  have htr_lhs := haarIntertwiner_trace R (matUnit j l)
  rw [hc] at htr_lhs
  have htr_rhs : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = c * (d : ℂ) := by
    simp [Matrix.trace, mul_comm]
  have htr_unit : (matUnit j l).trace = if j = l then (1 : ℂ) else 0 := by
    simp only [matUnit, Matrix.trace, Matrix.diag, Matrix.of_apply]
    by_cases hjl : j = l
    · subst hjl
      simp
    · simp [hjl]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hc_val : c = (if j = l then (1 : ℂ) else 0) / (d : ℂ) := by
    apply mul_right_cancel₀ hd_ne
    rw [div_mul_cancel₀ _ hd_ne, ← htr_rhs, htr_lhs, htr_unit]
  have hentry := congrFun (congrFun hc i) k
  simp only [haarIntertwiner_apply, sandwich_matUnit_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hc_val] at hentry
  rw [hentry]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- **Schur Self Character Norm (`schur_self_character_norm`):**
    For a Schur-irreducible unitary representation `R : G → U(d)` (`d > 0`),
    `∫_G ‖χ_R(g)‖^2 dμ(g) = 1`. -/
theorem schur_self_character_norm {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) :
    ∫ g : G, ‖R.char g‖ ^ 2 ∂(probHaar G) = 1 := by
  have hcomplex : ∫ g : G, R.char g * conj (R.char g) ∂(probHaar G) = 1 := by
    have expand : ∀ g : G, R.char g * conj (R.char g) =
        ∑ i : Fin d, ∑ k : Fin d, R.ρ g i i * conj (R.ρ g k k) := by
      intro g
      simp only [ContUnitaryRep.char, Matrix.trace, Matrix.diag, map_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [expand]
    rw [integral_finsetSum Finset.univ (f := fun i g ↦
      ∑ k : Fin d, R.ρ g i i * conj (R.ρ g k k)) (fun i _ ↦
      integrable_finsetSum _ fun k _ ↦ continuous_integrable_probHaar
        ((R.ρ_cont i i).mul (Complex.continuous_conj.comp (R.ρ_cont k k))))]
    have hsum :
        (∑ i : Fin d, ∫ g : G, (∑ k : Fin d, R.ρ g i i * conj (R.ρ g k k)) ∂(probHaar G)) =
          ∑ _i : Fin d, (1 : ℂ) / (d : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun k g ↦ R.ρ g i i * conj (R.ρ g k k))
        (fun k _ ↦ continuous_integrable_probHaar
          ((R.ρ_cont i i).mul (Complex.continuous_conj.comp (R.ρ_cont k k))))]
      simp_rw [schur_self_matrix_coeff hd R hirr i i]
      simp
    rw [hsum]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp [div_eq_mul_inv, hd_ne]
  have hnorm_eq : ∀ g : G, R.char g * conj (R.char g) = ((‖R.char g‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_eq] at hcomplex
  exact_mod_cast hcomplex

end SchurOrthogonality

/-! ## Section 3. Continuous Compact-Group Exponential Wilson Kernel Positive-Definiteness -/

section WilsonPosDef

/-- Real positive-definiteness of a two-point kernel `K : G → G → ℝ` on finite configurations. -/
def IsPosDefKernel {G : Type*} (K : G → G → ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → G) (c : Fin m → ℝ),
    0 ≤ ∑ p : Fin m, ∑ q : Fin m, c p * c q * K (x p) (x q)

lemma isPosDefKernel_of_gram {G ι : Type*} [Fintype ι] (φ : ι → G → ℝ) :
    IsPosDefKernel (fun a b : G ↦ ∑ α : ι, φ α a * φ α b) := by
  intro m x c
  have hswap : (∑ p : Fin m, ∑ q : Fin m, c p * c q * (∑ α : ι, φ α (x p) * φ α (x q))) =
      ∑ α : ι, (∑ p : Fin m, c p * φ α (x p)) ^ 2 := by
    symm
    calc ∑ α : ι, (∑ p : Fin m, c p * φ α (x p)) ^ 2
        = ∑ α : ι, ∑ p : Fin m, ∑ q : Fin m, (c p * φ α (x p)) * (c q * φ α (x q)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
      _ = ∑ p : Fin m, ∑ α : ι, ∑ q : Fin m, (c p * φ α (x p)) * (c q * φ α (x q)) :=
          Finset.sum_comm
      _ = ∑ p : Fin m, ∑ q : Fin m, ∑ α : ι, (c p * φ α (x p)) * (c q * φ α (x q)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin m, ∑ q : Fin m, c p * c q * (∑ α : ι, φ α (x p) * φ α (x q)) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hswap]
  exact Finset.sum_nonneg fun α _ ↦ sq_nonneg _

lemma isPosDefKernel_gram_pow {G ι : Type*} [Fintype ι] (φ : ι → G → ℝ) (k : ℕ) :
    IsPosDefKernel (fun a b : G ↦ (∑ α : ι, φ α a * φ α b) ^ k) := by
  set ψ : (Fin k → ι) → G → ℝ := fun u g ↦ ∏ j : Fin k, φ (u j) g
  have hψ : ∀ a b : G, (∑ α : ι, φ α a * φ α b) ^ k = ∑ u : Fin k → ι, ψ u a * ψ u b := by
    intro a b
    calc (∑ α : ι, φ α a * φ α b) ^ k
        = ∏ _j : Fin k, ∑ α : ι, φ α a * φ α b := by simp
      _ = ∑ u : Fin k → ι, ∏ j : Fin k, (φ (u j) a * φ (u j) b) :=
          Fintype.prod_sum fun _j α ↦ φ α a * φ α b
      _ = ∑ u : Fin k → ι, ψ u a * ψ u b := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [ψ, Finset.prod_mul_distrib]
  have hpd := isPosDefKernel_of_gram ψ
  intro m x c
  simpa only [hψ] using hpd m x c

theorem posDefKernel_zero {G : Type*} : IsPosDefKernel (fun _ _ : G ↦ (0 : ℝ)) := by
  intro m x c
  simp

theorem posDefKernel_add {G : Type*} {K₁ K₂ : G → G → ℝ}
    (h₁ : IsPosDefKernel K₁) (h₂ : IsPosDefKernel K₂) :
    IsPosDefKernel (fun a b ↦ K₁ a b + K₂ a b) := by
  intro m x c
  have hdist : (∑ p : Fin m, ∑ q : Fin m, c p * c q * (K₁ (x p) (x q) + K₂ (x p) (x q))) =
      (∑ p : Fin m, ∑ q : Fin m, c p * c q * K₁ (x p) (x q)) +
        (∑ p : Fin m, ∑ q : Fin m, c p * c q * K₂ (x p) (x q)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hdist]
  exact add_nonneg (h₁ m x c) (h₂ m x c)

theorem posDefKernel_smul {G : Type*} {K : G → G → ℝ} (hK : IsPosDefKernel K)
    {r : ℝ} (hr : 0 ≤ r) : IsPosDefKernel (fun a b ↦ r * K a b) := by
  intro m x c
  have hfactor : (∑ p : Fin m, ∑ q : Fin m, c p * c q * (r * K (x p) (x q))) =
      r * (∑ p : Fin m, ∑ q : Fin m, c p * c q * K (x p) (x q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfactor]
  exact mul_nonneg hr (hK m x c)

/-- **Pointwise Limit Closure of Positive-Definite Kernels (`posDefKernel_tendsto`):**
    Pointwise limits on `G × G` of positive-definite kernels remain positive-definite. -/
theorem posDefKernel_tendsto {G : Type*} {Ks : ℕ → G → G → ℝ} {K : G → G → ℝ}
    (hKs : ∀ N : ℕ, IsPosDefKernel (Ks N))
    (htend : ∀ a b : G, Tendsto (fun N : ℕ ↦ Ks N a b) atTop (𝓝 (K a b))) :
    IsPosDefKernel K := by
  intro m x c
  have hlim : Tendsto
      (fun N : ℕ ↦ ∑ p : Fin m, ∑ q : Fin m, c p * c q * Ks N (x p) (x q))
      atTop
      (𝓝 (∑ p : Fin m, ∑ q : Fin m, c p * c q * K (x p) (x q))) := by
    refine tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦ ?_
    exact tendsto_const_nhds.mul (htend (x p) (x q))
  exact ge_of_tendsto' hlim fun N ↦ hKs N m x c

/-- Exact exponential Wilson link kernel `exp(β * 2 Re tr ρ(a b⁻¹))` on a group `G`. -/
def wilsonLinkKernel {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (a b : G) : ℝ :=
  Real.exp (β * (2 * (R.ρ (a * b⁻¹)).trace.re))

/-- **Compact-Group Wilson Kernel Positive-Definiteness (`wilsonKernel_posDef_compact`):**
    Discharging `Schur.lean` line 11 across arbitrary continuous compact Lie groups:
    for every unitary representation `R : G → U(d)` and every `β ≥ 0`,
    `K_Wilson(a, b) = exp(β * 2 Re tr ρ(a b⁻¹))` is positive-definite on `G × G`. -/
theorem wilsonKernel_posDef_compact {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) :
    IsPosDefKernel (wilsonLinkKernel R β) := by
  set φ : ((Fin d ⊕ Fin d) × (Fin d ⊕ Fin d)) → G → ℝ :=
    fun p g ↦ reBlocks (R.ρ g) p.1 p.2
  have hgram : ∀ a b : G, 2 * (R.ρ (a * b⁻¹)).trace.re = ∑ p, φ p a * φ p b := by
    intro a b
    rw [← trace_reBlocks (R.ρ (a * b⁻¹)), R.ρ_mul, R.ρ_inv, reBlocks_mul, ← reBlocks_transpose]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, φ]
    rw [Fintype.sum_prod_type]
  set Ks : ℕ → G → G → ℝ := fun N a b ↦
    ∑ k ∈ Finset.range N,
      (β ^ k / (k.factorial : ℝ)) * (2 * (R.ρ (a * b⁻¹)).trace.re) ^ k
  have hKs : ∀ N : ℕ, IsPosDefKernel (Ks N) := by
    intro N
    induction N with
    | zero =>
      simpa [Ks] using posDefKernel_zero
    | succ N ih =>
      have hterm : IsPosDefKernel (fun a b : G ↦
          (β ^ N / (N.factorial : ℝ)) * (2 * (R.ρ (a * b⁻¹)).trace.re) ^ N) := by
        have hpow : IsPosDefKernel (fun a b : G ↦ (2 * (R.ρ (a * b⁻¹)).trace.re) ^ N) := by
          simpa only [← hgram] using isPosDefKernel_gram_pow φ N
        exact posDefKernel_smul hpow (by positivity)
      have hadd := posDefKernel_add ih hterm
      intro m x c
      simpa only [Ks, Finset.sum_range_succ] using hadd m x c
  refine posDefKernel_tendsto hKs fun a b ↦ ?_
  set y : ℝ := β * (2 * (R.ρ (a * b⁻¹)).trace.re)
  have hhas : HasSum (fun k : ℕ ↦ y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have ht := hhas.tendsto_sum_nat
  have heq : (fun N : ℕ ↦ Ks N a b) =
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, y ^ k / (k.factorial : ℝ)) := by
    ext N
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [y, mul_pow]
    ring
  rw [heq]
  exact ht

end WilsonPosDef

/-! ## Section 4. Explicit `SU(2) ≅ S³` Weyl Measure & Spin-`j` Character Orthonormality -/

/-- Reduced Weyl numerator `sin((m + 1) θ)` for spin `j = m / 2` on `SU(2) ≅ S³`. -/
def su2ReducedChar (m : ℕ) (θ : ℝ) : ℝ :=
  Real.sin (((m + 1 : ℕ) : ℝ) * θ)

lemma integral_cos_int_mul_zero_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hmul : (k : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ)) = 0 := by
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos, mul_zero,
      Real.sin_zero, sub_zero, Real.sin_int_mul_pi]
  exact (mul_eq_zero.mp hmul).resolve_left hkR

/-- **Explicit `SU(2) ≅ S³` Weyl Character Orthonormality (`su2_weyl_char_orthonormal`):**
    `(2 / π) ∫_0^π sin((m + 1) θ) sin((n + 1) θ) dθ = δ_{m, n}` for all `m, n : ℕ`. -/
theorem su2_weyl_char_orthonormal (m n : ℕ) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, su2ReducedChar m θ * su2ReducedChar n θ) =
      if m = n then 1 else 0 := by
  have htrig : ∀ θ : ℝ, su2ReducedChar m θ * su2ReducedChar n θ =
      (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) -
        (1 / 2 : ℝ) * Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) := by
    intro θ
    unfold su2ReducedChar
    have hsub := Real.cos_sub (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have hadd := Real.cos_add (((m + 1 : ℕ) : ℝ) * θ) (((n + 1 : ℕ) : ℝ) * θ)
    have ha1 : (((m + 1 : ℕ) : ℝ) * θ) - (((n + 1 : ℕ) : ℝ) * θ) =
        (((m : ℤ) - (n : ℤ)) : ℝ) * θ := by
      push_cast
      ring
    have ha2 : (((m + 1 : ℕ) : ℝ) * θ) + (((n + 1 : ℕ) : ℝ) * θ) =
        (((m + n + 2 : ℕ) : ℤ) : ℝ) * θ := by
      push_cast
      ring
    rw [ha1] at hsub
    rw [ha2] at hadd
    linarith
  simp_rw [htrig]
  have hint1 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ))
      volume 0 Real.pi := (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have hint2 : IntervalIntegrable
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ))
      volume 0 Real.pi := (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsum_zero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) = 0 :=
    integral_cos_int_mul_zero_pi (by omega)
  rw [hsum_zero, mul_zero, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, ↓reduceIte]
    field_simp
  · have hdiff_ne : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    have hz := integral_cos_int_mul_zero_pi hdiff_ne
    push_cast at hz ⊢
    rw [hz]
    simp [hmn]

/-- Normalization of the `SU(2) ≅ S³` Weyl measure `(2 / π) ∫_0^π sin² θ dθ = 1`. -/
theorem su2_weyl_measure_normalized :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2) = 1 := by
  have h0 := su2_weyl_char_orthonormal 0 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, su2ReducedChar 0 θ * su2ReducedChar 0 θ) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [su2ReducedChar, sq]
  rwa [h1] at h0

#print axioms probHaar_univ
#print axioms probHaar_mul_left
#print axioms probHaar_mul_right
#print axioms probHaar_inv
#print axioms probHaar_conj
#print axioms schur_matrix_coeff_orthog
#print axioms schur_character_orthog
#print axioms schur_self_matrix_coeff
#print axioms schur_self_character_norm
#print axioms posDefKernel_tendsto
#print axioms wilsonKernel_posDef_compact
#print axioms su2_weyl_char_orthonormal
#print axioms su2_weyl_measure_normalized

end

end Aperanton
