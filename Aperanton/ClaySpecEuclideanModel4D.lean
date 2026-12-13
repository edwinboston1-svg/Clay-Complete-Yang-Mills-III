/-
  Aperanton/ClaySpecEuclideanModel4D.lean -- THE EUCLIDEAN FIELDS OF THE REPAIRED SPECIFICATION
  `GroundedYangMills4D` HAVE A MODEL.

  The temperedness field of `ClayMillenniumSpec4D.GroundedYangMills4D` as first written admitted
  no term (`ClaySpecFirstWritten4D.firstWritten_no_variance`).  This module is the other side:
  the eight Euclidean fields of the REPAIRED structure are satisfied together by one family.

   `EuclideanFields S C q`: the normalization at the order `0`, `0 < C`, the temperedness (the
      Schwartz norm of the order `q (n + 1)`), the invariance under the translations, under
      `O(4)` and under the permutations, the two-point reflection positivity, the positive
      variance.
   `euclideanFields_of_grounded`: every term of the structure satisfies `EuclideanFields`, each
      conjunct BEING the field of the structure: if a field of the structure is changed, this
      theorem stops compiling.
   `euclideanFields_has_model`: `modelS n F = m_n ∫ F`, with `m_n = 1` for even `n` and `0` for
      odd `n`, satisfies `EuclideanFields` with `C = 2^16 π^4` and `q = 8`.

  The model is the field that is one random sign, the same at every point: `m_n` is the `n`-th
  moment of a fair sign.  It is not a field theory with a mass gap, and it is no term of the
  structure: its Hilbert space would have no time evolution.

  The temperedness of the model, with constants explicit in the order:
   `norm_le_majorant`: `‖F x‖ ≤ 2^{8(n+1)} ‖F‖_{8(n+1)} ∏_{i, μ} (1 + x_{iμ}²)⁻¹`;
   `integral_majorant`: the integral of the product over `(ℝ^4)^n` is `π^{4n}`;
   `norm_integral_le`: `‖∫ F‖ ≤ 2^{8(n+1)} π^{4n} ‖F‖_{8(n+1)}`.

  What is NOT in this module.  A model of the fields of the Hilbert space, of the Wightman
  functions and of the forward tube; a term of the structure.  The four-dimensional continuum
  gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClayMillenniumSpec4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecEuclideanModel4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D

noncomputable section

/-! ## Part 1. The Euclidean fields as one predicate -/

/-- **THE EUCLIDEAN FIELDS OF THE SPECIFICATION**, as one predicate on a family of functionals
and two constants. -/
def EuclideanFields (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (C : ℝ) (q : ℕ) : Prop :=
  (∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0) ∧
  0 < C ∧
  (∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
    IsOffDiagWithSep n δ R F.1 →
    ‖S n F‖ ≤
      C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
        (Finset.Iic (q * (n + 1), q * (n + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F.1) ∧
  (∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagShiftN n a F) = S n F) ∧
  (∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagO4N n R F) = S n F) ∧
  (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagPermN n σ F) = S n F) ∧
  (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) ∧
  (∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖S 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
        ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2)

/-- Every term of the structure satisfies the predicate, each conjunct being a field of the
structure. -/
theorem euclideanFields_of_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G}
    (Y : GroundedYangMills4D G L) : EuclideanFields Y.schwinger Y.C_OS Y.q_OS :=
  ⟨Y.hSchwinger_zero, Y.hC_OS_pos, Y.hSchwinger_tempered, Y.hSchwinger_shift, Y.hSchwinger_o4,
    Y.hSchwinger_perm, Y.hSchwinger_rp2, Y.hPos_variance⟩

/-! ## Part 2. The integral of a Schwartz function against its Schwartz norm -/

/-- The product majorant on `(ℝ^4)^n`. -/
def majorant (n : ℕ) (x : SpacetimeN n) : ℝ :=
  ∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2)⁻¹

/-- The Schwartz norm of the order `8 (n + 1)`. -/
def schwartzNorm8 (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) : ℝ :=
  (Finset.Iic (8 * (n + 1), 8 * (n + 1))).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F

lemma schwartzNorm8_nonneg (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    0 ≤ schwartzNorm8 n F := apply_nonneg _ _

lemma integrable_majorant (n : ℕ) :
    Integrable (majorant n) (volume : Measure (SpacetimeN n)) := by
  have h4 : Integrable (fun y : Spacetime4 ↦ ∏ μ : Fin 4, (1 + (y μ) ^ 2)⁻¹)
      (volume : Measure Spacetime4) :=
    Integrable.fintype_prod (f := fun _ : Fin 4 ↦ fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (μ := fun _ : Fin 4 ↦ (volume : Measure ℝ)) (fun _ ↦ integrable_inv_one_add_sq)
  exact Integrable.fintype_prod
    (f := fun _ : Fin n ↦ fun y : Spacetime4 ↦ ∏ μ : Fin 4, (1 + (y μ) ^ 2)⁻¹)
    (μ := fun _ : Fin n ↦ (volume : Measure Spacetime4)) (fun _ ↦ h4)

lemma integral_majorant (n : ℕ) :
    ∫ x : SpacetimeN n, majorant n x = (Real.pi ^ 4) ^ n := by
  have h4 : ∫ y : Spacetime4, ∏ μ : Fin 4, (1 + (y μ) ^ 2)⁻¹ = Real.pi ^ 4 := by
    have h := integral_fintype_prod_eq_pow (ι := Fin 4) (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
      (μ := (volume : Measure ℝ))
    rw [integral_univ_inv_one_add_sq, Fintype.card_fin] at h
    exact h
  have hn := integral_fintype_prod_eq_pow (ι := Fin n)
    (fun y : Spacetime4 ↦ ∏ μ : Fin 4, (1 + (y μ) ^ 2)⁻¹) (μ := (volume : Measure Spacetime4))
  rw [h4, Fintype.card_fin] at hn
  exact hn

lemma prod_le_one_add_norm_pow (n : ℕ) (x : SpacetimeN n) :
    (∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2)) ≤ (1 + ‖x‖) ^ (8 * n) := by
  have hfac : ∀ (i : Fin n) (μ : Fin 4), 1 + (x i μ) ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    intro i μ
    have h1 : |x i μ| ≤ ‖x‖ := by
      have ha : ‖x i μ‖ ≤ ‖x i‖ := norm_le_pi_norm (x i) μ
      have hb : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at ha
      exact ha.trans hb
    have h2 : (x i μ) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [norm_nonneg x]
  calc (∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2))
      ≤ ∏ i : Fin n, ∏ μ : Fin 4, (1 + ‖x‖) ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun μ _ ↦ by positivity)
          (fun i _ ↦ Finset.prod_le_prod₀ (fun μ _ ↦ by positivity) (fun μ _ ↦ hfac i μ))
    _ = (1 + ‖x‖) ^ (8 * n) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring

lemma majorant_eq_inv (n : ℕ) (x : SpacetimeN n) :
    majorant n x = (∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2))⁻¹ := by
  unfold majorant
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_inv_distrib]

/-- A Schwartz function is bounded by its Schwartz norm of the order `8 (n + 1)` times the
product majorant. -/
lemma norm_le_majorant (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    ‖F x‖ ≤ 2 ^ (8 * (n + 1)) * schwartzNorm8 n F * majorant n x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (8 * (n + 1), 8 * (n + 1))) (k := 8 * n) (n := 0)
    (by show 8 * n ≤ 8 * (n + 1); omega) (Nat.zero_le _) F x
  rw [norm_iteratedFDeriv_zero] at h
  have hP : 0 < ∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun μ _ ↦ by positivity
  have hle := prod_le_one_add_norm_pow n x
  rw [majorant_eq_inv, le_mul_inv_iff₀ hP]
  calc ‖F x‖ * ∏ i : Fin n, ∏ μ : Fin 4, (1 + (x i μ) ^ 2)
      ≤ ‖F x‖ * (1 + ‖x‖) ^ (8 * n) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = (1 + ‖x‖) ^ (8 * n) * ‖F x‖ := mul_comm _ _
    _ ≤ 2 ^ (8 * (n + 1)) * schwartzNorm8 n F := h

/-- **THE INTEGRAL OF A SCHWARTZ FUNCTION ON `(ℝ^4)^n` AGAINST ITS SCHWARTZ NORM**, the constant
explicit in `n`. -/
theorem norm_integral_le (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖∫ x : SpacetimeN n, F x‖ ≤ 2 ^ (8 * (n + 1)) * schwartzNorm8 n F * (Real.pi ^ 4) ^ n := by
  have hg : Integrable (fun x : SpacetimeN n ↦
      2 ^ (8 * (n + 1)) * schwartzNorm8 n F * majorant n x) volume :=
    (integrable_majorant n).const_mul _
  have h := norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall (norm_le_majorant n F))
  rw [integral_const_mul, integral_majorant] at h
  exact h

/-! ## Part 3. The integral of a cube bump

The integral of a reflected pair (`integral_reflPair`) and the time reflection are in the module
of the specification. -/

lemma cubeBump_integral_re_pos (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    0 < (∫ v : Spacetime4, cubeBump4D r hr c v).re := by
  have hint_re : (∫ v : Spacetime4, cubeBump4D r hr c v).re =
      ∫ v : Spacetime4, (cubeBump4D r hr c v).re := by
    have h := (Complex.reCLM.integral_comp_comm
      ((cubeBump4D r hr c).integrable (μ := volume))).symm
    simpa only [Complex.reCLM_apply] using h
  rw [hint_re]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := c) ?_ ?_ ?_ ?_
  · exact Complex.continuous_re.comp (cubeBump4D r hr c).continuous
  · exact Complex.reCLM.integrable_comp ((cubeBump4D r hr c).integrable (μ := volume))
  · intro v
    exact cubeBump4D_re_nonneg r hr c v
  · exact (cubeBump4D_re_center_pos r hr c).ne'

/-! ## Part 4. The model -/

/-- The `n`-th moment of a fair sign. -/
def evenWeight (n : ℕ) : ℂ := if Even n then 1 else 0

lemma evenWeight_zero : evenWeight 0 = 1 := by simp [evenWeight]

lemma evenWeight_one : evenWeight 1 = 0 := by simp [evenWeight]

lemma evenWeight_two : evenWeight 2 = 1 := by simp [evenWeight]

lemma norm_evenWeight_le (n : ℕ) : ‖evenWeight n‖ ≤ 1 := by
  unfold evenWeight
  split_ifs <;> simp

/-- **THE MODEL**: `modelS n F = m_n ∫ F`. -/
def modelS (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := evenWeight n * ∫ x : SpacetimeN n, F.1 x
  map_add' F G := by
    show evenWeight n * ∫ x : SpacetimeN n, (F.1 x + G.1 x) = _
    rw [integral_add (F.1.integrable (μ := volume)) (G.1.integrable (μ := volume)), mul_add]
  map_smul' c F := by
    show evenWeight n * ∫ x : SpacetimeN n, c * F.1 x =
      c * (evenWeight n * ∫ x : SpacetimeN n, F.1 x)
    rw [integral_const_mul]
    ring

lemma modelS_apply (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    modelS n F = evenWeight n * ∫ x : SpacetimeN n, F.1 x := rfl

lemma modelS_zero (F : OffDiagSchwartzSubmodule 0) : modelS 0 F = F.1 0 := by
  rw [modelS_apply, evenWeight_zero, one_mul, ← Aperanton.Peristrophe.lebesgueTD_apply,
    Aperanton.Peristrophe.lebesgue_zero_apply]

lemma modelS_shift (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    modelS n (offDiagShiftN n a F) = modelS n F := by
  rw [modelS_apply, modelS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_shift_invariant n a F.1

lemma modelS_o4 (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : OffDiagSchwartzSubmodule n) : modelS n (offDiagO4N n R F) = modelS n F := by
  rw [modelS_apply, modelS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_o4_invariant n R F.1

lemma modelS_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n) :
    modelS n (offDiagPermN n σ F) = modelS n F := by
  rw [modelS_apply, modelS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_perm_invariant n σ F.1

lemma modelS_reflPair (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (modelS 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re =
      Complex.normSq (∫ v : Spacetime4, f v) := by
  rw [modelS_apply, evenWeight_two, one_mul, integral_reflPair, mul_comm, Complex.mul_conj]
  exact Complex.ofReal_re _

lemma seminorm00_le_schwartzNorm8 (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    SchwartzMap.seminorm ℂ 0 0 F ≤ schwartzNorm8 n F := by
  unfold schwartzNorm8
  exact Seminorm.le_finset_sup_apply (𝕜 := ℂ) (E := SchwartzMap (SpacetimeN n) ℂ)
    (p := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
    (s := Finset.Iic (8 * (n + 1), 8 * (n + 1))) (x := F) (i := (0, 0))
    (Finset.mem_Iic.mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)

/-- **THE TEMPEREDNESS OF `w_n ∫ F`**, for a weight of modulus at most `1` that is `1` at the
order `0`: the Schwartz norm of the order `8 (n + 1)`. -/
theorem weight_tempered (w : ℕ → ℂ) (hw0 : w 0 = 1) (hw : ∀ n, ‖w n‖ ≤ 1) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖w n * ∫ x : SpacetimeN n, F x‖ ≤
      (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F := by
  have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
  have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.factorial_pos n)
  have hN : 0 ≤ schwartzNorm8 n F := schwartzNorm8_nonneg n F
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hCone : (1 : ℝ) ≤ 2 ^ 16 * Real.pi ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hpi)
  have hCpow : (1 : ℝ) ≤ (2 ^ 16 * Real.pi ^ 4) ^ n := one_le_pow₀ hCone
  have hlast : (1 : ℝ) ≤ 1 + δ ^ (-(4 * (n : ℤ) + 3)) := by linarith
  have hcoef1 : (1 : ℝ) ≤ (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(4 * (n : ℤ) + 3))) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCpow hfac) hlast
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hval : ‖w n * ∫ x : SpacetimeN n, F x‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := by
      subst h0
      rw [hw0, one_mul, ← Aperanton.Peristrophe.lebesgueTD_apply,
        Aperanton.Peristrophe.lebesgue_zero_apply]
      have h := SchwartzMap.le_seminorm ℂ 0 0 F 0
      rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    calc ‖w n * ∫ x : SpacetimeN n, F x‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := hval
      _ ≤ schwartzNorm8 n F := seminorm00_le_schwartzNorm8 n F
      _ ≤ (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F :=
          le_mul_of_one_le_left hN hcoef1
  · have hm : ‖w n * ∫ x : SpacetimeN n, F x‖ ≤ ‖∫ x : SpacetimeN n, F x‖ := by
      rw [norm_mul]
      calc ‖w n‖ * ‖∫ x : SpacetimeN n, F x‖
          ≤ 1 * ‖∫ x : SpacetimeN n, F x‖ :=
            mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
        _ = ‖∫ x : SpacetimeN n, F x‖ := one_mul _
    have hI := norm_integral_le n F
    have hpow : (2 : ℝ) ^ (8 * (n + 1)) ≤ (2 ^ 16) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpi4 : (0 : ℝ) ≤ (Real.pi ^ 4) ^ n := by positivity
    have hC : (2 : ℝ) ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n ≤ (2 ^ 16 * Real.pi ^ 4) ^ n := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hpow hpi4
    have hCpos : (0 : ℝ) ≤ (2 ^ 16 * Real.pi ^ 4) ^ n := le_trans zero_le_one hCpow
    have h1 : (2 ^ 16 * Real.pi ^ 4) ^ n ≤
        (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 :=
      le_mul_of_one_le_right hCpos hfac
    have h2 : (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
        (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) :=
      le_mul_of_one_le_right (le_trans hCpos h1) hlast
    have hcoef : (2 : ℝ) ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n ≤
        (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) := hC.trans (h1.trans h2)
    calc ‖w n * ∫ x : SpacetimeN n, F x‖ ≤ ‖∫ x : SpacetimeN n, F x‖ := hm
      _ ≤ 2 ^ (8 * (n + 1)) * schwartzNorm8 n F * (Real.pi ^ 4) ^ n := hI
      _ = 2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n * schwartzNorm8 n F := by ring
      _ ≤ (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F :=
          mul_le_mul_of_nonneg_right hcoef hN

/-- The temperedness of the model, the Schwartz norm of the order `8 (n + 1)`. -/
theorem modelS_tempered (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n)
    (hsep : IsOffDiagWithSep n δ R F.1) :
    ‖modelS n F‖ ≤
      (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1 :=
  weight_tempered evenWeight evenWeight_zero norm_evenWeight_le n hsep.1 F.1

/-! ## Part 5. The witness of the positive variance, and the theorem -/

/-- The centre `(2, 0, 0, 0)` of the witness. -/
def witnessCentre : Spacetime4 := fun μ ↦ if μ = 0 then 2 else 0

/-- The witness: a cube bump of the half side `1/2` around `(2, 0, 0, 0)`. -/
def witnessF : SchwartzMap Spacetime4 ℂ := cubeBump4D (1 / 2) (by norm_num) witnessCentre

lemma witnessF_coord {v : Spacetime4} (hv : witnessF v ≠ 0) (μ : Fin 4) :
    |v μ - witnessCentre μ| < 1 / 2 :=
  cubeBump4DRaw_coord_lt_of_ne_zero (by norm_num) hv μ

lemma witnessF_bdd : ∀ v : Spacetime4, witnessF v ≠ 0 → euclidNormSq4 v ≤ (3 : ℝ) ^ 2 := by
  intro v hv
  have h0 := abs_lt.mp (witnessF_coord hv 0)
  have h1 := abs_lt.mp (witnessF_coord hv 1)
  have h2 := abs_lt.mp (witnessF_coord hv 2)
  have h3 := abs_lt.mp (witnessF_coord hv 3)
  simp [witnessCentre] at h0 h1 h2 h3
  rw [euclidNormSq4_eq]
  nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma witnessF_pos : ∀ v : Spacetime4, witnessF v ≠ 0 → (1 : ℝ) ≤ v 0 := by
  intro v hv
  have h0 := abs_lt.mp (witnessF_coord hv 0)
  simp [witnessCentre] at h0
  linarith [h0.1]

lemma witnessF_integral_ne_zero : (∫ v : Spacetime4, witnessF v) ≠ 0 := by
  intro h
  have hpos := cubeBump_integral_re_pos (1 / 2) (by norm_num) witnessCentre
  have h' : (∫ v : Spacetime4, cubeBump4D (1 / 2) (by norm_num) witnessCentre v) = 0 := h
  rw [h'] at hpos
  simp at hpos

/-- **THE EUCLIDEAN FIELDS OF THE REPAIRED SPECIFICATION HAVE A MODEL.** -/
theorem euclideanFields_modelS : EuclideanFields modelS (2 ^ 16 * Real.pi ^ 4) 8 := by
  refine ⟨modelS_zero, by positivity, modelS_tempered, modelS_shift, modelS_o4, modelS_perm,
    ?_, ?_⟩
  · intro R hR t₀ ht₀ f hf_bdd hf_pos
    rw [modelS_reflPair]
    exact Complex.normSq_nonneg _
  · refine ⟨3, 1, by norm_num, one_pos, witnessF, witnessF_bdd, witnessF_pos, ?_⟩
    rw [modelS_reflPair]
    have hone : modelS 1 ⟨schwartzProdOfCpt 1 3 (fun _ ↦ witnessF) (by norm_num)
        (fun _ ↦ witnessF_bdd),
        ⟨1, 3, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ witnessF) one_pos (by norm_num)
          (fun _ ↦ witnessF_bdd)
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩ = 0 := by
      rw [modelS_apply, evenWeight_one, zero_mul]
    rw [hone, norm_zero]
    have hpos : 0 < Complex.normSq (∫ v : Spacetime4, witnessF v) :=
      Complex.normSq_pos.mpr witnessF_integral_ne_zero
    simpa using hpos

theorem euclideanFields_has_model :
    ∃ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (C : ℝ) (q : ℕ), EuclideanFields S C q :=
  ⟨modelS, 2 ^ 16 * Real.pi ^ 4, 8, euclideanFields_modelS⟩

end

end Aperanton.ClaySpecEuclideanModel4D

#print axioms Aperanton.ClaySpecEuclideanModel4D.euclideanFields_of_grounded
#print axioms Aperanton.ClaySpecEuclideanModel4D.norm_integral_le
#print axioms Aperanton.ClaySpecEuclideanModel4D.weight_tempered
#print axioms Aperanton.ClaySpecEuclideanModel4D.modelS_tempered
#print axioms Aperanton.ClaySpecEuclideanModel4D.euclideanFields_modelS
#print axioms Aperanton.ClaySpecEuclideanModel4D.euclideanFields_has_model
