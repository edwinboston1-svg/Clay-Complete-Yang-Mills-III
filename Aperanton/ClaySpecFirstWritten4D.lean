/-
  Aperanton/ClaySpecFirstWritten4D.lean -- THREE FIELDS OF THE SPECIFICATION `GroundedYangMills4D`
  AS FIRST WRITTEN (commit `e6a028ee30`), EACH ON EXPLICIT HYPOTHESES, AND WHAT EACH FORCES.

  The specification `ClayMillenniumSpec4D.GroundedYangMills4D` was repaired on 2026-11-15 (its
  page, section 5).  This module keeps the three first-written texts as predicates on explicit
  data, so that the statements survive the repair, and proves what each of them forces.

   1. `FirstWrittenTempered S C q`: `‖S n F‖ ≤ C^n (n!)² (1 + δ^{-(4n+3)}) · seminorm q q F` at
      EVERY order `n`, one seminorm, no dependence on the radius of the support.
        `firstWritten_q_eq_zero`: with the normalization `S 0 F = F 0`, `q = 0`.
        `firstWritten_schwinger_eq_zero`: with the translation invariance, `S n F = 0` for every
        `n ≥ 1` and every off-diagonal `F`.
        `firstWritten_no_variance`: so no positive variance.
   2. `FirstWrittenTwoPoint wS W2`: `⟪wS (conj f), wS g⟫ = W2 (conj f ⊗ g)`.  The left side is
      linear in `f` and the right side antilinear.
        `firstWritten_twoPoint_state_eq_zero`: `wS g = 0` for every one-point `g` of compact
        support.
   3. `FirstWrittenCovariance U wS`: `U ⟨a, Λ⟩ (wS r F) = wS r (F(Λ(· − a)))`, the composition
      with `Λ` where the group law needs the inverse.
        `firstWritten_covariance_translation`: with a representation `U` and a cyclic vacuum,
        `U ⟨b, 1⟩ = U ⟨Λ(Λ b), 1⟩` for every `Λ` and every `b`.
        `firstWritten_covariance_time_static`: `U ⟨(t, 0, 0, 0), 1⟩ = id` for every real `t`:
        the time does not flow.

  What is NOT in this module.  No term of the specification.  That the repaired fields have a
  model is the module `ClaySpecEuclideanModel4D` (the Euclidean fields only).  The
  four-dimensional continuum gap is not proved.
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
open scoped InnerProductSpace

namespace Aperanton.ClaySpecFirstWritten4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D

noncomputable section

/-! ## Part 1. Test functions: the order zero, the sup norm, translates and sums -/

/-- The test function of the order zero with the value `1`. -/
def one0 : OffDiagSchwartzSubmodule 0 :=
  ⟨schwartzProdOfCpt 0 1 (fun k ↦ Fin.elim0 k) one_pos (fun k ↦ Fin.elim0 k),
    ⟨1, 1, one_pos, one_pos, fun _ _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩⟩

lemma one0_apply (x : SpacetimeN 0) : one0.1 x = 1 := by
  show schwartzProdOfCpt 0 1 (fun k ↦ Fin.elim0 k) one_pos (fun k ↦ Fin.elim0 k) x = 1
  rw [schwartzProdOfCpt_apply]
  exact Fin.prod_univ_zero _

lemma one0_sep : IsOffDiagWithSep 0 1 1 one0.1 :=
  ⟨one_pos, one_pos, fun _ _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩

/-- At the order zero the space of the points is one point, and there every seminorm
`sup_x ‖x‖^q ‖D^q F(x)‖` with `q ≥ 1` vanishes. -/
lemma seminorm_order_zero {q : ℕ} (hq : q ≠ 0) (F : SchwartzMap (SpacetimeN 0) ℂ) :
    SchwartzMap.seminorm ℂ q q F = 0 := by
  apply le_antisymm _ (apply_nonneg _ _)
  refine SchwartzMap.seminorm_le_bound ℂ q q F le_rfl fun x ↦ ?_
  have hx : x = 0 := Subsingleton.elim x 0
  rw [hx, norm_zero, zero_pow hq, zero_mul]

/-- The seminorm of the indices `(0, 0)` is the sup norm. -/
lemma seminorm00_le {n : ℕ} (F : SchwartzMap (SpacetimeN n) ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : SpacetimeN n, ‖F x‖ ≤ B) : SchwartzMap.seminorm ℂ 0 0 F ≤ B := by
  refine SchwartzMap.seminorm_le_bound ℂ 0 0 F hB0 fun x ↦ ?_
  rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
  exact hB x

lemma norm_le_seminorm00 {n : ℕ} (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    ‖F x‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := by
  have h := SchwartzMap.le_seminorm ℂ 0 0 F x
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h

lemma sep_mono {n : ℕ} {δ R R' : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (h : IsOffDiagWithSep n δ R F) (hRR : R ≤ R') : IsOffDiagWithSep n δ R' F := by
  obtain ⟨hδ, hR, hsep⟩ := h
  refine ⟨hδ, lt_of_lt_of_le hR hRR, fun x hx ↦ ?_⟩
  obtain ⟨hb, hs⟩ := hsep x hx
  refine ⟨fun i ↦ (hb i).trans ?_, hs⟩
  nlinarith

/-- A translate has the same separation. -/
lemma sep_shift {n : ℕ} {δ R : ℝ} (a : Spacetime4) {F : SchwartzMap (SpacetimeN n) ℂ}
    (h : IsOffDiagWithSep n δ R F) :
    IsOffDiagWithSep n δ (2 * R + euclidNormSq4 a + 1) (schwartzShiftN n a F) := by
  obtain ⟨hδ, hR, hsep⟩ := h
  have ha0 : 0 ≤ euclidNormSq4 a := euclidNormSq4_nonneg a
  refine ⟨hδ, by positivity, fun x hx ↦ ?_⟩
  have hy : F (x - fun _ : Fin n ↦ a) ≠ 0 := hx
  obtain ⟨hb, hs⟩ := hsep (x - fun _ : Fin n ↦ a) hy
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have htri : euclidNormSq4 (x i) ≤ 2 * euclidNormSq4 (x i - a) + 2 * euclidNormSq4 a := by
      calc euclidNormSq4 (x i)
          = euclidNormSq4 ((x i - a) + a) := by rw [sub_add_cancel]
        _ ≤ 2 * euclidNormSq4 (x i - a) + 2 * euclidNormSq4 a :=
            euclidNormSq4_add_le_two_mul (x i - a) a
    have hbi : euclidNormSq4 (x i - a) ≤ R ^ 2 := hb i
    have hsq : 2 * R ^ 2 + 2 * euclidNormSq4 a ≤ (2 * R + euclidNormSq4 a + 1) ^ 2 := by
      nlinarith [sq_nonneg (euclidNormSq4 a - 1)]
    linarith
  · have hdiff : (x i - a) - (x j - a) = x i - x j := sub_sub_sub_cancel_right (x i) (x j) a
    have hsi := hs i j hij
    change δ ^ 2 ≤ euclidNormSq4 ((x i - a) - (x j - a)) at hsi
    rwa [hdiff] at hsi

lemma sep_add {n : ℕ} {δ R : ℝ} {F₁ F₂ : SchwartzMap (SpacetimeN n) ℂ}
    (h₁ : IsOffDiagWithSep n δ R F₁) (h₂ : IsOffDiagWithSep n δ R F₂) :
    IsOffDiagWithSep n δ R (F₁ + F₂) := by
  refine ⟨h₁.1, h₁.2.1, fun x hx ↦ ?_⟩
  by_cases h1 : F₁ x = 0
  · refine h₂.2.2 x fun h2 ↦ hx ?_
    change F₁ x + F₂ x = 0
    rw [h1, h2, add_zero]
  · exact h₁.2.2 x h1

/-- The vector of the length `2 R + 1` along the axis `0`. -/
def farVec (R : ℝ) : Spacetime4 := fun μ ↦ if μ = 0 then 2 * R + 1 else 0

lemma farVec_zero (R : ℝ) : farVec R 0 = 2 * R + 1 := by
  unfold farVec
  simp

/-- The supports of `F` and of its translate by `farVec R` are disjoint, when `F` is supported
in the radius `R` and has at least one point. -/
lemma disjoint_shift {n : ℕ} (hn : 0 < n) {δ R : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (h : IsOffDiagWithSep n δ R F) (x : SpacetimeN n) :
    F x = 0 ∨ F (x - fun _ : Fin n ↦ farVec R) = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨_, hR, hsep⟩ := h
  have hb1 := (hsep x h1).1 ⟨0, hn⟩
  have hb2 := (hsep (x - fun _ : Fin n ↦ farVec R) h2).1 ⟨0, hn⟩
  have hc1 : (x ⟨0, hn⟩ 0) ^ 2 ≤ R ^ 2 :=
    le_trans (Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x ⟨0, hn⟩ ν)) (Finset.mem_univ 0)) hb1
  have hc2 : (x ⟨0, hn⟩ 0 - (2 * R + 1)) ^ 2 ≤ R ^ 2 := by
    have h3 : ((x - fun _ : Fin n ↦ farVec R) ⟨0, hn⟩ 0) ^ 2 ≤ R ^ 2 :=
      le_trans (Finset.single_le_sum
        (fun ν _ ↦ sq_nonneg ((x - fun _ : Fin n ↦ farVec R) ⟨0, hn⟩ ν)) (Finset.mem_univ 0)) hb2
    have h4 : (x - fun _ : Fin n ↦ farVec R) ⟨0, hn⟩ 0 = x ⟨0, hn⟩ 0 - (2 * R + 1) := by
      show x ⟨0, hn⟩ 0 - farVec R 0 = _
      rw [farVec_zero]
    rwa [h4] at h3
  have ha1 := abs_le_of_sq_le_sq' hc1 hR.le
  have ha2 := abs_le_of_sq_le_sq' hc2 hR.le
  linarith [ha1.2, ha2.1]

/-- The sum of `F` and of its far translate has the separation of `F`. -/
lemma sep_add_shift {n : ℕ} {δ R : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (h : IsOffDiagWithSep n δ R F) :
    IsOffDiagWithSep n δ (2 * R + euclidNormSq4 (farVec R) + 1)
      (F + schwartzShiftN n (farVec R) F) := by
  have h2 := sep_shift (farVec R) h
  have hR := h.2.1
  have ha0 : 0 ≤ euclidNormSq4 (farVec R) := euclidNormSq4_nonneg _
  exact sep_add (sep_mono h (by linarith)) h2

/-- The sum of `F` and of its far translate has the sup norm of `F`. -/
lemma norm_add_shift_le {n : ℕ} (hn : 0 < n) {δ R : ℝ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (h : IsOffDiagWithSep n δ R F) {B : ℝ} (hB : ∀ x : SpacetimeN n, ‖F x‖ ≤ B)
    (x : SpacetimeN n) : ‖(F + schwartzShiftN n (farVec R) F) x‖ ≤ B := by
  have hval : (F + schwartzShiftN n (farVec R) F) x =
      F x + F (x - fun _ : Fin n ↦ farVec R) := rfl
  rw [hval]
  rcases disjoint_shift hn h x with h0 | h0
  · rw [h0, zero_add]
    exact hB _
  · rw [h0, add_zero]
    exact hB _

/-! ## Part 2. The temperedness field as first written -/

/-- **THE TEMPEREDNESS FIELD AS FIRST WRITTEN**: one seminorm `(q, q)` at every order, and no
dependence on the radius of the support. -/
def FirstWrittenTempered (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) (C : ℝ) (q : ℕ) :
    Prop :=
  ∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n), IsOffDiagWithSep n δ R F.1 →
    ‖S n F‖ ≤ C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
      SchwartzMap.seminorm ℂ q q F.1

section Tempered

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {C : ℝ} {q : ℕ}

/-- The one seminorm of the first-written field is the sup norm: `q = 0`, by the order zero. -/
theorem firstWritten_q_eq_zero (h0 : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0)
    (hT : FirstWrittenTempered S C q) : q = 0 := by
  by_contra hq
  have h := hT 0 1 1 one0 one0_sep
  rw [h0 one0, one0_apply, seminorm_order_zero hq, mul_zero, norm_one] at h
  exact absurd h (by norm_num)

/-- The first-written field is a bound by the sup norm, whatever the radius of the support. -/
theorem firstWritten_norm_le_sup (hC : 0 < C)
    (h0 : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0)
    (hT : FirstWrittenTempered S C q) (n : ℕ) {δ R : ℝ}
    (F : OffDiagSchwartzSubmodule n) (hsep : IsOffDiagWithSep n δ R F.1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : SpacetimeN n, ‖F.1 x‖ ≤ B) :
    ‖S n F‖ ≤ C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) * B := by
  have h := hT n δ R F hsep
  rw [firstWritten_q_eq_zero h0 hT] at h
  have hK : 0 ≤ C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
    have hδ : 0 < δ := hsep.1
    have h1 : 0 ≤ δ ^ (-(4 * (n : ℤ) + 3)) := (zpow_pos hδ _).le
    have h2 : 0 ≤ C ^ n := pow_nonneg hC.le n
    positivity
  exact le_trans h (mul_le_mul_of_nonneg_left (seminorm00_le F.1 hB0 hB) hK)

/-- One doubling: the sum of `F` and of a translate has twice the value. -/
theorem firstWritten_double
    (hshift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagShiftN n a F) = S n F)
    (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    S n (F + offDiagShiftN n a F) = 2 * S n F := by
  rw [map_add, hshift]
  ring

/-- **UNDER THE FIRST-WRITTEN FIELD THE FUNCTIONALS OF EVERY ORDER `n ≥ 1` VANISH.** -/
theorem firstWritten_schwinger_eq_zero (hC : 0 < C)
    (h0 : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0)
    (hT : FirstWrittenTempered S C q)
    (hshift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagShiftN n a F) = S n F)
    {n : ℕ} (hn : 0 < n) (F : OffDiagSchwartzSubmodule n) : S n F = 0 := by
  obtain ⟨δ, R, hsep⟩ := F.2
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = SchwartzMap.seminorm ℂ 0 0 F.1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    exact apply_nonneg _ _
  have hB : ∀ x : SpacetimeN n, ‖F.1 x‖ ≤ B := fun x ↦ by
    rw [hBdef]
    exact norm_le_seminorm00 F.1 x
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = C ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, ∃ (Fk : OffDiagSchwartzSubmodule n) (Rk : ℝ),
      IsOffDiagWithSep n δ Rk Fk.1 ∧ (∀ x : SpacetimeN n, ‖Fk.1 x‖ ≤ B) ∧
        S n Fk = (2 : ℂ) ^ k * S n F := by
    intro k
    induction k with
    | zero => exact ⟨F, R, hsep, hB, by simp⟩
    | succ k ih =>
      obtain ⟨Fk, Rk, hsk, hBk, hval⟩ := ih
      refine ⟨Fk + offDiagShiftN n (farVec Rk) Fk, 2 * Rk + euclidNormSq4 (farVec Rk) + 1,
        sep_add_shift hsk, fun x ↦ norm_add_shift_le hn hsk hBk x, ?_⟩
      rw [firstWritten_double hshift, hval, pow_succ]
      ring
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ k * ‖S n F‖ ≤ K * B := by
    intro k
    obtain ⟨Fk, Rk, hsk, hBk, hval⟩ := hk k
    have h := firstWritten_norm_le_sup hC h0 hT n Fk hsk hB0 hBk
    rw [hval, norm_mul, norm_pow, Complex.norm_ofNat, ← hKdef] at h
    exact h
  by_contra hne
  have hpos : 0 < ‖S n F‖ := norm_pos_iff.mpr hne
  obtain ⟨k, hk2⟩ := pow_unbounded_of_one_lt (K * B / ‖S n F‖) (by norm_num : (1 : ℝ) < 2)
  have h1 := hbound k
  have h2 : K * B < (2 : ℝ) ^ k * ‖S n F‖ := by
    rwa [div_lt_iff₀ hpos] at hk2
  linarith

/-- **UNDER THE FIRST-WRITTEN FIELD THERE IS NO POSITIVE VARIANCE**: the statement of the field
`hPos_variance` is false. -/
theorem firstWritten_no_variance (hC : 0 < C)
    (h0 : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0)
    (hT : FirstWrittenTempered S C q)
    (hshift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagShiftN n a F) = S n F) :
    ¬ ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
      (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
          ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
            (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2 := by
  rintro ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩
  rw [firstWritten_schwinger_eq_zero hC h0 hT hshift (by norm_num : 0 < 2),
    firstWritten_schwinger_eq_zero hC h0 hT hshift (by norm_num : 0 < 1)] at hpos
  simp at hpos

end Tempered

/-! ## Part 3. The two-point identity as first written -/

lemma conj_bdd {R : ℝ} {f : SchwartzMap Spacetime4 ℂ}
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ v : Spacetime4, schwartzConj4 f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
  fun v hv ↦ hf v fun h0 ↦ hv (by rw [schwartzConj4_apply, h0, star_zero])

lemma pair_bdd {R : ℝ} {h g : SchwartzMap Spacetime4 ℂ}
    (hh : ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ k : Fin 2, ∀ v : Spacetime4, (![h, g] k) v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  intro k v hv
  fin_cases k
  · exact hh v hv
  · exact hg v hv

lemma smul_bdd {R : ℝ} (c : ℂ) {f : SchwartzMap Spacetime4 ℂ}
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ v : Spacetime4, (c • f) v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 :=
  fun v hv ↦ hf v fun h0 ↦ hv (by show c • f v = 0; rw [h0, smul_zero])

lemma prod1_apply (R : ℝ) (hR : 0 < R) (h : SchwartzMap Spacetime4 ℂ)
    (hb : ∀ _ : Fin 1, ∀ v : Spacetime4, h v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) (x : SpacetimeN 1) :
    schwartzProdOfCpt 1 R (fun _ ↦ h) hR hb x = h (x 0) := by
  rw [schwartzProdOfCpt_apply]
  exact Fin.prod_univ_one _

lemma prod2_apply (R : ℝ) (hR : 0 < R) (h g : SchwartzMap Spacetime4 ℂ)
    (hb : ∀ k : Fin 2, ∀ v : Spacetime4, (![h, g] k) v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (x : SpacetimeN 2) :
    schwartzProdOfCpt 2 R ![h, g] hR hb x = h (x 0) * g (x 1) := by
  rw [schwartzProdOfCpt_apply, Fin.prod_univ_two]
  rfl

section TwoPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **THE TWO-POINT IDENTITY AS FIRST WRITTEN**: the conjugate of `f` on the state side too. -/
def FirstWrittenTwoPoint (wS : SchwartzMap (SpacetimeN 1) ℂ →ₗ[ℂ] H)
    (W2 : SchwartzMap (SpacetimeN 2) ℂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (f g : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪wS (schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 f) hR (fun _ ↦ conj_bdd hf)),
      wS (schwartzProdOfCpt 1 R (fun _ ↦ g) hR (fun _ ↦ hg))⟫_ℂ =
    W2 (schwartzProdOfCpt 2 R ![schwartzConj4 f, g] hR (pair_bdd (conj_bdd hf) hg))

variable {wS : SchwartzMap (SpacetimeN 1) ℂ →ₗ[ℂ] H} {W2 : SchwartzMap (SpacetimeN 2) ℂ →ₗ[ℂ] ℂ}

/-- Under the first-written identity the inner product on its left side vanishes: its left
side is linear in `f` and its right side antilinear. -/
theorem firstWritten_twoPoint_inner_zero (h2 : FirstWrittenTwoPoint wS W2)
    (R : ℝ) (hR : 0 < R) (f g : SchwartzMap Spacetime4 ℂ)
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪wS (schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 f) hR (fun _ ↦ conj_bdd hf)),
      wS (schwartzProdOfCpt 1 R (fun _ ↦ g) hR (fun _ ↦ hg))⟫_ℂ = 0 := by
  have hA := h2 R hR f g hf hg
  have hB := h2 R hR (Complex.I • f) g (smul_bdd Complex.I hf) hg
  have e1 : schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 (Complex.I • f)) hR
      (fun _ ↦ conj_bdd (smul_bdd Complex.I hf)) =
      (-Complex.I) • schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 f) hR
        (fun _ ↦ conj_bdd hf) := by
    ext x
    rw [prod1_apply]
    show star (Complex.I • f (x 0)) = (-Complex.I) •
      (schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 f) hR (fun _ ↦ conj_bdd hf)) x
    rw [prod1_apply, schwartzConj4_apply, smul_eq_mul, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I]
  have e2 : schwartzProdOfCpt 2 R ![schwartzConj4 (Complex.I • f), g] hR
      (pair_bdd (conj_bdd (smul_bdd Complex.I hf)) hg) =
      (-Complex.I) • schwartzProdOfCpt 2 R ![schwartzConj4 f, g] hR
        (pair_bdd (conj_bdd hf) hg) := by
    ext x
    rw [prod2_apply]
    show star (Complex.I • f (x 0)) * g (x 1) = (-Complex.I) •
      (schwartzProdOfCpt 2 R ![schwartzConj4 f, g] hR (pair_bdd (conj_bdd hf) hg)) x
    rw [prod2_apply, schwartzConj4_apply, smul_eq_mul, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I]
    ring
  rw [e1, e2, map_smul, map_smul, inner_smul_left, smul_eq_mul, ← hA] at hB
  have hconj : (starRingEnd ℂ) (-Complex.I) = Complex.I := by
    rw [map_neg, Complex.conj_I, neg_neg]
  rw [hconj] at hB
  have h3 : (2 * Complex.I) *
      ⟪wS (schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 f) hR (fun _ ↦ conj_bdd hf)),
        wS (schwartzProdOfCpt 1 R (fun _ ↦ g) hR (fun _ ↦ hg))⟫_ℂ = 0 := by
    linear_combination hB
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h (by simp)
  · exact h

/-- **UNDER THE FIRST-WRITTEN IDENTITY EVERY ONE-POINT STATE OF COMPACT SUPPORT VANISHES.** -/
theorem firstWritten_twoPoint_state_eq_zero (h2 : FirstWrittenTwoPoint wS W2)
    (R : ℝ) (hR : 0 < R) (g : SchwartzMap Spacetime4 ℂ)
    (hg : ∀ v : Spacetime4, g v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    wS (schwartzProdOfCpt 1 R (fun _ ↦ g) hR (fun _ ↦ hg)) = 0 := by
  have h := firstWritten_twoPoint_inner_zero h2 R hR (schwartzConj4 g) g (conj_bdd hg) hg
  have e : schwartzProdOfCpt 1 R (fun _ ↦ schwartzConj4 (schwartzConj4 g)) hR
      (fun _ ↦ conj_bdd (conj_bdd hg)) =
      schwartzProdOfCpt 1 R (fun _ ↦ g) hR (fun _ ↦ hg) := by
    ext x
    rw [prod1_apply, prod1_apply, schwartzConj4_apply, schwartzConj4_apply, star_star]
  rw [e] at h
  exact inner_self_eq_zero.mp h

end TwoPoint

/-! ## Part 4. The covariance as first written -/

lemma lorentz_one_mat : (1 : ProperOrthochronousLorentz4).mat = 1 := rfl

lemma poincare_mk_mul (a b : Spacetime4) (Λ₁ Λ₂ : ProperOrthochronousLorentz4) :
    (⟨a, Λ₁⟩ : PoincareProper4D) * ⟨b, Λ₂⟩ = ⟨a + Matrix.mulVec Λ₁.mat b, Λ₁ * Λ₂⟩ := rfl

lemma poincare_one : (1 : PoincareProper4D) = ⟨0, 1⟩ := rfl

/-- The identity of the test functions behind the first-written covariance. -/
lemma shift_lorentz_identity (r : ℕ) (Λ : ProperOrthochronousLorentz4) (b : Spacetime4)
    (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzShiftN r 0 (schwartzLorentzN r Λ
      (schwartzShiftN r (Matrix.mulVec Λ.mat b) (schwartzLorentzN r 1 F))) =
    schwartzShiftN r b (schwartzLorentzN r Λ F) := by
  ext x
  show F (lorentzEquivN r 1 (lorentzEquivN r Λ (x - fun _ : Fin r ↦ (0 : Spacetime4)) -
      fun _ : Fin r ↦ Matrix.mulVec Λ.mat b)) =
    F (lorentzEquivN r Λ (x - fun _ : Fin r ↦ b))
  congr 1
  funext k
  show Matrix.mulVec (1 : ProperOrthochronousLorentz4).mat
      (Matrix.mulVec Λ.mat (x k - (0 : Spacetime4)) - Matrix.mulVec Λ.mat b) =
    Matrix.mulVec Λ.mat (x k - b)
  rw [lorentz_one_mat, Matrix.one_mulVec, sub_zero, Matrix.mulVec_sub]

section Covariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **THE COVARIANCE AS FIRST WRITTEN**: the test function composed with `Λ`, not with its
inverse. -/
def FirstWrittenCovariance (U : PoincareProper4D → (H →L[ℂ] H))
    (wS : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] H) : Prop :=
  ∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN r) ℂ),
    U ⟨a, Λ⟩ (wS r F) = wS r (schwartzShiftN r a (schwartzLorentzN r Λ F))

variable {U : PoincareProper4D → (H →L[ℂ] H)}
  {wS : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] H}

/-- **UNDER THE FIRST-WRITTEN COVARIANCE THE TRANSLATIONS BY `b` AND BY `Λ(Λ b)` COINCIDE**, for
every Lorentz transformation `Λ` and every vector `b`. -/
theorem firstWritten_covariance_translation
    (hone : U 1 = ContinuousLinearMap.id ℂ H)
    (hmul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hdense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wS r)) : Set H))
    (hcov : FirstWrittenCovariance U wS)
    (Λ : ProperOrthochronousLorentz4) (b : Spacetime4) :
    U ⟨b, 1⟩ = U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), 1⟩ := by
  -- on the states
  have hstate : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), Λ⟩ (wS r F) = U ⟨b, Λ⟩ (wS r F) := by
    intro r F
    have hprod : (⟨0, Λ⟩ : PoincareProper4D) * ⟨Matrix.mulVec Λ.mat b, 1⟩ =
        ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), Λ⟩ := by
      rw [poincare_mk_mul, zero_add, mul_one]
    rw [← hprod, hmul, ContinuousLinearMap.comp_apply, hcov, hcov, shift_lorentz_identity,
      ← hcov]
  -- on the whole space
  have hop : U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), Λ⟩ = U ⟨b, Λ⟩ := by
    refine ContinuousLinearMap.ext_on hdense ?_
    intro ψ hψ
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hψ
    obtain ⟨F, rfl⟩ := hr
    exact hstate r F
  -- the Lorentz factor is removed
  have hsplit : ∀ c : Spacetime4, U ⟨c, Λ⟩ = (U ⟨c, 1⟩).comp (U ⟨0, Λ⟩) := by
    intro c
    rw [← hmul, poincare_mk_mul, lorentz_one_mat, Matrix.one_mulVec, add_zero, one_mul]
  have hinv : (U ⟨0, Λ⟩).comp (U ⟨0, Λ⁻¹⟩) = ContinuousLinearMap.id ℂ H := by
    rw [← hmul, poincare_mk_mul, Matrix.mulVec_zero, add_zero, mul_inv_cancel, ← poincare_one,
      hone]
  rw [hsplit (Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b)), hsplit b] at hop
  calc U ⟨b, 1⟩ = (U ⟨b, 1⟩).comp ((U ⟨0, Λ⟩).comp (U ⟨0, Λ⁻¹⟩)) := by
        rw [hinv, ContinuousLinearMap.comp_id]
    _ = ((U ⟨b, 1⟩).comp (U ⟨0, Λ⟩)).comp (U ⟨0, Λ⁻¹⟩) :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = ((U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), 1⟩).comp (U ⟨0, Λ⟩)).comp
          (U ⟨0, Λ⁻¹⟩) := by rw [hop]
    _ = (U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), 1⟩).comp
          ((U ⟨0, Λ⟩).comp (U ⟨0, Λ⁻¹⟩)) := ContinuousLinearMap.comp_assoc _ _ _
    _ = U ⟨Matrix.mulVec Λ.mat (Matrix.mulVec Λ.mat b), 1⟩ := by
        rw [hinv, ContinuousLinearMap.comp_id]

/-- The vector `(t, 0, 0, 0)`. -/
def timeVec (t : ℝ) : Spacetime4 := fun μ ↦ if μ = 0 then t else 0

/-- The vector whose image under the boost of rapidity `1`, minus itself, is `(t, 0, 0, 0)`. -/
def preTime (t : ℝ) : Spacetime4 := fun μ ↦
  if μ = 0 then -t / 2 else if μ = 1 then t * Real.sinh 1 / (2 * (Real.cosh 1 - 1)) else 0

lemma boost_preTime (t : ℝ) :
    Matrix.mulVec (boost01 (1 / 2)).mat (Matrix.mulVec (boost01 (1 / 2)).mat (preTime t)) =
      preTime t + timeVec t := by
  have hmat : (boost01 (1 / 2)).mat = boost01Mat (1 / 2) := rfl
  have hk : (1 : ℝ) < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  have hk0 : Real.cosh 1 - 1 ≠ 0 := by linarith
  have hsq : Real.cosh 1 ^ 2 = Real.sinh 1 ^ 2 + 1 := Real.cosh_sq 1
  rw [hmat, Matrix.mulVec_mulVec, ← boost01Mat_add]
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h1]
  have hA : Real.sinh 1 * (t * Real.sinh 1 / (2 * (Real.cosh 1 - 1))) =
      t * (Real.cosh 1 + 1) / 2 := by
    rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero two_ne_zero hk0) two_ne_zero]
    linear_combination (-2 * t) * hsq
  funext μ
  fin_cases μ
  · simp [boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, preTime, timeVec]
    linear_combination hA
  · simp [boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, preTime, timeVec]
    field_simp
    ring
  · simp [boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, preTime, timeVec]
  · simp [boost01Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, preTime, timeVec]

/-- **UNDER THE FIRST-WRITTEN COVARIANCE EVERY TIME TRANSLATION IS THE IDENTITY.** -/
theorem firstWritten_covariance_time_static
    (hone : U 1 = ContinuousLinearMap.id ℂ H)
    (hmul : ∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂))
    (hdense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wS r)) : Set H))
    (hcov : FirstWrittenCovariance U wS) (t : ℝ) :
    U ⟨timeVec t, 1⟩ = ContinuousLinearMap.id ℂ H := by
  have h := firstWritten_covariance_translation hone hmul hdense hcov (boost01 (1 / 2))
    (preTime t)
  rw [boost_preTime] at h
  have hsum : (⟨preTime t + timeVec t, 1⟩ : PoincareProper4D) =
      ⟨preTime t, 1⟩ * ⟨timeVec t, 1⟩ := by
    rw [poincare_mk_mul, lorentz_one_mat, Matrix.one_mulVec, mul_one]
  have hneg : (U ⟨-preTime t, 1⟩).comp (U ⟨preTime t, 1⟩) = ContinuousLinearMap.id ℂ H := by
    rw [← hmul, poincare_mk_mul, lorentz_one_mat, Matrix.one_mulVec, neg_add_cancel, mul_one,
      ← poincare_one, hone]
  rw [hsum, hmul] at h
  calc U ⟨timeVec t, 1⟩
      = ((U ⟨-preTime t, 1⟩).comp (U ⟨preTime t, 1⟩)).comp (U ⟨timeVec t, 1⟩) := by
        rw [hneg, ContinuousLinearMap.id_comp]
    _ = (U ⟨-preTime t, 1⟩).comp ((U ⟨preTime t, 1⟩).comp (U ⟨timeVec t, 1⟩)) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = (U ⟨-preTime t, 1⟩).comp (U ⟨preTime t, 1⟩) := by rw [← h]
    _ = ContinuousLinearMap.id ℂ H := hneg

end Covariance

end

end Aperanton.ClaySpecFirstWritten4D

#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_q_eq_zero
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_schwinger_eq_zero
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_no_variance
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_twoPoint_inner_zero
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_twoPoint_state_eq_zero
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_covariance_translation
#print axioms Aperanton.ClaySpecFirstWritten4D.firstWritten_covariance_time_static
