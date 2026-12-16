/-
  Aperanton/BSDHeegnerKolyvaginCanonicalHeight.lean — ΕΞΑΣΤΥΛΟΝ (`hexastylon`), Lane 3 Module 2:
    Gross–Zagier Heegner Height Bridge & `r_an ≥ 2` Vanishing (`BSD-5`), Kolyvagin Telescoping
    Derivative Operator in `ℤ[X]` (`BSD-6`), Cassels–Tate Alternating Lagrangian Squareness `|Ш| = m²`
    (`BSD-7`), and Unconditional Tate Telescoping Canonical Height `neronTateHeight` (`BSD-8`).

  Serves: `DOCS/III-HEXASTYLON-...-PREREGISTRATION.md` (`8183d036a5`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
module

public import Mathlib
public import Aperanton.ClayMillenniumSpecBSD
public import Aperanton.PopaZagierCones
public import Aperanton.ReductionOfPoints

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option autoImplicit false

@[expose] public section

namespace Aperanton.BSDHeegnerKolyvaginCanonicalHeight

open Filter Topology Polynomial Finset

/-! ## Micro-Step BSD-5. Gross–Zagier Height Equivalence & `r_an ≥ 2` Heegner Torsion Collapse -/

/-- **Micro-Step BSD-5 (`gross_zagier_height_iff_and_higher_rank_vanishing`):**
    Under the Gross–Zagier formula `L'_EK = (Ω_EK * u_K^2 / (c_Manin^2 * √(-D))) * h_hat_yK`
    with `D < 0`, `0 < Ω_EK`, `u_K ≠ 0`, `c_Manin ≠ 0`, and `0 ≤ h_hat_yK`:
    1. `L'_EK ≠ 0 ↔ 0 < h_hat_yK` (`y_K ∈ E(K)` has infinite order iff `L'(E/K, 1) ≠ 0`);
    2. Whenever `L'_EK = L'_E * L_ED` and `L'_E = 0` (`ord_{s=1} L(E, s) ≥ 2`), `h_hat_yK = 0`
       (forcing `y_K` to be torsion and isolating `r_an ≥ 2` as the exact open BSD frontier!). -/
theorem gross_zagier_height_iff_and_higher_rank_vanishing
    {D : ℤ} (hD : D < 0)
    {Ω_EK u_K c_Manin h_hat_yK L'_EK : ℝ}
    (hΩ : 0 < Ω_EK) (hu : u_K ≠ 0) (hc : c_Manin ≠ 0) (hh_nn : 0 ≤ h_hat_yK)
    (hGZ : L'_EK = (Ω_EK * u_K ^ 2 / (c_Manin ^ 2 * Real.sqrt (-(D : ℝ)))) * h_hat_yK) :
    (L'_EK ≠ 0 ↔ 0 < h_hat_yK) ∧
    (∀ L'_E L_ED : ℝ, L'_EK = L'_E * L_ED → L'_E = 0 → h_hat_yK = 0) := by
  have hD_pos : (0 : ℝ) < -(D : ℝ) := by
    have : (D : ℝ) < 0 := by exact_mod_cast hD
    linarith
  have hsqrt_pos : 0 < Real.sqrt (-(D : ℝ)) := Real.sqrt_pos.mpr hD_pos
  have hu2_pos : 0 < u_K ^ 2 := sq_pos_of_ne_zero hu
  have hc2_pos : 0 < c_Manin ^ 2 := sq_pos_of_ne_zero hc
  have hpref_pos : 0 < Ω_EK * u_K ^ 2 / (c_Manin ^ 2 * Real.sqrt (-(D : ℝ))) := by positivity
  refine ⟨⟨fun hne ↦ ?_, fun hpos ↦ ?_⟩, fun L'_E L_ED hprod h0 ↦ ?_⟩
  · rw [hGZ] at hne
    have hh_ne : h_hat_yK ≠ 0 := fun hz ↦ hne (by rw [hz, mul_zero])
    exact lt_of_le_of_ne hh_nn hh_ne.symm
  · rw [hGZ]
    exact (mul_pos hpref_pos hpos).ne'
  · have hL0 : L'_EK = 0 := by rw [hprod, h0, zero_mul]
    rw [hGZ] at hL0
    exact (mul_eq_zero.mp hL0).resolve_left hpref_pos.ne'

/-! ## Micro-Step BSD-6. Kolyvagin's Telescoping Derivative Operator Identity in `ℤ[X]` -/

/-- Kolyvagin derivative polynomial `D_ℓ(X) = ∑_{i < ℓ} i X^i ∈ ℤ[X]`. -/
noncomputable def kolyvaginDerivPoly (ℓ : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range ℓ, C (i : ℤ) * X ^ i

/-- Norm polynomial `N_ℓ(X) = ∑_{i < ℓ} X^i ∈ ℤ[X]`. -/
noncomputable def kolyvaginNormPoly (ℓ : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range ℓ, X ^ i

/-- **Micro-Step BSD-6 (`kolyvagin_telescoping_identity`):**
    For every `ℓ : ℕ`, `(X - 1) * D_ℓ(X) + N_ℓ(X) - C ℓ = (C ℓ - 1) * (X^ℓ - 1)` in `ℤ[X]`, and hence
    `(X^ℓ - 1) ∣ (X - 1) * D_ℓ(X) + N_ℓ(X) - C ℓ` (certifying `(σ_ℓ - 1) D_ℓ = ℓ - N_ℓ` in `ℤ[Gal(K[ℓ]/K)]`). -/
theorem kolyvagin_telescoping_identity (ℓ : ℕ) :
    (X - 1) * kolyvaginDerivPoly ℓ + kolyvaginNormPoly ℓ - C (ℓ : ℤ) =
      (C (ℓ : ℤ) - 1) * (X ^ ℓ - 1) ∧
    (X ^ ℓ - 1 : ℤ[X]) ∣ (X - 1) * kolyvaginDerivPoly ℓ + kolyvaginNormPoly ℓ - C (ℓ : ℤ) := by
  have hid : (X - 1) * kolyvaginDerivPoly ℓ + kolyvaginNormPoly ℓ - C (ℓ : ℤ) =
      (C (ℓ : ℤ) - 1) * (X ^ ℓ - 1) := by
    induction ℓ with
    | zero => simp [kolyvaginDerivPoly, kolyvaginNormPoly]
    | succ m ih =>
      unfold kolyvaginDerivPoly kolyvaginNormPoly at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast
      simp only [map_add, map_one, pow_succ]
      linear_combination ih
  exact ⟨hid, ⟨C (ℓ : ℤ) - 1, by rw [hid]; ring⟩⟩

/-! ## Micro-Step BSD-7. Cassels–Tate Alternating Pairing Lagrangian Squareness (`|Ш| = m²`) -/

/-- **Micro-Step BSD-7 (`cassels_tate_lagrangian_card_eq_sq`):**
    If a finite abelian group `S` (`Ш(E/ℚ)`) admits a maximal isotropic subgroup `I : AddSubgroup S`
    whose Cassels–Tate quotient duality identifies `Fintype.card (S ⧸ I) = Fintype.card I`, then
    `Fintype.card S = (Fintype.card I) ^ 2` (perfect integer square!). -/
theorem cassels_tate_lagrangian_card_eq_sq
    {S : Type*} [AddCommGroup S] [Fintype S]
    (I : AddSubgroup S) [Fintype I] [Fintype (S ⧸ I)]
    (h_self_dual : Fintype.card (S ⧸ I) = Fintype.card I) :
    Fintype.card S = (Fintype.card I) ^ 2 := by
  have hlag : I.index * Nat.card I = Nat.card S := AddSubgroup.index_mul_card I
  have hidx : I.index = Fintype.card (S ⧸ I) := by
    change Nat.card (S ⧸ I) = Fintype.card (S ⧸ I)
    exact Nat.card_eq_fintype_card
  rw [hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h_self_dual, ← sq] at hlag
  exact hlag.symm

/-! ## Micro-Step BSD-8. Unconditional Tate Telescoping Canonical Height Construction -/

/-- Tate's `k`-th dyadic height sequence `(1 / 4)^k * h((2^k) • x)`. -/
noncomputable def tateHeightSeq {P : Type*} [AddCommGroup P] (h : P → ℝ) (x : P) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ k * h ((2 ^ k) • x)

/-- Single telescoping step difference `tateHeightSeq h x (k + 1) - tateHeightSeq h x k`. -/
noncomputable def tateHeightStep {P : Type*} [AddCommGroup P] (h : P → ℝ) (x : P) (k : ℕ) : ℝ :=
  tateHeightSeq h x (k + 1) - tateHeightSeq h x k

/-- Global Néron–Tate canonical height `ĥ(x) = h(x) + ∑' k, (4^{-(k+1)} h([2^{k+1}]x) - 4^{-k} h([2^k]x))`. -/
noncomputable def neronTateHeight {P : Type*} [AddCommGroup P] (h : P → ℝ) (x : P) : ℝ :=
  h x + ∑' k : ℕ, tateHeightStep h x k

/-- **Micro-Step BSD-8 (`neronTateHeight_properties`):**
    For ANY `AddCommGroup P` and naive height `h : P → ℝ` with bounded doubling defect
    `∀ x, |h ((2 : ℕ) • x) - 4 * h x| ≤ C` (`0 ≤ C`):
    1. `Tendsto (tateHeightSeq h x) atTop (𝓝 (neronTateHeight h x))`;
    2. Exact quadratic homogeneity: `neronTateHeight h ((2 : ℕ) • x) = 4 * neronTateHeight h x`;
    3. Uniform naive-to-canonical bound: `|neronTateHeight h x - h x| ≤ C / 3`. -/
theorem neronTateHeight_properties
    {P : Type*} [AddCommGroup P] (h : P → ℝ) {C : ℝ} (_hC : 0 ≤ C)
    (hbdd : ∀ y : P, |h ((2 : ℕ) • y) - 4 * h y| ≤ C) (x : P) :
    Tendsto (tateHeightSeq h x) atTop (𝓝 (neronTateHeight h x)) ∧
    neronTateHeight h ((2 : ℕ) • x) = 4 * neronTateHeight h x ∧
    |neronTateHeight h x - h x| ≤ C / 3 := by
  have hstep_bd : ∀ y : P, ∀ k : ℕ, ‖tateHeightStep h y k‖ ≤ (C / 4) * (1 / 4 : ℝ) ^ k := by
    intro y k
    rw [Real.norm_eq_abs]
    unfold tateHeightStep tateHeightSeq
    have hnsmul : (2 ^ (k + 1)) • y = (2 : ℕ) • ((2 ^ k) • y) := by
      rw [pow_succ, mul_nsmul]
    rw [hnsmul]
    have hrew : (1 / 4 : ℝ) ^ (k + 1) * h ((2 : ℕ) • ((2 ^ k) • y)) -
        (1 / 4 : ℝ) ^ k * h ((2 ^ k) • y) =
        (1 / 4 : ℝ) ^ (k + 1) * (h ((2 : ℕ) • ((2 ^ k) • y)) - 4 * h ((2 ^ k) • y)) := by
      rw [pow_succ']
      ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left (hbdd ((2 ^ k) • y)) (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1))
    linarith [show (1 / 4 : ℝ) ^ (k + 1) * C = (C / 4) * (1 / 4 : ℝ) ^ k by rw [pow_succ']; ring]
  have hgeom_sum : Summable (fun k : ℕ ↦ (C / 4) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C / 4)
  have hsum_for : ∀ y : P, Summable (tateHeightStep h y) :=
    fun y ↦ Summable.of_norm_bounded hgeom_sum (hstep_bd y)
  have htele : ∀ y : P, ∀ n : ℕ, h y + (∑ k ∈ Finset.range n, tateHeightStep h y k) = tateHeightSeq h y n := by
    intro y n
    induction n with
    | zero => simp [tateHeightSeq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      unfold tateHeightStep
      ring
  have htend_for : ∀ y : P, Tendsto (tateHeightSeq h y) atTop (𝓝 (neronTateHeight h y)) := by
    intro y
    have hhas := (hsum_for y).hasSum.tendsto_sum_nat
    have hadd := tendsto_const_nhds (x := h y) |>.add hhas
    unfold neronTateHeight
    exact hadd.congr (htele y)
  have htend_x := htend_for x
  have htend_2x := htend_for ((2 : ℕ) • x)
  have hseq_2x : ∀ k : ℕ, tateHeightSeq h ((2 : ℕ) • x) k = 4 * tateHeightSeq h x (k + 1) := by
    intro k
    unfold tateHeightSeq
    have hmul : (2 ^ k) • ((2 : ℕ) • x) = (2 ^ (k + 1)) • x := by
      rw [← mul_nsmul, ← pow_succ']
    rw [hmul, pow_succ']
    ring
  have htend_shift : Tendsto (fun k : ℕ ↦ 4 * tateHeightSeq h x (k + 1)) atTop
      (𝓝 (4 * neronTateHeight h x)) :=
    (tendsto_add_atTop_iff_nat 1 |>.mpr htend_x).const_mul 4
  have hdouble : neronTateHeight h ((2 : ℕ) • x) = 4 * neronTateHeight h x :=
    tendsto_nhds_unique htend_2x (htend_shift.congr fun k ↦ (hseq_2x k).symm)
  have hdiff_le : |neronTateHeight h x - h x| ≤ C / 3 := by
    have hsub : neronTateHeight h x - h x = ∑' k : ℕ, tateHeightStep h x k := by
      unfold neronTateHeight; ring
    rw [hsub, ← Real.norm_eq_abs]
    have hnorm_le : ‖∑' k : ℕ, tateHeightStep h x k‖ ≤ ∑' k : ℕ, (C / 4) * (1 / 4 : ℝ) ^ k :=
      norm_tsum_le_tsum_norm (hsum_for x).norm |>.trans
        (Summable.tsum_le_tsum (hstep_bd x) (hsum_for x).norm hgeom_sum)
    have htsum_eq : (∑' k : ℕ, (C / 4) * (1 / 4 : ℝ) ^ k) = C / 3 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  exact ⟨htend_x, hdouble, hdiff_le⟩

end Aperanton.BSDHeegnerKolyvaginCanonicalHeight
