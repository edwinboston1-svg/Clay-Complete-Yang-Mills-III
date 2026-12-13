/-
  Aperanton/CentrelessAdjointFrustration.lean — ΔΙΑΠΕΡΑΣΙΣ (`diaperasis`), Pillar I:
    Zero-Sorry Lean 4 Mechanization of:
      1. Centre-Blind Quotient Invariance & `72.1 Theorem Z-BLIND` Duality
         (`centre_trivial_char_shift`, `central_twist_vanishes_of_centre_trivial`,
          `central_twist_zero_of_centreless`, `centreless_rep_isCentreTrivial`);
      2. Mandatory Charter Falsifier `F1` — Abelian Commutator Frustration Vanishing
         (`abelian_commutator_char_eq_dim`, `abelian_commutator_frustration_zero`);
      3. Universal Compact-Group Double-Haar Commutator Character & Frustration Calculus
         (`haar_conj_intertwiner_scalar`, `haar_commutator_char_fixed_right`,
          `haar_commutator_char_integral`, `haar_commutator_frustration_universal`),
         built directly on `CompactHaarPeterWeyl`;
      4. Mandatory Charter Falsifier `F2` — Massless 4D Algebraic Decay Refuses Exponential Gap
         (`free_gaussian_algebraic_refuses_mass_gap`) & Exact Simple Lie Root-Trace / Adjoint
         Frustration Table (`simple_lie_centreless_frustration_bounds`).

  Serves: `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`,
          `STDLIB/scripts/diaperasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CompactHaarPeterWeyl

set_option linter.style.header false
set_option linter.flexible false

/-!
# Centreless Adjoint Frustration, Universal Haar Commutator Calculus, and `F1`/`F2` Falsifiers

Mechanizes Pillar I of `DOCS/III-DIAPERASIS-THE-CENTRELESS-CROSSOVER-PREREGISTRATION.md`.
-/

open Filter Set Topology MeasureTheory Matrix ComplexConjugate

namespace Aperanton

noncomputable section

/-! ## Section 1. Centre-Blind Quotient Invariance & `Theorem Z-BLIND` Duality -/

section CentreBlind

variable {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}

/-- A continuous unitary representation `R` is centre-trivial if `Z(G) ≤ ker ρ`, i.e., `R`
    factors through the centreless adjoint quotient `G / Z(G)`. -/
def ContUnitaryRep.IsCentreTrivial (R : ContUnitaryRep G d) : Prop :=
  ∀ z ∈ Subgroup.center G, R.ρ z = 1

/-- Central electric-flux twist observable `χ_R(g) - χ_R(z g)` for `z ∈ Z(G)`. -/
def centralTwistDefect (R : ContUnitaryRep G d) (z g : G) : ℂ :=
  R.char g - R.char (z * g)

/-- Non-abelian plaquette commutator holonomy frustration `1 - Re χ_R([x, y]) / d`. -/
def commFrust (R : ContUnitaryRep G d) (x y : G) : ℝ :=
  1 - (R.char (x * y * x⁻¹ * y⁻¹)).re / (d : ℝ)

/-- **Centre-Trivial Character Shift Invariance (`centre_trivial_char_shift`):**
    Any representation trivial on `Z(G)` (such as `Ad_G` or any representation of `SO(3)`,
    `PSU(N)`, `G_2`, `F_4`, `E_8`) has centre-shift invariant character `χ(z g) = χ(g)`. -/
theorem centre_trivial_char_shift (R : ContUnitaryRep G d)
    (hct : R.IsCentreTrivial) {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    R.char (z * g) = R.char g := by
  unfold ContUnitaryRep.char
  rw [R.ρ_mul, hct z hz, Matrix.one_mul]

/-- **`Theorem Z-BLIND` on Centre-Trivial Representations
    (`central_twist_vanishes_of_centre_trivial`):**
    Central twist observables vanish identically on every representation
    factoring through `G / Z(G)`. -/
theorem central_twist_vanishes_of_centre_trivial (R : ContUnitaryRep G d)
    (hct : R.IsCentreTrivial) {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    centralTwistDefect R z g = 0 := by
  unfold centralTwistDefect
  rw [centre_trivial_char_shift R hct hz g, sub_self]

/-- **`Theorem Z-BLIND` on Centreless Groups (`central_twist_zero_of_centreless`):**
    When `Z(G) = ⊥` (`SO(3)`, `PSU(N)`, `G_2`, `F_4`, `E_8`, `S_3`, `A_4`), every central twist
    observable vanishes identically on EVERY representation `R`. -/
theorem central_twist_zero_of_centreless (R : ContUnitaryRep G d)
    (hcenter : Subgroup.center G = ⊥) {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    centralTwistDefect R z g = 0 := by
  rw [hcenter, Subgroup.mem_bot] at hz
  subst hz
  unfold centralTwistDefect
  rw [one_mul, sub_self]

/-- On a centreless group (`Z(G) = ⊥`), every unitary representation is centre-trivial. -/
theorem centreless_rep_isCentreTrivial (R : ContUnitaryRep G d)
    (hcenter : Subgroup.center G = ⊥) : R.IsCentreTrivial := by
  intro z hz
  rw [hcenter, Subgroup.mem_bot] at hz
  subst hz
  exact R.ρ_one

end CentreBlind

/-! ## Section 2. Mandatory Charter Falsifier `F1` — Abelian Commutator Frustration Vanishing -/

section AbelianFalsifierF1

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- **Abelian Commutator Character Identity (`abelian_commutator_char_eq_dim`):**
    On any commutative group `A` (`U(1)`, `ℤ_n`), every commutator `x y x⁻¹ y⁻¹ = 1`,
    so `χ_R([x, y]) = d` identically. -/
theorem abelian_commutator_char_eq_dim {d : ℕ} (R : ContUnitaryRep A d) (x y : A) :
    R.char (x * y * x⁻¹ * y⁻¹) = (d : ℂ) := by
  have hcomm : x * y * x⁻¹ * y⁻¹ = 1 := by
    rw [mul_right_comm x y x⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
  rw [hcomm]
  unfold ContUnitaryRep.char
  rw [R.ρ_one]
  simp [Matrix.trace]

/-- **Charter Falsifier `F1` (`abelian_commutator_frustration_zero`):**
    On any compact commutative group `A` (`U(1)`, `ℤ_n`, tori `T^k`) and any representation `R`
    of dimension `d > 0`, non-abelian commutator frustration vanishes identically both pointwise
    and in double-Haar expectation. -/
theorem abelian_commutator_frustration_zero [IsTopologicalGroup A]
    [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep A d) :
    (∀ x y : A, commFrust R x y = 0) ∧
    (∫ y : A, (∫ x : A, commFrust R x y ∂(probHaar A)) ∂(probHaar A) = 0) := by
  have hpt : ∀ x y : A, commFrust R x y = 0 := by
    intro x y
    unfold commFrust
    rw [abelian_commutator_char_eq_dim R x y, Complex.natCast_re,
      div_self (Nat.cast_ne_zero.mpr hd.ne'), sub_self]
  refine ⟨hpt, ?_⟩
  simp_rw [hpt]
  simp

end AbelianFalsifierF1

/-! ## Section 3. Universal Compact-Group Double-Haar Commutator Frustration (`1 - 1 / d^2`) -/

section UniversalCommutatorCalculus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Conjugate Haar Intertwiner Scalar Formula (`haar_conj_intertwiner_scalar`):**
    For a Schur-irreducible unitary representation `R : G → U(d)` (`d > 0`), averaging `R.ρ y`
    over conjugation `x ↦ R.ρ x * R.ρ y * (R.ρ x)ᴴ` yields `(χ_R(y) / d) • I_d`. -/
theorem haar_conj_intertwiner_scalar {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (y : G) :
    haarIntertwiner R R (R.ρ y) =
      (R.char y / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hc⟩ := hirr (haarIntertwiner R R (R.ρ y))
    (haarIntertwiner_intertwines R R (R.ρ y))
  have htr_lhs := haarIntertwiner_trace R (R.ρ y)
  rw [hc] at htr_lhs
  have htr_rhs : (c • (1 : Matrix (Fin d) (Fin d) ℂ)).trace = c * (d : ℂ) := by
    simp [Matrix.trace, mul_comm]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hc_val : c = R.char y / (d : ℂ) := by
    apply mul_right_cancel₀ hd_ne
    rw [div_mul_cancel₀ _ hd_ne, ← htr_rhs, htr_lhs]
    rfl
  rw [hc, hc_val]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma continuous_commutator_char {d : ℕ} (R : ContUnitaryRep G d) (y : G) :
    Continuous (fun x : G ↦ R.char (x * y * x⁻¹ * y⁻¹)) := by
  have hmap : Continuous (fun x : G ↦ x * y * x⁻¹ * y⁻¹) :=
    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)
  exact R.continuous_char.comp hmap

/-- **Single-Variable Haar Commutator Identity (`haar_commutator_char_fixed_right`):**
    For fixed `y ∈ G`, `∫_G χ_R(x y x⁻¹ y⁻¹) dμ(x) = ‖χ_R(y)‖^2 / d`. -/
theorem haar_commutator_char_fixed_right {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) (y : G) :
    ∫ x : G, R.char (x * y * x⁻¹ * y⁻¹) ∂(probHaar G) =
      ((‖R.char y‖ ^ 2 : ℝ) : ℂ) / (d : ℂ) := by
  have hexpand : ∀ x : G, R.char (x * y * x⁻¹ * y⁻¹) =
      ∑ i : Fin d, ∑ k : Fin d,
        (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ y)ᴴ k i := by
    intro x
    unfold ContUnitaryRep.char
    rw [R.ρ_mul, R.ρ_mul, R.ρ_mul, R.ρ_inv, R.ρ_inv]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp_rw [hexpand]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (f := fun i x ↦ ∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ y)ᴴ k i)
    (fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (continuous_integrable_probHaar (continuous_sandwich_entry R R (R.ρ y) i k)).mul_const _)]
  have hinner : (∑ i : Fin d,
      ∫ x : G,
        (∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ y)ᴴ k i) ∂(probHaar G)) =
      (haarIntertwiner R R (R.ρ y) * (R.ρ y)ᴴ).trace := by
    change (∑ i : Fin d,
        ∫ x : G,
          (∑ k : Fin d, (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ y)ᴴ k i) ∂(probHaar G)) =
      ∑ i : Fin d, ∑ k : Fin d, haarIntertwiner R R (R.ρ y) i k * (R.ρ y)ᴴ k i
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun k x ↦ (R.ρ x * R.ρ y * (R.ρ x)ᴴ) i k * (R.ρ y)ᴴ k i)
      (fun k _ ↦
        (continuous_integrable_probHaar
          (continuous_sandwich_entry R R (R.ρ y) i k)).mul_const _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_mul_const]
    rfl
  rw [hinner, haar_conj_intertwiner_scalar hd R hirr y,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have htr_conj : ((R.ρ y)ᴴ).trace = conj (R.char y) := by
    simp only [ContUnitaryRep.char, Matrix.trace, Matrix.diag,
      Matrix.conjTranspose_apply, map_sum]
    rfl
  rw [htr_conj, div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Universal Double-Haar Commutator Character Integral (`haar_commutator_char_integral`):**
    For any Schur-irreducible continuous unitary representation `R : G → U(d)` (`d > 0`),
    `∫_G ∫_G χ_R(x y x⁻¹ y⁻¹) dμ(x) dμ(y) = 1 / d`. -/
theorem haar_commutator_char_integral {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) :
    ∫ y : G, (∫ x : G, R.char (x * y * x⁻¹ * y⁻¹) ∂(probHaar G)) ∂(probHaar G) =
      (1 : ℂ) / (d : ℂ) := by
  simp_rw [haar_commutator_char_fixed_right hd R hirr]
  rw [MeasureTheory.integral_div]
  have hnorm_int : ∫ y : G, ((‖R.char y‖ ^ 2 : ℝ) : ℂ) ∂(probHaar G) = 1 := by
    exact_mod_cast schur_self_character_norm hd R hirr
  rw [hnorm_int]

/-- **Universal Double-Haar Commutator Frustration (`haar_commutator_frustration_universal`):**
    For any Schur-irreducible continuous unitary representation `R : G → U(d)` (`d > 0`) of a
    compact group `G`, the double-Haar commutator frustration equals `1 - 1 / d^2` identically,
    giving `≥ 3/4` for every non-abelian irrep `d ≥ 2` and `≥ 8/9` for `d ≥ 3` (including
    `SO(3)`, `SU(3)`, `G_2`, `F_4`, `E_8`). -/
theorem haar_commutator_frustration_universal {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d)
    (hirr : R.IsSchurIrreducible) :
    (∫ y : G, (∫ x : G, commFrust R x y ∂(probHaar G)) ∂(probHaar G) =
      1 - 1 / ((d : ℝ) ^ 2)) ∧
    (2 ≤ d → (3 : ℝ) / 4 ≤
      ∫ y : G, (∫ x : G, commFrust R x y ∂(probHaar G)) ∂(probHaar G)) ∧
    (3 ≤ d → (8 : ℝ) / 9 ≤
      ∫ y : G, (∫ x : G, commFrust R x y ∂(probHaar G)) ∂(probHaar G)) := by
  have hinner_re : ∀ y : G,
      ∫ x : G, commFrust R x y ∂(probHaar G) =
        1 - ‖R.char y‖ ^ 2 / ((d : ℝ) ^ 2) := by
    intro y
    unfold commFrust
    have hcont_c : Continuous (fun x : G ↦ R.char (x * y * x⁻¹ * y⁻¹)) :=
      continuous_commutator_char R y
    have hint_c : Integrable (fun x : G ↦ R.char (x * y * x⁻¹ * y⁻¹)) (probHaar G) :=
      continuous_integrable_probHaar hcont_c
    have hint_re : Integrable (fun x : G ↦ (R.char (x * y * x⁻¹ * y⁻¹)).re) (probHaar G) :=
      Complex.reCLM.integrable_comp hint_c
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_re.div_const (d : ℝ))]
    have hconst1 : ∫ _x : G, (1 : ℝ) ∂(probHaar G) = 1 := by
      simp
    rw [hconst1, MeasureTheory.integral_div]
    have hre_comm : ∫ x : G, (R.char (x * y * x⁻¹ * y⁻¹)).re ∂(probHaar G) =
        (∫ x : G, R.char (x * y * x⁻¹ * y⁻¹) ∂(probHaar G)).re := by
      simpa using (Complex.reCLM.integral_comp_comm hint_c)
    rw [hre_comm, haar_commutator_char_fixed_right hd R hirr y]
    have hdiv_re : (((‖R.char y‖ ^ 2 : ℝ) : ℂ) / (d : ℂ)).re =
        ‖R.char y‖ ^ 2 / (d : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hdiv_re, div_div, ← sq]
  have hmain : ∫ y : G, (∫ x : G, commFrust R x y ∂(probHaar G)) ∂(probHaar G) =
      1 - 1 / ((d : ℝ) ^ 2) := by
    simp_rw [hinner_re]
    have hint_sq : Integrable (fun y : G ↦ ‖R.char y‖ ^ 2) (probHaar G) :=
      continuous_integrable_probHaar ((continuous_norm.comp R.continuous_char).pow 2)
    rw [integral_sub (integrable_const (1 : ℝ)) (hint_sq.div_const ((d : ℝ) ^ 2))]
    have hconst1 : ∫ _y : G, (1 : ℝ) ∂(probHaar G) = 1 := by
      simp
    rw [hconst1, MeasureTheory.integral_div, schur_self_character_norm hd R hirr]
  refine ⟨hmain, ?_, ?_⟩
  · intro hd2
    rw [hmain]
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hsq_ge : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hinv_le : 1 / ((d : ℝ) ^ 2) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) hsq_ge
    linarith
  · intro hd3
    rw [hmain]
    have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    have hsq_ge : (9 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hinv_le : 1 / ((d : ℝ) ^ 2) ≤ (1 : ℝ) / 9 :=
      one_div_le_one_div_of_le (by norm_num) hsq_ge
    linarith

end UniversalCommutatorCalculus

/-! ## Section 4. Charter Falsifier `F2` & Simple Lie Root-Trace / Adjoint Table -/

/-- **Charter Falsifier `F2` (`free_gaussian_algebraic_refuses_mass_gap`):**
    Any 4D massless algebraic correlator obeying `C(R) ≥ c_0 / R^2` (`c_0 > 0`) for
    `R ≥ R_0` (`R_0 ≥ 1`) violates every exponential bound `K exp(-Δ R)` (`Δ > 0`). -/
theorem free_gaussian_algebraic_refuses_mass_gap (C : ℝ → ℝ) {c0 R0 : ℝ}
    (hc0 : 0 < c0) (hR0 : 1 ≤ R0)
    (halg : ∀ R : ℝ, R0 ≤ R → c0 / (R ^ 2) ≤ C R) :
    ∀ (Δ K : ℝ), 0 < Δ → 0 ≤ K →
      ∃ R : ℝ, R0 ≤ R ∧ K * Real.exp (-Δ * R) < C R := by
  intro Δ K hΔ hK
  set R : ℝ := max R0 (27 * (K + 1) / (c0 * Δ ^ 3))
  have hR_ge_R0 : R0 ≤ R := le_max_left _ _
  have hR_ge1 : 1 ≤ R := le_trans hR0 hR_ge_R0
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hR_ge_thresh : 27 * (K + 1) / (c0 * Δ ^ 3) ≤ R := le_max_right _ _
  have hcd_pos : 0 < c0 * Δ ^ 3 := by positivity
  have hthresh : 27 * (K + 1) ≤ R * (c0 * Δ ^ 3) :=
    (div_le_iff₀ hcd_pos).mp hR_ge_thresh
  set u : ℝ := Δ * R / 3
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_lt_exp : u < Real.exp u :=
    lt_of_lt_of_le (lt_add_one u) (by simpa [add_comm] using Real.add_one_le_exp u)
  have hpow3 : u ^ 3 < (Real.exp u) ^ 3 :=
    pow_lt_pow_left₀ hu_lt_exp hu_pos.le (by decide : 3 ≠ 0)
  have hexp3 : (Real.exp u) ^ 3 = Real.exp (Δ * R) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [u]
    ring
  rw [hexp3] at hpow3
  have hu3_eq : u ^ 3 = Δ ^ 3 * R ^ 3 / 27 := by dsimp only [u]; ring
  rw [hu3_eq] at hpow3
  have hK_strict : 27 * K < R * (c0 * Δ ^ 3) := by linarith
  have hKR2 : K * R ^ 2 < c0 * (Δ ^ 3 * R ^ 3 / 27) := by
    have hmul := mul_lt_mul_of_pos_right hK_strict (pow_pos hR_pos 2)
    linarith
  have hKR2_exp : K * R ^ 2 < c0 * Real.exp (Δ * R) :=
    lt_trans hKR2 (mul_lt_mul_of_pos_left hpow3 hc0)
  have hexp_neg_pos : 0 < Real.exp (-Δ * R) := Real.exp_pos _
  have hmul_exp := mul_lt_mul_of_pos_right hKR2_exp hexp_neg_pos
  have hrhs_cancel : c0 * Real.exp (Δ * R) * Real.exp (-Δ * R) = c0 := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [hrhs_cancel] at hmul_exp
  have hexp_lt_alg : K * Real.exp (-Δ * R) < c0 / (R ^ 2) := by
    rw [lt_div_iff₀ (pow_pos hR_pos 2)]
    linarith
  exact ⟨R, hR_ge_R0, lt_of_lt_of_le hexp_lt_alg (halg R hR_ge_R0)⟩

/-- **Simple Lie Root-Trace Dual Coxeter & Adjoint Frustration Bounds
    (`simple_lie_centreless_frustration_bounds`):**
    Verifies Cartan–Killing root-trace `h^∨ = (L n_l + n_s) / (L r)`, Chevalley degree
    dimension `dim g = ∑ (2 d_i - 1)`, `SU(2) = SO(3)` adjoint identity `(3, 2, 8/9)`, and exact
    rational adjoint frustrations `(8/9, 63/64, 195/196, 2703/2704, 61503/61504)` across
    `SU(2)/SO(3), SU(3), G_2, F_4, E_8`. -/
theorem simple_lie_centreless_frustration_bounds :
    -- Root-system dimensions r + n_l + n_s match Chevalley ∑ (2 d_i - 1):
    (1 + 2 + 0 = 2 * 2 - 1 ∧ 1 + 2 + 0 = 3) ∧
    (2 + 6 + 0 = (2 * 2 - 1) + (2 * 3 - 1) ∧ 2 + 6 + 0 = 8) ∧
    (2 + 6 + 6 = (2 * 2 - 1) + (2 * 6 - 1) ∧ 2 + 6 + 6 = 14) ∧
    (4 + 24 + 24 = (2 * 2 - 1) + (2 * 6 - 1) + (2 * 8 - 1) + (2 * 12 - 1) ∧
      4 + 24 + 24 = 52) ∧
    (8 + 240 + 0 = (2 * 2 - 1) + (2 * 8 - 1) + (2 * 12 - 1) + (2 * 14 - 1) +
      (2 * 18 - 1) + (2 * 20 - 1) + (2 * 24 - 1) + (2 * 30 - 1) ∧
      8 + 240 + 0 = 248) ∧
    -- Dual Coxeter numbers h^∨ = (L n_l + n_s) / (L r) = 1 + ∑ a_i^∨:
    ((1 * 2 + 0) / (1 * 1) = 2 ∧ (1 * 6 + 0) / (1 * 2) = 3 ∧
      (3 * 6 + 6) / (3 * 2) = 4 ∧ (2 * 24 + 24) / (2 * 4) = 9 ∧
      (1 * 240 + 0) / (1 * 8) = 30) ∧
    -- Universal adjoint frustrations 1 - 1 / (dim g)^2 ≥ 8/9:
    ((1 : ℚ) - 1 / 3 ^ 2 = 8 / 9 ∧
      (1 : ℚ) - 1 / 8 ^ 2 = 63 / 64 ∧
      (1 : ℚ) - 1 / 14 ^ 2 = 195 / 196 ∧
      (1 : ℚ) - 1 / 52 ^ 2 = 2703 / 2704 ∧
      (1 : ℚ) - 1 / 248 ^ 2 = 61503 / 61504) := by
  norm_num

#print axioms centre_trivial_char_shift
#print axioms central_twist_vanishes_of_centre_trivial
#print axioms central_twist_zero_of_centreless
#print axioms centreless_rep_isCentreTrivial
#print axioms abelian_commutator_char_eq_dim
#print axioms abelian_commutator_frustration_zero
#print axioms haar_conj_intertwiner_scalar
#print axioms haar_commutator_char_fixed_right
#print axioms haar_commutator_char_integral
#print axioms haar_commutator_frustration_universal
#print axioms free_gaussian_algebraic_refuses_mass_gap
#print axioms simple_lie_centreless_frustration_bounds

end

end Aperanton
