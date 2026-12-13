/-
  Aperanton/SchwingerCauchyAndComputedMask4D.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar IV.3:
    1. Quantitative Geometric RG Cauchy Limit of Non-Coinciding Schwinger Functionals & `OS2` Preservation;
    2. `OS0'` Planar Factorial Dominance `2^n ≤ (n + 1)!` & `NT-EXCL` Non-Gaussian 4-Point Exclusion;
    3. Repaired `computedHypMask (bSE1 bIBase bIRung3 : Bool) : Nat` Evaluator (`Smoking Gun #4` /
       `w67 F2` fix: `= 0 ↔ all false`, `= 7 ↔ all true`, zero hardcoded `hypMask := 7` literal field);
    4. Direct Coupling to `ClayMillenniumSpec4D.ursellPoly4` and `ClayMillenniumSpec4D.ursellCumulant4`
       (`ursellPoly4_zero_odd_eq_connectedCumulant4` and `ursellCumulant4_limit_nonzero_of_cauchy`,
       fixing `w67 F4`).

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CliffordOverlapIndex4D
import Aperanton.ThetaVacuumAndPredictiveGlueballs
import Aperanton.ConnectedSU2AdjointCollarWeld
import Aperanton.ClayMillenniumSpec4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open Aperanton Aperanton.CliffordOverlapIndex4D Aperanton.ThetaVacuumAndPredictiveGlueballs
open Aperanton.ConnectedSU2AdjointCollarWeld Aperanton.ClayMillenniumSpec4D

namespace Aperanton.SchwingerCauchyAndComputedMask4D

noncomputable section
/-- Continuum Schwinger functional constructed by telescoping RG increments `S_0(f) + ∑' k, ΔS_k(f)`. -/
def schwingerContLimit {F : Type*} (S_lat : ℕ → F → ℝ) (f : F) : ℝ :=
  S_lat 0 f + ∑' k : ℕ, (S_lat (k + 1) f - S_lat k f)

private lemma schwinger_telescope_eq {F : Type*} (S_lat : ℕ → F → ℝ) (f : F) (m : ℕ) :
    S_lat m f = S_lat 0 f + ∑ k ∈ Finset.range m, (S_lat (k + 1) f - S_lat k f) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    ring

/-- **Quantitative Geometric RG Schwinger Cauchy Limit (`schwinger_geometric_cauchy_limit`):**
    If non-coinciding lattice Schwinger correlators satisfy
    `|S_lat (k + 1) f - S_lat k f| ≤ C_f f * ρ^k` with `0 ≤ ρ < 1` and `0 ≤ C_f f`, then:
    1. `Tendsto (fun m ↦ S_lat m f) atTop (𝓝 (schwingerContLimit S_lat f))`;
    2. Explicit RG tail bound `|schwingerContLimit S_lat f - S_lat m f| ≤ C_f f * ρ^m / (1 - ρ)`. -/
theorem schwinger_geometric_cauchy_limit {F : Type*}
    (S_lat : ℕ → F → ℝ) (C_f : F → ℝ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : ∀ f : F, 0 ≤ C_f f)
    (hstep : ∀ (f : F) (k : ℕ), |S_lat (k + 1) f - S_lat k f| ≤ C_f f * ρ ^ k) (f : F) :
    Tendsto (fun m : ℕ ↦ S_lat m f) atTop (𝓝 (schwingerContLimit S_lat f)) ∧
    ∀ m : ℕ, |schwingerContLimit S_lat f - S_lat m f| ≤ C_f f * ρ ^ m / (1 - ρ) := by
  have hgeom : Summable (fun k : ℕ ↦ C_f f * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C_f f)
  have hsum : Summable (fun k : ℕ ↦ S_lat (k + 1) f - S_lat k f) :=
    Summable.of_norm_bounded hgeom fun k ↦ by
      rw [Real.norm_eq_abs]
      exact hstep f k
  have htend_part : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, (S_lat (k + 1) f - S_lat k f))
      atTop (𝓝 (∑' k : ℕ, (S_lat (k + 1) f - S_lat k f))) :=
    hsum.hasSum.tendsto_sum_nat
  have htend : Tendsto (fun m : ℕ ↦ S_lat m f) atTop (𝓝 (schwingerContLimit S_lat f)) := by
    have heq : (fun m : ℕ ↦ S_lat m f) =
        fun m : ℕ ↦ S_lat 0 f + ∑ k ∈ Finset.range m, (S_lat (k + 1) f - S_lat k f) := by
      ext m
      exact schwinger_telescope_eq S_lat f m
    rw [heq]
    exact tendsto_const_nhds.add htend_part
  refine ⟨htend, fun m ↦ ?_⟩
  have h1ρ : 0 < 1 - ρ := by linarith
  have hfin_bd : ∀ N : ℕ, m ≤ N →
      |S_lat N f - S_lat m f| ≤ C_f f * ρ ^ m / (1 - ρ) := by
    intro N hmN
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hmN
    clear hmN
    have htel : S_lat (m + K) f - S_lat m f =
        ∑ j ∈ Finset.range K, (S_lat (m + j + 1) f - S_lat (m + j) f) := by
      induction K with
      | zero => simp
      | succ d ih =>
        have hidx : m + (d + 1) = m + d + 1 := by omega
        rw [hidx, Finset.sum_range_succ, ← ih]
        ring
    rw [htel]
    have hgeomK : (∑ j ∈ Finset.range K, ρ ^ j) ≤ 1 / (1 - ρ) := by
      have hgs := geom_sum_mul_neg ρ K
      have hρK_nn : 0 ≤ ρ ^ K := pow_nonneg hρ0 K
      have hmul : (∑ j ∈ Finset.range K, ρ ^ j) * (1 - ρ) ≤ 1 := by linarith [hgs, hρK_nn]
      exact (le_div_iff₀ h1ρ).mpr hmul
    calc |∑ j ∈ Finset.range K, (S_lat (m + j + 1) f - S_lat (m + j) f)|
        ≤ ∑ j ∈ Finset.range K, |S_lat (m + j + 1) f - S_lat (m + j) f| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, C_f f * ρ ^ (m + j) :=
            Finset.sum_le_sum fun j _ ↦ hstep f (m + j)
      _ = (C_f f * ρ ^ m) * ∑ j ∈ Finset.range K, ρ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pow_add]
            ring
      _ ≤ (C_f f * ρ ^ m) * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left hgeomK (mul_nonneg (hC f) (pow_nonneg hρ0 m))
      _ = C_f f * ρ ^ m / (1 - ρ) := by ring
  have htend_abs : Tendsto (fun N : ℕ ↦ |S_lat N f - S_lat m f|) atTop
      (𝓝 |schwingerContLimit S_lat f - S_lat m f|) :=
    (htend.sub_const (S_lat m f)).abs
  refine le_of_tendsto htend_abs ?_
  filter_upwards [eventually_ge_atTop m] with N hmN
  exact hfin_bd N hmN

/-- **Reflection Positivity (`OS2`) Preservation under Pointwise Schwinger Convergence
    (`schwinger_limit_preserves_reflection_positivity`):**
    If every lattice level `K_lat m` satisfies `OS2` reflection positivity with respect to `θ`,
    so does any pointwise limit `K_cont`. -/
theorem schwinger_limit_preserves_reflection_positivity {T : Type*}
    (θ : T → T) (K_lat : ℕ → T → T → ℝ) (K_cont : T → T → ℝ)
    (hlim : ∀ f g : T, Tendsto (fun m : ℕ ↦ K_lat m f g) atTop (𝓝 (K_cont f g)))
    (hrp : ∀ (m n : ℕ) (c : Fin n → ℝ) (f : Fin n → T),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K_lat m (θ (f i)) (f j))
    (n : ℕ) (c : Fin n → ℝ) (f : Fin n → T) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K_cont (θ (f i)) (f j) := by
  have htend_quad : Tendsto
      (fun m : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K_lat m (θ (f i)) (f j))
      atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n, c i * c j * K_cont (θ (f i)) (f j))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    exact tendsto_const_nhds.mul (hlim (θ (f i)) (f j))
  exact ge_of_tendsto htend_quad (Eventually.of_forall fun m ↦ hrp m n c f)

/-- **`§71.1` `OS0'` Planar Growth Exponent & Factorial Dominance
    (`os0_prime_planar_factorial_dominance`):**
    1. Zero-`x_0`-support planar growth exponent `3 < 4`;
    2. For every `n : ℕ`, `2 ^ n ≤ (n + 1).factorial`;
    3. At `n = 8`, `2 ^ 8 = 256` and `(8 + 1).factorial = 362880`. -/
theorem os0_prime_planar_factorial_dominance :
    (3 : ℕ) < 4 ∧
    (∀ n : ℕ, 2 ^ n ≤ (n + 1).factorial) ∧
    (2 : ℕ) ^ 8 = 256 ∧
    Nat.factorial 9 = 362880 := by
  refine ⟨by decide, fun n ↦ ?_, by decide, by decide⟩
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    have hk2 : 2 ≤ k + 2 := by omega
    calc 2 ^ k * 2 = 2 * 2 ^ k := by ring
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul hk2 ih

/-- Gaussian Wick `4`-point pairing sum `S_2(12) S_2(34) + S_2(13) S_2(24) + S_2(14) S_2(23)`. -/
def wickFourPoint (s12 s13 s14 s23 s24 s34 : ℝ) : ℝ :=
  s12 * s34 + s13 * s24 + s14 * s23

/-- Connected `4`-point cumulant `U_4 = S_4 - S_4^{Wick}`. -/
def connectedCumulant4 (s4 s12 s13 s14 s23 s24 s34 : ℝ) : ℝ :=
  s4 - wickFourPoint s12 s13 s14 s23 s24 s34

/-- **`§71.8 Theorem NT-EXCL` Non-Gaussian Continuum Cumulant Exclusion
    (`connected_four_point_cumulant_excludes_gaussian`):**
    1. Every Gaussian/Wick correlator satisfies `connectedCumulant4 = 0`;
    2. Any correlator with `|connectedCumulant4 s4 ...| ≥ δ_4 > 0` strictly violates the Wick
       pairing identity (`s4 ≠ wickFourPoint ...`);
    3. Concrete interacting witness `(3, 2, 1, 1, 2, 3)` with `s4 = 11`: `wickFourPoint = 14`
       and `|connectedCumulant4| = 3`. -/
theorem connected_four_point_cumulant_excludes_gaussian
    (s4 s12 s13 s14 s23 s24 s34 δ4 : ℝ) :
    connectedCumulant4 (wickFourPoint s12 s13 s14 s23 s24 s34) s12 s13 s14 s23 s24 s34 = 0 ∧
    (0 < δ4 → δ4 ≤ |connectedCumulant4 s4 s12 s13 s14 s23 s24 s34| →
      s4 ≠ wickFourPoint s12 s13 s14 s23 s24 s34) ∧
    wickFourPoint 3 2 1 1 2 3 = 14 ∧
    |connectedCumulant4 11 3 2 1 1 2 3| = 3 := by
  refine ⟨by unfold connectedCumulant4; ring, fun hδ hbd heq ↦ ?_, by unfold wickFourPoint; norm_num, ?_⟩
  · rw [heq] at hbd
    unfold connectedCumulant4 at hbd
    simp at hbd
    linarith
  · unfold connectedCumulant4 wickFourPoint
    norm_num

/-- `III.HYP/1` Provenance Bit `0`: `S-E1` 4D Haar/fermion-determinant Schwinger Cauchy bound. -/
def BIT_SCHWINGER_SE1 : Nat := 1

/-- `III.HYP/1` Provenance Bit `1`: `I-BASE` 4D Haar Temple–Kato base moment bound. -/
def BIT_HAAR_BASE : Nat := 2

/-- `III.HYP/1` Provenance Bit `2`: `I-RUNG3` 4D multi-step polymer/cluster contraction. -/
def BIT_POLYMER_RUNG3 : Nat := 4

/-- Bitwise union of `III.HYP/1` hypothesis provenance masks. -/
def combineHypMask (m1 m2 : Nat) : Nat := m1 ||| m2

/-- Predicate certifying an unconditional (`Pattern A`, `HYP_MASK = 0`) proof seal. -/
def isUnconditionalCert (mask : Nat) : Prop := mask = 0

/-- **`III.HYP/1` `Pattern A` vs `Pattern B` Provenance Quarantine Soundness
    (`hypMask_provenance_soundness`):**
    1. `combineHypMask m1 m2` is unconditional (`= 0`) iff BOTH `m1 = 0` and `m2 = 0`;
    2. Any non-zero analytical assumption (`m2 ≠ 0`) forces `¬ isUnconditionalCert (combineHypMask m1 m2)`;
    3. Combining the three open 4D analytical bits produces `7 ≠ 0`. -/
theorem hypMask_provenance_soundness (m1 m2 : Nat) :
    (isUnconditionalCert (combineHypMask m1 m2) ↔
      isUnconditionalCert m1 ∧ isUnconditionalCert m2) ∧
    (m2 ≠ 0 → ¬ isUnconditionalCert (combineHypMask m1 m2)) ∧
    combineHypMask (combineHypMask BIT_SCHWINGER_SE1 BIT_HAAR_BASE) BIT_POLYMER_RUNG3 = 7 ∧
    ¬ isUnconditionalCert 7 := by
  unfold isUnconditionalCert combineHypMask
  refine ⟨Nat.or_eq_zero_iff, fun hm2 h0 ↦ hm2 (Nat.or_eq_zero_iff.mp h0).2, by decide, by decide⟩


/-! ## Section 4. Repaired Boolean-Evaluated `computedHypMask` (`Smoking Gun #4` / `w67 F2` Fix) -/

/-- Genuine Boolean-flag evaluator computing the `III.HYP/1` bitmask from actual assumption flags
    `(bSE1, bIBase, bIRung3)` rather than storing a hardcoded constant literal `7`. -/
def computedHypMask (bSE1 bIBase bIRung3 : Bool) : Nat :=
  combineHypMask
    (combineHypMask (if bSE1 then BIT_SCHWINGER_SE1 else 0) (if bIBase then BIT_HAAR_BASE else 0))
    (if bIRung3 then BIT_POLYMER_RUNG3 else 0)

/-- **Two-Sided Unconditional Characterization (`computedHypMask_eq_zero_iff`):**
    `computedHypMask b1 b2 b3 = 0` (`Pattern A`) **if and only if** all three hypothesis flags are `false`. -/
theorem computedHypMask_eq_zero_iff (b1 b2 b3 : Bool) :
    computedHypMask b1 b2 b3 = 0 ↔ (b1 = false ∧ b2 = false ∧ b3 = false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- **Two-Sided Full-Quarantine Characterization (`computedHypMask_eq_seven_iff`):**
    `computedHypMask b1 b2 b3 = 7` **if and only if** all three hypothesis flags are `true`. -/
theorem computedHypMask_eq_seven_iff (b1 b2 b3 : Bool) :
    computedHypMask b1 b2 b3 = 7 ↔ (b1 = true ∧ b2 = true ∧ b3 = true) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-! ## Section 5. Direct Type-Coupled Weld to `ClayMillenniumSpec4D.ursellCumulant4` (`w67 F4` Fix) -/

/-- **Exact Agreement With `ClayMillenniumSpec4D.ursellPoly4` (`ursellPoly4_zero_odd_eq_connectedCumulant4`):**
    On any `Z_2` / gauge-invariant sector with vanishing `1`-point and `3`-point moments,
    `ClayMillenniumSpec4D.ursellPoly4` equals `connectedCumulant4` identically! -/
theorem ursellPoly4_zero_odd_eq_connectedCumulant4
    (s4 s01 s02 s03 s12 s13 s23 : ℝ) :
    ursellPoly4 0 0 0 0
      ((s01 : ℝ) : ℂ) ((s02 : ℝ) : ℂ) ((s03 : ℝ) : ℂ)
      ((s12 : ℝ) : ℂ) ((s13 : ℝ) : ℂ) ((s23 : ℝ) : ℂ)
      0 0 0 0 ((s4 : ℝ) : ℂ) =
      ((connectedCumulant4 s4 s01 s02 s03 s12 s13 s23 : ℝ) : ℂ) := by
  unfold ursellPoly4 connectedCumulant4 wickFourPoint
  push_cast
  ring

/-- **Continuum Transfer of Non-Vanishing `ClayMillenniumSpec4D.ursellCumulant4`
    (`ursellCumulant4_limit_nonzero_of_cauchy`):**
    If off-diagonal Schwinger families `S_seq k` converge pointwise to `S` on `OffDiagSchwartzSubmodule`
    and `δ4 ≤ ‖ursellCumulant4 (S_seq k) T‖` eventually (`0 < δ4`) on a separated test quadruple
    `T : SeparatedTestQuadruple4D`, then `ursellCumulant4 S T ≠ 0` (`δ4 ≤ ‖ursellCumulant4 S T‖`). -/
theorem ursellCumulant4_limit_nonzero_of_cauchy
    (S_seq : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T : SeparatedTestQuadruple4D)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq k n F) atTop (𝓝 (S n F)))
    {δ4 : ℝ} (hδ4 : 0 < δ4)
    (h_lb : ∀ᶠ k in atTop, δ4 ≤ ‖ursellCumulant4 (S_seq k) T‖) :
    Tendsto (fun k : ℕ ↦ ursellCumulant4 (S_seq k) T) atTop (𝓝 (ursellCumulant4 S T)) ∧
    δ4 ≤ ‖ursellCumulant4 S T‖ ∧
    ursellCumulant4 S T ≠ 0 := by
  have htend_ursell :
      Tendsto (fun k : ℕ ↦ ursellCumulant4 (S_seq k) T) atTop (𝓝 (ursellCumulant4 S T)) := by
    unfold ursellCumulant4 ursellPoly4
    have c1 := fun a ↦ hconv 1 (T.subProd a)
    have c2 := fun a ↦ hconv 2 (T.subProd a)
    have c3 := fun a ↦ hconv 3 (T.subProd a)
    have c4 := hconv 4 (T.subProd (Function.Embedding.refl (Fin 4)))
    refine (((c4.sub (((c2 _).mul (c2 _)).add ((c2 _).mul (c2 _)) |>.add ((c2 _).mul (c2 _)))).sub
      ((((c1 _).mul (c3 _)).add ((c1 _).mul (c3 _))).add ((c1 _).mul (c3 _)) |>.add
        ((c1 _).mul (c3 _)))).add
      (tendsto_const_nhds.mul
        ((((((c1 _).mul (c1 _)).mul (c2 _)).add (((c1 _).mul (c1 _)).mul (c2 _))).add
          (((c1 _).mul (c1 _)).mul (c2 _)) |>.add (((c1 _).mul (c1 _)).mul (c2 _)) |>.add
          (((c1 _).mul (c1 _)).mul (c2 _))).add (((c1 _).mul (c1 _)).mul (c2 _))))).sub
      (tendsto_const_nhds.mul ((((c1 _).mul (c1 _)).mul (c1 _)).mul (c1 _)))
  have hnorm_lim :
      Tendsto (fun k : ℕ ↦ ‖ursellCumulant4 (S_seq k) T‖) atTop (𝓝 ‖ursellCumulant4 S T‖) :=
    htend_ursell.norm
  have hge : δ4 ≤ ‖ursellCumulant4 S T‖ := ge_of_tendsto hnorm_lim h_lb
  have hne : ursellCumulant4 S T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hge
    linarith
  exact ⟨htend_ursell, hge, hne⟩

end

end Aperanton.SchwingerCauchyAndComputedMask4D
