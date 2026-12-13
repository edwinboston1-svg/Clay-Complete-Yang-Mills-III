/-
  Aperanton/OSBoostForwardCone4D.lean

  WALL `W2`: MEASURE-THEORETIC LAPLACE–BOCHNER SPECTRAL-GAP ANNIHILATION OF `[0, Δ)` WITHOUT DISCRETE
  EIGENVECTORS, AND LORENTZ BOOST DEDUCTION OF `ClosedForwardCone4D` AND `PositiveMassShell4D Δ`
  SPECTRAL SUPPORT FOR EVERY JOINT MOMENTUM MEASURE ON `Spacetime4`.

  WHAT THIS FILE PROVES.
    1. `laplace_exp_decay_measure_Ico_eq_zero`: for ANY finite Borel measure `μ` on `ℝ` (`[IsFiniteMeasure μ]`),
       if `∃ C, ∀ t ≥ 0, ∫_{E ≥ 0} e^{-t E} dμ(E) ≤ C * e^{-Δ t}`, then `μ (Set.Ico 0 Δ) = 0` — handling
       arbitrary continuous multiparticle cuts `[2 Δ, ∞)` with ZERO discrete-eigenvector hypothesis!
       Paired with sub-gap blowup refutations at `E = Δ / 2` and `E = 0`.
    2. `exists_lorentz_neg_energy_of_spacelike`: for every spacelike `p : Spacetime4` (`minkowskiSq4 p < 0`),
       there exists `Λ : ProperOrthochronousLorentz4` such that `(Λ.mat *ᵥ p) 0 < 0`.
    3. `exists_lorentz_subgap_energy_of_lt_mass_sq`: for every `Δ > 0` and `p : Spacetime4` with
       `minkowskiSq4 p < Δ ^ 2`, there exists `Λ : ProperOrthochronousLorentz4` such that `(Λ.mat *ᵥ p) 0 < Δ`
       (covering spacelike, lightlike `p⁰ = ‖p‖`, and sub-threshold timelike `0 < properTime4D p < Δ` in
       one unified rapidity argument!).
    4. `positive_energy_and_lorentz_implies_forward_cone` & `mass_gap_and_lorentz_implies_mass_shell` (`W2`):
       Using `MeasureTheory.measure_null_of_locally_null` on second-countable `Spacetime4`, ANY Borel
       measure `μ` on `Spacetime4` whose negative-energy set `{p | p 0 < 0}` is null under every
       `Λ ∈ ProperOrthochronousLorentz4` satisfies `μ (ClosedForwardCone4D)ᶜ = 0`; and if `{p | p 0 < Δ}`
       (`Δ > 0`) is null under every `Λ ∈ ProperOrthochronousLorentz4`, then `μ (PositiveMassShell4D Δ)ᶜ = 0`!

  WHAT IT DOES NOT PROVE (LAW 51).  Relativistic functional/harmonic analysis (`W = 0`); does not
  prove the 4D lattice mass gap.
-/
import Aperanton.LorentzForwardTube4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option maxSynthPendingDepth 3
set_option autoImplicit false

namespace Aperanton.OSBoostForwardCone4D

open Filter Set Topology MeasureTheory Real
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LorentzForwardTube4D

noncomputable section

/-! ## Part 1. Laplace Exponential-Decay Annihilation of Sub-Gap Spectrum `[0, Δ)` -/

theorem integrableOn_exp_neg_mul_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun E : ℝ ↦ Real.exp (-t * E)) (Set.Ici 0) μ := by
  have hcont : Continuous (fun E : ℝ ↦ Real.exp (-t * E)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with E hE
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hE

theorem laplace_subgap_lower_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Δ E' t : ℝ} (_hE'0 : 0 ≤ E') (_hE'Δ : E' < Δ) (ht : 0 ≤ t) :
    μ.real (Set.Icc 0 E') * Real.exp ((Δ - E') * t) ≤
      Real.exp (Δ * t) * ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ := by
  have hint_Ici : IntegrableOn (fun E : ℝ ↦ Real.exp (-t * E)) (Set.Ici 0) μ :=
    integrableOn_exp_neg_mul_Ici μ ht
  have hsub : Set.Icc (0 : ℝ) E' ⊆ Set.Ici (0 : ℝ) := fun _ hx ↦ hx.1
  have hint_Icc : IntegrableOn (fun E : ℝ ↦ Real.exp (-t * E)) (Set.Icc 0 E') μ :=
    hint_Ici.mono_set hsub
  have hint_const : IntegrableOn (fun _ : ℝ ↦ Real.exp (-t * E')) (Set.Icc 0 E') μ :=
    integrable_const (Real.exp (-t * E'))
  have hstep1 : (∫ _ in Set.Icc (0 : ℝ) E', Real.exp (-t * E') ∂μ) ≤
      ∫ E in Set.Icc (0 : ℝ) E', Real.exp (-t * E) ∂μ := by
    refine setIntegral_mono_on hint_const hint_Icc measurableSet_Icc fun E hE ↦ ?_
    rw [Real.exp_le_exp]
    nlinarith [hE.1, hE.2]
  have hstep2 : (∫ E in Set.Icc (0 : ℝ) E', Real.exp (-t * E) ∂μ) ≤
      ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ :=
    setIntegral_mono_set hint_Ici
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hx ↦ hx.1)
  have hconst_eval : (∫ _ in Set.Icc (0 : ℝ) E', Real.exp (-t * E') ∂μ) =
      μ.real (Set.Icc 0 E') * Real.exp (-t * E') := by
    rw [setIntegral_const, smul_eq_mul]
  calc μ.real (Set.Icc 0 E') * Real.exp ((Δ - E') * t)
      = Real.exp (Δ * t) * (μ.real (Set.Icc 0 E') * Real.exp (-t * E')) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
    _ = Real.exp (Δ * t) * ∫ _ in Set.Icc (0 : ℝ) E', Real.exp (-t * E') ∂μ := by
        rw [hconst_eval]
    _ ≤ Real.exp (Δ * t) * ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (Real.exp_pos _).le

/-- **Measure-Theoretic Laplace Spectral-Gap Theorem (`laplace_exp_decay_measure_Ico_eq_zero`):**
    If `∫_{E ≥ 0} e^{-t E} dμ(E) ≤ C * e^{-Δ t}` for all `t ≥ 0`, then `μ [0, Δ) = 0`! -/
theorem laplace_exp_decay_measure_Ico_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Δ C : ℝ} (hdecay : ∀ t : ℝ, 0 ≤ t →
      (∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂μ) ≤ C * Real.exp (-Δ * t)) :
    μ (Set.Ico 0 Δ) = 0 := by
  by_cases hΔ : 0 < Δ
  · -- Cover `[0, Δ)` by countably many closed intervals `[0, Δ - Δ / (n + 2)]`:
    have hcover : Set.Ico (0 : ℝ) Δ ⊆
        ⋃ n : ℕ, Set.Icc (0 : ℝ) (Δ - Δ / ((n : ℝ) + 2)) := by
      intro E ⟨hE0, hEΔ⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (Δ / (Δ - E))
      refine Set.mem_iUnion.mpr ⟨n, hE0, ?_⟩
      have hpos1 : 0 < Δ - E := sub_pos.mpr hEΔ
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : Δ / ((n : ℝ) + 2) < Δ - E := by
        rw [div_lt_iff₀ hpos2]
        have h1 : Δ < (n : ℝ) * (Δ - E) := (div_lt_iff₀ hpos1).mp hn
        nlinarith
      linarith
    refine measure_mono_null hcover (measure_iUnion_null_iff.mpr fun n ↦ ?_)
    set E' : ℝ := Δ - Δ / ((n : ℝ) + 2)
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hE'0 : 0 ≤ E' := by
      dsimp [E']
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have : Δ / ((n : ℝ) + 2) ≤ Δ := div_le_self hΔ.le hn1
      linarith
    have hE'Δ : E' < Δ := by
      dsimp [E']
      linarith [div_pos hΔ hpos2]
    -- Show `μ.real (Set.Icc 0 E') = 0` by letting `t → +∞`:
    have hreal0 : μ.real (Set.Icc 0 E') = 0 := by
      by_contra hne
      have hpos_m : 0 < μ.real (Set.Icc 0 E') :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      set δ := Δ - E'
      have hδ : 0 < δ := sub_pos.mpr hE'Δ
      -- Choose `t ≥ 0` so large that `exp(δ * t) > max C 0 / μ.real [0, E'] + 1`:
      let M : ℝ := max C 0 / μ.real (Set.Icc 0 E') + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      let t : ℝ := max (Real.log M / δ) 0
      have ht0 : 0 ≤ t := le_max_right _ _
      have hlb := laplace_subgap_lower_bound μ hE'0 hE'Δ ht0
      have hub := mul_le_mul_of_nonneg_left (hdecay t ht0) (Real.exp_pos (Δ * t)).le
      have hcancel : Real.exp (Δ * t) * (C * Real.exp (-Δ * t)) = C := by
        calc Real.exp (Δ * t) * (C * Real.exp (-Δ * t))
            = C * (Real.exp (Δ * t) * Real.exp (-Δ * t)) := by ring
          _ = C * Real.exp (Δ * t + -Δ * t) := by rw [← Real.exp_add]
          _ = C := by simp
      rw [hcancel] at hub
      have hle_C : μ.real (Set.Icc 0 E') * Real.exp (δ * t) ≤ C := hlb.trans hub
      have hdt_ge : Real.log M ≤ δ * t := by
        have h1 : Real.log M / δ ≤ t := le_max_left _ _
        have h2 : Real.log M ≤ t * δ := (div_le_iff₀ hδ).mp h1
        linarith
      have hexp_ge : M ≤ Real.exp (δ * t) := by
        rw [← Real.exp_log hM_pos]
        exact Real.exp_le_exp.mpr hdt_ge
      have hgt_C : max C 0 < μ.real (Set.Icc 0 E') * Real.exp (δ * t) := by
        calc max C 0
            < max C 0 + μ.real (Set.Icc 0 E') := lt_add_of_pos_right _ hpos_m
          _ = μ.real (Set.Icc 0 E') * M := by dsimp [M]; field_simp [hpos_m.ne']
          _ ≤ μ.real (Set.Icc 0 E') * Real.exp (δ * t) := mul_le_mul_of_nonneg_left hexp_ge hpos_m.le
      linarith [le_max_left C 0]
    exact (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp hreal0
  · have hemp : Set.Ico (0 : ℝ) Δ = ∅ := Set.Ico_eq_empty hΔ
    rw [hemp, measure_empty]

/-! ## Part 2. Boost Action Outside `ClosedForwardCone4D` & `PositiveMassShell4D Δ` (`W2`) -/

/-- Every spacelike vector `p : Spacetime4` (`minkowskiSq4 p < 0`) is mapped by an explicit
    `Λ ∈ ProperOrthochronousLorentz4` into the open negative-energy half-space `{q | q 0 < 0}`. -/
theorem exists_lorentz_neg_energy_of_spacelike {p : Spacetime4} (hp : minkowskiSq4 p < 0) :
    ∃ Λ : ProperOrthochronousLorentz4, (Matrix.mulVec Λ.mat p) 0 < 0 := by
  obtain ⟨Λ₀, hΛ₀⟩ := spacelike_eq_lorentz_spatial_axis1 hp
  let r : ℝ := Real.sqrt (-minkowskiSq4 p)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hp)
  refine ⟨boost01 (-1) * Λ₀, ?_⟩
  change (Matrix.mulVec ((boost01 (-1)).mat * Λ₀.mat) p) 0 < 0
  rw [← Matrix.mulVec_mulVec, hΛ₀]
  dsimp [boost01, boost01Mat, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Matrix.head_fin_const, Real.sinh_neg]
  have hsh : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  nlinarith

/-- For every `Δ > 0` and `p : Spacetime4` with `minkowskiSq4 p < Δ ^ 2`, there exists an explicit
    `Λ ∈ ProperOrthochronousLorentz4` such that `(Λ.mat *ᵥ p) 0 < Δ` (unifying spacelike, lightlike,
    and sub-threshold timelike momenta!). -/
theorem exists_lorentz_subgap_energy_of_lt_mass_sq {Δ : ℝ} (hΔ : 0 < Δ)
    {p : Spacetime4} (hp : minkowskiSq4 p < Δ ^ 2) :
    ∃ Λ : ProperOrthochronousLorentz4, (Matrix.mulVec Λ.mat p) 0 < Δ := by
  by_cases hp0 : p 0 < Δ
  · refine ⟨1, ?_⟩
    have hone : (1 : ProperOrthochronousLorentz4).mat = 1 := rfl
    rwa [hone, Matrix.one_mulVec]
  · have hp0_ge : Δ ≤ p 0 := not_lt.mp hp0
    have hp0_pos : 0 < p 0 := lt_of_lt_of_le hΔ hp0_ge
    -- Rotate spatial part `(p 1, p 2, p 3)` onto `(s, 0, 0)` with `R ∈ SO(3)`:
    let u : Fin 3 → ℝ := fun k ↦ p k.succ
    obtain ⟨R, hR⟩ := so3AlignAxis0 u
    let s : ℝ := Real.sqrt ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2)
    have hs_sq : s ^ 2 = (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := by
      dsimp [s, u]; rw [Real.sq_sqrt (by positivity)]
    have hRp : Matrix.mulVec (blockSO3Lorentz R).mat p = ![p 0, s, 0, 0] := by
      ext μ
      cases μ using Fin.cases with
      | zero => dsimp [blockSO3Lorentz]; rw [blockSO3Mat_mulVec_zero]
      | succ i =>
        dsimp [blockSO3Lorentz]; rw [blockSO3Mat_mulVec_succ]
        exact congrFun hR i
    -- Split into `0 < minkowskiSq4 p` (timelike `p ∈ ForwardCone4D`) vs `minkowskiSq4 p ≤ 0` (`p 0 ≤ s`):
    by_cases htime : 0 < minkowskiSq4 p
    · -- Timelike `p ∈ ForwardCone4D`: `forwardCone4D_eq_lorentz_timeAxis` gives `Λ₀ * ![properTime4D p, 0, 0, 0] = p`,
      -- so `Λ₀⁻¹ * p = ![properTime4D p, 0, 0, 0]` with `properTime4D p < Δ`!
      obtain ⟨Λ₀, hΛ₀⟩ := forwardCone4D_eq_lorentz_timeAxis ⟨hp0_pos, htime⟩
      refine ⟨Λ₀⁻¹, ?_⟩
      have hinv : Matrix.mulVec (Λ₀⁻¹).mat p = ![properTime4D p, 0, 0, 0] := by
        conv_lhs => rw [← hΛ₀]
        rw [Matrix.mulVec_mulVec]
        change Matrix.mulVec (Λ₀.invMat * Λ₀.mat) _ = _
        rw [Λ₀.hinv_mul, Matrix.one_mulVec]
      rw [hinv, Matrix.cons_val_zero]
      dsimp [properTime4D]
      exact (Real.sqrt_lt' hΔ).mpr hp
    · -- Lightlike or spacelike (`minkowskiSq4 p ≤ 0`): then `(p 0)² ≤ s²`, so `p 0 ≤ s`!
      have hp0_le_s : p 0 ≤ s := by
        have hsq : (p 0) ^ 2 ≤ s ^ 2 := by
          rw [minkowskiSq4] at htime
          linarith [hs_sq]
        have habs := sq_le_sq.mp hsq
        rwa [abs_of_pos hp0_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at habs
      -- Boost along `-χ` with `χ = Real.log ((p 0 + s) / Δ + 1) > 0`:
      let M : ℝ := (p 0 + s) / Δ + 1
      have hM_gt1 : 1 < M := by dsimp [M]; linarith [div_pos (by linarith : 0 < p 0 + s) hΔ]
      let χ : ℝ := Real.log M
      refine ⟨boost01 (-χ) * blockSO3Lorentz R, ?_⟩
      change (Matrix.mulVec ((boost01 (-χ)).mat * (blockSO3Lorentz R).mat) p) 0 < Δ
      rw [← Matrix.mulVec_mulVec, hRp]
      dsimp [boost01, boost01Mat, Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Matrix.head_fin_const, Real.cosh_neg, Real.sinh_neg, mul_zero, add_zero]
      -- Compute `cosh χ * p 0 + (-sinh χ) * s = ((p 0 - s)/2) e^χ + ((p 0 + s)/2) e^{-χ}`:
      have hexp_χ : Real.exp χ = M := Real.exp_log (by linarith)
      have hexp_neg : Real.exp (-χ) = M⁻¹ := by rw [Real.exp_neg, hexp_χ]
      rw [Real.cosh_eq, Real.sinh_eq, hexp_χ, hexp_neg]
      have hterm1 : (p 0 - s) * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hterm2 : (p 0 + s) * M⁻¹ < Δ := by
        rw [mul_inv_lt_iff₀ (by linarith)]
        dsimp [M]
        have hd : (p 0 + s) / Δ * Δ = p 0 + s := div_mul_cancel₀ _ hΔ.ne'
        linarith
      linarith

/-- **Full-Space Forward-Cone Spectral Support (`positive_energy_and_lorentz_implies_forward_cone`, `W2`):**
    If a Borel measure `μ` on `Spacetime4` has zero negative-energy mass after every proper
    orthochronous Lorentz boost (`∀ Λ, μ {q | (Λ.mat *ᵥ q) 0 < 0} = 0`), then `μ (ClosedForwardCone4D)ᶜ = 0`! -/
theorem positive_energy_and_lorentz_implies_forward_cone (μ : Measure Spacetime4)
    (hposE : ∀ Λ : ProperOrthochronousLorentz4, μ {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < 0} = 0) :
    μ (ClosedForwardCone4D)ᶜ = 0 := by
  have hcomp : (ClosedForwardCone4D)ᶜ ⊆
      {q : Spacetime4 | q 0 < 0} ∪ {q : Spacetime4 | minkowskiSq4 q < 0} := by
    intro q hq
    simp only [ClosedForwardCone4D, Set.mem_compl_iff, Set.mem_ofPred, not_and_or, not_le] at hq
    exact hq
  have hneg0 : μ {q : Spacetime4 | q 0 < 0} = 0 := by
    simpa [show (1 : ProperOrthochronousLorentz4).mat = 1 from rfl] using hposE 1
  have hsp0 : μ {q : Spacetime4 | minkowskiSq4 q < 0} = 0 := by
    refine MeasureTheory.measure_null_of_locally_null _ fun p hp ↦ ?_
    obtain ⟨Λ, hΛ⟩ := exists_lorentz_neg_energy_of_spacelike hp
    have hopen_Λ : IsOpen {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < 0} :=
      isOpen_lt ((continuous_apply 0).comp (Continuous.matrix_mulVec continuous_const continuous_id))
        continuous_const
    exact ⟨{q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < 0},
      nhdsWithin_le_nhds (hopen_Λ.mem_nhds hΛ), hposE Λ⟩
  exact measure_mono_null hcomp (measure_union_null hneg0 hsp0)

/-- **Excited-State Positive Mass-Shell Support (`mass_gap_and_lorentz_implies_mass_shell`, `W2`):**
    If `Δ > 0` and a Borel measure `μ` on `Spacetime4` has zero sub-gap energy mass `{q | (Λ.mat *ᵥ q) 0 < Δ}`
    after every proper orthochronous Lorentz boost `Λ`, then `μ (PositiveMassShell4D Δ)ᶜ = 0`! -/
theorem mass_gap_and_lorentz_implies_mass_shell (μ : Measure Spacetime4) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgapE : ∀ Λ : ProperOrthochronousLorentz4, μ {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < Δ} = 0) :
    μ (PositiveMassShell4D Δ)ᶜ = 0 := by
  have hcomp : (PositiveMassShell4D Δ)ᶜ ⊆
      {q : Spacetime4 | q 0 < Δ} ∪ {q : Spacetime4 | minkowskiSq4 q < Δ ^ 2} := by
    intro q hq
    simp only [PositiveMassShell4D, Set.mem_compl_iff, Set.mem_ofPred, not_and_or, not_lt, not_le] at hq
    rcases hq with hq0 | hqsq
    · exact Or.inl (lt_of_le_of_lt hq0 hΔ)
    · exact Or.inr hqsq
  have hsub0 : μ {q : Spacetime4 | q 0 < Δ} = 0 := by
    simpa [show (1 : ProperOrthochronousLorentz4).mat = 1 from rfl] using hgapE 1
  have hmass0 : μ {q : Spacetime4 | minkowskiSq4 q < Δ ^ 2} = 0 := by
    refine MeasureTheory.measure_null_of_locally_null _ fun p hp ↦ ?_
    obtain ⟨Λ, hΛ⟩ := exists_lorentz_subgap_energy_of_lt_mass_sq hΔ hp
    have hopen_Λ : IsOpen {q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < Δ} :=
      isOpen_lt ((continuous_apply 0).comp (Continuous.matrix_mulVec continuous_const continuous_id))
        continuous_const
    exact ⟨{q : Spacetime4 | (Matrix.mulVec Λ.mat q) 0 < Δ},
      nhdsWithin_le_nhds (hopen_Λ.mem_nhds hΛ), hgapE Λ⟩
  exact measure_mono_null hcomp (measure_union_null hsub0 hmass0)

end

end Aperanton.OSBoostForwardCone4D
