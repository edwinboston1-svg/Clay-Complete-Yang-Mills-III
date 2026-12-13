/-
  Aperanton/GroundedScheduleBundleEmpty4D.lean -- THE BUNDLE `GroundedContinuumScheduleHypotheses G L`
  HAS NO TERM, FOR ANY GROUP: ITS FIELD `hCone` ASKS A RELATIVISTIC WITNESS OF EVERY EUCLIDEAN FAMILY.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 50 (staked before this module, commit 890e814828).  Seat iii-6f, 2026-11-18.  Seat iii-5e
  reached the same conclusion blind, the same hour, through `modelS` and the translations.

  `GroundedContinuumSynthesis4D.groundedYangMills4D_of_continuumSchedule` reaches the specification
  from one bundle.  Its field `hCone` is
    `∀ S, EuclideanFields S (C₀ * (2 ^ 16 * π ^ 4)) 8 → RelativisticConeWitnessFor S Δ hΔ_pos`,
  asked of EVERY family with the Euclidean fields; those fields hold no clustering and no gap.
    BE0 `tubeFn_zero_eq`: the tube function of a cone kernel of order zero is the real number
        `μ.real univ` (a positive measure on the one-point space, the phase an empty sum).
    BE4 `one_point_nonneg_of_witness`: a family with a witness has `S 1 F = κ ∫ F`, `κ ≥ 0`.
    BE1 `tiltS n F = tiltWeight n * ∫ F`, `tiltWeight 1 = -1/2`, `1` otherwise, has the Euclidean
        fields at every constant `C₀ * (2 ^ 16 * π ^ 4)`, `1 ≤ C₀` (`euclideanFields_tiltS`).
    BE2 `relativisticConeWitnessFor_tiltS_isEmpty`: it has no witness, at any `Δ > 0`.
    BE3 `groundedContinuumScheduleHypotheses_isEmpty`: the bundle has no term.
  So `groundedYangMills4D_of_continuumSchedule`, and the theorem of `MasterSynthesis` that takes the
  bundle, are true of nothing.

  WHAT THIS IS NOT.  A statement about the specification: `GroundedYangMills4D G L` is NOT shown
  empty, and is not believed empty; its tube function is an arbitrary function, and BE0 does not
  apply to it.  A statement about `hoffB`, `hrot`, `hUrsell4_lb`: those fields stand on their own.
  The corrected bundle (the field asked of the limit points of the schedule, with reflection
  positivity at every order and the clustering at the rate `Δ` as inputs) is not in this module.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GroundedContinuumSynthesis4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.GroundedScheduleBundleEmpty4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.LorentzForwardTube4D
open Aperanton.GroundedContinuumSynthesis4D

noncomputable section

/-! ## Part 1. The cone kernel of order zero -/

/-- **BE0.** The tube function of a cone kernel of order zero is the mass of its measure: a real
number that is not negative. -/
theorem tubeFn_zero_eq (K : TemperedConeKernel4D 0) (ζ : Fin 0 → Fin 4 → ℂ) :
    K.tubeFn ζ = ((K.μ.real Set.univ : ℝ) : ℂ) := by
  have h : ∀ p : SpacetimeN 0, Complex.exp (tubePhaseCLM 0 p ζ) = 1 := by
    intro p
    have h0 : tubePhaseCLM 0 p ζ = 0 := by
      simp [tubePhaseCLM]
    rw [h0, Complex.exp_zero]
  unfold TemperedConeKernel4D.tubeFn
  simp only [h]
  rw [integral_const, Complex.real_smul, mul_one]

/-- **BE4.** A family with a relativistic witness has, at the first order, a nonnegative multiple
of the integral. -/
theorem one_point_nonneg_of_witness {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} {Δ : ℝ}
    {hΔ : 0 < Δ} (W : RelativisticConeWitnessFor S Δ hΔ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ F : OffDiagSchwartzSubmodule 1,
      S 1 F = (κ : ℂ) * ∫ x : SpacetimeN 1, F.1 x := by
  refine ⟨(W.cone 0).μ.real Set.univ, measureReal_nonneg, fun F ↦ ?_⟩
  have hb : S 1 F = ∫ x : SpacetimeN 1, F.1 x * (W.cone 0).tubeFn (wickDiff 0 x) :=
    W.hTube_schwinger_bridge 0 F (fun _ _ j ↦ j.elim0)
  rw [hb]
  simp only [tubeFn_zero_eq]
  rw [integral_mul_const]
  exact mul_comm _ _

/-! ## Part 2. The family -/

/-- The weight: `-1/2` at the first order, `1` at every other. -/
def tiltWeight (n : ℕ) : ℂ := if n = 1 then -(1 / 2) else 1

lemma tiltWeight_zero : tiltWeight 0 = 1 := by simp [tiltWeight]

lemma tiltWeight_one : tiltWeight 1 = -(1 / 2) := by simp [tiltWeight]

lemma tiltWeight_two : tiltWeight 2 = 1 := by simp [tiltWeight]

lemma norm_neg_half : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by
  rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]

lemma norm_tiltWeight_le (n : ℕ) : ‖tiltWeight n‖ ≤ 1 := by
  unfold tiltWeight
  split_ifs
  · rw [norm_neg_half]
    norm_num
  · rw [norm_one]

/-- **THE FAMILY**: `tiltS n F = tiltWeight n * ∫ F`. -/
def tiltS (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := tiltWeight n * ∫ x : SpacetimeN n, F.1 x
  map_add' F G := by
    show tiltWeight n * ∫ x : SpacetimeN n, (F.1 x + G.1 x) = _
    rw [integral_add (F.1.integrable (μ := volume)) (G.1.integrable (μ := volume)), mul_add]
  map_smul' c F := by
    show tiltWeight n * ∫ x : SpacetimeN n, c * F.1 x =
      c * (tiltWeight n * ∫ x : SpacetimeN n, F.1 x)
    rw [integral_const_mul]
    ring

lemma tiltS_apply (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    tiltS n F = tiltWeight n * ∫ x : SpacetimeN n, F.1 x := rfl

lemma tiltS_zero (F : OffDiagSchwartzSubmodule 0) : tiltS 0 F = F.1 0 := by
  rw [tiltS_apply, tiltWeight_zero, one_mul, ← Aperanton.Peristrophe.lebesgueTD_apply,
    Aperanton.Peristrophe.lebesgue_zero_apply]

lemma tiltS_shift (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    tiltS n (offDiagShiftN n a F) = tiltS n F := by
  rw [tiltS_apply, tiltS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_shift_invariant n a F.1

lemma tiltS_o4 (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : OffDiagSchwartzSubmodule n) : tiltS n (offDiagO4N n R F) = tiltS n F := by
  rw [tiltS_apply, tiltS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_o4_invariant n R F.1

lemma tiltS_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n) :
    tiltS n (offDiagPermN n σ F) = tiltS n F := by
  rw [tiltS_apply, tiltS_apply]
  congr 1
  exact Aperanton.Peristrophe.lebesgue_perm_invariant n σ F.1

lemma tiltS_reflPair (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (tiltS 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re =
      Complex.normSq (∫ v : Spacetime4, f v) := by
  rw [tiltS_apply, tiltWeight_two, one_mul, integral_reflPair, mul_comm, Complex.mul_conj]
  exact Complex.ofReal_re _

/-- The temperedness of the family at the constant `C₀ * (2 ^ 16 * π ^ 4)`, `1 ≤ C₀`. -/
theorem tiltS_tempered {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (n : ℕ) (δ R : ℝ)
    (F : OffDiagSchwartzSubmodule n) (hsep : IsOffDiagWithSep n δ R F.1) :
    ‖tiltS n F‖ ≤
      (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1 := by
  have h := weight_tempered tiltWeight tiltWeight_zero norm_tiltWeight_le n hsep.1 F.1
  have hA : (0 : ℝ) ≤ 2 ^ 16 * Real.pi ^ 4 := by positivity
  have hpow : (2 ^ 16 * Real.pi ^ 4) ^ n ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n :=
    pow_le_pow_left₀ hA (le_mul_of_one_le_left hA hC₀) n
  have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hsep.1 _
  have hN : 0 ≤ schwartzNorm8 n F.1 := schwartzNorm8_nonneg n F.1
  have hfac : (0 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 := by positivity
  have h1 : (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
      (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hpow hfac
  have h2 : (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) ≤
      (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) :=
    mul_le_mul_of_nonneg_right h1 (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right h2 hN)

/-- The value of the family at the first order on the tree's bump. -/
lemma tiltS_one_witness :
    tiltS 1 ⟨schwartzProdOfCpt 1 3 (fun _ ↦ witnessF) (by norm_num) (fun _ ↦ witnessF_bdd),
      ⟨1, 3, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ witnessF) one_pos (by norm_num)
        (fun _ ↦ witnessF_bdd) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩ =
      -(1 / 2) * ∫ v : Spacetime4, witnessF v := by
  rw [tiltS_apply, tiltWeight_one]
  congr 1
  exact integral_prodOne 3 (by norm_num) witnessF (fun _ ↦ witnessF_bdd)

/-- The square of the norm of the first order on the bump. -/
lemma norm_sq_neg_half_mul (z : ℂ) : ‖-(1 / 2) * z‖ ^ 2 = 1 / 4 * Complex.normSq z := by
  rw [Complex.normSq_eq_norm_sq, norm_mul, mul_pow, norm_neg_half]
  norm_num

/-- **BE1.** The family has the Euclidean fields at every constant `C₀ * (2 ^ 16 * π ^ 4)`,
`1 ≤ C₀`: the constant the bundle hands to its field `hCone`. -/
theorem euclideanFields_tiltS {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    EuclideanFields tiltS (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 := by
  have hC0pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  refine ⟨tiltS_zero, by positivity, tiltS_tempered hC₀, tiltS_shift, tiltS_o4, tiltS_perm,
    ?_, ?_⟩
  · intro R hR t₀ ht₀ f hf_bdd hf_pos
    rw [tiltS_reflPair]
    exact Complex.normSq_nonneg _
  · refine ⟨3, 1, by norm_num, one_pos, witnessF, witnessF_bdd, witnessF_pos, ?_⟩
    rw [tiltS_reflPair, tiltS_one_witness, norm_sq_neg_half_mul]
    have hpos : 0 < Complex.normSq (∫ v : Spacetime4, witnessF v) :=
      Complex.normSq_pos.mpr witnessF_integral_ne_zero
    linarith

/-! ## Part 3. The family has no witness, and the bundle no term -/

/-- **BE2.** The family has no relativistic witness, at any `Δ > 0`. -/
theorem relativisticConeWitnessFor_tiltS_isEmpty (Δ : ℝ) (hΔ : 0 < Δ) :
    IsEmpty (RelativisticConeWitnessFor tiltS Δ hΔ) := by
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨κ, hκ, hW⟩ := one_point_nonneg_of_witness W
  obtain ⟨F, hF⟩ := exists_positive_integral_offDiagTest 1
  have h := hW F
  rw [tiltS_apply, tiltWeight_one] at h
  have hc : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  rw [hc] at h
  have hre := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hre
  have hprod : 0 ≤ κ * (∫ x : SpacetimeN 1, F.1 x).re := mul_nonneg hκ hF.le
  linarith

/-- The field `hCone`, as a statement, is false at every constant and every gap. -/
theorem hCone_false {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∀ S : (∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
      EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 →
        Nonempty (RelativisticConeWitnessFor S Δ hΔ) := fun h ↦
  (h tiltS (euclideanFields_tiltS hC₀)).elim
    (relativisticConeWitnessFor_tiltS_isEmpty Δ hΔ).false

/-- **BE3. THE BUNDLE HAS NO TERM**, for any compact connected simple Lie group. -/
theorem groundedContinuumScheduleHypotheses_isEmpty
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    IsEmpty (GroundedContinuumScheduleHypotheses G L) :=
  ⟨fun H ↦ (relativisticConeWitnessFor_tiltS_isEmpty H.Δ H.hΔ_pos).false
    (H.hCone tiltS (euclideanFields_tiltS H.hC₀))⟩

end

end Aperanton.GroundedScheduleBundleEmpty4D
