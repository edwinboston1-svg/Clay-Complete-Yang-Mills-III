/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
import Aperanton.CoupledSchurExitAndDressedHeatBath4D
import Aperanton.QuotientHasenfratzAndBridgeDischarge4D

/-!
# Even-Parity Haar-Jacobian Saddle Symmetrization, `cosh` Odd-Remainder Squaring, Continuity-Free
First Crossing From the Top, and General-Range Heat-Bath Exit Weld (`EPFC1`–`EPFC4`)

Preregistration:
`DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`, Section 42
(staked at `751b86b355` before any file of this module existed in `LEAN/`).

## What this file proves

1. **`EPFC1` (`faithful_haarExpJacobian_eq_and_log_expansion`,
   `nonTreeEuclBall_jacobian_integral_eq_evenSymm`):**
   Transfers `haarExpJacobian` and `HJ4` (`-(F_sc.c_R / 24) * ‖X‖_F^2 + O(‖X‖_F^4)`) across
   `QuotientHasenfratzAndBridgeDischarge4D.coverLieEquiv` to arbitrary
   `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` reducible Dirac included), proving exact
   representation-invariance `haarExpJacobian X = haarExpJacobian (Ψ X)` and `B`-independence
   (`0` fake gluon mass), and proves by `LinearIsometryEquiv.neg` product measure preservation +
   `haarExpJacobian_neg` the exact (`=`) `ξ ↦ -ξ` symmetrization identity for `jacEucl`-weighted
   fluctuation integrals on `B_fluct = {ξ | ∀ i, ‖ξ i‖ < r}`.
2. **`EPFC2` (`boltzmann_evenOdd_cosh_decomp_and_sq_bounds`,
   `faithful_evenParity_quartic_saddle_integral_sandwich`):**
   Proves `(1 / 2) * (exp(-(E + O)) + exp(-(E - O))) = exp(-E) * cosh O` and global two-sided
   bounds `1 ≤ cosh u ≤ exp(u ^ 2 / 2)` for all `u : ℝ`, and welds `FCSI2b` + `EPFC1b` + `FQMC1h`
   into two-sided curved `nonTreeHaar4D G Nc Nf` plaquette-Boltzmann saddle integral bounds around
   arbitrary `W_bg` with zero odd penalty on the lower bound and squared `O(β^2 B_odd^2)` penalty
   on the upper bound.
3. **`EPFC3` (`first_crossing_from_top_into_window`,
   `bareWilson_mem_generalRangeCoupledExitTube`,
   `generalRangeExit_first_crossing_from_bareWilson`):**
   Proves `Reading Log §54.8(1)`'s continuity-free, uniqueness-free discrete first-crossing theorem
   into `[β_floor, β_target]` (paired with an overshoot counterexample when
   `β_target - β_floor < c_hi`), constructs the unconditional `m = 0` bare-Wilson witness in
   `InGeneralRangeCoupledExitTube`, and steps any hot `β_bare > β_target` into
   `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect` in
   `m ≤ ⌊(β_bare - β_target) / c_lo⌋ + 1` steps with zero schedule or IVT hypothesis.
4. **`EPFC4` (`exists_exitSide_for_generalRange_heatBath_gap`,
   `generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap`,
   `faithful_unboundedCold_of_firstCrossing_and_window_gap`):**
   Proves unconditional existence of `M_min` discharging `CSXD3c`'s sublinear length and Poincaré
   scaling conditions for arbitrary `B_Φ ≥ 0`, welds `CSXD3c` + `FCSI4c` into
   `theoryDefect G T.sideTheory M₀ ≤ 1 / 80`, and welds `EPFC3c` + `EPFC4a` +
   `CubicColdBoxEquivalence4D` on `[SimplyConnectedSpace G_sc]` to prove coldness for **every**
   `β_bare > β_target` at arbitrarily large box sides `N ≥ N_min` (`UnboundedCold` for both
   `swapDefect4D` and `cubicDefect`).

## Attribution & Candor (`W = 0` on classical tools)

Reflection-symmetric Laplace integration, hyperbolic-cosine Gaussian majorization, discrete
stopping-time crossing, and Lieb–Robinson / Knabe heat-bath covariance decay carry `W = 0`.

## What this file does not prove

* In `EPFC3c` and `EPFC4b`, the one-step downward `InGeneralRangeCoupledExitTube` transition rule
  above `β_target` and the uniform `dressedCutMidBoltzmann4D` Poincaré lower bound `γ₀ > 0` across
  `[β_floor, β_target]` remain explicit hypotheses; neither full single-step nonlinear
  mandatory-cover assembly nor the crossover `m⁴`-patch Poincaré lower bound is proved
  unconditionally here.
* **`(UNB)` is not proved. The four-dimensional continuum Yang–Mills mass gap is not proved.**
-/

set_option autoImplicit false

namespace Aperanton.EvenParityJacobianAndFirstCrossingWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.ClassicalSpAndSpinGroups4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.PlaquetteBCHSymanzikExpansion4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.SharpSchurPolymerContraction4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.FaithfulQuarticHessianAndMandatoryCover4D
open Aperanton.QuotientHasenfratzAndBridgeDischarge4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.AllTwentySimpleFamiliesComplete4D

noncomputable section

/-! ## Section 1 (`EPFC1`): Representation-Invariant `haarExpJacobian` & Exact `ξ ↦ -ξ` Symmetry -/

private lemma mat_eq_of_forall_exp_smul_epfc {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (hall : ∀ t : ℝ, NormedSpace.exp (t • A) = NormedSpace.exp (t • B)) :
    A = B := by
  let t : ℝ := 1 / (10 * (frobNorm A + frobNorm B + 1))
  have hden : 0 < 10 * (frobNorm A + frobNorm B + 1) := by
    linarith [frobNorm_nonneg A, frobNorm_nonneg B]
  have ht_pos : 0 < t := one_div_pos.mpr hden
  have htA : frobNorm (t • A) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg A, frobNorm_nonneg B]
  have htB : frobNorm (t • B) ≤ 1 / 10 := by
    rw [frobNorm_smul, abs_of_pos ht_pos]
    dsimp only [t]
    rw [one_div_mul_eq_div, div_le_iff₀ hden]
    linarith [frobNorm_nonneg A, frobNorm_nonneg B]
  have hlip := (exp_biLipschitz_tenth htA htB).1
  rw [hall t, sub_self, frobNorm_zero, ← smul_sub, frobNorm_smul] at hlip
  have h0 : |t| * frobNorm (A - B) = 0 :=
    le_antisymm (by linarith) (mul_nonneg (abs_nonneg t) (frobNorm_nonneg _))
  exact sub_eq_zero.mp
    (frobNorm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (abs_ne_zero.mpr ht_pos.ne')))

private def conjAddHom_epfc {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ where
  toFun X := U * X * Uᴴ
  map_zero' := by simp
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]

private lemma unitary_conj_exp_epfc {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hUhU : Uᴴ * U = 1) (hUUh : U * Uᴴ = 1) (A : Matrix (Fin d) (Fin d) ℂ) :
    U * NormedSpace.exp A * Uᴴ = NormedSpace.exp (U * A * Uᴴ) := by
  have hpow : ∀ n : ℕ, (U * A * Uᴴ) ^ n = U * A ^ n * Uᴴ := fun n ↦ by
    induction n with
    | zero => simp [hUUh]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (U * A ^ n * Uᴴ) * (U * A * Uᴴ)
          = U * A ^ n * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (A ^ n * A) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hcont : Continuous (conjAddHom_epfc U) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hL := (matrix_exp_hasSum A).map (conjAddHom_epfc U) hcont
  have hR := matrix_exp_hasSum (U * A * Uᴴ)
  have hq : ∀ (q : ℚ) (B : Matrix (Fin d) (Fin d) ℂ), q • B = (q : ℝ) • B := fun q B ↦ by
    ext i j; simp [Rat.smul_def, Complex.real_smul]
  have hterms : ∀ n : ℕ,
      conjAddHom_epfc U ((n.factorial : ℚ)⁻¹ • A ^ n) =
        (n.factorial : ℚ)⁻¹ • (U * A * Uᴴ) ^ n := fun n ↦ by
    change U * ((n.factorial : ℚ)⁻¹ • A ^ n) * Uᴴ = _
    rw [hq, hq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hpow n]
  exact (hL.congr_fun fun n ↦ (hterms n).symm).unique hR

private lemma exp_skew_conjTranspose_epfc {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A) := by
  let u := expUnitary A hA
  have hu : u.1 = NormedSpace.exp A := rfl
  have h1 : (NormedSpace.exp A)ᴴ * NormedSpace.exp A = 1 :=
    hu ▸ Matrix.mem_unitaryGroup_iff'.mp u.2
  have h2 : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := exp_mul_exp_neg A
  calc (NormedSpace.exp A)ᴴ = (NormedSpace.exp A)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (NormedSpace.exp A)ᴴ * (NormedSpace.exp A * NormedSpace.exp (-A)) := by rw [← h2]
    _ = ((NormedSpace.exp A)ᴴ * NormedSpace.exp A) * NormedSpace.exp (-A) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (-A) := by rw [h1, Matrix.one_mul]

/-- **`EPFC1a` (`faithful_haarExpJacobian_eq_and_log_expansion`):**
    For any `F_sc : FaithfulGaugeCarrier G_sc d_sc` (`Spin(4k)` Dirac included),
    `L : IsCompactConnectedSimpleLieGroup G`, and continuous surjective finite-kernel covering
    homomorphism `π : G_sc →* carrierRange L`, defines the Lie-algebra equivalence `Ψ` via
    `coverLieEquiv` and proves:
    1. Exact inversion evenness `haarExpJacobian (-X) = haarExpJacobian X`;
    2. Exact representation-invariance `haarExpJacobian X = haarExpJacobian (Ψ X)`;
    3. Universal 4th-order curvature expansion `-(F_sc.c_R / 24) * ‖X‖_F^2 + O(‖X‖_F^4)` on
       `frobNorm X.1 ≤ r_J` (`0` coarse-background dependence, `0` fake gluon mass). -/
theorem faithful_haarExpJacobian_eq_and_log_expansion
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [CompactSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    (π : G_sc →* carrierRange L) (hπ_cont : Continuous π)
    (hπ_surj : Function.Surjective π) (hker_fin : (π.ker : Set G_sc).Finite) :
    let H_F := faithfulRange F_sc
    let hCl_F := isClosed_faithfulRange F_sc
    let eqSub := LinearEquiv.ofEq F_sc.lieAlg (lieTangent H_F hCl_F)
      (faithfulGaugeCarrier_lieAlg_eq_lieTangent F_sc)
    let Ψ : lieTangent H_F hCl_F ≃ₗ[ℝ] lieTangent (carrierRange L) (isClosed_carrierRange L) :=
      eqSub.symm.trans (coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin)
    (∀ X : lieTangent H_F hCl_F, haarExpJacobian (-X) = haarExpJacobian X) ∧
    (∀ X : lieTangent H_F hCl_F, haarExpJacobian X = haarExpJacobian (Ψ X)) ∧
    (∃ (r_J C_J : ℝ), 0 < r_J ∧ r_J ≤ 1 / 10 ∧ 0 < C_J ∧
      ∀ X : lieTangent H_F hCl_F, frobNorm X.1 ≤ r_J →
        |Real.log (haarExpJacobian X) + (F_sc.c_R / 24) * frobNorm X.1 ^ 2| ≤
          C_J * frobNorm X.1 ^ 4) := by
  intro H_F hCl_F eqSub Ψ
  let Φ := coverLieEquiv F_sc L π hπ_cont hπ_surj hker_fin
  obtain ⟨hexp_Φ, _, hfrob_Φ⟩ :=
    coverLieEquiv_exp_and_commutator F_sc L π hπ_cont hπ_surj hker_fin
  have hneg : ∀ X : lieTangent H_F hCl_F, haarExpJacobian (-X) = haarExpJacobian X :=
    fun X ↦ haarExpJacobian_neg X
  -- Step 1: Intertwining `(Ψ ⟨adKer X.1 Y.1 s, ...⟩).1 = adKer (Ψ X).1 (Ψ Y).1 s`.
  have hadKer_Ψ : ∀ (X Y : lieTangent H_F hCl_F) (s : ℝ),
      (Ψ ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩).1 = adKer (Ψ X).1 (Ψ Y).1 s := by
    intro X Y s
    let X₀ : F_sc.lieAlg := eqSub.symm X
    let Y₀ : F_sc.lieAlg := eqSub.symm Y
    have hY₀_val : Y₀.1 = Y.1 := rfl
    let nX₀ : F_sc.lieAlg := s • (-X₀)
    let g_s : G_sc := expElemFaithful F_sc nX₀.1 nX₀.2
    have hρ_gs : F_sc.rep.ρ g_s = NormedSpace.exp (s • (-X.1)) :=
      rep_expElemFaithful F_sc nX₀.1 nX₀.2
    have hsk_nX : (s • (-X.1))ᴴ = -(s • (-X.1)) := F_sc.hLie_skew nX₀.1 nX₀.2
    have hρ_gs_conj : (F_sc.rep.ρ g_s)ᴴ = NormedSpace.exp (s • X.1) := by
      rw [hρ_gs, exp_skew_conjTranspose_epfc hsk_nX, smul_neg, neg_neg]
    have hadj_val : (faithfulAdjointConj F_sc g_s Y₀).1 = adKer X.1 Y.1 s := by
      change F_sc.rep.ρ g_s * Y₀.1 * (F_sc.rep.ρ g_s)ᴴ = _
      rw [hρ_gs_conj, hρ_gs, hY₀_val]
      rfl
    have heq_sub : eqSub.symm ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩ =
        faithfulAdjointConj F_sc g_s Y₀ :=
      Subtype.ext hadj_val.symm
    have hΨ_lhs : (Ψ ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩).1 =
        (Φ (faithfulAdjointConj F_sc g_s Y₀)).1 := by
      change (Φ (eqSub.symm ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩)).1 = _
      rw [heq_sub]
    rw [hΨ_lhs]
    have hπ_gs : ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        NormedSpace.exp (s • (-(Ψ X).1)) := by
      have h1 := hexp_Φ nX₀ g_s 1 (by rw [one_smul]; exact rep_expElemFaithful F_sc nX₀.1 nX₀.2)
      have hmap : (Φ nX₀).1 = s • (-(Ψ X).1) := by
        have hm : Φ nX₀ = s • (-(Φ X₀)) := by dsimp [nX₀]; rw [map_smul, map_neg]
        change (Φ nX₀).1 = s • (-(Φ X₀).1)
        rw [hm]; rfl
      rw [one_smul, hmap] at h1
      exact h1
    have hπ_gs_inv : (((π g_s)⁻¹).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        NormedSpace.exp (s • (Ψ X).1) := by
      have hinv_u : (((π g_s)⁻¹).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
          ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ := by
        have hm : (((π g_s)⁻¹ * π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) = 1 := by
          rw [inv_mul_cancel]; rfl
        have hrr : ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ = 1 :=
          unitary_mul_conjTranspose (π g_s).1
        calc (((π g_s)⁻¹).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)
            = (((π g_s)⁻¹).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                (((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                  ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ) := by
              rw [hrr, Matrix.mul_one]
          _ = (((π g_s)⁻¹ * π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
                ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ :=
              (Matrix.mul_assoc _ _ _).symm
          _ = ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ)ᴴ := by
              rw [hm, Matrix.one_mul]
      have hsk_nΨ : (s • (-(Ψ X).1))ᴴ = -(s • (-(Ψ X).1)) := by
        have hskX := lieTangent_skew (Ψ X).2
        rw [conjTranspose_real_smul, Matrix.conjTranspose_neg, hskX, neg_neg, smul_neg, neg_neg]
      rw [hinv_u, hπ_gs, exp_skew_conjTranspose_epfc hsk_nΨ, smul_neg, neg_neg]
    refine mat_eq_of_forall_exp_smul_epfc fun t ↦ ?_
    let tY₀ : F_sc.lieAlg := t • Y₀
    let k_t : G_sc := expElemFaithful F_sc tY₀.1 tY₀.2
    let h_t : G_sc := g_s * k_t * g_s⁻¹
    have hinv_g : F_sc.rep.ρ g_s⁻¹ = (F_sc.rep.ρ g_s)ᴴ := by
      have hUhU := F_sc.rep.ρ_conjTranspose_mul g_s
      calc F_sc.rep.ρ g_s⁻¹ = 1 * F_sc.rep.ρ g_s⁻¹ := (Matrix.one_mul _).symm
        _ = ((F_sc.rep.ρ g_s)ᴴ * F_sc.rep.ρ g_s) * F_sc.rep.ρ g_s⁻¹ := by rw [hUhU]
        _ = (F_sc.rep.ρ g_s)ᴴ * (F_sc.rep.ρ g_s * F_sc.rep.ρ g_s⁻¹) := Matrix.mul_assoc _ _ _
        _ = (F_sc.rep.ρ g_s)ᴴ := by
            rw [← F_sc.rep.ρ_mul, mul_inv_cancel, F_sc.rep.ρ_one, Matrix.mul_one]
    have hρ_ht : F_sc.rep.ρ h_t =
        NormedSpace.exp (t • (faithfulAdjointConj F_sc g_s Y₀).1) := by
      have hUhU := F_sc.rep.ρ_conjTranspose_mul g_s
      have hUUh : F_sc.rep.ρ g_s * (F_sc.rep.ρ g_s)ᴴ = 1 := by
        rw [← hinv_g, ← F_sc.rep.ρ_mul, mul_inv_cancel, F_sc.rep.ρ_one]
      dsimp [h_t, k_t]
      rw [F_sc.rep.ρ_mul, F_sc.rep.ρ_mul, rep_expElemFaithful F_sc tY₀.1 tY₀.2, hinv_g,
        unitary_conj_exp_epfc hUhU hUUh tY₀.1]
      congr 1
      change F_sc.rep.ρ g_s * (t • Y₀.1) * (F_sc.rep.ρ g_s)ᴴ =
        t • (F_sc.rep.ρ g_s * Y₀.1 * (F_sc.rep.ρ g_s)ᴴ)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    have hL_ht := hexp_Φ (faithfulAdjointConj F_sc g_s Y₀) h_t t hρ_ht
    have hπ_kt : ((π k_t).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        NormedSpace.exp (t • (Ψ Y).1) :=
      hexp_Φ Y₀ k_t t (rep_expElemFaithful F_sc tY₀.1 tY₀.2)
    have hR_ht : ((π h_t).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
        NormedSpace.exp (t • adKer (Ψ X).1 (Ψ Y).1 s) := by
      have hm : π h_t = π g_s * π k_t * (π g_s)⁻¹ := by
        dsimp [h_t]; rw [map_mul, map_mul, map_inv]
      have hval : ((π h_t).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) =
          ((π g_s).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            ((π k_t).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) *
            (((π g_s)⁻¹).1 : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) := by
        rw [hm]; rfl
      rw [hval, hπ_gs, hπ_kt, hπ_gs_inv]
      let U_s : Matrix (Fin L.repDim) (Fin L.repDim) ℂ := NormedSpace.exp (s • (-(Ψ X).1))
      have hsk_s : (s • (-(Ψ X).1))ᴴ = -(s • (-(Ψ X).1)) := by
        have hskX := lieTangent_skew (Ψ X).2
        rw [conjTranspose_real_smul, Matrix.conjTranspose_neg, hskX, neg_neg, smul_neg, neg_neg]
      have hUs_conj : U_sᴴ = NormedSpace.exp (s • (Ψ X).1) := by
        dsimp [U_s]; rw [exp_skew_conjTranspose_epfc hsk_s, smul_neg, neg_neg]
      have hUhU : U_sᴴ * U_s = 1 := Matrix.mem_unitaryGroup_iff'.mp (expUnitary _ hsk_s).2
      have hUUh : U_s * U_sᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (expUnitary _ hsk_s).2
      rw [← hUs_conj, unitary_conj_exp_epfc hUhU hUUh (t • (Ψ Y).1)]
      congr 1
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hUs_conj]
      rfl
    exact hL_ht.symm.trans hR_ht
  -- Step 2: Integrate `s ∈ [0, 1]` via orthonormal basis projections to get `Ψ ∘ adSeriesOp X`.
  have hadOp_Ψ : ∀ X Y : lieTangent H_F hCl_F,
      Ψ (adSeriesOp X Y) = adSeriesOp (Ψ X) (Ψ Y) := by
    intro X Y
    have hspan₁ := span_lieBasis H_F hCl_F
    have hspan₂ := span_lieBasis (carrierRange L) (isClosed_carrierRange L)
    set e₁ := lieBasis H_F hCl_F
    set e₂ := lieBasis (carrierRange L) (isClosed_carrierRange L)
    have hΨ_lin : ∀ W : lieTangent H_F hCl_F,
        (Ψ W).1 = ∑ j, frobInner (e₁ j).1 W.1 • (Ψ (e₁ j)).1 := fun W ↦ by
      have hW_eq : W = ∑ j, frobInner (e₁ j).1 W.1 • e₁ j := by
        apply Subtype.ext
        conv_lhs => rw [hspan₁ W]
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      conv_lhs => rw [hW_eq]
      rw [map_sum]
      simp_rw [map_smul]
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    apply Subtype.ext
    rw [hspan₂ (Ψ (adSeriesOp X Y)), hspan₂ (adSeriesOp (Ψ X) (Ψ Y))]
    unfold linComb
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    dsimp only
    rw [adSeriesOp_apply (Ψ X) (Ψ Y),
      frobInner_adIntegral_right (Ψ X).1 (e₂ k).1 (Ψ Y).1,
      hΨ_lin (adSeriesOp X Y), frobInner_sum_right_general]
    have hterm_int : ∀ j,
        frobInner (e₂ k).1 (frobInner (e₁ j).1 (adSeriesOp X Y).1 • (Ψ (e₁ j)).1) =
          ∫ s in (0 : ℝ)..1,
            frobInner (e₁ j).1 (adKer X.1 Y.1 s) * frobInner (e₂ k).1 (Ψ (e₁ j)).1 := fun j ↦ by
      rw [frobInner_smul_right, adSeriesOp_apply,
        frobInner_adIntegral_right X.1 (e₁ j).1 Y.1, ← intervalIntegral.integral_mul_const]
    simp_rw [hterm_int]
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin (lieDimSubgroup H_F hCl_F))),
        IntervalIntegrable
          (fun s : ℝ ↦ frobInner (e₁ j).1 (adKer X.1 Y.1 s) * frobInner (e₂ k).1 (Ψ (e₁ j)).1)
          volume 0 1 := fun j _ ↦ by
      have hc : Continuous (fun s : ℝ ↦
          frobInner (e₁ j).1 (adKer X.1 Y.1 s) * frobInner (e₂ k).1 (Ψ (e₁ j)).1) :=
        ((frobRightL (e₁ j).1).continuous.comp (continuous_adKer X.1 Y.1)).mul continuous_const
      exact hc.intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum hint_j]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hWs : (Ψ ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩).1 =
        ∑ j, frobInner (e₁ j).1 (adKer X.1 Y.1 s) • (Ψ (e₁ j)).1 :=
      hΨ_lin ⟨adKer X.1 Y.1 s, adKer_mem X.2 Y.2 s⟩
    rw [← hadKer_Ψ X Y s, hWs, frobInner_sum_right_general]
    exact Finset.sum_congr rfl fun _ _ ↦ (frobInner_smul_right _ _ _).symm
  -- Step 3: Determinant conjugation `haarExpJacobian X = haarExpJacobian (Ψ X)`.
  have hjac_eq : ∀ X : lieTangent H_F hCl_F,
      haarExpJacobian X = haarExpJacobian (Ψ X) := fun X ↦ by
    unfold haarExpJacobian
    have hconj : Ψ.symm.toLinearMap ∘ₗ adSeriesOp (Ψ X) ∘ₗ Ψ.toLinearMap = adSeriesOp X := by
      ext Y : 1
      change Ψ.symm (adSeriesOp (Ψ X) (Ψ Y)) = adSeriesOp X Y
      rw [← hadOp_Ψ X Y, Ψ.symm_apply_apply]
    rw [← hconj]
    exact LinearMap.det_conj (adSeriesOp (Ψ X)) Ψ.symm
  -- Step 4: Transfer `log_haarExpJacobian_expansion L` via Killing-matched Frobenius norm.
  obtain ⟨C_L, hCL_pos, hlog_L⟩ := log_haarExpJacobian_expansion L
  have hkL_pos : 0 < killingRatio L := killingRatio_pos L
  have hcR_pos : 0 < F_sc.c_R := F_sc.hc_R_pos
  let r_J : ℝ := min (1 / 10 : ℝ) ((1 / 10 : ℝ) * Real.sqrt (killingRatio L / F_sc.c_R))
  have hrJ_pos : 0 < r_J :=
    lt_min (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hkL_pos hcR_pos)))
  let C_J : ℝ := C_L * (F_sc.c_R / killingRatio L) ^ 2
  have hCJ_pos : 0 < C_J := by dsimp [C_J]; positivity
  refine ⟨hneg, hjac_eq, r_J, C_J, hrJ_pos, min_le_left _ _, hCJ_pos, fun X hX ↦ ?_⟩
  have hnorm_rel : F_sc.c_R * frobNorm X.1 ^ 2 = killingRatio L * frobNorm (Ψ X).1 ^ 2 := by
    have hf := hfrob_Φ (eqSub.symm X) (eqSub.symm X)
    rwa [frobInner_self_eq_frobNorm_sq, frobInner_self_eq_frobNorm_sq] at hf
  have hΨ_sq : frobNorm (Ψ X).1 ^ 2 = (F_sc.c_R / killingRatio L) * frobNorm X.1 ^ 2 := by
    field_simp [hkL_pos.ne']
    linarith
  have hΨ_le10 : frobNorm (Ψ X).1 ≤ 1 / 10 := by
    have hX_rt : frobNorm X.1 ≤ (1 / 10 : ℝ) * Real.sqrt (killingRatio L / F_sc.c_R) :=
      hX.trans (min_le_right _ _)
    have hX_sq : frobNorm X.1 ^ 2 ≤ (1 / 100 : ℝ) * (killingRatio L / F_sc.c_R) := by
      have hp := pow_le_pow_left₀ (frobNorm_nonneg X.1) hX_rt 2
      rwa [mul_pow, Real.sq_sqrt (div_pos hkL_pos hcR_pos).le,
        show (1 / 10 : ℝ) ^ 2 = 1 / 100 by norm_num] at hp
    have hΨ_sq_bd : frobNorm (Ψ X).1 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [hΨ_sq]
      calc (F_sc.c_R / killingRatio L) * frobNorm X.1 ^ 2
          ≤ (F_sc.c_R / killingRatio L) * ((1 / 100 : ℝ) * (killingRatio L / F_sc.c_R)) :=
            mul_le_mul_of_nonneg_left hX_sq (div_pos hcR_pos hkL_pos).le
        _ = (1 / 10 : ℝ) ^ 2 := by field_simp [hkL_pos.ne', hcR_pos.ne']; norm_num
    nlinarith [frobNorm_nonneg (Ψ X).1]
  have hquad_eq : (F_sc.c_R / 24) * frobNorm X.1 ^ 2 =
      (killingRatio L / 24) * frobNorm (Ψ X).1 ^ 2 := by linarith
  have hpow4 : frobNorm (Ψ X).1 ^ 4 = (F_sc.c_R / killingRatio L) ^ 2 * frobNorm X.1 ^ 4 := by
    calc frobNorm (Ψ X).1 ^ 4 = (frobNorm (Ψ X).1 ^ 2) ^ 2 := by ring
      _ = ((F_sc.c_R / killingRatio L) * frobNorm X.1 ^ 2) ^ 2 := by rw [hΨ_sq]
      _ = (F_sc.c_R / killingRatio L) ^ 2 * frobNorm X.1 ^ 4 := by ring
  rw [hjac_eq X, hquad_eq]
  exact (hlog_L (Ψ X) hΨ_le10).trans_eq (by rw [hpow4]; dsimp [C_J]; ring)

/-- **`EPFC1b` (`nonTreeEuclBall_jacobian_integral_eq_evenSymm`):**
    Exact (`=`) `ξ ↦ -ξ` even-parity symmetrization identity on `{ξ : I → E | ∀ i, ‖ξ i‖ < r}`
    for any finite index type `[Fintype I]` and closed matrix subgroup `H ≤ U(d)`. -/
theorem nonTreeEuclBall_jacobian_integral_eq_evenSymm
    {d : ℕ} (H : Subgroup (Matrix.unitaryGroup (Fin d) ℂ))
    (hCl : IsClosed (H : Set (Matrix.unitaryGroup (Fin d) ℂ)))
    {I : Type*} [Fintype I] (r : ℝ)
    {Ψ : (I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))) → ℝ}
    (hΨ : Continuous Ψ) :
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let B_r : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r }
    (∫ ξ in B_r, Ψ ξ * (∏ i : I, jacEucl H hCl (ξ i)) ∂volume) =
      ∫ ξ in B_r,
        (1 / 2 : ℝ) * (Ψ ξ + Ψ (-ξ)) * (∏ i : I, jacEucl H hCl (ξ i)) ∂volume := by
  intro E B_r
  have hBr_meas : MeasurableSet B_r := by
    have heq : B_r = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r) := by
      ext ξ; simp only [B_r, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball, dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let negHomeo : (I → E) ≃ₜ (I → E) :=
    { toFun := fun ξ ↦ -ξ
      invFun := fun ξ ↦ -ξ
      left_inv := fun ξ ↦ neg_neg ξ
      right_inv := fun ξ ↦ neg_neg ξ
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have hmp_neg : MeasurePreserving negHomeo.toMeasurableEquiv
      (volume : Measure (I → E)) (volume : Measure (I → E)) := by
    change MeasurePreserving (fun ξ i ↦ negE.toMeasurableEquiv (ξ i))
      (Measure.pi fun _ : I ↦ (volume : Measure E))
      (Measure.pi fun _ : I ↦ (volume : Measure E))
    exact MeasureTheory.measurePreserving_pi
      (fun _ ↦ (volume : Measure E)) (fun _ ↦ (volume : Measure E))
      (fun _ ↦ negE.measurePreserving)
  have hjac_even : ∀ x : E, jacEucl H hCl (-x) = jacEucl H hCl x := fun x ↦ by
    unfold jacEucl
    rw [map_neg, haarExpJacobian_neg]
  let g_pos : (I → E) → ℝ := fun ξ ↦ Ψ ξ * (∏ i : I, jacEucl H hCl (ξ i))
  let g_neg : (I → E) → ℝ := fun ξ ↦ Ψ (-ξ) * (∏ i : I, jacEucl H hCl (ξ i))
  have hgp_cont : Continuous g_pos :=
    hΨ.mul (continuous_finsetProd _ fun i _ ↦
      (continuous_jacEucl H hCl).comp
        (continuous_apply i :
          Continuous fun ξ : I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) ↦ ξ i))
  have hgn_cont : Continuous g_neg :=
    (hΨ.comp continuous_neg).mul (continuous_finsetProd _ fun i _ ↦
      (continuous_jacEucl H hCl).comp
        (continuous_apply i :
          Continuous fun ξ : I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) ↦ ξ i))
  let B_cl : Set (I → E) := Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) (max r 0))
  have hcomp_cl : IsCompact B_cl := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 (max r 0)
  have hsub_cl : B_r ⊆ B_cl := fun ξ hξ i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hξ i).le.trans (le_max_left r 0)
  have hint_pos : IntegrableOn g_pos B_r volume :=
    (hgp_cont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hint_neg : IntegrableOn g_neg B_r volume :=
    (hgn_cont.continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hneg_int : (∫ ξ in B_r, g_neg ξ ∂volume) = ∫ ξ in B_r, g_pos ξ ∂volume := by
    conv_rhs =>
      rw [← integral_indicator hBr_meas, ← hmp_neg.map_eq,
        negHomeo.toMeasurableEquiv.measurableEmbedding.integral_map]
    rw [← integral_indicator hBr_meas]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ B_r
    · have hnξ : -ξ ∈ B_r := fun i ↦ by
        rw [Pi.neg_apply, norm_neg]; exact hξ i
      change B_r.indicator g_neg ξ = B_r.indicator g_pos (-ξ)
      rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hnξ]
      dsimp only [g_neg, g_pos]
      exact congrArg (Ψ (-ξ) * ·)
        (Finset.prod_congr rfl fun i _ ↦ by rw [Pi.neg_apply, hjac_even (ξ i)])
    · have hnξ : -ξ ∉ B_r := fun h ↦ hξ fun i ↦ by
        have hi := h i; rwa [Pi.neg_apply, norm_neg] at hi
      change B_r.indicator g_neg ξ = B_r.indicator g_pos (-ξ)
      rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hnξ]
  have hpt : (fun ξ : I → E ↦ (1 / 2 : ℝ) * (Ψ ξ + Ψ (-ξ)) * (∏ i : I, jacEucl H hCl (ξ i))) =
      fun ξ ↦ (1 / 2 : ℝ) * (g_pos ξ + g_neg ξ) := by
    funext ξ; dsimp [g_pos, g_neg]; ring
  rw [hpt, MeasureTheory.integral_const_mul, integral_add hint_pos hint_neg, hneg_int]
  ring

/-! ## Section 2 (`EPFC2`): `cosh` Parity Squaring & 4th-Order Curved Saddle Integral Sandwich -/

private lemma cosh_le_exp_half_sq_nonneg_epfc {u : ℝ} (hu : 0 ≤ u) :
    Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t ↦ Real.sinh t - t * Real.cosh t
  have hd_h : ∀ t : ℝ, HasDerivAt h (-(t * Real.sinh t)) t := fun t ↦ by
    have h1 := Real.hasDerivAt_sinh t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
  have hsinh_nn : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ Real.sinh t := fun {t} ht ↦ by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hh_nonpos : ∀ {x : ℝ}, 0 ≤ x → h x ≤ 0 := fun {x} hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := h) (f' := fun t ↦ -(t * Real.sinh t)) (a := 0) (b := x)
      (fun t _ ↦ hd_h t) (Continuous.intervalIntegrable (by continuity) 0 x)
    have hh0 : h 0 = 0 := by simp [h]
    have hmono := intervalIntegral.integral_mono_on hx
      (Continuous.intervalIntegrable (by continuity) 0 x)
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (fun t ht ↦ neg_nonpos.mpr (mul_nonneg ht.1 (hsinh_nn ht.1)))
    rw [intervalIntegral.integral_const, smul_zero] at hmono
    linarith [hftc, hh0, hmono]
  let g : ℝ → ℝ := fun t ↦ Real.cosh t * Real.exp (-(t ^ 2 / 2))
  have hd_g : ∀ t : ℝ, HasDerivAt g (h t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      hq.exp
    exact ((Real.hasDerivAt_cosh t).mul hexp).congr_deriv (by dsimp [h]; ring)
  have hftc_g := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := fun t ↦ h t * Real.exp (-(t ^ 2 / 2))) (a := 0) (b := u)
    (fun t _ ↦ hd_g t) (Continuous.intervalIntegrable (by continuity) 0 u)
  have hg0 : g 0 = 1 := by simp [g]
  have hmono_g := intervalIntegral.integral_mono_on hu
    (f := fun t ↦ h t * Real.exp (-(t ^ 2 / 2))) (g := fun _ ↦ (0 : ℝ))
    (Continuous.intervalIntegrable (by continuity) 0 u)
    (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
    (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (hh_nonpos ht.1) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const, smul_zero] at hmono_g
  have hgu_le : g u ≤ 1 := by linarith [hftc_g, hg0, hmono_g]
  have hmul := mul_le_mul_of_nonneg_right hgu_le (Real.exp_pos (u ^ 2 / 2)).le
  dsimp [g] at hmul
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul

/-- **`EPFC2a` (`boltzmann_evenOdd_cosh_decomp_and_sq_bounds`):**
    1. Exact parity factorization `(1 / 2) * (exp(-(E + O)) + exp(-(E - O))) = exp(-E) * cosh O`;
    2. Global two-sided bounds `1 ≤ cosh u ∧ cosh u ≤ exp(u ^ 2 / 2)` for all `u : ℝ` (zero
       smallness restriction: odd `O(β r_f³)` perturbations never decrease the integral and square
       to `O(β² r_f⁶)` on the upper bound). -/
theorem boltzmann_evenOdd_cosh_decomp_and_sq_bounds :
    (∀ E O : ℝ,
      (1 / 2 : ℝ) * (Real.exp (-(E + O)) + Real.exp (-(E - O))) =
        Real.exp (-E) * Real.cosh O) ∧
    (∀ u : ℝ, 1 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp (u ^ 2 / 2)) := by
  refine ⟨fun E O ↦ ?_, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [Real.cosh_eq, show -(E + O) = -E + (-O) by ring, show -(E - O) = -E + O by ring,
      Real.exp_add, Real.exp_add]
    ring
  · rw [Real.cosh_eq]
    have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
    have hpos : 0 < Real.exp u := Real.exp_pos u
    nlinarith
  · rcases le_or_gt 0 u with hu | hu
    · exact cosh_le_exp_half_sq_nonneg_epfc hu
    · have h := cosh_le_exp_half_sq_nonneg_epfc (by linarith : 0 ≤ -u)
      rwa [Real.cosh_neg, neg_sq] at h

private lemma faithfulHomeomorph_symm_expEucl_eq_epfc
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (v : EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    (faithfulHomeomorph F).symm
        (expEucl (faithfulRange F) (isClosed_faithfulRange F) v) =
      expElemFaithful F (chartToFaithfulLie F v).1 (chartToFaithfulLie F v).2 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  apply F.faithful
  rw [rep_expElemFaithful]
  have h1 : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
      ((faithfulHomeomorph F ((faithfulHomeomorph F).symm (expEucl H hCl v))).1 :
        Matrix (Fin d) (Fin d) ℂ) := rfl
  rw [h1, (faithfulHomeomorph F).apply_symm_apply]
  rfl

/-- **`EPFC2b` (`faithful_evenParity_quartic_saddle_integral_sandwich`):**
    Welds `FCSI2b` (`faithfulNonTreeSaddlePullback`) + `EPFC1b`
    (`nonTreeEuclBall_jacobian_integral_eq_evenSymm`) + `FQMC1h`
    (`faithful_plaquette_quartic_saddle_expansion`) + `EPFC2a` on arbitrary
    `F : FaithfulGaugeCarrier G d` (`Spin(4k)` Dirac included): proves two-sided curved
    `nonTreeHaar4D G Nc Nf` plaquette-Boltzmann saddle integral bounds around `W_bg`
    (`U_bg := extendTreeOne W_bg`) against the 4th-order `plaqQuarticOrbitalQuad +
    plaqParamagneticSpinQuad` `jacEucl`-weighted fluctuation integral on `B_fluct`, with pure
    4th-order lower error `exp(-C_quart)` (zero odd penalty) and squared-odd upper error
    `exp(C_quart + (β * B_odd) ^ 2 / 2)`. -/
theorem faithful_evenParity_quartic_saddle_integral_sandwich
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (W_bg : NonTreeLink4D Nc Nf → G)
    {β r_bg r_fluct B_odd : ℝ}
    (hβ : 0 < β) (hr_bg0 : 0 ≤ r_bg) (hr_bg : r_bg ≤ 1 / 20)
    (hrf_pos : 0 < r_fluct) (hrf_20 : r_fluct ≤ 1 / 20)
    (hrf_chart : r_fluct ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hbg : ∀ e : Link4D Nf, frobNorm (F.rep.ρ (extendTreeOne W_bg e) - 1) ≤ r_bg)
    (_hB_odd0 : 0 ≤ B_odd)
    (hodd_bd : ∀ ξ : (Site4D Nc × CellNonTreeIdx) →
        EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))),
      (∀ i, ‖ξ i‖ < r_fluct) →
      let Y := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      let U_bg := extendTreeOne W_bg
      let U_pos : Link4D Nf → G := fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2
      let U_neg : Link4D Nf → G := fun e ↦ U_bg e * expElemFaithful F (-(Y e)).1 (-(Y e)).2
      |(1 / 2 : ℝ) *
        ((∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p))) -
          (∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))))| ≤
        B_odd) :
    let H := faithfulRange F
    let hCl := isClosed_faithfulRange F
    let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
    let I := Site4D Nc × CellNonTreeIdx
    let U_bg : Link4D Nf → G := extendTreeOne W_bg
    let S_bg : ℝ := ∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p))
    let C_quart : ℝ := β * 640 * (Fintype.card (Plaquette4D Nf) : ℝ) *
      (r_bg * r_fluct ^ 3 + r_fluct ^ 4)
    let B_fluct : Set (I → E) := { ξ : I → E | ∀ i : I, ‖ξ i‖ < r_fluct }
    let Q_quart : (I → E) → ℝ := fun ξ ↦
      let Y := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
      ∑ p : Plaquette4D Nf,
        (plaqQuarticOrbitalQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1) +
          plaqParamagneticSpinQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
            (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1))
    let I_quart : ℝ := ∫ ξ in B_fluct,
      Real.exp (-β * Q_quart ξ) * (∏ i : I, jacEucl H hCl (ξ i)) ∂volume
    let S_ball : Set (NonTreeLink4D Nc Nf → G) :=
      { W | ∀ w : NonTreeLink4D Nc Nf,
          faithfulOnto F ((W_bg w)⁻¹ * W w) ∈ expBall H hCl r_fluct }
    (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg - C_quart) * I_quart ≤
      (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ∧
    (∫ W in S_ball,
        Real.exp (-β * ∑ p : Plaquette4D Nf,
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
        ∂(nonTreeHaar4D G Nc Nf)) ≤
      (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) *
        Real.exp (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2) * I_quart := by
  intro H hCl E I U_bg S_bg C_quart B_fluct Q_quart I_quart S_ball
  have hBf_meas : MeasurableSet B_fluct := by
    have heq : B_fluct = Set.univ.pi (fun _ : I ↦ Metric.ball (0 : E) r_fluct) := by
      ext ξ; simp only [B_fluct, Set.mem_ofPred_eq, Set.mem_univ_pi, Metric.mem_ball,
        dist_zero_right]
    rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  -- Step 1: Pull back `nonTreeHaar4D` integral to `B_fluct` and apply `ξ ↦ -ξ` symmetrization.
  have hcont_ext1 : Continuous (extendTreeOne : (NonTreeLink4D Nc Nf → G) → (Link4D Nf → G)) := by
    refine continuous_pi fun e ↦ ?_
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simpa only [extendTreeOne, dite_eq_left_of_eq_true (eq_true he)] using
        (continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf) :
          Continuous fun W : NonTreeLink4D Nc Nf → G ↦ W ⟨e, he⟩)
    · simpa only [extendTreeOne, dite_eq_right_of_eq_false (eq_false he)] using continuous_const
  let Φ_boltz : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
    Real.exp (-β * ∑ p : Plaquette4D Nf,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne W) p)))
  have hΦ_cont : Continuous Φ_boltz := by
    dsimp [Φ_boltz]
    refine Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun p _ ↦ continuous_const.sub (F.continuous_wilsonPlaq.comp ?_)))
    let y := p.1; let μ := p.2.1.1; let ν := p.2.1.2
    exact ((((continuous_apply (y, μ)).mul (continuous_apply (shiftSite4D y μ, ν))).mul
      (continuous_apply (shiftSite4D y ν, μ)).inv).mul (continuous_apply (y, ν)).inv).comp
      hcont_ext1
  have hpull := faithfulNonTreeSaddlePullback F hNf W_bg hΦ_cont hrf_pos hrf_chart
  dsimp only [H, hCl, E, S_ball] at hpull ⊢
  rw [hpull]
  let Ψ_pull : (I → E) → ℝ := fun ξ ↦
    Φ_boltz (fun w ↦ W_bg w *
      (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w))))
  have hΨ_cont : Continuous Ψ_pull :=
    hΦ_cont.comp (continuous_pi fun w ↦ continuous_const.mul
      ((faithfulHomeomorph F).symm.continuous.comp
        ((continuous_expEucl H hCl).comp
          (continuous_apply ((nonTreeCellEquiv hNf).symm w)))))
  have hsymm := nonTreeEuclBall_jacobian_integral_eq_evenSymm H hCl (I := I) r_fluct hΨ_cont
  dsimp only [E, B_fluct] at hsymm
  rw [hsymm]
  -- Continuity & integrability of `Q_quart` integrand on `B_fluct`.
  have hchart_cont : Continuous (fun v : E ↦ (chartToFaithfulLie F v).1) := by
    change Continuous (fun v : E ↦ (chartToLie H hCl v).1)
    exact continuous_subtype_val.comp (chartToLie H hCl).continuous
  have hY_cont : ∀ e : Link4D Nf, Continuous (fun ξ : I → E ↦
      (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1) := fun e ↦ by
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · have hfn : (fun ξ : I → E ↦
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1) =
          fun ξ ↦ (chartToFaithfulLie F (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))).1 := by
        funext ξ
        unfold treeZeroLieEmbed extendTreeZero
        rw [dite_eq_left_of_eq_true (eq_true he)]
        rfl
      rw [hfn]
      exact hchart_cont.comp (continuous_apply ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))
    · have hfn : (fun ξ : I → E ↦
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i)) e).1) =
          fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ) := by
        funext ξ
        unfold treeZeroLieEmbed extendTreeZero
        rw [dite_eq_right_of_eq_false (eq_false he)]
        rfl
      rw [hfn]
      exact continuous_const
  have hYt_cont : ∀ (p : Plaquette4D Nf) (k : Fin 4),
      Continuous (fun ξ : I → E ↦
        (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p k).1) := fun p k ↦ by
    fin_cases k <;>
      (dsimp [plaqParallelTransportFluct, faithfulAdjointConj];
       exact ((continuous_const.mul (hY_cont _)).mul continuous_const))
  have hQ_cont : Continuous Q_quart := by
    dsimp [Q_quart]
    refine continuous_finsetSum _ fun p _ ↦ ?_
    have hc0 := hYt_cont p 0; have hc1 := hYt_cont p 1
    have hc2 := hYt_cont p 2; have hc3 := hYt_cont p 3
    have hC1 : Continuous (fun ξ : I → E ↦
        (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p 0).1 +
        (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p 1).1 -
        (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p 2).1 -
        (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p 3).1) :=
      ((hc0.add hc1).sub hc2).sub hc3
    have horb : Continuous (fun ξ : I → E ↦
        plaqQuarticOrbitalQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
          (fun k ↦ (plaqParallelTransportFluct F U_bg
            (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p k).1)) := by
      unfold plaqQuarticOrbitalQuad
      exact (continuous_const.mul ((continuous_frobNorm.comp hC1).pow 2)).add
        (continuous_const.mul (continuous_frobInner_pair continuous_const (hC1.pow 2)))
    have hbch : Continuous (fun ξ : I → E ↦
        bchPlaqComm4 (fun k ↦ (plaqParallelTransportFluct F U_bg
          (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p k).1)) := by
      unfold bchPlaqComm4 lieBrack
      exact (continuous_const : Continuous fun _ : I → E ↦ (1 / 2 : ℝ)).smul
        ((((hc0.mul hc1).sub (hc1.mul hc0)).add ((hc2.mul hc3).sub (hc3.mul hc2))).sub
          (((hc0.add hc1).mul (hc2.add hc3)).sub ((hc2.add hc3).mul (hc0.add hc1))))
    have hpara : Continuous (fun ξ : I → E ↦
        plaqParamagneticSpinQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
          (fun k ↦ (plaqParallelTransportFluct F U_bg
            (treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))) p k).1)) := by
      unfold plaqParamagneticSpinQuad
      exact continuous_const.mul (continuous_frobInner_pair continuous_const hbch)
    exact horb.add hpara
  let f_symm : (I → E) → ℝ := fun ξ ↦
    (1 / 2 : ℝ) * (Ψ_pull ξ + Ψ_pull (-ξ)) * (∏ i : I, jacEucl H hCl (ξ i))
  let f_quart : (I → E) → ℝ := fun ξ ↦
    Real.exp (-β * Q_quart ξ) * (∏ i : I, jacEucl H hCl (ξ i))
  let B_cl : Set (I → E) := Set.univ.pi (fun _ : I ↦ Metric.closedBall (0 : E) r_fluct)
  have hcomp_cl : IsCompact B_cl := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 r_fluct
  have hsub_cl : B_fluct ⊆ B_cl := fun ξ hξ i _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hξ i).le
  have hjac_prod_cont : Continuous (fun ξ : I → E ↦ ∏ i : I, jacEucl H hCl (ξ i)) :=
    continuous_finsetProd _ fun i _ ↦
      (continuous_jacEucl H hCl).comp
        (continuous_apply i :
          Continuous fun ξ : I → EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)) ↦ ξ i)
  have hint_symm : IntegrableOn f_symm B_fluct volume :=
    (((continuous_const.mul (hΨ_cont.add (hΨ_cont.comp continuous_neg))).mul
      hjac_prod_cont).continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  have hint_quart : IntegrableOn f_quart B_fluct volume :=
    (((Real.continuous_exp.comp (continuous_const.mul hQ_cont)).mul
      hjac_prod_cont).continuousOn.integrableOn_compact hcomp_cl).mono_set hsub_cl
  -- Step 2: Pointwise bounds on `f_symm ξ` via `FQMC1h` + `EPFC2a`.
  have hexp0_epfc : expElemFaithful F (0 : F.lieAlg).1 (0 : F.lieAlg).2 = 1 := by
    apply F.faithful
    rw [rep_expElemFaithful, F.rep.ρ_one, Submodule.coe_zero]
    exact NormedSpace.exp_zero
  have hchart_neg : ∀ v : E, chartToFaithfulLie F (-v) = -(chartToFaithfulLie F v) := fun v ↦ by
    apply Subtype.ext
    change (chartToLie H hCl (-v)).1 = -(chartToLie H hCl v).1
    rw [map_neg]; rfl
  have hpt : ∀ ξ ∈ B_fluct,
      Real.exp (-β * S_bg - C_quart) * f_quart ξ ≤ f_symm ξ ∧
      f_symm ξ ≤ Real.exp (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2) * f_quart ξ := by
    intro ξ hξ
    let Y := treeZeroLieEmbed F hNf (fun i ↦ chartToFaithfulLie F (ξ i))
    let U_pos : Link4D Nf → G := fun e ↦ U_bg e * expElemFaithful F (Y e).1 (Y e).2
    let U_neg : Link4D Nf → G := fun e ↦ U_bg e * expElemFaithful F (-(Y e)).1 (-(Y e)).2
    have hUpos_eq : extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦ W_bg w *
        (faithfulHomeomorph F).symm (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm w)))) =
        U_pos := by
      funext e
      unfold extendTreeOne U_pos
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]
        have hUbg_e : U_bg e = W_bg ⟨e, he⟩ := by
          dsimp [U_bg]; unfold extendTreeOne; rw [dite_eq_left_of_eq_true (eq_true he)]
        have hY_e : Y e = chartToFaithfulLie F (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)) := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_left_of_eq_true (eq_true he)]
          rfl
        dsimp only [H, hCl]
        rw [hUbg_e, hY_e, faithfulHomeomorph_symm_expEucl_eq_epfc]
      · rw [dite_eq_right_of_eq_false (eq_false he)]
        have hUbg_e : U_bg e = 1 := by
          dsimp [U_bg]; unfold extendTreeOne; rw [dite_eq_right_of_eq_false (eq_false he)]
        have hY_e : Y e = 0 := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_right_of_eq_false (eq_false he)]
        rw [hUbg_e, hY_e, hexp0_epfc, mul_one]
    have hUneg_eq : extendTreeOne (fun w : NonTreeLink4D Nc Nf ↦ W_bg w *
        (faithfulHomeomorph F).symm (expEucl H hCl ((-ξ) ((nonTreeCellEquiv hNf).symm w)))) =
        U_neg := by
      funext e
      unfold extendTreeOne U_neg
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]
        have hUbg_e : U_bg e = W_bg ⟨e, he⟩ := by
          dsimp [U_bg]; unfold extendTreeOne; rw [dite_eq_left_of_eq_true (eq_true he)]
        have hY_e : -(Y e) =
            chartToFaithfulLie F ((-ξ) ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)) := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_left_of_eq_true (eq_true he), Pi.neg_apply, hchart_neg]
          rfl
        dsimp only [H, hCl]
        rw [hUbg_e, hY_e, faithfulHomeomorph_symm_expEucl_eq_epfc]
      · rw [dite_eq_right_of_eq_false (eq_false he)]
        have hUbg_e : U_bg e = 1 := by
          dsimp [U_bg]; unfold extendTreeOne; rw [dite_eq_right_of_eq_false (eq_false he)]
        have hY_e : -(Y e) = 0 := by
          unfold Y treeZeroLieEmbed extendTreeZero
          rw [dite_eq_right_of_eq_false (eq_false he), neg_zero]
        rw [hUbg_e, hY_e, hexp0_epfc, mul_one]
    have hY_bd : ∀ e : Link4D Nf, frobNorm (Y e).1 ≤ r_fluct := fun e ↦ by
      unfold Y treeZeroLieEmbed extendTreeZero
      by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
      · rw [dite_eq_left_of_eq_true (eq_true he)]
        change frobNorm (chartToLie H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩))).1 ≤ r_fluct
        rw [frobNorm_chartToLie]
        exact (hξ _).le
      · rw [dite_eq_right_of_eq_false (eq_false he), Submodule.coe_zero, frobNorm_zero]
        exact hrf_pos.le
    set S_pos : ℝ := ∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p))
    set S_neg : ℝ := ∑ p : Plaquette4D Nf, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))
    set E_act : ℝ := (1 / 2 : ℝ) * (S_pos + S_neg)
    set O_act : ℝ := (1 / 2 : ℝ) * (S_pos - S_neg)
    have hΨ_pos_eq : Ψ_pull ξ = Real.exp (-β * S_pos) := by
      dsimp only [Ψ_pull, Φ_boltz, S_pos]
      exact congrArg (fun U ↦ Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) hUpos_eq
    have hΨ_neg_eq : Ψ_pull (-ξ) = Real.exp (-β * S_neg) := by
      dsimp only [Ψ_pull, Φ_boltz, S_neg]
      exact congrArg (fun U ↦ Real.exp (-β * ∑ p : Plaquette4D Nf,
        ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) hUneg_eq
    have hcosh_id : (1 / 2 : ℝ) * (Ψ_pull ξ + Ψ_pull (-ξ)) =
        Real.exp (-β * E_act) * Real.cosh (β * O_act) := by
      rw [hΨ_pos_eq, hΨ_neg_eq]
      have hp : -β * S_pos = -((β * E_act) + (β * O_act)) := by dsimp [E_act, O_act]; ring
      have hn : -β * S_neg = -((β * E_act) - (β * O_act)) := by dsimp [E_act, O_act]; ring
      rw [hp, hn, boltzmann_evenOdd_cosh_decomp_and_sq_bounds.1 (β * E_act) (β * O_act), neg_mul]
    have heven_diff : |E_act - (S_bg + Q_quart ξ)| ≤
        640 * (Fintype.card (Plaquette4D Nf) : ℝ) * (r_bg * r_fluct ^ 3 + r_fluct ^ 4) := by
      have hsum_eq : E_act - (S_bg + Q_quart ξ) =
          ∑ p : Plaquette4D Nf,
            ((1 / 2 : ℝ) *
                (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
                  ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
              (plaqQuarticOrbitalQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1) +
                plaqParamagneticSpinQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1))) := by
        dsimp [E_act, S_pos, S_neg, S_bg, Q_quart]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]
      calc |∑ p : Plaquette4D Nf,
            ((1 / 2 : ℝ) *
                (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
                  ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
              (plaqQuarticOrbitalQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1) +
                plaqParamagneticSpinQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1)))|
          ≤ ∑ p : Plaquette4D Nf,
            |(1 / 2 : ℝ) *
                (((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_pos p)) +
                  ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_neg p))) -
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U_bg p)) -
              (plaqQuarticOrbitalQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1) +
                plaqParamagneticSpinQuad (F.rep.ρ (plaquetteHolonomy4D U_bg p))
                  (fun k ↦ (plaqParallelTransportFluct F U_bg Y p k).1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D Nf, (640 * (r_bg * r_fluct ^ 3 + r_fluct ^ 4)) :=
            Finset.sum_le_sum fun p _ ↦
              (faithful_plaquette_quartic_saddle_expansion F U_bg Y hr_bg0 hr_bg hrf_pos.le
                hrf_20 hbg hY_bd p).2
        _ = 640 * (Fintype.card (Plaquette4D Nf) : ℝ) *
              (r_bg * r_fluct ^ 3 + r_fluct ^ 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    obtain ⟨hed_lo, hed_hi⟩ := abs_le.mp heven_diff
    have hexp_lo : Real.exp (-β * S_bg - C_quart) * Real.exp (-β * Q_quart ξ) ≤
        Real.exp (-β * E_act) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hed_hi hβ.le
      dsimp [C_quart]
      linarith
    have hexp_hi : Real.exp (-β * E_act) ≤
        Real.exp (-β * S_bg + C_quart) * Real.exp (-β * Q_quart ξ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hed_lo hβ.le
      dsimp [C_quart]
      linarith
    obtain ⟨hcosh_lo, hcosh_hi⟩ := boltzmann_evenOdd_cosh_decomp_and_sq_bounds.2 (β * O_act)
    have hO_bd : |O_act| ≤ B_odd := hodd_bd ξ hξ
    have hβO_sq : (β * O_act) ^ 2 ≤ (β * B_odd) ^ 2 := by
      have hO2 : O_act ^ 2 ≤ B_odd ^ 2 := by
        rw [← sq_abs O_act]
        exact pow_le_pow_left₀ (abs_nonneg _) hO_bd 2
      have hm := mul_le_mul_of_nonneg_left hO2 (sq_nonneg β)
      nlinarith
    have hcosh_ub : Real.cosh (β * O_act) ≤ Real.exp ((β * B_odd) ^ 2 / 2) :=
      hcosh_hi.trans (Real.exp_le_exp.mpr (by linarith))
    have hjac_nn : 0 ≤ ∏ i : I, jacEucl H hCl (ξ i) :=
      Finset.prod_nonneg fun i _ ↦ (haarExpJacobian_pos (by
        rw [frobNorm_chartToLie]
        exact (hξ i).le.trans (hrf_20.trans (by norm_num)))).le
    dsimp [f_symm, f_quart]
    rw [hcosh_id]
    refine ⟨?_, ?_⟩
    · have h1 : Real.exp (-β * S_bg - C_quart) * Real.exp (-β * Q_quart ξ) ≤
          Real.exp (-β * E_act) * Real.cosh (β * O_act) :=
        hexp_lo.trans (le_mul_of_one_le_right (Real.exp_pos _).le hcosh_lo)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hjac_nn
    · have h1 : Real.exp (-β * E_act) * Real.cosh (β * O_act) ≤
          Real.exp (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2) * Real.exp (-β * Q_quart ξ) := by
        have hm := mul_le_mul hexp_hi hcosh_ub (by linarith [hcosh_lo]) (by positivity)
        calc Real.exp (-β * E_act) * Real.cosh (β * O_act)
            ≤ (Real.exp (-β * S_bg + C_quart) * Real.exp (-β * Q_quart ξ)) *
                Real.exp ((β * B_odd) ^ 2 / 2) := hm
          _ = (Real.exp (-β * S_bg + C_quart) * Real.exp ((β * B_odd) ^ 2 / 2)) *
                Real.exp (-β * Q_quart ξ) := by ring
          _ = Real.exp (-β * S_bg + C_quart + (β * B_odd) ^ 2 / 2) *
                Real.exp (-β * Q_quart ξ) := by rw [← Real.exp_add]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hjac_nn
  -- Step 3: Integrate `hpt` over `B_fluct` and multiply by `(haarChartConst H hCl) ^ |NonTree|`.
  have hc_nn : 0 ≤ (haarChartConst H hCl) ^ (Fintype.card (NonTreeLink4D Nc Nf)) :=
    pow_nonneg (haarChartConst_pos H hCl).le _
  refine ⟨?_, ?_⟩
  · have hint_lo := setIntegral_mono_on (hint_quart.const_mul _) hint_symm hBf_meas
      fun ξ hξ ↦ (hpt ξ hξ).1
    rw [MeasureTheory.integral_const_mul] at hint_lo
    have hm := mul_le_mul_of_nonneg_left hint_lo hc_nn
    simpa only [mul_assoc, f_symm, I_quart] using hm
  · have hint_hi := setIntegral_mono_on hint_symm (hint_quart.const_mul _) hBf_meas
      fun ξ hξ ↦ (hpt ξ hξ).2
    rw [MeasureTheory.integral_const_mul] at hint_hi
    have hm := mul_le_mul_of_nonneg_left hint_hi hc_nn
    simpa only [mul_assoc, f_symm, I_quart] using hm

/-! ## Section 3 (`EPFC3`): Continuity-Free First Crossing From the Top & Bare-Wilson Base -/

private lemma first_crossing_step_ind_epfc
    {P : ℕ → ℝ → Prop} {β_floor β_target c_lo c_hi : ℝ}
    (hwin : c_hi ≤ β_target - β_floor)
    (hstep : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi) :
    ∀ (n : ℕ) {k : ℕ} {β : ℝ},
      P k β → β_target < β → β - β_target < ((n + 1 : ℕ) : ℝ) * c_lo →
      ∃ m : ℕ, m ≤ k + (n + 1) ∧ ∃ β_m : ℝ, P m β_m ∧ β_floor ≤ β_m ∧ β_m ≤ β_target
  | 0, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo, hhi⟩ := hstep k β hP hgt
      have hle_t : β' ≤ β_target := by push_cast at hlt; linarith
      have hge_f : β_floor ≤ β' := by linarith
      exact ⟨k + 1, le_rfl, β', hP', hge_f, hle_t⟩
  | n + 1, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo, hhi⟩ := hstep k β hP hgt
      rcases le_or_gt β' β_target with hle_t | hgt'
      · have hge_f : β_floor ≤ β' := by linarith
        exact ⟨k + 1, by omega, β', hP', hge_f, hle_t⟩
      · have hlt' : β' - β_target < ((n + 1 : ℕ) : ℝ) * c_lo := by
          have hcast : ((n + 1 + 1 : ℕ) : ℝ) * c_lo = ((n + 1 : ℕ) : ℝ) * c_lo + c_lo := by
            push_cast; ring
          linarith
        obtain ⟨m, hm_le, β_m, hPm, hge_f, hle_t⟩ :=
          first_crossing_step_ind_epfc hwin hstep n hP' hgt' hlt'
        exact ⟨m, by omega, β_m, hPm, hge_f, hle_t⟩

/-- **`EPFC3a` (`first_crossing_from_top_into_window`):**
    1. Continuity-free, uniqueness-free, schedule-free **First-Crossing From the Top** theorem
       (`Reading Log §54.8(1)`): if `P 0 β_bare` (`β_target < β_bare`) and every state above
       `β_target` steps down by `[c_lo, c_hi]` (`0 < c_lo ≤ c_hi ≤ β_target - β_floor`), then
       some `m ≤ ⌊(β_bare - β_target) / c_lo⌋ + 1` satisfies `P m β_m` with
       `β_floor ≤ β_m ≤ β_target`;
    2. Two-sided overshoot counterexample: whenever `0 < c_h` and `β_t - β_f < c_h`, there exist
       `Q` and `β₀ > β_t` stepping down by `c_h` that skip `[β_f, β_t]` completely. -/
theorem first_crossing_from_top_into_window
    (P : ℕ → ℝ → Prop)
    {β_floor β_target β_bare c_lo c_hi : ℝ}
    (hc_lo : 0 < c_lo) (_hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hhot : β_target < β_bare)
    (hbase : P 0 β_bare)
    (hstep : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi) :
    (∃ m : ℕ, m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      ∃ β_m : ℝ, P m β_m ∧ β_floor ≤ β_m ∧ β_m ≤ β_target) ∧
    (∀ {β_f β_t c_h : ℝ}, 0 < c_h → β_t - β_f < c_h →
      ∃ (Q : ℕ → ℝ → Prop) (β₀ : ℝ),
        β_t < β₀ ∧ Q 0 β₀ ∧
        (∀ k β, Q k β → β_t < β → ∃ β', Q (k + 1) β' ∧ c_h ≤ β - β' ∧ β - β' ≤ c_h) ∧
        ¬ ∃ m β_m, Q m β_m ∧ β_f ≤ β_m ∧ β_m ≤ β_t) := by
  refine ⟨?_, fun {β_f β_t c_h} hch hgap_lt ↦ ?_⟩
  · let n : ℕ := Nat.floor ((β_bare - β_target) / c_lo)
    have hdiv_lt : (β_bare - β_target) / c_lo < ((n + 1 : ℕ) : ℝ) := by
      dsimp [n]
      exact_mod_cast Nat.lt_floor_add_one ((β_bare - β_target) / c_lo)
    have hlt : β_bare - β_target < ((n + 1 : ℕ) : ℝ) * c_lo :=
      (div_lt_iff₀ hc_lo).mp hdiv_lt
    obtain ⟨m, hm_le, β_m, hPm, hge_f, hle_t⟩ :=
      first_crossing_step_ind_epfc hwin hstep n hbase hhot hlt
    exact ⟨m, by simpa [n] using hm_le, β_m, hPm, hge_f, hle_t⟩
  · let δ : ℝ := min (c_h / 2) ((c_h - (β_t - β_f)) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    let β₀ : ℝ := β_t + δ
    let Q : ℕ → ℝ → Prop := fun k β ↦ β = β₀ - (k : ℝ) * c_h
    refine ⟨Q, β₀, by dsimp [β₀]; linarith, by simp [Q], fun k β hQ _ ↦ ?_, ?_⟩
    · refine ⟨β₀ - ((k + 1 : ℕ) : ℝ) * c_h, rfl, ?_, ?_⟩
      · rw [hQ]; push_cast; linarith
      · rw [hQ]; push_cast; linarith
    · rintro ⟨m, β_m, hQm, hge, hle⟩
      rw [hQm] at hge hle
      cases m with
      | zero =>
          simp only [Nat.cast_zero, zero_mul, sub_zero] at hle
          dsimp [β₀] at hle
          linarith
      | succ k =>
          have hm1 : c_h ≤ ((k + 1 : ℕ) : ℝ) * c_h := by
            have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            nlinarith
          have hδ_lt : δ < c_h - (β_t - β_f) :=
            lt_of_le_of_lt (min_le_right _ _) (by linarith)
          dsimp [β₀] at hge
          linarith

local instance instNeZeroBoxHalf_epfc (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxHalf4D M₀ μ) := fun μ ↦ by
  fin_cases μ
  · exact inferInstance
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩
  · exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

local instance instNeZeroBoxFull_epfc (M₀ : ℕ) [NeZero M₀] :
    ∀ μ : Fin 4, NeZero (boxFull4D M₀ μ) := fun μ ↦ by
  fin_cases μ <;> exact ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne M₀)⟩

/-- **`EPFC3b` (`bareWilson_mem_generalRangeCoupledExitTube`):**
    Unconditional `m = 0` (`sharpnesses = []`) base witness placing bare `wilsonTheory` inside
    `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect`. -/
theorem bareWilson_mem_generalRangeCoupledExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    {B_Φ β_lo β_hi C_rect β_bare : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hβ_nn : 0 ≤ β_bare) (hβ_lo : β_lo ≤ β_bare) (hβ_hi : β_bare ≤ β_hi) :
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.sideTheory = GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare ∧
      T.β_bare = β_bare ∧
      T.sharpnesses = [] ∧
      T.β_eff = β_bare ∧
      T.c_rect = 0 ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T := by
  have hpatch_zero : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      localPatchAction4D (N := N) (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U = 0 := fun U ↦ by
    unfold localPatchAction4D
    simp
  have hboltz_zero : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (U : Link4D N → G),
      dressedBoltzmann4D F.wilsonPlaq β_bare 0
        (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U' + 0) U =
        wilsonBoltzmann4D F.wilsonPlaq β_bare U := fun U ↦ by
    unfold dressedBoltzmann4D symanzikPolymerTilt
    dsimp only
    rw [hpatch_zero U]
    simp
  let T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀ :=
    { sideTheory := GradedBridgeReduction4D.wilsonTheory G F.continuous_wilsonPlaq β_bare
      β_eff := β_bare
      c_rect := 0
      Φ_loc := fun _ ↦ 0
      hΦ_cont := continuous_const
      hΦ_gi := fun _ _ ↦ rfl
      β_bare := β_bare
      hβ_bare := hβ_nn
      sharpnesses := []
      hsharp_pos := fun _ hm ↦ False.elim (List.not_mem_nil hm)
      hpush := rfl
      z_half := 1
      hz_half_pos := one_pos
      R_wrap_h := fun _ ↦ 0
      R_wrap_f := fun _ ↦ 0
      E_lf_h := fun _ ↦ 0
      E_lf_f := fun _ ↦ 0
      hR_h_cont := continuous_const
      hR_f_cont := continuous_const
      hE_h_cont := continuous_const
      hE_f_cont := continuous_const
      hdensity_half := fun U ↦ by
        rw [one_mul, add_zero, hboltz_zero U]
        rfl
      hdensity_full := fun V ↦ by
        rw [one_pow, one_mul, add_zero, hboltz_zero V]
        rfl }
  have hpart_nn : ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)],
      0 ≤ dressedPartition4D G F.wilsonPlaq β_bare 0 N
        (fun U' ↦ localPatchAction4D (fun _ : PatchLinkIdx r₀ → G ↦ (0 : ℝ)) U' + 0) := by
    intro N _
    unfold dressedPartition4D
    exact integral_nonneg fun U ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  refine ⟨T, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact
    { hr₀ := hr₀
      hBΦ_nn := hBΦ
      hβ_lo := hβ_lo
      hβ_hi := hβ_hi
      hrect_bd := by dsimp only [T]; simpa using hC_rect
      hΦ_bd := fun _ ↦ by dsimp only [T]; simpa using hBΦ
      hRw_h_bd := fun _ ↦ by norm_num
      hRw_f_bd := fun _ ↦ by norm_num
      hElf_h_l1 := by
        dsimp [T]
        simp only [abs_zero, integral_zero, one_mul]
        exact mul_nonneg (by norm_num) hpart_nn
      hElf_f_l1 := by
        dsimp [T]
        simp only [abs_zero, integral_zero, one_pow, one_mul]
        exact mul_nonneg (by norm_num) hpart_nn }

/-- **`EPFC3c` (`generalRangeExit_first_crossing_from_bareWilson`):**
    Instantiates `first_crossing_from_top_into_window` on `GeneralRangeCoupledExitTheory`:
    for any `β_bare > β_target` (`0 ≤ β_floor`), if every `T` inside
    `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect` with `T.β_eff > β_target`
    admits one downward blocking step (`T'.sharpnesses.length = T.sharpnesses.length + 1`,
    `T'.β_bare = T.β_bare`, `c_lo ≤ T.β_eff - T'.β_eff ≤ c_hi`), then within
    `m ≤ ⌊(β_bare - β_target) / c_lo⌋ + 1` steps there exists `T_m` landing inside the crossover
    window `InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect` with zero 2-loop
    schedule or continuity hypothesis. -/
theorem generalRangeExit_first_crossing_from_bareWilson
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target β_bare c_lo c_hi : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hhot : β_target < β_bare)
    (hstep_tube : ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      T.β_bare = β_bare →
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T →
      β_target < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
        T'.β_bare = β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T' ∧
        c_lo ≤ T.β_eff - T'.β_eff ∧
        T.β_eff - T'.β_eff ≤ c_hi) :
    ∃ (m : ℕ) (T_m : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀),
      m ≤ Nat.floor ((β_bare - β_target) / c_lo) + 1 ∧
      T_m.β_bare = β_bare ∧
      T_m.sharpnesses.length = m ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T_m := by
  have hβ_nn : 0 ≤ β_bare := by linarith
  have hfl_le_bare : β_floor ≤ β_bare := by linarith
  let P : ℕ → ℝ → Prop := fun k β ↦
    ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
      T.β_bare = β_bare ∧
      T.sharpnesses.length = k ∧
      T.β_eff = β ∧
      InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_bare C_rect T
  obtain ⟨T₀, _, hT₀_bare, hT₀_nil, hT₀_eff, _, hT₀_tube⟩ :=
    bareWilson_mem_generalRangeCoupledExitTube G F r₀ M₀ hr₀ hBΦ hC_rect hβ_nn hfl_le_bare le_rfl
  have hP0 : P 0 β_bare := ⟨T₀, hT₀_bare, by simp [hT₀_nil], hT₀_eff, hT₀_tube⟩
  have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' ∧ β - β' ≤ c_hi := by
    rintro k β ⟨T, hTb, hTlen, rfl, hTtube⟩ hgt
    obtain ⟨T', hT'b, hT'len, hT'tube, hlo, hhi⟩ := hstep_tube T hTb hTtube hgt
    exact ⟨T'.β_eff, ⟨T', hT'b, by rw [hT'len, hTlen], rfl, hT'tube⟩, hlo, hhi⟩
  obtain ⟨m, hm_le, β_m, ⟨T_m, hTmb, hTmlen, hTmeff, hTmtube⟩, hge_fl, hle_t⟩ :=
    (first_crossing_from_top_into_window P hc_lo hcle hwin hhot hP0 hP_step).1
  refine ⟨m, T_m, hm_le, hTmb, hTmlen, ?_⟩
  exact
    { hr₀ := hTmtube.hr₀
      hBΦ_nn := hTmtube.hBΦ_nn
      hβ_lo := hTmeff ▸ hge_fl
      hβ_hi := hTmeff ▸ hle_t
      hrect_bd := hTmtube.hrect_bd
      hΦ_bd := hTmtube.hΦ_bd
      hRw_h_bd := hTmtube.hRw_h_bd
      hRw_f_bd := hTmtube.hRw_f_bd
      hElf_h_l1 := hTmtube.hElf_h_l1
      hElf_f_l1 := hTmtube.hElf_f_l1 }

/-! ## Section 4 (`EPFC4`): General-`B_Φ` Heat-Bath Poincaré Exit & Schedule-Free `UnboundedCold` -/

/-- **`EPFC4a-1` (`exists_exitSide_for_generalRange_heatBath_gap`):**
    For any `2 ≤ r₀`, `0 ≤ B_Φ`, `0 ≤ β_max`, `0 ≤ C_rect`, `0 < γ₀`, and `d : ℕ`, there exists
    `M_min : ℕ` (`8 * r₀ ≤ M_min`, `3 * r₀ + 1 ≤ M_min`) such that for all `M₀ ≥ M_min` and all
    `|β_eff| ≤ β_max`, `|c_rect| ≤ C_rect`, both sublinear length and Poincaré scaling conditions
    of `CSXD3c` (`dressedCutMid_lazyHeatBath_cold_of_gap`) hold. -/
theorem exists_exitSide_for_generalRange_heatBath_gap
    (d r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ β_max C_rect γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hβ_max : 0 ≤ β_max) (hC_rect : 0 ≤ C_rect) (hγ₀ : 0 < γ₀) :
    ∃ M_min : ℕ,
      8 * r₀ ≤ M_min ∧
      3 * r₀ + 1 ≤ M_min ∧
      ∀ {M₀ : ℕ}, M_min ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, |β_eff| ≤ β_max → |c_rect| ≤ C_rect →
        500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ) ∧
        1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
          Real.log (Real.exp 1 +
            (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
              (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ₀ := by
  let Δ_r₀ : ℝ := 4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hΔ_pos : 0 < Δ_r₀ := by dsimp [Δ_r₀]; positivity
  let C_coeff : ℝ := max (500 * (r₀ : ℝ) * Δ_r₀) (1000 * (r₀ : ℝ) * Δ_r₀ / γ₀)
  have hCc_pos : 0 < C_coeff := lt_max_of_lt_left (by positivity)
  let K_amp : ℝ := (r₀ : ℝ) * (6 * (d : ℝ) * β_max + 12 * (d : ℝ) * C_rect + B_Φ)
  have hK_nn : 0 ≤ K_amp := by dsimp [K_amp]; positivity
  let X_thresh : ℝ := max (Real.exp 1 + K_amp) ((8 * C_coeff) ^ 2)
  let M_min : ℕ := max (8 * r₀) (Nat.ceil X_thresh + 1)
  have h8r : 8 * r₀ ≤ M_min := le_max_left _ _
  have h3r : 3 * r₀ + 1 ≤ M_min := by omega
  refine ⟨M_min, h8r, h3r, fun {M₀} hM₀ {β_eff c_rect} hβ hcr ↦ ?_⟩
  have hM_ge_X : X_thresh ≤ (M₀ : ℝ) := by
    have hceil : Nat.ceil X_thresh < M₀ := by
      have h1 : Nat.ceil X_thresh + 1 ≤ M_min := le_max_right _ _
      omega
    exact (Nat.le_ceil X_thresh).trans (by exact_mod_cast hceil.le)
  have hM_ge_K1 : Real.exp 1 + K_amp ≤ (M₀ : ℝ) := (le_max_left _ _).trans hM_ge_X
  have hM_ge_sq : (8 * C_coeff) ^ 2 ≤ (M₀ : ℝ) := (le_max_right _ _).trans hM_ge_X
  have hM_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by linarith
  set s := Real.sqrt (M₀ : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hM_pos
  have hs_sq : s ^ 2 = (M₀ : ℝ) := Real.sq_sqrt hM_pos.le
  have h8C_le_s : 8 * C_coeff ≤ s := by
    have h1 := Real.sqrt_le_sqrt hM_ge_sq
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 8 * C_coeff)] at h1
  have hK_cur_le : (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) ≤ K_amp := by
    dsimp [K_amp]
    refine mul_le_mul_of_nonneg_left ?_ hr₀_pos.le
    linarith [mul_le_mul_of_nonneg_left hβ (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ)),
      mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 12 * (d : ℝ))]
  set Λ := Real.exp 1 +
    (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) * (M₀ : ℝ) ^ 3
  have hΛ_pos : 0 < Λ := by
    dsimp [Λ]
    have hnn : 0 ≤ (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
        (M₀ : ℝ) ^ 3 := by positivity
    linarith [Real.exp_pos 1]
  have hΛ_le_s8 : Λ ≤ s ^ 8 := by
    have hM3_ge1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ 3 := one_le_pow₀ hM_ge1
    have h1 : Λ ≤ (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 := by
      dsimp [Λ]
      have hm := mul_le_mul_of_nonneg_right hK_cur_le (by positivity : (0 : ℝ) ≤ (M₀ : ℝ) ^ 3)
      have he_le : Real.exp 1 ≤ Real.exp 1 * (M₀ : ℝ) ^ 3 :=
        le_mul_of_one_le_right (Real.exp_pos 1).le hM3_ge1
      linarith
    have h2 : (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3 ≤ (M₀ : ℝ) ^ 4 := by
      calc (Real.exp 1 + K_amp) * (M₀ : ℝ) ^ 3
          ≤ (M₀ : ℝ) * (M₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM_ge_K1 (by positivity)
        _ = (M₀ : ℝ) ^ 4 := by ring
    have hs8 : (M₀ : ℝ) ^ 4 = s ^ 8 := by
      calc (M₀ : ℝ) ^ 4 = (s ^ 2) ^ 4 := by rw [hs_sq]
        _ = s ^ 8 := by ring
    linarith
  have hlogΛ_le : Real.log Λ ≤ 8 * s := by
    have hl1 : Real.log Λ ≤ Real.log (s ^ 8) := Real.log_le_log hΛ_pos hΛ_le_s8
    rw [Real.log_pow] at hl1
    have hl2 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    push_cast at hl1
    linarith
  have hlog_nn : 0 ≤ Real.log Λ := by
    have hΛ_ge1 : 1 ≤ Λ := by
      dsimp [Λ]
      have hnn : 0 ≤ (r₀ : ℝ) * (6 * (d : ℝ) * |β_eff| + 12 * (d : ℝ) * |c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3 := by positivity
      linarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_nonneg hΛ_ge1
  have hmain_Cc : C_coeff * Real.log Λ ≤ (M₀ : ℝ) := by
    calc C_coeff * Real.log Λ
        ≤ C_coeff * (8 * s) := mul_le_mul_of_nonneg_left hlogΛ_le hCc_pos.le
      _ = (8 * C_coeff) * s := by ring
      _ ≤ s * s := mul_le_mul_of_nonneg_right h8C_le_s hs_pos.le
      _ = (M₀ : ℝ) := by rw [← sq, hs_sq]
  refine ⟨?_, ?_⟩
  · have hc1 : 500 * (r₀ : ℝ) * Δ_r₀ ≤ C_coeff := le_max_left _ _
    exact (mul_le_mul_of_nonneg_right hc1 hlog_nn).trans hmain_Cc
  · rw [div_le_iff₀ hM_pos]
    have hc2 : 1000 * (r₀ : ℝ) * Δ_r₀ / γ₀ ≤ C_coeff := le_max_right _ _
    have hm := (mul_le_mul_of_nonneg_right hc2 hlog_nn).trans hmain_Cc
    have hm' := mul_le_mul_of_nonneg_right hm hγ₀.le
    have hlhs : (1000 * (r₀ : ℝ) * Δ_r₀ / γ₀ * Real.log Λ) * γ₀ =
        1000 * (r₀ : ℝ) * Δ_r₀ * Real.log Λ := by field_simp [hγ₀.ne']
    linarith

/-- **`EPFC4a-2` (`generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap`):**
    Welds `CSXD3c` (`dressedCutMid_lazyHeatBath_cold_of_gap`, `≤ 1 / 160`) with `FCSI4c`
    (`generalRangeCoupledExit_defect_close_to_dressed`, `≤ 1 / 160`) to prove
    `theoryDefect G T.sideTheory M₀ ≤ 1 / 80` on `InGeneralRangeCoupledExitTube` for arbitrary
    patch ceiling `B_Φ ≥ 0`. -/
theorem generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ M₀ : ℕ) [NeZero M₀]
    {B_Φ β_lo β_hi C_rect γ : ℝ}
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀)
    (htube : InGeneralRangeCoupledExitTube G F r₀ B_Φ β_lo β_hi C_rect T)
    (hγ0 : 0 ≤ γ)
    (hlen : 500 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * |T.β_eff| + 12 * (d : ℝ) * |T.c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) ≤ (M₀ : ℝ))
    (hgap_scale : 1000 * (r₀ : ℝ) * (4 * ((r₀ + 1 : ℕ) : ℝ) ^ 8) *
      Real.log (Real.exp 1 +
        (r₀ : ℝ) * (6 * (d : ℝ) * |T.β_eff| + 12 * (d : ℝ) * |T.c_rect| + B_Φ) *
          (M₀ : ℝ) ^ 3) / (M₀ : ℝ) ≤ γ)
    (hpoinc_half : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f)
    (hpoinc_full : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
        Measure.Obs f Kf → IsGaugeInvariantObs f →
        γ * gibbsVar (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f ≤
          heatBathDirichlet (probHaar G)
            (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq T.β_eff T.c_rect
              T.Φ_loc τ u) f) :
    GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ 1 / 80 := by
  have hclose := generalRangeCoupledExit_defect_close_to_dressed G F r₀ B_Φ β_lo β_hi C_rect M₀ T
    htube
  have hs_conj : ∀ h x : G, F.wilsonPlaq (h * x * h⁻¹) = F.wilsonPlaq x := fun h x ↦ by
    change (Matrix.trace (F.rep.ρ (h * x * h⁻¹))).re = (Matrix.trace (F.rep.ρ x)).re
    rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_comm (F.rep.ρ h * F.rep.ρ x) (F.rep.ρ h⁻¹),
      ← Matrix.mul_assoc, ← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one, Matrix.one_mul]
  have hs_abs : ∀ g : G, |F.wilsonPlaq g| ≤ (d : ℝ) := abs_charPlaq_le_dim G F.rep
  have hdressed := dressedCutMid_lazyHeatBath_cold_of_gap (L := M₀) htube.hr₀
    F.continuous_wilsonPlaq hs_conj hs_abs T.β_eff T.c_rect T.hΦ_cont T.hΦ_gi htube.hΦ_bd
    hγ0 hlen hgap_scale hpoinc_half hpoinc_full
  linarith [(abs_le.mp hclose).2, (abs_le.mp hdressed).2]

/-- **`EPFC4b` (`faithful_unboundedCold_of_firstCrossing_and_window_gap`):**
    Schedule-free, continuity-free `[SimplyConnectedSpace G_sc]` + `F_sc : FaithfulGaugeCarrier`
    Layer-1 weld (`Spin(4k)` Dirac included, contrasted with `¬ SimplyConnectedSpace (SONGroup 3)`):
    given (1) one-step downward `InGeneralRangeCoupledExitTube` progress above `β_target` with
    `M₀`-independent `(B_Φ, C_rect, c_lo, c_hi)` (`0 < c_lo ≤ c_hi ≤ β_target - β_floor`,
    `0 ≤ β_floor`) and (2) a uniform `dressedCutMidBoltzmann4D` gauge-invariant heat-bath Poincaré
    lower bound `γ₀ > 0` across the crossover window `[β_floor, β_target]`, proves that **every**
    `β_bare > β_target` is cold (`swapDefect4D ≤ 1 / 80` and `cubicDefect ≤ 1 / 120`) at
    arbitrarily large box sizes `N ≥ N_min`, yielding both `UnboundedCold (swapDefect4D ...)` and
    `UnboundedCold (cubicDefect ...)`. -/
theorem faithful_unboundedCold_of_firstCrossing_and_window_gap
    (G_sc : Type*) [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo c_hi γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hcle : c_lo ≤ c_hi) (hwin : c_hi ≤ β_target - β_floor)
    (hγ₀ : 0 < γ₀)
    (hstep_tube : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      ∀ {β_bare : ℝ}, β_target < β_bare →
      ∀ (T : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀),
        T.β_bare = β_bare →
        InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T →
        β_target < T.β_eff →
        ∃ T' : GeneralRangeCoupledExitTheory G_sc d_sc F_sc r₀ B_Φ M₀,
          T'.β_bare = β_bare ∧
          T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
          InGeneralRangeCoupledExitTube G_sc F_sc r₀ B_Φ β_floor β_bare C_rect T' ∧
          c_lo ≤ T.β_eff - T'.β_eff ∧
          T.β_eff - T'.β_eff ≤ c_hi)
    (hwin_poinc : ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G_sc) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
        (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G_sc) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G_sc)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F_sc.wilsonPlaq
                  β_eff c_rect Φ τ u) f)) :
    (∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1)) ∧
    ¬ SimplyConnectedSpace (SONGroup 3) ∧
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120) ∧
    UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) ∧
    UnboundedCold (cubicDefect G_sc F_sc.rep) := by
  have hsc : ∀ γ : Path (1 : G_sc) 1, Path.Homotopic γ (Path.refl 1) :=
    fun γ ↦ SimplyConnectedSpace.paths_homotopic γ (Path.refl 1)
  have hnot_so3 : ¬ SimplyConnectedSpace (SONGroup 3) :=
    so3_not_simplyConnectedSpace_and_guard_refusal.1
  have htarget_nn : 0 ≤ β_target := by linarith
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d_sc r₀ hr₀ hBΦ htarget_nn hC_rect hγ₀
  have hevery_hot : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 ∧
        cubicDefect G_sc F_sc.rep β_bare (8 * N) ≤ 1 / 120 := by
    intro β_bare hhot N_min
    let M₀ : ℕ := max M_min (N_min + 1)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero M₀ := ⟨hM₀_pos.ne'⟩
    have hM_ge_min : M_min ≤ M₀ := le_max_left _ _
    have h3r_M₀ : 3 * r₀ + 1 ≤ M₀ := h3r_min.trans hM_ge_min
    have h8r_M₀ : 8 * r₀ ≤ M₀ := h8r_min.trans hM_ge_min
    obtain ⟨m, T_m, _, hTm_bare, hTm_len, hTm_tube⟩ :=
      generalRangeExit_first_crossing_from_bareWilson G_sc F_sc r₀ M₀ hr₀ hBΦ hC_rect
        hfloor_nn hc_lo hcle hwin hhot (hstep_tube M₀ h3r_M₀ hhot)
    have hβeff_abs : |T_m.β_eff| ≤ β_target :=
      abs_le.mpr ⟨by linarith [hTm_tube.hβ_lo], hTm_tube.hβ_hi⟩
    obtain ⟨hlen_m, hgap_m⟩ := hscale_min hM_ge_min hβeff_abs hTm_tube.hrect_bd
    obtain ⟨hpoinc_h, hpoinc_f⟩ := hwin_poinc M₀ h8r_M₀ hTm_tube.hβ_lo hTm_tube.hβ_hi
      hTm_tube.hrect_bd T_m.hΦ_cont T_m.hΦ_gi hTm_tube.hΦ_bd
    have htd_cold := generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
      G_sc F_sc r₀ M₀ T_m hTm_tube hγ₀.le hlen_m hgap_m hpoinc_h hpoinc_f
    let N : ℕ := 2 ^ m * M₀
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge_M₀ : M₀ ≤ N := by
      dsimp [N]
      calc M₀ = 1 * M₀ := (one_mul M₀).symm
        _ ≤ 2 ^ m * M₀ := Nat.mul_le_mul_right M₀ h2m_pos
    have hN_ge_Nmin : N_min ≤ N :=
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge_M₀)
    have hN_pos : 0 < N := lt_of_lt_of_le hM₀_pos hN_ge_M₀
    have hβ_nn : 0 ≤ β_bare := by linarith
    have : NeZero (2 ^ T_m.sharpnesses.length * M₀) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G_sc T_m.sideTheory M₀ =
        swapDefect4D G_sc F_sc.wilsonPlaq β_bare N := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G_sc F_sc.continuous_wilsonPlaq
          T_m.sharpnesses _ M₀,
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G_sc F_sc.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * M₀),
        hTm_bare, hTm_len]
    have hswap_le : swapDefect4D G_sc F_sc.wilsonPlaq β_bare N ≤ 1 / 80 := htd_eq ▸ htd_cold
    have hcub_le := (cubicDefect_eight_mul_le_bar_of_swapDefect_le_bar G_sc F_sc.rep
      hβ_nn hN_pos hswap_le).1
    exact ⟨N, hN_ge_Nmin, hN_pos, hswap_le, hcub_le⟩
  have hunb_swap : UnboundedCold (swapDefect4D G_sc F_sc.wilsonPlaq) := by
    intro β_min
    let β_bare : ℝ := max β_min (β_target + 1)
    have hhot : β_target < β_bare := lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
    obtain ⟨N, _, hN_pos, hswap, _⟩ := hevery_hot hhot 1
    exact ⟨β_bare, le_max_left _ _, N, hN_pos, hswap⟩
  have hunb_cub : UnboundedCold (cubicDefect G_sc F_sc.rep) :=
    (unboundedCold_cubicDefect_iff_swapDefect4D G_sc F_sc.rep).mpr hunb_swap
  exact ⟨hsc, hnot_so3, hevery_hot, hunb_swap, hunb_cub⟩

end

end Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
