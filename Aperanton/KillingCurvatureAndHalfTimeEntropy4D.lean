/-
  Aperanton/KillingCurvatureAndHalfTimeEntropy4D.lean --
    Non-Abelian `linkForceCurl` Vorticity (`killingRatio L > 0` vs. Abelian `U(1)` Vanishing)
    and Unconditional Doubled-Box Half-Time Entropy Compression (`KE1`–`KE4`).

  Serves:
    `DOCS/III-KILLING-CURVATURE-AND-HALFTIME-ENTROPY-4D-PREREGISTRATION.md`
    (staked at `487f9a4042`, strictly before any line of this module).

  Summary of Deliverables (`KE1`–`KE4`):
    * `KE1` (`commGroup_linkMul_comm`, `commGroup_mixedDiff_eq_zero`, `lieBracketTangent`,
            `linkForceDeriv`, `linkForceCurl`, `linkForceCurl_eq_neg_linkForceAlong_bracket`,
            `sum_linkForceCurl_sq_eq_killingRatio`, `vorticity_force_identity`,
            `vorticity_sq_expect_le`, `simple_meanAction_eq_vorticity`,
            `simple_defectSlope_eq_vorticity`):
        Breaks the Abelian `U(1)` glass between `KillingBasisForceIdentity4D` and
        `SimpleLieKillingCasimir4D`:
        - On any `[CommGroup G']`, `linkMul e₀ g₁ (linkMul e₀ g₂ U) = linkMul e₀ g₂ (linkMul e₀ g₁ U)`,
          so link mixed differences vanish identically at every configuration;
        - On any compact connected simple Lie group `(G, L)` (`0 < killingRatio L`),
          `linkForceCurl L X Y e₀ U = -linkForceAlong L (lieBracketTangent L X Y) e₀ U`,
          `∑_{a,b} (linkForceCurl L e_a e_b e₀ U)^2 = killingRatio L * ∑_c (linkForceAlong L e_c e₀ U)^2`
          pointwise at every configuration `U`,
          `β * ∑_{a,b} E[(linkForceCurl)^2] = killingRatio L * (lieDim L / L.repDim) * E[stapleSumRange]`
          at every real `β`, `∑_{a,b} E[(linkForceCurl)^2] ≤ 6 * killingRatio L * lieDim L / β` for `0 < β`,
          and `DefectSlopeLocalShift4D.su2_defectSlope_eq_force` generalizes to all compact connected
          simple Lie groups via `1 / killingRatio L`.
    * `KE2` (`td3_excited_weight_nonneg_and_le`, `hasDerivAt_defect_le_entropy_of_oneSided`):
        Bridges `SliceTransferDeriv4D.hasDerivAt_defect_levels` (`TD3`) to the Gibbs entropy
        division-meter `W = ∑ r_k log(1 / r_k)` of `GibbsLogSlopeLevels` WITHOUT requiring `g_k' ≤ 0`
        (no spectral gap opens): whenever the excited sum `S ≤ 1`, every `TD3` weight satisfies
        `0 ≤ r_k / (1 + S) - r_k^2 / (1 + Q) ≤ r_k` (`(1 + Q) - r_k (1 + S) ≥ (1 - r_k)^2 ≥ 0`),
        so only the one-sided gap-closing bound `(Uᵀ M' U)_{kk} / λ_k - (Uᵀ M' U)_{k₀ k₀} / λ_{k₀} ≤
        c₁ log(λ_{k₀} / λ_k)` is needed to obtain `A'(β) ≤ 2 c₁ W`.
    * `KE3` (`levels_entropy_le_of_halfTime_le_half`, `q0_4d_le_of_le_seventy_five`,
            `halfTime_trace_eventually_le_seventy_five`, `gramModeEntropy`,
            `doubled_box_halfTime_entropy_eventually_le`):
        Proves `2 * ∑ i, w i * log(1 / w i) ≤ (2 / (1 - a')^2) * A * log(1 / A)` for any finite
        family `0 ≤ w i ≤ 1` satisfying an absolute half-time bound `∑ i, √(w i) ≤ H₀ ≤ 1 / 2` and
        `A ≤ a' < 1` (with zero `0 < w i` hypothesis and zero additive log penalty because
        `A ≤ 2 S ≤ 2 H₀ ≤ 1`); combines with `D25` (`six_step_4d_halfbox_bound`) at the sublevel
        bar `1 / 75` (`q0_4d ≤ 12 / 100`, `H ≤ 8 / 100 ≤ 1 / 2`) and
        `swapDefect4D_double_of_le_seventy_five` (`A_{2N} ≤ 1 / 80 ≤ 1 / 75`) to discharge the
        half-time entropy bound unconditionally on `gramSlice` of the doubled box `2N` over `(4N)³`
        for all sufficiently large truncations `K`.
    * `KE4` (`coldWithARate_of_sublevel_vorticity_shift`, `unboundedCold_of_linear_vorticity_shift`):
        Welds `KE1` (`simple_defectSlope_eq_vorticity`) with `SwapDefectSublevelSlopeAll4D` (`Klitys`)
        and `RungOrbitUnboundedCold4D`.

  Honest Scope & Strict Clay Spec §105 / Law 51 Candor:
    Exact lattice Schwinger–Dyson, Lie Casimir, and Jensen/trace inequalities carry `W = 0`.
    Neither `(UNB)` nor the four-dimensional continuum Yang–Mills mass gap is claimed proved here;
    the remaining open input for `(UNB)` is bounding the finite-volume vorticity shift (or the
    one-sided Gram gap-closing rate uniformly in truncation `K` and dyadic scale `N = 2^k M` on
    the sublevel `swapDefect4D ≤ 1 / 75`).
    Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.KillingBasisForceIdentity4D
import Aperanton.DefectSlopeLocalShift4D
import Aperanton.SliceTransferDeriv4D
import Aperanton.GibbsLogSlopeLevels

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.ClayYangMillsDefs Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.UnboundedCold Aperanton.Psychrotes
open Aperanton.LatticeStressSliceAndWard4D Aperanton.LinkForceSchwingerDyson4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.TraceRung Aperanton.SliceTransferDeriv4D Aperanton.GibbsDefectControl

namespace Aperanton.KillingCurvatureAndHalfTimeEntropy4D

noncomputable section

/-! ## Section 1. `KE1`: Breaking the `U(1)` Glass — Abelian Vanishing vs. Non-Abelian `linkForceCurl` Vorticity -/

section AbelianFoil

/-- On any commutative group `G'` (e.g. `Circle` / `U(1)` or `T^r`), left-multiplying a link `e₀`
    by `g₁` and `g₂` commutes identically at every lattice configuration `U`. -/
theorem commGroup_linkMul_comm {G' : Type*} [CommGroup G'] {N : Fin 4 → ℕ}
    (e₀ : Link4D N) (g₁ g₂ : G') (U : Link4D N → G') :
    linkMul e₀ g₁ (linkMul e₀ g₂ U) = linkMul e₀ g₂ (linkMul e₀ g₁ U) := by
  rw [LinkForceSchwingerDyson4D.linkMul_linkMul,
    LinkForceSchwingerDyson4D.linkMul_linkMul, mul_comm]

/-- **Abelian Overpass Vanishing (`commGroup_mixedDiff_eq_zero`):**
    On any commutative group `G'`, the antisymmetrized mixed link difference of every observable
    `F : (Link4D N → G') → ℝ` vanishes identically at every link `e₀`, elements `g₁, g₂`, and
    configuration `U`. -/
theorem commGroup_mixedDiff_eq_zero {G' : Type*} [CommGroup G'] {N : Fin 4 → ℕ}
    (F : (Link4D N → G') → ℝ) (e₀ : Link4D N) (g₁ g₂ : G') (U : Link4D N → G') :
    F (linkMul e₀ g₁ (linkMul e₀ g₂ U)) - F (linkMul e₀ g₂ (linkMul e₀ g₁ U)) = 0 := by
  rw [commGroup_linkMul_comm, sub_self]

end AbelianFoil

section NonAbelianCurl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)
  {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Lie commutator `[X, Y] = X * Y - Y * X` packaged in `rangeTangent L`. -/
def lieBracketTangent (X Y : rangeTangent L) : rangeTangent L :=
  ⟨X.1 * Y.1 - Y.1 * X.1, lieTangent_commutator_mem X.2 Y.2⟩

/-- Directional derivative of `linkForceAlong L Y e₀` along the one-parameter subgroup `oneParam L X`
    acting on the same link `e₀`. -/
def linkForceDeriv (X Y : rangeTangent L) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  deriv (fun t : ℝ ↦ linkForceAlong L Y e₀ (linkMul e₀ (oneParam L X t) U)) 0

/-- Antisymmetrized non-Abelian force curl `[\mathcal{L}_X, \mathcal{L}_Y] (stapleSumRange)` at link `e₀`. -/
def linkForceCurl (X Y : rangeTangent L) (e₀ : Link4D N)
    (U : Link4D N → carrierRange L) : ℝ :=
  linkForceDeriv L X Y e₀ U - linkForceDeriv L Y X e₀ U

lemma trPair_add (A B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L) :
    trPair L (A + B) V = trPair L A V + trPair L B V := by
  unfold trPair
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

lemma trPair_sub (A B : Matrix (Fin L.repDim) (Fin L.repDim) ℂ) (V : carrierRange L) :
    trPair L (A - B) V = trPair L A V - trPair L B V := by
  unfold trPair
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

/-- Closed form of the mixed directional derivative of a single staple plaquette `p` along two
    tangent vectors `X, Y : rangeTangent L`:
    `d/dt|_{0} plaqD1 L Y e₀ p (linkMul e₀ (oneParam L X t) U) = trPair L (Y.1 * X.1) (V U)`. -/
theorem exists_plaq_mixed_form (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    {p : Plaquette4D N} (hp : p ∈ linkStaplePlaquettes N e₀) :
    ∃ V : (Link4D N → carrierRange L) → carrierRange L, Continuous V ∧
      (∀ (Z : rangeTangent L) (U : Link4D N → carrierRange L),
        plaqD1 L Z e₀ p U = trPair L Z.1 (V U)) ∧
      (∀ (X Y : rangeTangent L) (U : Link4D N → carrierRange L),
        HasDerivAt (fun t : ℝ ↦ plaqD1 L Y e₀ p (linkMul e₀ (oneParam L X t) U))
          (trPair L (Y.1 * X.1) (V U)) 0) := by
  obtain ⟨V, hVc, hV⟩ := class_shape hN e₀ hp (s := matrixPlaq L)
    (fun h u ↦ charPlaq_conj (carrierRange L) (carrierRangeRep L) h u)
    (fun u ↦ charPlaq_inv (carrierRange L) (carrierRangeRep L) u)
  have hD1_shift : ∀ (X Y : rangeTangent L) (U : Link4D N → carrierRange L) (t : ℝ),
      plaqD1 L Y e₀ p (linkMul e₀ (oneParam L X t) U) =
        (Matrix.trace (((V U).1.1 * Y.1) * NormedSpace.exp (t • X.1))).re := by
    intro X Y U t
    unfold plaqD1
    have hfun : (fun τ : ℝ ↦ matrixPlaq L
        (plaquetteHolonomy4D (linkMul e₀ (oneParam L Y τ) (linkMul e₀ (oneParam L X t) U)) p)) =
        fun τ : ℝ ↦ (Matrix.trace ((NormedSpace.exp (t • X.1) * (V U).1.1) *
          NormedSpace.exp (τ • Y.1))).re := by
      funext τ
      rw [LinkForceSchwingerDyson4D.linkMul_linkMul, hV U, matrixPlaq_eq_trPair]
      unfold trPair
      rw [Matrix.one_mul]
      change (Matrix.trace ((V U).1.1 * (NormedSpace.exp (τ • Y.1) *
        NormedSpace.exp (t • X.1)))).re = _
      have htr : Matrix.trace ((V U).1.1 * (NormedSpace.exp (τ • Y.1) *
          NormedSpace.exp (t • X.1))) =
          Matrix.trace ((NormedSpace.exp (t • X.1) * (V U).1.1) *
            NormedSpace.exp (τ • Y.1)) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [htr]
    rw [hfun]
    have hd := (hasDerivAt_re_trace_mul_exp (NormedSpace.exp (t • X.1) * (V U).1.1) Y.1 0).deriv
    rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at hd
    rw [hd]
    have htr2 : Matrix.trace (Y.1 * (NormedSpace.exp (t • X.1) * (V U).1.1)) =
        Matrix.trace (((V U).1.1 * Y.1) * NormedSpace.exp (t • X.1)) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    rw [htr2]
  refine ⟨V, hVc, fun Z U ↦ ?_, fun X Y U ↦ ?_⟩
  · have h0 := hD1_shift Z Z U 0
    rw [oneParam_zero, linkMul_one_eq, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      Matrix.trace_mul_comm] at h0
    exact h0
  · have hfun : (fun t : ℝ ↦ plaqD1 L Y e₀ p (linkMul e₀ (oneParam L X t) U)) =
        fun t : ℝ ↦ (Matrix.trace (((V U).1.1 * Y.1) * NormedSpace.exp (t • X.1))).re :=
      funext (hD1_shift X Y U)
    rw [hfun]
    have hd := hasDerivAt_re_trace_mul_exp ((V U).1.1 * Y.1) X.1 0
    have hval : (Matrix.trace (X.1 * ((V U).1.1 * Y.1) * NormedSpace.exp ((0 : ℝ) • X.1))).re =
        trPair L (Y.1 * X.1) (V U) := by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.mul_one]
      unfold trPair
      have htr : Matrix.trace (X.1 * ((V U).1.1 * Y.1)) =
          Matrix.trace ((Y.1 * X.1) * (V U).1.1) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      rw [htr]
    exact hd.congr_deriv hval

/-- **Exact Non-Abelian Commutator Force Identity (`linkForceCurl_eq_neg_linkForceAlong_bracket`):**
    At every link `e₀`, tangent vectors `X, Y`, and lattice configuration `U`,
    `linkForceCurl L X Y e₀ U = -linkForceAlong L (lieBracketTangent L X Y) e₀ U`
    (reflecting `[\mathcal{L}_X, \mathcal{L}_Y] = -\mathcal{L}_{[X, Y]}` for left link multiplication). -/
theorem linkForceCurl_eq_neg_linkForceAlong_bracket (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (X Y : rangeTangent L) (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    linkForceCurl L X Y e₀ U = -linkForceAlong L (lieBracketTangent L X Y) e₀ U := by
  have hdXY : HasDerivAt (fun t : ℝ ↦ linkForceAlong L Y e₀ (linkMul e₀ (oneParam L X t) U))
      (∑ p ∈ linkStaplePlaquettes N e₀,
        deriv (fun t : ℝ ↦ plaqD1 L Y e₀ p (linkMul e₀ (oneParam L X t) U)) 0) 0 := by
    unfold linkForceAlong
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    obtain ⟨V, -, -, hmix⟩ := exists_plaq_mixed_form L hN e₀ hp
    exact (hmix X Y U).congr_deriv (hmix X Y U).deriv.symm
  have hdYX : HasDerivAt (fun t : ℝ ↦ linkForceAlong L X e₀ (linkMul e₀ (oneParam L Y t) U))
      (∑ p ∈ linkStaplePlaquettes N e₀,
        deriv (fun t : ℝ ↦ plaqD1 L X e₀ p (linkMul e₀ (oneParam L Y t) U)) 0) 0 := by
    unfold linkForceAlong
    refine HasDerivAt.fun_sum fun p hp ↦ ?_
    obtain ⟨V, -, -, hmix⟩ := exists_plaq_mixed_form L hN e₀ hp
    exact (hmix Y X U).congr_deriv (hmix Y X U).deriv.symm
  unfold linkForceCurl linkForceDeriv
  rw [hdXY.deriv, hdYX.deriv]
  unfold linkForceAlong
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨V, -, hZ, hmix⟩ := exists_plaq_mixed_form L hN e₀ hp
  rw [(hmix X Y U).deriv, (hmix Y X U).deriv, hZ (lieBracketTangent L X Y) U]
  unfold lieBracketTangent
  dsimp only
  rw [trPair_sub]
  ring

theorem continuous_linkForceCurl (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    (X Y : rangeTangent L) : Continuous (linkForceCurl L X Y e₀) := by
  have hfun : linkForceCurl L X Y e₀ =
      fun U ↦ -linkForceAlong L (lieBracketTangent L X Y) e₀ U :=
    funext (linkForceCurl_eq_neg_linkForceAlong_bracket L hN X Y e₀)
  rw [hfun]
  exact (continuous_linkForceAlong L hN e₀ (lieBracketTangent L X Y)).neg

lemma linkForceAlong_add (hN : ∀ μ : Fin 4, 2 ≤ N μ) (Z₁ Z₂ : rangeTangent L)
    (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    linkForceAlong L (Z₁ + Z₂) e₀ U =
      linkForceAlong L Z₁ e₀ U + linkForceAlong L Z₂ e₀ U := by
  unfold linkForceAlong
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  rw [(hV (Z₁ + Z₂) U).1, (hV Z₁ U).1, (hV Z₂ U).1]
  exact trPair_add L Z₁.1 Z₂.1 (V U)

lemma linkForceAlong_smul (hN : ∀ μ : Fin 4, 2 ≤ N μ) (c : ℝ) (Z : rangeTangent L)
    (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    linkForceAlong L (c • Z) e₀ U = c * linkForceAlong L Z e₀ U := by
  unfold linkForceAlong
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨V, -, -, hV⟩ := exists_plaq_form_zero L hN e₀ hp
  rw [(hV (c • Z) U).1, (hV Z U).1]
  exact trPair_smul L c Z.1 (V U)

lemma linkForceAlong_sum {ι : Type*} (hN : ∀ μ : Fin 4, 2 ≤ N μ) (s : Finset ι)
    (α : ι → ℝ) (v : ι → rangeTangent L) (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    linkForceAlong L (∑ i ∈ s, α i • v i) e₀ U =
      ∑ i ∈ s, α i * linkForceAlong L (v i) e₀ U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : rangeTangent L) = (0 : ℝ) • (0 : rangeTangent L) := (zero_smul ℝ _).symm
    rw [h0, linkForceAlong_smul L hN 0 0 e₀ U, zero_mul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, linkForceAlong_add L hN, linkForceAlong_smul L hN, ih,
      Finset.sum_insert ha]

/-- Tangent-algebra-valued link force vector `F_𝔤(e₀, U) = ∑_c (linkForceAlong e_c) • e_c`. -/
def linkForceVec (e₀ : Link4D N) (U : Link4D N → carrierRange L) : rangeTangent L :=
  ∑ c, (linkForceAlong L (canonicalLieBasis L c) e₀ U) • canonicalLieBasis L c

lemma linkForceAlong_eq_frobInner_linkForceVec (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (Z : rangeTangent L) (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    linkForceAlong L Z e₀ U = frobInner Z.1 (linkForceVec L e₀ U).1 := by
  have hZ : Z = ∑ c, (frobInner (canonicalLieBasis L c).1 Z.1) • canonicalLieBasis L c := by
    apply Subtype.ext
    conv_lhs => rw [span_canonicalLieBasis L Z]
    unfold linComb
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  conv_lhs => rw [hZ]
  rw [linkForceAlong_sum L hN]
  have hcoe : (linkForceVec L e₀ U).1 =
      ∑ c, (linkForceAlong L (canonicalLieBasis L c) e₀ U) • (canonicalLieBasis L c).1 := by
    unfold linkForceVec
    simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [hcoe, frobInner_sum_right Finset.univ Z.1
    (fun c ↦ linkForceAlong L (canonicalLieBasis L c) e₀ U)
    (fun c ↦ (canonicalLieBasis L c).1)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [frobInner_symm Z.1 (canonicalLieBasis L c).1]
  ring

lemma frobInner_bracket_skew_first {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = -A) :
    frobInner (A * B - B * A) C = -frobInner B (A * C - C * A) := by
  unfold frobInner
  have hconj : (A * B - B * A)ᴴ * C = -(Bᴴ * (A * C)) + A * (Bᴴ * C) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA]
    noncomm_ring
  have htr : Matrix.trace ((A * B - B * A)ᴴ * C) =
      -Matrix.trace (Bᴴ * (A * C - C * A)) := by
    rw [hconj, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_mul_comm A (Bᴴ * C),
      Matrix.mul_assoc Bᴴ C A, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [htr, Complex.neg_re]

/-- **Pointwise Non-Abelian Vorticity–Force Identity (`sum_linkForceCurl_sq_eq_killingRatio`):**
    At every link `e₀` and EVERY lattice configuration `U : Link4D N → carrierRange L`,
    `∑_{a,b} (linkForceCurl L e_a e_b e₀ U)^2 = killingRatio L * ∑_c (linkForceAlong L e_c e₀ U)^2`. -/
theorem sum_linkForceCurl_sq_eq_killingRatio (hN : ∀ μ : Fin 4, 2 ≤ N μ)
    (e₀ : Link4D N) (U : Link4D N → carrierRange L) :
    (∑ a, ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2) =
      killingRatio L * ∑ c, linkForceAlong L (canonicalLieBasis L c) e₀ U ^ 2 := by
  set e := canonicalLieBasis L
  set F := linkForceVec L e₀ U
  have hF_norm : frobNorm F.1 ^ 2 = ∑ c, linkForceAlong L (e c) e₀ U ^ 2 := by
    rw [← frobInner_self_eq_frobNorm_sq,
      frobInner_parseval (span_canonicalLieBasis L) F.2 F.1]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc := linkForceAlong_eq_frobInner_linkForceVec L hN (e c) e₀ U
    rw [← hc]
    ring
  have hterm : ∀ a b, linkForceCurl L (e a) (e b) e₀ U ^ 2 =
      frobInner (e b).1 ((e a).1 * F.1 - F.1 * (e a).1) ^ 2 := by
    intro a b
    rw [linkForceCurl_eq_neg_linkForceAlong_bracket L hN, neg_sq,
      linkForceAlong_eq_frobInner_linkForceVec L hN]
    change frobInner ((e a).1 * (e b).1 - (e b).1 * (e a).1) F.1 ^ 2 = _
    rw [frobInner_bracket_skew_first (e a).2.1, neg_sq]
  have hrow : ∀ a, (∑ b, linkForceCurl L (e a) (e b) e₀ U ^ 2) =
      frobNorm ((e a).1 * F.1 - F.1 * (e a).1) ^ 2 := by
    intro a
    rw [Finset.sum_congr rfl fun b _ ↦ hterm a b]
    have hp := frobInner_parseval (span_canonicalLieBasis L)
      (lieTangent_commutator_mem (e a).2 F.2) ((e a).1 * F.1 - F.1 * (e a).1)
    have hp' : (∑ b, frobInner (e b).1 ((e a).1 * F.1 - F.1 * (e a).1) ^ 2) =
        frobInner ((e a).1 * F.1 - F.1 * (e a).1) ((e a).1 * F.1 - F.1 * (e a).1) := by
      rw [hp]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hp', frobInner_self_eq_frobNorm_sq]
  calc (∑ a, ∑ b, linkForceCurl L (e a) (e b) e₀ U ^ 2)
      = ∑ a, frobNorm ((e a).1 * F.1 - F.1 * (e a).1) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hrow a
    _ = adjointCasimirSq e F.1 := rfl
    _ = killingRatio L * frobNorm F.1 ^ 2 :=
        adjointCasimirSq_eq_killingRatio L e (span_canonicalLieBasis L) F.2
    _ = killingRatio L * ∑ c, linkForceAlong L (e c) e₀ U ^ 2 := by rw [hF_norm]

/-- **Global Non-Abelian Rush-Hour Vorticity Identity (`vorticity_force_identity`):**
    At every real coupling `β ∈ ℝ` and every link `e₀` on a box with `∀ μ, 2 ≤ N μ`,
    `β * ∑_{a,b} E[(linkForceCurl e_a e_b)^2] = killingRatio L * (lieDim L / L.repDim) * E[stapleSumRange]`. -/
theorem vorticity_force_identity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) (β : ℝ) :
    β * (∑ a, ∑ b, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)) =
      killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) := by
  have hs := continuous_matrixPlaq L
  have hsum_curl : (∑ a, ∑ b, ymExpect4D (carrierRange L) (matrixPlaq L) β N
      (fun U ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)) =
      killingRatio L * ∑ c, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceAlong L (canonicalLieBasis L c) e₀ U ^ 2) := by
    have h1 : ∀ a, (∑ b, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)) =
        ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun U ↦ ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2) :=
      fun a ↦ (Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun b U ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)
        (fun b _ ↦ (continuous_linkForceCurl L hN e₀ _ _).pow 2)).symm
    rw [Finset.sum_congr rfl fun a _ ↦ h1 a,
      ← Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun a U ↦ ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)
        (fun a _ ↦ continuous_finsetSum _ fun b _ ↦ (continuous_linkForceCurl L hN e₀ _ _).pow 2)]
    have hpt : (fun U : Link4D N → carrierRange L ↦
        ∑ a, ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2) =
        fun U ↦ killingRatio L * ∑ c, linkForceAlong L (canonicalLieBasis L c) e₀ U ^ 2 :=
      funext (sum_linkForceCurl_sq_eq_killingRatio L hN e₀)
    rw [hpt, ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N (killingRatio L) _,
      Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ
        (fun c U ↦ linkForceAlong L (canonicalLieBasis L c) e₀ U ^ 2)
        (fun c _ ↦ (continuous_linkForceAlong L hN e₀ _).pow 2)]
  rw [hsum_curl]
  have hid := KillingBasisForceIdentity4D.force_identity L hN e₀ β
  linear_combination killingRatio L * hid

/-- **Non-Abelian Vorticity Upper Bound (`vorticity_sq_expect_le`, Forgeable at `0 < β`):**
    For every `0 < β`, `∑_{a,b} E[(linkForceCurl e_a e_b)^2] ≤ 6 * killingRatio L * lieDim L / β`. -/
theorem vorticity_sq_expect_le (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N)
    {β : ℝ} (hβ : 0 < β) :
    (∑ a, ∑ b, ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun U ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ U ^ 2)) ≤
      6 * killingRatio L * (lieDim L : ℝ) / β := by
  have hs := continuous_matrixPlaq L
  have hd : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hstaple_le : ∀ U : Link4D N → carrierRange L,
      stapleSumRange L e₀ U ≤ 6 * (L.repDim : ℝ) := by
    intro U
    have hdef_nn : 0 ≤ stapleDeficitRange L e₀ U := by
      have h0 : 0 ≤ ∑ a, linkForceAlong L (canonicalLieBasis L a) e₀ U ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h12 := sum_linkForceAlong_sq_le L hN e₀ U
      change _ ≤ 12 * stapleDeficitRange L e₀ U at h12
      linarith
    have hrel : stapleSumRange L e₀ U + stapleDeficitRange L e₀ U = 6 * (L.repDim : ℝ) := by
      unfold stapleSumRange stapleDeficitRange
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ p ∈ linkStaplePlaquettes N e₀,
          (matrixPlaq L (plaquetteHolonomy4D U p) +
            ((L.repDim : ℝ) - matrixPlaq L (plaquetteHolonomy4D U p))) =
          ∑ _p ∈ linkStaplePlaquettes N e₀, (L.repDim : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcongr, Finset.sum_const, card_linkStaplePlaquettes hN e₀, nsmul_eq_mul]
      push_cast
      ring
    linarith
  have hE_le : ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) ≤
      6 * (L.repDim : ℝ) := by
    rw [← ymExpect4D_const (carrierRange L) hs β N (6 * (L.repDim : ℝ))]
    exact ymExpect4D_mono (carrierRange L) hs β N (continuous_stapleSumRange L e₀)
      continuous_const hstaple_le
  have hid := vorticity_force_identity L hN e₀ β
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  have hlie_pos : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hcoeff_nn : 0 ≤ killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hE_le hcoeff_nn
  have hcancel : killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) * (6 * (L.repDim : ℝ)) =
      6 * killingRatio L * (lieDim L : ℝ) := by
    field_simp [hd.ne']
  rw [hcancel, ← hid] at hmul
  rw [le_div_iff₀ hβ]
  linarith

/-- Squared link-curl vorticity lifted directly to configurations `Link4D N → G` via `carrierOnto L`. -/
def linkVorticitySqOnGroup (e₀ : Link4D N) (U : Link4D N → G) : ℝ :=
  ∑ a, ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀
    (fun e ↦ carrierOnto L (U e)) ^ 2

theorem continuous_linkVorticitySqOnGroup (hN : ∀ μ : Fin 4, 2 ≤ N μ) (e₀ : Link4D N) :
    Continuous (linkVorticitySqOnGroup L e₀) := by
  unfold linkVorticitySqOnGroup
  have hmap : Continuous (fun (U : Link4D N → G) (e : Link4D N) ↦ carrierOnto L (U e)) :=
    continuous_pi fun e ↦ (continuous_carrierOnto L).comp (continuous_apply e)
  exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    ((continuous_linkForceCurl L hN e₀ _ _).comp hmap).pow 2

/-- **All-Simple-Group Vorticity Virial Identity (`simple_meanAction_eq_vorticity`):**
    Generalizes `DefectSlopeLocalShift4D.su2_meanAction_eq_force` from `SU(2)` to every compact
    connected simple Lie group `(G, L)`:
    `E[plaqSum] = (β * L.repDim / (4 * killingRatio L * lieDim L)) * ∑_e E[linkVorticitySqOnGroup L e]`. -/
theorem simple_meanAction_eq_vorticity (hN : ∀ μ : Fin 4, 2 ≤ N μ) (β : ℝ) :
    ymExpect4D G L.carrier.wilsonPlaq β N (plaqSum L.carrier.wilsonPlaq) =
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        ∑ e : Link4D N, ymExpect4D G L.carrier.wilsonPlaq β N (linkVorticitySqOnGroup L e) := by
  have hs_range := continuous_matrixPlaq L
  have hd : (0 : ℝ) < (L.repDim : ℝ) := by
    have h2 := L.hrepDim
    exact_mod_cast (by omega : 0 < L.repDim)
  have hk_pos : 0 < killingRatio L := killingRatio_pos L
  have hlie_pos : (0 : ℝ) < (lieDim L : ℝ) := by
    have h3 : 3 ≤ lieDim L := three_le_finrank_lieTangent L
    exact_mod_cast (by omega : 0 < lieDim L)
  have hvort_link : ∀ e₀ : Link4D N,
      β * ymExpect4D G L.carrier.wilsonPlaq β N (linkVorticitySqOnGroup L e₀) =
        killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) *
          ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e₀) := by
    intro e₀
    have hFc : Continuous (fun W : Link4D N → carrierRange L ↦
        ∑ a, ∑ b, linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ W ^ 2) :=
      continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
        (continuous_linkForceCurl L hN e₀ _ _).pow 2
    have hpush := ymExpect4D_carrierOnto L (N := N) β hFc
    change ymExpect4D G L.carrier.wilsonPlaq β N (linkVorticitySqOnGroup L e₀) = _ at hpush
    have hsum1 : ymExpect4D (carrierRange L) (matrixPlaq L) β N
        (fun W ↦ ∑ a, ∑ b,
          linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ W ^ 2) =
        ∑ a, ∑ b, ymExpect4D (carrierRange L) (matrixPlaq L) β N
          (fun W ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ W ^ 2) := by
      rw [Aperanton.Peristrophe.ymExpect4D_sum hs_range β Finset.univ
        (fun a W ↦ ∑ b,
          linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ W ^ 2)
        (fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          (continuous_linkForceCurl L hN e₀ _ _).pow 2)]
      exact Finset.sum_congr rfl fun a _ ↦
        Aperanton.Peristrophe.ymExpect4D_sum hs_range β Finset.univ
          (fun b W ↦ linkForceCurl L (canonicalLieBasis L a) (canonicalLieBasis L b) e₀ W ^ 2)
          (fun b _ ↦ (continuous_linkForceCurl L hN e₀ _ _).pow 2)
    rw [hpush, hsum1, vorticity_force_identity L hN e₀ β]
  have hsum_links : β * ∑ e : Link4D N,
      ymExpect4D G L.carrier.wilsonPlaq β N (linkVorticitySqOnGroup L e) =
      killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        ∑ e : Link4D N, ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ hvort_link e
  have hstaple_tot : (∑ e : Link4D N,
      ymExpect4D (carrierRange L) (matrixPlaq L) β N (stapleSumRange L e)) =
      4 * ymExpect4D G L.carrier.wilsonPlaq β N (plaqSum L.carrier.wilsonPlaq) := by
    rw [← Aperanton.Peristrophe.ymExpect4D_sum hs_range β Finset.univ
      (fun e ↦ stapleSumRange L e)
      (fun e _ ↦ continuous_stapleSumRange L e)]
    have hpt : (fun W : Link4D N → carrierRange L ↦ ∑ e : Link4D N, stapleSumRange L e W) =
        fun W ↦ 4 * ∑ p : Plaquette4D N, matrixPlaq L (plaquetteHolonomy4D W p) := by
      funext W
      exact LinkForceSchwingerDyson4D.sum_staple_eq_four_mul hN
        (fun p ↦ matrixPlaq L (plaquetteHolonomy4D W p))
    rw [hpt, ymExpect4D_const_mul (carrierRange L) (matrixPlaq L) β N 4 _]
    have hplaq_c : Continuous (fun W : Link4D N → carrierRange L ↦
        ∑ p : Plaquette4D N, matrixPlaq L (plaquetteHolonomy4D W p)) :=
      continuous_finsetSum _ fun p _ ↦
        hs_range.comp (continuous_plaquetteHolonomy4D (carrierRange L) p)
    have hpush_p := ymExpect4D_carrierOnto L (N := N) β hplaq_c
    have hplaq_eq : plaqSum L.carrier.wilsonPlaq =
        fun U : Link4D N → G ↦ ∑ p : Plaquette4D N,
          matrixPlaq L (plaquetteHolonomy4D (fun e ↦ carrierOnto L (U e)) p) := by
      funext U
      unfold plaqSum
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [plaquetteHolonomy4D_carrierOnto L U p]
      rfl
    rw [hplaq_eq, hpush_p]
  rw [hstaple_tot] at hsum_links
  have hden : 4 * killingRatio L * (lieDim L : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  have hmul : (β * ∑ e : Link4D N,
      ymExpect4D G L.carrier.wilsonPlaq β N (linkVorticitySqOnGroup L e)) * (L.repDim : ℝ) =
      killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) *
        (4 * ymExpect4D G L.carrier.wilsonPlaq β N (plaqSum L.carrier.wilsonPlaq)) *
        (L.repDim : ℝ) :=
    congrArg (fun x ↦ x * (L.repDim : ℝ)) hsum_links
  have hsimp : killingRatio L * ((lieDim L : ℝ) / (L.repDim : ℝ)) *
      (4 * ymExpect4D G L.carrier.wilsonPlaq β N (plaqSum L.carrier.wilsonPlaq)) *
      (L.repDim : ℝ) =
      ymExpect4D G L.carrier.wilsonPlaq β N (plaqSum L.carrier.wilsonPlaq) *
        (4 * killingRatio L * (lieDim L : ℝ)) := by
    field_simp [hd.ne']
  rw [hsimp] at hmul
  linarith

/-- **All-Simple-Group Non-Abelian Vorticity `defectSlope` Formula (`simple_defectSlope_eq_vorticity`):**
    Generalizes `DefectSlopeLocalShift4D.su2_defectSlope_eq_force` to every compact connected
    simple Lie group `(G, L)` (`0 < killingRatio L`) at every side `2 ≤ L_side` and real `β`. -/
theorem simple_defectSlope_eq_vorticity {L_side : ℕ} [NeZero L_side] (hL : 2 ≤ L_side)
    (β : ℝ) :
    defectSlope L.carrier.wilsonPlaq β L_side =
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        (2 * ∑ e : Link4D (boxHalf4D L_side),
            ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D L_side)
              (linkVorticitySqOnGroup L e) -
          ∑ e : Link4D (boxFull4D L_side),
            ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D L_side)
              (linkVorticitySqOnGroup L e)) := by
  have hL0 : 0 < L_side := by omega
  have hh : ∀ μ : Fin 4, 2 ≤ boxHalf4D L_side μ := by
    intro μ; fin_cases μ <;> simp [boxHalf4D] <;> omega
  have hf : ∀ μ : Fin 4, 2 ≤ boxFull4D L_side μ := by
    intro μ; fin_cases μ <;> simp [boxFull4D] <;> omega
  have hH := simple_meanAction_eq_vorticity L hh β
  have hF := simple_meanAction_eq_vorticity L hf β
  unfold defectSlope
  rw [meanActionHalf_of_pos L.carrier.wilsonPlaq β hL0,
    meanActionFull_of_pos L.carrier.wilsonPlaq β hL0, hH, hF]
  ring

end NonAbelianCurl

/-! ## Section 2. `KE2`: Bridging `SliceTransferDeriv4D` (`TD3`) to `GibbsLogSlopeLevels` (`W`) Without `g_k' ≤ 0` -/

section OneSidedTransferEntropy

/-- **Nonnegativity and Upper Bound of `TD3` Excited Weights (`td3_excited_weight_nonneg_and_le`):**
    Whenever a finite family of excited ratios `0 ≤ r_k` satisfies `S = ∑_{j ≠ k₀} r_j ≤ 1`,
    every excited `TD3` weight `r_k / (1 + S) - r_k^2 / (1 + Q)` (`Q = ∑_{j ≠ k₀} r_j^2`) satisfies
    `0 ≤ r_k / (1 + S) - r_k^2 / (1 + Q) ≤ r_k`, because `(1 + Q) - r_k * (1 + S) ≥ (1 - r_k)^2 ≥ 0`. -/
theorem td3_excited_weight_nonneg_and_le {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℝ) (k₀ : I) (hr0 : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ r k)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, r j ≤ 1)
    {k : I} (hk : k ∈ Finset.univ.erase k₀) :
    0 ≤ r k / (1 + ∑ j ∈ Finset.univ.erase k₀, r j) -
        r k ^ 2 / (1 + ∑ j ∈ Finset.univ.erase k₀, r j ^ 2) ∧
      r k / (1 + ∑ j ∈ Finset.univ.erase k₀, r j) -
        r k ^ 2 / (1 + ∑ j ∈ Finset.univ.erase k₀, r j ^ 2) ≤ r k := by
  set S := ∑ j ∈ Finset.univ.erase k₀, r j
  set Q := ∑ j ∈ Finset.univ.erase k₀, r j ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg hr0
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrk0 : 0 ≤ r k := hr0 k hk
  have hrk_le_S : r k ≤ S := Finset.single_le_sum hr0 hk
  have hrk2_le_Q : r k ^ 2 ≤ Q := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hk
  have h1S : 0 < 1 + S := by linarith
  have h1Q : 0 < 1 + Q := by linarith
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_div_iff₀ h1Q h1S]
    have hrs : r k * S ≤ r k := mul_le_of_le_one_right hrk0 hS1
    have hsq : 0 ≤ (1 - r k) ^ 2 := sq_nonneg (1 - r k)
    nlinarith
  · have hdiv1 : r k / (1 + S) ≤ r k := div_le_self hrk0 (by linarith)
    have hdiv2 : 0 ≤ r k ^ 2 / (1 + Q) := div_nonneg (sq_nonneg _) h1Q.le
    linarith

/-- **One-Sided Matrix Transfer Slope Bound (`hasDerivAt_defect_le_entropy_of_oneSided`):**
    Removes the `g_k' ≤ 0` ("no spectral gap opens") assumption of `GibbsLogSlopeLevels.levelDefect_deriv_le`
    by combining `SliceTransferDeriv4D.hasDerivAt_defect_levels` (`TD3`) with `td3_excited_weight_nonneg_and_le`:
    under `S = ∑_{k ≠ k₀} (λ_k / λ_{k₀})^L ≤ 1` and ONLY the one-sided gap-closing upper bound
    `(Uᵀ M' U)_{kk} / λ_k - (Uᵀ M' U)_{k₀ k₀} / λ_{k₀} ≤ c₁ log(λ_{k₀} / λ_k)` (`k ≠ k₀`),
    modes whose gap opens contribute `≤ 0` and `A'(β) ≤ 2 c₁ W`. -/
theorem hasDerivAt_defect_le_entropy_of_oneSided {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀)
    (hc₁ : 0 ≤ c₁)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hone : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤
        c₁ * Real.log (lam k₀ / lam k)) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀,
        ((lam k / lam k₀) ^ L) * Real.log (1 / ((lam k / lam k₀) ^ L)) := by
  have h1_pos : 0 < ∑ j, lam j ^ L :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) L) ⟨k₀, Finset.mem_univ k₀⟩
  have h2_pos : 0 < ∑ j, lam j ^ (2 * L) :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) (2 * L)) ⟨k₀, Finset.mem_univ k₀⟩
  have hd := SliceTransferDeriv4D.hasDerivAt_defect_levels hM U lam hU hU' hspec L hL
    (fun k ↦ (hlam_pos k).ne') h1_pos.ne' h2_pos.ne' k₀
  refine ⟨_, hd, ?_⟩
  set r : I → ℝ := fun k ↦ (lam k / lam k₀) ^ L
  set S : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j
  set Q : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j ^ 2
  have hk₀_pos : 0 < lam k₀ := hlam_pos k₀
  have hr0 : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ r k :=
    fun k _ ↦ pow_nonneg (div_nonneg (hlam_pos k).le hk₀_pos.le) L
  have hsumL : ∑ j : I, lam j ^ L = lam k₀ ^ L * (1 + S) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ L) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ L = lam k₀ ^ L * S := by
      dsimp only [S, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos L).ne']
    rw [hrem]
    ring
  have hsum2L : ∑ j : I, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * (1 + Q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ (2 * L)) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * Q := by
      dsimp only [Q, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : ((lam j / lam k₀) ^ L) ^ 2 = (lam j / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos (2 * L)).ne']
    rw [hrem]
    ring
  have hwt_eq : ∀ k : I,
      lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) =
        r k / (1 + S) - r k ^ 2 / (1 + Q) := by
    intro k
    rw [hsumL, hsum2L]
    have h1 : lam k ^ L / (lam k₀ ^ L * (1 + S)) = r k / (1 + S) := by
      dsimp only [r]
      rw [div_pow, div_mul_eq_div_div]
    have h2 : lam k ^ (2 * L) / (lam k₀ ^ (2 * L) * (1 + Q)) = r k ^ 2 / (1 + Q) := by
      dsimp only [r]
      have hp : ((lam k / lam k₀) ^ L) ^ 2 = (lam k / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, div_mul_eq_div_div]
    rw [h1, h2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [sub_self, mul_zero, zero_add]
  have hstep : ∑ k ∈ Finset.univ.erase k₀,
      (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀) ≤
      ∑ k ∈ Finset.univ.erase k₀,
        r k * (c₁ * Real.log (lam k₀ / lam k)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hwt_eq k]
    obtain ⟨hw_nn, hw_le⟩ := td3_excited_weight_nonneg_and_le r k₀ hr0 hS1 hk
    have hlog_nn : 0 ≤ c₁ * Real.log (lam k₀ / lam k) :=
      mul_nonneg hc₁ (Real.log_nonneg ((one_le_div (hlam_pos k)).mpr (hlam_le k)))
    calc (r k / (1 + S) - r k ^ 2 / (1 + Q)) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
        ≤ (r k / (1 + S) - r k ^ 2 / (1 + Q)) * (c₁ * Real.log (lam k₀ / lam k)) :=
          mul_le_mul_of_nonneg_left (hone k hk) hw_nn
      _ ≤ r k * (c₁ * Real.log (lam k₀ / lam k)) :=
          mul_le_mul_of_nonneg_right hw_le hlog_nn
  have hL_nn : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  calc 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
      ≤ 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          r k * (c₁ * Real.log (lam k₀ / lam k)) :=
        mul_le_mul_of_nonneg_left hstep hL_nn
    _ = 2 * c₁ * ∑ k ∈ Finset.univ.erase k₀, r k * Real.log (1 / r k) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hinv : 1 / r k = (lam k₀ / lam k) ^ L := by
          dsimp only [r]
          rw [one_div, ← inv_pow, inv_div]
        rw [hinv, Real.log_pow]
        ring

end OneSidedTransferEntropy

/-! ## Section 3. `KE3`: Unconditional Half-Time Entropy Compression on the Doubled 4D Wilson Box -/

section HalfTimeEntropy

lemma sum_coe_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ j : ↥s, f j.1) = ∑ x ∈ s, f x := by
  change (Finset.univ : Finset ↥s).sum (fun j ↦ f j.1) = s.sum f
  rw [Finset.univ_eq_attach, Finset.sum_attach]

/-- **Absolute Half-Time Entropy Compression (`levels_entropy_le_of_halfTime_le_half`):**
    For any finite index type `ι` (possibly empty or containing zero weights) and any `w : ι → ℝ`
    with `0 ≤ w i ≤ 1`, if the half-time sum satisfies `∑ i, √(w i) ≤ H₀` with `H₀ ≤ 1 / 2` and
    `A = log((1 + ∑ w_i)^2 / (1 + ∑ w_i^2)) ≤ a' < 1`, then
    `2 * ∑ i, w i * log(1 / w i) ≤ (2 / (1 - a')^2) * (A * log(1 / A))`
    with zero additive logarithmic penalty (`A ≤ 2 S ≤ 2 H₀ ≤ 1` forces `log(2 H₀) ≤ 0`). -/
theorem levels_entropy_le_of_halfTime_le_half {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    {H₀ a' : ℝ} (hH_le : ∑ i, Real.sqrt (w i) ≤ H₀) (hH_half : H₀ ≤ 1 / 2)
    (ha' : a' < 1)
    (hA : Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) ≤ a') :
    2 * ∑ i, w i * Real.log (1 / w i) ≤
      2 / (1 - a') ^ 2 *
        (Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)) *
          Real.log (1 / Real.log ((1 + ∑ i, w i) ^ 2 / (1 + ∑ i, w i ^ 2)))) := by
  classical
  by_cases hex : ∃ i : ι, 0 < w i
  · set s_pos : Finset ι := Finset.univ.filter (fun i : ι ↦ 0 < w i)
    have hs_ne : Nonempty ↥s_pos := by
      obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩⟩
    haveI : Nonempty ↥s_pos := hs_ne
    let v : ↥s_pos → ℝ := fun j ↦ w j.1
    have hv_pos : ∀ j : ↥s_pos, 0 < v j := fun j ↦ (Finset.mem_filter.mp j.2).2
    have hv_le1 : ∀ j : ↥s_pos, v j ≤ 1 := fun j ↦ hw1 j.1
    have hw_zero : ∀ i : ι, i ∉ s_pos → w i = 0 := fun i hi ↦ by
      have hn : ¬ 0 < w i := fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      exact le_antisymm (not_lt.mp hn) (hw0 i)
    have hsum_v : ∑ j : ↥s_pos, v j = ∑ i : ι, w i := by
      rw [sum_coe_finset s_pos w]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hw_zero i hi
    have hsum_v2 : ∑ j : ↥s_pos, v j ^ 2 = ∑ i : ι, w i ^ 2 := by
      rw [sum_coe_finset s_pos (fun i ↦ w i ^ 2)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      rw [hw_zero i hi, zero_pow two_ne_zero]
    have hsum_sqrt : ∑ j : ↥s_pos, Real.sqrt (v j) = ∑ i : ι, Real.sqrt (w i) := by
      rw [sum_coe_finset s_pos (fun i ↦ Real.sqrt (w i))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      rw [hw_zero i hi, Real.sqrt_zero]
    have hsum_W : ∑ j : ↥s_pos, v j * Real.log (1 / v j) = ∑ i : ι, w i * Real.log (1 / w i) := by
      rw [sum_coe_finset s_pos (fun i ↦ w i * Real.log (1 / w i))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      rw [hw_zero i hi, zero_mul]
    rw [← hsum_W, ← hsum_v, ← hsum_v2]
    rw [← hsum_v, ← hsum_v2] at hA
    rw [← hsum_sqrt] at hH_le
    have hJ := GibbsDefectControl.halfTime_jensen v hv_pos
    have hA2 := GibbsDefectControl.defect_le_two_mul_sum v hv_pos
    have hSA := GibbsDefectControl.two_mul_sum_le_of_defect v hv_pos hv_le1 (lt_of_le_of_lt hA ha')
    set S : ℝ := ∑ j : ↥s_pos, v j
    set Q : ℝ := ∑ j : ↥s_pos, v j ^ 2
    set A : ℝ := Real.log ((1 + S) ^ 2 / (1 + Q))
    set Hh : ℝ := ∑ j : ↥s_pos, Real.sqrt (v j)
    set W : ℝ := ∑ j : ↥s_pos, v j * Real.log (1 / v j)
    have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ hv_pos j) Finset.univ_nonempty
    have hH_pos : 0 < Hh :=
      Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (hv_pos j)) Finset.univ_nonempty
    have hA_pos : 0 < A := by
      have h1A_pos : 0 < 1 - A := by linarith [lt_of_le_of_lt hA ha']
      have hpos : 0 < 2 * S * (1 - A) ^ 2 := by positivity
      linarith
    have hS_le_Hh : S ≤ Hh := Finset.sum_le_sum fun j _ ↦ by
      have hj0 := (hv_pos j).le
      have hj1 := hv_le1 j
      calc v j = Real.sqrt (v j) * Real.sqrt (v j) := (Real.mul_self_sqrt hj0).symm
        _ ≤ Real.sqrt (v j) * 1 :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hj1) (Real.sqrt_nonneg _)
        _ = Real.sqrt (v j) := mul_one _
    have hH₀_pos : 0 < H₀ := lt_of_lt_of_le hH_pos hH_le
    have h1a' : 0 < 1 - a' := by linarith
    have hlog_step1 : Real.log (Hh / S) ≤ Real.log (1 / A) := by
      refine Real.log_le_log (div_pos hH_pos hS_pos) ?_
      rw [div_le_div_iff₀ hS_pos hA_pos]
      have h1 : Hh * A ≤ H₀ * (2 * S) :=
        mul_le_mul hH_le hA2 hA_pos.le hH₀_pos.le
      nlinarith
    have hW_le : 2 * W ≤ 2 * (2 * S) * Real.log (1 / A) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_step1 (by positivity : (0 : ℝ) ≤ 2 * S)
      linarith
    have hlog_nn : 0 ≤ Real.log (1 / A) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hA_pos]
      nlinarith
    have h2S_le : 2 * S ≤ A / (1 - a') ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hmono : (1 - a') ^ 2 ≤ (1 - A) ^ 2 := pow_le_pow_left₀ h1a'.le (by linarith) 2
      calc 2 * S * (1 - a') ^ 2 ≤ 2 * S * (1 - A) ^ 2 :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ A := hSA
    calc 2 * W ≤ 2 * (2 * S) * Real.log (1 / A) := hW_le
      _ ≤ 2 * (A / (1 - a') ^ 2) * Real.log (1 / A) := by
          have := mul_le_mul_of_nonneg_right h2S_le hlog_nn
          linarith
      _ = 2 / (1 - a') ^ 2 * (A * Real.log (1 / A)) := by ring
  · have hall0 : ∀ i : ι, w i = 0 := fun i ↦ le_antisymm (not_lt.mp fun h ↦ hex ⟨i, h⟩) (hw0 i)
    have hS0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hall0 i
    have hQ0 : ∑ i : ι, w i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hall0 i, zero_pow two_ne_zero]
    have hW0 : ∑ i : ι, w i * Real.log (1 / w i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [hall0 i, zero_mul]
    rw [hW0, hS0, hQ0]
    simp

/-- At the sublevel bar `A ≤ 1 / 75`: `q1_3d A ≤ log 2` and `q0_4d A ≤ 12 / 100`. -/
theorem q0_4d_le_of_le_seventy_five {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 75) :
    SwapDefectChain.q1_3d A ≤ Real.log 2 ∧ SwapDefectChain.q0_4d A ≤ 12 / 100 := by
  have hu : SwapDefectSpine.B_sharp A ≤ 1 / 10000 :=
    TraceRung.B_sharp_le_of_le_cap hA0 hA (by norm_num) (by norm_num [SwapDefectChain.B_rat_ub])
  have hu0 : 0 ≤ SwapDefectSpine.B_sharp A := SwapDefectSpine.B_sharp_nonneg A
  have hq2_0 : 0 ≤ SwapDefectChain.q2_2d A := by unfold SwapDefectChain.q2_2d; linarith
  have hq2_le : SwapDefectChain.q2_2d A ≤ 268 / 10000 := by unfold SwapDefectChain.q2_2d; linarith
  have hbq2 : SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) ≤ 40 / 100000 :=
    TraceRung.B_sharp_le_of_le_cap hq2_0 hq2_le (by norm_num)
      (by norm_num [SwapDefectChain.B_rat_ub])
  have hbq2_0 : 0 ≤ SwapDefectSpine.B_sharp (SwapDefectChain.q2_2d A) :=
    SwapDefectSpine.B_sharp_nonneg _
  have hc1_le : SwapDefectChain.F_2d_sharp A ≤ 60 / 100000 := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  have hc1_0 : 0 ≤ SwapDefectChain.F_2d_sharp A := by
    unfold SwapDefectChain.F_2d_sharp; linarith
  have hq1_0 : 0 ≤ SwapDefectChain.q1_3d A := by unfold SwapDefectChain.q1_3d; linarith
  have hq1_le : SwapDefectChain.q1_3d A ≤ 542 / 10000 := by
    unfold SwapDefectChain.q1_3d; linarith
  have hbq1 : SwapDefectSpine.B_sharp (SwapDefectChain.q1_3d A) ≤ 160 / 100000 :=
    TraceRung.B_sharp_le_of_le_cap hq1_0 hq1_le (by norm_num)
      (by norm_num [SwapDefectChain.B_rat_ub])
  have hc2_le : SwapDefectChain.F_3d_sharp A ≤ 280 / 100000 := by
    unfold SwapDefectChain.F_3d_sharp; linarith
  refine ⟨?_, ?_⟩
  · have h25 : (542 : ℝ) / 10000 ≤ 2 / 5 := by norm_num
    exact le_trans hq1_le (le_trans h25 SwapDefectChain.two_fifths_lt_log_two.le)
  · unfold SwapDefectChain.q0_4d
    linarith

/-- **Sublevel Half-Time Trace Bound (`halfTime_trace_eventually_le_seventy_five`):**
    Extends `SwapDefectTraceRung4D.halfTime_trace_eventually_le` (`D33`) from the cold bar `1 / 80`
    across the entire `Klitys` sublevel `swapDefect4D G (charPlaq G R) β N ≤ 1 / 75`:
    `exactAxis0Defect G R β N (slice4 N) ≤ 12 / 100` and eventually `normTrace G (slice4 N) R β K N - 1 ≤ 8 / 100`. -/
theorem halfTime_trace_eventually_le_seventy_five
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 75) :
    exactAxis0Defect G R β N (slice4 N) ≤ 12 / 100 ∧
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) R β K N - 1 ≤ 8 / 100 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨-, hD0, hDq⟩ := TraceRung.kernel_box_facts G R hβ N
  have hA0 : 0 ≤ swapDefect4D G (charPlaq G R) β N :=
    (interfaceICrit_swapDefect4D_char G R).hA_nonneg β N
  obtain ⟨hq1, hq0⟩ := q0_4d_le_of_le_seventy_five hA0 hA
  have hDle : exactAxis0Defect G R β N (slice4 N) ≤ 12 / 100 := le_trans (hDq hq1) hq0
  refine ⟨hDle, ?_⟩
  have ht := tendsto_polyAxis0Defect G R hβ N (slice4 N)
  have hev : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K N (slice4 N) < 121 / 1000 :=
    ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with K hK
  obtain ⟨hS0, hQ0, hQS, hQS2⟩ := TraceRung.normTrace_facts G R hβ (slice4 N) K N
  have e := TraceRung.polyAxis0Defect_eq_normTrace G R (K := K) hβ N hN (slice4 N)
  set D : ℝ := polyAxis0Defect G R β K N (slice4 N)
  set S : ℝ := normTrace G (slice4 N) R β K N - 1
  set Q : ℝ := normTrace G (slice4 N) R β K (2 * N) - 1
  have eS : normTrace G (slice4 N) R β K N = 1 + S := by simp [S]
  have eQ : normTrace G (slice4 N) R β K (2 * N) = 1 + Q := by simp [Q]
  have hDform : D = 2 * Real.log (1 + S) - Real.log (1 + Q) := by rw [← eS, ← eQ]; exact e
  have hD1 : 2 * Real.log (1 + S) - Real.log (1 + Q) < 1 := by rw [← hDform]; linarith
  have hkey := TraceRung.two_mul_le_of_defect_scalar hS0 hQ0 hQS hQS2 hD1
  rw [← hDform] at hkey
  have h1D : (879 / 1000 : ℝ) ^ 2 ≤ (1 - D) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h3 := mul_le_mul_of_nonneg_left h1D (by linarith : (0 : ℝ) ≤ 2 * S)
  have h4 : 2 * S * (879 / 1000 : ℝ) ^ 2 ≤ 121 / 1000 := by linarith
  norm_num at h4
  linarith

/-- Truncated Gram-slice excited mode entropy `W = ∑_{i ≠ i₀} w_i log(1 / w_i)` at time `n`
    relative to a chosen top-eigenvalue mode `i₀`. -/
def gramModeEntropy (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ} [DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) (i₀ : SliceMode M d K) : ℝ :=
  ∑ i ∈ Finset.univ.erase i₀,
    ((gramEig G M R β K i / gramEig G M R β K i₀) ^ n) *
      Real.log (1 / ((gramEig G M R β K i / gramEig G M R β K i₀) ^ n))

/-- **Unconditional Doubled-Box Half-Time Entropy Bound (`doubled_box_halfTime_entropy_eventually_le`):**
    Discharges the open half-time hypothesis of `GibbsLogSlopeLevels.lean` on the doubled 4D Wilson
    box `2N` over `(4N)³`: whenever `0 ≤ β` and `swapDefect4D G (charPlaq G R) β N ≤ 1 / 75`,
    for all sufficiently large truncations `K` and any top-eigenvalue mode `i₀`,
    `2 * gramModeEntropy G (slice4 N) R β (2 * N) i₀ ≤
       (2 / (1 - 1 / 75)^2) * (polyAxis0Defect G R β K (2 * N) (slice4 N) *
         log(1 / polyAxis0Defect G R β K (2 * N) (slice4 N)))`. -/
theorem doubled_box_halfTime_entropy_eventually_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 75) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 N) d K)]
      (i₀ : SliceMode (slice4 N) d K),
      (∀ i, gramEig G (slice4 N) R β K i ≤ gramEig G (slice4 N) R β K i₀) →
      2 * gramModeEntropy G (slice4 N) R β (K := K) (2 * N) i₀ ≤
        2 / (1 - 1 / 75) ^ 2 *
          (polyAxis0Defect G R β K (2 * N) (slice4 N) *
            Real.log (1 / polyAxis0Defect G R β K (2 * N) (slice4 N))) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨hdbl, -, -⟩ := TraceRung.kernel_box_facts G R hβ N
  have hcold2 : exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 80 := by
    rw [← hdbl]
    exact swapDefect4D_double_of_le_seventy_five G R β N hA
  have ht2 := tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)
  have hevA : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 75 :=
    (ht2.eventually (gt_mem_nhds (by linarith : exactAxis0Defect G R β (2 * N) (slice4 N) < 1 / 75))).mono
      fun _ h ↦ h.le
  have hevH := (halfTime_trace_eventually_le_seventy_five G R hβ N hA).2
  filter_upwards [hevA, hevH] with K hKA hKH
  intro inst i₀ hmax
  have hlam := TraceRung.gramTopEig_pos G R hβ (slice4 N) K
  have htop : gramEig G (slice4 N) R β K i₀ = gramTopEig G (slice4 N) R β K :=
    le_antisymm (TraceRung.gramEig_le_top G (slice4 N) R β K i₀)
      (Finset.sup'_le _ _ fun i _ ↦ hmax i)
  set s_exc : Finset (SliceMode (slice4 N) d K) := Finset.univ.erase i₀
  let w : ↥s_exc → ℝ :=
    fun j ↦ (gramEig G (slice4 N) R β K j.1 / gramEig G (slice4 N) R β K i₀) ^ (2 * N)
  have hw0 : ∀ j : ↥s_exc, 0 ≤ w j := fun j ↦
    pow_nonneg (div_nonneg (TraceRung.gramEig_nonneg G (slice4 N) R β K j.1)
      (by rw [htop]; exact hlam.le)) (2 * N)
  have hw1 : ∀ j : ↥s_exc, w j ≤ 1 := fun j ↦
    pow_le_one₀ (div_nonneg (TraceRung.gramEig_nonneg G (slice4 N) R β K j.1)
      (by rw [htop]; exact hlam.le)) ((div_le_one (by rw [htop]; exact hlam)).mpr (hmax j.1))
  have hsum_w : ∑ j : ↥s_exc, w j = normTrace G (slice4 N) R β K (2 * N) - 1 := by
    rw [sum_coe_finset s_exc
      (fun i ↦ (gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N))]
    exact TraceRung.sum_erase_ratio_pow_eq G (slice4 N) R hβ i₀ hmax (2 * N)
  have hsum_w2 : ∑ j : ↥s_exc, w j ^ 2 = normTrace G (slice4 N) R β K (2 * (2 * N)) - 1 := by
    have h1 : ∑ j : ↥s_exc, w j ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀,
          (gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * (2 * N)) := by
      rw [sum_coe_finset s_exc
        (fun i ↦ ((gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N)) ^ 2)]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    exact TraceRung.sum_erase_ratio_pow_eq G (slice4 N) R hβ i₀ hmax (2 * (2 * N))
  have hsum_sqrt : ∑ j : ↥s_exc, Real.sqrt (w j) = normTrace G (slice4 N) R β K N - 1 := by
    have h1 : ∑ j : ↥s_exc, Real.sqrt (w j) =
        ∑ i ∈ Finset.univ.erase i₀,
          (gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ N := by
      rw [sum_coe_finset s_exc
        (fun i ↦ Real.sqrt
          ((gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr0 : 0 ≤ gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀ :=
        div_nonneg (TraceRung.gramEig_nonneg G (slice4 N) R β K i) (by rw [htop]; exact hlam.le)
      rw [Nat.mul_comm 2 N, pow_mul, Real.sqrt_sq (pow_nonneg hr0 N)]
    rw [h1]
    exact TraceRung.sum_erase_ratio_pow_eq G (slice4 N) R hβ i₀ hmax N
  have hsum_ent : ∑ j : ↥s_exc, w j * Real.log (1 / w j) =
      gramModeEntropy G (slice4 N) R β (K := K) (2 * N) i₀ := by
    unfold gramModeEntropy
    exact sum_coe_finset s_exc
      (fun i ↦ ((gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N)) *
        Real.log (1 / ((gramEig G (slice4 N) R β K i / gramEig G (slice4 N) R β K i₀) ^ (2 * N))))
  have hdef_eq : Real.log ((1 + ∑ j : ↥s_exc, w j) ^ 2 / (1 + ∑ j : ↥s_exc, w j ^ 2)) =
      polyAxis0Defect G R β K (2 * N) (slice4 N) := by
    obtain ⟨hS0, hQ0, -, -⟩ := TraceRung.normTrace_facts G R hβ (slice4 N) K (2 * N)
    have hT1 : 1 + ∑ j : ↥s_exc, w j = normTrace G (slice4 N) R β K (2 * N) := by linarith
    have hT2 : 1 + ∑ j : ↥s_exc, w j ^ 2 = normTrace G (slice4 N) R β K (2 * (2 * N)) := by linarith
    have hpos1 : 0 < normTrace G (slice4 N) R β K (2 * N) := by linarith
    have hpos2 : 0 < normTrace G (slice4 N) R β K (2 * (2 * N)) := by linarith
    rw [hT1, hT2, Real.log_div (pow_pos hpos1 2).ne' hpos2.ne', Real.log_pow,
      TraceRung.polyAxis0Defect_eq_normTrace G R (K := K) hβ (2 * N) h2N (slice4 N)]
    norm_num
  have hmain := levels_entropy_le_of_halfTime_le_half w hw0 hw1
    (H₀ := 8 / 100) (a' := 1 / 75) (by rw [hsum_sqrt]; exact hKH) (by norm_num)
    (by norm_num) (by rw [hdef_eq]; exact hKA)
  rwa [hsum_ent, hdef_eq] at hmain

end HalfTimeEntropy

/-! ## Section 4. `KE4`: Welded Non-Abelian Vorticity Sublevel `(UNB)` Reductions -/

section SublevelVorticityWeld

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **Uniform Sublevel Vorticity Shift → `ColdWithARate` (`coldWithARate_of_sublevel_vorticity_shift`):**
    Welds `KE1` (`simple_defectSlope_eq_vorticity`) with `Klitys.general_coldWithARate_of_sublevel_slope`
    on any compact connected simple Lie group `(G, L)` (`0 < killingRatio L`), for base side `2 ≤ M`. -/
theorem coldWithARate_of_sublevel_vorticity_shift {M : ℕ} (hM : 2 ≤ M) {K : ℝ} (hK : 0 < K)
    (hvort : ∀ (k : ℕ) [NeZero (2 ^ k * M)] (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        (2 * ∑ e : Link4D (boxHalf4D (2 ^ k * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D (2 ^ k * M))
              (linkVorticitySqOnGroup L e) -
          ∑ e : Link4D (boxFull4D (2 ^ k * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D (2 ^ k * M))
              (linkVorticitySqOnGroup L e)) ≤ K) :
    ∃ c : ColdWithARate (swapDefect4D G L.carrier.wilsonPlaq), c.M = M := by
  have hMpos : 0 < M := by omega
  refine Klitys.general_coldWithARate_of_sublevel_slope G L hMpos hK fun k β hβ hdef ↦ ?_
  have h2k : 2 ≤ 2 ^ k * M :=
    calc 2 = 1 * 2 := by ring
      _ ≤ 2 ^ k * M := Nat.mul_le_mul (Nat.one_le_pow k 2 two_pos) hM
  haveI : NeZero (2 ^ k * M) := ⟨by omega⟩
  rw [simple_defectSlope_eq_vorticity L h2k β]
  exact hvort k β hβ hdef

/-- **Logarithmic Sublevel Vorticity Shift → `UnboundedCold` (`unboundedCold_of_linear_vorticity_shift`):**
    Welds `KE1` (`simple_defectSlope_eq_vorticity`) with
    `RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes` (`UR6b`): a sublevel vorticity shift
    growing at most linearly in the dyadic scale `k` (`≤ c * (k + 1)`) implies `(UNB)`. -/
theorem unboundedCold_of_linear_vorticity_shift {M : ℕ} (hM : 2 ≤ M) {c : ℝ} (hc : 0 < c)
    (hvort : ∀ (k : ℕ) [NeZero (2 ^ k * M)] (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        (2 * ∑ e : Link4D (boxHalf4D (2 ^ k * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D (2 ^ k * M))
              (linkVorticitySqOnGroup L e) -
          ∑ e : Link4D (boxFull4D (2 ^ k * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D (2 ^ k * M))
              (linkVorticitySqOnGroup L e)) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hMpos : 0 < M := by omega
  refine RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes G L hMpos hc
    fun k β hβ hdef ↦ ?_
  have h2k : 2 ≤ 2 ^ k * M :=
    calc 2 = 1 * 2 := by ring
      _ ≤ 2 ^ k * M := Nat.mul_le_mul (Nat.one_le_pow k 2 two_pos) hM
  haveI : NeZero (2 ^ k * M) := ⟨by omega⟩
  rw [simple_defectSlope_eq_vorticity L h2k β]
  exact hvort k β hβ hdef

end SublevelVorticityWeld

end

end Aperanton.KillingCurvatureAndHalfTimeEntropy4D

#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.commGroup_mixedDiff_eq_zero
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.linkForceCurl_eq_neg_linkForceAlong_bracket
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.sum_linkForceCurl_sq_eq_killingRatio
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.vorticity_force_identity
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.vorticity_sq_expect_le
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.simple_meanAction_eq_vorticity
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.simple_defectSlope_eq_vorticity
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.td3_excited_weight_nonneg_and_le
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.hasDerivAt_defect_le_entropy_of_oneSided
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.levels_entropy_le_of_halfTime_le_half
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.halfTime_trace_eventually_le_seventy_five
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.doubled_box_halfTime_entropy_eventually_le
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.coldWithARate_of_sublevel_vorticity_shift
#print axioms Aperanton.KillingCurvatureAndHalfTimeEntropy4D.unboundedCold_of_linear_vorticity_shift
