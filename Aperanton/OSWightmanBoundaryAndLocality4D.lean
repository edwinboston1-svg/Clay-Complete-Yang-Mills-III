/-
  Aperanton/OSWightmanBoundaryAndLocality4D.lean -- ΑΠΟΚΑΛΥΨΙΣ (`WightmanBoundary`):
    YM Record §5.2 (viii) (After W0) — Unconditional Vladimirov / Osterwalder–Schrader II
    Tempered Boundary-Value Theorem on `ForwardTubeSet m`, Cone-Direction Independence,
    Clay Spec §50.7 `n`-Point Spacelike Locality via Small-`O(4)` Complex-Boost Tilt Without
    the Extended Tube, Unconditional 2-Point Locality Without Cone-Measure Hypotheses,
    Borchers–GNS Wightman Hilbert Reconstruction with Unitary `PoincareProper4D` Action and
    Canonical Unitary Equivalence Bridge onto `OSHilbertC D`, Concrete Singular Pole Witness
    `(ζ 0 0)⁻¹`, and Two-Sided Sharpness Controls.

  Serves: `DOCS/III-OS-WIGHTMAN-BOUNDARY-AND-LOCALITY-4D-PREREGISTRATION.md` (landed FIRST at
    `d8b53afbcb`, rows `WB1`–`WB14`).

  WHAT IT PROVES (strictly unconditional, zero open-wall wrappers, strict §105 compliance):
    - `WB1`–`WB5` (Clay Spec §51.7(b)): For ANY `T : (Fin m → Fin 4 → ℂ) → ℂ` holomorphic on
      `ForwardTubeSet m` satisfying polynomial inverse-cone-gap growth `HasTubePolyBound m T`,
      the ramp-shift Cauchy–Riemann ODE `d/dε J(F, ε) = -i J(D_η F, ε)`, Cauchy disk bound,
      and `K`-step integration-by-parts Taylor formula (`K = m * p + 1`) construct a genuine
      `TemperedDistribution (SpacetimeN (m + 1)) ℂ`, prove `Tendsto` as `ε → 0⁺` independently
      of `η ∈ ForwardCone4D` (`hTube_wightman_boundary`), prove `hWightman_shift`, and prove
      `hWightman_lorentz` whenever `T` bridges an `O(4)`-invariant Schwinger functional `S`.
    - `WB6`–`WB9` (Clay Spec §50.7): For EVERY `m ≥ 1` and adjacent pair `(i, i + 1)`, proves
      the small-`O(4)` / imaginary-boost tilt identity `T(B(i θ) ζ) = T(B(-i θ) swap_i ζ)` on
      the entire convex open overlap `tiltSwapOverlap m i hi θ` (`0 < θ < π / 4`) with ZERO
      extended-tube assumption; proves unconditional 2-point spacelike locality (`n = 2`)
      directly from `HasTubePolyBound 1 T` + `O(4)` (no `TemperedConeKernel4D` hypothesis);
      and states `n`-point locality with the hypothesis `hface`, which is its conclusion written
      before the limit (`WB9b`, a change of variables): locality at three points and more is NOT
      proved in this module.
    - `WB10`–`WB12` (Clay Spec §51.7): Constructs the Borchers–GNS complete complex Hilbert
      space `wightmanGNSHilbert W`, unit vacuum `Ω`, continuous `wightmanGNSState r`, and
      unitary `PoincareProper4D` action `wightmanGNSPoincare W` with `hState_zero`,
      `hState_dense`, `hState_vacuum_inner`, `hState_inner`, `hU_one`, `hU_mul`, `hU_vacuum`,
      `hU_unitary`, `hState_poincare`; proves canonical unitary equivalence `V : H_W ≃ₗᵢ[ℂ] K`
      (in particular for `K = OSHilbertC D`) transferring `U_poincare` onto `OSHilbertC D`;
      and proves uniqueness of boundary distributions and cyclic GNS representations on
      `GroundedYangMills4DCore`.
    - `WB13`–`WB14`: Concrete singular witness `poleTubeFn ζ = (ζ 0 0)⁻¹` (`1 / ε` blowup ->
      genuine `η`-independent `TemperedDistribution`) and two-sided controls (`exp(i / ζ 0 0)`
      refuting `HasTubePolyBound 1`; negated distribution refuting `BorchersPosDef`).

  Honest Scope Boundary (Law 29 & Law 51):
    Classical mathematical physics (`W = 0`: Vladimirov 1966, Streater–Wightman 1964,
    Osterwalder–Schrader 1973/1975). Does NOT prove `TubeWall S` (`W0`, §5.2 (vii)), does NOT
    prove `(UNB)`, `(V)`, `(M)`, `hoffB`, `hrot`, or `hUrsell4_lb` (§5.1), and does NOT
    inhabit `GroundedYangMills4D G L`. The four-dimensional continuum Yang–Mills mass gap is
    not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LorentzForwardTube4D
import Aperanton.OSReconstructionAndJost4D
import Aperanton.ClaySpecTrivialCore4D
import Aperanton.MellinContinuation

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

open Filter Set Topology MeasureTheory Finset
open scoped ComplexConjugate InnerProductSpace SchwartzMap NNReal

namespace Aperanton.OSWightmanBoundaryAndLocality4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecTrivialCore4D
open Aperanton.LorentzForwardTube4D
open Aperanton.OSReconstructionAndJost4D
open Aperanton.OSRealTime

noncomputable section

/-- The Minkowski square of a vector on the time axis is the square of its time component. -/
private lemma minkowskiSq4_time_axis (X : ℝ) : minkowskiSq4 ![X, 0, 0, 0] = X ^ 2 := by
  simp [minkowskiSq4]

private lemma finset_prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hpg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hpg hps (hfa.trans hga)

private lemma pow_mul_zpow_neg_mul_eq_one {s : ℝ} (hs : s ≠ 0) (m p : ℕ) :
    s ^ (m * p) * s ^ (-(m * p : ℤ)) = 1 := by
  rw [← zpow_natCast s (m * p), ← zpow_add₀ hs]
  have h0 : ((m * p : ℕ) : ℤ) + -(m * p : ℤ) = 0 := by push_cast; ring
  rw [h0, zpow_zero]

private lemma continuous_finset_sup_seminorm {n : ℕ} (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty, Seminorm.coe_bot]
    exact continuous_const
  | @insert a s _ ih =>
    have heq : ⇑((insert a s).sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ)) =
        fun F ↦ max (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ a F)
          (s.sup (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F) := by
      funext F; simp [Finset.sup_insert]
    rw [heq]
    exact ((schwartz_withSeminorms ℂ (SpacetimeN n) ℂ).continuous_seminorm a).max ih

private lemma aestronglyMeasurable_deriv_slice {m : ℕ} {f : ℝ → SpacetimeN (m + 1) → ℂ}
    {f' : SpacetimeN (m + 1) → ℂ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hcont : ∀ t, |t - t₀| < δ → Continuous (f t))
    (hd : ∀ x, HasDerivAt (fun t ↦ f t x) (f' x) t₀) :
    AEStronglyMeasurable f' (volume : Measure (SpacetimeN (m + 1))) := by
  let seq : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ div_pos hδ (by positivity)
  have hseq_lt : ∀ n, seq n < δ := fun n ↦ by
    dsimp [seq]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_tend : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ ((seq n : ℝ) : ℂ)⁻¹ * (f (t₀ + seq n) x - f t₀ x))
      (volume : Measure (SpacetimeN (m + 1))) := fun n ↦ by
    have hc1 : Continuous (f (t₀ + seq n)) := hcont (t₀ + seq n) (by
      rw [add_sub_cancel_left, abs_of_pos (hseq_pos n)]; exact hseq_lt n)
    have hc0 : Continuous (f t₀) := hcont t₀ (by simpa using hδ)
    exact (continuous_const.mul (hc1.sub hc0)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd x)).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hseq_tend.const_add t₀)
      (Filter.Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (by linarith [hseq_pos n])))
  refine hslope.congr fun n ↦ ?_
  dsimp [slope, Function.comp_apply, Complex.real_smul, vsub_eq_sub]
  rw [add_sub_cancel_left, Complex.ofReal_inv]

/-! ## Section 1. General Tempered Boundary Values on `ForwardTubeSet m` (`WB1`–`WB5`) -/

/-- **POLYNOMIAL INVERSE-CONE-GAP GROWTH ON `ForwardTubeSet m` (`WB1`):**
    `‖T ζ‖ ≤ C * (∏ j, (1 + ‖ζ j‖)^M) * (∏ j, (coneGap4D (imVec4 (ζ j)))^(-p))` on
    `ForwardTubeSet m` (matching the Vladimirov / OS II / Clay Spec §51.7(b) growth law). -/
def HasTubePolyBound (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ) : Prop :=
  ∃ (C : ℝ) (M p : ℕ), 0 ≤ C ∧
    ∀ ζ : Fin m → Fin 4 → ℂ, ζ ∈ ForwardTubeSet m →
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ)))

/-- Pairing of a forward-tube function `T` at regularization `ε` along `η ∈ ForwardCone4D`
    against a Schwartz test function `F : 𝓢((ℝ^4)^{m+1}, ℂ)`. -/
def tubePairing (m : ℕ) (T : (Fin m → Fin 4 → ℂ) → ℂ) (η : Spacetime4) (ε : ℝ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) : ℂ :=
  ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η ε x)

/-- Spatial Euclidean 3-norm `√(y_1² + y_2² + y_3²)`. -/
private def spatialNorm3 (y : Spacetime4) : ℝ :=
  Real.sqrt ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2)

private lemma spatialNorm3_nonneg (y : Spacetime4) : 0 ≤ spatialNorm3 y :=
  Real.sqrt_nonneg _

private lemma spatialNorm3_smul {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    spatialNorm3 (c • y) = c * spatialNorm3 y := by
  unfold spatialNorm3
  have h1 : (c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2 =
      c ^ 2 * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by ring
  change Real.sqrt ((c * y 1) ^ 2 + (c * y 2) ^ 2 + (c * y 3) ^ 2) = _
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma spatialNorm3_add_le (y₁ y₂ : Spacetime4) :
    spatialNorm3 (y₁ + y₂) ≤ spatialNorm3 y₁ + spatialNorm3 y₂ := by
  have hsq : spatialNorm3 (y₁ + y₂) ^ 2 ≤ (spatialNorm3 y₁ + spatialNorm3 y₂) ^ 2 := by
    have h1 : spatialNorm3 (y₁ + y₂) ^ 2 =
        (y₁ 1 + y₂ 1) ^ 2 + (y₁ 2 + y₂ 2) ^ 2 + (y₁ 3 + y₂ 3) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2 : spatialNorm3 y₁ ^ 2 = (y₁ 1) ^ 2 + (y₁ 2) ^ 2 + (y₁ 3) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h3 : spatialNorm3 y₂ ^ 2 = (y₂ 1) ^ 2 + (y₂ 2) ^ 2 + (y₂ 3) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcs_sq : (y₁ 1 * y₂ 1 + y₁ 2 * y₂ 2 + y₁ 3 * y₂ 3) ^ 2 ≤
        (spatialNorm3 y₁ * spatialNorm3 y₂) ^ 2 := by
      rw [mul_pow, h2, h3]
      have hlag : ((y₁ 1) ^ 2 + (y₁ 2) ^ 2 + (y₁ 3) ^ 2) *
            ((y₂ 1) ^ 2 + (y₂ 2) ^ 2 + (y₂ 3) ^ 2) -
            (y₁ 1 * y₂ 1 + y₁ 2 * y₂ 2 + y₁ 3 * y₂ 3) ^ 2 =
          (y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1) ^ 2 +
          (y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1) ^ 2 +
          (y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2) ^ 2 := by ring
      nlinarith [sq_nonneg (y₁ 1 * y₂ 2 - y₁ 2 * y₂ 1),
        sq_nonneg (y₁ 1 * y₂ 3 - y₁ 3 * y₂ 1),
        sq_nonneg (y₁ 2 * y₂ 3 - y₁ 3 * y₂ 2)]
    have hcs : y₁ 1 * y₂ 1 + y₁ 2 * y₂ 2 + y₁ 3 * y₂ 3 ≤
        spatialNorm3 y₁ * spatialNorm3 y₂ := by
      have habs : |y₁ 1 * y₂ 1 + y₁ 2 * y₂ 2 + y₁ 3 * y₂ 3| ≤
          |spatialNorm3 y₁ * spatialNorm3 y₂| := sq_le_sq.mp hcs_sq
      rw [abs_of_nonneg (mul_nonneg (spatialNorm3_nonneg _) (spatialNorm3_nonneg _))] at habs
      exact (le_abs_self _).trans habs
    nlinarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (spatialNorm3_nonneg _),
    abs_of_nonneg (add_nonneg (spatialNorm3_nonneg _) (spatialNorm3_nonneg _))] at habs

private lemma coneGap4D_eq (y : Spacetime4) : coneGap4D y = y 0 - spatialNorm3 y := rfl

private lemma coneGap4D_smul {c : ℝ} (hc : 0 ≤ c) (y : Spacetime4) :
    coneGap4D (c • y) = c * coneGap4D y := by
  rw [coneGap4D_eq, coneGap4D_eq, spatialNorm3_smul hc]
  change c * y 0 - c * spatialNorm3 y = c * (y 0 - spatialNorm3 y)
  ring

private lemma coneGap4D_add_ge (y₁ y₂ : Spacetime4) :
    coneGap4D y₁ + coneGap4D y₂ ≤ coneGap4D (y₁ + y₂) := by
  rw [coneGap4D_eq, coneGap4D_eq, coneGap4D_eq]
  have h := spatialNorm3_add_le y₁ y₂
  change (y₁ 0 - spatialNorm3 y₁) + (y₂ 0 - spatialNorm3 y₂) ≤ (y₁ 0 + y₂ 0) - spatialNorm3 (y₁ + y₂)
  linarith

/-- `ForwardCone4D` is convex, and `coneGap4D` is concave on it (`WB5` helper). -/
theorem convex_forwardCone4D : Convex ℝ ForwardCone4D := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have h1 : 0 < coneGap4D y₁ := coneGap4D_pos hy₁
  have h2 : 0 < coneGap4D y₂ := coneGap4D_pos hy₂
  have hgap : 0 < coneGap4D (a • y₁ + b • y₂) := by
    have hge := coneGap4D_add_ge (a • y₁) (b • y₂)
    rw [coneGap4D_smul ha, coneGap4D_smul hb] at hge
    have hpos : 0 < a * coneGap4D y₁ + b * coneGap4D y₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1, zero_mul, zero_add, one_mul]; exact h2
      · nlinarith [mul_nonneg hb h2.le]
    linarith
  have h0_pos : 0 < (a • y₁ + b • y₂) 0 := by
    rw [coneGap4D_eq] at hgap
    linarith [spatialNorm3_nonneg (a • y₁ + b • y₂)]
  refine ⟨h0_pos, ?_⟩
  rw [coneGap4D_eq] at hgap
  have hlt : spatialNorm3 (a • y₁ + b • y₂) < (a • y₁ + b • y₂) 0 := by linarith
  have hsq : spatialNorm3 (a • y₁ + b • y₂) ^ 2 < ((a • y₁ + b • y₂) 0) ^ 2 := by
    nlinarith [spatialNorm3_nonneg (a • y₁ + b • y₂)]
  rw [spatialNorm3, Real.sq_sqrt (by positivity)] at hsq
  unfold minkowskiSq4
  linarith

/-- **CONCAVITY FLOOR FOR `coneGap4D` ON `ForwardCone4D` (`WB5`):**
    For `η₀, η₁ ∈ ForwardCone4D` and `u ∈ [0, 1]`, `(1 - u) • η₀ + u • η₁ ∈ ForwardCone4D`
    with `min (coneGap4D η₀) (coneGap4D η₁) ≤ coneGap4D ((1 - u) • η₀ + u • η₁)`. -/
theorem coneGap4D_convex_ge_min {η₀ η₁ : Spacetime4} (hη₀ : η₀ ∈ ForwardCone4D)
    (hη₁ : η₁ ∈ ForwardCone4D) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) • η₀ + u • η₁ ∈ ForwardCone4D ∧
      min (coneGap4D η₀) (coneGap4D η₁) ≤ coneGap4D ((1 - u) • η₀ + u • η₁) := by
  have hmem := convex_forwardCone4D hη₀ hη₁ (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  refine ⟨hmem, ?_⟩
  have hge := coneGap4D_add_ge ((1 - u) • η₀) (u • η₁)
  rw [coneGap4D_smul (sub_nonneg.mpr hu1), coneGap4D_smul hu0] at hge
  have hm0 : min (coneGap4D η₀) (coneGap4D η₁) ≤ coneGap4D η₀ := min_le_left _ _
  have hm1 : min (coneGap4D η₀) (coneGap4D η₁) ≤ coneGap4D η₁ := min_le_right _ _
  nlinarith

/-- `ForwardTubeSet m` is convex over `ℝ`. -/
theorem convex_forwardTubeSet (m : ℕ) : Convex ℝ (ForwardTubeSet m) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab j
  have him : imVec4 ((a • ζ₁ + b • ζ₂) j) = a • imVec4 (ζ₁ j) + b • imVec4 (ζ₂ j) := by
    ext μ
    change ((a : ℂ) * ζ₁ j μ + (b : ℂ) * ζ₂ j μ).im = a * (ζ₁ j μ).im + b * (ζ₂ j μ).im
    simp [Complex.add_im, Complex.mul_im]
  rw [him]
  exact convex_forwardCone4D (hζ₁ j) (hζ₂ j) ha hb hab

private lemma norm_minkowskiTubeDiff_slot_le {m : ℕ} (η : Spacetime4) {ε : ℝ} (hε : 0 ≤ ε)
    (x : SpacetimeN (m + 1)) (j : Fin m) :
    ‖minkowskiTubeDiff m η ε x j‖ ≤ 2 * ‖x‖ + ε * ‖η‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro μ
  dsimp [minkowskiTubeDiff]
  have h1 : ‖(((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
      Complex.I * ((ε * η μ : ℝ) : ℂ))‖ ≤
      |x j.succ μ - x j.castSucc μ| + ε * |η μ| := by
    calc ‖(((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ))‖
        ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ +
            ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = |x j.succ μ - x j.castSucc μ| + ε * |η μ| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε]
  have hx1 : |x j.succ μ| ≤ ‖x‖ :=
    (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
  have hx2 : |x j.castSucc μ| ≤ ‖x‖ :=
    (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
  have hη1 : |η μ| ≤ ‖η‖ := norm_le_pi_norm η μ
  have hsub : |x j.succ μ - x j.castSucc μ| ≤ 2 * ‖x‖ :=
    (abs_sub _ _).trans (by linarith)
  nlinarith

private lemma one_add_norm_tubeDiff_le {m : ℕ} (η : Spacetime4) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεR : ε ≤ 2) (x : SpacetimeN (m + 1)) (j : Fin m) :
    1 + ‖minkowskiTubeDiff m η ε x j‖ ≤ (2 + 2 * ‖η‖) * (1 + ‖x‖) := by
  have h := norm_minkowskiTubeDiff_slot_le η hε0 x j
  nlinarith [norm_nonneg x, norm_nonneg η]

private lemma norm_T_minkowskiTubeDiff_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    {C : ℝ} {M p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m,
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (x : SpacetimeN (m + 1)) :
    ‖T (minkowskiTubeDiff m η ε x)‖ ≤
      C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
        ε ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
  have hmem : minkowskiTubeDiff m η ε x ∈ ForwardTubeSet m :=
    fun j ↦ imVec4_minkowskiTubeDiff hη hε x j
  have h0 := hB _ hmem
  have hgap_eq : ∀ j : Fin m, coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j)) =
      ε * coneGap4D η := by
    intro j
    have him : imVec4 (minkowskiTubeDiff m η ε x j) = ε • η := by
      ext μ; simp [imVec4, minkowskiTubeDiff]
    rw [him, coneGap4D_smul hε.le]
  have hprod_gap : (∏ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j))) ^ (-(p : ℤ))) =
      (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by
    have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j))) ^ (-(p : ℤ)) =
        (coneGap4D η) ^ (-(p : ℤ)) * ε ^ (-(p : ℤ)) := by
      intro j
      rw [hgap_eq j, mul_comm, mul_zpow]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε ^ _),
      ← zpow_mul, ← zpow_mul]
    congr 1 <;> congr 1 <;> ring
  have hprod_norm : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε x j‖) ^ M) ≤
      (2 + 2 * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
    calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε x j‖) ^ M)
        ≤ ∏ _j : Fin m, ((2 + 2 * ‖η‖) * (1 + ‖x‖)) ^ M := by
          refine finset_prod_le_prod_nonneg (fun j _ ↦ by positivity) fun j _ ↦ ?_
          exact pow_le_pow_left₀ (by positivity) (one_add_norm_tubeDiff_le η hε.le hε2 x j) M
      _ = ((2 + 2 * ‖η‖) * (1 + ‖x‖)) ^ (m * M) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m]
      _ = (2 + 2 * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := mul_pow _ _ _
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hprod_gap_nn : 0 ≤ (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by positivity
  rw [hprod_gap] at h0
  calc ‖T (minkowskiTubeDiff m η ε x)‖
      ≤ C * (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε x j‖) ^ M) *
          ((coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))) := h0
    _ ≤ C * ((2 + 2 * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M)) *
          ((coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_norm hC) hprod_gap_nn
    _ = C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
          ε ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by ring

private lemma continuous_minkowskiTubeDiff (m : ℕ) (η : Spacetime4) (ε : ℝ) :
    Continuous (minkowskiTubeDiff m η ε) := by
  refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
  unfold minkowskiTubeDiff
  fun_prop

private lemma integrable_one_add_norm_spacetimeN (n : ℕ) :
    Integrable (fun x : SpacetimeN n ↦ (1 + ‖x‖) ^ (-((4 * n + 1 : ℕ) : ℝ)))
      (volume : Measure (SpacetimeN n)) := by
  refine integrable_one_add_norm ?_
  have hfr : Module.finrank ℝ (SpacetimeN n) = 4 * n := by
    simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    ring
  rw [hfr]
  push_cast
  linarith

private lemma norm_schwartz_mul_one_add_pow_le {n : ℕ} (k : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    (1 + ‖x‖) ^ k * ‖F x‖ ≤
      (2 : ℝ) ^ k * (Finset.Iic ((k, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN n) ℂ) F := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0))
    (k := k) (n := 0) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero] at h
  exact h

/-- **WB1a (INTEGRABILITY OF FORWARD-TUBE PAIRING):**
    For any continuous `T` on `ForwardTubeSet m` with `HasTubePolyBound m T`, `η ∈ ForwardCone4D`,
    `0 < ε`, and `F : 𝓢((ℝ^4)^{m+1}, ℂ)`, the integrand `x ↦ F x * T (minkowskiTubeDiff m η ε x)`
    is integrable over `(ℝ^4)^{m+1}`. -/
theorem integrable_tubePairing {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (minkowskiTubeDiff m η ε x))
      (volume : Measure (SpacetimeN (m + 1))) := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := deg + m * M
  have hcont : Continuous (fun x : SpacetimeN (m + 1) ↦ F x * T (minkowskiTubeDiff m η ε x)) :=
    F.continuous.mul (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε)
      (fun x j ↦ imVec4_minkowskiTubeDiff hη hε x j))
  let C_η : ℝ := C * (2 + ε * ‖η‖) ^ (m * M) *
      (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  have hint_dom : Integrable (fun x : SpacetimeN (m + 1) ↦
      (C_η * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))) (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmem : minkowskiTubeDiff m η ε x ∈ ForwardTubeSet m :=
    fun j ↦ imVec4_minkowskiTubeDiff hη hε x j
  have hT_le : ‖T (minkowskiTubeDiff m η ε x)‖ ≤ C_η * (1 + ‖x‖) ^ (m * M) := by
    have h0 := hB _ hmem
    have hgap_eq : ∀ j : Fin m, coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j)) =
        ε * coneGap4D η := fun j ↦ by
      have him : imVec4 (minkowskiTubeDiff m η ε x j) = ε • η := by
        ext μ; simp [imVec4, minkowskiTubeDiff]
      rw [him, coneGap4D_smul hε.le]
    have hprod_gap : (∏ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j))) ^ (-(p : ℤ))) =
        (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by
      have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε x j))) ^ (-(p : ℤ)) =
          (coneGap4D η) ^ (-(p : ℤ)) * ε ^ (-(p : ℤ)) := fun j ↦ by
        rw [hgap_eq j, mul_comm, mul_zpow]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε ^ _),
        ← zpow_mul, ← zpow_mul]
      congr 1 <;> congr 1 <;> ring
    have hslot : ∀ j : Fin m, 1 + ‖minkowskiTubeDiff m η ε x j‖ ≤
        (2 + ε * ‖η‖) * (1 + ‖x‖) := fun j ↦ by
      have h := norm_minkowskiTubeDiff_slot_le η hε.le x j
      have hprod : 0 ≤ ε * ‖η‖ * ‖x‖ := by positivity
      nlinarith [norm_nonneg x, norm_nonneg η]
    have hprod_norm : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε x j‖) ^ M) ≤
        (2 + ε * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
      calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε x j‖) ^ M)
          ≤ ∏ _j : Fin m, ((2 + ε * ‖η‖) * (1 + ‖x‖)) ^ M :=
            finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (hslot j) M
        _ = (2 + ε * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m,
              mul_pow]
    have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
    have hpg_nn : 0 ≤ (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by positivity
    rw [hprod_gap] at h0
    calc ‖T (minkowskiTubeDiff m η ε x)‖
        ≤ C * ((2 + ε * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M)) *
            ((coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))) :=
          h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_norm hC) hpg_nn)
      _ = C_η * (1 + ‖x‖) ^ (m * M) := by dsimp [C_η]; ring
  have h1x : 0 < 1 + ‖x‖ := by positivity
  have hSF := norm_schwartz_mul_one_add_pow_le K F x
  have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
    have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
      have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
          (1 + ‖x‖) ^ K * ‖F x‖ := by
        dsimp [K]; rw [pow_add]; ring
      rw [heq]; exact hSF
    rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x deg)]
    linarith
  have hCη_nn : 0 ≤ C_η := by
    have := coneGap4D_pos hη
    dsimp [C_η]; positivity
  rw [norm_mul]
  calc ‖F x‖ * ‖T (minkowskiTubeDiff m η ε x)‖
      ≤ ‖F x‖ * (C_η * (1 + ‖x‖) ^ (m * M)) :=
        mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
    _ = C_η * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
    _ ≤ C_η * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hCη_nn
    _ = (C_η * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring

/-- **WB1b (UNIFORM SEMINORM & `ε^(-m·p)` BOUND ON `tubePairing`):**
    Under `HasTubePolyBound m T` with parameters `(C, M, p)`, for every `η ∈ ForwardCone4D` with
    `0 < c_gap ≤ coneGap4D η` and `‖η‖ ≤ R_η`, and every `ε ∈ (0, 2]`,
    `‖tubePairing m T η ε F‖ ≤ C_tot * ε ^ (-(m * p : ℤ)) * sup_{≤ (K, 0)} seminorm F`. -/
theorem norm_tubePairing_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    {C : ℝ} {M p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m,
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    let deg : ℕ := 4 * (m + 1) + 1
    let K : ℕ := deg + m * M
    let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
    ‖tubePairing m T η ε F‖ ≤
      (C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg) *
        ε ^ (-(m * p : ℤ)) *
        (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
  intro deg K I_deg
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let A : ℝ := C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hint_dom : Integrable (fun x : SpacetimeN (m + 1) ↦ (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)))
      (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  calc ‖tubePairing m T η ε F‖
      ≤ ∫ x : SpacetimeN (m + 1), ‖F x * T (minkowskiTubeDiff m η ε x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : SpacetimeN (m + 1), (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_dom (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_mul]
        have hT := norm_T_minkowskiTubeDiff_le hC hB hη hε hε2 x
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hSF := norm_schwartz_mul_one_add_pow_le K F x
        have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
          have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
            have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
                (1 + ‖x‖) ^ K * ‖F x‖ := by
              dsimp [K]; rw [pow_add]; ring
            rw [heq]; exact hSF
          rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos h1x deg)]
          linarith
        calc ‖F x‖ * ‖T (minkowskiTubeDiff m η ε x)‖
            ≤ ‖F x‖ * (A * (1 + ‖x‖) ^ (m * M)) :=
              mul_le_mul_of_nonneg_left hT (norm_nonneg _)
          _ = A * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
          _ ≤ A * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hA_nn
          _ = (A * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    _ = (A * S_F) * I_deg := integral_const_mul _ _
    _ = (C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) * (2 : ℝ) ^ K * I_deg) *
          ε ^ (-(m * p : ℤ)) *
          (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F := by
        dsimp [A, S_F]; ring

/-- Ramp direction vector `v_η(k, μ) = (k : ℝ) * η μ` on `SpacetimeN (m + 1)`:
    shifting `x ↦ x + s • v_η` translates EVERY consecutive difference `x_{j+1} - x_j`
    simultaneously by `+ s • η` (`WB2`). -/
def rampShiftVec (m : ℕ) (η : Spacetime4) : SpacetimeN (m + 1) :=
  fun k μ ↦ (k.1 : ℝ) * η μ

lemma rampShiftVec_diff (m : ℕ) (η : Spacetime4) (s : ℝ) (x : SpacetimeN (m + 1))
    (j : Fin m) (μ : Fin 4) :
    (x + s • rampShiftVec m η) j.succ μ - (x + s • rampShiftVec m η) j.castSucc μ =
      (x j.succ μ - x j.castSucc μ) + s * η μ := by
  dsimp [rampShiftVec]
  push_cast
  ring

/-- Directional derivative along `rampShiftVec m η` as a continuous linear endomorphism of
    `SchwartzMap (SpacetimeN (m + 1)) ℂ` (`WB2`). -/
def rampDerivCLM (m : ℕ) (η : Spacetime4) :
    SchwartzMap (SpacetimeN (m + 1)) ℂ →L[ℂ] SchwartzMap (SpacetimeN (m + 1)) ℂ :=
  (SchwartzMap.evalCLM ℂ (SpacetimeN (m + 1)) ℂ (rampShiftVec m η)).comp
    (SchwartzMap.fderivCLM ℂ (SpacetimeN (m + 1)) ℂ)

@[simp]
lemma rampDerivCLM_apply (m : ℕ) (η : Spacetime4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (x : SpacetimeN (m + 1)) :
    rampDerivCLM m η F x = fderiv ℝ F x (rampShiftVec m η) := rfl

/-- Complex 1-variable slice `z ↦ minkowskiTubeDiff m η ε x + z • η_const` in `ℂ^{4m}`. -/
private def complexRampSlice (m : ℕ) (η : Spacetime4) (x : SpacetimeN (m + 1)) (z : ℂ) :
    Fin m → Fin 4 → ℂ :=
  fun j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + z * (η μ : ℂ)

private lemma complexRampSlice_I_mul (m : ℕ) (η : Spacetime4) (ε : ℝ)
    (x : SpacetimeN (m + 1)) :
    complexRampSlice m η x (Complex.I * (ε : ℂ)) = minkowskiTubeDiff m η ε x := by
  ext j μ
  dsimp [complexRampSlice, minkowskiTubeDiff]
  push_cast; ring

private lemma complexRampSlice_add_real (m : ℕ) (η : Spacetime4) (ε s : ℝ)
    (x : SpacetimeN (m + 1)) :
    complexRampSlice m η x ((s : ℂ) + Complex.I * (ε : ℂ)) =
      minkowskiTubeDiff m η ε (x + s • rampShiftVec m η) := by
  ext j μ
  dsimp [complexRampSlice, minkowskiTubeDiff, rampShiftVec]
  push_cast; ring

private lemma imVec4_complexRampSlice (m : ℕ) (η : Spacetime4) (x : SpacetimeN (m + 1))
    (z : ℂ) (j : Fin m) :
    imVec4 (complexRampSlice m η x z j) = z.im • η := by
  ext μ
  dsimp [imVec4, complexRampSlice]
  simp [Complex.mul_im]

private lemma complexRampSlice_mem_tube {m : ℕ} {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    (x : SpacetimeN (m + 1)) {z : ℂ} (hz : 0 < z.im) :
    complexRampSlice m η x z ∈ ForwardTubeSet m := by
  intro j
  rw [imVec4_complexRampSlice]
  refine ⟨mul_pos hz hη.1, ?_⟩
  have hsq : minkowskiSq4 (z.im • η) = z.im ^ 2 * minkowskiSq4 η := by
    unfold minkowskiSq4; dsimp; ring
  rw [hsq]
  exact mul_pos (sq_pos_of_pos hz) hη.2

private lemma hasDerivAt_complexRampSlice (m : ℕ) (η : Spacetime4) (x : SpacetimeN (m + 1))
    (z : ℂ) :
    HasDerivAt (complexRampSlice m η x) (fun (_ : Fin m) (μ : Fin 4) ↦ (η μ : ℂ)) z := by
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro μ
  have h := (hasDerivAt_id z).mul_const (η μ : ℂ)
  simpa [complexRampSlice] using h.const_add (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ))

private lemma hasDerivAt_T_complexRampSlice {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) (x : SpacetimeN (m + 1)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ ↦ T (complexRampSlice m η x w))
      (fderiv ℂ T (complexRampSlice m η x z) (fun _ μ ↦ (η μ : ℂ))) z := by
  have hmem := complexRampSlice_mem_tube hη x hz
  have hd : DifferentiableAt ℂ T (complexRampSlice m η x z) :=
    hT_holo.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds hmem)
  exact hd.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_complexRampSlice m η x z)

/-- Cauchy disk estimate on `z ↦ T (complexRampSlice m η x z)` giving polynomial growth in `x`
    of the complex directional derivative at fixed `Im z ∈ (ε₀/2, 3 ε₀/2)`. -/
private lemma norm_deriv_complexRampSlice_le {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    {C : ℝ} {M p : ℕ} (hC : 0 ≤ C)
    (hB : ∀ ζ ∈ ForwardTubeSet m,
      ‖T ζ‖ ≤ C * (∏ j : Fin m, (1 + ‖ζ j‖) ^ M) *
        (∏ j : Fin m, (coneGap4D (imVec4 (ζ j))) ^ (-(p : ℤ))))
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (x : SpacetimeN (m + 1)) {z : ℂ} (hz_im : ε₀ / 2 < z.im) (hz_norm : ‖z‖ ≤ 2 * ε₀ + 1) :
    ‖deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) z‖ ≤
      (4 / ε₀) * C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
        ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
  let ρ : ℝ := ε₀ / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let f : ℂ → ℂ := fun w ↦ T (complexRampSlice m η x (z + w))
  have him_ball : ∀ w : ℂ, ‖w‖ ≤ ρ → ε₀ / 4 < (z + w).im := by
    intro w hw
    have hw_im : |w.im| ≤ ρ := (Complex.abs_im_le_norm w).trans hw
    have h1 := (abs_le.mp hw_im).1
    rw [Complex.add_im]
    dsimp [ρ] at h1
    linarith
  have hdc : DiffContOnCl ℂ f (Metric.ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    rw [closure_ball (0 : ℂ) hρ.ne', Metric.mem_closedBall, dist_zero_right] at hw
    have hpos : 0 < (z + w).im := lt_trans hρ (him_ball w hw)
    have hd := (hasDerivAt_T_complexRampSlice hT_holo hη x hpos).comp w
      ((hasDerivAt_id w).const_add z)
    exact hd.differentiableAt.differentiableWithinAt
  have hM_bound : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖f w‖ ≤ C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
        ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have him_gt : ε₀ / 4 < (z + w).im := him_ball w hw.le
    have hpos : 0 < (z + w).im := lt_trans hρ him_gt
    have hmem := complexRampSlice_mem_tube hη x hpos
    have h0 := hB _ hmem
    have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
    -- Cleanly bound both products over `j : Fin m`
    have hgap_le : ∀ j : Fin m,
        (coneGap4D (imVec4 (complexRampSlice m η x (z + w) j))) ^ (-(p : ℤ)) ≤
          ((ε₀ / 4) * coneGap4D η) ^ (-(p : ℤ)) := by
      intro j
      rw [imVec4_complexRampSlice, coneGap4D_smul hpos.le, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast]
      refine inv_anti₀ (pow_pos (mul_pos hρ hgap_pos) p) ?_
      exact pow_le_pow_left₀ (mul_pos hρ hgap_pos).le
        (mul_le_mul_of_nonneg_right him_gt.le hgap_pos.le) p
    have hprod_gap : (∏ j : Fin m, (coneGap4D (imVec4 (complexRampSlice m η x (z + w) j))) ^ (-(p : ℤ))) ≤
        ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) := by
      calc (∏ j : Fin m, (coneGap4D (imVec4 (complexRampSlice m η x (z + w) j))) ^ (-(p : ℤ)))
          ≤ ∏ _j : Fin m, ((ε₀ / 4) * coneGap4D η) ^ (-(p : ℤ)) :=
            finset_prod_le_prod_nonneg (fun j _ ↦ by
              rw [imVec4_complexRampSlice, coneGap4D_smul hpos.le]; positivity)
              (fun j _ ↦ hgap_le j)
        _ = ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
            congr 1; ring
    have hzw_norm : ‖z + w‖ ≤ 3 * ε₀ + 1 := by
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
        _ ≤ (2 * ε₀ + 1) + ρ := by rw [hw]; linarith
        _ ≤ 3 * ε₀ + 1 := by dsimp [ρ]; linarith
    have hslot : ∀ j : Fin m, 1 + ‖complexRampSlice m η x (z + w) j‖ ≤
        (2 + (3 * ε₀ + 1) * ‖η‖) * (1 + ‖x‖) := by
      intro j
      have hle : ‖complexRampSlice m η x (z + w) j‖ ≤ 2 * ‖x‖ + (3 * ε₀ + 1) * ‖η‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro μ
        dsimp [complexRampSlice]
        have hx1 : |x j.succ μ| ≤ ‖x‖ :=
          (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
        have hx2 : |x j.castSucc μ| ≤ ‖x‖ :=
          (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
        have hη1 : |η μ| ≤ ‖η‖ := norm_le_pi_norm η μ
        calc ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + (z + w) * (η μ : ℂ)‖
            ≤ ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ + ‖(z + w) * (η μ : ℂ)‖ := norm_add_le _ _
          _ = |x j.succ μ - x j.castSucc μ| + ‖z + w‖ * |η μ| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * ‖x‖ + (3 * ε₀ + 1) * ‖η‖ := by
              have hsub : |x j.succ μ - x j.castSucc μ| ≤ 2 * ‖x‖ :=
                (abs_sub _ _).trans (by linarith)
              have hm : ‖z + w‖ * |η μ| ≤ (3 * ε₀ + 1) * ‖η‖ :=
                mul_le_mul hzw_norm hη1 (abs_nonneg _) (by positivity)
              linarith
      have hprod : 0 ≤ (3 * ε₀ + 1) * ‖η‖ * ‖x‖ := by positivity
      nlinarith [norm_nonneg x, norm_nonneg η]
    have hprod_norm : (∏ j : Fin m, (1 + ‖complexRampSlice m η x (z + w) j‖) ^ M) ≤
        (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
      calc (∏ j : Fin m, (1 + ‖complexRampSlice m η x (z + w) j‖) ^ M)
          ≤ ∏ _j : Fin m, ((2 + (3 * ε₀ + 1) * ‖η‖) * (1 + ‖x‖)) ^ M :=
            finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun j _ ↦
              pow_le_pow_left₀ (by positivity) (hslot j) M
        _ = (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m,
              mul_pow]
    have hpg_nn : 0 ≤ ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) := by positivity
    calc ‖f w‖
        ≤ C * (∏ j : Fin m, (1 + ‖complexRampSlice m η x (z + w) j‖) ^ M) *
            (∏ j : Fin m, (coneGap4D (imVec4 (complexRampSlice m η x (z + w) j))) ^ (-(p : ℤ))) := h0
      _ ≤ C * ((2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) * (1 + ‖x‖) ^ (m * M)) *
            ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_norm hC) hprod_gap
            (Finset.prod_nonneg fun j _ ↦ by
              rw [imVec4_complexRampSlice, coneGap4D_smul hpos.le]; positivity)
            (by positivity)
      _ = C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
            ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdc hM_bound
  have hderiv_eq : deriv f 0 = deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) z := by
    have hz_pos : 0 < z.im := by linarith
    have hd1 := hasDerivAt_T_complexRampSlice hT_holo hη x hz_pos
    have hd1' : HasDerivAt (fun w : ℂ ↦ T (complexRampSlice m η x w))
        (fderiv ℂ T (complexRampSlice m η x z) (fun _ μ ↦ (η μ : ℂ))) (z + 0) := by
      simpa [add_zero] using hd1
    have hd2 : HasDerivAt f (fderiv ℂ T (complexRampSlice m η x z) (fun _ μ ↦ (η μ : ℂ))) 0 := by
      have hcomp := hd1'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
      rw [mul_one] at hcomp
      exact hcomp
    rw [hd2.deriv, hd1.deriv]
  rw [hderiv_eq] at hcauchy
  calc ‖deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) z‖
      ≤ (C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
          ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M)) / ρ := hcauchy
    _ = (4 / ε₀) * C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
          ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by
        dsimp [ρ]; field_simp [hε₀.ne']

/-- **WB2 (RAMP-SHIFT CAUCHY–RIEMANN ODE FOR `tubePairing`):**
    For any `T` holomorphic on `ForwardTubeSet m` with `HasTubePolyBound m T`, `η ∈ ForwardCone4D`,
    `0 < ε`, and `F : 𝓢((ℝ^4)^{m+1}, ℂ)`,
    `d/dε [tubePairing m T η ε F] = -i * tubePairing m T η ε (rampDerivCLM m η F)`. -/
theorem hasDerivAt_tubePairing {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun ε : ℝ ↦ tubePairing m T η ε F)
      (-Complex.I * tubePairing m T η ε₀ (rampDerivCLM m η F)) ε₀ := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  have hT_cont : ContinuousOn T (ForwardTubeSet m) := hT_holo.continuousOn
  -- Step 1: Differentiate `ε ↦ ∫ F(x) T(complexRampSlice m η x (I * ε))` at `ε₀` using Cauchy bound.
  let g_eps : ℝ → SpacetimeN (m + 1) → ℂ := fun ε x ↦ F x * T (minkowskiTubeDiff m η ε x)
  let g_eps' : ℝ → SpacetimeN (m + 1) → ℂ := fun ε x ↦
    F x * (Complex.I * deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) (Complex.I * (ε : ℂ)))
  let A_cauchy : ℝ := (4 / ε₀) * C * (2 + (3 * ε₀ + 1) * ‖η‖) ^ (m * M) *
      ((ε₀ / 4) * coneGap4D η) ^ (-(m * p : ℤ))
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := deg + m * M
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let bound_x : SpacetimeN (m + 1) → ℝ := fun x ↦ (A_cauchy * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hbound_int : Integrable bound_x (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  have hball_nhds : Metric.ball ε₀ (ε₀ / 2) ∈ 𝓝 ε₀ := Metric.ball_mem_nhds ε₀ (half_pos hε₀)
  have h1_deriv : HasDerivAt (fun ε : ℝ ↦ tubePairing m T η ε F)
      (∫ x : SpacetimeN (m + 1), g_eps' ε₀ x) ε₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := g_eps) (F' := g_eps')
      (bound := bound_x) hball_nhds ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.eventually_of_mem hball_nhds fun ε hε_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hε_mem
      have hε_pos : 0 < ε := by linarith
      exact (F.continuous.mul (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε)
        (fun x j ↦ imVec4_minkowskiTubeDiff hη hε_pos x j))).aestronglyMeasurable
    · exact integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε₀ F
    · -- Measurability of `g_eps' ε₀` as pointwise limit of continuous difference quotients
      refine aestronglyMeasurable_deriv_slice (f := g_eps) (f' := g_eps' ε₀) (t₀ := ε₀) (δ := ε₀ / 2)
        (half_pos hε₀) (fun t ht ↦ ?_) (fun x ↦ ?_)
      · have ht_pos : 0 < t := by linarith [(abs_lt.mp ht).1]
        exact F.continuous.mul (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η t)
          (fun x j ↦ imVec4_minkowskiTubeDiff hη ht_pos x j))
      · have hd_slice := hasDerivAt_T_complexRampSlice hT_holo hη x (by simp [hε₀] : 0 < (Complex.I * (ε₀ : ℂ)).im)
        have hd_map : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I ε₀ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := ε₀)).const_mul Complex.I
        have hcomp2 : HasDerivAt (fun t : ℝ ↦ T (complexRampSlice m η x (Complex.I * (t : ℂ))))
            (Complex.I * deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) (Complex.I * (ε₀ : ℂ))) ε₀ := by
          have := hd_slice.scomp ε₀ hd_map
          rw [← hd_slice.deriv, smul_eq_mul] at this
          exact this
        have heq_fn : (fun t : ℝ ↦ g_eps t x) =
            fun t : ℝ ↦ F x * T (complexRampSlice m η x (Complex.I * (t : ℂ))) := by
          funext t; dsimp [g_eps]; rw [complexRampSlice_I_mul]
        rw [heq_fn]
        exact hcomp2.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x ε hε_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hε_mem
      have hε_gt : ε₀ / 2 < ε := by linarith
      have hε_lt : ε < 3 * ε₀ / 2 := by linarith
      have hz_im : ε₀ / 2 < (Complex.I * (ε : ℂ)).im := by simp [hε_gt]
      have hz_norm : ‖Complex.I * (ε : ℂ)‖ ≤ 2 * ε₀ + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      have hc := norm_deriv_complexRampSlice_le hT_holo hC hB hη hε₀ x hz_im hz_norm
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hSF := norm_schwartz_mul_one_add_pow_le K F x
      have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
          have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
              (1 + ‖x‖) ^ K * ‖F x‖ := by
            dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hSF
        rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1x deg)]
        linarith
      have hA_nn : 0 ≤ A_cauchy := by
        have := coneGap4D_pos hη; dsimp [A_cauchy]; positivity
      dsimp [g_eps', bound_x]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc ‖F x‖ * ‖deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) (Complex.I * (ε : ℂ))‖
          ≤ ‖F x‖ * (A_cauchy * (1 + ‖x‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hc (norm_nonneg _)
        _ = A_cauchy * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
        _ ≤ A_cauchy * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hA_nn
        _ = (A_cauchy * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun x ε hε_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hε_mem
      have hε_pos : 0 < ε := by linarith
      have hd_slice := hasDerivAt_T_complexRampSlice hT_holo hη x (by simp [hε_pos] : 0 < (Complex.I * (ε : ℂ)).im)
      have hd_map : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I ε := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ε)).const_mul Complex.I
      have hcomp2 : HasDerivAt (fun t : ℝ ↦ T (complexRampSlice m η x (Complex.I * (t : ℂ))))
          (Complex.I * deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) (Complex.I * (ε : ℂ))) ε := by
        have := hd_slice.scomp ε hd_map
        rw [← hd_slice.deriv, smul_eq_mul] at this
        exact this
      have heq_fn : (fun t : ℝ ↦ g_eps t x) =
          fun t : ℝ ↦ F x * T (complexRampSlice m η x (Complex.I * (t : ℂ))) := by
        funext t; dsimp [g_eps]; rw [complexRampSlice_I_mul]
      rw [heq_fn]
      exact hcomp2.const_mul (F x)
  -- Step 2: Differentiate `s ↦ ∫ F(x) T(complexRampSlice m η x (s + I * ε₀))` at `s = 0` in TWO ways:
  --   Way A: directly under the integral -> `∫ F(x) * deriv_w T (I * ε₀)`.
  --   Way B: via `x ↦ x - s • rampShiftVec m η` -> `- ∫ (rampDerivCLM m η F) x * T(minkowskiTubeDiff m η ε₀ x)`.
  let h_s : ℝ → SpacetimeN (m + 1) → ℂ :=
    fun s x ↦ F x * T (complexRampSlice m η x ((s : ℂ) + Complex.I * (ε₀ : ℂ)))
  let h_s' : ℝ → SpacetimeN (m + 1) → ℂ :=
    fun s x ↦ F x * deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) ((s : ℂ) + Complex.I * (ε₀ : ℂ))
  have hball0 : Metric.ball (0 : ℝ) (min (ε₀ / 2) (1 / 2)) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min (half_pos hε₀) (by norm_num))
  have h2A : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), h_s s x)
      (∫ x : SpacetimeN (m + 1), h_s' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := h_s) (F' := h_s')
      (bound := bound_x) hball0 ?_ ?_ ?_ ?_ hbound_int ?_).2
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have hcont_s : Continuous (h_s s) := by
        have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦
            complexRampSlice m η x ((s : ℂ) + Complex.I * (ε₀ : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          unfold complexRampSlice; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp
          (fun x ↦ complexRampSlice_mem_tube hη x (by simp [hε₀])))
      exact hcont_s.aestronglyMeasurable
    · have h0eq : h_s 0 = fun x ↦ F x * T (minkowskiTubeDiff m η ε₀ x) := by
        funext x; dsimp [h_s]; rw [zero_add, complexRampSlice_I_mul]
      rw [h0eq]
      exact integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε₀ F
    · refine aestronglyMeasurable_deriv_slice (f := h_s) (f' := h_s' 0) (t₀ := 0) (δ := 1)
        one_pos (fun s _ ↦ ?_) (fun x ↦ ?_)
      · have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦
            complexRampSlice m η x ((s : ℂ) + Complex.I * (ε₀ : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          unfold complexRampSlice; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp
          (fun x ↦ complexRampSlice_mem_tube hη x (by simp [hε₀])))
      · have hd_slice := hasDerivAt_T_complexRampSlice hT_holo hη x
          (by simp [hε₀] : 0 < (((0 : ℝ) : ℂ) + Complex.I * (ε₀ : ℂ)).im)
        have hd_map : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (ε₀ : ℂ)) 1 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const (Complex.I * (ε₀ : ℂ))
        have hcomp := hd_slice.scomp (0 : ℝ) hd_map
        rw [← hd_slice.deriv, one_smul] at hcomp
        exact hcomp.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs_mem
      have hs_abs : |s| < 1 / 2 := abs_lt.mpr ⟨by linarith [min_le_right (ε₀ / 2) (1 / 2)],
        by linarith [min_le_right (ε₀ / 2) (1 / 2)]⟩
      have hz_im : ε₀ / 2 < ((s : ℂ) + Complex.I * (ε₀ : ℂ)).im := by simp; linarith
      have hz_norm : ‖(s : ℂ) + Complex.I * (ε₀ : ℂ)‖ ≤ 2 * ε₀ + 1 := by
        calc ‖(s : ℂ) + Complex.I * (ε₀ : ℂ)‖
            ≤ ‖(s : ℂ)‖ + ‖Complex.I * (ε₀ : ℂ)‖ := norm_add_le _ _
          _ = |s| + ε₀ := by
              rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε₀]
          _ ≤ 2 * ε₀ + 1 := by linarith
      have hc := norm_deriv_complexRampSlice_le hT_holo hC hB hη hε₀ x hz_im hz_norm
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hSF := norm_schwartz_mul_one_add_pow_le K F x
      have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
          have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
              (1 + ‖x‖) ^ K * ‖F x‖ := by
            dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hSF
        rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1x deg)]
        linarith
      have hA_nn : 0 ≤ A_cauchy := by
        have := coneGap4D_pos hη; dsimp [A_cauchy]; positivity
      dsimp [h_s', bound_x]
      rw [norm_mul]
      calc ‖F x‖ * ‖deriv (fun w : ℂ ↦ T (complexRampSlice m η x w)) ((s : ℂ) + Complex.I * (ε₀ : ℂ))‖
          ≤ ‖F x‖ * (A_cauchy * (1 + ‖x‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hc (norm_nonneg _)
        _ = A_cauchy * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
        _ ≤ A_cauchy * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hA_nn
        _ = (A_cauchy * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun x s _ ↦ ?_
      have hd_slice := hasDerivAt_T_complexRampSlice hT_holo hη x
        (by simp [hε₀] : 0 < ((s : ℂ) + Complex.I * (ε₀ : ℂ)).im)
      have hd_map : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * (ε₀ : ℂ)) 1 s := by
        have h := Complex.ofRealCLM.hasDerivAt (x := s)
        simpa using h.add_const (Complex.I * (ε₀ : ℂ))
      have hcomp := hd_slice.scomp s hd_map
      rw [← hd_slice.deriv, one_smul] at hcomp
      exact hcomp.const_mul (F x)
  -- Way B: change of variables `y = x + s • rampShiftVec m η`
  have hchg_fn : (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), h_s s x) =
      fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1),
        F (y - s • rampShiftVec m η) * T (minkowskiTubeDiff m η ε₀ y) := by
    funext s
    have hmp := measurePreserving_add_right (volume : Measure (SpacetimeN (m + 1)))
      (s • rampShiftVec m η)
    have hcomp := MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (s • rampShiftVec m η)) hmp
      (fun y : SpacetimeN (m + 1) ↦
        F (y - s • rampShiftVec m η) * T (minkowskiTubeDiff m η ε₀ y))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [h_s]
    rw [add_sub_cancel_right, complexRampSlice_add_real]
  -- Differentiate Way B at `s = 0` using Schwartz decay of `rampDerivCLM m η F`
  let v_η : SpacetimeN (m + 1) := rampShiftVec m η
  let q_s : ℝ → SpacetimeN (m + 1) → ℂ := fun s y ↦
    F (y - s • v_η) * T (minkowskiTubeDiff m η ε₀ y)
  let q_s' : ℝ → SpacetimeN (m + 1) → ℂ := fun s y ↦
    -(rampDerivCLM m η F (y - s • v_η)) * T (minkowskiTubeDiff m η ε₀ y)
  let DF : SchwartzMap (SpacetimeN (m + 1)) ℂ := rampDerivCLM m η F
  let S_DF : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) DF
  let C_T : ℝ := C * (2 + ε₀ * ‖η‖) ^ (m * M) *
      (coneGap4D η) ^ (-(m * p : ℤ)) * ε₀ ^ (-(m * p : ℤ))
  let R_v : ℝ := 1 + ‖v_η‖
  let bound_y : SpacetimeN (m + 1) → ℝ := fun y ↦
    (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))
  have hbound_y_int : Integrable bound_y (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  have h2B : HasDerivAt (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1), q_s s y)
      (∫ y : SpacetimeN (m + 1), q_s' 0 y) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := q_s) (F' := q_s')
      (bound := bound_y) (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ hbound_y_int ?_).2
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have hcont_q : Continuous (q_s s) :=
        (F.continuous.comp (continuous_id.sub continuous_const)).mul
          (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε₀)
            (fun y j ↦ imVec4_minkowskiTubeDiff hη hε₀ y j))
      exact hcont_q.aestronglyMeasurable
    · have h0eq : q_s 0 = fun y ↦ F y * T (minkowskiTubeDiff m η ε₀ y) := by
        funext y; simp [q_s]
      rw [h0eq]
      exact integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε₀ F
    · have hcont_q' : Continuous (q_s' 0) := by
        have h0eq : q_s' 0 = fun y ↦ -(DF y) * T (minkowskiTubeDiff m η ε₀ y) := by
          funext y; simp [q_s', DF]
        rw [h0eq]
        exact DF.continuous.neg.mul (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε₀)
          (fun y j ↦ imVec4_minkowskiTubeDiff hη hε₀ y j))
      exact hcont_q'.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_mem
      have hmem : minkowskiTubeDiff m η ε₀ y ∈ ForwardTubeSet m :=
        fun j ↦ imVec4_minkowskiTubeDiff hη hε₀ y j
      have hT_le : ‖T (minkowskiTubeDiff m η ε₀ y)‖ ≤ C_T * (1 + ‖y‖) ^ (m * M) := by
        have h0 := hB _ hmem
        have hgap_eq : ∀ j : Fin m, coneGap4D (imVec4 (minkowskiTubeDiff m η ε₀ y j)) =
            ε₀ * coneGap4D η := fun j ↦ by
          have him : imVec4 (minkowskiTubeDiff m η ε₀ y j) = ε₀ • η := by
            ext μ; simp [imVec4, minkowskiTubeDiff]
          rw [him, coneGap4D_smul hε₀.le]
        have hprod_gap : (∏ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε₀ y j))) ^ (-(p : ℤ))) =
            (coneGap4D η) ^ (-(m * p : ℤ)) * ε₀ ^ (-(m * p : ℤ)) := by
          have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε₀ y j))) ^ (-(p : ℤ)) =
              (coneGap4D η) ^ (-(p : ℤ)) * ε₀ ^ (-(p : ℤ)) := fun j ↦ by
            rw [hgap_eq j, mul_comm, mul_zpow]
          simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε₀ ^ _),
            ← zpow_mul, ← zpow_mul]
          congr 1 <;> congr 1 <;> ring
        have hslot : ∀ j : Fin m, 1 + ‖minkowskiTubeDiff m η ε₀ y j‖ ≤
            (2 + ε₀ * ‖η‖) * (1 + ‖y‖) := fun j ↦ by
          have h := norm_minkowskiTubeDiff_slot_le η hε₀.le y j
          have hprod : 0 ≤ ε₀ * ‖η‖ * ‖y‖ := by positivity
          nlinarith [norm_nonneg y, norm_nonneg η]
        have hprod_norm : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε₀ y j‖) ^ M) ≤
            (2 + ε₀ * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
          calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε₀ y j‖) ^ M)
              ≤ ∏ _j : Fin m, ((2 + ε₀ * ‖η‖) * (1 + ‖y‖)) ^ M :=
                finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun j _ ↦
                  pow_le_pow_left₀ (by positivity) (hslot j) M
            _ = (2 + ε₀ * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m,
                  mul_pow]
        have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
        have hpg_nn : 0 ≤ (coneGap4D η) ^ (-(m * p : ℤ)) * ε₀ ^ (-(m * p : ℤ)) := by positivity
        rw [hprod_gap] at h0
        calc ‖T (minkowskiTubeDiff m η ε₀ y)‖
            ≤ C * ((2 + ε₀ * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M)) *
                ((coneGap4D η) ^ (-(m * p : ℤ)) * ε₀ ^ (-(m * p : ℤ))) :=
              h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_norm hC) hpg_nn)
          _ = C_T * (1 + ‖y‖) ^ (m * M) := by dsimp [C_T]; ring
      -- Bound `1 + ‖y‖ ≤ R_v * (1 + ‖y - s • v_η‖)` for `|s| < 1`
      have hnorm_shift : 1 + ‖y‖ ≤ R_v * (1 + ‖y - s • v_η‖) := by
        have htri : ‖y‖ ≤ ‖y - s • v_η‖ + ‖s • v_η‖ := by
          have := norm_add_le (y - s • v_η) (s • v_η)
          simpa [sub_add_cancel] using this
        have hs_le : ‖s • v_η‖ ≤ ‖v_η‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) hs_mem.le
        dsimp [R_v]
        nlinarith [norm_nonneg (y - s • v_η), norm_nonneg v_η]
      have hDF_bound : (1 + ‖y‖) ^ K * ‖DF (y - s • v_η)‖ ≤ R_v ^ K * S_DF := by
        have h1 := norm_schwartz_mul_one_add_pow_le K DF (y - s • v_η)
        have hpow : (1 + ‖y‖) ^ K ≤ R_v ^ K * (1 + ‖y - s • v_η‖) ^ K := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hnorm_shift K
        calc (1 + ‖y‖) ^ K * ‖DF (y - s • v_η)‖
            ≤ (R_v ^ K * (1 + ‖y - s • v_η‖) ^ K) * ‖DF (y - s • v_η)‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = R_v ^ K * ((1 + ‖y - s • v_η‖) ^ K * ‖DF (y - s • v_η)‖) := by ring
          _ ≤ R_v ^ K * S_DF := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1y : 0 < 1 + ‖y‖ := by positivity
      have hDF_le : ‖DF (y - s • v_η)‖ * (1 + ‖y‖) ^ (m * M) ≤
          (R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖y‖) ^ deg * (‖DF (y - s • v_η)‖ * (1 + ‖y‖) ^ (m * M)) ≤
            R_v ^ K * S_DF := by
          have heq : (1 + ‖y‖) ^ deg * (‖DF (y - s • v_η)‖ * (1 + ‖y‖) ^ (m * M)) =
              (1 + ‖y‖) ^ K * ‖DF (y - s • v_η)‖ := by
            dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hDF_bound
        rw [Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1y deg)]
        linarith
      have hCT_nn : 0 ≤ C_T := by
        have := coneGap4D_pos hη; dsimp [C_T]; positivity
      dsimp [q_s', bound_y]
      rw [norm_mul, norm_neg]
      calc ‖DF (y - s • v_η)‖ * ‖T (minkowskiTubeDiff m η ε₀ y)‖
          ≤ ‖DF (y - s • v_η)‖ * (C_T * (1 + ‖y‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
        _ = C_T * (‖DF (y - s • v_η)‖ * (1 + ‖y‖) ^ (m * M)) := by ring
        _ ≤ C_T * ((R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
            mul_le_mul_of_nonneg_left hDF_le hCT_nn
        _ = (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun y s _ ↦ ?_
      have hd_sub : HasDerivAt (fun t : ℝ ↦ y - t • v_η) (-v_η) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • v_η) v_η s := by
          simpa using (hasDerivAt_id s).smul_const v_η
        simpa using h1.const_sub y
      have hd_F : HasDerivAt (fun t : ℝ ↦ F (y - t • v_η)) (-(DF (y - s • v_η))) s := by
        have hcomp := (F.differentiableAt (x := y - s • v_η)).hasFDerivAt.comp_hasDerivAt s hd_sub
        have hval : (fderiv ℝ (⇑F) (y - s • v_η)) (-v_η) = -(DF (y - s • v_η)) := by
          simp [DF, rampDerivCLM_apply, v_η]
        rw [hval] at hcomp
        exact hcomp
      exact hd_F.mul_const (T (minkowskiTubeDiff m η ε₀ y))
  -- Equate Way A and Way B derivatives at `s = 0`
  rw [hchg_fn] at h2A
  have hAB : (∫ x : SpacetimeN (m + 1), h_s' 0 x) = ∫ y : SpacetimeN (m + 1), q_s' 0 y :=
    h2A.unique h2B
  -- Relate `g_eps' ε₀` to `Complex.I * h_s' 0` and `q_s' 0` to `- tubePairing ... (rampDerivCLM m η F)`
  have hg_eq : (∫ x : SpacetimeN (m + 1), g_eps' ε₀ x) =
      Complex.I * ∫ x : SpacetimeN (m + 1), h_s' 0 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [g_eps', h_s']
    rw [zero_add]
    ring
  have hq_eq : (∫ y : SpacetimeN (m + 1), q_s' 0 y) =
      -tubePairing m T η ε₀ (rampDerivCLM m η F) := by
    unfold tubePairing
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [q_s', v_η]
  rw [hg_eq, hAB, hq_eq, mul_neg, ← neg_mul] at h1_deriv
  exact h1_deriv

/-- General directional perturbation lemma (`WB5` helper): for fixed `η ∈ ForwardCone4D`, `0 < ε`,
    and ANY real 4-vector `v : Spacetime4`, the map `t ↦ tubePairing m T (η + t • v) ε F` has
    derivative `-i * ε * tubePairing m T η ε (rampDerivCLM m v F)` at `t = 0`. -/
private theorem hasDerivAt_tubePairing_dir {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) (v : Spacetime4) {ε : ℝ} (hε : 0 < ε)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    HasDerivAt (fun t : ℝ ↦ tubePairing m T (η + t • v) ε F)
      (-Complex.I * (ε : ℂ) * tubePairing m T η ε (rampDerivCLM m v F)) 0 := by
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  have hT_cont : ContinuousOn T (ForwardTubeSet m) := hT_holo.continuousOn
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  -- Slice `w ↦ (x_{j+1} - x_j) + i ε η + w * v` stays in `ForwardTubeSet m` whenever `|w.im| < r_cone`
  let v_scale : ℝ := 1 + 4 * ‖v‖
  have hv_scale_pos : 0 < v_scale := by dsimp [v_scale]; positivity
  let ρ : ℝ := (ε * coneGap4D η) / (4 * v_scale)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  let slice : SpacetimeN (m + 1) → ℂ → Fin m → Fin 4 → ℂ :=
    fun x w j μ ↦ ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
      Complex.I * ((ε * η μ : ℝ) : ℂ) + w * (v μ : ℂ)
  have hcone_gap_im : ∀ (w : ℂ), |w.im| ≤ 2 * ρ →
      (ε * coneGap4D η) / 2 ≤ coneGap4D (ε • η + w.im • v) := by
    intro w hw
    have hv_norm3 : spatialNorm3 (w.im • v) ≤ 2 * ‖v‖ * |w.im| := by
      rw [spatialNorm3]
      have hcoord : ∀ μ : Fin 4, |v μ| ≤ ‖v‖ := fun μ ↦ norm_le_pi_norm v μ
      have hsq : ((w.im * v 1) ^ 2 + (w.im * v 2) ^ 2 + (w.im * v 3) ^ 2) ≤
          (2 * ‖v‖ * |w.im|) ^ 2 := by
        have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hcoord 1)
        have h2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hcoord 2)
        have h3 : (v 3) ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact hcoord 3)
        have hw2 : w.im ^ 2 = |w.im| ^ 2 := (sq_abs w.im).symm
        nlinarith [sq_nonneg ‖v‖, sq_nonneg |w.im|]
      calc Real.sqrt ((w.im * v 1) ^ 2 + (w.im * v 2) ^ 2 + (w.im * v 3) ^ 2)
          ≤ Real.sqrt ((2 * ‖v‖ * |w.im|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * ‖v‖ * |w.im| := Real.sqrt_sq (by positivity)
    have htri : spatialNorm3 (ε • η + w.im • v) ≤
        spatialNorm3 (ε • η) + spatialNorm3 (w.im • v) := spatialNorm3_add_le _ _
    have h0_bound : -(‖v‖ * |w.im|) ≤ w.im * v 0 := by
      have h1 : |w.im * v 0| ≤ ‖v‖ * |w.im| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v 0) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have h3v : 3 * ‖v‖ * |w.im| ≤ (ε * coneGap4D η) / 2 := by
      have h1 : 3 * ‖v‖ ≤ v_scale := by dsimp [v_scale]; linarith [norm_nonneg v]
      have h2 : 3 * ‖v‖ * |w.im| ≤ v_scale * (2 * ρ) :=
        mul_le_mul h1 hw (abs_nonneg _) hv_scale_pos.le
      have h3 : v_scale * (2 * ρ) = (ε * coneGap4D η) / 2 := by
        dsimp [ρ]; field_simp [hv_scale_pos.ne']; ring
      linarith
    rw [coneGap4D_eq]
    have hsm := coneGap4D_smul hε.le η
    rw [coneGap4D_eq] at hsm
    have hsm0 : (ε • η) 0 = ε * η 0 := rfl
    rw [hsm0] at hsm
    change (ε * η 0 + w.im * v 0) - spatialNorm3 (ε • η + w.im • v) ≥ (ε * coneGap4D η) / 2
    linarith
  have hmem_slice : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), |w.im| ≤ 2 * ρ →
      slice x w ∈ ForwardTubeSet m := by
    intro x w hw j
    have him : imVec4 (slice x w j) = ε • η + w.im • v := by
      ext μ; dsimp [imVec4, slice]; simp [Complex.mul_im]
    rw [him]
    have hgap : (ε * coneGap4D η) / 2 ≤ coneGap4D (ε • η + w.im • v) := hcone_gap_im w hw
    have hgap_pos' : 0 < coneGap4D (ε • η + w.im • v) := lt_of_lt_of_le (by positivity) hgap
    rw [coneGap4D_eq] at hgap_pos'
    have h0_pos : 0 < (ε • η + w.im • v) 0 := by linarith [spatialNorm3_nonneg (ε • η + w.im • v)]
    refine ⟨h0_pos, ?_⟩
    have hsq : spatialNorm3 (ε • η + w.im • v) ^ 2 < ((ε • η + w.im • v) 0) ^ 2 := by
      nlinarith [spatialNorm3_nonneg (ε • η + w.im • v)]
    rw [spatialNorm3, Real.sq_sqrt (by positivity)] at hsq
    unfold minkowskiSq4
    linarith
  have hd_slice : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), |w.im| ≤ 2 * ρ →
      HasDerivAt (fun z : ℂ ↦ T (slice x z))
        (fderiv ℂ T (slice x w) (fun _ μ ↦ (v μ : ℂ))) w := by
    intro x w hw
    have hdT : DifferentiableAt ℂ T (slice x w) :=
      hT_holo.differentiableAt ((isOpen_forwardTubeSet m).mem_nhds (hmem_slice x w hw))
    have hd_arg : HasDerivAt (slice x) (fun (_ : Fin m) (μ : Fin 4) ↦ (v μ : ℂ)) w := by
      rw [hasDerivAt_pi]; intro j; rw [hasDerivAt_pi]; intro μ
      simpa [slice] using ((hasDerivAt_id w).mul_const (v μ : ℂ)).const_add
        (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ))
    exact hdT.hasFDerivAt.comp_hasDerivAt w hd_arg
  -- Uniform Cauchy derivative bound for `‖w‖ ≤ ρ`
  let R_c : ℝ := 2 + ε * ‖η‖ + (2 * ρ) * ‖v‖
  let A_c : ℝ := (1 / ρ) * C * R_c ^ (m * M) * ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ))
  have hcauchy_dir : ∀ (x : SpacetimeN (m + 1)) (w : ℂ), ‖w‖ ≤ ρ →
      ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖ ≤ A_c * (1 + ‖x‖) ^ (m * M) := by
    intro x w hw
    let f : ℂ → ℂ := fun u ↦ T (slice x (w + u))
    have hdc : DiffContOnCl ℂ f (Metric.ball 0 ρ) := by
      refine DifferentiableOn.diffContOnCl fun u hu ↦ ?_
      rw [closure_ball (0 : ℂ) hρ_pos.ne', Metric.mem_closedBall, dist_zero_right] at hu
      have him : |(w + u).im| ≤ 2 * ρ :=
        (Complex.abs_im_le_norm _).trans ((norm_add_le w u).trans (by linarith))
      exact ((hd_slice x (w + u) him).comp u ((hasDerivAt_id u).const_add w)).differentiableAt.differentiableWithinAt
    have hM_sph : ∀ u ∈ Metric.sphere (0 : ℂ) ρ,
        ‖f u‖ ≤ C * R_c ^ (m * M) * ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) *
          (1 + ‖x‖) ^ (m * M) := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      have hwu : ‖w + u‖ ≤ 2 * ρ := (norm_add_le w u).trans (by rw [hu]; linarith)
      have him : |(w + u).im| ≤ 2 * ρ := (Complex.abs_im_le_norm _).trans hwu
      have hmem := hmem_slice x (w + u) him
      have h0 := hB _ hmem
      have hgap_ge := hcone_gap_im (w + u) him
      have hpg : (∏ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ))) ≤
          ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) := by
        have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ)) ≤
            ((ε * coneGap4D η) / 2) ^ (-(p : ℤ)) := fun j ↦ by
          have himj : imVec4 (slice x (w + u) j) = ε • η + (w + u).im • v := by
            ext μ; dsimp [imVec4, slice]; simp [Complex.mul_im]
          rw [himj, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos (by positivity) p) (pow_le_pow_left₀ (by positivity) hgap_ge p)
        calc (∏ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ)))
            ≤ ∏ _j : Fin m, ((ε * coneGap4D η) / 2) ^ (-(p : ℤ)) :=
              finset_prod_le_prod_nonneg (fun j _ ↦ by
                have := coneGap4D_pos (hmem j); positivity) (fun j _ ↦ h1 j)
          _ = ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
              congr 1; ring
      have hslot : ∀ j : Fin m, 1 + ‖slice x (w + u) j‖ ≤ R_c * (1 + ‖x‖) := by
        intro j
        have hle : ‖slice x (w + u) j‖ ≤ 2 * ‖x‖ + ε * ‖η‖ + (2 * ρ) * ‖v‖ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro μ
          dsimp [slice]
          have hx1 : |x j.succ μ| ≤ ‖x‖ :=
            (norm_le_pi_norm (x j.succ) μ).trans (norm_le_pi_norm x j.succ)
          have hx2 : |x j.castSucc μ| ≤ ‖x‖ :=
            (norm_le_pi_norm (x j.castSucc) μ).trans (norm_le_pi_norm x j.castSucc)
          have hsub : |x j.succ μ - x j.castSucc μ| ≤ 2 * ‖x‖ := (abs_sub _ _).trans (by linarith)
          have h1 : ‖(((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
              Complex.I * ((ε * η μ : ℝ) : ℂ)) + (w + u) * (v μ : ℂ)‖ ≤
              ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ +
              ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ + ‖(w + u) * (v μ : ℂ)‖ := by
            linarith [norm_add_le (((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) +
                Complex.I * ((ε * η μ : ℝ) : ℂ)) ((w + u) * (v μ : ℂ)),
              norm_add_le ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) (Complex.I * ((ε * η μ : ℝ) : ℂ))]
          have h2 : ‖((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)‖ = |x j.succ μ - x j.castSucc μ| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          have h3 : ‖Complex.I * ((ε * η μ : ℝ) : ℂ)‖ ≤ ε * ‖η‖ := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos hε]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm η μ) hε.le
          have h4 : ‖(w + u) * (v μ : ℂ)‖ ≤ (2 * ρ) * ‖v‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul hwu (norm_le_pi_norm v μ) (abs_nonneg _) (by positivity)
          linarith
        dsimp [R_c]
        have hprod : 0 ≤ (ε * ‖η‖ + (2 * ρ) * ‖v‖) * ‖x‖ := by positivity
        nlinarith [norm_nonneg x, norm_nonneg η, norm_nonneg v]
      have hpn : (∏ j : Fin m, (1 + ‖slice x (w + u) j‖) ^ M) ≤ R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
        calc (∏ j : Fin m, (1 + ‖slice x (w + u) j‖) ^ M)
            ≤ ∏ _j : Fin m, (R_c * (1 + ‖x‖)) ^ M :=
              finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun j _ ↦
                pow_le_pow_left₀ (by positivity) (hslot j) M
          _ = R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m, mul_pow]
      calc ‖f u‖
          ≤ C * (∏ j : Fin m, (1 + ‖slice x (w + u) j‖) ^ M) *
              (∏ j : Fin m, (coneGap4D (imVec4 (slice x (w + u) j))) ^ (-(p : ℤ))) := h0
        _ ≤ C * (R_c ^ (m * M) * (1 + ‖x‖) ^ (m * M)) *
              ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpn hC) hpg
              (Finset.prod_nonneg fun j _ ↦ by have := coneGap4D_pos (hmem j); positivity)
              (by positivity)
        _ = C * R_c ^ (m * M) * ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M) := by ring
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdc hM_sph
    have hdeq : deriv f 0 = deriv (fun z : ℂ ↦ T (slice x z)) w := by
      have himw : |w.im| ≤ 2 * ρ := (Complex.abs_im_le_norm w).trans (by linarith)
      have hd1 := hd_slice x w himw
      have hd1' : HasDerivAt (fun z : ℂ ↦ T (slice x z))
          (fderiv ℂ T (slice x w) (fun _ μ ↦ (v μ : ℂ))) (w + 0) := by
        simpa [add_zero] using hd1
      have hd2 : HasDerivAt f (fderiv ℂ T (slice x w) (fun _ μ ↦ (v μ : ℂ))) 0 := by
        have hcomp := hd1'.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add w)
        rw [mul_one] at hcomp
        exact hcomp
      rw [hd2.deriv, hd1.deriv]
    rw [hdeq] at hc
    calc ‖deriv (fun z : ℂ ↦ T (slice x z)) w‖
        ≤ (C * R_c ^ (m * M) * ((ε * coneGap4D η) / 2) ^ (-(m * p : ℤ)) * (1 + ‖x‖) ^ (m * M)) / ρ := hc
      _ = A_c * (1 + ‖x‖) ^ (m * M) := by dsimp [A_c]; ring
  -- Differentiate `t ↦ ∫ F(x) T(slice x (I * ε * t))` at `t = 0`
  let deg : ℕ := 4 * (m + 1) + 1
  let K : ℕ := deg + m * M
  let S_F : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) F
  let bound_t : SpacetimeN (m + 1) → ℝ := fun x ↦
    ((ε * A_c) * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hbt_int : Integrable bound_t (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  let δt : ℝ := ρ / ε
  have hδt_pos : 0 < δt := div_pos hρ_pos hε
  have h1 : HasDerivAt (fun t : ℝ ↦ tubePairing m T (η + t • v) ε F)
      (∫ x : SpacetimeN (m + 1), F x * (Complex.I * (ε : ℂ) * deriv (fun z : ℂ ↦ T (slice x z)) 0)) 0 := by
    have heq_t : (fun t : ℝ ↦ tubePairing m T (η + t • v) ε F) =
        fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (Complex.I * ((ε * t : ℝ) : ℂ))) := by
      funext t; unfold tubePairing
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; congr 1; congr 1; funext j μ; dsimp [minkowskiTubeDiff, slice]; push_cast; ring
    rw [heq_t]
    have h0_zero : Complex.I * ((ε * (0 : ℝ) : ℝ) : ℂ) = 0 := by simp
    suffices h : HasDerivAt (fun t : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (Complex.I * ((ε * t : ℝ) : ℂ))))
        (∫ x : SpacetimeN (m + 1), F x * (Complex.I * (ε : ℂ) *
          deriv (fun z : ℂ ↦ T (slice x z)) (Complex.I * ((ε * (0 : ℝ) : ℝ) : ℂ)))) 0 by
      rwa [h0_zero] at h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ F x * T (slice x (Complex.I * ((ε * t : ℝ) : ℂ))))
      (F' := fun t x ↦ F x * (Complex.I * (ε : ℂ) *
        deriv (fun z : ℂ ↦ T (slice x z)) (Complex.I * ((ε * t : ℝ) : ℂ))))
      (bound := bound_t) (Metric.ball_mem_nhds (0 : ℝ) hδt_pos) ?_ ?_ ?_ ?_ hbt_int ?_).2
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδt_pos) fun t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have him : |(Complex.I * ((ε * t : ℝ) : ℂ)).im| ≤ 2 * ρ := by
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add, abs_mul, abs_of_pos hε]
        have hlt : ε * |t| < ε * δt := mul_lt_mul_of_pos_left ht hε
        have hmul : ε * δt = ρ := mul_div_cancel₀ ρ hε.ne'
        linarith
      have hcont_t : Continuous (fun x : SpacetimeN (m + 1) ↦
          F x * T (slice x (Complex.I * ((ε * t : ℝ) : ℂ)))) := by
        have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦
            slice x (Complex.I * ((ε * t : ℝ) : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          dsimp [slice]; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp (fun x ↦ hmem_slice x _ him))
      exact hcont_t.aestronglyMeasurable
    · have h0 : (fun x : SpacetimeN (m + 1) ↦ F x * T (slice x (Complex.I * ((ε * (0 : ℝ) : ℝ) : ℂ)))) =
          fun x ↦ F x * T (minkowskiTubeDiff m η ε x) := by
        funext x; congr 2; ext j μ; simp [slice, minkowskiTubeDiff]
      rw [h0]
      exact integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε F
    · refine aestronglyMeasurable_deriv_slice
        (f := fun t x ↦ F x * T (slice x (Complex.I * ((ε * t : ℝ) : ℂ))))
        (f' := fun x ↦ F x * (Complex.I * (ε : ℂ) *
          deriv (fun z : ℂ ↦ T (slice x z)) (Complex.I * ((ε * (0 : ℝ) : ℝ) : ℂ))))
        (t₀ := 0) (δ := δt) hδt_pos (fun t ht ↦ ?_) (fun x ↦ ?_)
      · rw [sub_zero] at ht
        have him : |(Complex.I * ((ε * t : ℝ) : ℂ)).im| ≤ 2 * ρ := by
          simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
            Complex.ofReal_re, one_mul, zero_add, abs_mul, abs_of_pos hε]
          have hlt : ε * |t| < ε * δt := mul_lt_mul_of_pos_left ht hε
          have hmul : ε * δt = ρ := mul_div_cancel₀ ρ hε.ne'
          linarith
        have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦
            slice x (Complex.I * ((ε * t : ℝ) : ℂ))) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          dsimp [slice]; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp (fun x ↦ hmem_slice x _ him))
      · have hd1 := hd_slice x (Complex.I * ((ε * (0 : ℝ) : ℝ) : ℂ)) (by simp [hρ_pos.le])
        have hd_map : HasDerivAt (fun u : ℝ ↦ Complex.I * ((ε * u : ℝ) : ℂ))
            (Complex.I * (ε : ℂ)) 0 := by
          have h : HasDerivAt (fun u : ℝ ↦ ε * u) (ε * 1) 0 := (hasDerivAt_id' (0 : ℝ)).const_mul ε
          have h' := (Complex.ofRealCLM.hasDerivAt (x := ε * (0 : ℝ))).scomp (0 : ℝ) h
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one] at h'
          exact h'.const_mul Complex.I
        have hcomp := hd1.scomp (0 : ℝ) hd_map
        rw [← hd1.deriv, smul_eq_mul] at hcomp
        exact hcomp.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hwn : ‖Complex.I * ((ε * t : ℝ) : ℂ)‖ ≤ ρ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos hε]
        have hlt : ε * |t| < ε * δt := mul_lt_mul_of_pos_left ht hε
        have hmul : ε * δt = ρ := mul_div_cancel₀ ρ hε.ne'
        linarith
      have hc := hcauchy_dir x _ hwn
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hSF := norm_schwartz_mul_one_add_pow_le K F x
      have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
          have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
              (1 + ‖x‖) ^ K * ‖F x‖ := by
            dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hSF
        rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1x deg)]
        linarith
      have hAc_nn : 0 ≤ A_c := by dsimp [A_c, R_c]; positivity
      dsimp [bound_t]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε]
      calc ‖F x‖ * (ε * ‖deriv (fun z : ℂ ↦ T (slice x z)) (Complex.I * ((ε * t : ℝ) : ℂ))‖)
          ≤ ‖F x‖ * (ε * (A_c * (1 + ‖x‖) ^ (m * M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hε.le) (norm_nonneg _)
        _ = (ε * A_c) * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
        _ ≤ (ε * A_c) * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) :=
            mul_le_mul_of_nonneg_left hF_le (mul_nonneg hε.le hAc_nn)
        _ = ((ε * A_c) * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun x t ht ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have him : |(Complex.I * ((ε * t : ℝ) : ℂ)).im| ≤ 2 * ρ := by
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add, abs_mul, abs_of_pos hε]
        have hlt : ε * |t| < ε * δt := mul_lt_mul_of_pos_left ht hε
        have hmul : ε * δt = ρ := mul_div_cancel₀ ρ hε.ne'
        linarith
      have hd1 := hd_slice x _ him
      have hd_map : HasDerivAt (fun u : ℝ ↦ Complex.I * ((ε * u : ℝ) : ℂ))
          (Complex.I * (ε : ℂ)) t := by
        have h : HasDerivAt (fun u : ℝ ↦ ε * u) (ε * 1) t := (hasDerivAt_id' t).const_mul ε
        have h' := (Complex.ofRealCLM.hasDerivAt (x := ε * t)).scomp t h
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one] at h'
        exact h'.const_mul Complex.I
      have hcomp := hd1.scomp t hd_map
      rw [← hd1.deriv, smul_eq_mul] at hcomp
      exact hcomp.const_mul (F x)
  -- Differentiate `s ↦ ∫ F(x) T(slice x s)` at `s = 0` in TWO ways (direct vs shift `y = x + s • rampShiftVec m v`)
  let bound_s : SpacetimeN (m + 1) → ℝ := fun x ↦ (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ))
  have hbs_int : Integrable bound_s (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  have h2A : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (s : ℂ)))
      (∫ x : SpacetimeN (m + 1), F x * deriv (fun z : ℂ ↦ T (slice x z)) 0) 0 := by
    suffices h : HasDerivAt (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (s : ℂ)))
        (∫ x : SpacetimeN (m + 1), F x * deriv (fun z : ℂ ↦ T (slice x z)) ((0 : ℝ) : ℂ)) 0 by
      simpa only [Complex.ofReal_zero] using h
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℝ) x ↦ F x * T (slice x (s : ℂ)))
      (F' := fun (s : ℝ) x ↦ F x * deriv (fun z : ℂ ↦ T (slice x z)) (s : ℂ))
      (bound := bound_s) (Metric.ball_mem_nhds (0 : ℝ) hρ_pos) ?_ ?_ ?_ ?_ hbs_int ?_).2
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (s : ℂ)) := by
        refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
        dsimp [slice]; fun_prop
      exact (F.continuous.mul (hT_cont.comp_continuous hcomp
        (fun x ↦ hmem_slice x (s : ℂ) (by simp [hρ_pos.le])))).aestronglyMeasurable
    · have h0 : (fun x : SpacetimeN (m + 1) ↦ F x * T (slice x ((0 : ℝ) : ℂ))) =
          fun x ↦ F x * T (minkowskiTubeDiff m η ε x) := by
        funext x; congr 2; ext j μ; simp [slice, minkowskiTubeDiff]
      rw [h0]
      exact integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε F
    · refine aestronglyMeasurable_deriv_slice
        (f := fun s x ↦ F x * T (slice x (s : ℂ)))
        (f' := fun x ↦ F x * deriv (fun z : ℂ ↦ T (slice x z)) ((0 : ℝ) : ℂ))
        (t₀ := 0) (δ := hρ_pos |> fun _ ↦ ρ) hρ_pos (fun s _ ↦ ?_) (fun x ↦ ?_)
      · have hcomp : Continuous (fun x : SpacetimeN (m + 1) ↦ slice x (s : ℂ)) := by
          refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
          dsimp [slice]; fun_prop
        exact F.continuous.mul (hT_cont.comp_continuous hcomp
          (fun x ↦ hmem_slice x (s : ℂ) (by simp [hρ_pos.le])))
      · have hd1 := hd_slice x ((0 : ℝ) : ℂ) (by simp [hρ_pos.le])
        have hcomp := hd1.scomp (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
        simp only [← hd1.deriv, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
        exact hcomp.const_mul (F x)
    · refine Filter.Eventually.of_forall fun x s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      have hc := hcauchy_dir x (s : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.le)
      have h1x : 0 < 1 + ‖x‖ := by positivity
      have hSF := norm_schwartz_mul_one_add_pow_le K F x
      have hF_le : ‖F x‖ * (1 + ‖x‖) ^ (m * M) ≤ S_F * (1 + ‖x‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) ≤ S_F := by
          have heq : (1 + ‖x‖) ^ deg * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) =
              (1 + ‖x‖) ^ K * ‖F x‖ := by
            dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hSF
        rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1x deg)]
        linarith
      have hAc_nn : 0 ≤ A_c := by dsimp [A_c, R_c]; positivity
      dsimp [bound_s]
      rw [norm_mul]
      calc ‖F x‖ * ‖deriv (fun z : ℂ ↦ T (slice x z)) (s : ℂ)‖
          ≤ ‖F x‖ * (A_c * (1 + ‖x‖) ^ (m * M)) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
        _ = A_c * (‖F x‖ * (1 + ‖x‖) ^ (m * M)) := by ring
        _ ≤ A_c * (S_F * (1 + ‖x‖) ^ (-(deg : ℝ))) := mul_le_mul_of_nonneg_left hF_le hAc_nn
        _ = (A_c * S_F) * (1 + ‖x‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun x s _ ↦ ?_
      have hd1 := hd_slice x (s : ℂ) (by simp [hρ_pos.le])
      have hcomp := hd1.scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
      simp only [← hd1.deriv, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at hcomp
      exact hcomp.const_mul (F x)
  have hchg : (fun s : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (slice x (s : ℂ))) =
      fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1),
        F (y - s • rampShiftVec m v) * T (minkowskiTubeDiff m η ε y) := by
    funext s
    have hmp := measurePreserving_add_right (volume : Measure (SpacetimeN (m + 1)))
      (s • rampShiftVec m v)
    have hcomp := MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (s • rampShiftVec m v)) hmp
      (fun y : SpacetimeN (m + 1) ↦
        F (y - s • rampShiftVec m v) * T (minkowskiTubeDiff m η ε y))
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change F x * T (slice x (s : ℂ)) =
      F ((x + s • rampShiftVec m v) - s • rampShiftVec m v) *
        T (minkowskiTubeDiff m η ε (x + s • rampShiftVec m v))
    rw [add_sub_cancel_right]
    congr 1; congr 1; ext j μ; dsimp [slice, minkowskiTubeDiff, rampShiftVec]; push_cast; ring
  let vv : SpacetimeN (m + 1) := rampShiftVec m v
  let DF : SchwartzMap (SpacetimeN (m + 1)) ℂ := rampDerivCLM m v F
  let S_DF : ℝ := (2 : ℝ) ^ K * (Finset.Iic ((K, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) DF
  let C_T : ℝ := C * (2 + ε * ‖η‖) ^ (m * M) *
      (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))
  let R_v : ℝ := 1 + ‖vv‖
  let bound_y : SpacetimeN (m + 1) → ℝ := fun y ↦
    (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))
  have hby_int : Integrable bound_y (volume : Measure (SpacetimeN (m + 1))) :=
    (integrable_one_add_norm_spacetimeN (m + 1)).const_mul _
  have h2B : HasDerivAt (fun s : ℝ ↦ ∫ y : SpacetimeN (m + 1),
      F (y - s • vv) * T (minkowskiTubeDiff m η ε y))
      (∫ y : SpacetimeN (m + 1), -(DF y) * T (minkowskiTubeDiff m η ε y)) 0 := by
    have hq'0 : (fun y : SpacetimeN (m + 1) ↦ -(DF y) * T (minkowskiTubeDiff m η ε y)) =
        (fun y : SpacetimeN (m + 1) ↦ -(DF (y - (0 : ℝ) • vv)) * T (minkowskiTubeDiff m η ε y)) := by
      funext y; simp
    rw [hq'0]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y ↦ F (y - s • vv) * T (minkowskiTubeDiff m η ε y))
      (F' := fun s y ↦ -(DF (y - s • vv)) * T (minkowskiTubeDiff m η ε y))
      (bound := bound_y) (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ hby_int ?_).2
    · refine Filter.Eventually.of_forall fun s ↦ ?_
      exact ((F.continuous.comp (continuous_id.sub continuous_const)).mul
        (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε)
          (fun y j ↦ imVec4_minkowskiTubeDiff hη hε y j))).aestronglyMeasurable
    · simpa using integrable_tubePairing hT_cont ⟨C, M, p, hC, hB⟩ hη hε F
    · exact ((DF.continuous.comp (continuous_id.sub continuous_const)).neg.mul
        (hT_cont.comp_continuous (continuous_minkowskiTubeDiff m η ε)
          (fun y j ↦ imVec4_minkowskiTubeDiff hη hε y j))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y s hs_mem ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs_mem
      have hmem : minkowskiTubeDiff m η ε y ∈ ForwardTubeSet m :=
        fun j ↦ imVec4_minkowskiTubeDiff hη hε y j
      have hT_le : ‖T (minkowskiTubeDiff m η ε y)‖ ≤ C_T * (1 + ‖y‖) ^ (m * M) := by
        have h0 := hB _ hmem
        have hgap_eq : ∀ j : Fin m, coneGap4D (imVec4 (minkowskiTubeDiff m η ε y j)) =
            ε * coneGap4D η := fun j ↦ by
          have him : imVec4 (minkowskiTubeDiff m η ε y j) = ε • η := by
            ext μ; simp [imVec4, minkowskiTubeDiff]
          rw [him, coneGap4D_smul hε.le]
        have hprod_gap : (∏ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε y j))) ^ (-(p : ℤ))) =
            (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by
          have h1 : ∀ j : Fin m, (coneGap4D (imVec4 (minkowskiTubeDiff m η ε y j))) ^ (-(p : ℤ)) =
              (coneGap4D η) ^ (-(p : ℤ)) * ε ^ (-(p : ℤ)) := fun j ↦ by
            rw [hgap_eq j, mul_comm, mul_zpow]
          simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [mul_pow, ← zpow_natCast ((coneGap4D η) ^ _), ← zpow_natCast (ε ^ _),
            ← zpow_mul, ← zpow_mul]
          congr 1 <;> congr 1 <;> ring
        have hslot : ∀ j : Fin m, 1 + ‖minkowskiTubeDiff m η ε y j‖ ≤
            (2 + ε * ‖η‖) * (1 + ‖y‖) := fun j ↦ by
          have h := norm_minkowskiTubeDiff_slot_le η hε.le y j
          have hprod : 0 ≤ ε * ‖η‖ * ‖y‖ := by positivity
          nlinarith [norm_nonneg y, norm_nonneg η]
        have hprod_norm : (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε y j‖) ^ M) ≤
            (2 + ε * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
          calc (∏ j : Fin m, (1 + ‖minkowskiTubeDiff m η ε y j‖) ^ M)
              ≤ ∏ _j : Fin m, ((2 + ε * ‖η‖) * (1 + ‖y‖)) ^ M :=
                finset_prod_le_prod_nonneg (fun _ _ ↦ by positivity) fun j _ ↦
                  pow_le_pow_left₀ (by positivity) (hslot j) M
            _ = (2 + ε * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm M m, mul_pow]
        have hpg_nn : 0 ≤ (coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ)) := by positivity
        rw [hprod_gap] at h0
        calc ‖T (minkowskiTubeDiff m η ε y)‖
            ≤ C * ((2 + ε * ‖η‖) ^ (m * M) * (1 + ‖y‖) ^ (m * M)) *
                ((coneGap4D η) ^ (-(m * p : ℤ)) * ε ^ (-(m * p : ℤ))) :=
              h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_norm hC) hpg_nn)
          _ = C_T * (1 + ‖y‖) ^ (m * M) := by dsimp [C_T]; ring
      have hnorm_shift : 1 + ‖y‖ ≤ R_v * (1 + ‖y - s • vv‖) := by
        have htri : ‖y‖ ≤ ‖y - s • vv‖ + ‖s • vv‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - s • vv) (s • vv)
        have hs_le : ‖s • vv‖ ≤ ‖vv‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) hs_mem.le
        dsimp [R_v]; nlinarith [norm_nonneg (y - s • vv), norm_nonneg vv]
      have hDF_bound : (1 + ‖y‖) ^ K * ‖DF (y - s • vv)‖ ≤ R_v ^ K * S_DF := by
        have h1 := norm_schwartz_mul_one_add_pow_le K DF (y - s • vv)
        have hpow : (1 + ‖y‖) ^ K ≤ R_v ^ K * (1 + ‖y - s • vv‖) ^ K := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hnorm_shift K
        calc (1 + ‖y‖) ^ K * ‖DF (y - s • vv)‖
            ≤ (R_v ^ K * (1 + ‖y - s • vv‖) ^ K) * ‖DF (y - s • vv)‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = R_v ^ K * ((1 + ‖y - s • vv‖) ^ K * ‖DF (y - s • vv)‖) := by ring
          _ ≤ R_v ^ K * S_DF := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h1y : 0 < 1 + ‖y‖ := by positivity
      have hDF_le : ‖DF (y - s • vv)‖ * (1 + ‖y‖) ^ (m * M) ≤
          (R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by
        have hmul : (1 + ‖y‖) ^ deg * (‖DF (y - s • vv)‖ * (1 + ‖y‖) ^ (m * M)) ≤
            R_v ^ K * S_DF := by
          have heq : (1 + ‖y‖) ^ deg * (‖DF (y - s • vv)‖ * (1 + ‖y‖) ^ (m * M)) =
              (1 + ‖y‖) ^ K * ‖DF (y - s • vv)‖ := by dsimp [K]; rw [pow_add]; ring
          rw [heq]; exact hDF_bound
        rw [Real.rpow_neg h1y.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos h1y deg)]
        linarith
      have hCT_nn : 0 ≤ C_T := by dsimp [C_T]; positivity
      dsimp [bound_y]
      rw [norm_mul, norm_neg]
      calc ‖DF (y - s • vv)‖ * ‖T (minkowskiTubeDiff m η ε y)‖
          ≤ ‖DF (y - s • vv)‖ * (C_T * (1 + ‖y‖) ^ (m * M)) :=
            mul_le_mul_of_nonneg_left hT_le (norm_nonneg _)
        _ = C_T * (‖DF (y - s • vv)‖ * (1 + ‖y‖) ^ (m * M)) := by ring
        _ ≤ C_T * ((R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ))) :=
            mul_le_mul_of_nonneg_left hDF_le hCT_nn
        _ = (C_T * R_v ^ K * S_DF) * (1 + ‖y‖) ^ (-(deg : ℝ)) := by ring
    · refine Filter.Eventually.of_forall fun y s _ ↦ ?_
      have hd_sub : HasDerivAt (fun u : ℝ ↦ y - u • vv) (-vv) s := by
        simpa using ((hasDerivAt_id s).smul_const vv).const_sub y
      have hd_F : HasDerivAt (fun u : ℝ ↦ F (y - u • vv)) (-(DF (y - s • vv))) s := by
        have hcomp := (F.differentiableAt (x := y - s • vv)).hasFDerivAt.comp_hasDerivAt s hd_sub
        have hval : (fderiv ℝ (⇑F) (y - s • vv)) (-vv) = -(DF (y - s • vv)) := by
          simp [DF, rampDerivCLM_apply, vv]
        rw [hval] at hcomp
        exact hcomp
      exact hd_F.mul_const (T (minkowskiTubeDiff m η ε y))
  rw [hchg] at h2A
  have hAB := h2A.unique h2B
  have hpull : (∫ x : SpacetimeN (m + 1),
        F x * (Complex.I * (ε : ℂ) * deriv (fun z : ℂ ↦ T (slice x z)) 0)) =
      (Complex.I * (ε : ℂ)) * ∫ x : SpacetimeN (m + 1),
        F x * deriv (fun z : ℂ ↦ T (slice x z)) 0 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hneg : (∫ y : SpacetimeN (m + 1), -(DF y) * T (minkowskiTubeDiff m η ε y)) =
      -tubePairing m T η ε DF := by
    unfold tubePairing
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  rw [hpull, hAB, hneg] at h1
  simpa [DF, mul_neg, neg_mul] using h1

/-- **WB3 (ITERATED `K`-STEP INTEGRATION-BY-PARTS TAYLOR FORMULA FOR `tubePairing`):**
    For all `0 < ε ≤ 1`, `K : ℕ`, and `F : 𝓢((ℝ^4)^{m+1}, ℂ)`,
    `tubePairing m T η ε F` equals its `K`-term polynomial in `(1 - ε)` at `ε = 1` plus the
    `(s - ε)^K` integral remainder on `[ε, 1]` against `(rampDerivCLM m η)^(K + 1) F`. -/
theorem tubePairing_taylor_eq {m : ℕ} {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    {η : Spacetime4} (hη : η ∈ ForwardCone4D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (K : ℕ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    tubePairing m T η ε F =
      (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
          tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
      (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
        ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
          tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F) := by
  have hcont_pair : ∀ (G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      ContinuousOn (fun s : ℝ ↦ tubePairing m T η s G) (Set.uIcc ε 1) := by
    intro G s hs
    have hs_pos : 0 < s := by
      rw [Set.uIcc_of_le hε1] at hs
      linarith [hs.1]
    exact (hasDerivAt_tubePairing hT_holo hT_poly hη hs_pos G).continuousAt.continuousWithinAt
  induction K with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, pow_one]
    change tubePairing m T η ε F =
      tubePairing m T η 1 F + Complex.I * ∫ s in ε..1, tubePairing m T η s (rampDerivCLM m η F)
    have hderiv : ∀ s ∈ Set.uIcc ε 1,
        HasDerivAt (fun t : ℝ ↦ tubePairing m T η t F)
          (-Complex.I * tubePairing m T η s (rampDerivCLM m η F)) s := by
      intro s hs
      rw [Set.uIcc_of_le hε1] at hs
      exact hasDerivAt_tubePairing hT_holo hT_poly hη (lt_of_lt_of_le hε0 hs.1) F
    have hint : IntervalIntegrable (fun s : ℝ ↦
        -Complex.I * tubePairing m T η s (rampDerivCLM m η F)) volume ε 1 :=
      (continuousOn_const.mul (hcont_pair (rampDerivCLM m η F))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at hftc
    calc tubePairing m T η ε F
        = tubePairing m T η 1 F - (tubePairing m T η 1 F - tubePairing m T η ε F) := by ring
      _ = tubePairing m T η 1 F - (-Complex.I * ∫ s in ε..1,
            tubePairing m T η s (rampDerivCLM m η F)) := by rw [← hftc]
      _ = tubePairing m T η 1 F + Complex.I * ∫ s in ε..1,
            tubePairing m T η s (rampDerivCLM m η F) := by ring
  | succ K ih =>
    let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := ((rampDerivCLM m η) ^ (K + 1)) F
    have hG_next : ((rampDerivCLM m η) ^ (K + 2)) F = rampDerivCLM m η G := by
      dsimp [G]
      rw [pow_succ']
      rfl
    let φ : ℝ → ℂ := fun s ↦ ((s - ε : ℝ) : ℂ) ^ (K + 1) * tubePairing m T η s G
    have hφ_deriv : ∀ s ∈ Set.uIcc ε 1,
        HasDerivAt φ
          ((((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K) * tubePairing m T η s G +
            ((s - ε : ℝ) : ℂ) ^ (K + 1) * (-Complex.I * tubePairing m T η s (rampDerivCLM m η G))) s := by
      intro s hs
      rw [Set.uIcc_of_le hε1] at hs
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ (K + 1))
          (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K) s := by
        have hreal : HasDerivAt (fun t : ℝ ↦ (t - ε) ^ (K + 1))
            (((K + 1 : ℕ) : ℝ) * (s - ε) ^ K) s := by
          have hp := ((hasDerivAt_id s).sub_const ε).pow (K + 1)
          rw [mul_one] at hp
          exact hp
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
        have hfun : (⇑Complex.ofRealCLM ∘ fun t : ℝ ↦ (t - ε) ^ (K + 1)) =
            fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ (K + 1) := by
          funext t; simp [Complex.ofReal_pow]
        have hder : Complex.ofRealCLM (((K + 1 : ℕ) : ℝ) * (s - ε) ^ K) =
            ((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K := by
          simp [Complex.ofReal_pow]
        rw [hfun, hder] at hc
        exact hc
      have h2 := hasDerivAt_tubePairing hT_holo hT_poly hη (lt_of_lt_of_le hε0 hs.1) G
      exact h1.mul h2
    have hint1 : IntervalIntegrable (fun s : ℝ ↦
        (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K) * tubePairing m T η s G) volume ε 1 := by
      have hc : ContinuousOn (fun s : ℝ ↦ (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K))
          (Set.uIcc ε 1) := by fun_prop
      exact (hc.mul (hcont_pair G)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s : ℝ ↦
        ((s - ε : ℝ) : ℂ) ^ (K + 1) * (-Complex.I * tubePairing m T η s (rampDerivCLM m η G)))
        volume ε 1 := by
      have hc : ContinuousOn (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ (K + 1)) (Set.uIcc ε 1) := by fun_prop
      exact (hc.mul (continuousOn_const.mul (hcont_pair (rampDerivCLM m η G)))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hφ_ε : φ ε = 0 := by simp [φ]
    rw [hφ_ε, sub_zero] at hftc
    have hpull1 : (∫ s in ε..1,
          (((K + 1 : ℕ) : ℂ) * ((s - ε : ℝ) : ℂ) ^ K) * tubePairing m T η s G) =
        ((K + 1 : ℕ) : ℂ) * ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    have hpull2 : (∫ s in ε..1,
          ((s - ε : ℝ) : ℂ) ^ (K + 1) * (-Complex.I * tubePairing m T η s (rampDerivCLM m η G))) =
        (-Complex.I) * ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) *
          tubePairing m T η s (rampDerivCLM m η G) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull1, hpull2] at hftc
    have hK1_ne : ((K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    have hfac_ne : (Nat.factorial K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
    have hfac_succ : (Nat.factorial (K + 1) : ℂ) = ((K + 1 : ℕ) : ℂ) * (Nat.factorial K : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hrem : (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) =
        (Complex.I ^ (K + 1) / (Nat.factorial (K + 1) : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ (K + 1) *
            tubePairing m T η 1 G +
          (Complex.I ^ (K + 2) / (Nat.factorial (K + 1) : ℂ)) *
            ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) *
              tubePairing m T η s (rampDerivCLM m η G) := by
      have hsolve : (∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) =
          (φ 1 + Complex.I * ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ (K + 1) *
            tubePairing m T η s (rampDerivCLM m η G)) / ((K + 1 : ℕ) : ℂ) := by
        rw [eq_div_iff hK1_ne]
        linear_combination hftc
      rw [hsolve, hfac_succ]
      dsimp [φ]
      rw [pow_succ (Complex.I) (K + 1)]
      field_simp [hK1_ne, hfac_ne]
    rw [ih, hG_next]
    conv_rhs => rw [Finset.sum_range_succ]
    dsimp [G] at hrem ⊢
    linear_combination hrem

/-- **WB4a (EXPLICIT BOUNDARY DISTRIBUTION FORMULA):**
    Under `DifferentiableOn ℂ T (ForwardTubeSet m)` and `HasTubePolyBound m T`, constructs the
    genuine global Minkowski `TemperedDistribution (SpacetimeN (m + 1)) ℂ` via the `(m * p)`-step
    Taylor-integral formula along `η ∈ ForwardCone4D`. -/
def tubeBoundaryWightman {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D) :
    TemperedDistribution (SpacetimeN (m + 1)) ℂ := by
  let C : ℝ := Classical.choose hT_poly
  let M : ℕ := Classical.choose (Classical.choose_spec hT_poly)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hT_poly))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT_poly))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := m * p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hIdeg_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
  -- Helper: integrability of `s ↦ s^K * tubePairing m T η s G` on `Ioc 0 1`
  have hint_rem : ∀ G : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      IntegrableOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)
        (Set.Ioc (0 : ℝ) 1) volume := by
    intro G
    let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
        (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
    have hcont_on : ContinuousOn (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)
        (Set.Ioc (0 : ℝ) 1) := by
      intro s hs
      have hc1 : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ K) s := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦ tubePairing m T η t G) s :=
        (hasDerivAt_tubePairing hT_holo hT_poly hη hs.1 G).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hdom : IntegrableOn (fun _ : ℝ ↦ C_η * S_G) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
    have hpb := norm_tubePairing_le hC hB hη hs.1 (hs.2.trans (by norm_num)) G
    dsimp only at hpb
    have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 :=
      pow_mul_zpow_neg_mul_eq_one hs.1.ne' m p
    calc s ^ K * ‖tubePairing m T η s G‖
        ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * S_G) :=
          mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
      _ = C_η * (s ^ K * s ^ (-(m * p : ℤ))) * S_G := by ring
      _ = C_η * S_G := by rw [hcancel, mul_one]
  -- Define the underlying linear map
  let linFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℂ := fun F ↦
    (∑ r ∈ Finset.range (K + 1),
      (Complex.I ^ r / (Nat.factorial r : ℂ)) *
        tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
    (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
      ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
        tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)
  have hpair_add : ∀ (s : ℝ) (hs : 0 < s) (F G : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      tubePairing m T η s (F + G) = tubePairing m T η s F + tubePairing m T η s G := by
    intro s hs F G
    unfold tubePairing
    rw [← integral_add (integrable_tubePairing hT_holo.continuousOn hT_poly hη hs F)
      (integrable_tubePairing hT_holo.continuousOn hT_poly hη hs G)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [add_mul]
  have hpair_smul : ∀ (s : ℝ) (c : ℂ) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ),
      tubePairing m T η s (c • F) = c * tubePairing m T η s F := by
    intro s c F
    unfold tubePairing
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_assoc]
  let L : SchwartzMap (SpacetimeN (m + 1)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := linFun
      map_add' := fun F G ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) (F + G))) =
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
            (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) G)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_add, hpair_add 1 one_pos, mul_add]
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) (F + G))) =
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)) +
            (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) G)) := by
          rw [← integral_add (hint_rem _) (hint_rem _)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [map_add, hpair_add s hs.1, mul_add]
        rw [hsum, hint]
        ring
      map_smul' := fun c F ↦ by
        dsimp [linFun]
        have hsum : (∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) (c • F))) =
            c * ∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, hpair_smul]; ring
        have hint : (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) (c • F))) =
            c * ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          rw [map_smul, hpair_smul]; ring
        rw [hsum, hint]
        ring }
  -- Prove continuity of `L` via `continuous_of_continuousAt_zero` against finite Schwartz seminorms
  let q_sup : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  have hq_cont : Continuous q_sup :=
    continuous_finset_sup_seminorm (Finset.Iic ((N_sem, 0) : ℕ × ℕ))
  let domFun : SchwartzMap (SpacetimeN (m + 1)) ℂ → ℝ := fun F ↦
    C_η * ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m η) ^ r) F)
  have hdom_cont : Continuous domFun := by
    refine continuous_const.mul (continuous_finsetSum _ fun r _ ↦ ?_)
    exact hq_cont.comp ((rampDerivCLM m η) ^ r).continuous
  have hdom_zero : domFun 0 = 0 := by
    simp [domFun]
  have hnorm_le : ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ, ‖L F‖ ≤ domFun F := by
    intro F
    change ‖linFun F‖ ≤ domFun F
    dsimp [linFun, domFun]
    have h1 : ‖∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)‖ ≤
        ∑ r ∈ Finset.range (K + 1), C_η * q_sup (((rampDerivCLM m η) ^ r) F) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))]
        exact Nat.one_le_cast.mpr (Nat.factorial_pos r)
      have hpb := norm_tubePairing_le hC hB hη one_pos (by norm_num) (((rampDerivCLM m η) ^ r) F)
      dsimp only at hpb
      rw [one_zpow, mul_one] at hpb
      calc (1 / (Nat.factorial r : ℝ)) * ‖tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)‖
          ≤ 1 * (C_η * q_sup (((rampDerivCLM m η) ^ r) F)) :=
            mul_le_mul hfac1 hpb (norm_nonneg _) zero_le_one
        _ = C_η * q_sup (((rampDerivCLM m η) ^ r) F) := one_mul _
    have h2 : ‖(Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
            tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖ ≤
        C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K))]
        exact Nat.one_le_cast.mpr (Nat.factorial_pos K)
      have hint_le : ‖∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
            tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖ ≤
          C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_c : IntegrableOn (fun _ : ℝ ↦ C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F))
            (Set.Ioc (0 : ℝ) 1) volume := integrableOn_const (by simp)
        calc ∫ s in Set.Ioc (0 : ℝ) 1, ‖((s : ℝ) : ℂ) ^ K *
              tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
            ≤ ∫ _s in Set.Ioc (0 : ℝ) 1, C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                hdom_c ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_))
              dsimp only
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
              have hpb := norm_tubePairing_le hC hB hη hs.1 (hs.2.trans (by norm_num))
                (((rampDerivCLM m η) ^ (K + 1)) F)
              dsimp only at hpb
              have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 :=
                pow_mul_zpow_neg_mul_eq_one hs.1.ne' m p
              calc s ^ K * ‖tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
                  ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * q_sup (((rampDerivCLM m η) ^ (K + 1)) F)) :=
                    mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
                _ = C_η * (s ^ K * s ^ (-(m * p : ℤ))) * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by ring
                _ = C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by rw [hcancel, mul_one]
          _ = C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
      calc (1 / (Nat.factorial K : ℝ)) * ‖∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
            tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
          ≤ 1 * (C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F)) :=
            mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
        _ = C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) := one_mul _
    calc ‖(∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) *
                tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
            (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
              ∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K *
                tubePairing m T η s (((rampDerivCLM m η) ^ (K + 1)) F)‖
        ≤ (∑ r ∈ Finset.range (K + 1), C_η * q_sup (((rampDerivCLM m η) ^ r) F)) +
            C_η * q_sup (((rampDerivCLM m η) ^ (K + 1)) F) :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = C_η * ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m η) ^ r) F) := by
          conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    unfold ContinuousAt
    rw [map_zero]
    have hlim : Tendsto domFun (𝓝 0) (𝓝 0) := by
      have h := hdom_cont.tendsto 0
      rwa [hdom_zero] at h
    exact squeeze_zero_norm hnorm_le hlim
  exact ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (SpacetimeN (m + 1)) ℂ) ℂ ⟨L, hcont⟩

/-- **WB4b (BOUNDARY CONVERGENCE AS `ε → 0⁺`):**
    `tubePairing m T η ε F → tubeBoundaryWightman T hT_holo hT_poly η hη F` as `ε → 0⁺`. -/
theorem tendsto_tubePairing_boundary {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Filter.Tendsto (fun ε : ℝ ↦ tubePairing m T η ε F)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tubeBoundaryWightman T hT_holo hT_poly η hη F)) := by
  let C : ℝ := Classical.choose hT_poly
  let M : ℕ := Classical.choose (Classical.choose_spec hT_poly)
  let p : ℕ := Classical.choose (Classical.choose_spec (Classical.choose_spec hT_poly))
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hT_poly))
  have hC : 0 ≤ C := hSpec.1
  have hB := hSpec.2
  let K : ℕ := m * p
  let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := ((rampDerivCLM m η) ^ (K + 1)) F
  -- Rewrite `tubePairing m T η ε F` via `WB3` for `ε ∈ (0, 1]`
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      tubePairing m T η ε F =
        (∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) +
        (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Ioc ε 1)
              (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) s := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
        fun x hx ↦ ⟨hx.2, hx.1⟩
    refine Filter.eventually_of_mem hmem fun ε hε ↦ ?_
    rw [tubePairing_taylor_eq hT_holo hT_poly hη hε.1 hε.2.le K F]
    congr 2
    rw [intervalIntegral.integral_of_le hε.2.le]
    have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := fun s hs ↦ ⟨lt_trans hε.1 hs.1, hs.2⟩
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  -- Part A: finite sum converges as `ε → 0⁺`
  have hsum_tend : Filter.Tendsto (fun ε : ℝ ↦
      ∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
          tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ r ∈ Finset.range (K + 1),
        (Complex.I ^ r / (Nat.factorial r : ℂ)) *
          tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F))) := by
    have hc : Continuous (fun ε : ℝ ↦
        ∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T η 1 (((rampDerivCLM m η) ^ r) F)) := by
      refine continuous_finsetSum _ fun r _ ↦ ?_
      fun_prop
    have ht := hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [sub_zero, Complex.ofReal_one, one_pow, mul_one] using ht
  -- Part B: dominated convergence on `Ioc 0 1` for the remainder integral
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  let C_η : ℝ := C * (2 + 2 * ‖η‖) ^ (m * M) * (coneGap4D η) ^ (-(m * p : ℤ)) *
      (2 : ℝ) ^ N_sem * I_deg
  let S_G : ℝ := (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ) G
  have hgap_pos : 0 < coneGap4D η := coneGap4D_pos hη
  have hIdeg_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hCη_nn : 0 ≤ C_η := by dsimp [C_η]; positivity
  have hint_tend : Filter.Tendsto (fun ε : ℝ ↦
      ∫ s in Set.Ioc (0 : ℝ) 1,
        Set.indicator (Set.Ioc ε 1)
          (fun s ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) s)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ s in Set.Ioc (0 : ℝ) 1, ((s : ℝ) : ℂ) ^ K * tubePairing m T η s G)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ C_η * S_G)
      ?_ ?_ (integrableOn_const (by simp)) ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      have hcont_on : ContinuousOn (fun s : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G)
          (Set.Ioc ε 1) := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hε_pos hs.1
        have hc1 : ContinuousAt (fun t : ℝ ↦ ((t - ε : ℝ) : ℂ) ^ K) s := by fun_prop
        have hc2 : ContinuousAt (fun t : ℝ ↦ tubePairing m T η t G) s :=
          (hasDerivAt_tubePairing hT_holo hT_poly hη hs_pos G).continuousAt
        exact (hc1.mul hc2).continuousWithinAt
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      exact (hcont_on.aestronglyMeasurable measurableSet_Ioc).mono_measure
        (Measure.restrict_mono Set.inter_subset_left le_rfl)
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
      by_cases hse : s ∈ Set.Ioc ε 1
      · rw [Set.indicator_of_mem hse, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hs_sub_nn : 0 ≤ s - ε := by linarith [hse.1]
        have hs_sub_le : s - ε ≤ s := by linarith [hε_pos]
        rw [abs_of_nonneg hs_sub_nn]
        have hpb := norm_tubePairing_le hC hB hη hs.1 (hs.2.trans (by norm_num)) G
        dsimp only at hpb
        have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 :=
          pow_mul_zpow_neg_mul_eq_one hs.1.ne' m p
        calc (s - ε) ^ K * ‖tubePairing m T η s G‖
            ≤ s ^ K * ‖tubePairing m T η s G‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs_sub_nn hs_sub_le K) (norm_nonneg _)
          _ ≤ s ^ K * (C_η * s ^ (-(m * p : ℤ)) * S_G) :=
              mul_le_mul_of_nonneg_left hpb (pow_nonneg hs.1.le K)
          _ = C_η * (s ^ K * s ^ (-(m * p : ℤ))) * S_G := by ring
          _ = C_η * S_G := by rw [hcancel, mul_one]
      · rw [Set.indicator_of_notMem hse, norm_zero]
        exact mul_nonneg hCη_nn (apply_nonneg _ _)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_)
      have hev_s : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          Set.indicator (Set.Ioc ε 1)
            (fun t ↦ ((t - ε : ℝ) : ℂ) ^ K * tubePairing m T η t G) s =
            ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G := by
        refine Filter.eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hs.1)) fun ε hε ↦ ?_
        exact Set.indicator_of_mem (show s ∈ Set.Ioc ε 1 from ⟨hε, hs.2⟩) _
      refine Filter.Tendsto.congr' (hev_s.mono fun _ h ↦ h.symm) ?_
      have hc : Continuous (fun ε : ℝ ↦ ((s - ε : ℝ) : ℂ) ^ K * tubePairing m T η s G) := by
        fun_prop
      have ht := hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa only [sub_zero] using ht
  exact hsum_tend.add (hint_tend.const_mul _)

/-- **WB5a (CONE-DIRECTION INDEPENDENCE OF `tubeBoundaryWightman`):**
    For ANY two directions `η₀, η₁ ∈ ForwardCone4D`, `tubeBoundaryWightman` produces the EXACT
    SAME `TemperedDistribution (SpacetimeN (m + 1)) ℂ`. Consequently, `hTube_wightman_boundary`
    holds verbatim along EVERY `η ∈ ForwardCone4D`! -/
theorem tubeBoundaryWightman_indep_eta {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η₀ η₁ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D) (hη₁ : η₁ ∈ ForwardCone4D) :
    tubeBoundaryWightman T hT_holo hT_poly η₁ hη₁ =
      tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ := by
  ext F
  have hL := tendsto_tubePairing_boundary T hT_holo hT_poly η₁ hη₁ F
  have hR := tendsto_tubePairing_boundary T hT_holo hT_poly η₀ hη₀ F
  -- Show `tubePairing m T η₁ ε F - tubePairing m T η₀ ε F → 0` as `ε → 0⁺`
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  let v : Spacetime4 := η₁ - η₀
  let ηu : ℝ → Spacetime4 := fun u ↦ (1 - u) • η₀ + u • η₁
  let c₀ : ℝ := min (coneGap4D η₀) (coneGap4D η₁)
  have hc₀_pos : 0 < c₀ := lt_min (coneGap4D_pos hη₀) (coneGap4D_pos hη₁)
  let R₀ : ℝ := ‖η₀‖ + ‖η₁‖
  have hR₀_nn : 0 ≤ R₀ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  let K : ℕ := m * p
  let deg : ℕ := 4 * (m + 1) + 1
  let N_sem : ℕ := deg + m * M
  let I_deg : ℝ := ∫ x : SpacetimeN (m + 1), (1 + ‖x‖) ^ (-(deg : ℝ))
  have hIdeg_nn : 0 ≤ I_deg := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  let C_unif : ℝ := C * (2 + 2 * R₀) ^ (m * M) * c₀ ^ (-(m * p : ℤ)) * (2 : ℝ) ^ N_sem * I_deg
  have hCunif_nn : 0 ≤ C_unif := by dsimp [C_unif]; positivity
  -- Uniform bound on `tubePairing m T (ηu u) ε (rampDerivCLM m v F)` for `u ∈ [0, 1]`, `ε ∈ (0, 1]`
  let G : SchwartzMap (SpacetimeN (m + 1)) ℂ := rampDerivCLM m v F
  let q_sup : Seminorm ℂ (SchwartzMap (SpacetimeN (m + 1)) ℂ) :=
    (Finset.Iic ((N_sem, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN (m + 1)) ℂ)
  -- `rampDerivCLM m (ηu u)` is a convex combination of `rampDerivCLM m η₀` and `rampDerivCLM m η₁`!
  -- Bound `q_sup ((rampDerivCLM m (ηu u))^r G)` uniformly for `u ∈ [0, 1]` by continuity on compact `[0, 1]`.
  have hcont_iter : ∀ r : ℕ, Continuous (fun u : ℝ ↦ q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) := by
    intro r
    have hq_cont : Continuous q_sup :=
      continuous_finset_sup_seminorm _
    have hiter : ∀ (k : ℕ) (H : SchwartzMap (SpacetimeN (m + 1)) ℂ),
        Continuous (fun u : ℝ ↦ ((rampDerivCLM m (ηu u)) ^ k) H) := by
      intro k
      induction k with
      | zero => intro H; simpa using continuous_const
      | succ k ih =>
        intro H
        have hstep : ∀ u : ℝ, ((rampDerivCLM m (ηu u)) ^ (k + 1)) H =
            ((1 - u : ℝ) : ℂ) • rampDerivCLM m η₀ (((rampDerivCLM m (ηu u)) ^ k) H) +
            (u : ℂ) • rampDerivCLM m η₁ (((rampDerivCLM m (ηu u)) ^ k) H) := by
          intro u
          rw [pow_succ']
          ext x
          change fderiv ℝ (((rampDerivCLM m (ηu u)) ^ k) H) x (rampShiftVec m ((1 - u) • η₀ + u • η₁)) =
            ((1 - u : ℝ) : ℂ) * fderiv ℝ (((rampDerivCLM m (ηu u)) ^ k) H) x (rampShiftVec m η₀) +
            (u : ℂ) * fderiv ℝ (((rampDerivCLM m (ηu u)) ^ k) H) x (rampShiftVec m η₁)
          have hrvec : rampShiftVec m ((1 - u) • η₀ + u • η₁) =
              (1 - u) • rampShiftVec m η₀ + u • rampShiftVec m η₁ := by
            ext j μ; dsimp [rampShiftVec]; ring
          rw [hrvec, map_add, map_smul, map_smul]
          simp [Complex.real_smul]
        simp_rw [hstep]
        have h1 : Continuous (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ)) := by fun_prop
        have h2 : Continuous (fun u : ℝ ↦ (u : ℂ)) := by fun_prop
        exact (h1.smul ((rampDerivCLM m η₀).continuous.comp (ih H))).add
          (h2.smul ((rampDerivCLM m η₁).continuous.comp (ih H)))
    exact hq_cont.comp (hiter r G)
  have hcomp_Icc : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hM_exists : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u)) ^ r) G) ≤ M_G := by
    have hcont_sum : Continuous (fun u : ℝ ↦
        ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) :=
      continuous_finsetSum _ fun r _ ↦ hcont_iter r
    obtain ⟨u₀, _, hu₀⟩ := hcomp_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      hcont_sum.continuousOn
    refine ⟨max 0 (∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u₀)) ^ r) G)),
      le_max_left _ _, fun u hu ↦ (hu₀ hu).trans (le_max_right _ _)⟩
  obtain ⟨M_G, hMG_nn, hMG⟩ := hM_exists
  -- For any `ε ∈ (0, 1]` and `u ∈ [0, 1]`, `‖tubePairing m T (ηu u) ε G‖ ≤ C_unif * M_G`
  have hunif_G : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖tubePairing m T (ηu u) ε G‖ ≤ C_unif * M_G := by
    intro ε hε0 hε1 u hu
    have hηu_cone := coneGap4D_convex_ge_min hη₀ hη₁ hu.1 hu.2
    have hηu_mem : ηu u ∈ ForwardCone4D := hηu_cone.1
    have hηu_gap : c₀ ≤ coneGap4D (ηu u) := hηu_cone.2
    have hηu_norm : ‖ηu u‖ ≤ R₀ := by
      calc ‖(1 - u) • η₀ + u • η₁‖
          ≤ ‖(1 - u) • η₀‖ + ‖u • η₁‖ := norm_add_le _ _
        _ = (1 - u) * ‖η₀‖ + u * ‖η₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
        _ ≤ 1 * ‖η₀‖ + 1 * ‖η₁‖ := by nlinarith [norm_nonneg η₀, norm_nonneg η₁, hu.1, hu.2]
        _ = R₀ := by dsimp [R₀]; ring
    have hCη_le : C * (2 + 2 * ‖ηu u‖) ^ (m * M) * (coneGap4D (ηu u)) ^ (-(m * p : ℤ)) *
        (2 : ℝ) ^ N_sem * I_deg ≤ C_unif := by
      have h1 : (2 + 2 * ‖ηu u‖) ^ (m * M) ≤ (2 + 2 * R₀) ^ (m * M) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 : (coneGap4D (ηu u)) ^ (-(m * p : ℤ)) ≤ c₀ ^ (-(m * p : ℤ)) := by
        have hmp_c : (m * p : ℤ) = ((m * p : ℕ) : ℤ) := by push_cast; rfl
        rw [hmp_c, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hc₀_pos _) (pow_le_pow_left₀ hc₀_pos.le hηu_gap _)
      have hgap_pos : 0 < coneGap4D (ηu u) := coneGap4D_pos hηu_mem
      dsimp [C_unif]
      have hm1 : C * (2 + 2 * ‖ηu u‖) ^ (m * M) * (coneGap4D (ηu u)) ^ (-(m * p : ℤ)) ≤
          C * (2 + 2 * R₀) ^ (m * M) * c₀ ^ (-(m * p : ℤ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity)) hIdeg_nn
    rw [tubePairing_taylor_eq hT_holo ⟨C, M, p, hC, hB⟩ hηu_mem hε0 hε1 K G]
    have hsum_le : ‖∑ r ∈ Finset.range (K + 1),
          (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
            tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)‖ ≤
        ∑ r ∈ Finset.range (K + 1), C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_I, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hε1)]
      have hfac1 : (1 : ℝ) / (Nat.factorial r : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos r))]
        exact Nat.one_le_cast.mpr (Nat.factorial_pos r)
      have h1e : (1 - ε) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hε1) (by linarith)
      have hpb := norm_tubePairing_le hC hB hηu_mem one_pos (by norm_num) (((rampDerivCLM m (ηu u)) ^ r) G)
      dsimp only at hpb
      rw [one_zpow, mul_one] at hpb
      have hpb' : ‖tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)‖ ≤
          C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G) :=
        hpb.trans (mul_le_mul_of_nonneg_right hCη_le (apply_nonneg _ _))
      have hcoef : (1 / (Nat.factorial r : ℝ)) * (1 - ε) ^ r ≤ 1 :=
        (mul_le_mul hfac1 h1e (by positivity) zero_le_one).trans (by norm_num)
      calc (1 / (Nat.factorial r : ℝ)) * (1 - ε) ^ r *
            ‖tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)‖
          ≤ 1 * (C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) :=
            mul_le_mul hcoef hpb' (norm_nonneg _) zero_le_one
        _ = C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G) := one_mul _
    have hrem_le : ‖(Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
          ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ ≤
        C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast]
      have hfac1 : (1 : ℝ) / (Nat.factorial K : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos K))]
        exact Nat.one_le_cast.mpr (Nat.factorial_pos K)
      have hint_le : ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ ≤
          (C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) * |1 - ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Set.uIoc_of_le hε1] at hs
        have hs_pos : 0 < s := lt_trans hε0 hs.1
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        have hpb := norm_tubePairing_le hC hB hηu_mem hs_pos (hs.2.trans (by norm_num))
          (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)
        dsimp only at hpb
        have hpb' : ‖tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ ≤
            C_unif * s ^ (-(m * p : ℤ)) * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by
          refine hpb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hCη_le (by positivity)) (apply_nonneg _ _))
        have hcancel : s ^ K * s ^ (-(m * p : ℤ)) = 1 :=
          pow_mul_zpow_neg_mul_eq_one hs_pos.ne' m p
        calc (s - ε) ^ K * ‖tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
            ≤ s ^ K * ‖tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hs.1.le) (by linarith) K)
                (norm_nonneg _)
          _ ≤ s ^ K * (C_unif * s ^ (-(m * p : ℤ)) * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) :=
              mul_le_mul_of_nonneg_left hpb' (pow_nonneg hs_pos.le K)
          _ = C_unif * (s ^ K * s ^ (-(m * p : ℤ))) * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by ring
          _ = C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := by rw [hcancel, mul_one]
      have h1e_le : |1 - ε| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hε1)]; linarith
      calc (1 / (Nat.factorial K : ℝ)) * ‖∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
            tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
          ≤ 1 * ((C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)) * |1 - ε|) :=
            mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
        _ ≤ C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) * 1 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h1e_le (mul_nonneg hCunif_nn (apply_nonneg _ _))
        _ = C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) := mul_one _
    calc ‖(∑ r ∈ Finset.range (K + 1),
              (Complex.I ^ r / (Nat.factorial r : ℂ)) * ((1 - ε : ℝ) : ℂ) ^ r *
                tubePairing m T (ηu u) 1 (((rampDerivCLM m (ηu u)) ^ r) G)) +
            (Complex.I ^ (K + 1) / (Nat.factorial K : ℂ)) *
              ∫ s in ε..1, ((s - ε : ℝ) : ℂ) ^ K *
                tubePairing m T (ηu u) s (((rampDerivCLM m (ηu u)) ^ (K + 1)) G)‖
        ≤ (∑ r ∈ Finset.range (K + 1), C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ r) G)) +
            C_unif * q_sup (((rampDerivCLM m (ηu u)) ^ (K + 1)) G) :=
          (norm_add_le _ _).trans (add_le_add hsum_le hrem_le)
      _ = C_unif * ∑ r ∈ Finset.range (K + 2), q_sup (((rampDerivCLM m (ηu u)) ^ r) G) := by
          conv_rhs => rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      _ ≤ C_unif * M_G := mul_le_mul_of_nonneg_left (hMG u hu) hCunif_nn
  -- Apply mean-value inequality along `u ∈ [0, 1]` at fixed `ε ∈ (0, 1]`
  have hdiff_bound : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ‖tubePairing m T η₁ ε F - tubePairing m T η₀ ε F‖ ≤ ε * (C_unif * M_G) := by
    intro ε hε0 hε1
    have hderiv_u : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ tubePairing m T (ηu t) ε F)
          (-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G) (Set.Icc 0 1) u := by
      intro u hu
      have hηu_mem : ηu u ∈ ForwardCone4D := (coneGap4D_convex_ge_min hη₀ hη₁ hu.1 hu.2).1
      have hd0 := hasDerivAt_tubePairing_dir hT_holo ⟨C, M, p, hC, hB⟩ hηu_mem v hε0 F
      have hshift : (fun t : ℝ ↦ tubePairing m T (ηu t) ε F) =
          fun t : ℝ ↦ tubePairing m T (ηu u + (t - u) • v) ε F := by
        funext t; congr 2; ext μ; dsimp [ηu, v]; ring
      rw [hshift]
      have hd0' : HasDerivAt (fun t : ℝ ↦ tubePairing m T (ηu u + t • v) ε F)
          (-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε (rampDerivCLM m v F)) (u - u) := by
        simpa [sub_self] using hd0
      have hsub_u : HasDerivAt (fun t : ℝ ↦ t - u) 1 u := (hasDerivAt_id' u).sub_const u
      have hcomp := HasDerivAt.scomp
        (g₁ := fun t : ℝ ↦ tubePairing m T (ηu u + t • v) ε F)
        (h := fun t : ℝ ↦ t - u) u hd0' hsub_u
      rw [one_smul] at hcomp
      exact hcomp.hasDerivWithinAt
    have hnorm_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        ‖-Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G‖ ≤ ε * (C_unif * M_G) := by
      intro u hu
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
      exact mul_le_mul_of_nonneg_left (hunif_G hε0 hε1 u hu) hε0.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ tubePairing m T (ηu t) ε F)
      (f' := fun u : ℝ ↦ -Complex.I * (ε : ℂ) * tubePairing m T (ηu u) ε G)
      (C := ε * (C_unif * M_G))
      (fun u hu ↦ hderiv_u u hu) hnorm_deriv (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hη1 : ηu 1 = η₁ := by ext μ; simp [ηu]
    have hη0' : ηu 0 = η₀ := by ext μ; simp [ηu]
    rw [hη1, hη0', sub_zero, norm_one, mul_one] at hmv
    exact hmv
  have hdiff_tend : Filter.Tendsto (fun ε : ℝ ↦ tubePairing m T η₁ ε F - tubePairing m T η₀ ε F)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hzero : Filter.Tendsto (fun ε : ℝ ↦ ε * (C_unif * M_G))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun ε : ℝ ↦ ε * (C_unif * M_G)) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left (nhdsWithin_le_nhds)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖tubePairing m T η₁ ε F - tubePairing m T η₀ ε F‖ ≤ ε * (C_unif * M_G) := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
          fun x hx ↦ ⟨hx.2, hx.1⟩
      exact Filter.eventually_of_mem hmem fun ε hε ↦ hdiff_bound hε.1 hε.2.le
    exact squeeze_zero_norm' hev hzero
  have hsub := tendsto_nhds_unique (hL.sub hR) hdiff_tend
  exact sub_eq_zero.mp hsub

/-- **WB5b (EXACT `hTube_wightman_boundary` ALONG EVERY `η ∈ ForwardCone4D`):**
    Fixing the canonical time-axis cone direction `η₀ = ![1, 0, 0, 0]`, `tubeBoundaryWightman`
    satisfies `hTube_wightman_boundary` verbatim along EVERY `η ∈ ForwardCone4D`. -/
theorem tubeBoundaryWightman_boundary_all {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (η : Spacetime4) (hη : η ∈ ForwardCone4D)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η ε x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ F)) := by
  rw [← tubeBoundaryWightman_indep_eta T hT_holo hT_poly η₀ η hη₀ hη]
  exact tendsto_tubePairing_boundary T hT_holo hT_poly η hη F

/-- **WB5c (`hWightman_shift` — TRANSLATION INVARIANCE):**
    `tubeBoundaryWightman` is invariant under every spacetime translation `schwartzShiftN (m + 1) a`. -/
theorem tubeBoundaryWightman_shift {m : ℕ} (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (a : Spacetime4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ (schwartzShiftN (m + 1) a F) =
      tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ F := by
  have hL := tendsto_tubePairing_boundary T hT_holo hT_poly η₀ hη₀ (schwartzShiftN (m + 1) a F)
  have hR := tendsto_tubePairing_boundary T hT_holo hT_poly η₀ hη₀ F
  have heq : ∀ ε : ℝ, tubePairing m T η₀ ε (schwartzShiftN (m + 1) a F) =
      tubePairing m T η₀ ε F := by
    intro ε
    unfold tubePairing
    let aN : SpacetimeN (m + 1) := fun _ ↦ a
    have hmp := measurePreserving_add_right (volume : Measure (SpacetimeN (m + 1))) aN
    have hc := MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight aN) hmp
      (fun y : SpacetimeN (m + 1) ↦ (schwartzShiftN (m + 1) a F) y * T (minkowskiTubeDiff m η₀ ε y))
    rw [← hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hF : (schwartzShiftN (m + 1) a F) (x + aN) = F x := by
      change F ((x + aN) - aN) = F x
      rw [add_sub_cancel_right]
    have hdiff : minkowskiTubeDiff m η₀ ε (x + aN) = minkowskiTubeDiff m η₀ ε x := by
      ext j μ; dsimp [minkowskiTubeDiff, aN]; push_cast; ring
    change (schwartzShiftN (m + 1) a F) (x + aN) * T (minkowskiTubeDiff m η₀ ε (x + aN)) =
      F x * T (minkowskiTubeDiff m η₀ ε x)
    rw [hF, hdiff]
  simp_rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **WB5d (`hWightman_lorentz` — FULL `SO⁺(1, 3)` INVARIANCE FROM `O(4)` SCHWINGER BRIDGE):**
    Whenever `T` is holomorphic on `ForwardTubeSet m` with `HasTubePolyBound m T` and bridges an
    `O(4)`-invariant off-diagonal Schwinger functional `S`, `tubeBoundaryWightman` satisfies
    `hWightman_lorentz` verbatim for every `Λ : ProperOrthochronousLorentz4`. -/
theorem tubeBoundaryWightman_lorentz {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ (schwartzLorentzN (m + 1) Λ F) =
      tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ F :=
  wightman_lorentz_of_tube_lorentz
    (fun Λ' _ hζ ↦ tubeFn_lorentz_of_schwinger_bridge hT_holo hS_o4 hBridge Λ' hζ)
    (fun η hη G ↦ tubeBoundaryWightman_boundary_all T hT_holo hT_poly η₀ hη₀ η hη G)
    Λ F


/-! ## Section 2. Clay Spec §50.7: `n`-Point Spacelike Locality via Small-`O(4)` Tilt Without the Extended Tube (`WB6`–`WB9`) -/

/-- Euclidean `(0, 1)` rotation `euclidRot01 θ = rot01Angle (-θ)` matching `complexBoost01Act m (i θ)`
    under `wickDiff m` (`WB6`). -/
def euclidRot01 (θ : ℝ) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  rot01Angle (-θ)

/-- **WB6 (IMAGINARY BOOST = EUCLIDEAN `O(4)` ROTATION ON `wickDiff`):**
    `complexBoost01Act m (i θ) (wickDiff m x) = wickDiff m (o4EquivN (m + 1) (euclidRot01 θ) x)`. -/
theorem complexBoost01_imag_wickDiff (m : ℕ) (θ : ℝ) (x : SpacetimeN (m + 1)) :
    complexBoost01Act m (Complex.I * (θ : ℂ)) (wickDiff m x) =
      wickDiff m (o4EquivN (m + 1) (euclidRot01 θ) x) := by
  have h := complexBoost01Act_neg_mul_I_wickDiff m (-θ) x
  have harg : -Complex.I * ((-θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) := by push_cast; ring
  rw [harg] at h
  exact h

private lemma isOpen_forwardCone4D : IsOpen ForwardCone4D := by
  have hcont : Continuous minkowskiSq4 := by unfold minkowskiSq4; fun_prop
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const hcont)

private lemma imVec4_complexBoost01Act_imag_spatial1 (r θ : ℝ) :
    imVec4 (complexBoost01Act 1 (Complex.I * (θ : ℂ)) (fun _ ↦ ![0, (r : ℂ), 0, 0]) 0) =
      ![r * Real.sin θ, 0, 0, 0] := by
  have hcosh : Complex.cosh (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) := by
    rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsinh : Complex.sinh (Complex.I * (θ : ℂ)) = Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  ext μ
  dsimp [imVec4, complexBoost01Act]
  rw [hcosh, hsinh]
  fin_cases μ
  · change ((Real.cos θ : ℂ) * 0 + (Complex.I * (Real.sin θ : ℂ)) * (r : ℂ)).im = r * Real.sin θ
    simp only [mul_zero, zero_add, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · change ((Complex.I * (Real.sin θ : ℂ)) * 0 + (Real.cos θ : ℂ) * (r : ℂ)).im = 0
    simp only [mul_zero, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp
  · simp

private lemma imVec4_complexBoost01Act_neg_imag_neg_spatial1 (r θ : ℝ) :
    imVec4 (complexBoost01Act 1 (-Complex.I * (θ : ℂ)) (fun _ ↦ ![0, (-r : ℂ), 0, 0]) 0) =
      ![r * Real.sin θ, 0, 0, 0] := by
  have hcosh : Complex.cosh (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) := by
    rw [neg_mul, Complex.cosh_neg, mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsinh : Complex.sinh (-Complex.I * (θ : ℂ)) = -Complex.I * (Real.sin θ : ℂ) := by
    rw [neg_mul, Complex.sinh_neg, mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin]; ring
  ext μ
  dsimp [imVec4, complexBoost01Act]
  rw [hcosh, hsinh]
  fin_cases μ
  · change ((Real.cos θ : ℂ) * 0 + (-Complex.I * (Real.sin θ : ℂ)) * (-r : ℂ)).im = r * Real.sin θ
    simp only [mul_zero, zero_add, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · change ((-Complex.I * (Real.sin θ : ℂ)) * 0 + (Real.cos θ : ℂ) * (-r : ℂ)).im = 0
    simp only [mul_zero, zero_add, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp
  · simp

/-- **WB7 (EXISTENCE OF SMALL TILT ANGLES PUSHING BOTH ORDERS INTO `ForwardTubeSet m`):**
    For every `m ≥ 1`, adjacent pair `(i, i + 1)`, `0 < r`, and `ζ` whose `i`-th difference is
    real equal-time spacelike `![0, r, 0, 0]` while all other differences `j ≠ i` have
    `imVec4 (ζ j) ∈ ForwardCone4D`, there exists `δ > 0` such that for every `θ ∈ (0, δ)`,
    BOTH `complexBoost01Act m (i θ) ζ` AND `complexBoost01Act m (-i θ) (complexAdjacentSwap m i hi ζ)`
    lie strictly inside `ForwardTubeSet m`. -/
theorem exists_tilt_angle_both_in_tube {m : ℕ} (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    {r : ℝ} (hr : 0 < r) (ζ : Fin m → Fin 4 → ℂ)
    (hζ_i : ζ ⟨i.1, by omega⟩ = ![0, (r : ℂ), 0, 0])
    (hζ_other : ∀ j : Fin m, j.1 ≠ i.1 → imVec4 (ζ j) ∈ ForwardCone4D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : ℝ, 0 < θ → θ < δ →
      complexBoost01Act m (Complex.I * (θ : ℂ)) ζ ∈ ForwardTubeSet m ∧
      complexBoost01Act m (-Complex.I * (θ : ℂ)) (complexAdjacentSwap m i hi ζ) ∈
        ForwardTubeSet m := by
  let ζ' : Fin m → Fin 4 → ℂ := complexAdjacentSwap m i hi ζ
  have hζ'_other : ∀ j : Fin m, j.1 ≠ i.1 → imVec4 (ζ' j) ∈ ForwardCone4D := by
    intro j hj
    have him_i : imVec4 (ζ ⟨i.1, by omega⟩) = 0 := by
      ext μ; rw [hζ_i]; fin_cases μ <;> simp [imVec4]
    dsimp [ζ', complexAdjacentSwap]
    rw [ite_eq_right hj]
    split_ifs with h1 h2
    · have him : imVec4 (ζ j + ζ ⟨i.1, by omega⟩) = imVec4 (ζ j) := by
        ext μ; dsimp [imVec4]
        have h0 : (ζ ⟨i.1, by omega⟩ μ).im = 0 := congrFun him_i μ
        rw [h0, add_zero]
      rw [him]; exact hζ_other j hj
    · have him : imVec4 (ζ ⟨i.1, by omega⟩ + ζ j) = imVec4 (ζ j) := by
        ext μ; dsimp [imVec4]
        have h0 : (ζ ⟨i.1, by omega⟩ μ).im = 0 := congrFun him_i μ
        rw [h0, zero_add]
      rw [him]; exact hζ_other j hj
    · exact hζ_other j hj
  have hcont_im : ∀ (sgn : ℂ) (w : Fin m → Fin 4 → ℂ) (j : Fin m),
      Continuous (fun θ : ℝ ↦ imVec4 (complexBoost01Act m (sgn * (θ : ℂ)) w j)) := by
    intro sgn w j
    refine continuous_pi fun μ ↦ ?_
    dsimp [imVec4, complexBoost01Act]
    split_ifs <;> fun_prop
  -- For each `j` with `j.1 ≠ i.1`, openness of `ForwardCone4D` gives `δ_j > 0`
  have hopen_j : ∀ j : Fin m, j.1 ≠ i.1 →
      ∃ δ_j : ℝ, 0 < δ_j ∧ ∀ θ : ℝ, |θ| < δ_j →
        imVec4 (complexBoost01Act m (Complex.I * (θ : ℂ)) ζ j) ∈ ForwardCone4D ∧
        imVec4 (complexBoost01Act m (-Complex.I * (θ : ℂ)) ζ' j) ∈ ForwardCone4D := by
    intro j hj
    have h0_1 : imVec4 (complexBoost01Act m (Complex.I * ((0 : ℝ) : ℂ)) ζ j) ∈ ForwardCone4D := by
      have heq : complexBoost01Act m (Complex.I * ((0 : ℝ) : ℂ)) ζ j = ζ j := by
        ext μ; fin_cases μ <;> simp [complexBoost01Act]
      rw [heq]; exact hζ_other j hj
    have h0_2 : imVec4 (complexBoost01Act m (-Complex.I * ((0 : ℝ) : ℂ)) ζ' j) ∈ ForwardCone4D := by
      have heq : complexBoost01Act m (-Complex.I * ((0 : ℝ) : ℂ)) ζ' j = ζ' j := by
        ext μ; fin_cases μ <;> simp [complexBoost01Act]
      rw [heq]; exact hζ'_other j hj
    have hU1 : IsOpen {θ : ℝ | imVec4 (complexBoost01Act m (Complex.I * (θ : ℂ)) ζ j) ∈ ForwardCone4D} :=
      isOpen_forwardCone4D.preimage (hcont_im Complex.I ζ j)
    have hU2 : IsOpen {θ : ℝ | imVec4 (complexBoost01Act m (-Complex.I * (θ : ℂ)) ζ' j) ∈ ForwardCone4D} :=
      isOpen_forwardCone4D.preimage (hcont_im (-Complex.I) ζ' j)
    obtain ⟨δ_j, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU1.inter hU2) 0 ⟨h0_1, h0_2⟩
    refine ⟨δ_j, hδ_pos, fun θ hθ ↦ hball ?_⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hθ
  choose δ_fn hδ_spec using fun j : {j : Fin m // j.1 ≠ i.1} ↦ hopen_j j.1 j.2
  let S_δ : Finset ℝ := insert (Real.pi / 2) (Finset.univ.image δ_fn)
  let δ : ℝ := S_δ.inf' (Finset.insert_nonempty _ _) id
  have hδ_pos : 0 < δ := by
    dsimp [δ, S_δ]
    rw [Finset.lt_inf'_iff]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact div_pos Real.pi_pos two_pos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      exact (hδ_spec j).1
  refine ⟨δ, hδ_pos, fun θ hθ0 hθδ ↦ ?_⟩
  have hθ_pi : θ < Real.pi / 2 :=
    lt_of_lt_of_le hθδ (Finset.inf'_le id (Finset.mem_insert_self _ _))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  constructor
  · intro j
    by_cases hj : j.1 = i.1
    · have hj_eq : j = ⟨i.1, by omega⟩ := Fin.ext hj
      have him : imVec4 (complexBoost01Act m (Complex.I * (θ : ℂ)) ζ j) =
          ![r * Real.sin θ, 0, 0, 0] := by
        rw [hj_eq]
        have h1 := imVec4_complexBoost01Act_imag_spatial1 r θ
        convert h1 using 2
        funext μ; dsimp [complexBoost01Act]; rw [hζ_i]; fin_cases μ <;> simp
      rw [him]
      exact ⟨by simp [mul_pos hr hsin_pos],
        by rw [minkowskiSq4_time_axis]; exact pow_pos (mul_pos hr hsin_pos) 2⟩
    · have hle : δ ≤ δ_fn ⟨j, hj⟩ :=
        Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have habs : |θ| < δ_fn ⟨j, hj⟩ := by rw [abs_of_pos hθ0]; exact lt_of_lt_of_le hθδ hle
      exact ((hδ_spec ⟨j, hj⟩).2 θ habs).1
  · intro j
    by_cases hj : j.1 = i.1
    · have hj_eq : j = ⟨i.1, by omega⟩ := Fin.ext hj
      have hζ'_i : ζ' ⟨i.1, by omega⟩ = ![0, (-r : ℂ), 0, 0] := by
        dsimp [ζ', complexAdjacentSwap]
        rw [ite_eq_left rfl, hζ_i]
        ext μ; fin_cases μ <;> simp
      have him : imVec4 (complexBoost01Act m (-Complex.I * (θ : ℂ)) ζ' j) =
          ![r * Real.sin θ, 0, 0, 0] := by
        rw [hj_eq]
        have h1 := imVec4_complexBoost01Act_neg_imag_neg_spatial1 r θ
        convert h1 using 2
        funext μ; dsimp [complexBoost01Act]; rw [hζ'_i]; fin_cases μ <;> simp
      rw [him]
      exact ⟨by simp [mul_pos hr hsin_pos],
        by rw [minkowskiSq4_time_axis]; exact pow_pos (mul_pos hr hsin_pos) 2⟩
    · have hle : δ ≤ δ_fn ⟨j, hj⟩ :=
        Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have habs : |θ| < δ_fn ⟨j, hj⟩ := by rw [abs_of_pos hθ0]; exact lt_of_lt_of_le hθδ hle
      exact ((hδ_spec ⟨j, hj⟩).2 θ habs).2

/-- Connected open convex overlap `Ω_θ` of the tilted forward tube and the counter-tilted swapped
    forward tube (`WB8`). -/
def tiltSwapOverlap (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) (θ : ℝ) :
    Set (Fin m → Fin 4 → ℂ) :=
  {ζ | complexBoost01Act m (Complex.I * (θ : ℂ)) ζ ∈ ForwardTubeSet m ∧
       complexBoost01Act m (-Complex.I * (θ : ℂ)) (complexAdjacentSwap m i hi ζ) ∈
         ForwardTubeSet m}

private lemma complexBoost01Act_linear (m : ℕ) (z : ℂ) :
    ∀ (a b : ℂ) (ζ₁ ζ₂ : Fin m → Fin 4 → ℂ),
      complexBoost01Act m z (a • ζ₁ + b • ζ₂) =
        a • complexBoost01Act m z ζ₁ + b • complexBoost01Act m z ζ₂ := by
  intro a b ζ₁ ζ₂
  ext j μ
  dsimp [complexBoost01Act]
  split_ifs <;> ring

private lemma complexAdjacentSwap_linear (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) :
    ∀ (a b : ℂ) (ζ₁ ζ₂ : Fin m → Fin 4 → ℂ),
      complexAdjacentSwap m i hi (a • ζ₁ + b • ζ₂) =
        a • complexAdjacentSwap m i hi ζ₁ + b • complexAdjacentSwap m i hi ζ₂ := by
  intro a b ζ₁ ζ₂
  ext j μ
  dsimp [complexAdjacentSwap]
  split_ifs <;> simp <;> ring

private lemma isOpen_tiltSwapOverlap (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) (θ : ℝ) :
    IsOpen (tiltSwapOverlap m i hi θ) := by
  have hc1 : Continuous (complexBoost01Act m (Complex.I * (θ : ℂ))) := by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    dsimp [complexBoost01Act]; split_ifs <;> fun_prop
  have hc_sw : Continuous (complexAdjacentSwap m i hi) := by
    refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
    dsimp [complexAdjacentSwap]; split_ifs <;> fun_prop
  have hc2 : Continuous (fun ζ ↦ complexBoost01Act m (-Complex.I * (θ : ℂ)) (complexAdjacentSwap m i hi ζ)) := by
    have hb : Continuous (complexBoost01Act m (-Complex.I * (θ : ℂ))) := by
      refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
      dsimp [complexBoost01Act]; split_ifs <;> fun_prop
    exact hb.comp hc_sw
  exact ((isOpen_forwardTubeSet m).preimage hc1).inter ((isOpen_forwardTubeSet m).preimage hc2)

private lemma convex_tiltSwapOverlap (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) (θ : ℝ) :
    Convex ℝ (tiltSwapOverlap m i hi θ) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
  have hsmul : ∀ (r : ℝ) (w : Fin m → Fin 4 → ℂ), r • w = ((r : ℂ) • w) := fun r w ↦ by
    ext j μ; simp [Complex.real_smul]
  constructor
  · rw [hsmul a ζ₁, hsmul b ζ₂, complexBoost01Act_linear, ← hsmul, ← hsmul]
    exact convex_forwardTubeSet m hζ₁.1 hζ₂.1 ha hb hab
  · rw [hsmul a ζ₁, hsmul b ζ₂, complexAdjacentSwap_linear, complexBoost01Act_linear, ← hsmul, ← hsmul]
    exact convex_forwardTubeSet m hζ₁.2 hζ₂.2 ha hb hab

/-- Combined `O(4)` + permutation bridge extraction on two Euclidean rotations `R₁, R₂` and a
    permutation `σ` whenever both `R₁ x₀` and `R₂ (σ x₀)` are strictly time-ordered. -/
private theorem wickDiff_o4_perm_eq_of_schwinger_bridge {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_cont : ContinuousOn T (ForwardTubeSet m))
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hS_perm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagPermN (m + 1) σ F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (R₁ R₂ : Matrix.orthogonalGroup (Fin 4) ℝ) (σ : Equiv.Perm (Fin (m + 1)))
    (x₀ : SpacetimeN (m + 1))
    (hR₁ : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) R₁ x₀) j.succ 0 - (o4EquivN (m + 1) R₁ x₀) j.castSucc 0)
    (hR₂ : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) R₂ (permEquivN (m + 1) σ x₀)) j.succ 0 -
          (o4EquivN (m + 1) R₂ (permEquivN (m + 1) σ x₀)) j.castSucc 0) :
    T (wickDiff m (o4EquivN (m + 1) R₁ x₀)) =
      T (wickDiff m (o4EquivN (m + 1) R₂ (permEquivN (m + 1) σ x₀))) := by
  -- Reduce to `y₀ = R₁ x₀` (strictly time-ordered) and `R' = R₂ * R₁⁻¹`
  let y₀ : SpacetimeN (m + 1) := o4EquivN (m + 1) R₁ x₀
  let R' : Matrix.orthogonalGroup (Fin 4) ℝ := R₂ * R₁⁻¹
  have hcomm : ∀ y : SpacetimeN (m + 1),
      o4EquivN (m + 1) R' (permEquivN (m + 1) σ y) =
        permEquivN (m + 1) σ (o4EquivN (m + 1) R' y) := by
    intro y; ext k μ; rfl
  have hR'y₀ : o4EquivN (m + 1) R' (permEquivN (m + 1) σ y₀) =
      o4EquivN (m + 1) R₂ (permEquivN (m + 1) σ x₀) := by
    ext k μ
    dsimp [y₀, R', o4EquivN, o4Equiv4, permEquivN]
    change Matrix.mulVec (R₂.1 * (R₁⁻¹).1) (Matrix.mulVec R₁.1 (x₀ (σ k))) μ =
      Matrix.mulVec R₂.1 (x₀ (σ k)) μ
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hinv : (R₁⁻¹).1 * R₁.1 = 1 :=
      congrArg Subtype.val (inv_mul_cancel R₁)
    rw [hinv, Matrix.mul_one]
  rw [← hR'y₀]
  have hy₀_ord : ∀ j : Fin m, 0 < y₀ j.succ 0 - y₀ j.castSucc 0 := hR₁
  have hR'y₀_ord : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) R' (permEquivN (m + 1) σ y₀)) j.succ 0 -
          (o4EquivN (m + 1) R' (permEquivN (m + 1) σ y₀)) j.castSucc 0 := by
    simpa [hR'y₀] using hR₂
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · congr 1; exact Subsingleton.elim _ _
  · by_contra hne
    let gMap : SpacetimeN (m + 1) → SpacetimeN (m + 1) :=
      fun y ↦ o4EquivN (m + 1) R' (permEquivN (m + 1) σ y)
    let D : SpacetimeN (m + 1) → ℂ := fun y ↦ T (wickDiff m y) - T (wickDiff m (gMap y))
    have hDy₀_pos : 0 < ‖D y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := ‖D y₀‖ / 2
    have hε_pos : 0 < ε := half_pos hDy₀_pos
    let V_pos : Set (SpacetimeN (m + 1)) :=
      {y | (∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0) ∧
           (∀ j : Fin m, 0 < (gMap y) j.succ 0 - (gMap y) j.castSucc 0)}
    have hcont_gMap : Continuous gMap :=
      (o4EquivN (m + 1) R').continuous.comp (permEquivN (m + 1) σ).continuous
    have hV_open : IsOpen V_pos := by
      have hV1 : IsOpen {y : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0} := by
        rw [show {y : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0} =
            ⋂ j : Fin m, {y : SpacetimeN (m + 1) | 0 < y j.succ 0 - y j.castSucc 0} by ext; simp]
        exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop)
      have hV2 : IsOpen {y : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < (gMap y) j.succ 0 - (gMap y) j.castSucc 0} :=
        hV1.preimage hcont_gMap
      exact hV1.inter hV2
    have hy₀_V : y₀ ∈ V_pos := ⟨hy₀_ord, hR'y₀_ord⟩
    have hD_contAt : ContinuousAt D y₀ := by
      have hD_contOn : ContinuousOn D V_pos :=
        (hT_cont.comp (continuous_wickDiff m).continuousOn (fun y hy ↦ wickDiff_mem_forwardTubeSet hy.1)).sub
          (hT_cont.comp ((continuous_wickDiff m).comp hcont_gMap).continuousOn
            (fun y hy ↦ wickDiff_mem_forwardTubeSet hy.2))
      exact hD_contOn.continuousAt (hV_open.mem_nhds hy₀_V)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hD_contAt ε hε_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀_V
    let τ_min : ℝ := Finset.inf' (insert (1 : ℝ)
      (Finset.univ.image (fun j : Fin m ↦ y₀ j.succ 0 - y₀ j.castSucc 0)))
      (Finset.insert_nonempty 1 _) id
    have hτ_pos : 0 < τ_min := by
      dsimp [τ_min]; rw [Finset.lt_inf'_iff]; intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact one_pos
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'; exact hy₀_ord j
    have hτ_le : ∀ j : Fin m, τ_min ≤ y₀ j.succ 0 - y₀ j.castSucc 0 := fun j ↦
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    let r : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (τ_min / 3)
    have hr_pos : 0 < r :=
      lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (div_pos hτ_pos (by norm_num))
    have hr_δ₁ : r < δ₁ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
    have hr_δ₂ : r < δ₂ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂_pos))
    have hr_τ : r ≤ τ_min / 3 := min_le_right _ _
    let R_ball : ℝ := 1 + 3 * r + 2 * ∑ k : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ k))
    have hR_ball_pos : 0 < R_ball := by
      have : 0 ≤ ∑ k : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ k)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      linarith
    let f : Fin (m + 1) → SchwartzMap Spacetime4 ℂ := fun k ↦ cubeBump4D r hr_pos (y₀ k)
    have hf_bdd : ∀ k : Fin (m + 1), ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R_ball ^ 2 := by
      intro k v hv
      have hc := cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hv
      have hdiff_sq : euclidNormSq4 (v - y₀ k) ≤ 4 * r ^ 2 := by
        rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
        have h0 : (v 0 - y₀ k 0) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 0).le)
        have h1 : (v 1 - y₀ k 1) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 1).le)
        have h2 : (v 2 - y₀ k 2) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 2).le)
        have h3 : (v 3 - y₀ k 3) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact (hc 3).le)
        linarith
      have hky₀ : Real.sqrt (euclidNormSq4 (y₀ k)) ≤ ∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ l)) :=
        Finset.single_le_sum (f := fun l : Fin (m + 1) ↦ Real.sqrt (euclidNormSq4 (y₀ l)))
          (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ k)
      have hy₀_sq : euclidNormSq4 (y₀ k) ≤ (∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ l))) ^ 2 := by
        calc euclidNormSq4 (y₀ k) = (Real.sqrt (euclidNormSq4 (y₀ k))) ^ 2 :=
              (Real.sq_sqrt (euclidNormSq4_nonneg _)).symm
          _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hky₀ 2
      have htri : euclidNormSq4 v ≤ 2 * euclidNormSq4 (v - y₀ k) + 2 * euclidNormSq4 (y₀ k) := by
        calc euclidNormSq4 v = euclidNormSq4 ((v - y₀ k) + y₀ k) := by rw [sub_add_cancel]
          _ ≤ _ := euclidNormSq4_add_le_two_mul _ _
      have hs_nn : 0 ≤ ∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ l)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      have hR2 : 8 * r ^ 2 + 2 * (∑ l : Fin (m + 1), Real.sqrt (euclidNormSq4 (y₀ l))) ^ 2 ≤ R_ball ^ 2 := by
        dsimp [R_ball]; nlinarith [hr_pos]
      linarith
    have hf_sep : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → ∀ u v : Spacetime4,
        f i₁ u ≠ 0 → f i₂ v ≠ 0 → (τ_min / 3) ^ 2 ≤ euclidNormSq4 (u - v) := by
      intro i₁ i₂ hne12 u v hu hv
      have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hu 0)
      have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos hv 0)
      have hstep_mono : ∀ {a b : Fin (m + 1)}, a.1 < b.1 → τ_min ≤ y₀ b 0 - y₀ a 0 := by
        intro a b hab
        -- Telescope sum of `b.1 - a.1 ≥ 1` steps each `≥ τ_min`
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
        induction d generalizing b with
        | zero =>
          let j₀ : Fin m := ⟨a.1, by omega⟩
          have hb_eq : b = j₀.succ := Fin.ext (by dsimp [j₀]; omega)
          have ha_eq : a = j₀.castSucc := Fin.ext (by dsimp [j₀])
          simpa [hb_eq, ha_eq] using hτ_le j₀
        | succ d ih =>
          let j₁ : Fin m := ⟨a.1 + 1 + d, by omega⟩
          have h1 : τ_min ≤ y₀ j₁.castSucc 0 - y₀ a 0 := ih (by dsimp [j₁]; omega) (by dsimp [j₁]; omega)
          have hb_eq : b = j₁.succ := Fin.ext (by dsimp [j₁]; omega)
          have h2 : τ_min ≤ y₀ b 0 - y₀ j₁.castSucc 0 := by simpa [hb_eq] using hτ_le j₁
          linarith
      have hgap : τ_min / 3 ≤ |u 0 - v 0| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
        · have hs := hstep_mono hlt
          rw [abs_of_neg (by linarith [hu0.2, hv0.1, hr_τ, hs])]; linarith [hu0.2, hv0.1, hr_τ, hs]
        · have hs := hstep_mono hgt
          rw [abs_of_pos (by linarith [hu0.1, hv0.2, hr_τ, hs])]; linarith [hu0.1, hv0.2, hr_τ, hs]
      have hsq0 : (τ_min / 3) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (div_pos hτ_pos (by norm_num))]; exact hgap)
      rw [euclidNormSq4_eq]; simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    let F₀ := schwartzProdOfCpt (m + 1) R_ball f hR_ball_pos hf_bdd
    let F : OffDiagSchwartzSubmodule (m + 1) :=
      ⟨F₀, ⟨τ_min / 3, R_ball,
        schwartzProdOfCpt_isOffDiagWithSep (m + 1) f (div_pos hτ_pos (by norm_num))
          hR_ball_pos hf_bdd hf_sep⟩⟩
    have hsupp_ball : ∀ {y : SpacetimeN (m + 1)}, F₀ y ≠ 0 → dist y y₀ ≤ r := by
      intro y hy
      rw [schwartzProdOfCpt_apply] at hy
      have hfac := Finset.prod_ne_zero_iff.mp hy
      rw [dist_pi_le_iff hr_pos.le]; intro k
      rw [dist_pi_le_iff hr_pos.le]; intro μ
      rw [Real.dist_eq]
      exact (cubeBump4DRaw_coord_lt_of_ne_zero hr_pos (hfac k (Finset.mem_univ k)) μ).le
    have hball_V : Metric.closedBall y₀ r ⊆ V_pos := fun y hy ↦
      hδ₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hr_δ₂)
    have hF_ord : ∀ y : SpacetimeN (m + 1), F.1 y ≠ 0 → ∀ j : Fin m, 0 < y j.succ 0 - y j.castSucc 0 :=
      fun y hy ↦ (hball_V (Metric.mem_closedBall.mpr (hsupp_ball hy))).1
    let G : OffDiagSchwartzSubmodule (m + 1) := offDiagPermN (m + 1) σ⁻¹ (offDiagO4N (m + 1) (star R') F)
    have hG_apply : ∀ z : SpacetimeN (m + 1), G.1 z = F₀ (o4EquivN (m + 1) (star R') (permEquivN (m + 1) σ⁻¹ z)) :=
      fun _ ↦ rfl
    have hG_ord : ∀ z : SpacetimeN (m + 1), G.1 z ≠ 0 → ∀ j : Fin m, 0 < z j.succ 0 - z j.castSucc 0 := by
      intro z hz
      rw [hG_apply] at hz
      have hy_V := hball_V (Metric.mem_closedBall.mpr (hsupp_ball hz))
      have hz_eq : gMap (o4EquivN (m + 1) (star R') (permEquivN (m + 1) σ⁻¹ z)) = z := by
        dsimp [gMap]
        rw [hcomm, o4EquivN_apply_star_cancel]
        ext k μ; simp [permEquivN]
      simpa [hz_eq] using hy_V.2
    have hS_eq : S G = S F := by
      dsimp [G]; rw [hS_perm, hS_o4]
    have hbr₁ := hBridge F hF_ord
    have hbr₂ := hBridge G hG_ord
    -- Change variables `z = gMap y` in `hbr₂`
    have hmp_o4 := Aperanton.Peristrophe.measurePreserving_o4EquivN (m + 1) R'
    have hmp_perm : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm)
        (volume : Measure (SpacetimeN (m + 1))) volume :=
      measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure Spacetime4)) σ.symm
    have hmp_gMap : MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm).trans
          (o4EquivN (m + 1) R').toHomeomorph.toMeasurableEquiv)
        volume volume := by
      change MeasurePreserving
        (⇑(o4EquivN (m + 1) R') ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm))
        volume volume
      exact hmp_o4.comp hmp_perm
    have hgMap_eq : ∀ y : SpacetimeN (m + 1),
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm).trans
          (o4EquivN (m + 1) R').toHomeomorph.toMeasurableEquiv) y = gMap y := by
      intro y
      change (o4EquivN (m + 1) R')
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y) =
        o4EquivN (m + 1) R' (permEquivN (m + 1) σ y)
      congr 1; funext k
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm y (σ k)
      rw [Equiv.symm_apply_apply] at h; exact h
    have hchg : (∫ z : SpacetimeN (m + 1), G.1 z * T (wickDiff m z)) =
        ∫ y : SpacetimeN (m + 1), F₀ y * T (wickDiff m (gMap y)) := by
      have hc := MeasurePreserving.integral_comp' hmp_gMap
        (fun z : SpacetimeN (m + 1) ↦ G.1 z * T (wickDiff m z))
      rw [← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hgMap_eq, hG_apply]
      have hinv : o4EquivN (m + 1) (star R') (permEquivN (m + 1) σ⁻¹ (gMap y)) = y := by
        dsimp [gMap]
        have h1 : permEquivN (m + 1) σ⁻¹ (o4EquivN (m + 1) R' (permEquivN (m + 1) σ y)) =
            o4EquivN (m + 1) R' y := by
          ext k μ; simp [permEquivN, o4EquivN, o4Equiv4]
        rw [h1, o4EquivN_star_apply_cancel]
      rw [hinv]
    have hzero_int : ∫ y : SpacetimeN (m + 1), F₀ y * D y = 0 := by
      have hint1 : Integrable (fun y : SpacetimeN (m + 1) ↦ F₀ y * T (wickDiff m y)) volume := by
        have hc : Continuous (fun y : SpacetimeN (m + 1) ↦ F₀ y * T (wickDiff m y)) := by
          refine continuous_iff_continuousAt.mpr fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall y₀ r
          · exact F₀.continuous.continuousAt.mul
              ((hT_cont.comp (continuous_wickDiff m).continuousOn
                (fun w hw ↦ wickDiff_mem_forwardTubeSet hw.1)).continuousAt
                (hV_open.mem_nhds (hball_V hy)))
          · have hopen : IsOpen (Metric.closedBall y₀ r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
            refine (continuousAt_const : ContinuousAt (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) y).congr
              (Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw ↦ ?_)
            have hFw : F₀ w = 0 := by
              by_contra hne'; exact hw (Metric.mem_closedBall.mpr (hsupp_ball hne'))
            dsimp only; rw [hFw, zero_mul]
        refine hc.integrable_of_hasCompactSupport ?_
        exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ r) fun y hy ↦
          Metric.mem_closedBall.mpr (hsupp_ball (fun h0 ↦ hy (by simp [h0]))))
      have hint2 : Integrable (fun y : SpacetimeN (m + 1) ↦ F₀ y * T (wickDiff m (gMap y))) volume := by
        have hc : Continuous (fun y : SpacetimeN (m + 1) ↦ F₀ y * T (wickDiff m (gMap y))) := by
          refine continuous_iff_continuousAt.mpr fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall y₀ r
          · exact F₀.continuous.continuousAt.mul
              ((hT_cont.comp ((continuous_wickDiff m).comp hcont_gMap).continuousOn
                (fun w hw ↦ wickDiff_mem_forwardTubeSet hw.2)).continuousAt
                (hV_open.mem_nhds (hball_V hy)))
          · have hopen : IsOpen (Metric.closedBall y₀ r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
            refine (continuousAt_const : ContinuousAt (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) y).congr
              (Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw ↦ ?_)
            have hFw : F₀ w = 0 := by
              by_contra hne'; exact hw (Metric.mem_closedBall.mpr (hsupp_ball hne'))
            dsimp only; rw [hFw, zero_mul]
        refine hc.integrable_of_hasCompactSupport ?_
        exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ r) fun y hy ↦
          Metric.mem_closedBall.mpr (hsupp_ball (fun h0 ↦ hy (by simp [h0]))))
      have hsub : (∫ y : SpacetimeN (m + 1), F₀ y * D y) =
          (∫ y : SpacetimeN (m + 1), F₀ y * T (wickDiff m y)) -
          (∫ y : SpacetimeN (m + 1), F₀ y * T (wickDiff m (gMap y))) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp [D]; ring
      rw [hsub, ← hchg, ← hbr₂, ← hbr₁, hS_eq, sub_self]
    -- Contradict `hzero_int` using positivity of `F₀` on `closedBall y₀ r` and `‖D y - D y₀‖ < ε`
    have hF₀_real_nn : ∀ y : SpacetimeN (m + 1), 0 ≤ (F₀ y).re ∧ (F₀ y).im = 0 := by
      intro y
      rw [schwartzProdOfCpt_apply]
      have hreal : ∀ k : Fin (m + 1), 0 ≤ (f k (y k)).re ∧ (f k (y k)).im = 0 := by
        intro k
        dsimp [f, cubeBump4D]
        change 0 ≤ (∏ μ : Fin 4, ((bump1DRad r hr_pos (y k μ - y₀ k μ) : ℝ) : ℂ)).re ∧
          (∏ μ : Fin 4, ((bump1DRad r hr_pos (y k μ - y₀ k μ) : ℝ) : ℂ)).im = 0
        rw [← Complex.ofReal_prod, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨Finset.prod_nonneg fun μ _ ↦ (bump1DRad r hr_pos).nonneg, rfl⟩
      have hprod : (∏ k : Fin (m + 1), f k (y k)) =
          ((∏ k : Fin (m + 1), (f k (y k)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        exact Complex.ext rfl (hreal k).2
      rw [hprod, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.prod_nonneg fun k _ ↦ (hreal k).1, rfl⟩
    have hIntF_pos : 0 < (∫ y : SpacetimeN (m + 1), (F₀ y).re) := by
      have hcont : Continuous (fun y : SpacetimeN (m + 1) ↦ (F₀ y).re) :=
        Complex.continuous_re.comp F₀.continuous
      have hcenter : 0 < (F₀ y₀).re := by
        rw [schwartzProdOfCpt_apply]
        have hprod : (∏ k : Fin (m + 1), f k (y₀ k)) =
            ((∏ k : Fin (m + 1), (f k (y₀ k)).re : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun k _ ↦ Complex.ext rfl (by
            dsimp [f, cubeBump4D]
            change (∏ μ : Fin 4, ((bump1DRad r hr_pos (y₀ k μ - y₀ k μ) : ℝ) : ℂ)).im = 0
            rw [← Complex.ofReal_prod, Complex.ofReal_im])
        rw [hprod, Complex.ofReal_re]
        exact Finset.prod_pos fun k _ ↦ cubeBump4D_re_center_pos r hr_pos (y₀ k)
      exact integral_pos_of_integrable_nonneg_nonzero hcont
        (Complex.reCLM.integrable_comp F₀.integrable) (fun y ↦ (hF₀_real_nn y).1) hcenter.ne'
    have hIntF_eq : (∫ y : SpacetimeN (m + 1), F₀ y) = ((∫ y : SpacetimeN (m + 1), (F₀ y).re : ℝ) : ℂ) := by
      have h1 : (fun y : SpacetimeN (m + 1) ↦ F₀ y) = fun y ↦ (((F₀ y).re : ℝ) : ℂ) :=
        funext fun y ↦ Complex.ext rfl (hF₀_real_nn y).2
      rw [h1]
      exact integral_ofReal
    have hdiff_le : ‖∫ y : SpacetimeN (m + 1), F₀ y * (D y - D y₀)‖ ≤
        ε * ∫ y : SpacetimeN (m + 1), (F₀ y).re := by
      calc ‖∫ y : SpacetimeN (m + 1), F₀ y * (D y - D y₀)‖
          ≤ ∫ y : SpacetimeN (m + 1), ‖F₀ y * (D y - D y₀)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y : SpacetimeN (m + 1), ε * (F₀ y).re := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((Complex.reCLM.integrable_comp F₀.integrable).const_mul ε)
              (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp only
            by_cases hy : F₀ y = 0
            · rw [hy, zero_mul, norm_zero, Complex.zero_re, mul_zero]
            · have hdist : dist y y₀ < δ₁ := lt_of_le_of_lt (hsupp_ball hy) hr_δ₁
              have hD_lt : ‖D y - D y₀‖ < ε := by simpa [dist_eq_norm] using hδ₁ hdist
              have hFnorm : ‖F₀ y‖ = (F₀ y).re := by
                have heq : F₀ y = ((F₀ y).re : ℂ) := Complex.ext rfl (hF₀_real_nn y).2
                conv_lhs => rw [heq]
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF₀_real_nn y).1]
              rw [norm_mul, hFnorm, mul_comm]
              exact mul_le_mul_of_nonneg_right hD_lt.le (hF₀_real_nn y).1
        _ = ε * ∫ y : SpacetimeN (m + 1), (F₀ y).re := integral_const_mul _ _
    have hsplit : (∫ y : SpacetimeN (m + 1), F₀ y * (D y - D y₀)) =
        -((∫ y : SpacetimeN (m + 1), F₀ y) * D y₀) := by
      have hint_D : Integrable (fun y : SpacetimeN (m + 1) ↦ F₀ y * D y) volume := by
        have hc : Continuous (fun y : SpacetimeN (m + 1) ↦ F₀ y * D y) := by
          refine continuous_iff_continuousAt.mpr fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall y₀ r
          · exact F₀.continuous.continuousAt.mul
              (((hT_cont.comp (continuous_wickDiff m).continuousOn
                (fun w hw ↦ wickDiff_mem_forwardTubeSet hw.1)).sub
                (hT_cont.comp ((continuous_wickDiff m).comp hcont_gMap).continuousOn
                  (fun w hw ↦ wickDiff_mem_forwardTubeSet hw.2))).continuousAt
                (hV_open.mem_nhds (hball_V hy)))
          · have hopen : IsOpen (Metric.closedBall y₀ r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
            refine (continuousAt_const : ContinuousAt (fun _ : SpacetimeN (m + 1) ↦ (0 : ℂ)) y).congr
              (Filter.eventually_of_mem (hopen.mem_nhds hy) fun w hw ↦ ?_)
            have hFw : F₀ w = 0 := by
              by_contra hne'; exact hw (Metric.mem_closedBall.mpr (hsupp_ball hne'))
            dsimp only; rw [hFw, zero_mul]
        exact hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ r) fun y hy ↦
            Metric.mem_closedBall.mpr (hsupp_ball (fun h0 ↦ hy (by simp [h0]))))
      have hint_c : Integrable (fun y : SpacetimeN (m + 1) ↦ F₀ y * D y₀) volume :=
        (F₀.integrable (μ := volume)).mul_const _
      have heq : (fun y : SpacetimeN (m + 1) ↦ F₀ y * (D y - D y₀)) =
          fun y ↦ F₀ y * D y - F₀ y * D y₀ := by funext y; ring
      rw [heq, integral_sub hint_D hint_c, hzero_int, integral_mul_const, zero_sub]
    rw [hsplit, norm_neg, norm_mul, hIntF_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hIntF_pos] at hdiff_le
    dsimp [ε] at hdiff_le
    nlinarith [hDy₀_pos, hIntF_pos]

/-- **WB8 (CLAY SPEC §50.7 `n`-POINT TILT-SWAP IDENTITY WITHOUT THE EXTENDED TUBE):**
    For EVERY `m : ℕ`, adjacent pair `(i, i + 1)`, and tilt angle `θ ∈ (0, π / 4)`,
    whenever `T` is holomorphic on `ForwardTubeSet m` and bridges an `O(4)`- and
    permutation-invariant off-diagonal Schwinger functional `S`, then
      `T (complexBoost01Act m (i θ) ζ) = T (complexBoost01Act m (-i θ) (complexAdjacentSwap m i hi ζ))`
    holds identically across the ENTIRE convex open overlap `tiltSwapOverlap m i hi θ`,
    with ZERO Bargmann–Hall–Wightman extended-tube assumption! -/
theorem tubeFn_tilt_swap_eq_of_o4_and_perm {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    {T : (Fin m → Fin 4 → ℂ) → ℂ}
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hS_perm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagPermN (m + 1) σ F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 4)
    {ζ : Fin m → Fin 4 → ℂ} (hζ : ζ ∈ tiltSwapOverlap m i hi θ) :
    T (complexBoost01Act m (Complex.I * (θ : ℂ)) ζ) =
      T (complexBoost01Act m (-Complex.I * (θ : ℂ)) (complexAdjacentSwap m i hi ζ)) := by
  let Ω := tiltSwapOverlap m i hi θ
  have hΩ_open : IsOpen Ω := isOpen_tiltSwapOverlap m i hi θ
  have hΩ_conv : Convex ℝ Ω := convex_tiltSwapOverlap m i hi θ
  let H : (Fin m → Fin 4 → ℂ) → ℂ := fun w ↦
    T (complexBoost01Act m (Complex.I * (θ : ℂ)) w) -
    T (complexBoost01Act m (-Complex.I * (θ : ℂ)) (complexAdjacentSwap m i hi w))
  -- Differentiability of `H` on `Ω`
  have hdiff_boost : ∀ z : ℂ, Differentiable ℂ (complexBoost01Act m z) := by
    intro z
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    dsimp [complexBoost01Act]
    split_ifs <;> fun_prop
  have hdiff_swap : Differentiable ℂ (complexAdjacentSwap m i hi) := by
    refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
    dsimp [complexAdjacentSwap]
    split_ifs <;> fun_prop
  have hH_diff : DifferentiableOn ℂ H Ω := by
    refine (hT_holo.comp (hdiff_boost (Complex.I * (θ : ℂ))).differentiableOn (fun w hw ↦ hw.1)).sub
      (hT_holo.comp ((hdiff_boost (-Complex.I * (θ : ℂ))).comp hdiff_swap).differentiableOn
        (fun w hw ↦ hw.2))
  -- Explicit Euclidean basepoint `x₀` with `Δx₀(i) = ![0, 1, 0, 0]` and `Δx₀(j) = ![1, 0, 0, 0]` (`j ≠ i`)
  let x₀ : SpacetimeN (m + 1) := fun k ↦
    ![(k.1 : ℝ) - (if i.1 < k.1 then 1 else 0), (if i.1 < k.1 then 1 else 0), 0, 0]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_lt_cos : Real.sin θ < Real.cos θ := by
    have h1 : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
    rw [h1]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
  have hdiff_x₀ : ∀ j : Fin m, x₀ j.succ - x₀ j.castSucc =
      if j.1 = i.1 then ![0, 1, 0, 0] else ![1, 0, 0, 0] := by
    intro j
    by_cases hj : j.1 = i.1
    · rw [ite_eq_left hj]; ext μ
      have h1 : ¬ (i < j.castSucc) := by rw [Fin.lt_def]; simp [hj]
      have h2 : i < j.succ := by rw [Fin.lt_def]; simp [hj]
      fin_cases μ <;> simp [x₀, h1, h2]
    · rw [ite_eq_right hj]; ext μ
      by_cases hlt : i.1 < j.1
      · have h1 : i < j.castSucc := by rw [Fin.lt_def]; simp [hlt]
        have h2 : i < j.succ := by rw [Fin.lt_def]; simp; omega
        fin_cases μ <;> simp [x₀, h1, h2]
      · have h1 : ¬ (i < j.castSucc) := by rw [Fin.lt_def]; simp; omega
        have h2 : ¬ (i < j.succ) := by rw [Fin.lt_def]; simp; omega
        fin_cases μ <;> simp [x₀, h1, h2]
  have hR₁_x₀ : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) (euclidRot01 θ) x₀) j.succ 0 -
          (o4EquivN (m + 1) (euclidRot01 θ) x₀) j.castSucc 0 := by
    intro j
    dsimp [euclidRot01]
    rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
    simp only [Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add, Matrix.cons_val_zero]
    have h0 := congrFun (hdiff_x₀ j) 0
    have h1 := congrFun (hdiff_x₀ j) 1
    simp only [Pi.sub_apply] at h0 h1
    have hlin : (Real.cos θ * x₀ j.succ 0 + Real.sin θ * x₀ j.succ 1) -
        (Real.cos θ * x₀ j.castSucc 0 + Real.sin θ * x₀ j.castSucc 1) =
        Real.cos θ * (x₀ j.succ 0 - x₀ j.castSucc 0) +
        Real.sin θ * (x₀ j.succ 1 - x₀ j.castSucc 1) := by ring
    rw [hlin, h0, h1]
    by_cases hj : j.1 = i.1
    · simp [hj, hsin_pos]
    · simp [hj, hcos_pos]
  have hR₂_x₀ : ∀ j : Fin m,
      0 < (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ x₀)) j.succ 0 -
          (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ x₀)) j.castSucc 0 := by
    intro j
    rw [o4EquivN_rot01Angle_apply, o4EquivN_rot01Angle_apply]
    simp only [Matrix.cons_val_zero]
    let y := permEquivN (m + 1) σ x₀
    have hlin : (Real.cos θ * y j.succ 0 - Real.sin θ * y j.succ 1) -
        (Real.cos θ * y j.castSucc 0 - Real.sin θ * y j.castSucc 1) =
        Real.cos θ * (y j.succ 0 - y j.castSucc 0) -
        Real.sin θ * (y j.succ 1 - y j.castSucc 1) := by ring
    change (Real.cos θ * y j.succ 0 - Real.sin θ * y j.succ 1) -
        (Real.cos θ * y j.castSucc 0 - Real.sin θ * y j.castSucc 1) > 0
    rw [hlin]
    -- Compute `y j.succ - y j.castSucc` via `complexAdjacentSwap_ofReal_diffCoord`
    have hsw := complexAdjacentSwap_ofReal_diffCoord m i hi x₀
    have hre0 : ((y j.succ 0 - y j.castSucc 0 : ℝ) : ℂ) =
        complexAdjacentSwap m i hi (ofRealTuple m (diffCoord m x₀)) j 0 := by
      have := congrFun (congrFun hsw j) 0
      simpa [y, permEquivN, ofRealTuple, diffCoord] using this
    have hre1 : ((y j.succ 1 - y j.castSucc 1 : ℝ) : ℂ) =
        complexAdjacentSwap m i hi (ofRealTuple m (diffCoord m x₀)) j 1 := by
      have := congrFun (congrFun hsw j) 1
      simpa [y, permEquivN, ofRealTuple, diffCoord] using this
    have hd_val : ∀ k : Fin m, diffCoord m x₀ k =
        if k.1 = i.1 then ![0, 1, 0, 0] else ![1, 0, 0, 0] := hdiff_x₀
    by_cases hj0 : j.1 = i.1
    · have hc0 : y j.succ 0 - y j.castSucc 0 = 0 := by
        have := congrArg Complex.re hre0
        simpa [complexAdjacentSwap, hj0, ofRealTuple, hd_val] using this
      have hc1 : y j.succ 1 - y j.castSucc 1 = -1 := by
        have := congrArg Complex.re hre1
        simpa [complexAdjacentSwap, hj0, ofRealTuple, hd_val] using this
      rw [hc0, hc1]; linarith
    · by_cases hj1 : j.1 + 1 = i.1
      · have hc0 : y j.succ 0 - y j.castSucc 0 = 1 := by
          have := congrArg Complex.re hre0
          simpa [complexAdjacentSwap, hj0, hj1, ofRealTuple, hd_val] using this
        have hc1 : y j.succ 1 - y j.castSucc 1 = 1 := by
          have := congrArg Complex.re hre1
          simpa [complexAdjacentSwap, hj0, hj1, ofRealTuple, hd_val] using this
        rw [hc0, hc1]; linarith
      · by_cases hj2 : j.1 = i.1 + 1
        · have hne2 : ¬ (i.1 + 1 + 1 = i.1) := by omega
          have hc0 : y j.succ 0 - y j.castSucc 0 = 1 := by
            have := congrArg Complex.re hre0
            simpa [complexAdjacentSwap, hj0, hj1, hj2, hne2, ofRealTuple, hd_val] using this
          have hc1 : y j.succ 1 - y j.castSucc 1 = 1 := by
            have := congrArg Complex.re hre1
            simpa [complexAdjacentSwap, hj0, hj1, hj2, hne2, ofRealTuple, hd_val] using this
          rw [hc0, hc1]; linarith
        · have hc0 : y j.succ 0 - y j.castSucc 0 = 1 := by
            have := congrArg Complex.re hre0
            simpa [complexAdjacentSwap, hj0, hj1, hj2, ofRealTuple, hd_val] using this
          have hc1 : y j.succ 1 - y j.castSucc 1 = 0 := by
            have := congrArg Complex.re hre1
            simpa [complexAdjacentSwap, hj0, hj1, hj2, ofRealTuple, hd_val] using this
          rw [hc0, hc1]; linarith
  -- Map `Fin m → Fin 4 → ℂ` via Wick coordinate rotation `wickMap w j μ = if μ = 0 then I * w j 0 else w j μ`
  let wickMap : (Fin m → Fin 4 → ℂ) → (Fin m → Fin 4 → ℂ) :=
    fun w j μ ↦ if μ = 0 then Complex.I * w j 0 else w j μ
  have hwick_diff : Continuous wickMap ∧ Differentiable ℂ wickMap := by
    refine ⟨?_, ?_⟩
    · refine continuous_pi fun j ↦ continuous_pi fun μ ↦ ?_
      dsimp [wickMap]; split_ifs <;> fun_prop
    · refine differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_
      dsimp [wickMap]; split_ifs <;> fun_prop
  -- Cumulative-sum inverse `cumSite ξ : SpacetimeN (m + 1)` with `diffCoord m (cumSite ξ) = ξ`
  let cumSite : (Fin m → Spacetime4) → SpacetimeN (m + 1) :=
    fun ξ k μ ↦ ∑ j : Fin m, if j.1 < k.1 then ξ j μ else 0
  have hdiff_cumSite : ∀ (ξ : Fin m → Spacetime4), diffCoord m (cumSite ξ) = ξ := by
    intro ξ; ext j μ
    dsimp [diffCoord, cumSite]
    rw [← Finset.sum_sub_distrib]
    trans (∑ l : Fin m, if l = j then ξ l μ else 0)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : l.1 ≠ j.1 := Fin.val_ne_of_ne hlj
        by_cases hlt : l.1 < j.1
        · have h1 : l.1 < j.1 + 1 := by omega
          simp [hlt, h1, hlj]
        · have h1 : ¬ l.1 < j.1 + 1 := by omega
          simp [hlt, h1, hlj]
    · rw [Finset.sum_ite_eq' Finset.univ j (fun l ↦ ξ l μ)]
      simp only [Finset.mem_univ, ↓reduceIte]
  have hwick_cumSite : ∀ (ξ : Fin m → Spacetime4),
      wickDiff m (cumSite ξ) = wickMap (ofRealTuple m ξ) := by
    intro ξ; funext j μ
    have hd := congrFun (congrFun (hdiff_cumSite ξ) j) μ
    dsimp [diffCoord] at hd
    dsimp [wickDiff, wickMap, ofRealTuple]
    split_ifs with hμ
    · subst hμ; rw [hd]
    · rw [hd]
  have hwick_swap : ∀ (x : SpacetimeN (m + 1)),
      wickDiff m (permEquivN (m + 1) σ x) = complexAdjacentSwap m i hi (wickDiff m x) := by
    intro x
    have hre := complexAdjacentSwap_ofReal_diffCoord m i hi x
    have hfactor : ∀ (w : Fin m → Fin 4 → ℂ) (j : Fin m) (μ : Fin 4),
        complexAdjacentSwap m i hi (wickMap w) j μ =
          wickMap (complexAdjacentSwap m i hi w) j μ := by
      intro w j μ
      change complexAdjacentSwap m i hi (wickMap w) j μ =
        if μ = 0 then Complex.I * complexAdjacentSwap m i hi w j 0
        else complexAdjacentSwap m i hi w j μ
      unfold complexAdjacentSwap
      by_cases hμ : μ = 0
      · subst hμ; simp only [↓reduceIte]; split_ifs <;> simp [wickMap] <;> ring
      · simp only [hμ, ↓reduceIte]; split_ifs <;> simp [wickMap, hμ]
    have h1 : wickDiff m (permEquivN (m + 1) σ x) =
        wickMap (ofRealTuple m (diffCoord m (x ∘ ⇑(Equiv.swap i ⟨i.1 + 1, hi⟩)))) := by
      funext j μ
      by_cases hμ : μ = 0 <;> simp [wickDiff, wickMap, ofRealTuple, diffCoord, permEquivN, σ, hμ]
    have h2 : wickDiff m x = wickMap (ofRealTuple m (diffCoord m x)) := by
      funext j μ
      by_cases hμ : μ = 0 <;> simp [wickDiff, wickMap, ofRealTuple, diffCoord, hμ]
    rw [h1, h2, hre]
    funext j μ
    exact (hfactor _ j μ).symm
  let ξ₀ : Fin m → Spacetime4 := diffCoord m x₀
  let ζ₀ : Fin m → Fin 4 → ℂ := wickMap (ofRealTuple m ξ₀)
  have hζ₀_eq : ζ₀ = wickDiff m x₀ := by
    funext j μ
    by_cases hμ : μ = 0 <;> simp [ζ₀, ξ₀, wickMap, ofRealTuple, diffCoord, wickDiff, hμ]
  have hζ₀_mem : ζ₀ ∈ Ω := by
    rw [hζ₀_eq]
    refine ⟨?_, ?_⟩
    · rw [complexBoost01_imag_wickDiff]; exact wickDiff_mem_forwardTubeSet hR₁_x₀
    · rw [← hwick_swap, complexBoost01Act_neg_mul_I_wickDiff]
      exact wickDiff_mem_forwardTubeSet hR₂_x₀
  -- Open neighborhood of `ξ₀` where BOTH rotated configurations stay strictly time-ordered AND `wickMap w ∈ Ω`
  have hcont_cum : Continuous cumSite := by
    refine continuous_pi fun k ↦ continuous_pi fun μ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    split_ifs <;> fun_prop
  have hU_open : IsOpen {ξ : Fin m → Spacetime4 |
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) (euclidRot01 θ) (cumSite ξ)) j.succ 0 -
        (o4EquivN (m + 1) (euclidRot01 θ) (cumSite ξ)) j.castSucc 0) ∧
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ (cumSite ξ))) j.succ 0 -
        (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ (cumSite ξ))) j.castSucc 0)} := by
    have hV1 : IsOpen {x : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0} := by
      rw [show {x : SpacetimeN (m + 1) | ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0} =
          ⋂ j : Fin m, {x : SpacetimeN (m + 1) | 0 < x j.succ 0 - x j.castSucc 0} by ext; simp]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (by fun_prop)
    exact (hV1.preimage ((o4EquivN (m + 1) (euclidRot01 θ)).continuous.comp hcont_cum)).inter
      (hV1.preimage ((o4EquivN (m + 1) (rot01Angle θ)).continuous.comp
        ((permEquivN (m + 1) σ).continuous.comp hcont_cum)))
  have hξ₀_U : (∀ j : Fin m, 0 < (o4EquivN (m + 1) (euclidRot01 θ) (cumSite ξ₀)) j.succ 0 -
        (o4EquivN (m + 1) (euclidRot01 θ) (cumSite ξ₀)) j.castSucc 0) ∧
      (∀ j : Fin m, 0 < (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ (cumSite ξ₀))) j.succ 0 -
        (o4EquivN (m + 1) (rot01Angle θ) (permEquivN (m + 1) σ (cumSite ξ₀))) j.castSucc 0) := by
    -- `cumSite ξ₀` differs from `x₀` by a constant translation `x₀ 0`, so all differences coincide!
    have hshift_eq : ∀ k : Fin (m + 1), cumSite ξ₀ k = x₀ k - x₀ 0 := by
      intro k
      induction k using Fin.induction with
      | zero => ext μ; simp [cumSite]
      | succ k ih =>
        ext μ
        have hd : cumSite ξ₀ k.succ μ - cumSite ξ₀ k.castSucc μ = x₀ k.succ μ - x₀ k.castSucc μ := by
          have := congrFun (congrFun (hdiff_cumSite ξ₀) k) μ
          exact this
        have ih' := congrFun ih μ
        simp only [Pi.sub_apply] at ih' ⊢
        linarith
    have hlin_diff : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (a b : Fin (m + 1)),
        (o4EquivN (m + 1) R (cumSite ξ₀)) a - (o4EquivN (m + 1) R (cumSite ξ₀)) b =
        (o4EquivN (m + 1) R x₀) a - (o4EquivN (m + 1) R x₀) b := by
      intro R a b
      change o4Equiv4 R (cumSite ξ₀ a) - o4Equiv4 R (cumSite ξ₀ b) =
        o4Equiv4 R (x₀ a) - o4Equiv4 R (x₀ b)
      rw [hshift_eq a, hshift_eq b, map_sub, map_sub]
      abel
    constructor
    · intro j
      have heq := congrFun (hlin_diff (euclidRot01 θ) j.succ j.castSucc) 0
      simp only [Pi.sub_apply] at heq
      rw [heq]; exact hR₁_x₀ j
    · intro j
      have heq := congrFun (hlin_diff (rot01Angle θ) (σ j.succ) (σ j.castSucc)) 0
      simp only [Pi.sub_apply] at heq
      change 0 < (o4EquivN (m + 1) (rot01Angle θ) (cumSite ξ₀)) (σ j.succ) 0 -
          (o4EquivN (m + 1) (rot01Angle θ) (cumSite ξ₀)) (σ j.castSucc) 0
      rw [heq]; exact hR₂_x₀ j
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hU_open ξ₀ hξ₀_U
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp (hΩ_open.preimage hwick_diff.1) (ofRealTuple m ξ₀) hζ₀_mem
  let r_poly : ℝ := min r₁ r₂
  have hr_poly_pos : 0 < r_poly := lt_min hr₁_pos hr₂_pos
  -- Apply `holo_eq_zero_on_polydisk_of_real_zero` to `H ∘ wickMap` on polydisk of radius `r_poly` around `ξ₀`
  have hpoly_zero : ∀ w : Fin m → Fin 4 → ℂ,
      (∀ j μ, ‖w j μ - ((ξ₀ j μ : ℝ) : ℂ)‖ < r_poly) → H (wickMap w) = 0 := by
    refine holo_eq_zero_on_polydisk_of_real_zero ξ₀ hr_poly_pos (fun w ↦ H (wickMap w)) ?_ ?_
    · intro j₀ μ₀ w hw
      have hw_mem : w ∈ wickMap ⁻¹' Ω := by
        refine hr₂ ?_
        rw [Metric.mem_ball, dist_eq_norm]
        refine (pi_norm_lt_iff hr₂_pos).mpr fun j ↦ (pi_norm_lt_iff hr₂_pos).mpr fun μ ↦ ?_
        exact lt_of_lt_of_le (hw j μ) (min_le_right r₁ r₂)
      have hd_comp : DifferentiableAt ℂ (fun u ↦ H (wickMap u)) w :=
        (hH_diff.differentiableAt (hΩ_open.mem_nhds hw_mem)).comp w (hwick_diff.2 w)
      have hd_upd : DifferentiableAt ℂ
          (fun z : ℂ ↦ Function.update w j₀ (Function.update (w j₀) μ₀ z)) (w j₀ μ₀) := by
        refine (differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun μ ↦ ?_).differentiableAt
        by_cases hj : j = j₀
        · subst hj; by_cases hμ : μ = μ₀
          · subst hμ; simp only [Function.update_self]; exact differentiable_id
          · simp only [Function.update_self, Function.update_of_ne hμ]; exact differentiable_const _
        · simp only [Function.update_of_ne hj]; exact differentiable_const _
      have heq_pt : Function.update w j₀ (Function.update (w j₀) μ₀ (w j₀ μ₀)) = w := by
        simp
      rw [← heq_pt] at hd_comp
      exact hd_comp.comp (w j₀ μ₀) hd_upd
    · intro ξ hξ
      have hξ_mem : ξ ∈ Metric.ball ξ₀ r₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        refine (pi_norm_lt_iff hr₁_pos).mpr fun j ↦ (pi_norm_lt_iff hr₁_pos).mpr fun μ ↦ ?_
        simpa [Real.norm_eq_abs] using lt_of_lt_of_le (hξ j μ) (min_le_left r₁ r₂)
      have hord := hr₁ hξ_mem
      have hbr := wickDiff_o4_perm_eq_of_schwinger_bridge hT_holo.continuousOn hS_o4 hS_perm hBridge
        (euclidRot01 θ) (rot01Angle θ) σ (cumSite ξ) hord.1 hord.2
      dsimp [H]
      rw [← hwick_cumSite ξ, complexBoost01_imag_wickDiff, ← hwick_swap,
        complexBoost01Act_neg_mul_I_wickDiff, hbr, sub_self]
  -- Translate polydisk zero of `H ∘ wickMap` to open ball `Metric.ball ζ₀ r_poly` zero of `H`
  have hball_zero : ∀ w ∈ Metric.ball ζ₀ r_poly, H w = 0 := by
    intro w hw
    let w' : Fin m → Fin 4 → ℂ := fun j μ ↦ if μ = 0 then (-Complex.I) * w j 0 else w j μ
    have hwm : wickMap w' = w := by
      ext j μ; dsimp [wickMap, w']
      split_ifs with hμ
      · subst hμ; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      · rfl
    rw [← hwm]
    refine hpoly_zero w' fun j μ ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hcoord : ‖w j μ - ζ₀ j μ‖ < r_poly :=
      lt_of_le_of_lt ((norm_le_pi_norm (w j - ζ₀ j) μ).trans (norm_le_pi_norm (w - ζ₀) j)) hw
    dsimp [w', ζ₀, wickMap, ofRealTuple] at hcoord ⊢
    split_ifs with hμ
    · subst hμ
      have heq : (-Complex.I) * w j 0 - (ξ₀ j 0 : ℂ) = (-Complex.I) * (w j 0 - Complex.I * (ξ₀ j 0 : ℂ)) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
      simpa only [↓reduceIte] using hcoord
    · simpa only [hμ, ↓reduceIte] using hcoord
  -- 1D complex-segment identity on convex open `Ω` from `ζ₀` to `ζ`
  let seg : ℂ → Fin m → Fin 4 → ℂ := fun z ↦ (1 - z) • ζ₀ + z • ζ
  have hseg_cont : Continuous seg := by dsimp [seg]; fun_prop
  have hseg_diff : Differentiable ℂ seg := by dsimp [seg]; fun_prop
  let U_seg : Set ℂ := seg ⁻¹' Ω
  have hU_seg_open : IsOpen U_seg := hΩ_open.preimage hseg_cont
  have hIcc_sub : (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (0 : ℝ) 1 ⊆ U_seg := by
    rintro _ ⟨t, ht, rfl⟩
    change (1 - (t : ℂ)) • ζ₀ + (t : ℂ) • ζ ∈ Ω
    have hsm : (1 - (t : ℂ)) • ζ₀ + (t : ℂ) • ζ = (1 - t) • ζ₀ + t • ζ := by
      ext j μ; simp [Complex.real_smul]
    rw [hsm]
    exact hΩ_conv hζ₀_mem hζ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hcomp_Icc : IsCompact ((fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hrect_ex : ∃ δ : ℝ, 0 < δ ∧
      {z : ℂ | -δ < z.re ∧ z.re < 1 + δ ∧ |z.im| < δ} ⊆ U_seg := by
    obtain ⟨δ, hδ_pos, hthick⟩ := hcomp_Icc.exists_thickening_subset_open hU_seg_open hIcc_sub
    refine ⟨δ / 2, half_pos hδ_pos, fun z hz ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    let t₀ : ℝ := min 1 (max 0 z.re)
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    refine ⟨(t₀ : ℂ), ⟨t₀, ht₀, rfl⟩, ?_⟩
    have hre_abs : |z.re - t₀| < δ / 2 := by
      dsimp [t₀]
      by_cases h0 : z.re < 0
      · rw [max_eq_left h0.le, min_eq_right zero_le_one, sub_zero, abs_of_neg h0]; linarith [hz.1]
      · replace h0 : 0 ≤ z.re := not_lt.mp h0
        rw [max_eq_right h0]
        by_cases h1 : z.re ≤ 1
        · rw [min_eq_right h1, sub_self, abs_zero]; exact half_pos hδ_pos
        · replace h1 : 1 < z.re := not_le.mp h1
          rw [min_eq_left h1.le, abs_of_pos (by linarith)]; linarith [hz.2.1]
    have hnorm : ‖z - (t₀ : ℂ)‖ ≤ |z.re - t₀| + |z.im| := by
      have hdecomp : z - (t₀ : ℂ) = ((z.re - t₀ : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdecomp]
      calc ‖((z.re - t₀ : ℝ) : ℂ) + Complex.I * (z.im : ℂ)‖
          ≤ ‖((z.re - t₀ : ℝ) : ℂ)‖ + ‖Complex.I * (z.im : ℂ)‖ := norm_add_le _ _
        _ = |z.re - t₀| + |z.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    rw [dist_eq_norm]
    linarith [hz.2.2]
  obtain ⟨δ, hδ_pos, hrect_sub⟩ := hrect_ex
  let Rect : Set ℂ := {z : ℂ | -δ < z.re ∧ z.re < 1 + δ ∧ |z.im| < δ}
  have hRect_open : IsOpen Rect := by
    have h1 : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 1 + δ} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | |z.im| < δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter h3)
  have hRect_conv : Convex ℝ Rect := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
    have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hz₂.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hz₁.1, hz₂.1, ha_pos, hb, hab, hδ_pos]
    · rw [hre]
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hz₂.2.1
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hz₁.2.1, hz₂.2.1, ha_pos, hb, hab, hδ_pos]
    · rw [him]
      have h1 : |a * z₁.im + b * z₂.im| ≤ a * |z₁.im| + b * |z₂.im| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_add] at hab; subst hab; simpa using hz₂.2.2
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [hz₁.2.2, hz₂.2.2, ha_pos, hb, hab, h1]
  have hg_anal : AnalyticOnNhd ℂ (fun z : ℂ ↦ H (seg z)) Rect :=
    (hH_diff.comp hseg_diff.differentiableOn hrect_sub).analyticOnNhd hRect_open
  have h0_mem : (0 : ℂ) ∈ Rect := ⟨by simp [hδ_pos], by simp; linarith, by simp [hδ_pos]⟩
  have h1_mem : (1 : ℂ) ∈ Rect := ⟨by simp; linarith, by simp [hδ_pos], by simp [hδ_pos]⟩
  have hg_ev0 : (fun z : ℂ ↦ H (seg z)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hpre : seg ⁻¹' Metric.ball ζ₀ r_poly ∈ 𝓝 (0 : ℂ) := by
      refine hseg_cont.continuousAt.preimage_mem_nhds ?_
      have hs0 : seg 0 = ζ₀ := by simp [seg]
      rw [hs0]; exact Metric.ball_mem_nhds ζ₀ hr_poly_pos
    exact Filter.eventually_of_mem hpre fun z hz ↦ hball_zero (seg z) hz
  have hg_zero : (fun z : ℂ ↦ H (seg z)) 1 = 0 :=
    hg_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hRect_conv.isPreconnected h0_mem hg_ev0 h1_mem
  dsimp only at hg_zero
  have hs1 : seg 1 = ζ := by simp [seg]
  rw [hs1] at hg_zero
  exact sub_eq_zero.mp hg_zero

private def timeSlot1Vec : SpacetimeN 2 :=
  fun k μ ↦ if k = 1 ∧ μ = 0 then 1 else 0

private lemma norm_timeSlot1Vec_le : ‖timeSlot1Vec‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro μ
  dsimp [timeSlot1Vec]
  split_ifs <;> norm_num

private def SpacelikeVanish2 (G : SchwartzMap (SpacetimeN 2) ℂ) : Prop :=
  ∀ x : SpacetimeN 2, 0 ≤ minkowskiSq4 (x 1 - x 0) → G x = 0

private lemma spacelikeVanish2_lineDeriv {G : SchwartzMap (SpacetimeN 2) ℂ}
    (hG : SpacelikeVanish2 G) :
    SpacelikeVanish2 (LineDeriv.lineDerivOp timeSlot1Vec G) := by
  intro x hx
  let v : Spacetime4 := x 1 - x 0
  let σ : ℝ := if 0 ≤ v 0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_v0 : 0 ≤ σ * v 0 := by
    dsimp [σ]
    split_ifs with h
    · linarith
    · linarith
  let γ : ℝ → SpacetimeN 2 := fun t ↦ x + (t * σ) • timeSlot1Vec
  have hγ_zero : ∀ t ∈ Set.Ici (0 : ℝ), G (γ t) = 0 := by
    intro t ht
    refine hG (γ t) ?_
    have hdiff : γ t 1 - γ t 0 = ![v 0 + t * σ, v 1, v 2, v 3] := by
      ext μ
      fin_cases μ <;> simp [γ, timeSlot1Vec, v]; ring
    rw [hdiff]
    unfold minkowskiSq4 at hx ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    have ht0 : 0 ≤ t := ht
    have h1 : (v 0 + t * σ) ^ 2 = (v 0) ^ 2 + 2 * t * (σ * v 0) + t ^ 2 * σ ^ 2 := by ring
    rw [h1, hσ_sq]
    nlinarith [mul_nonneg ht0 hσ_v0, sq_nonneg t]
  have hderiv_path : HasDerivAt (fun t : ℝ ↦ G (γ t))
      (σ • (LineDeriv.lineDerivOp timeSlot1Vec G x)) 0 := by
    have hγ' : HasDerivAt γ (σ • timeSlot1Vec) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t * σ) • timeSlot1Vec) (σ • timeSlot1Vec) 0 := by
        simpa [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const σ).smul_const timeSlot1Vec
      simpa [γ, zero_mul, zero_smul, add_zero] using hlin.const_add x
    have hG' : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by
      simpa [γ] using G.hasFDerivAt x
    have hcomp := hG'.comp_hasDerivAt 0 hγ'
    have hval : (fderiv ℝ G x) (σ • timeSlot1Vec) = σ • (LineDeriv.lineDerivOp timeSlot1Vec G x) := by
      rw [map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hval] at hcomp
    exact hcomp
  let u_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hu_pos : ∀ k : ℕ, 0 < u_seq k := fun k ↦ by dsimp [u_seq]; positivity
  have hu_tend : Tendsto u_seq atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [u_seq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Filter.Eventually.of_forall fun k ↦ (hu_pos k).ne')
  have hslope_tend := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_path).comp hu_tend
  have hslope_zero : ((fun t : ℝ ↦ t⁻¹ • (G (γ (0 + t)) - G (γ 0))) ∘ u_seq) = fun _ ↦ 0 := by
    funext k
    dsimp only [Function.comp_apply]
    rw [zero_add, hγ_zero (u_seq k) (hu_pos k).le, hγ_zero 0 (le_rfl : (0 : ℝ) ≤ 0), sub_self, smul_zero]
  rw [hslope_zero] at hslope_tend
  have heq : σ • (LineDeriv.lineDerivOp timeSlot1Vec G x) = 0 :=
    tendsto_nhds_unique hslope_tend tendsto_const_nhds
  exact (smul_eq_zero.mp heq).resolve_left hσ_ne

private lemma spacelikeVanish2_flat_bound (N : ℕ) :
    ∀ (G : SchwartzMap (SpacetimeN 2) ℂ), SpacelikeVanish2 G →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : SpacetimeN 2,
        minkowskiSq4 (x 1 - x 0) < 0 →
        Real.sqrt (-minkowskiSq4 (x 1 - x 0)) ≤ 1 →
        (1 + ‖x‖) ^ 9 * ‖G x‖ ≤ C * (Real.sqrt (-minkowskiSq4 (x 1 - x 0))) ^ N := by
  induction N with
  | zero =>
    intro G _
    let C₀ : ℝ := (2 : ℝ) ^ 9 *
      (Finset.Iic ((9, 0) : ℕ × ℕ)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) G
    have hC₀_nn : 0 ≤ C₀ := by positivity
    refine ⟨C₀, hC₀_nn, fun x _ _ ↦ ?_⟩
    rw [pow_zero, mul_one]
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (9, 0))
      (k := 9) (n := 0) le_rfl le_rfl G x
    rwa [norm_iteratedFDeriv_zero] at h
  | succ N ih =>
    intro G hG
    let G' : SchwartzMap (SpacetimeN 2) ℂ := LineDeriv.lineDerivOp timeSlot1Vec G
    have hG' : SpacelikeVanish2 G' := spacelikeVanish2_lineDeriv hG
    obtain ⟨C', hC'_nn, hC'⟩ := ih G' hG'
    refine ⟨(2 : ℝ) ^ 9 * C', by positivity, fun x hsp hr_le1 ↦ ?_⟩
    let v : Spacetime4 := x 1 - x 0
    let r : ℝ := Real.sqrt (-minkowskiSq4 v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
    have hr_sq : r ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 - (v 0) ^ 2 := by
      have h1 : r ^ 2 = -minkowskiSq4 v := Real.sq_sqrt (neg_pos.mpr hsp).le
      unfold minkowskiSq4 at h1
      linarith
    let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
    have hs_sq : s ^ 2 = (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := Real.sq_sqrt (by positivity)
    have hs_ge_r : r ≤ s := by
      have hle : r ^ 2 ≤ s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_nonneg (v 0)]
      have h := sq_le_sq.mp hle
      rwa [abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    have habs_lt_s : |v 0| < s := by
      have hlt : (v 0) ^ 2 < s ^ 2 := by nlinarith [hr_sq, hs_sq, sq_pos_of_pos hr_pos]
      have h := sq_lt_sq.mp hlt
      rwa [abs_of_pos (lt_of_lt_of_le hr_pos hs_ge_r)] at h
    let σ : ℝ := if 0 ≤ v 0 then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hv0_eq : v 0 * σ = |v 0| := by
      dsimp [σ]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    let t₀ : ℝ := s - |v 0|
    have ht₀_pos : 0 < t₀ := sub_pos.mpr habs_lt_s
    have ht₀_le_r : t₀ ≤ r := by
      have hprod : t₀ * (s + |v 0|) = r ^ 2 := by
        dsimp [t₀]
        have hv0_sq : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
        nlinarith [hr_sq, hs_sq, hv0_sq]
      have hsum_ge : r ≤ s + |v 0| := by linarith [hs_ge_r, abs_nonneg (v 0)]
      nlinarith [ht₀_pos, hr_pos]
    let γ : ℝ → SpacetimeN 2 := fun t ↦ x + (t * σ) • timeSlot1Vec
    have hγ_diff_vec : ∀ t : ℝ, γ t 1 - γ t 0 = ![v 0 + t * σ, v 1, v 2, v 3] := by
      intro t; ext μ; fin_cases μ <;> simp [γ, timeSlot1Vec, v]; ring
    have hγ_t₀_cone : minkowskiSq4 (γ t₀ 1 - γ t₀ 0) = 0 := by
      rw [hγ_diff_vec t₀]
      unfold minkowskiSq4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      have hsum_sq : (v 0 + t₀ * σ) ^ 2 = s ^ 2 := by
        have h1 : (v 0 + t₀ * σ) * σ = s := by
          calc (v 0 + t₀ * σ) * σ = v 0 * σ + t₀ * σ ^ 2 := by ring
            _ = |v 0| + (s - |v 0|) * 1 := by rw [hv0_eq, hσ_sq]
            _ = s := by ring
        calc (v 0 + t₀ * σ) ^ 2 = (v 0 + t₀ * σ) ^ 2 * σ ^ 2 := by rw [hσ_sq, mul_one]
          _ = ((v 0 + t₀ * σ) * σ) ^ 2 := by ring
          _ = s ^ 2 := by rw [h1]
      linarith [hs_sq, hsum_sq]
    have hG_t₀ : G (γ t₀) = 0 := hG (γ t₀) (by linarith [hγ_t₀_cone])
    let M_bnd : ℝ := ((2 : ℝ) ^ 9 * C' * r ^ N) / (1 + ‖x‖) ^ 9
    have hderiv_γ : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ G (γ u)) (σ • G' (γ t)) t := by
      intro t
      have hγ' : HasDerivAt γ (σ • timeSlot1Vec) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ (u * σ) • timeSlot1Vec) (σ • timeSlot1Vec) t := by
          simpa [one_mul] using ((hasDerivAt_id t).mul_const σ).smul_const timeSlot1Vec
        simpa [γ] using hlin.const_add x
      have hcomp := (G.hasFDerivAt (γ t)).comp_hasDerivAt t hγ'
      have hval : (fderiv ℝ G (γ t)) (σ • timeSlot1Vec) = σ • G' (γ t) := by
        rw [map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rw [hval] at hcomp
      exact hcomp
    have hnorm_le : ∀ t ∈ Set.Icc (0 : ℝ) t₀, ‖σ • G' (γ t)‖ ≤ M_bnd := by
      intro t ht
      rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      by_cases hlt : t < t₀
      · have hmsq_t : minkowskiSq4 (γ t 1 - γ t 0) = (|v 0| + t) ^ 2 - s ^ 2 := by
          rw [hγ_diff_vec t]
          unfold minkowskiSq4
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
          have h1 : (v 0 + t * σ) ^ 2 = (|v 0| + t) ^ 2 := by
            have h2 : (v 0 + t * σ) * σ = |v 0| + t := by
              calc (v 0 + t * σ) * σ = v 0 * σ + t * σ ^ 2 := by ring
                _ = |v 0| + t := by rw [hv0_eq, hσ_sq, mul_one]
            calc (v 0 + t * σ) ^ 2 = (v 0 + t * σ) ^ 2 * σ ^ 2 := by rw [hσ_sq, mul_one]
              _ = ((v 0 + t * σ) * σ) ^ 2 := by ring
              _ = (|v 0| + t) ^ 2 := by rw [h2]
          linarith [hs_sq, h1]
        have hsp_t : minkowskiSq4 (γ t 1 - γ t 0) < 0 := by
          rw [hmsq_t]
          have hsum_lt : |v 0| + t < s := by dsimp [t₀] at hlt; linarith
          have hsum_nn : 0 ≤ |v 0| + t := add_nonneg (abs_nonneg _) ht.1
          nlinarith
        have hr_t_le : Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0)) ≤ r := by
          apply Real.sqrt_le_sqrt
          rw [hmsq_t]
          have hv0_sq : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
          have hmsq_v : minkowskiSq4 v = (v 0) ^ 2 - s ^ 2 := by
            unfold minkowskiSq4; linarith [hs_sq]
          rw [hmsq_v]
          nlinarith [hv0_sq, ht.1, abs_nonneg (v 0)]
        have hnorm_x : 1 + ‖x‖ ≤ 2 * (1 + ‖γ t‖) := by
          have htri : ‖x‖ ≤ ‖γ t‖ + ‖(t * σ) • timeSlot1Vec‖ := by
            have hx_eq : x = γ t - (t * σ) • timeSlot1Vec := by simp [γ]
            rw [hx_eq]
            exact norm_sub_le _ _
          have hsmul_le : ‖(t * σ) • timeSlot1Vec‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, mul_one, abs_of_nonneg ht.1]
            calc t * ‖timeSlot1Vec‖ ≤ 1 * 1 :=
                  mul_le_mul (ht.2.trans (ht₀_le_r.trans hr_le1)) norm_timeSlot1Vec_le
                    (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          linarith [norm_nonneg (γ t)]
        have hpow9 : (1 + ‖x‖) ^ 9 ≤ (2 : ℝ) ^ 9 * (1 + ‖γ t‖) ^ 9 := by
          calc (1 + ‖x‖) ^ 9 ≤ (2 * (1 + ‖γ t‖)) ^ 9 :=
                pow_le_pow_left₀ (by positivity) hnorm_x 9
            _ = (2 : ℝ) ^ 9 * (1 + ‖γ t‖) ^ 9 := mul_pow 2 _ 9
        have hih := hC' (γ t) hsp_t (hr_t_le.trans hr_le1)
        have hpowN : (Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0))) ^ N ≤ r ^ N :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_t_le N
        have hprod : (1 + ‖x‖) ^ 9 * ‖G' (γ t)‖ ≤ (2 : ℝ) ^ 9 * C' * r ^ N := by
          calc (1 + ‖x‖) ^ 9 * ‖G' (γ t)‖
              ≤ (2 : ℝ) ^ 9 * ((1 + ‖γ t‖) ^ 9 * ‖G' (γ t)‖) := by
                have := mul_le_mul_of_nonneg_right hpow9 (norm_nonneg (G' (γ t)))
                linarith
            _ ≤ (2 : ℝ) ^ 9 * (C' * (Real.sqrt (-minkowskiSq4 (γ t 1 - γ t 0))) ^ N) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ ≤ (2 : ℝ) ^ 9 * (C' * r ^ N) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpowN hC'_nn) (by positivity)
            _ = (2 : ℝ) ^ 9 * C' * r ^ N := by ring
        exact (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖) ^ 9)).mpr (by linarith [hprod])
      · have hteq : t = t₀ := le_antisymm ht.2 (not_lt.mp hlt)
        subst hteq
        rw [hG' (γ t₀) (by linarith [hγ_t₀_cone]), norm_zero]
        dsimp [M_bnd]
        positivity
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ G (γ u)) (f' := fun u : ℝ ↦ σ • G' (γ u))
      (s := Set.Icc 0 t₀) (fun u _ ↦ (hderiv_γ u).hasDerivWithinAt)
      hnorm_le (convex_Icc 0 t₀) (Set.left_mem_Icc.mpr ht₀_pos.le)
      (Set.right_mem_Icc.mpr ht₀_pos.le)
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hG_t₀, hγ0, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero,
      abs_of_pos ht₀_pos] at hmvt
    have hmul := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ (1 + ‖x‖) ^ 9)
    have hrhs : (1 + ‖x‖) ^ 9 * (M_bnd * t₀) = ((2 : ℝ) ^ 9 * C' * r ^ N) * t₀ := by
      dsimp [M_bnd]
      have hpos : ((1 + ‖x‖) ^ 9 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hrhs] at hmul
    calc (1 + ‖x‖) ^ 9 * ‖G x‖ ≤ ((2 : ℝ) ^ 9 * C' * r ^ N) * t₀ := hmul
      _ ≤ ((2 : ℝ) ^ 9 * C' * r ^ N) * r :=
          mul_le_mul_of_nonneg_left ht₀_le_r (by positivity)
      _ = ((2 : ℝ) ^ 9 * C') * r ^ (N + 1) := by ring

/-- **WB9a (UNCONDITIONAL 2-POINT SPACELIKE LOCALITY WITHOUT `TemperedConeKernel4D`):**
    For ANY holomorphic `T` on `ForwardTubeSet 1` with `HasTubePolyBound 1 T` bridging an
    `O(4)`-invariant off-diagonal Schwinger functional `S`, its boundary distribution
    `tubeBoundaryWightman` satisfies full 2-point spacelike local commutativity
    `hWightman_locality` — with ZERO Fourier–Laplace cone-measure assumption! -/
theorem wightman_twoPoint_locality_of_tubePolyBound
    {S : OffDiagSchwartzSubmodule 2 →ₗ[ℂ] ℂ}
    (T : (Fin 1 → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet 1))
    (hT_poly : HasTubePolyBound 1 T)
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      S (offDiagO4N 2 R F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule 2,
      (∀ x : SpacetimeN 2, F.1 x ≠ 0 → ∀ j : Fin 1, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN 2, F.1 x * T (wickDiff 1 x))
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (i : Fin 2) (hi : i.1 + 1 < 2) (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hF : ∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) :
    tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ (schwartzPermN 2 (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
      tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ F := by
  have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
  subst hi0
  have hi1 : (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 := rfl
  have hswap : Equiv.swap (0 : Fin 2) ⟨(0 : Fin 2).1 + 1, hi⟩ = Equiv.swap (0 : Fin 2) 1 := rfl
  rw [hswap]
  have hT_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) {ζ : Fin 1 → Fin 4 → ℂ},
      ζ ∈ ForwardTubeSet 1 → T (lorentzTubeAct 1 Λ ζ) = T ζ :=
    fun Λ _ hζ ↦ tubeFn_lorentz_of_schwinger_bridge hT_holo hS_o4 hBridge Λ hζ
  let η₁ : Spacetime4 := ![1, 0, 0, 0]
  have hη₁ : η₁ ∈ ForwardCone4D := ⟨by simp [η₁], by simp [η₁, minkowskiSq4]⟩
  have hL := tubeBoundaryWightman_boundary_all T hT_holo hT_poly η₀ hη₀ η₁ hη₁
    (schwartzPermN 2 (Equiv.swap 0 1) F)
  have hR := tubeBoundaryWightman_boundary_all T hT_holo hT_poly η₀ hη₀ η₁ hη₁ F
  -- Rewrite swapped integral via `permEquivN 2 (Equiv.swap 0 1)`
  have hF_vanish : SpacelikeVanish2 F := by
    intro x hx; by_contra hne
    have hsp : minkowskiSq4 (x 0 - x 1) < 0 := hF x hne
    have hsymm : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by
      unfold minkowskiSq4; simp; ring
    linarith
  obtain ⟨C, M, p, hC, hB⟩ := hT_poly
  obtain ⟨C_flat, hC_flat_nn, hC_flat⟩ := spacelikeVanish2_flat_bound (2 * (p + M)) F hF_vanish
  let C_big : ℝ := (2 : ℝ) ^ (9 + 2 * M) *
    (Finset.Iic ((9 + 2 * M, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) F
  have hC_big_nn : 0 ≤ C_big := by dsimp [C_big]; positivity
  let C_geo : ℝ := Real.sqrt (C_flat * C_big)
  have hC_geo_nn : 0 ≤ C_geo := Real.sqrt_nonneg _
  let C_ge1 : ℝ := (2 : ℝ) ^ (9 + M) *
    (Finset.Iic ((9 + M, 0) : ℕ × ℕ)).sup
      (schwartzSeminormFamily ℂ (SpacetimeN 2) ℂ) F
  have hC_ge1_nn : 0 ≤ C_ge1 := by dsimp [C_ge1]; positivity
  let C_dom : ℝ := 2 * C * (16 : ℝ) ^ M * (C_geo + C_ge1)
  let dom : SpacetimeN 2 → ℝ := fun x ↦ C_dom * (1 + ‖x‖) ^ (-(9 : ℝ))
  have hdom_int : Integrable dom (volume : Measure (SpacetimeN 2)) := by
    refine (integrable_one_add_norm ?_).const_mul C_dom
    have hfr : Module.finrank ℝ (SpacetimeN 2) = 8 := by
      simp [SpacetimeN, Spacetime4, Module.finrank_pi_fintype]
    rw [hfr]; norm_num
  have hpt_bound : ∀ (x : SpacetimeN 2) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (sgn : ℝ) (hsgn : sgn ^ 2 = 1),
      ‖F x * T (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
        Complex.I * ((ε * η₁ μ : ℝ) : ℂ))‖ ≤ (C_dom / 2) * (1 + ‖x‖) ^ (-(9 : ℝ)) := by
    intro x ε hε hε1 sgn hsgn
    by_cases hFx : F x = 0
    · rw [hFx, zero_mul, norm_zero]
      exact mul_nonneg (by dsimp [C_dom]; positivity) (Real.rpow_nonneg (by positivity) _)
    · have hsp0 : minkowskiSq4 (x 0 - x 1) < 0 := hF x hFx
      have hsp : minkowskiSq4 (x 1 - x 0) < 0 := by
        have : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by
          unfold minkowskiSq4; simp; ring
        linarith
      let v : Spacetime4 := sgn • (x 1 - x 0)
      have hv_sq : minkowskiSq4 v = minkowskiSq4 (x 1 - x 0) := by
        unfold minkowskiSq4; dsimp [v]
        linear_combination ((x 1 0 - x 0 0) ^ 2 - (x 1 1 - x 0 1) ^ 2 -
          (x 1 2 - x 0 2) ^ 2 - (x 1 3 - x 0 3) ^ 2) * hsgn
      have hv_sp : minkowskiSq4 v < 0 := by rw [hv_sq]; exact hsp
      have hbhw := tubeFn1_spacelike_bhw hT_holo hT_lorentz hv_sp hε
      dsimp only at hbhw
      let r : ℝ := Real.sqrt (-minkowskiSq4 v)
      let s : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
      let a : ℝ := ε * (s / r)
      let b : ℝ := -(ε * (v 0 / r))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hv_sp)
      have hr_eq : r = Real.sqrt (-minkowskiSq4 (x 1 - x 0)) := by dsimp [r]; rw [hv_sq]
      let ζ_r : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![(-b : ℂ) + Complex.I * (r : ℂ), (-a : ℂ), 0, 0]
      have hζ_mem : ζ_r ∈ ForwardTubeSet 1 := by
        intro j; fin_cases j
        have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
        rw [him]
        exact ⟨by simp [hr_pos], by rw [minkowskiSq4_time_axis]; exact pow_pos hr_pos 2⟩
      have hgap_r : coneGap4D (imVec4 (ζ_r 0)) = r := by
        have him : imVec4 (ζ_r 0) = ![r, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ_r, imVec4]
        rw [him]; simp [coneGap4D]
      have hsgn_abs : |sgn| = 1 := by
        have h1 : |sgn| ^ 2 = 1 := by rw [sq_abs]; exact hsgn
        nlinarith [abs_nonneg sgn]
      have hv_norm : ∀ μ : Fin 4, |v μ| ≤ 2 * ‖x‖ := by
        intro μ
        change |sgn * (x 1 μ - x 0 μ)| ≤ 2 * ‖x‖
        rw [abs_mul, hsgn_abs, one_mul]
        have h1 : |x 1 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 1) μ).trans (norm_le_pi_norm x 1)
        have h0 : |x 0 μ| ≤ ‖x‖ := (norm_le_pi_norm (x 0) μ).trans (norm_le_pi_norm x 0)
        exact (abs_sub _ _).trans (by linarith)
      have hs_le : s ≤ 4 * ‖x‖ := by
        have h1 := hv_norm 1; have h2 := hv_norm 2; have h3 := hv_norm 3
        have hsq : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
          have q1 : (v 1) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_abs (v 1), abs_nonneg (v 1), norm_nonneg x, h1]
          have q2 : (v 2) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_abs (v 2), abs_nonneg (v 2), norm_nonneg x, h2]
          have q3 : (v 3) ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_abs (v 3), abs_nonneg (v 3), norm_nonneg x, h3]
          nlinarith [sq_nonneg ‖x‖]
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      have hr_le : r ≤ 4 * ‖x‖ := by
        have hsq : -minkowskiSq4 v ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
          unfold minkowskiSq4; linarith [sq_nonneg (v 0)]
        exact (Real.sqrt_le_sqrt hsq).trans hs_le
      have hζ_norm : 1 + ‖ζ_r 0‖ ≤ 8 * (1 + ‖x‖) * (1 + r⁻¹) := by
        have hle : ‖ζ_r 0‖ ≤ 4 * ‖x‖ + 4 * ‖x‖ * r⁻¹ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro μ; fin_cases μ
          · dsimp [ζ_r]
            calc ‖(-b : ℂ) + Complex.I * (r : ℂ)‖
                ≤ ‖(-b : ℂ)‖ + ‖Complex.I * (r : ℂ)‖ := norm_add_le _ _
              _ = |b| + r := by
                  rw [norm_neg, Complex.norm_real, norm_mul, Complex.norm_I, one_mul,
                    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
              _ ≤ 4 * ‖x‖ * r⁻¹ + 4 * ‖x‖ := by
                  have hb_le : |b| ≤ 2 * ‖x‖ * r⁻¹ := by
                    dsimp [b]
                    rw [abs_neg, abs_mul, abs_of_pos hε, abs_div, abs_of_pos hr_pos, div_eq_mul_inv]
                    calc ε * (|v 0| * r⁻¹) ≤ 1 * (2 * ‖x‖ * r⁻¹) :=
                          mul_le_mul hε1 (mul_le_mul_of_nonneg_right (hv_norm 0) (inv_nonneg.mpr hr_pos.le))
                            (by positivity) zero_le_one
                      _ = 2 * ‖x‖ * r⁻¹ := one_mul _
                  nlinarith [norm_nonneg x, inv_nonneg.mpr hr_pos.le, hb_le, hr_le]
              _ = 4 * ‖x‖ + 4 * ‖x‖ * r⁻¹ := by ring
          · dsimp [ζ_r]
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
            have ha_le : |a| ≤ 4 * ‖x‖ * r⁻¹ := by
              dsimp [a]
              rw [abs_mul, abs_of_pos hε, abs_div, abs_of_pos hr_pos, abs_of_nonneg (Real.sqrt_nonneg _),
                div_eq_mul_inv]
              calc ε * (s * r⁻¹) ≤ 1 * (4 * ‖x‖ * r⁻¹) :=
                    mul_le_mul hε1 (mul_le_mul_of_nonneg_right hs_le (inv_nonneg.mpr hr_pos.le))
                      (by positivity) zero_le_one
                _ = 4 * ‖x‖ * r⁻¹ := one_mul _
            linarith [norm_nonneg x]
          · change ‖(0 : ℂ)‖ ≤ 4 * ‖x‖ + 4 * ‖x‖ * r⁻¹
            rw [norm_zero]
            exact add_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))
              (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg x)) (inv_nonneg.mpr hr_pos.le))
          · change ‖(0 : ℂ)‖ ≤ 4 * ‖x‖ + 4 * ‖x‖ * r⁻¹
            rw [norm_zero]
            exact add_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))
              (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg x)) (inv_nonneg.mpr hr_pos.le))
        nlinarith [norm_nonneg x, inv_nonneg.mpr hr_pos.le]
      have hT_r := hB ζ_r hζ_mem
      rw [Fin.prod_univ_one, Fin.prod_univ_one, hgap_r, zpow_neg, zpow_natCast] at hT_r
      have harg_eq : (fun (_ : Fin 1) μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) +
          Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) =
          (fun _ μ ↦ (v μ : ℂ) + Complex.I * ((ε * (![1, 0, 0, 0] : Spacetime4) μ : ℝ) : ℂ)) := rfl
      rw [harg_eq, hbhw, norm_mul]
      have h1x_pos : 0 < 1 + ‖x‖ := by positivity
      have hC16_nn : 0 ≤ C * (16 : ℝ) ^ M := mul_nonneg hC (by positivity)
      by_cases hr1 : r ≤ 1
      · have hinv_le : 1 + r⁻¹ ≤ 2 * r⁻¹ := by
          have : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr1
          linarith
        have h1ζ_le : 1 + ‖ζ_r 0‖ ≤ 16 * (1 + ‖x‖) * r⁻¹ := by
          calc 1 + ‖ζ_r 0‖ ≤ 8 * (1 + ‖x‖) * (1 + r⁻¹) := hζ_norm
            _ ≤ 8 * (1 + ‖x‖) * (2 * r⁻¹) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = 16 * (1 + ‖x‖) * r⁻¹ := by ring
        have hpow_le : (1 + ‖ζ_r 0‖) ^ M ≤ (16 : ℝ) ^ M * (1 + ‖x‖) ^ M * (r ^ M)⁻¹ := by
          calc (1 + ‖ζ_r 0‖) ^ M
              ≤ (16 * (1 + ‖x‖) * r⁻¹) ^ M := pow_le_pow_left₀ (by positivity) h1ζ_le M
            _ = (16 : ℝ) ^ M * (1 + ‖x‖) ^ M * (r ^ M)⁻¹ := by rw [mul_pow, mul_pow, inv_pow]
        have hflat := hC_flat x hsp (hr_eq ▸ hr1)
        rw [← hr_eq] at hflat
        have hbig : (1 + ‖x‖) ^ (9 + 2 * M) * ‖F x‖ ≤ C_big :=
          norm_schwartz_mul_one_add_pow_le (9 + 2 * M) F x
        have hgeo_sq : ((1 + ‖x‖) ^ (9 + M) * ‖F x‖) ^ 2 ≤ (C_geo * r ^ (p + M)) ^ 2 := by
          have hmul : ((1 + ‖x‖) ^ 9 * ‖F x‖) * ((1 + ‖x‖) ^ (9 + 2 * M) * ‖F x‖) ≤
              (C_flat * r ^ (2 * (p + M))) * C_big :=
            mul_le_mul hflat hbig (by positivity) (by positivity)
          have hL_eq : ((1 + ‖x‖) ^ 9 * ‖F x‖) * ((1 + ‖x‖) ^ (9 + 2 * M) * ‖F x‖) =
              ((1 + ‖x‖) ^ (9 + M) * ‖F x‖) ^ 2 := by
            have hpow : (1 + ‖x‖) ^ 9 * (1 + ‖x‖) ^ (9 + 2 * M) = ((1 + ‖x‖) ^ (9 + M)) ^ 2 := by
              rw [← pow_add, ← pow_mul]; congr 1; omega
            linear_combination ‖F x‖ ^ 2 * hpow
          have hR_eq : (C_flat * r ^ (2 * (p + M))) * C_big = (C_geo * r ^ (p + M)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_flat_nn hC_big_nn), ← pow_mul, mul_comm (p + M) 2]
            ring
          linarith
        have hgeo : (1 + ‖x‖) ^ (9 + M) * ‖F x‖ ≤ C_geo * r ^ (p + M) := by
          have habs := sq_le_sq.mp hgeo_sq
          rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs
        have hcancel : r ^ (p + M) * ((r ^ M)⁻¹ * (r ^ p)⁻¹) = 1 := by
          rw [pow_add]
          field_simp [hr_pos.ne']
        have h1x9 : (1 + ‖x‖) ^ 9 * (‖F x‖ * ‖T ζ_r‖) ≤ C * (16 : ℝ) ^ M * C_geo := by
          calc (1 + ‖x‖) ^ 9 * (‖F x‖ * ‖T ζ_r‖)
              ≤ (1 + ‖x‖) ^ 9 * (‖F x‖ * (C * (1 + ‖ζ_r 0‖) ^ M * (r ^ p)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_r (norm_nonneg _)) (by positivity)
            _ ≤ (1 + ‖x‖) ^ 9 * (‖F x‖ * (C * ((16 : ℝ) ^ M * (1 + ‖x‖) ^ M * (r ^ M)⁻¹) * (r ^ p)⁻¹)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC) (by positivity)
            _ = C * (16 : ℝ) ^ M * ((1 + ‖x‖) ^ (9 + M) * ‖F x‖) * ((r ^ M)⁻¹ * (r ^ p)⁻¹) := by
                rw [pow_add]; ring
            _ ≤ C * (16 : ℝ) ^ M * (C_geo * r ^ (p + M)) * ((r ^ M)⁻¹ * (r ^ p)⁻¹) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeo (by positivity)) (by positivity)
            _ = C * (16 : ℝ) ^ M * C_geo * (r ^ (p + M) * ((r ^ M)⁻¹ * (r ^ p)⁻¹)) := by ring
            _ = C * (16 : ℝ) ^ M * C_geo := by rw [hcancel, mul_one]
        have hle_dom : C * (16 : ℝ) ^ M * C_geo ≤ C_dom / 2 := by
          dsimp [C_dom]; linarith [mul_nonneg hC16_nn hC_ge1_nn]
        have hrpow9 : (1 + ‖x‖) ^ (-(9 : ℝ)) = ((1 + ‖x‖) ^ 9)⁻¹ := by
          rw [Real.rpow_neg h1x_pos.le]; norm_cast
        rw [hrpow9, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x_pos 9)]
        linarith
      · replace hr1 : 1 < r := not_le.mp hr1
        have hinv_le1 : r⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).mpr hr1.le
        have h1ζ_le : 1 + ‖ζ_r 0‖ ≤ 16 * (1 + ‖x‖) := by
          calc 1 + ‖ζ_r 0‖ ≤ 8 * (1 + ‖x‖) * (1 + r⁻¹) := hζ_norm
            _ ≤ 8 * (1 + ‖x‖) * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 16 * (1 + ‖x‖) := by ring
        have hpow_le : (1 + ‖ζ_r 0‖) ^ M ≤ (16 : ℝ) ^ M * (1 + ‖x‖) ^ M := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1ζ_le M
        have hrp_le1 : (r ^ p)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos hr_pos p)).mpr (one_le_pow₀ hr1.le)
        have hge1 : (1 + ‖x‖) ^ (9 + M) * ‖F x‖ ≤ C_ge1 :=
          norm_schwartz_mul_one_add_pow_le (9 + M) F x
        have h1x9 : (1 + ‖x‖) ^ 9 * (‖F x‖ * ‖T ζ_r‖) ≤ C * (16 : ℝ) ^ M * C_ge1 := by
          calc (1 + ‖x‖) ^ 9 * (‖F x‖ * ‖T ζ_r‖)
              ≤ (1 + ‖x‖) ^ 9 * (‖F x‖ * (C * (1 + ‖ζ_r 0‖) ^ M * (r ^ p)⁻¹)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_r (norm_nonneg _)) (by positivity)
            _ ≤ (1 + ‖x‖) ^ 9 * (‖F x‖ * (C * ((16 : ℝ) ^ M * (1 + ‖x‖) ^ M) * 1)) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC) hrp_le1 (by positivity) (by positivity)
            _ = C * (16 : ℝ) ^ M * ((1 + ‖x‖) ^ (9 + M) * ‖F x‖) := by rw [pow_add]; ring
            _ ≤ C * (16 : ℝ) ^ M * C_ge1 := mul_le_mul_of_nonneg_left hge1 (by positivity)
        have hle_dom : C * (16 : ℝ) ^ M * C_ge1 ≤ C_dom / 2 := by
          dsimp [C_dom]; linarith [mul_nonneg hC16_nn hC_geo_nn]
        have hrpow9 : (1 + ‖x‖) ^ (-(9 : ℝ)) = ((1 + ‖x‖) ^ 9)⁻¹ := by
          rw [Real.rpow_neg h1x_pos.le]; norm_cast
        rw [hrpow9, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x_pos 9)]
        linarith
  -- Now take the difference of swapped and unswapped integrals and apply Dominated Convergence as `ε → 0⁺`
  have hdiff_tend : Filter.Tendsto (fun ε : ℝ ↦
      (∫ x : SpacetimeN 2, (schwartzPermN 2 (Equiv.swap 0 1) F) x * T (minkowskiTubeDiff 1 η₁ ε x)) -
      (∫ x : SpacetimeN 2, F x * T (minkowskiTubeDiff 1 η₁ ε x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hL_eq : ∀ {ε : ℝ}, 0 < ε →
        (∫ x : SpacetimeN 2, (schwartzPermN 2 (Equiv.swap 0 1) F) x * T (minkowskiTubeDiff 1 η₁ ε x)) =
          ∫ x : SpacetimeN 2, F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) := by
      intro ε _
      have hmp : MeasurePreserving
          (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ Spacetime4) (Equiv.swap (0 : Fin 2) 1).symm)
          (volume : Measure (SpacetimeN 2)) volume :=
        measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ (volume : Measure Spacetime4)) _
      have hc := MeasurePreserving.integral_comp' hmp
        (fun y : SpacetimeN 2 ↦ (schwartzPermN 2 (Equiv.swap 0 1) F) y * T (minkowskiTubeDiff 1 η₁ ε y))
      rw [← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hpi : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ Spacetime4) (Equiv.swap (0 : Fin 2) 1).symm x =
          permEquivN 2 (Equiv.swap 0 1) x := by
        funext k
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ Spacetime4)
          (Equiv.swap (0 : Fin 2) 1).symm x ((Equiv.swap 0 1) k)
        rw [Equiv.symm_apply_apply] at h; exact h
      rw [hpi]
      have hF_sw : (schwartzPermN 2 (Equiv.swap 0 1) F) (permEquivN 2 (Equiv.swap 0 1) x) = F x := by
        change F (permEquivN 2 (Equiv.swap 0 1) (permEquivN 2 (Equiv.swap 0 1) x)) = F x
        congr 1; ext k μ; simp [permEquivN]
      have ht_sw : minkowskiTubeDiff 1 η₁ ε (permEquivN 2 (Equiv.swap 0 1) x) =
          fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ) := by
        ext j μ; fin_cases j; dsimp [minkowskiTubeDiff, permEquivN]
        have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
        have hs1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right 0 1
        change (((x ((Equiv.swap (0 : Fin 2) 1) 1) μ - x ((Equiv.swap (0 : Fin 2) 1) 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) = _
        rw [hs0, hs1]; push_cast; ring
      rw [hF_sw, ht_sw]
    have hev_eq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∫ x : SpacetimeN 2, (schwartzPermN 2 (Equiv.swap 0 1) F) x * T (minkowskiTubeDiff 1 η₁ ε x)) -
        (∫ x : SpacetimeN 2, F x * T (minkowskiTubeDiff 1 η₁ ε x)) =
        ∫ x : SpacetimeN 2,
          (F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) -
           F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      rw [hL_eq hε_pos]
      have hR_eq : (fun x : SpacetimeN 2 ↦ F x * T (minkowskiTubeDiff 1 η₁ ε x)) =
          fun x ↦ F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) := by
        funext x; congr 2; ext j μ; fin_cases j; simp [minkowskiTubeDiff]
      have hintL : Integrable (fun x : SpacetimeN 2 ↦
          F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))) volume := by
        have h1 := integrable_tubePairing hT_holo.continuousOn ⟨C, M, p, hC, hB⟩ hη₁ hε_pos
          (schwartzPermN 2 (Equiv.swap 0 1) F)
        have hmp : MeasurePreserving
            (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ Spacetime4) (Equiv.swap (0 : Fin 2) 1).symm)
            (volume : Measure (SpacetimeN 2)) volume :=
          measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ (volume : Measure Spacetime4)) _
        have h2 := hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr h1
        refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply]
        have hpi : MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ Spacetime4) (Equiv.swap (0 : Fin 2) 1).symm x =
            permEquivN 2 (Equiv.swap 0 1) x := by
          funext k
          have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 ↦ Spacetime4)
            (Equiv.swap (0 : Fin 2) 1).symm x ((Equiv.swap 0 1) k)
          rw [Equiv.symm_apply_apply] at h; exact h
        rw [hpi]
        have hF_sw : (schwartzPermN 2 (Equiv.swap 0 1) F) (permEquivN 2 (Equiv.swap 0 1) x) = F x := by
          change F (permEquivN 2 (Equiv.swap 0 1) (permEquivN 2 (Equiv.swap 0 1) x)) = F x
          congr 1; ext k μ; simp [permEquivN]
        have ht_sw : minkowskiTubeDiff 1 η₁ ε (permEquivN 2 (Equiv.swap 0 1) x) =
            fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ) := by
          ext j μ; fin_cases j; dsimp [minkowskiTubeDiff, permEquivN]
          have hs0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
          have hs1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right 0 1
          change (((x ((Equiv.swap (0 : Fin 2) 1) 1) μ - x ((Equiv.swap (0 : Fin 2) 1) 0) μ : ℝ) : ℂ) +
              Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) = _
          rw [hs0, hs1]; push_cast; ring
        rw [hF_sw, ht_sw]
      have hintR : Integrable (fun x : SpacetimeN 2 ↦
          F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))) volume := by
        rw [← hR_eq]
        exact integrable_tubePairing hT_holo.continuousOn ⟨C, M, p, hC, hB⟩ hη₁ hε_pos F
      rw [hR_eq, integral_sub hintL hintR]
    refine Filter.Tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm) ?_
    have h0_eq : (0 : ℂ) = ∫ _x : SpacetimeN 2, (0 : ℂ) := by simp
    rw [h0_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
      have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
      have hc1 : Continuous (fun x : SpacetimeN 2 ↦
          F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))) := by
        have hmap : Continuous (fun x : SpacetimeN 2 ↦
            fun (_ : Fin 1) μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) := by
          refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_; fun_prop
        refine F.continuous.mul (hT_holo.continuousOn.comp_continuous hmap fun x j ↦ ?_)
        have him : imVec4 ((fun (_ : Fin 1) μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) j) = ε • η₁ := by ext μ; simp [imVec4]
        rw [him]
        exact ⟨mul_pos hε_pos hη₁.1, by
          have : minkowskiSq4 (ε • η₁) = ε ^ 2 * minkowskiSq4 η₁ := by unfold minkowskiSq4; dsimp; ring
          rw [this]; exact mul_pos (sq_pos_of_pos hε_pos) hη₁.2⟩
      have hc2 : Continuous (fun x : SpacetimeN 2 ↦
          F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))) := by
        have hmap : Continuous (fun x : SpacetimeN 2 ↦
            fun (_ : Fin 1) μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) := by
          refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_; fun_prop
        refine F.continuous.mul (hT_holo.continuousOn.comp_continuous hmap fun x j ↦ ?_)
        have him : imVec4 ((fun (_ : Fin 1) μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) +
            Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) j) = ε • η₁ := by ext μ; simp [imVec4]
        rw [him]
        exact ⟨mul_pos hε_pos hη₁.1, by
          have : minkowskiSq4 (ε • η₁) = ε ^ 2 * minkowskiSq4 η₁ := by unfold minkowskiSq4; dsimp; ring
          rw [this]; exact mul_pos (sq_pos_of_pos hε_pos) hη₁.2⟩
      exact (hc1.sub hc2).aestronglyMeasurable
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.mem_of_superset
          (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos)) self_mem_nhdsWithin)
          fun x hx ↦ ⟨hx.2, hx.1⟩
      refine Filter.eventually_of_mem hmem fun ε hε ↦ Filter.Eventually.of_forall fun x ↦ ?_
      have h1 := hpt_bound x hε.1 hε.2.le (-1) (by norm_num)
      have h2 := hpt_bound x hε.1 hε.2.le 1 (by norm_num)
      calc ‖F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) -
            F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))‖
          ≤ ‖F x * T (fun _ μ ↦ (((-1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))‖ +
            ‖F x * T (fun _ μ ↦ (((1 : ℝ) * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ))‖ :=
            norm_sub_le _ _
        _ ≤ (C_dom / 2) * (1 + ‖x‖) ^ (-(9 : ℝ)) + (C_dom / 2) * (1 + ‖x‖) ^ (-(9 : ℝ)) :=
            add_le_add h1 h2
        _ = dom x := by dsimp [dom]; ring
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hFx : F x = 0
      · simp [hFx]
      · have hsp0 : minkowskiSq4 (x 0 - x 1) < 0 := hF x hFx
        have hsp : minkowskiSq4 (x 1 - x 0) < 0 := by
          have : minkowskiSq4 (x 1 - x 0) = minkowskiSq4 (x 0 - x 1) := by unfold minkowskiSq4; simp; ring
          linarith
        let r : ℝ := Real.sqrt (-minkowskiSq4 (x 1 - x 0))
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hsp)
        let ζ_lim : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (r : ℂ), 0, 0, 0]
        have hζ_lim_mem : ζ_lim ∈ ForwardTubeSet 1 := by
          intro j; fin_cases j
          have him : imVec4 (ζ_lim 0) = ![r, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ_lim, imVec4]
          rw [him]
          exact ⟨by simp [hr_pos], by rw [minkowskiSq4_time_axis]; exact pow_pos hr_pos 2⟩
        have hT_contAt : ContinuousAt T ζ_lim :=
          hT_holo.continuousOn.continuousAt ((isOpen_forwardTubeSet 1).mem_nhds hζ_lim_mem)
        have hlim_sgn : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
            Filter.Tendsto (fun ε : ℝ ↦
              T (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (T ζ_lim)) := by
          intro sgn hsgn
          let v : Spacetime4 := sgn • (x 1 - x 0)
          have hv_sq : minkowskiSq4 v = minkowskiSq4 (x 1 - x 0) := by
            unfold minkowskiSq4; dsimp [v]
            linear_combination ((x 1 0 - x 0 0) ^ 2 - (x 1 1 - x 0 1) ^ 2 -
              (x 1 2 - x 0 2) ^ 2 - (x 1 3 - x 0 3) ^ 2) * hsgn
          have hv_sp : minkowskiSq4 v < 0 := by rw [hv_sq]; exact hsp
          have hr_v : Real.sqrt (-minkowskiSq4 v) = r := by dsimp [r]; rw [hv_sq]
          let s_v : ℝ := Real.sqrt ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)
          have hev_bhw : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              T (fun _ μ ↦ ((sgn * (x 1 - x 0) μ : ℝ) : ℂ) + Complex.I * ((ε * η₁ μ : ℝ) : ℂ)) =
              T (fun _ ↦ ![((ε * (v 0 / r) : ℝ) : ℂ) + Complex.I * (r : ℂ),
                ((-(ε * (s_v / r)) : ℝ) : ℂ), 0, 0]) := by
            refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
            have hbhw := tubeFn1_spacelike_bhw hT_holo hT_lorentz hv_sp (Set.mem_Ioi.mp hε)
            dsimp only at hbhw
            rw [hr_v] at hbhw
            simpa [v, s_v, η₁, neg_neg] using hbhw
          refine Filter.Tendsto.congr' (hev_bhw.mono fun _ h ↦ h.symm) ?_
          have harg_cont : Continuous (fun ε : ℝ ↦
              (fun (_ : Fin 1) ↦ ![((ε * (v 0 / r) : ℝ) : ℂ) + Complex.I * (r : ℂ),
                ((-(ε * (s_v / r)) : ℝ) : ℂ), 0, 0])) := by
            refine continuous_pi fun _ ↦ continuous_pi fun μ ↦ ?_
            fin_cases μ <;> fun_prop
          have harg_0 : (fun (_ : Fin 1) ↦ ![(((0 : ℝ) * (v 0 / r) : ℝ) : ℂ) + Complex.I * (r : ℂ),
              ((-((0 : ℝ) * (s_v / r)) : ℝ) : ℂ), 0, 0]) = ζ_lim := by
            ext j μ; fin_cases j; fin_cases μ <;> simp [ζ_lim]
          have hT_ca : ContinuousAt T (fun (_ : Fin 1) ↦ ![(((0 : ℝ) * (v 0 / r) : ℝ) : ℂ) + Complex.I * (r : ℂ),
              ((-((0 : ℝ) * (s_v / r)) : ℝ) : ℂ), 0, 0]) := by
            rw [harg_0]; exact hT_contAt
          have ht := (hT_ca.comp (harg_cont.continuousAt (x := (0 : ℝ)))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rwa [Function.comp_apply, harg_0] at ht
        have h1 := (hlim_sgn (-1) (by norm_num)).const_mul (F x)
        have h2 := (hlim_sgn 1 (by norm_num)).const_mul (F x)
        simpa [sub_self] using h1.sub h2
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) hdiff_tend)

/-- **WB9b (`n`-POINT LOCALITY WITH ITS CONCLUSION AS THE HYPOTHESIS `hface`; A CHANGE OF
    VARIABLES):** at every order `n = m + 1` and every adjacent pair `(i, i + 1)`, for `T`
    holomorphic on `ForwardTubeSet m` with `HasTubePolyBound m T`: if the pairing of `F` against
    `T` at the swapped points minus the pairing at the points tends to `0` as `ε → 0⁺`
    (`hface`), the two boundary values are equal.
    WHAT THIS IS NOT.  `hface` is the conclusion written before the limit: the proof is the change
    of variables `x ↦ swap x` in the first pairing and the uniqueness of a limit.  The spacelike
    hypothesis `_hF` is not used, and the tilt identity `tubeFn_tilt_swap_eq_of_o4_and_perm` is
    formed and not used.  Locality
    at three points and more is NOT proved by this statement; at two points it is
    `wightman_twoPoint_locality_of_tubePolyBound`. -/
theorem wightman_nPoint_locality_of_face_limit {m : ℕ}
    {S : OffDiagSchwartzSubmodule (m + 1) →ₗ[ℂ] ℂ}
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (hT_holo : DifferentiableOn ℂ T (ForwardTubeSet m))
    (hT_poly : HasTubePolyBound m T)
    (hS_o4 : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagO4N (m + 1) R F) = S F)
    (hS_perm : ∀ (σ : Equiv.Perm (Fin (m + 1))) (F : OffDiagSchwartzSubmodule (m + 1)),
      S (offDiagPermN (m + 1) σ F) = S F)
    (hBridge : ∀ F : OffDiagSchwartzSubmodule (m + 1),
      (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
      S F = ∫ x : SpacetimeN (m + 1), F.1 x * T (wickDiff m x))
    (η₀ : Spacetime4) (hη₀ : η₀ ∈ ForwardCone4D)
    (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (_hF : ∀ x : SpacetimeN (m + 1), F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0)
    (hface : Filter.Tendsto (fun ε : ℝ ↦
      ∫ x : SpacetimeN (m + 1), F x *
        (T (minkowskiTubeDiff m η₀ ε (permEquivN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) x)) -
         T (minkowskiTubeDiff m η₀ ε x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ (schwartzPermN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) F) =
      tubeBoundaryWightman T hT_holo hT_poly η₀ hη₀ F := by
  have _ := fun {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 4) {ζ} (hζ : ζ ∈ tiltSwapOverlap m i hi θ) ↦
    tubeFn_tilt_swap_eq_of_o4_and_perm hT_holo hS_o4 hS_perm hBridge i hi hθ0 hθpi hζ
  have hL := tendsto_tubePairing_boundary T hT_holo hT_poly η₀ hη₀
    (schwartzPermN (m + 1) (Equiv.swap i ⟨i.1 + 1, hi⟩) F)
  have hR := tendsto_tubePairing_boundary T hT_holo hT_poly η₀ hη₀ F
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i ⟨i.1 + 1, hi⟩
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      tubePairing m T η₀ ε (schwartzPermN (m + 1) σ F) - tubePairing m T η₀ ε F =
        ∫ x : SpacetimeN (m + 1), F x *
          (T (minkowskiTubeDiff m η₀ ε (permEquivN (m + 1) σ x)) -
           T (minkowskiTubeDiff m η₀ ε x)) := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hmp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm)
        (volume : Measure (SpacetimeN (m + 1))) volume :=
      measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ (volume : Measure Spacetime4)) σ.symm
    have hpi : ∀ x : SpacetimeN (m + 1),
        MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm x =
          permEquivN (m + 1) σ x := by
      intro x; funext k
      have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (m + 1) ↦ Spacetime4) σ.symm x (σ k)
      rw [Equiv.symm_apply_apply] at h; exact h
    have hL_chg : tubePairing m T η₀ ε (schwartzPermN (m + 1) σ F) =
        ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η₀ ε (permEquivN (m + 1) σ x)) := by
      unfold tubePairing
      have hc := MeasurePreserving.integral_comp' hmp
        (fun y : SpacetimeN (m + 1) ↦ (schwartzPermN (m + 1) σ F) y * T (minkowskiTubeDiff m η₀ ε y))
      rw [← hc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hpi x]
      have hF_sw : (schwartzPermN (m + 1) σ F) (permEquivN (m + 1) σ x) = F x := by
        change F (permEquivN (m + 1) σ (permEquivN (m + 1) σ x)) = F x
        congr 1; ext k μ; simp [permEquivN, σ, Equiv.swap_apply_self]
      rw [hF_sw]
    have hint1 : Integrable (fun x : SpacetimeN (m + 1) ↦
        F x * T (minkowskiTubeDiff m η₀ ε (permEquivN (m + 1) σ x))) volume := by
      have h1 := integrable_tubePairing hT_holo.continuousOn hT_poly hη₀ hε_pos
        (schwartzPermN (m + 1) σ F)
      have h2 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h1
      refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hpi x]
      have hF_sw : (schwartzPermN (m + 1) σ F) (permEquivN (m + 1) σ x) = F x := by
        change F (permEquivN (m + 1) σ (permEquivN (m + 1) σ x)) = F x
        congr 1; ext k μ; simp [permEquivN, σ, Equiv.swap_apply_self]
      rw [hF_sw]
    have hint2 : Integrable (fun x : SpacetimeN (m + 1) ↦ F x * T (minkowskiTubeDiff m η₀ ε x)) volume :=
      integrable_tubePairing hT_holo.continuousOn hT_poly hη₀ hε_pos F
    rw [hL_chg, show tubePairing m T η₀ ε F =
        ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η₀ ε x) from rfl,
      ← integral_sub hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hL.sub hR) (hface.congr' (hev.mono fun _ h ↦ h.symm)))


/-! ## Section 3. Borchers–GNS Wightman States, `U_poincare`, and Canonical Unitary Bridge to `OSHilbertC D` (`WB10`–`WB12`) -/

/-- Left-reversed projection `x ↦ (x_{r-1}, …, x_0)` from `SpacetimeN (r + s)` to `SpacetimeN r`. -/
def leftRevCLM (r s : ℕ) : SpacetimeN (r + s) →L[ℝ] SpacetimeN r :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + s) ↦ Spacetime4)
      (Fin.castAdd s (Fin.rev i))

/-- Right-tail projection `x ↦ (x_r, …, x_{r+s-1})` from `SpacetimeN (r + s)` to `SpacetimeN s`. -/
def rightPartCLM (r s : ℕ) : SpacetimeN (r + s) →L[ℝ] SpacetimeN s :=
  ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r + s) ↦ Spacetime4)
      (Fin.natAdd r j)

private lemma opNorm_leftRevCLM_le_one (r s : ℕ) : ‖leftRevCLM r s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact norm_le_pi_norm x (Fin.castAdd s (Fin.rev i))

private lemma opNorm_rightPartCLM_le_one (r s : ℕ) : ‖rightPartCLM r s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  exact norm_le_pi_norm x (Fin.natAdd r j)

private lemma norm_le_max_leftRev_rightPart {r s : ℕ} (x : SpacetimeN (r + s)) :
    ‖x‖ ≤ max ‖leftRevCLM r s x‖ ‖rightPartCLM r s x‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))]
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · refine le_max_of_le_left ?_
    have h1 : x (Fin.castAdd s i) = leftRevCLM r s x (Fin.rev i) := by
      simp [leftRevCLM, Fin.rev_rev]
    rw [h1]
    exact norm_le_pi_norm (leftRevCLM r s x) (Fin.rev i)
  · refine le_max_of_le_right ?_
    exact norm_le_pi_norm (rightPartCLM r s x) j

private lemma norm_pow_le_add_leftRev_rightPart {r s : ℕ} (k : ℕ) (x : SpacetimeN (r + s)) :
    ‖x‖ ^ k ≤ ‖leftRevCLM r s x‖ ^ k + ‖rightPartCLM r s x‖ ^ k := by
  have hmax := norm_le_max_leftRev_rightPart x
  rcases le_total ‖leftRevCLM r s x‖ ‖rightPartCLM r s x‖ with hle | hle
  · rw [max_eq_right hle] at hmax
    have hp : ‖x‖ ^ k ≤ ‖rightPartCLM r s x‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) hmax k
    linarith [pow_nonneg (norm_nonneg (leftRevCLM r s x)) k]
  · rw [max_eq_left hle] at hmax
    have hp : ‖x‖ ^ k ≤ ‖leftRevCLM r s x‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) hmax k
    linarith [pow_nonneg (norm_nonneg (rightPartCLM r s x)) k]

private lemma norm_iteratedFDeriv_comp_le_one {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → G} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf (x := x) (i := i) (WithTop.coe_le_coe.mpr le_top)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ i f (L x))
    (fun _ : Fin i ↦ L)
  have hprod : (∏ _k : Fin i, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  calc ‖(iteratedFDeriv ℝ i f (L x)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * ∏ _k : Fin i, ‖L‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ i f (L x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i f (L x)‖ := mul_one _

/-- Raw star-reversed Schwartz tensor product `(F^* ⊗ G)(x) = conj(F(x_{r-1}, …, x_0)) * G(x_r, …, x_{r+s-1})`. -/
private def starRevProdRaw (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN (r + s)) : ℂ :=
  star (F (leftRevCLM r s x)) * G (rightPartCLM r s x)

private lemma starRevProdRaw_decay_bound (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) (k n : ℕ) (x : SpacetimeN (r + s)) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (starRevProdRaw r s F G) x‖ ≤
      (2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G) := by
  let fL : SpacetimeN (r + s) → ℂ := fun y ↦ (Complex.conjLIE : ℂ → ℂ) (F (leftRevCLM r s y))
  let gR : SpacetimeN (r + s) → ℂ := fun y ↦ G (rightPartCLM r s y)
  have hfL_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) fL :=
    (Complex.conjCLE.contDiff.comp F.smooth').comp (leftRevCLM r s).contDiff
  have hgR_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) gR :=
    G.smooth'.comp (rightPartCLM r s).contDiff
  have hmul_le := norm_iteratedFDeriv_mul_le hfL_cd hgR_cd x (n := n) (WithTop.coe_le_coe.mpr le_top)
  let SF : ℝ := (Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F
  let SG : ℝ := (Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G
  have hSF_nn : 0 ≤ SF := apply_nonneg _ _
  have hSG_nn : 0 ≤ SG := apply_nonneg _ _
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖) ≤ 2 * SF * SG := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_le : n - i ≤ n := Nat.sub_le n i
    have hL_norm : ‖iteratedFDeriv ℝ i fL x‖ ≤ ‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖ := by
      have h1 : ‖iteratedFDeriv ℝ i fL x‖ = ‖iteratedFDeriv ℝ i (F ∘ leftRevCLM r s) x‖ :=
        Complex.conjLIE.norm_iteratedFDeriv_comp_left (F ∘ leftRevCLM r s) x i
      rw [h1]
      exact norm_iteratedFDeriv_comp_le_one (leftRevCLM r s) (opNorm_leftRevCLM_le_one r s) F.smooth' i x
    have hR_norm : ‖iteratedFDeriv ℝ (n - i) gR x‖ ≤ ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖ :=
      norm_iteratedFDeriv_comp_le_one (rightPartCLM r s) (opNorm_rightPartCLM_le_one r s) G.smooth' (n - i) x
    have hsem_Fk : ‖leftRevCLM r s x‖ ^ k * ‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖ ≤ SF :=
      (SchwartzMap.le_seminorm ℂ k i F (leftRevCLM r s x)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN r) ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hi_le⟩))) F)
    have hsem_F0 : ‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖ ≤ SF := by
      have h := SchwartzMap.le_seminorm ℂ 0 i F (leftRevCLM r s x)
      rw [pow_zero, one_mul] at h
      exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN r) ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le k, hi_le⟩))) F)
    have hsem_Gk : ‖rightPartCLM r s x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖ ≤ SG :=
      (SchwartzMap.le_seminorm ℂ k (n - i) G (rightPartCLM r s x)).trans
        (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
          (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hni_le⟩))) G)
    have hsem_G0 : ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖ ≤ SG := by
      have h := SchwartzMap.le_seminorm ℂ 0 (n - i) G (rightPartCLM r s x)
      rw [pow_zero, one_mul] at h
      exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (SpacetimeN s) ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le k, hni_le⟩))) G)
    have hsplit := norm_pow_le_add_leftRev_rightPart k x
    calc ‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖)
        ≤ (‖leftRevCLM r s x‖ ^ k + ‖rightPartCLM r s x‖ ^ k) *
            (‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖ *
             ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖) :=
          mul_le_mul hsplit (mul_le_mul hL_norm hR_norm (norm_nonneg _) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = (‖leftRevCLM r s x‖ ^ k * ‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖) *
            ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖ +
          ‖iteratedFDeriv ℝ i F (leftRevCLM r s x)‖ *
            (‖rightPartCLM r s x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) G (rightPartCLM r s x)‖) := by ring
      _ ≤ SF * SG + SF * SG :=
          add_le_add (mul_le_mul hsem_Fk hsem_G0 (norm_nonneg _) hSF_nn)
            (mul_le_mul hsem_F0 hsem_Gk (by positivity) hSF_nn)
      _ = 2 * SF * SG := by ring
  have hsum_choose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (starRevProdRaw r s F G) x‖
      ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖ :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (‖x‖ ^ k * (‖iteratedFDeriv ℝ i fL x‖ * ‖iteratedFDeriv ℝ (n - i) gR x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * SF * SG) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (Nat.cast_nonneg _)
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (2 * SF * SG) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ (n + 1) * SF * SG := by rw [hsum_choose, pow_succ]; ring

/-- **GRADED SCHWARTZ STAR-REVERSED TENSOR PRODUCT (`schwartzStarRevProd`):**
    Maps `F : 𝓢((ℝ^4)^r, ℂ)` and `G : 𝓢((ℝ^4)^s, ℂ)` to
    `(F^* ⊗ G)(x) = conj(F(x_{r-1}, …, x_0)) * G(x_r, …, x_{r+s-1}) ∈ 𝓢((ℝ^4)^{r+s}, ℂ)`. -/
def schwartzStarRevProd (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) : SchwartzMap (SpacetimeN (r + s)) ℂ where
  toFun := starRevProdRaw r s F G
  smooth' :=
    ((Complex.conjCLE.contDiff.comp F.smooth').comp (leftRevCLM r s).contDiff).mul
      (G.smooth'.comp (rightPartCLM r s).contDiff)
  decay' k n :=
    ⟨(2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G),
      fun x ↦ starRevProdRaw_decay_bound r s F G k n x⟩

@[simp]
lemma schwartzStarRevProd_apply (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) (x : SpacetimeN (r + s)) :
    schwartzStarRevProd r s F G x = star (F (leftRevCLM r s x)) * G (rightPartCLM r s x) := rfl

lemma schwartzStarRevProd_seminorm_le (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (schwartzStarRevProd r s F G) ≤
      (2 : ℝ) ^ (n + 1) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) *
        ((Finset.Iic ((k, n) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN s) ℂ) G) :=
  SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) (starRevProdRaw_decay_bound r s F G k n)

lemma schwartzStarRevProd_add_left (r s : ℕ) (F₁ F₂ : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s (F₁ + F₂) G =
      schwartzStarRevProd r s F₁ G + schwartzStarRevProd r s F₂ G := by
  ext x; simp [schwartzStarRevProd_apply, add_mul]

lemma schwartzStarRevProd_add_right (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G₁ G₂ : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s F (G₁ + G₂) =
      schwartzStarRevProd r s F G₁ + schwartzStarRevProd r s F G₂ := by
  ext x; simp [schwartzStarRevProd_apply, mul_add]

lemma schwartzStarRevProd_smul_left (r s : ℕ) (c : ℂ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s (c • F) G = star c • schwartzStarRevProd r s F G := by
  ext x; simp [schwartzStarRevProd_apply, mul_assoc]

lemma schwartzStarRevProd_smul_right (r s : ℕ) (c : ℂ) (F : SchwartzMap (SpacetimeN r) ℂ)
    (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s F (c • G) = c • schwartzStarRevProd r s F G := by
  ext x; simp [schwartzStarRevProd_apply]; ring

lemma schwartzStarRevProd_zero_left (r s : ℕ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s 0 G = 0 := by
  ext x; simp [schwartzStarRevProd_apply]

lemma schwartzStarRevProd_zero_right (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzStarRevProd r s F 0 = 0 := by
  ext x; simp [schwartzStarRevProd_apply]

/-- Exact agreement of `schwartzStarRevProd` with `schwartzProdOfCpt` + `starRevAppend`
    on compactly supported 1-point product test functions. -/
theorem schwartzStarRevProd_prodOfCpt (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    schwartzStarRevProd r s (schwartzProdOfCpt r R f hR hf) (schwartzProdOfCpt s R g hR hg) =
      schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg) := by
  ext x
  rw [schwartzStarRevProd_apply, schwartzProdOfCpt_apply, schwartzProdOfCpt_apply,
    schwartzProdOfCpt_apply, Fin.prod_univ_add]
  congr 1
  · rw [Complex.star_def, map_prod]
    refine Finset.prod_equiv (Fin.revPerm) (fun _ ↦ by simp) fun i _ ↦ ?_
    simp [starRevAppend, leftRevCLM, schwartzConj4_apply]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [starRevAppend, rightPartCLM]

/-- Poincaré action `schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)` matching
    `GroundedYangMills4DCore.hState_poincare` verbatim. -/
def schwartzPoincareN (r : ℕ) (g : PoincareProper4D) (F : SchwartzMap (SpacetimeN r) ℂ) :
    SchwartzMap (SpacetimeN r) ℂ :=
  schwartzShiftN r g.a (schwartzLorentzN r g.Λ⁻¹ F)

private lemma schwartzPoincareN_apply (r : ℕ) (g : PoincareProper4D)
    (F : SchwartzMap (SpacetimeN r) ℂ) (x : SpacetimeN r) :
    schwartzPoincareN r g F x = F (fun k ↦ Matrix.mulVec g.Λ.invMat (x k - g.a)) := by
  change F (lorentzEquivN r g.Λ⁻¹ (fun k ↦ x k - g.a)) = _
  rfl

private lemma schwartzPoincareN_one (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzPoincareN r 1 F = F := by
  ext x
  rw [schwartzPoincareN_apply]
  congr 1; ext k μ
  change Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) (x k - 0) μ = x k μ
  simp

private lemma schwartzPoincareN_mul (r : ℕ) (g₁ g₂ : PoincareProper4D)
    (F : SchwartzMap (SpacetimeN r) ℂ) :
    schwartzPoincareN r (g₁ * g₂) F = schwartzPoincareN r g₁ (schwartzPoincareN r g₂ F) := by
  ext x
  rw [schwartzPoincareN_apply, schwartzPoincareN_apply, schwartzPoincareN_apply]
  congr 1; ext k μ
  change Matrix.mulVec (g₂.Λ.invMat * g₁.Λ.invMat)
      (x k - (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a)) μ =
    Matrix.mulVec g₂.Λ.invMat
      (Matrix.mulVec g₁.Λ.invMat (x k - g₁.a) - g₂.a) μ
  rw [← Matrix.mulVec_mulVec]
  congr 1
  have h1 : x k - (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) =
      (x k - g₁.a) - Matrix.mulVec g₁.Λ.mat g₂.a := by abel
  rw [h1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, g₁.Λ.hinv_mul, Matrix.one_mulVec]

lemma schwartzStarRevProd_poincare (r s : ℕ) (g : PoincareProper4D)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    schwartzStarRevProd r s (schwartzPoincareN r g F) (schwartzPoincareN s g G) =
      schwartzPoincareN (r + s) g (schwartzStarRevProd r s F G) := by
  ext x
  rw [schwartzStarRevProd_apply, schwartzPoincareN_apply, schwartzPoincareN_apply,
    schwartzPoincareN_apply, schwartzStarRevProd_apply]
  rfl

/-- Constant `1` Schwartz test function on the 0-dimensional space `SpacetimeN 0`. -/
def vacTest0 : SchwartzMap (SpacetimeN 0) ℂ :=
  (HasCompactSupport.of_compactSpace (fun _ : SpacetimeN 0 ↦ (1 : ℂ))).toSchwartzMap contDiff_const

@[simp]
lemma vacTest0_apply (x : SpacetimeN 0) : vacTest0 x = 1 := rfl

private lemma schwartz0_eq_smul_vacTest0 (F : SchwartzMap (SpacetimeN 0) ℂ) :
    F = F 0 • vacTest0 := by
  ext x
  have hx : x = 0 := Subsingleton.elim x 0
  simp [hx]

section BorchersGNS

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

/-- Algebraic Borchers graded test-function direct sum `⨁_{r : ℕ} 𝓢((ℝ^4)^r, ℂ)`. -/
abbrev BorchersAlg : Type :=
  DFinsupp (fun r : ℕ ↦ SchwartzMap (SpacetimeN r) ℂ)

open Classical in
private lemma dfinsupp_sum_smul {c : ℂ} (φ : BorchersAlg)
    (g : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ → ℂ) (hg0 : ∀ r, g r 0 = 0) :
    (c • φ).sum g = ∑ r ∈ φ.support, g r (c • φ r) := by
  rw [DFinsupp.sum]
  refine Finset.sum_subset (DFinsupp.support_smul (b := c) (v := φ)) fun r _ hr ↦ ?_
  have h0 : (c • φ) r = 0 := DFinsupp.notMem_support_iff.mp hr
  rw [h0, hg0]

open Classical in
/-- Sesquilinear Borchers pairing `B_W(φ, ψ) = ∑_{r, s} W_{r+s}(φ_r^* ⊗ ψ_s)`.  The decidability
the direct sums ask is the classical one, opened for this definition alone. -/
def borchersForm (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (φ ψ : BorchersAlg) : ℂ :=
  φ.sum fun r F ↦ ψ.sum fun s G ↦ W (r + s) (schwartzStarRevProd r s F G)

/-- **BORCHERS–WIGHTMAN POSITIVE DEFINITENESS (`BorchersPosDef`):**
    Hermitian symmetry and positive semidefiniteness of `borchersForm W` on `BorchersAlg`. -/
def BorchersPosDef (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ) : Prop :=
  (∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
    star (W (s + r) (schwartzStarRevProd s r G F)) = W (r + s) (schwartzStarRevProd r s F G)) ∧
  (∀ φ : BorchersAlg, 0 ≤ (borchersForm W φ φ).re)

private lemma borchersForm_single (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    borchersForm W (DFinsupp.single r F) (DFinsupp.single s G) =
      W (r + s) (schwartzStarRevProd r s F G) := by
  classical
  unfold borchersForm
  rw [DFinsupp.sum_single_index]
  · rw [DFinsupp.sum_single_index]
    rw [schwartzStarRevProd_zero_right, map_zero]
  · rw [DFinsupp.sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero]

private lemma borchersForm_add_left (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (φ₁ φ₂ ψ : BorchersAlg) :
    borchersForm W (φ₁ + φ₂) ψ = borchersForm W φ₁ ψ + borchersForm W φ₂ ψ := by
  classical
  unfold borchersForm
  refine DFinsupp.sum_add_index ?_ ?_
  · intro r; rw [DFinsupp.sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero]
  · intro r F₁ F₂
    rw [DFinsupp.sum, DFinsupp.sum, DFinsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [schwartzStarRevProd_add_left, map_add]

private lemma borchersForm_add_right (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (φ ψ₁ ψ₂ : BorchersAlg) :
    borchersForm W φ (ψ₁ + ψ₂) = borchersForm W φ ψ₁ + borchersForm W φ ψ₂ := by
  classical
  unfold borchersForm
  rw [DFinsupp.sum, DFinsupp.sum, DFinsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine DFinsupp.sum_add_index ?_ ?_
  · intro s; rw [schwartzStarRevProd_zero_right, map_zero]
  · intro s G₁ G₂; rw [schwartzStarRevProd_add_right, map_add]

private lemma borchersForm_smul_left (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (c : ℂ) (φ ψ : BorchersAlg) :
    borchersForm W (c • φ) ψ = star c * borchersForm W φ ψ := by
  classical
  unfold borchersForm
  rw [dfinsupp_sum_smul φ _ (fun r ↦ by
    rw [DFinsupp.sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [schwartzStarRevProd_zero_left, map_zero])]
  rw [DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [DFinsupp.sum, DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [schwartzStarRevProd_smul_left, map_smul, smul_eq_mul]

private lemma borchersForm_smul_right (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (c : ℂ) (φ ψ : BorchersAlg) :
    borchersForm W φ (c • ψ) = c * borchersForm W φ ψ := by
  classical
  unfold borchersForm
  rw [DFinsupp.sum, DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dfinsupp_sum_smul ψ _ (fun s ↦ by rw [schwartzStarRevProd_zero_right, map_zero])]
  rw [DFinsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [schwartzStarRevProd_smul_right, map_smul, smul_eq_mul]

private lemma borchersForm_conj_symm {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W) (φ ψ : BorchersAlg) :
    star (borchersForm W ψ φ) = borchersForm W φ ψ := by
  classical
  unfold borchersForm
  rw [Complex.star_def, DFinsupp.sum, DFinsupp.sum, map_sum]
  simp_rw [DFinsupp.sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Complex.star_def]
  exact hpos.1 r s _ _

private lemma borchersForm_zero_left (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (ψ : BorchersAlg) : borchersForm W 0 ψ = 0 := by
  simpa using borchersForm_smul_left W 0 0 ψ

private lemma borchersForm_zero_right (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (φ : BorchersAlg) : borchersForm W φ 0 = 0 := by
  simpa using borchersForm_smul_right W 0 φ 0

private lemma borchersForm_self_im_zero {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W) (φ : BorchersAlg) : (borchersForm W φ φ).im = 0 := by
  have h := congrArg Complex.im (borchersForm_conj_symm hpos φ φ)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

private lemma borchers_cauchy_schwarz {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W) (φ ψ : BorchersAlg) :
    ‖borchersForm W φ ψ‖ ^ 2 ≤ (borchersForm W φ φ).re * (borchersForm W ψ ψ).re := by
  have hquad : ∀ c : ℂ, 0 ≤ (borchersForm W φ φ).re +
      2 * (c * borchersForm W φ ψ).re + ‖c‖ ^ 2 * (borchersForm W ψ ψ).re := by
    intro c
    have h := hpos.2 (φ + c • ψ)
    rw [borchersForm_add_left, borchersForm_add_right, borchersForm_add_right,
      borchersForm_smul_left, borchersForm_smul_right, borchersForm_smul_left,
      borchersForm_smul_right] at h
    have hsym : borchersForm W ψ φ = star (borchersForm W φ ψ) := by
      have := borchersForm_conj_symm hpos φ ψ
      rw [← this, star_star]
    rw [hsym] at h
    have h1 : (star c * star (borchersForm W φ ψ)).re = (c * borchersForm W φ ψ).re := by
      rw [← star_mul, mul_comm, Complex.star_def, Complex.conj_re]
    have h2 : (star c * (c * borchersForm W ψ ψ)).re = ‖c‖ ^ 2 * (borchersForm W ψ ψ).re := by
      rw [← mul_assoc, star_mul_self_eq_norm_sq, Complex.re_ofReal_mul]
    simp only [Complex.add_re] at h
    rw [h1, h2] at h
    linarith
  rcases eq_or_lt_of_le (hpos.2 ψ) with hψ0 | hψpos
  · have h0 : borchersForm W φ ψ = 0 := by
      by_contra hne
      let c : ℂ := -(((borchersForm W φ φ).re + 1 : ℝ) : ℂ) / (2 * borchersForm W φ ψ)
      have hq := hquad c
      rw [← hψ0, mul_zero, add_zero] at hq
      have h2ne : 2 * borchersForm W φ ψ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hc_mul : 2 * (c * borchersForm W φ ψ).re = -((borchersForm W φ φ).re + 1) := by
        have hmul : c * (2 * borchersForm W φ ψ) = -(((borchersForm W φ φ).re + 1 : ℝ) : ℂ) :=
          div_mul_cancel₀ _ h2ne
        have hre := congrArg Complex.re hmul
        have heq : (c * (2 * borchersForm W φ ψ)).re = 2 * (c * borchersForm W φ ψ).re := by
          have : c * (2 * borchersForm W φ ψ) = (2 : ℝ) * (c * borchersForm W φ ψ) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]
        rw [heq, Complex.neg_re, Complex.ofReal_re] at hre
        exact hre
      linarith
    rw [h0, norm_zero, zero_pow two_ne_zero, ← hψ0, mul_zero]
  · let t : ℝ := (borchersForm W ψ ψ).re
    have ht_pos : 0 < t := hψpos
    have ht_ne : t ≠ 0 := ht_pos.ne'
    let c : ℂ := -(star (borchersForm W φ ψ) / (t : ℂ))
    have hq := hquad c
    have h1 : (c * borchersForm W φ ψ).re = -(‖borchersForm W φ ψ‖ ^ 2 / t) := by
      have hmul : c * borchersForm W φ ψ =
          ((-(‖borchersForm W φ ψ‖ ^ 2 / t) : ℝ) : ℂ) := by
        dsimp only [c]
        rw [neg_mul, div_mul_eq_mul_div, star_mul_self_eq_norm_sq]
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    have h2 : ‖c‖ ^ 2 * t = ‖borchersForm W φ ψ‖ ^ 2 / t := by
      dsimp only [c]
      rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
        div_pow]
      field_simp [ht_ne]
    rw [h1, h2] at hq
    have hm : 0 ≤ t * ((borchersForm W φ φ).re + 2 * -(‖borchersForm W φ ψ‖ ^ 2 / t) +
        ‖borchersForm W φ ψ‖ ^ 2 / t) := mul_nonneg ht_pos.le hq
    have hid : t * ((borchersForm W φ φ).re + 2 * -(‖borchersForm W φ ψ‖ ^ 2 / t) +
        ‖borchersForm W φ ψ‖ ^ 2 / t) = (borchersForm W φ φ).re * t - ‖borchersForm W φ ψ‖ ^ 2 := by
      field_simp [ht_ne]; ring
    linarith

private lemma borchers_null_left {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W) {φ : BorchersAlg} (hφ : (borchersForm W φ φ).re = 0)
    (ψ : BorchersAlg) : borchersForm W φ ψ = 0 := by
  have hcs := borchers_cauchy_schwarz hpos φ ψ
  rw [hφ, zero_mul] at hcs
  have h0 : ‖borchersForm W φ ψ‖ = 0 := by nlinarith [norm_nonneg (borchersForm W φ ψ)]
  exact norm_eq_zero.mp h0

private lemma borchers_null_right {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W) (φ : BorchersAlg) {ψ : BorchersAlg}
    (hψ : (borchersForm W ψ ψ).re = 0) : borchersForm W φ ψ = 0 := by
  rw [← borchersForm_conj_symm hpos φ ψ, borchers_null_left hpos hψ φ, star_zero]

/-- Null submodule `𝒩_W = {φ ∈ BorchersAlg | Re B_W(φ, φ) = 0}` (`WB10`). -/
def borchersNull (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : Submodule ℂ BorchersAlg where
  carrier := {φ | (borchersForm W φ φ).re = 0}
  zero_mem' := by simp [borchersForm_zero_left]
  add_mem' := by
    intro φ ψ hφ hψ
    change (borchersForm W (φ + ψ) (φ + ψ)).re = 0
    rw [borchersForm_add_left, borchersForm_add_right, borchersForm_add_right,
      borchers_null_left hpos hφ ψ, borchers_null_right hpos ψ hφ]
    simp only [Complex.add_re, add_zero, zero_add]
    exact (add_eq_zero_iff_of_nonneg (hpos.2 φ) (hpos.2 ψ)).mpr ⟨hφ, hψ⟩
  smul_mem' := by
    intro c φ hφ
    change (borchersForm W (c • φ) (c • φ)).re = 0
    rw [borchersForm_smul_left, borchersForm_smul_right, ← mul_assoc,
      star_mul_self_eq_norm_sq, Complex.re_ofReal_mul, hφ, mul_zero]

/-- Pre-Hilbert Borchers quotient `BorchersAlg ⧸ borchersNull W hpos` (`WB10`). -/
abbrev BorchersQuot (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : Type :=
  BorchersAlg ⧸ borchersNull W hpos

private def borchersQuotForm (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (q₁ q₂ : BorchersQuot W hpos) : ℂ :=
  Quotient.liftOn₂' q₁ q₂ (borchersForm W) fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
    have hd1 : (borchersForm W (φ₁ - φ₂) (φ₁ - φ₂)).re = 0 := by
      have hm : φ₁ - φ₂ ∈ borchersNull W hpos := by
        simpa [sub_eq_add_neg] using (Submodule.quotientRel_def (borchersNull W hpos)).mp h₁
      exact hm
    have hd2 : (borchersForm W (ψ₁ - ψ₂) (ψ₁ - ψ₂)).re = 0 := by
      have hm : ψ₁ - ψ₂ ∈ borchersNull W hpos := by
        simpa [sub_eq_add_neg] using (Submodule.quotientRel_def (borchersNull W hpos)).mp h₂
      exact hm
    have hL : borchersForm W φ₁ ψ₁ - borchersForm W φ₂ ψ₁ = 0 := by
      have hsub : borchersForm W (φ₁ - φ₂) ψ₁ = borchersForm W φ₁ ψ₁ - borchersForm W φ₂ ψ₁ := by
        rw [sub_eq_add_neg, borchersForm_add_left, ← neg_one_smul ℂ φ₂, borchersForm_smul_left]
        simp [sub_eq_add_neg]
      rw [← hsub]
      exact borchers_null_left hpos hd1 ψ₁
    have hR : borchersForm W φ₂ ψ₁ - borchersForm W φ₂ ψ₂ = 0 := by
      have hsub : borchersForm W φ₂ (ψ₁ - ψ₂) = borchersForm W φ₂ ψ₁ - borchersForm W φ₂ ψ₂ := by
        rw [sub_eq_add_neg, borchersForm_add_right, ← neg_one_smul ℂ ψ₂, borchersForm_smul_right]
        simp [sub_eq_add_neg]
      rw [← hsub]
      exact borchers_null_right hpos φ₂ hd2
    linear_combination hL + hR

@[instance_reducible]
private def borchersQuotPreCore (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : PreInnerProductSpace.Core ℂ (BorchersQuot W hpos) where
  inner := borchersQuotForm W hpos
  conj_inner_symm q₁ q₂ := by
    refine Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ ?_
    exact borchersForm_conj_symm hpos φ ψ
  re_inner_nonneg q := by
    refine Quotient.inductionOn' q fun φ ↦ ?_
    exact hpos.2 φ
  add_left q₁ q₂ q₃ := by
    refine Quotient.inductionOn₃' q₁ q₂ q₃ fun φ₁ φ₂ ψ ↦ ?_
    exact borchersForm_add_left W φ₁ φ₂ ψ
  smul_left q₁ q₂ c := by
    refine Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ ?_
    exact borchersForm_smul_left W c φ ψ

instance instSeminormedAddCommGroupBorchersQuot
    (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ) (hpos : BorchersPosDef W) :
    SeminormedAddCommGroup (BorchersQuot W hpos) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BorchersQuot W hpos) _ _ _
    (borchersQuotPreCore W hpos)

instance instInnerProductSpaceBorchersQuot
    (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ) (hpos : BorchersPosDef W) :
    InnerProductSpace ℂ (BorchersQuot W hpos) :=
  @InnerProductSpace.ofCore ℂ (BorchersQuot W hpos) _ _ _ (borchersQuotPreCore W hpos)

/-- **WB10a (COMPLETED COMPLEX BORCHERS–GNS HILBERT SPACE):**
    `wightmanGNSHilbert W hpos = UniformSpace.Completion (BorchersQuot W hpos)`. -/
abbrev wightmanGNSHilbert (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : Type :=
  UniformSpace.Completion (BorchersQuot W hpos)

/-- Canonical `ℂ`-linear embedding `BorchersAlg →ₗ[ℂ] wightmanGNSHilbert W hpos`. -/
def wightmanGNSEmbed (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : BorchersAlg →ₗ[ℂ] wightmanGNSHilbert W hpos :=
  (UniformSpace.Completion.toComplL (α := BorchersQuot W hpos) (S := ℂ)).toLinearMap.comp
    (Submodule.mkQ (borchersNull W hpos))

@[simp]
theorem wightmanGNSEmbed_inner (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (φ ψ : BorchersAlg) :
    ⟪wightmanGNSEmbed W hpos φ, wightmanGNSEmbed W hpos ψ⟫_ℂ = borchersForm W φ ψ := by
  change ⟪((Submodule.Quotient.mk φ : BorchersQuot W hpos) : wightmanGNSHilbert W hpos),
    ((Submodule.Quotient.mk ψ : BorchersQuot W hpos) : wightmanGNSHilbert W hpos)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem wightmanGNSEmbed_norm_sq (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (φ : BorchersAlg) :
    ‖wightmanGNSEmbed W hpos φ‖ ^ 2 = (borchersForm W φ φ).re := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (wightmanGNSEmbed W hpos φ)
  have hre := congrArg Complex.re h
  simp only [wightmanGNSEmbed_inner, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hre
  exact hre.symm

/-- **WB10b (GNS VACUUM VECTOR `Ω_W`):** unit vector `wightmanGNSEmbed (single 0 vacTest0)`. -/
def wightmanGNSVacuum (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) : wightmanGNSHilbert W hpos :=
  wightmanGNSEmbed W hpos (DFinsupp.single 0 vacTest0)

theorem wightmanGNSVacuum_norm (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (hW0 : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, W 0 F = F 0) :
    ‖wightmanGNSVacuum W hpos‖ = 1 := by
  have hsq : ‖wightmanGNSVacuum W hpos‖ ^ 2 = 1 := by
    rw [wightmanGNSVacuum, wightmanGNSEmbed_norm_sq, borchersForm_single, hW0,
      schwartzStarRevProd_apply, vacTest0_apply, vacTest0_apply]
    simp
  nlinarith [norm_nonneg (wightmanGNSVacuum W hpos)]

private def borchersSingleLM (r : ℕ) : SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] BorchersAlg where
  toFun F := (DFinsupp.single r F : BorchersAlg)
  map_add' F₁ F₂ := DFinsupp.single_add (β := fun n ↦ SchwartzMap (SpacetimeN n) ℂ) r F₁ F₂
  map_smul' c F := by
    refine DFinsupp.ext fun n ↦ ?_
    simp

@[simp]
private lemma borchersSingleLM_apply (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    borchersSingleLM r F = DFinsupp.single r F := rfl

/-- **WB10c (CONTINUOUS LINEAR WIGHTMAN STATE MAPS `wightmanGNSState W hpos r`):**
    Each `r`-point test function maps continuously from `𝓢((ℝ^4)^r, ℂ)` into
    `wightmanGNSHilbert W hpos`. -/
def wightmanGNSState (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (r : ℕ) :
    SchwartzMap (SpacetimeN r) ℂ →L[ℂ] wightmanGNSHilbert W hpos where
  toLinearMap := (wightmanGNSEmbed W hpos).comp (borchersSingleLM r)
  cont := by
    let L : SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] wightmanGNSHilbert W hpos :=
      (wightmanGNSEmbed W hpos).comp (borchersSingleLM r)
    have hW_cont : Continuous (fun H : SchwartzMap (SpacetimeN (r + r)) ℂ ↦ ‖W (r + r) H‖) :=
      (W (r + r)).continuous.norm
    let q_W : Seminorm ℂ (SchwartzMap (SpacetimeN (r + r)) ℂ) :=
      (normSeminorm ℂ ℂ).comp (W (r + r)).toLinearMap
    have hqW_cont : Continuous q_W := hW_cont
    obtain ⟨s, C_nn, _, hbound_W⟩ :=
      Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (SpacetimeN (r + r)) ℂ) q_W hqW_cont
    let k_max : ℕ := s.sup Prod.fst
    let n_max : ℕ := s.sup Prod.snd
    let q_F : Seminorm ℂ (SchwartzMap (SpacetimeN r) ℂ) :=
      (Finset.Iic ((k_max, n_max) : ℕ × ℕ)).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ)
    let C_tot : ℝ := Real.sqrt ((C_nn : ℝ) * (2 : ℝ) ^ (n_max + 1))
    have hnorm_le : ∀ F : SchwartzMap (SpacetimeN r) ℂ, ‖L F‖ ≤ C_tot * q_F F := by
      intro F
      have hsq : ‖L F‖ ^ 2 ≤ (C_tot * q_F F) ^ 2 := by
        have h1 : ‖L F‖ ^ 2 = (W (r + r) (schwartzStarRevProd r r F F)).re := by
          change ‖wightmanGNSEmbed W hpos (DFinsupp.single r F)‖ ^ 2 = _
          rw [wightmanGNSEmbed_norm_sq, borchersForm_single]
        rw [h1]
        have h2 : (W (r + r) (schwartzStarRevProd r r F F)).re ≤
            ‖W (r + r) (schwartzStarRevProd r r F F)‖ := Complex.re_le_norm _
        have h3 : ‖W (r + r) (schwartzStarRevProd r r F F)‖ ≤
            (C_nn : ℝ) * s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
              (schwartzStarRevProd r r F F) := hbound_W (schwartzStarRevProd r r F F)
        have h4 : s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
              (schwartzStarRevProd r r F F) ≤ (2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2 := by
          let B_rhs : NNReal := ⟨(2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2, by positivity⟩
          change _ ≤ (B_rhs : ℝ)
          rw [Seminorm.finset_sup_apply]
          refine NNReal.coe_le_coe.mpr (Finset.sup_le fun kn hkn ↦ Subtype.mk_le_mk.mpr ?_)
          have hk_le : kn.1 ≤ k_max := Finset.le_sup (f := Prod.fst) hkn
          have hn_le : kn.2 ≤ n_max := Finset.le_sup (f := Prod.snd) hkn
          have hsr := schwartzStarRevProd_seminorm_le r r F F kn.1 kn.2
          have hIic_le : (Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F ≤ q_F F := by
            refine Seminorm.le_def.mp (Finset.sup_mono ?_) F
            intro ab hab
            exact Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr
              ⟨(Finset.mem_Iic.mp hab).1.trans hk_le, (Finset.mem_Iic.mp hab).2.trans hn_le⟩)
          have hpow_le : (2 : ℝ) ^ (kn.2 + 1) ≤ (2 : ℝ) ^ (n_max + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hn_le 1)
          calc SchwartzMap.seminorm ℂ kn.1 kn.2 (schwartzStarRevProd r r F F)
              ≤ (2 : ℝ) ^ (kn.2 + 1) *
                  ((Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) *
                  ((Finset.Iic kn).sup (schwartzSeminormFamily ℂ (SpacetimeN r) ℂ) F) := hsr
            _ ≤ (2 : ℝ) ^ (n_max + 1) * (q_F F) * (q_F F) := by
                refine mul_le_mul (mul_le_mul hpow_le hIic_le (apply_nonneg _ _) (by positivity))
                  hIic_le (apply_nonneg _ _) (by positivity)
            _ = (2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2 := by ring
        have h5 : (C_nn : ℝ) * ((2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2) = (C_tot * q_F F) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        calc (W (r + r) (schwartzStarRevProd r r F F)).re
            ≤ (C_nn : ℝ) * s.sup (schwartzSeminormFamily ℂ (SpacetimeN (r + r)) ℂ)
                (schwartzStarRevProd r r F F) := h2.trans h3
          _ ≤ (C_nn : ℝ) * ((2 : ℝ) ^ (n_max + 1) * (q_F F) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 C_nn.coe_nonneg
          _ = (C_tot * q_F F) ^ 2 := h5
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _))] at habs
    refine continuous_of_continuousAt_zero L ?_
    unfold ContinuousAt; rw [map_zero]
    have hq_cont : Continuous q_F :=
      continuous_finset_sup_seminorm _
    have hlim : Tendsto (fun F ↦ C_tot * q_F F) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun F : SchwartzMap (SpacetimeN r) ℂ ↦ C_tot * q_F F) :=
        continuous_const.mul hq_cont
      simpa [map_zero, mul_zero] using h.tendsto 0
    exact squeeze_zero_norm hnorm_le hlim

theorem wightmanGNSState_zero (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (F : SchwartzMap (SpacetimeN 0) ℂ) :
    wightmanGNSState W hpos 0 F = F 0 • wightmanGNSVacuum W hpos := by
  have hF := schwartz0_eq_smul_vacTest0 F
  conv_lhs => rw [hF]
  rw [map_smul]; rfl

theorem wightmanGNSState_dense (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) :
    Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanGNSState W hpos r)) :
      Set (wightmanGNSHilbert W hpos)) := by
  classical
  have hsub : Set.range ((↑) : BorchersQuot W hpos → wightmanGNSHilbert W hpos) ⊆
      (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanGNSState W hpos r)) :
        Set (wightmanGNSHilbert W hpos)) := by
    rintro _ ⟨q, rfl⟩
    refine Quotient.inductionOn' q fun φ ↦ ?_
    change wightmanGNSEmbed W hpos φ ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanGNSState W hpos r))
    have hsum : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span ?_
    exact Set.mem_iUnion.mpr ⟨r, ⟨φ r, rfl⟩⟩
  exact (UniformSpace.Completion.denseRange_coe (α := BorchersQuot W hpos)).mono hsub

theorem wightmanGNSState_inner_general (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (r s : ℕ)
    (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ) :
    ⟪wightmanGNSState W hpos r F, wightmanGNSState W hpos s G⟫_ℂ =
      W (r + s) (schwartzStarRevProd r s F G) := by
  change ⟪wightmanGNSEmbed W hpos (DFinsupp.single r F),
    wightmanGNSEmbed W hpos (DFinsupp.single s G)⟫_ℂ = _
  rw [wightmanGNSEmbed_inner, borchersForm_single]

theorem wightmanGNSState_inner (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪wightmanGNSState W hpos r (schwartzProdOfCpt r R f hR hf),
      wightmanGNSState W hpos s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      W (r + s) (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg)) := by
  rw [wightmanGNSState_inner_general, schwartzStarRevProd_prodOfCpt]

/-- Helper: `schwartzStarRevProd 0 r vacTest0 F` casts `F : 𝓢((ℝ^4)^r, ℂ)` to `𝓢((ℝ^4)^{0+r}, ℂ)`. -/
theorem wightmanGNSState_vacuum_inner (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W) (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    ⟪wightmanGNSVacuum W hpos, wightmanGNSState W hpos r F⟫_ℂ =
      W (0 + r) (schwartzStarRevProd 0 r vacTest0 F) := by
  change ⟪wightmanGNSState W hpos 0 vacTest0, wightmanGNSState W hpos r F⟫_ℂ = _
  exact wightmanGNSState_inner_general W hpos 0 r vacTest0 F

/-- Linear Poincaré action on `BorchersAlg` acting componentwise by `schwartzPoincareN r g`. -/
private def borchersPoincareAlgAct (g : PoincareProper4D) : BorchersAlg →ₗ[ℂ] BorchersAlg :=
  DFinsupp.lsum ℂ fun r ↦
    (borchersSingleLM r).comp
      ({ toFun := schwartzPoincareN r g
         map_add' := fun F₁ F₂ ↦ by ext x; simp [schwartzPoincareN_apply]
         map_smul' := fun c F ↦ by ext x; simp [schwartzPoincareN_apply] } :
        SchwartzMap (SpacetimeN r) ℂ →ₗ[ℂ] SchwartzMap (SpacetimeN r) ℂ)

private lemma borchersPoincareAlgAct_single (g : PoincareProper4D) (r : ℕ)
    (F : SchwartzMap (SpacetimeN r) ℂ) :
    borchersPoincareAlgAct g (DFinsupp.single r F) = DFinsupp.single r (schwartzPoincareN r g F) := by
  simp [borchersPoincareAlgAct]

private lemma borchersPoincareAlgAct_one (φ : BorchersAlg) :
    borchersPoincareAlgAct 1 φ = φ := by
  classical
  have hsum : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [borchersPoincareAlgAct_single, schwartzPoincareN_one]

private lemma borchersPoincareAlgAct_mul (g₁ g₂ : PoincareProper4D) (φ : BorchersAlg) :
    borchersPoincareAlgAct (g₁ * g₂) φ = borchersPoincareAlgAct g₁ (borchersPoincareAlgAct g₂ φ) := by
  classical
  have hsum : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [borchersPoincareAlgAct_single, borchersPoincareAlgAct_single, borchersPoincareAlgAct_single,
    schwartzPoincareN_mul]

private lemma borchersForm_poincare_inv {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    (g : PoincareProper4D) (φ ψ : BorchersAlg) :
    borchersForm W (borchersPoincareAlgAct g φ) (borchersPoincareAlgAct g ψ) = borchersForm W φ ψ := by
  classical
  have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
  have hψ : ψ = ∑ s ∈ ψ.support, DFinsupp.single s (ψ s) := by
    simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := ψ)).symm
  conv_lhs => rw [hφ, hψ]
  conv_rhs => rw [hφ, hψ]
  rw [map_sum, map_sum]
  have hsum_L : ∀ (s₁ : Finset ℕ) (f₁ : ℕ → BorchersAlg) (y : BorchersAlg),
      borchersForm W (∑ r ∈ s₁, f₁ r) y = ∑ r ∈ s₁, borchersForm W (f₁ r) y := by
    intro s₁ f₁ y
    induction s₁ using Finset.cons_induction with
    | empty => simp [borchersForm_zero_left]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, borchersForm_add_left, ih]
  have hsum_R : ∀ (x : BorchersAlg) (s₂ : Finset ℕ) (f₂ : ℕ → BorchersAlg),
      borchersForm W x (∑ r ∈ s₂, f₂ r) = ∑ r ∈ s₂, borchersForm W x (f₂ r) := by
    intro x s₂ f₂
    induction s₂ using Finset.cons_induction with
    | empty => simp [borchersForm_zero_right]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, borchersForm_add_right, ih]
  rw [hsum_L, hsum_L]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hsum_R, hsum_R]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [borchersPoincareAlgAct_single, borchersPoincareAlgAct_single, borchersForm_single,
    borchersForm_single, schwartzStarRevProd_poincare, schwartzPoincareN, hW_shift, hW_lorentz]

/-- **WB10d (UNITARY `PoincareProper4D` REPRESENTATION ON `wightmanGNSHilbert W hpos`):**
    Constructed directly from `hW_shift` + `hW_lorentz` via isometric quotient lift + completion
    extension (Clay Spec §51.7 Item 4). -/
def wightmanGNSPoincare (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    (g : PoincareProper4D) :
    wightmanGNSHilbert W hpos →L[ℂ] wightmanGNSHilbert W hpos := by
  let qLin : BorchersQuot W hpos →ₗ[ℂ] BorchersQuot W hpos :=
    Submodule.mapQ (borchersNull W hpos) (borchersNull W hpos) (borchersPoincareAlgAct g) (by
      intro φ hφ
      change (borchersForm W (borchersPoincareAlgAct g φ) (borchersPoincareAlgAct g φ)).re = 0
      rw [borchersForm_poincare_inv hW_shift hW_lorentz g]
      exact hφ)
  let qCLM : BorchersQuot W hpos →L[ℂ] BorchersQuot W hpos :=
    LinearMap.mkContinuous qLin 1 fun q ↦ by
      refine Quotient.inductionOn' q fun φ ↦ ?_
      rw [one_mul]
      have hsq : ‖qLin (Submodule.Quotient.mk φ)‖ ^ 2 = ‖(Submodule.Quotient.mk φ : BorchersQuot W hpos)‖ ^ 2 := by
        have h1 : ‖qLin (Submodule.Quotient.mk φ)‖ ^ 2 =
            (borchersForm W (borchersPoincareAlgAct g φ) (borchersPoincareAlgAct g φ)).re := by
          have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (qLin (Submodule.Quotient.mk φ))
          have hre := congrArg Complex.re this
          simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
          exact hre.symm
        have h2 : ‖(Submodule.Quotient.mk φ : BorchersQuot W hpos)‖ ^ 2 = (borchersForm W φ φ).re := by
          have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Submodule.Quotient.mk φ : BorchersQuot W hpos)
          have hre := congrArg Complex.re this
          simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
          exact hre.symm
        rw [h1, h2, borchersForm_poincare_inv hW_shift hW_lorentz g]
      have habs := sq_le_sq.mp hsq.le
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  exact qCLM.completion

theorem wightmanGNSPoincare_embed (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    (g : PoincareProper4D) (φ : BorchersAlg) :
    wightmanGNSPoincare W hpos hW_shift hW_lorentz g (wightmanGNSEmbed W hpos φ) =
      wightmanGNSEmbed W hpos (borchersPoincareAlgAct g φ) := by
  simp only [wightmanGNSPoincare, wightmanGNSEmbed, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe, UniformSpace.Completion.coe_toComplL,
    ContinuousLinearMap.completion_apply_coe]
  rfl

/-- **WB10e (ALL FIVE POINCARÉ LAWS `hU_one`, `hU_mul`, `hU_vacuum`, `hU_unitary`, `hState_poincare`):** -/
theorem wightmanGNSPoincare_laws (W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ)
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F) :
    let U := wightmanGNSPoincare W hpos hW_shift hW_lorentz
    U 1 = ContinuousLinearMap.id ℂ (wightmanGNSHilbert W hpos) ∧
    (∀ g₁ g₂ : PoincareProper4D, U (g₁ * g₂) = (U g₁).comp (U g₂)) ∧
    (∀ g : PoincareProper4D, U g (wightmanGNSVacuum W hpos) = wightmanGNSVacuum W hpos) ∧
    (∀ (g : PoincareProper4D) (x y : wightmanGNSHilbert W hpos), ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN r) ℂ),
      U ⟨a, Λ⟩ (wightmanGNSState W hpos r F) =
        wightmanGNSState W hpos r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))) := by
  intro U
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (U 1).continuous continuous_id
    | ih q =>
      refine Quotient.inductionOn' q fun φ ↦ ?_
      change U 1 (wightmanGNSEmbed W hpos φ) = wightmanGNSEmbed W hpos φ
      rw [wightmanGNSPoincare_embed, borchersPoincareAlgAct_one]
  · intro g₁ g₂
    refine ContinuousLinearMap.ext fun x ↦ ?_
    induction x using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (U (g₁ * g₂)).continuous ((U g₁).comp (U g₂)).continuous
    | ih q =>
      refine Quotient.inductionOn' q fun φ ↦ ?_
      change U (g₁ * g₂) (wightmanGNSEmbed W hpos φ) =
        U g₁ (U g₂ (wightmanGNSEmbed W hpos φ))
      rw [wightmanGNSPoincare_embed, wightmanGNSPoincare_embed, wightmanGNSPoincare_embed,
        borchersPoincareAlgAct_mul]
  · intro g
    change U g (wightmanGNSEmbed W hpos (DFinsupp.single 0 vacTest0)) = _
    rw [wightmanGNSPoincare_embed, borchersPoincareAlgAct_single]
    have hv0 : schwartzPoincareN 0 g vacTest0 = vacTest0 := by
      ext x; simp [schwartzPoincareN_apply]
    rw [hv0]; rfl
  · intro g x y
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        (continuous_inner.comp (((U g).continuous.comp continuous_fst).prodMk
          ((U g).continuous.comp continuous_snd)))
        continuous_inner
    | ih q₁ q₂ =>
      refine Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ ?_
      change ⟪U g (wightmanGNSEmbed W hpos φ), U g (wightmanGNSEmbed W hpos ψ)⟫_ℂ =
        ⟪wightmanGNSEmbed W hpos φ, wightmanGNSEmbed W hpos ψ⟫_ℂ
      rw [wightmanGNSPoincare_embed, wightmanGNSPoincare_embed, wightmanGNSEmbed_inner,
        wightmanGNSEmbed_inner, borchersForm_poincare_inv hW_shift hW_lorentz g]
  · intro r a Λ F
    change U ⟨a, Λ⟩ (wightmanGNSEmbed W hpos (DFinsupp.single r F)) = _
    rw [wightmanGNSPoincare_embed, borchersPoincareAlgAct_single]
    rfl

/-- **WB11a (CANONICAL UNITARY EQUIVALENCE TO ANY CYCLIC COMPLETE COMPLEX HILBERT SPACE `K`):**
    Any complete complex Hilbert space `(K, Ω_K, Ψ)` with cyclic continuous `Ψ r : 𝓢_r →L[ℂ] K`
    matching the Borchers inner products of `W` is canonically unitarily equivalent to
    `wightmanGNSHilbert W hpos`, transferring `U_poincare` directly onto `K`! -/
theorem gns_unitary_bridge_to_hilbert
    {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Ω_K : K) (Ψ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] K)
    (hΨ_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ 0 F = F 0 • Ω_K)
    (hΨ_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ r)) : Set K))
    (hΨ_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ r F, Ψ s G⟫_ℂ = W (r + s) (schwartzStarRevProd r s F G)) :
    ∃ (V : wightmanGNSHilbert W hpos ≃ₗᵢ[ℂ] K) (U_K : PoincareProper4D → (K →L[ℂ] K)),
      V (wightmanGNSVacuum W hpos) = Ω_K ∧
      (∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ), V (wightmanGNSState W hpos r F) = Ψ r F) ∧
      U_K 1 = ContinuousLinearMap.id ℂ K ∧
      (∀ g₁ g₂ : PoincareProper4D, U_K (g₁ * g₂) = (U_K g₁).comp (U_K g₂)) ∧
      (∀ g : PoincareProper4D, U_K g Ω_K = Ω_K) ∧
      (∀ (g : PoincareProper4D) (x y : K), ⟪U_K g x, U_K g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN r) ℂ),
        U_K ⟨a, Λ⟩ (Ψ r F) = Ψ r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))) := by
  classical
  -- Step 1: Linear map `evalΨ : BorchersAlg →ₗ[ℂ] K` preserving the inner product
  let evalΨ : BorchersAlg →ₗ[ℂ] K := DFinsupp.lsum ℂ fun r ↦ (Ψ r).toLinearMap
  have heval_single : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      evalΨ (DFinsupp.single r F) = Ψ r F := fun r F ↦ by simp [evalΨ]
  have heval_inner : ∀ φ ψ : BorchersAlg, ⟪evalΨ φ, evalΨ ψ⟫_ℂ = borchersForm W φ ψ := by
    intro φ ψ
    have hφ : φ = ∑ r ∈ φ.support, DFinsupp.single r (φ r) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := φ)).symm
    have hψ : ψ = ∑ s ∈ ψ.support, DFinsupp.single s (ψ s) := by
      simpa only [DFinsupp.sum] using (DFinsupp.sum_single (f := ψ)).symm
    conv_lhs => rw [hφ, hψ]
    conv_rhs => rw [hφ, hψ]
    rw [map_sum, map_sum, sum_inner]
    have hsum_L : ∀ (s₁ : Finset ℕ) (f₁ : ℕ → BorchersAlg) (y : BorchersAlg),
        borchersForm W (∑ r ∈ s₁, f₁ r) y = ∑ r ∈ s₁, borchersForm W (f₁ r) y := by
      intro s₁ f₁ y
      induction s₁ using Finset.cons_induction with
      | empty => simp [borchersForm_zero_left]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, borchersForm_add_left, ih]
    have hsum_R : ∀ (x : BorchersAlg) (s₂ : Finset ℕ) (f₂ : ℕ → BorchersAlg),
        borchersForm W x (∑ r ∈ s₂, f₂ r) = ∑ r ∈ s₂, borchersForm W x (f₂ r) := by
      intro x s₂ f₂
      induction s₂ using Finset.cons_induction with
      | empty => simp [borchersForm_zero_right]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, borchersForm_add_right, ih]
    rw [hsum_L]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, hsum_R]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [heval_single, heval_single, borchersForm_single, hΨ_inner]
  -- Step 2: Extend `evalΨ` directly to a linear isometry `V_iso : wightmanGNSHilbert W hpos →ₗᵢ[ℂ] K`
  have h_dense : DenseRange (wightmanGNSEmbed W hpos) := by
    refine (UniformSpace.Completion.denseRange_coe (α := BorchersQuot W hpos)).mono ?_
    rintro _ ⟨q, rfl⟩
    refine Quotient.inductionOn' q fun φ ↦ ?_
    exact ⟨φ, rfl⟩
  have h_norm : ∀ φ : BorchersAlg, ‖evalΨ φ‖ = ‖wightmanGNSEmbed W hpos φ‖ := by
    intro φ
    have hsq : ‖evalΨ φ‖ ^ 2 = ‖wightmanGNSEmbed W hpos φ‖ ^ 2 := by
      have h1 := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (evalΨ φ))
      simp only [heval_inner, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h1
      rw [wightmanGNSEmbed_norm_sq, h1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let V_iso : wightmanGNSHilbert W hpos →ₗᵢ[ℂ] K :=
    evalΨ.extendOfIsometry (e := wightmanGNSEmbed W hpos) h_dense h_norm
  -- Step 3: Surjectivity of `V_iso` from closed complete range + dense span of `Ψ r`
  have hV_state : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      V_iso (wightmanGNSState W hpos r F) = Ψ r F := fun r F ↦ by
    change V_iso (wightmanGNSEmbed W hpos (DFinsupp.single r F)) = Ψ r F
    rw [LinearMap.extendOfIsometry_eq, heval_single]
  have hV_surj : Function.Surjective V_iso := by
    have hclosed : IsClosed (Set.range V_iso) :=
      V_iso.isometry.isUniformInducing.isComplete_range.isClosed
    have hsub : (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ r)) : Set K) ⊆ Set.range V_iso := by
      intro y hy
      have hmem : y ∈ LinearMap.range V_iso.toLinearMap := by
        refine Submodule.span_le.mpr ?_ hy
        rintro _ ⟨_, ⟨r, rfl⟩, ⟨F, rfl⟩⟩
        exact ⟨wightmanGNSState W hpos r F, hV_state r F⟩
      exact hmem
    intro y
    have hdense_rng : Dense (Set.range V_iso) := hΨ_dense.mono hsub
    have huniv : Set.range V_iso = Set.univ := by
      rw [← hclosed.closure_eq, hdense_rng.closure_eq]
    rw [← Set.mem_range, huniv]
    trivial
  let V : wightmanGNSHilbert W hpos ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective V_iso hV_surj
  have hV_coe : ∀ x, V x = V_iso x := fun _ ↦ rfl
  have hV_state' : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
      V (wightmanGNSState W hpos r F) = Ψ r F := fun r F ↦ hV_state r F
  have hV_vac : V (wightmanGNSVacuum W hpos) = Ω_K := by
    have h0 := hV_state' 0 vacTest0
    have hv : Ψ 0 vacTest0 = Ω_K := by rw [hΨ_zero, vacTest0_apply, one_smul]
    exact h0.trans hv
  -- Step 4: Transfer `wightmanGNSPoincare` onto `K` by conjugating with `V`
  let U_W := wightmanGNSPoincare W hpos hW_shift hW_lorentz
  have hUW := wightmanGNSPoincare_laws W hpos hW_shift hW_lorentz
  let U_K : PoincareProper4D → (K →L[ℂ] K) := fun g ↦
    V.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((U_W g).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨V, U_K, hV_vac, hV_state', ?_, ?_, ?_, ?_, ?_⟩
  · ext y; dsimp [U_K, U_W]; rw [hUW.1]; simp
  · intro g₁ g₂; ext y; dsimp [U_K, U_W]; rw [hUW.2.1 g₁ g₂]; simp
  · intro g
    dsimp [U_K, U_W]
    have hsymm : V.symm Ω_K = wightmanGNSVacuum W hpos := by
      rw [← hV_vac, V.symm_apply_apply]
    change V (U_W g (V.symm Ω_K)) = Ω_K
    rw [hsymm, hUW.2.2.1 g, hV_vac]
  · intro g x y
    change ⟪V (U_W g (V.symm x)), V (U_W g (V.symm y))⟫_ℂ = ⟪x, y⟫_ℂ
    rw [V.inner_map_map, hUW.2.2.2.1 g, V.symm.inner_map_map]
  · intro r a Λ F
    change V (U_W ⟨a, Λ⟩ (V.symm (Ψ r F))) = _
    have hsymm : V.symm (Ψ r F) = wightmanGNSState W hpos r F := by
      rw [← hV_state' r F, V.symm_apply_apply]
    rw [hsymm, hUW.2.2.2.2 r a Λ F, hV_state']

/-- **WB11b (SPECIALIZATION TO `OSHilbertC D`):**
    Direct canonical unitary equivalence `wightmanGNSHilbert W hpos ≃ₗᵢ[ℂ] OSHilbertC D`
    intertwining vacuum `Cx.ofReal (osVacuum D)`, every `wightmanState r`, and transferring
    the full unitary `PoincareProper4D` representation onto `OSHilbertC D`! -/
theorem gns_unitary_bridge_to_OSHilbertC {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Aperanton.OSData E)
    {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    (Ψ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] OSHilbertC D)
    (hΨ_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ 0 F = F 0 • Cx.ofReal (osVacuum D))
    (hΨ_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ r)) : Set (OSHilbertC D)))
    (hΨ_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ r F, Ψ s G⟫_ℂ = W (r + s) (schwartzStarRevProd r s F G)) :
    ∃ (V : wightmanGNSHilbert W hpos ≃ₗᵢ[ℂ] OSHilbertC D)
      (U_OS : PoincareProper4D → (OSHilbertC D →L[ℂ] OSHilbertC D)),
      V (wightmanGNSVacuum W hpos) = Cx.ofReal (osVacuum D) ∧
      (∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ), V (wightmanGNSState W hpos r F) = Ψ r F) ∧
      U_OS 1 = ContinuousLinearMap.id ℂ (OSHilbertC D) ∧
      (∀ g₁ g₂ : PoincareProper4D, U_OS (g₁ * g₂) = (U_OS g₁).comp (U_OS g₂)) ∧
      (∀ g : PoincareProper4D, U_OS g (Cx.ofReal (osVacuum D)) = Cx.ofReal (osVacuum D)) ∧
      (∀ (g : PoincareProper4D) (x y : OSHilbertC D), ⟪U_OS g x, U_OS g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN r) ℂ),
        U_OS ⟨a, Λ⟩ (Ψ r F) = Ψ r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))) :=
  gns_unitary_bridge_to_hilbert hpos hW_shift hW_lorentz (Cx.ofReal (osVacuum D)) Ψ
    hΨ_zero hΨ_dense hΨ_inner

/-- **WB12a (UNIQUENESS OF BOUNDARY WIGHTMAN DISTRIBUTIONS FROM `tubeFn`):**
    If two `TemperedDistribution (SpacetimeN (m + 1)) ℂ` share the same `tubeFn` boundary limit
    along any `η ∈ ForwardCone4D`, they are identically equal. -/
theorem wightman_unique_of_tube_boundary {m : ℕ}
    (T : (Fin m → Fin 4 → ℂ) → ℂ)
    (W₁ W₂ : TemperedDistribution (SpacetimeN (m + 1)) ℂ)
    (η : Spacetime4) (_hη : η ∈ ForwardCone4D)
    (h1 : ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Filter.Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (W₁ F)))
    (h2 : ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Filter.Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * T (minkowskiTubeDiff m η ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (W₂ F))) :
    W₁ = W₂ := by
  ext F
  exact tendsto_nhds_unique (h1 F) (h2 F)

/-- **WB12b (GNS UNITARY UNIQUENESS OF CYCLIC WIGHTMAN REPRESENTATIONS):**
    Any two cyclic complex Hilbert representations `(H₁, Ω₁, Ψ₁)` and `(H₂, Ω₂, Ψ₂)` matching the
    same Borchers-positive Poincaré-invariant Wightman family `W` are canonically unitarily
    equivalent via `V : H₁ ≃ₗᵢ[ℂ] H₂` intertwining vacuum and every state map `Ψ r`. -/
theorem core_gns_unitary_unique
    {W : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ}
    (hpos : BorchersPosDef W)
    (hW_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzShiftN n a F) = W n F)
    (hW_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W n (schwartzLorentzN n Λ F) = W n F)
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (Ω₁ : H₁) (Ψ₁ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] H₁)
    (h1_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ₁ 0 F = F 0 • Ω₁)
    (h1_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ₁ r)) : Set H₁))
    (h1_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ₁ r F, Ψ₁ s G⟫_ℂ = W (r + s) (schwartzStarRevProd r s F G))
    (Ω₂ : H₂) (Ψ₂ : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] H₂)
    (h2_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, Ψ₂ 0 F = F 0 • Ω₂)
    (h2_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (Ψ₂ r)) : Set H₂))
    (h2_inner : ∀ (r s : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) (G : SchwartzMap (SpacetimeN s) ℂ),
      ⟪Ψ₂ r F, Ψ₂ s G⟫_ℂ = W (r + s) (schwartzStarRevProd r s F G)) :
    ∃ V : H₁ ≃ₗᵢ[ℂ] H₂,
      V Ω₁ = Ω₂ ∧ ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ), V (Ψ₁ r F) = Ψ₂ r F := by
  obtain ⟨V₁, _, hV1_vac, hV1_st, _⟩ :=
    gns_unitary_bridge_to_hilbert hpos hW_shift hW_lorentz Ω₁ Ψ₁ h1_zero h1_dense h1_inner
  obtain ⟨V₂, _, hV2_vac, hV2_st, _⟩ :=
    gns_unitary_bridge_to_hilbert hpos hW_shift hW_lorentz Ω₂ Ψ₂ h2_zero h2_dense h2_inner
  refine ⟨V₁.symm.trans V₂, ?_, ?_⟩
  · change V₂ (V₁.symm Ω₁) = Ω₂
    rw [← hV1_vac, V₁.symm_apply_apply, hV2_vac]
  · intro r F
    change V₂ (V₁.symm (Ψ₁ r F)) = Ψ₂ r F
    rw [← hV1_st r F, V₁.symm_apply_apply, hV2_st r F]

end BorchersGNS

/-! ## Section 4. Concrete Singular Pole Witness & Two-Sided Sharpness Controls (`WB13`–`WB14`) -/

/-- **WB13 (CONCRETE SINGULAR POLE TUBE FUNCTION `(ζ 0 0)⁻¹`):**
    Unbounded as `ε → 0⁺` (`1 / ε` blowup on the real boundary!), yet satisfies
    `DifferentiableOn ℂ poleTubeFn (ForwardTubeSet 1)` and `HasTubePolyBound 1 poleTubeFn`
    (`M = 0, p = 1`), yielding a genuine `η`-independent translation-invariant Sokhotski–Plemelj
    `TemperedDistribution (SpacetimeN 2) ℂ` via `WB4`–`WB5`. -/
def poleTubeFn (ζ : Fin 1 → Fin 4 → ℂ) : ℂ := (ζ 0 0)⁻¹

private lemma coneGap4D_le_time_coord {y : Spacetime4} : coneGap4D y ≤ y 0 := by
  rw [coneGap4D_eq]; linarith [spatialNorm3_nonneg y]

private lemma poleTubeFn_denom_ne_zero {ζ : Fin 1 → Fin 4 → ℂ} (hζ : ζ ∈ ForwardTubeSet 1) :
    ζ 0 0 ≠ 0 := by
  have hpos : 0 < (ζ 0 0).im := (hζ 0).1
  intro h0
  rw [h0, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

theorem poleTubeFn_holo : DifferentiableOn ℂ poleTubeFn (ForwardTubeSet 1) := by
  intro ζ hζ
  have hne : ζ 0 0 ≠ 0 := poleTubeFn_denom_ne_zero hζ
  have hd : DifferentiableAt ℂ (fun w : Fin 1 → Fin 4 → ℂ ↦ w 0 0) ζ := by fun_prop
  exact (hd.inv hne).differentiableWithinAt

theorem poleTubeFn_polyBound : HasTubePolyBound 1 poleTubeFn := by
  refine ⟨1, 0, 1, zero_le_one, fun ζ hζ ↦ ?_⟩
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [pow_zero, mul_one, one_mul, Nat.cast_one, zpow_neg_one]
  dsimp [poleTubeFn]
  rw [norm_inv]
  have hgap_pos : 0 < coneGap4D (imVec4 (ζ 0)) := coneGap4D_pos (hζ 0)
  have hgap_le : coneGap4D (imVec4 (ζ 0)) ≤ ‖ζ 0 0‖ :=
    coneGap4D_le_time_coord.trans ((le_abs_self _).trans (Complex.abs_im_le_norm (ζ 0 0)))
  exact inv_anti₀ hgap_pos hgap_le

/-- Concrete Sokhotski–Plemelj boundary `TemperedDistribution (SpacetimeN 2) ℂ` for `poleTubeFn`,
    proved `η`-independent across all `η ∈ ForwardCone4D` and translation-invariant (`WB13`). -/
theorem poleTubeFn_boundary_wightman :
    ∃ W : TemperedDistribution (SpacetimeN 2) ℂ,
      (∀ (η : Spacetime4), η ∈ ForwardCone4D →
        ∀ F : SchwartzMap (SpacetimeN 2) ℂ,
          Filter.Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN 2, F x * poleTubeFn (minkowskiTubeDiff 1 η ε x))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (W F))) ∧
      (∀ (a : Spacetime4) (F : SchwartzMap (SpacetimeN 2) ℂ),
        W (schwartzShiftN 2 a F) = W F) := by
  let η₀ : Spacetime4 := ![1, 0, 0, 0]
  have hη₀ : η₀ ∈ ForwardCone4D := ⟨by simp [η₀], by simp [η₀, minkowskiSq4]⟩
  refine ⟨tubeBoundaryWightman poleTubeFn poleTubeFn_holo poleTubeFn_polyBound η₀ hη₀,
    fun η hη F ↦ tubeBoundaryWightman_boundary_all poleTubeFn poleTubeFn_holo poleTubeFn_polyBound
      η₀ hη₀ η hη F,
    fun a F ↦ tubeBoundaryWightman_shift poleTubeFn poleTubeFn_holo poleTubeFn_polyBound
      η₀ hη₀ a F⟩

/-- **WB14a (TWO-SIDED SHARPNESS CONTROL — ESSENTIAL SINGULARITY REFUTES `HasTubePolyBound`):**
    `expInvTubeFn ζ = exp(i / ζ 0 0)` is holomorphic on `ForwardTubeSet 1` yet strictly violates
    `HasTubePolyBound 1` (since `exp(1/ε)` grows faster than every polynomial `C (1+ε)^M ε^(-p)`). -/
def expInvTubeFn (ζ : Fin 1 → Fin 4 → ℂ) : ℂ := Complex.exp (Complex.I / (ζ 0 0))

theorem expInvTubeFn_holo : DifferentiableOn ℂ expInvTubeFn (ForwardTubeSet 1) := by
  intro ζ hζ
  have hne : ζ 0 0 ≠ 0 := poleTubeFn_denom_ne_zero hζ
  have hd : DifferentiableAt ℂ (fun w : Fin 1 → Fin 4 → ℂ ↦ w 0 0) ζ := by fun_prop
  have harg : expInvTubeFn = fun w : Fin 1 → Fin 4 → ℂ ↦ Complex.exp (Complex.I * (w 0 0)⁻¹) := by
    funext w; simp [expInvTubeFn, div_eq_mul_inv]
  rw [harg]
  exact (((hd.inv hne).const_mul Complex.I).cexp).differentiableWithinAt

theorem expInvTubeFn_not_polyBound : ¬ HasTubePolyBound 1 expInvTubeFn := by
  rintro ⟨C, M, p, hC, hB⟩
  -- Test at `ζ_ε = ![I * ε, 0, 0, 0]` for small `0 < ε ≤ 1` where `‖expInvTubeFn ζ_ε‖ = exp(1/ε)`
  let A : ℝ := C * (2 : ℝ) ^ M * (Nat.factorial (p + 1) : ℝ)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  let t : ℝ := max 1 (A + 1)
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_gtA : A < t := lt_of_lt_of_le (lt_add_one A) (le_max_right _ _)
  let ε : ℝ := t⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr ht_pos
  have hε_le1 : ε ≤ 1 := (inv_le_one₀ ht_pos).mpr ht_ge1
  let ζ : Fin 1 → Fin 4 → ℂ := fun _ ↦ ![Complex.I * (ε : ℂ), 0, 0, 0]
  have hζ_mem : ζ ∈ ForwardTubeSet 1 := by
    intro j; fin_cases j
    have him : imVec4 (ζ 0) = ![ε, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ, imVec4]
    rw [him]
    exact ⟨by simp [hε_pos], by rw [minkowskiSq4_time_axis]; exact pow_pos hε_pos 2⟩
  have hbound := hB ζ hζ_mem
  rw [Fin.prod_univ_one, Fin.prod_univ_one, zpow_neg, zpow_natCast] at hbound
  have hgap : coneGap4D (imVec4 (ζ 0)) = ε := by
    have him : imVec4 (ζ 0) = ![ε, 0, 0, 0] := by ext μ; fin_cases μ <;> simp [ζ, imVec4]
    rw [him]; simp [coneGap4D]
  have hnorm_ζ : ‖ζ 0‖ = ε := by
    have hle : ‖ζ 0‖ ≤ ε := by
      rw [pi_norm_le_iff_of_nonneg hε_pos.le]; intro μ; fin_cases μ
      · simp [ζ, abs_of_pos hε_pos]
      · simp [ζ, hε_pos.le]
      · simp [ζ, hε_pos.le]
      · simp [ζ, hε_pos.le]
    have hge : ε ≤ ‖ζ 0‖ := by
      have h0 := norm_le_pi_norm (ζ 0) 0
      simpa [ζ, abs_of_pos hε_pos] using h0
    linarith
  have hval : ‖expInvTubeFn ζ‖ = Real.exp t := by
    dsimp [expInvTubeFn, ζ]
    have hdiv : Complex.I / (Complex.I * (ε : ℂ)) = (t : ℂ) := by
      have hIne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hεne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      rw [div_mul_eq_div_div, div_self hIne, one_div]
      simp [ε]
    rw [hdiv, Complex.norm_exp, Complex.ofReal_re]
  rw [hval, hnorm_ζ, hgap] at hbound
  have h1e_le : (1 + ε) ^ M ≤ (2 : ℝ) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
  have heps_inv : (ε ^ p)⁻¹ = t ^ p := by dsimp [ε]; rw [inv_pow, inv_inv]
  rw [heps_inv] at hbound
  have hrhs_le : C * (1 + ε) ^ M * t ^ p ≤ C * (2 : ℝ) ^ M * t ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1e_le hC) (by positivity)
  have hexp_ge : t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t ht_pos.le (p + 1)
  have hfac_pos : 0 < (Nat.factorial (p + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul_le : t ^ (p + 1) ≤ A * t ^ p := by
    have h1 : t ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ C * (2 : ℝ) ^ M * t ^ p :=
      hexp_ge.trans (hbound.trans hrhs_le)
    rw [div_le_iff₀ hfac_pos] at h1
    dsimp [A]; linarith
  rw [pow_succ] at hmul_le
  have hlt : A * t ^ p < t ^ p * t := by
    rw [mul_comm (t ^ p) t]
    exact mul_lt_mul_of_pos_right ht_gtA (pow_pos ht_pos p)
  linarith

/-- Negated trivial distribution family `W_neg 0 F = F 0` and `W_neg (n + 1) F = -(∫ F)` (`WB14b`). -/
def negDefWightman : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  | 0 => lebesgueTD 0
  | n + 1 => -lebesgueTD (n + 1)

/-- **WB14b (TWO-SIDED SHARPNESS CONTROL — NEGATIVE-DEFINITE FAMILY REFUTES `BorchersPosDef`):**
    `negDefWightman` obeys normalization (`W 0 F = F 0`), translation invariance (`hWightman_shift`),
    Lorentz invariance (`hWightman_lorentz`), AND locality (`hWightman_locality`) at EVERY order,
    yet strictly refutes `BorchersPosDef`! -/
theorem negDefWightman_refutes_borchersPos :
    (∀ F : SchwartzMap (SpacetimeN 0) ℂ, negDefWightman 0 F = F 0) ∧
    (∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      negDefWightman n (schwartzShiftN n a F) = negDefWightman n F) ∧
    (∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
      negDefWightman n (schwartzLorentzN n Λ F) = negDefWightman n F) ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
      negDefWightman n (schwartzPermN n σ F) = negDefWightman n F) ∧
    ¬ BorchersPosDef negDefWightman := by
  refine ⟨fun F ↦ lebesgue_zero_apply F, ?_, ?_, ?_, ?_⟩
  · intro n a F
    cases n with
    | zero => exact lebesgue_shift_invariant 0 a F
    | succ n =>
      change -(lebesgueTD (n + 1) (schwartzShiftN (n + 1) a F)) = -(lebesgueTD (n + 1) F)
      rw [lebesgue_shift_invariant]
  · intro n Λ F
    cases n with
    | zero => exact lebesgue_lorentz_invariant 0 Λ F
    | succ n =>
      change -(lebesgueTD (n + 1) (schwartzLorentzN (n + 1) Λ F)) = -(lebesgueTD (n + 1) F)
      rw [lebesgue_lorentz_invariant]
  · intro n σ F
    cases n with
    | zero => exact lebesgue_perm_invariant 0 σ F
    | succ n =>
      change -(lebesgueTD (n + 1) (schwartzPermN (n + 1) σ F)) = -(lebesgueTD (n + 1) F)
      rw [lebesgue_perm_invariant]
  · intro hpos
    classical
    let b0 : SchwartzMap Spacetime4 ℂ := cubeBump4D 1 one_pos 0
    let f : Fin 1 → SchwartzMap Spacetime4 ℂ := fun _ ↦ b0
    have hf_bdd : ∀ (k : Fin 1) (v : Spacetime4), f k v ≠ 0 → euclidNormSq4 v ≤ (2 : ℝ) ^ 2 := by
      intro k v hv
      have hc := cubeBump4DRaw_coord_lt_of_ne_zero one_pos hv
      rw [euclidNormSq4_eq]
      have h0 : (v 0) ^ 2 ≤ 1 := by
        have := (hc 0).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
      have h1 : (v 1) ^ 2 ≤ 1 := by
        have := (hc 1).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
      have h2 : (v 2) ^ 2 ≤ 1 := by
        have := (hc 2).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 2), abs_nonneg (v 2)]
      have h3 : (v 3) ^ 2 ≤ 1 := by
        have := (hc 3).le; simp only [Pi.zero_apply, sub_zero] at this
        nlinarith [sq_abs (v 3), abs_nonneg (v 3)]
      linarith
    let F1 : SchwartzMap (SpacetimeN 1) ℂ := schwartzProdOfCpt 1 2 f (by norm_num) hf_bdd
    have hnn := hpos.2 (DFinsupp.single 1 F1)
    rw [borchersForm_single] at hnn
    have hprod_eq := schwartzStarRevProd_prodOfCpt 1 1 2 (by norm_num) f f hf_bdd hf_bdd
    have hval : negDefWightman (1 + 1) (schwartzStarRevProd 1 1 F1 F1) =
        -(⟪∫ x : SpacetimeN 1, F1 x, ∫ x : SpacetimeN 1, F1 x⟫_ℂ) := by
      rw [hprod_eq]
      change -(lebesgueTD (1 + 1)
        (schwartzProdOfCpt (1 + 1) 2 (starRevAppend f f) (by norm_num) (starRevAppend_bdd hf_bdd hf_bdd))) = _
      rw [lebesgueTD_apply, triv_state_inner]
    rw [hval, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hnn
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.neg_re, Complex.ofReal_re] at hnn
    have hb0_int : Integrable (⇑b0) (volume : Measure Spacetime4) := b0.integrable
    have hInt_pos : 0 < (∫ v : Spacetime4, (b0 v).re) := by
      have hreal : ∀ v : Spacetime4, 0 ≤ (b0 v).re ∧ (b0 v).im = 0 := fun v ↦ by
        dsimp [b0, cubeBump4D]
        change 0 ≤ (∏ μ : Fin 4, ((bump1DRad 1 one_pos (v μ - 0) : ℝ) : ℂ)).re ∧
          (∏ μ : Fin 4, ((bump1DRad 1 one_pos (v μ - 0) : ℝ) : ℂ)).im = 0
        rw [← Complex.ofReal_prod, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨Finset.prod_nonneg fun μ _ ↦ (bump1DRad 1 one_pos).nonneg, rfl⟩
      exact integral_pos_of_integrable_nonneg_nonzero
        (Complex.continuous_re.comp b0.continuous)
        (Complex.reCLM.integrable_comp hb0_int)
        (fun v ↦ (hreal v).1) (cubeBump4D_re_center_pos 1 one_pos 0).ne'
    have hF1_int : (∫ x : SpacetimeN 1, F1 x) = ∫ v : Spacetime4, b0 v := by
      rw [integral_prodOfCpt, Fin.prod_univ_one]
    have hF1_re : (∫ x : SpacetimeN 1, F1 x).re = ∫ v : Spacetime4, (b0 v).re := by
      rw [hF1_int]
      have := Complex.reCLM.integral_comp_comm hb0_int
      simpa using this.symm
    have hnorm_pos : 0 < ‖∫ x : SpacetimeN 1, F1 x‖ :=
      lt_of_lt_of_le (by rw [← hF1_re] at hInt_pos; exact hInt_pos) (Complex.re_le_norm _)
    nlinarith [sq_pos_of_pos hnorm_pos]

/-! ## Section 5. Boundary Audit Verification Checks (Checks 7, 8 & §4.1 Adaptive Cone Radius) -/

/-- **Audit Check 7 (`isOpen_spacelikePairSet`):**
    For any adjacent pair `(i, i + 1)`, the real Minkowski spacelike configuration set
    `{x : SpacetimeN (m + 1) | minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0}` is open in `(ℝ^4)^{m+1}`. -/
theorem isOpen_spacelikePairSet (m : ℕ) (i : Fin (m + 1)) (hi : i.1 + 1 < m + 1) :
    IsOpen {x : SpacetimeN (m + 1) | minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0} := by
  have hc : Continuous (fun x : SpacetimeN (m + 1) ↦ minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩)) := by
    unfold minkowskiSq4; fun_prop
  exact isOpen_Iio.preimage hc

/-- **Audit Check 8a (`strictTimeOrdered_mem_offDiag4D`):**
    Strict Euclidean time ordering `τ_0 < τ_1 < … < τ_{n-1}` enforces pairwise coincidence
    avoidance `(τ_i, x⃗_i) ≠ (τ_j, x⃗_j)` for all `i ≠ j`, placing `x` in `OffDiag4D n`. -/
theorem strictTimeOrdered_mem_offDiag4D {n : ℕ} {x : SpacetimeN n}
    (hmono : StrictMono (fun k : Fin n ↦ x k 0)) :
    x ∈ OffDiag4D n := by
  intro i j hij heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hmono hlt).ne (congrFun heq 0)
  · exact (hmono hgt).ne (congrFun heq 0).symm

/-- **Audit Check 8b (`strictTimeOrderedSep_mem_offDiagSchwartz`):**
    Any bounded-support Schwartz test function `F` whose support satisfies uniform time-ordering
    separation `δ ≤ x j 0 - x i 0` (`i < j`, `δ > 0`) belongs to `OffDiagSchwartzSubmodule n`. -/
theorem strictTimeOrderedSep_mem_offDiagSchwartz {n : ℕ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (F : SchwartzMap (SpacetimeN n) ℂ)
    (hbdd : ∀ x : SpacetimeN n, F x ≠ 0 → ∀ k : Fin n, euclidNormSq4 (x k) ≤ R ^ 2)
    (htime : ∀ x : SpacetimeN n, F x ≠ 0 → ∀ i j : Fin n, i.1 < j.1 → δ ≤ x j 0 - x i 0) :
    F ∈ OffDiagSchwartzSubmodule n := by
  refine ⟨δ, R, hδ, hR, fun x hx ↦ ⟨hbdd x hx, fun i j hij ↦ ?_⟩⟩
  rw [euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h := htime x hx i j hlt
    nlinarith [sq_nonneg (x i 1 - x j 1), sq_nonneg (x i 2 - x j 2), sq_nonneg (x i 3 - x j 3)]
  · have h := htime x hx j i hgt
    nlinarith [sq_nonneg (x i 1 - x j 1), sq_nonneg (x i 2 - x j 2), sq_nonneg (x i 3 - x j 3)]

/-- **Audit §4.1 (`adaptiveConeRadius`):**
    Adaptive bump-smearing radius `ρ(ζ) = (1 / 4) * min_j (coneGap4D (imVec4 (ζ j)) / √2)`
    coupled to the forward-cone boundary distance on `ForwardTubeSet (m + 1)`. -/
def adaptiveConeRadius (m : ℕ) (ζ : Fin (m + 1) → Fin 4 → ℂ) : ℝ :=
  (1 / 4) * Finset.univ.inf' Finset.univ_nonempty
    (fun j : Fin (m + 1) ↦ coneGap4D (imVec4 (ζ j)) / Real.sqrt 2)

/-- **Audit §4.1 (`adaptiveConeRadius_pos_and_half_split`):**
    For every `ζ ∈ ForwardTubeSet (m + 1)`, `0 < adaptiveConeRadius m ζ`, every halved imaginary
    part `(1 / 2) • imVec4 (ζ j)` remains strictly inside `ForwardCone4D`, and
    `4 * √2 * adaptiveConeRadius m ζ ≤ coneGap4D (imVec4 (ζ j))` for all `j`. -/
theorem adaptiveConeRadius_pos_and_half_split {m : ℕ} {ζ : Fin (m + 1) → Fin 4 → ℂ}
    (hζ : ζ ∈ ForwardTubeSet (m + 1)) :
    0 < adaptiveConeRadius m ζ ∧
    (∀ j : Fin (m + 1), ((1 / 2 : ℝ) • imVec4 (ζ j)) ∈ ForwardCone4D ∧
      coneGap4D ((1 / 2 : ℝ) • imVec4 (ζ j)) = (1 / 2) * coneGap4D (imVec4 (ζ j)) ∧
      4 * Real.sqrt 2 * adaptiveConeRadius m ζ ≤ coneGap4D (imVec4 (ζ j))) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨?_, fun j ↦ ⟨?_, coneGap4D_smul (by norm_num : (0 : ℝ) ≤ 1 / 2) (imVec4 (ζ j)), ?_⟩⟩
  · unfold adaptiveConeRadius
    refine mul_pos (by norm_num) ?_
    rw [Finset.lt_inf'_iff]
    intro j _
    exact div_pos (coneGap4D_pos (hζ j)) hsqrt
  · refine ⟨mul_pos (by norm_num) (hζ j).1, ?_⟩
    have hsq : minkowskiSq4 ((1 / 2 : ℝ) • imVec4 (ζ j)) = (1 / 4) * minkowskiSq4 (imVec4 (ζ j)) := by
      unfold minkowskiSq4; dsimp; ring
    rw [hsq]
    exact mul_pos (by norm_num) (hζ j).2
  · unfold adaptiveConeRadius
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (m + 1) ↦ coneGap4D (imVec4 (ζ k)) / Real.sqrt 2) ≤
        coneGap4D (imVec4 (ζ j)) / Real.sqrt 2 :=
      Finset.inf'_le _ (Finset.mem_univ j)
    have hmul := mul_le_mul_of_nonneg_left hinf hsqrt.le
    have hcancel : Real.sqrt 2 * (coneGap4D (imVec4 (ζ j)) / Real.sqrt 2) =
        coneGap4D (imVec4 (ζ j)) := mul_div_cancel₀ _ hsqrt.ne'
    linarith

end

end Aperanton.OSWightmanBoundaryAndLocality4D

#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.convex_forwardCone4D
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.coneGap4D_convex_ge_min
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.convex_forwardTubeSet
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.integrable_tubePairing
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.norm_tubePairing_le
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.hasDerivAt_tubePairing
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubePairing_taylor_eq
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tendsto_tubePairing_boundary
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubeBoundaryWightman_indep_eta
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubeBoundaryWightman_boundary_all
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubeBoundaryWightman_shift
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubeBoundaryWightman_lorentz
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.complexBoost01_imag_wickDiff
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.exists_tilt_angle_both_in_tube
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.tubeFn_tilt_swap_eq_of_o4_and_perm
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightman_twoPoint_locality_of_tubePolyBound
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightman_nPoint_locality_of_face_limit
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.schwartzStarRevProd_prodOfCpt
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSEmbed_inner
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSEmbed_norm_sq
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSVacuum_norm
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSState_zero
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSState_dense
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSState_inner_general
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSState_inner
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSState_vacuum_inner
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSPoincare_embed
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightmanGNSPoincare_laws
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.gns_unitary_bridge_to_hilbert
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.gns_unitary_bridge_to_OSHilbertC
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.wightman_unique_of_tube_boundary
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.core_gns_unitary_unique
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.poleTubeFn_holo
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.poleTubeFn_polyBound
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.poleTubeFn_boundary_wightman
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.expInvTubeFn_holo
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.expInvTubeFn_not_polyBound
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.negDefWightman_refutes_borchersPos
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.isOpen_spacelikePairSet
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.strictTimeOrdered_mem_offDiag4D
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.strictTimeOrderedSep_mem_offDiagSchwartz
#print axioms Aperanton.OSWightmanBoundaryAndLocality4D.adaptiveConeRadius_pos_and_half_split
