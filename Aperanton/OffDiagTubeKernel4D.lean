/-
  Aperanton/OffDiagTubeKernel4D.lean -- ROWS E6 (ii), E6 (iii), AND E7 OF THE CLAY SPEC PAGE'S
  SECTION 56: THE HOLOMORPHIC KERNEL ON THE FORWARD TUBE AND THE UNCONDITIONAL CLOSURE OF WALL W0
  (`TubeWall S`, YM RECORD §5.2 (vii)).

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), rows E6 (ii),
  E6 (iii), and E7, and their by-hand proofs in 56.4.

  What is proved, with no datum.
   `shiftGap`, `tubeCoord`: the affine gap shift `ζ ↦ ζ - 2 s₀` and the Wick/Minkowski linear
       equivalence `(z_j^0, z⃗_j) ↦ (-i z_j^0, z⃗_j)` between the forward tube
       `{z | ∀ j, imVec4 (z j) ∈ ForwardCone4D}` and `tubeSet m 3` (`tubeCoord_mem_tubeSet_iff`),
       carrying `wickDiff m u` to `realPt (gapD u) (gapY u)` (`tubeCoord_wickDiff`).
   `tendsto_integral_smul_trCls_prodBump`: for every Schwartz `F`, `[F] = lim_k ∫ F(u) [Ψ^{N₀+k}_u]`
       in `L¹` (row E3 (b) + continuity of translations in `L¹`).

  What is proved UNCONDITIONALLY for EVERY family `S` with `1 ≤ C₀`, `OffDiagLimitLaws C₀ S`,
  `O(4)`-invariance `ho4`, and reality on real functions `hreal` (zero open lattice, gap, cone, or
  bundle hypotheses):
   E6 (ii)  `exists_Ts0`, `Ts0`, `Ts0_differentiableOn`, `Ts0_tendsto`: Cauchy limit of `Gn n` on
       `tubeSet m 3`, differentiable over `ℂ` (via `HolomorphicLimit.exists_differentiableOn_limit`
       and `OffDiagBumpCompare4D.norm_Gn_sub_le`).
   E6 (ii)  `Ts0_shiftGap_eq`: consistency `Ts0 hs₀ m (shiftGap s₀ p) = Ts0 hs₀' m (shiftGap s₀' p)`
       on `tubeNarrow m (2 * max s₀ s₀')` (real-point agreement via `wordG_gap` + `eqOn_tubeNarrow`).
   E6 (ii)  `tubeKernelTP`, `tubeKernelTP_eq_Ts0`, `tubeKernelTP_differentiableOn`,
       `tubeKernel`, `tubeKernel_eq_Ts0`, `tubeKernel_differentiableOn`: pasted kernel
       `tubeKernel ... m : (Fin m → Fin 4 → ℂ) → ℂ`, differentiable over `ℂ` on the whole forward
       tube `{z | ∀ j, imVec4 (z j) ∈ ForwardCone4D}`.
   E6 (iii) `tendsto_svN_prodBump_tubeKernel`: for every `u` with ordered times
       `0 < u_{j+1}^0 - u_j^0`, `svN S (m + 1) (trS u (prodBump (2^{-n}) _ (m + 1))) →
       tubeKernel ... m (wickDiff m u)`.
   E6 (iii) `norm_tubeKernel_wickDiff_le`: for `u ∈ offDiagShell4D (m + 1) δ` with ordered times,
       `‖tubeKernel ... m (wickDiff m u)‖ ≤ B`, with `B` the constant of `l1` at `δ / 2`.
   E7       `tubeKernel_bridge_and_integrable`: for every `F : OffDiagSchwartzSubmodule (m + 1)`
       whose support has ordered times, `x ↦ F.1 x * tubeKernel ... m (wickDiff m x)` is
       integrable and `S (m + 1) F = ∫ x, F.1 x * tubeKernel ... m (wickDiff m x)` (by E3 (b),
       E2 `superposition_tendsto`, E6 (iii), and dominated convergence).
   W0       `offDiag_tubeWall`: `TubeWall S` holds unconditionally, closing YM Record §5.2 (vii).
            `offDiag_tubeFields`: delivers `tubeFn`, `hTube_holo`, and `hTube_schwinger_bridge` in
       the exact form of `GroundedYangMills4DCore` (via `TubeWall.fields`).
   56.3 (a) `modelS_real`, `modelS_tubeKernel_eq_evenWeight`, `coin_tubeWall`: known answer on the
       fair sign `modelS` (`tubeKernel = evenWeight (m + 1)` identically on the forward tube).

  NOT proved here: boundary values and Wightman locality (YM Record §5.2 (viii)–(x)); any lattice
  hypothesis (`(UNB)`, `hoffB`, `hrot`, `hUrsell4_lb`); the four-dimensional continuum gap.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagBumpCompare4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Metric

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.MellinGap (tubeSet eucl eucl_nonneg isOpen_tubeSet tube_box)
open Aperanton.OffDiagL1 (L1N svN svN_val svN_of_mem svN_bound shellS mem_shellS shellS_le
  clsCLM exists_l1_extension ext_smul_cls superposition_tendsto)
open Aperanton.L1Translates (trS trCls continuous_trCls integrable_smul_trCls
  norm_cls_sub_integral_le)
open Aperanton.HolomorphicLimit (exists_differentiableOn_limit)

noncomputable section

/-! ## Section 1. Gap shifts, forward-tube coordinates, and `L¹` bump approximation (no datum) -/

/-- The affine gap shift `(ζ, w) ↦ (ζ - 2 s₀, w)` on `TP m`. -/
def shiftGap (s₀ : ℝ) {m : ℕ} (p : TP m) : TP m :=
  (fun j ↦ p.1 j - ((2 * s₀ : ℝ) : ℂ), p.2)

lemma shiftGap_mem_tubeSet_iff {s₀ : ℝ} {m : ℕ} {p : TP m} :
    shiftGap s₀ p ∈ tubeSet m 3 ↔ p ∈ tubeNarrow m (2 * s₀) := by
  refine forall_congr' fun j ↦ ?_
  show eucl (fun k ↦ (p.2 j k).im) < (p.1 j - ((2 * s₀ : ℝ) : ℂ)).re ↔
    eucl (fun k ↦ (p.2 j k).im) + 2 * s₀ < (p.1 j).re
  rw [Complex.sub_re, Complex.ofReal_re, lt_sub_iff_add_lt]

lemma differentiable_shiftGap (s₀ : ℝ) (m : ℕ) : Differentiable ℂ (shiftGap s₀ (m := m)) := by
  refine Differentiable.prodMk (differentiable_pi.mpr fun j ↦ ?_) differentiable_snd
  have h1 : Differentiable ℂ (fun p : TP m ↦ p.1 j) := by
    show Differentiable ℂ ((fun x : Fin m → ℂ ↦ x j) ∘ (Prod.fst : TP m → Fin m → ℂ))
    exact (differentiable_apply j).comp differentiable_fst
  show Differentiable ℂ ((fun p : TP m ↦ p.1 j) - fun _ ↦ ((2 * s₀ : ℝ) : ℂ))
  exact h1.sub (differentiable_const _)

lemma shiftGap_realPt (s₀ : ℝ) {m : ℕ} (t : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ) :
    shiftGap s₀ (realPt t y) = realPt (fun j ↦ t j - 2 * s₀) y := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  show ((t j : ℝ) : ℂ) - ((2 * s₀ : ℝ) : ℂ) = ((t j - 2 * s₀ : ℝ) : ℂ)
  rw [Complex.ofReal_sub]

/-- The `ℂ`-linear coordinate map from Minkowski difference variables `(Fin m → Fin 4 → ℂ)` to
    `TP m`: `z ↦ ((-i z_j^0)_j, (z_j^{k+1})_{j,k})`. -/
def tubeCoord (m : ℕ) (z : Fin m → Fin 4 → ℂ) : TP m :=
  (fun j ↦ -Complex.I * z j 0, fun j k ↦ z j k.succ)

lemma differentiable_tubeCoord (m : ℕ) : Differentiable ℂ (tubeCoord m) := by
  refine Differentiable.prodMk (differentiable_pi.mpr fun j ↦ ?_)
    (differentiable_pi.mpr fun j ↦ differentiable_pi.mpr fun k ↦ ?_)
  · have h0 : Differentiable ℂ (fun z : Fin m → Fin 4 → ℂ ↦ z j 0) := by
      show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v 0) ∘ (fun z : Fin m → Fin 4 → ℂ ↦ z j))
      exact (differentiable_apply (0 : Fin 4)).comp (differentiable_apply j)
    show Differentiable ℂ ((fun _ : Fin m → Fin 4 → ℂ ↦ -Complex.I) * (fun z ↦ z j 0))
    exact (differentiable_const (-Complex.I)).mul h0
  · show Differentiable ℂ ((fun v : Fin 4 → ℂ ↦ v k.succ) ∘ (fun z : Fin m → Fin 4 → ℂ ↦ z j))
    exact (differentiable_apply k.succ).comp (differentiable_apply j)

lemma re_neg_I_mul (w : ℂ) : (-Complex.I * w).re = w.im := by
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]

lemma eucl_im_lt_iff_mem_forwardCone (v : Fin 4 → ℂ) :
    eucl (fun k : Fin 3 ↦ (v k.succ).im) < (v 0).im ↔ imVec4 v ∈ ForwardCone4D := by
  have hsum : ∑ k : Fin 3, ((v k.succ).im) ^ 2 =
      (v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2 := by
    rw [Fin.sum_univ_three]
    rfl
  have hS : 0 ≤ (v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2 := by positivity
  have heucl : eucl (fun k : Fin 3 ↦ (v k.succ).im) =
      Real.sqrt ((v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2) := by
    unfold eucl
    rw [hsum]
  have hsq : Real.sqrt ((v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2) ^ 2 =
      (v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2 := Real.sq_sqrt hS
  have hnn : 0 ≤ Real.sqrt ((v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2) := Real.sqrt_nonneg _
  have hmink : minkowskiSq4 (imVec4 v) =
      (v 0).im ^ 2 - (v 1).im ^ 2 - (v 2).im ^ 2 - (v 3).im ^ 2 := rfl
  rw [heucl]
  constructor
  · intro hlt
    refine ⟨lt_of_le_of_lt hnn hlt, ?_⟩
    rw [hmink]
    nlinarith
  · rintro ⟨h0, hcone⟩
    have h0' : 0 < (v 0).im := h0
    rw [hmink] at hcone
    by_contra hge
    have hle : (v 0).im ≤ Real.sqrt ((v 1).im ^ 2 + (v 2).im ^ 2 + (v 3).im ^ 2) := not_lt.mp hge
    nlinarith

/-- `tubeCoord m` identifies the Minkowski forward tube `{z | ∀ j, imVec4 (z j) ∈ ForwardCone4D}`
    exactly with `tubeSet m 3`. -/
theorem tubeCoord_mem_tubeSet_iff {m : ℕ} {z : Fin m → Fin 4 → ℂ} :
    tubeCoord m z ∈ tubeSet m 3 ↔ ∀ j : Fin m, imVec4 (z j) ∈ ForwardCone4D := by
  refine forall_congr' fun j ↦ ?_
  show eucl (fun k : Fin 3 ↦ (z j k.succ).im) < (-Complex.I * z j 0).re ↔
    imVec4 (z j) ∈ ForwardCone4D
  rw [re_neg_I_mul]
  exact eucl_im_lt_iff_mem_forwardCone (z j)

lemma tubeCoord_wickDiff (m : ℕ) (u : SpacetimeN (m + 1)) :
    tubeCoord m (wickDiff m u) = realPt (gapD u) (gapY u) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun k ↦ ?_)
  · show -Complex.I * wickDiff m u j 0 = ((gapD u j : ℝ) : ℂ)
    unfold wickDiff gapD
    rw [ite_eq_left rfl, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  · show wickDiff m u j k.succ = ((gapY u j k : ℝ) : ℂ)
    unfold wickDiff gapY
    exact ite_eq_right (Fin.succ_ne_zero k)

lemma shiftGap_tubeCoord_wickDiff (s₀ : ℝ) (m : ℕ) (u : SpacetimeN (m + 1)) :
    shiftGap s₀ (tubeCoord m (wickDiff m u)) = realPt (gapT s₀ u) (gapY u) := by
  rw [tubeCoord_wickDiff, shiftGap_realPt]
  rfl

lemma mem_tubeSet_iff_mem_tubeNarrow_zero {m : ℕ} {p : TP m} :
    p ∈ tubeSet m 3 ↔ p ∈ tubeNarrow m 0 :=
  forall_congr' fun _ ↦ by simp only [add_zero]

lemma exists_pos_mem_tubeNarrow {m : ℕ} {p : TP m} (hp : p ∈ tubeSet m 3) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ p ∈ tubeNarrow m (2 * s₀) := by
  obtain ⟨g₀, hg₀, hmarg⟩ := exists_margin (mem_tubeSet_iff_mem_tubeNarrow_zero.mp hp)
  refine ⟨g₀ / 4, by linarith, fun j ↦ ?_⟩
  have hj := hmarg j
  linarith

lemma mem_tubeNarrow_two_max {m : ℕ} {s₀ s₀' : ℝ} {p : TP m}
    (h1 : p ∈ tubeNarrow m (2 * s₀)) (h2 : p ∈ tubeNarrow m (2 * s₀')) :
    p ∈ tubeNarrow m (2 * max s₀ s₀') := by
  intro j
  rcases le_total s₀ s₀' with hle | hle
  · rw [max_eq_right hle]
    exact h2 j
  · rw [max_eq_left hle]
    exact h1 j

lemma exists_pow_half_le {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, (1 / 2 : ℝ) ^ N ≤ ε := by
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨N, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  exact h1.le

lemma pow_half_pos (n : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity

lemma rad_eq_pow_of_le {s₀ : ℝ} {n : ℕ} (h : (1 / 2 : ℝ) ^ n ≤ s₀ / 2) :
    rad s₀ n = (1 / 2 : ℝ) ^ n :=
  min_eq_left h

lemma prodBump_congr_rad {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (heq : ε₁ = ε₂) (n : ℕ) :
    prodBump ε₁ hε₁ n = prodBump ε₂ hε₂ n := by
  subst heq
  rfl

lemma norm_le_of_prodBump_ne_zero {ε : ℝ} (hε : 0 < ε) {n : ℕ} {x : SpacetimeN n}
    (hx : prodBump ε hε n x ≠ 0) : ‖x‖ ≤ ε :=
  (pi_norm_le_iff_of_nonneg hε.le).mpr fun k ↦
    (pi_norm_le_iff_of_nonneg hε.le).mpr fun μ ↦ by
      rw [Real.norm_eq_abs]
      have hfac : nbump ε hε (x k) ≠ 0 := fun h0 ↦ hx <| by
        rw [prodBump_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0
      exact (abs_coord_lt_of_nbump_ne_zero hε hfac μ).le

lemma prodBump_eq_zero_of_lt_norm {ε : ℝ} (hε : 0 < ε) {n : ℕ} {x : SpacetimeN n}
    (hx : ε < ‖x‖) : prodBump ε hε n x = 0 := by
  by_contra hne
  exact not_le_of_gt hx (norm_le_of_prodBump_ne_zero hε hne)

/-- **APPROXIMATE IDENTITY IN `L¹` FOR SCHWARTZ FUNCTIONS** (row E3 (b) + continuity of
    translations): for every `F` and every starting index `N₀`,
    `∫ F(u) [trS u (prodBump 2^{-(N₀+k)})] du → [F]` in `L¹`. -/
theorem tendsto_integral_smul_trCls_prodBump (m N₀ : ℕ)
    (F : SchwartzMap (SpacetimeN (m + 1)) ℂ) :
    Tendsto
      (fun k : ℕ ↦ ∫ u : SpacetimeN (m + 1),
        F u • clsCLM (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ (N₀ + k)) (pow_half_pos _) (m + 1))))
      atTop (𝓝 (clsCLM (m + 1) F)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont : ContinuousAt (trCls F) 0 := (continuous_trCls F).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  obtain ⟨K, hK⟩ := exists_pow_half_le (half_pos hr)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hε_le : (1 / 2 : ℝ) ^ (N₀ + k) ≤ r / 2 := by
    have hpow : (1 / 2 : ℝ) ^ (N₀ + k) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hpow.trans hK
  have hM : ∀ h : SpacetimeN (m + 1), ‖h‖ ≤ (1 / 2 : ℝ) ^ (N₀ + k) →
      ‖trCls F 0 - trCls F h‖ ≤ η / 2 := by
    intro h hh
    have hdist : dist h 0 < r := by
      rw [dist_zero_right]
      linarith
    have hlt := hball hdist
    rw [dist_eq_norm, norm_sub_rev] at hlt
    exact hlt.le
  have hle := norm_cls_sub_integral_le F
    (prodBump ((1 / 2 : ℝ) ^ (N₀ + k)) (pow_half_pos _) (m + 1))
    (integral_prodBump _ _ _) (integral_norm_prodBump _ _ _)
    (fun x hx ↦ prodBump_eq_zero_of_lt_norm (pow_half_pos _) hx) hM
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt hle (half_lt_self hη)

/-! ## Section 2. Row E6 (ii): Holomorphic Cauchy limit `Ts0`, consistency, and forward-tube kernel -/

section Laws

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
variable {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
  (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagO4N n R F) = S n F)
  (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)

include ho4 hreal in
lemma Gn_eq_svN_pow_half {s₀ : ℝ} (hs₀ : 0 < s₀) (m n : ℕ) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin m, 0 < gapT s₀ u j) (hn : (1 / 2 : ℝ) ^ n ≤ s₀ / 2) :
    Gn (hlaws.osHyp hC₀) hs₀ m n (realPt (gapT s₀ u) (gapY u)) =
      svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))) := by
  have hwg := (wordG_gap hC₀ hlaws ho4 hreal (rad_pos hs₀ n) (two_rad_le s₀ n) m u hu).symm
  have hr : rad s₀ n = (1 / 2 : ℝ) ^ n := rad_eq_pow_of_le hn
  have hpb : prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1) =
      prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1) :=
    prodBump_congr_rad (rad_pos hs₀ n) (pow_half_pos n) hr (m + 1)
  change wordG (hlaws.osHyp hC₀)
    (bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)) m
    (fun j ↦ ((gapT s₀ u j : ℝ) : ℂ), fun j k ↦ ((gapY u j k : ℝ) : ℂ)) = _
  rw [hwg, hpb]

include ho4 hreal in
/-- **ROW E6 (ii), PART 1: EXISTENCE OF THE HOLOMORPHIC LIMIT `T^{s₀}` ON `tubeSet m 3`.** -/
theorem exists_Ts0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    ∃ T : TP m → ℂ, DifferentiableOn ℂ T (tubeSet m 3) ∧
      ∀ p ∈ tubeSet m 3, Tendsto (fun n ↦ Gn (hlaws.osHyp hC₀) hs₀ m n p) atTop (𝓝 (T p)) := by
  refine exists_differentiableOn_limit (isOpen_tubeSet m 3)
    (fun n ↦ Gn_differentiableOn hC₀ hlaws ho4 hs₀ m n) fun p₀ hp₀ ↦ ?_
  obtain ⟨g₀, hg₀, hmarg⟩ := exists_margin (mem_tubeSet_iff_mem_tubeNarrow_zero.mp hp₀)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (g₀ / 16) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδg : δ ≤ g₀ / 16 := by
    rw [hδdef]
    exact min_le_right _ _
  have hsub : ball p₀ (δ / 2) ⊆ tubeSet m 3 := by
    intro p hp j
    have hpδ : dist p p₀ < δ := lt_trans (mem_ball.mp hp) (half_lt_self hδ0)
    have hbox := tube_box hmarg hδ1 (by push_cast; linarith) hδ0.le hpδ j
    linarith [hbox.2]
  obtain ⟨C, hC⟩ := norm_Gn_sub_le hC₀ hlaws ho4 hreal hs₀ m hg₀ hmarg
  obtain ⟨k₀, hk₀⟩ := exists_pow_half_le (lt_min (by positivity : (0 : ℝ) < δ / 32)
    (by positivity : (0 : ℝ) < s₀ / 8))
  have hk₀_δ : (1 / 2 : ℝ) ^ k₀ ≤ δ / 32 := hk₀.trans (min_le_left _ _)
  have hk₀_s : (1 / 2 : ℝ) ^ k₀ ≤ s₀ / 8 := hk₀.trans (min_le_right _ _)
  let u : ℕ → ℝ := fun k ↦ max C 0 * (2 * (1 / 2 : ℝ) ^ k₀) * (1 / 2 : ℝ) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine ⟨δ / 2, half_pos hδ0, hsub, k₀, u, hu, fun k p hp ↦ ?_⟩
  have hrad1 : rad s₀ (k₀ + k + 1) ≤ (1 / 2 : ℝ) ^ (k₀ + k) :=
    (rad_le_pow s₀ _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hrad2 : rad s₀ (k₀ + k) ≤ (1 / 2 : ℝ) ^ (k₀ + k) := rad_le_pow s₀ _
  have hpow_le : (1 / 2 : ℝ) ^ (k₀ + k) ≤ (1 / 2 : ℝ) ^ k₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h16 : 16 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤ min 1 (g₀ / 16) := by
    rw [← hδdef]
    linarith
  have h4 : 4 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤ s₀ := by linarith
  have hp' : p ∈ ball p₀ (min 1 (g₀ / 16) / 2) := by
    rw [← hδdef]
    exact hp
  have hstep := hC (k₀ + k + 1) (k₀ + k) h16 h4 p hp'
  have hsum_pos : 0 ≤ rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k) :=
    add_nonneg (rad_pos hs₀ _).le (rad_pos hs₀ _).le
  have hC_le : C * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤
      max C 0 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) hsum_pos
  have hrad_sum : rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k) ≤ 2 * (1 / 2 : ℝ) ^ (k₀ + k) := by
    linarith
  have hmul : max C 0 * (rad s₀ (k₀ + k + 1) + rad s₀ (k₀ + k)) ≤
      max C 0 * (2 * (1 / 2 : ℝ) ^ (k₀ + k)) :=
    mul_le_mul_of_nonneg_left hrad_sum (le_max_right C 0)
  have hu_eq : max C 0 * (2 * (1 / 2 : ℝ) ^ (k₀ + k)) = u k := by
    dsimp [u]
    rw [pow_add]
    ring
  exact hstep.trans (hC_le.trans (hmul.trans (le_of_eq hu_eq)))

/-- The holomorphic limit `T^{s₀}` on `tubeSet m 3`. -/
def Ts0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) : TP m → ℂ :=
  Classical.choose (exists_Ts0 hC₀ hlaws ho4 hreal hs₀ m)

include ho4 hreal in
theorem Ts0_differentiableOn {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) :
    DifferentiableOn ℂ (Ts0 hC₀ hlaws ho4 hreal hs₀ m) (tubeSet m 3) :=
  (Classical.choose_spec (exists_Ts0 hC₀ hlaws ho4 hreal hs₀ m)).1

include ho4 hreal in
theorem Ts0_tendsto {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p : TP m} (hp : p ∈ tubeSet m 3) :
    Tendsto (fun n ↦ Gn (hlaws.osHyp hC₀) hs₀ m n p) atTop
      (𝓝 (Ts0 hC₀ hlaws ho4 hreal hs₀ m p)) :=
  (Classical.choose_spec (exists_Ts0 hC₀ hlaws ho4 hreal hs₀ m)).2 p hp

include ho4 hreal in
/-- **ROW E6 (ii), PART 2: CONSISTENCY ACROSS `s₀` AND `s₀'`.**
    `T^{s₀}(ζ - 2 s₀, w) = T^{s₀'}(ζ - 2 s₀', w)` everywhere both are defined. -/
theorem Ts0_shiftGap_eq {s₀ s₀' : ℝ} (hs₀ : 0 < s₀) (hs₀' : 0 < s₀') (m : ℕ)
    {p : TP m} (hp : p ∈ tubeNarrow m (2 * max s₀ s₀')) :
    Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p) =
      Ts0 hC₀ hlaws ho4 hreal hs₀' m (shiftGap s₀' p) := by
  have hmaps1 : Set.MapsTo (shiftGap s₀ (m := m)) (tubeNarrow m (2 * max s₀ s₀')) (tubeSet m 3) := by
    intro q hq
    rw [shiftGap_mem_tubeSet_iff]
    intro j
    have hj := hq j
    have hle : s₀ ≤ max s₀ s₀' := le_max_left _ _
    linarith
  have hmaps2 : Set.MapsTo (shiftGap s₀' (m := m)) (tubeNarrow m (2 * max s₀ s₀')) (tubeSet m 3) := by
    intro q hq
    rw [shiftGap_mem_tubeSet_iff]
    intro j
    have hj := hq j
    have hle : s₀' ≤ max s₀ s₀' := le_max_right _ _
    linarith
  have hF : DifferentiableOn ℂ (fun q ↦ Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ q))
      (tubeNarrow m (2 * max s₀ s₀')) :=
    (Ts0_differentiableOn hC₀ hlaws ho4 hreal hs₀ m).comp
      (differentiable_shiftGap s₀ m).differentiableOn hmaps1
  have hG : DifferentiableOn ℂ (fun q ↦ Ts0 hC₀ hlaws ho4 hreal hs₀' m (shiftGap s₀' q))
      (tubeNarrow m (2 * max s₀ s₀')) :=
    (Ts0_differentiableOn hC₀ hlaws ho4 hreal hs₀' m).comp
      (differentiable_shiftGap s₀' m).differentiableOn hmaps2
  refine eqOn_tubeNarrow hF hG (fun t y ht ↦ ?_) hp
  let u : SpacetimeN (m + 1) := wposCfg 0 t y
  have hgapD : ∀ j : Fin m, gapD u j = t j := fun j ↦ by
    have h := gapD_wposCfg 0 t y j
    linarith
  have hgapT1 : ∀ j : Fin m, gapT s₀ u j = t j - 2 * s₀ := fun j ↦ by
    show gapD u j - 2 * s₀ = t j - 2 * s₀
    rw [hgapD j]
  have hgapT2 : ∀ j : Fin m, gapT s₀' u j = t j - 2 * s₀' := fun j ↦ by
    show gapD u j - 2 * s₀' = t j - 2 * s₀'
    rw [hgapD j]
  have hgapY : ∀ j : Fin m, gapY u j = y j := fun j ↦ gapY_wposCfg 0 t y j
  have hpos1 : ∀ j : Fin m, 0 < gapT s₀ u j := fun j ↦ by
    rw [hgapT1 j]
    have hle : s₀ ≤ max s₀ s₀' := le_max_left _ _
    linarith [ht j]
  have hpos2 : ∀ j : Fin m, 0 < gapT s₀' u j := fun j ↦ by
    rw [hgapT2 j]
    have hle : s₀' ≤ max s₀ s₀' := le_max_right _ _
    linarith [ht j]
  have hpt1 : shiftGap s₀ (realPt t y) = realPt (gapT s₀ u) (gapY u) := by
    rw [shiftGap_realPt]
    congr 1
    · funext j; exact (hgapT1 j).symm
    · funext j; exact (hgapY j).symm
  have hpt2 : shiftGap s₀' (realPt t y) = realPt (gapT s₀' u) (gapY u) := by
    rw [shiftGap_realPt]
    congr 1
    · funext j; exact (hgapT2 j).symm
    · funext j; exact (hgapY j).symm
  have hmem1 : realPt (gapT s₀ u) (gapY u) ∈ tubeSet m 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos1
  have hmem2 : realPt (gapT s₀' u) (gapY u) ∈ tubeSet m 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos2
  have ht1 := Ts0_tendsto hC₀ hlaws ho4 hreal hs₀ m hmem1
  have ht2 := Ts0_tendsto hC₀ hlaws ho4 hreal hs₀' m hmem2
  obtain ⟨N, hN⟩ := exists_pow_half_le (lt_min (half_pos hs₀) (half_pos hs₀'))
  have hev : (fun n ↦ Gn (hlaws.osHyp hC₀) hs₀ m n (realPt (gapT s₀ u) (gapY u))) =ᶠ[atTop]
      (fun n ↦ Gn (hlaws.osHyp hC₀) hs₀' m n (realPt (gapT s₀' u) (gapY u))) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpow : (1 / 2 : ℝ) ^ n ≤ min (s₀ / 2) (s₀' / 2) :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
    rw [Gn_eq_svN_pow_half hC₀ hlaws ho4 hreal hs₀ m n u hpos1 (hpow.trans (min_le_left _ _)),
      Gn_eq_svN_pow_half hC₀ hlaws ho4 hreal hs₀' m n u hpos2 (hpow.trans (min_le_right _ _))]
  rw [hpt1, hpt2]
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

/-- The pasted kernel on `TP m`, agreeing with `Ts0 hs₀ m (shiftGap s₀ p)` wherever defined. -/
def tubeKernelTP (m : ℕ) (p : TP m) : ℂ :=
  @dite _ (p ∈ tubeSet m 3) (Classical.propDecidable _)
    (fun hp ↦
      let s₀ := Classical.choose (exists_pos_mem_tubeNarrow hp)
      let hs₀ := (Classical.choose_spec (exists_pos_mem_tubeNarrow hp)).1
      Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p))
    (fun _ ↦ 0)

include ho4 hreal in
/-- On `tubeNarrow m (2 * s₀)`, the pasted kernel `tubeKernelTP` equals `Ts0 hs₀ ∘ shiftGap s₀`. -/
theorem tubeKernelTP_eq_Ts0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {p : TP m}
    (hp : p ∈ tubeNarrow m (2 * s₀)) :
    tubeKernelTP hC₀ hlaws ho4 hreal m p =
      Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p) := by
  have hpT : p ∈ tubeSet m 3 := tubeNarrow_subset_tubeSet m (by linarith) hp
  unfold tubeKernelTP
  rw [dite_eq_left hpT]
  set s₀' := Classical.choose (exists_pos_mem_tubeNarrow hpT)
  have hs₀'_spec := Classical.choose_spec (exists_pos_mem_tubeNarrow hpT)
  exact Ts0_shiftGap_eq hC₀ hlaws ho4 hreal hs₀'_spec.1 hs₀ m
    (mem_tubeNarrow_two_max hs₀'_spec.2 hp)

include ho4 hreal in
/-- `tubeKernelTP` is differentiable over `ℂ` on all of `tubeSet m 3`. -/
theorem tubeKernelTP_differentiableOn (m : ℕ) :
    DifferentiableOn ℂ (tubeKernelTP hC₀ hlaws ho4 hreal m) (tubeSet m 3) := by
  intro p₀ hp₀
  obtain ⟨s₀, hs₀, hp₀N⟩ := exists_pos_mem_tubeNarrow hp₀
  have hmaps : Set.MapsTo (shiftGap s₀ (m := m)) (tubeNarrow m (2 * s₀)) (tubeSet m 3) :=
    fun p hp ↦ shiftGap_mem_tubeSet_iff.mpr hp
  have hd : DifferentiableOn ℂ (fun p ↦ Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p))
      (tubeNarrow m (2 * s₀)) :=
    (Ts0_differentiableOn hC₀ hlaws ho4 hreal hs₀ m).comp
      (differentiable_shiftGap s₀ m).differentiableOn hmaps
  have hdat : DifferentiableAt ℂ (fun p ↦ Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p)) p₀ :=
    hd.differentiableAt ((isOpen_tubeNarrow m (2 * s₀)).mem_nhds hp₀N)
  have heq : tubeKernelTP hC₀ hlaws ho4 hreal m =ᶠ[𝓝 p₀]
      fun p ↦ Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ p) := by
    filter_upwards [(isOpen_tubeNarrow m (2 * s₀)).mem_nhds hp₀N] with p hp
    exact tubeKernelTP_eq_Ts0 hC₀ hlaws ho4 hreal hs₀ m hp
  exact (hdat.congr_of_eventuallyEq heq).differentiableWithinAt

/-- **THE FORWARD-TUBE HOLOMORPHIC KERNEL `T m`** (row E6 (ii)): defined on Minkowski difference
    variables `(Fin m → Fin 4 → ℂ)` by pulling back `tubeKernelTP` along `tubeCoord m`. -/
def tubeKernel (m : ℕ) (z : Fin m → Fin 4 → ℂ) : ℂ :=
  tubeKernelTP hC₀ hlaws ho4 hreal m (tubeCoord m z)

include ho4 hreal in
/-- **ROW E6 (ii), FORMULA:** `T m z = T^{s₀}((-i z_j^0 - 2 s₀)_j, (z⃗_j)_j)` whenever
    `2 s₀ < Im z_j^0 - ‖Im z⃗_j‖` for all `j`. -/
theorem tubeKernel_eq_Ts0 {s₀ : ℝ} (hs₀ : 0 < s₀) (m : ℕ) {z : Fin m → Fin 4 → ℂ}
    (hz : ∀ j : Fin m, eucl (fun k : Fin 3 ↦ (z j k.succ).im) + 2 * s₀ < (z j 0).im) :
    tubeKernel hC₀ hlaws ho4 hreal m z =
      Ts0 hC₀ hlaws ho4 hreal hs₀ m (shiftGap s₀ (tubeCoord m z)) := by
  refine tubeKernelTP_eq_Ts0 hC₀ hlaws ho4 hreal hs₀ m fun j ↦ ?_
  show eucl (fun k : Fin 3 ↦ (z j k.succ).im) + 2 * s₀ < (-Complex.I * z j 0).re
  rw [re_neg_I_mul]
  exact hz j

include ho4 hreal in
/-- **ROW E6 (ii), HOLOMORPHY:** `tubeKernel m` is differentiable over `ℂ` on the whole forward
    tube `{z | ∀ j, imVec4 (z j) ∈ ForwardCone4D}`. -/
theorem tubeKernel_differentiableOn (m : ℕ) :
    DifferentiableOn ℂ (tubeKernel hC₀ hlaws ho4 hreal m)
      {z : Fin m → Fin 4 → ℂ | ∀ j : Fin m, imVec4 (z j) ∈ ForwardCone4D} :=
  (tubeKernelTP_differentiableOn hC₀ hlaws ho4 hreal m).comp
    (differentiable_tubeCoord m).differentiableOn
    fun _ hz ↦ tubeCoord_mem_tubeSet_iff.mpr hz

/-! ## Section 3. Row E6 (iii): Convergence of bumps at ordered Euclidean points and `l1` bound -/

include ho4 hreal in
/-- **ROW E6 (iii), CONVERGENCE:** at every configuration `u` with strictly ordered times
    `0 < u_{j+1}^0 - u_j^0`, `S (m + 1) Ψ^n_u → T m (wickDiff m u)`. -/
theorem tendsto_svN_prodBump_tubeKernel (m : ℕ) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin m, 0 < u j.succ 0 - u j.castSucc 0) :
    Tendsto
      (fun n : ℕ ↦ svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1))))
      atTop (𝓝 (tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m u))) := by
  have hp : tubeCoord m (wickDiff m u) ∈ tubeSet m 3 := by
    rw [tubeCoord_wickDiff, mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hu
  obtain ⟨s₀, hs₀, hpN⟩ := exists_pos_mem_tubeNarrow hp
  have hpos : ∀ j : Fin m, 0 < gapT s₀ u j := by
    intro j
    have hj := hpN j
    rw [tubeCoord_wickDiff] at hj
    have him := eucl_im_realPt (gapD u) (gapY u) j
    have hre : ((realPt (gapD u) (gapY u)).1 j).re = gapD u j := Complex.ofReal_re _
    show 0 < gapD u j - 2 * s₀
    linarith
  have hval : tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m u) =
      Ts0 hC₀ hlaws ho4 hreal hs₀ m (realPt (gapT s₀ u) (gapY u)) := by
    unfold tubeKernel
    rw [tubeKernelTP_eq_Ts0 hC₀ hlaws ho4 hreal hs₀ m hpN, shiftGap_tubeCoord_wickDiff]
  have hmem : realPt (gapT s₀ u) (gapY u) ∈ tubeSet m 3 := by
    rw [mem_tubeSet_iff_mem_tubeNarrow_zero, realPt_mem_tubeNarrow]
    exact hpos
  have ht := Ts0_tendsto hC₀ hlaws ho4 hreal hs₀ m hmem
  obtain ⟨N, hN⟩ := exists_pow_half_le (half_pos hs₀)
  have hev : (fun n : ℕ ↦ Gn (hlaws.osHyp hC₀) hs₀ m n (realPt (gapT s₀ u) (gapY u))) =ᶠ[atTop]
      (fun n : ℕ ↦ svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))) := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpow : (1 / 2 : ℝ) ^ n ≤ s₀ / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
    exact Gn_eq_svN_pow_half hC₀ hlaws ho4 hreal hs₀ m n u hpos hpow
  rw [hval]
  exact ht.congr' hev

include ho4 hreal in
/-- **ROW E6 (iii), `l1` BOUND:** for every `δ > 0`, there is `B ≥ 0` (the constant of `l1` at
    `δ / 2`) bounding `‖T m (wickDiff m u)‖ ≤ B` at every ordered configuration `u ∈ shell δ`. -/
theorem norm_tubeKernel_wickDiff_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : SpacetimeN (m + 1),
      u ∈ offDiagShell4D (m + 1) δ →
      (∀ j : Fin m, 0 < u j.succ 0 - u j.castSucc 0) →
      ‖tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m u)‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := svN_bound (hlaws.osHyp hC₀) (m + 1) (half_pos hδ)
  refine ⟨B, hB0, fun u hu_shell hu_ord ↦ ?_⟩
  have ht := (tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal m u hu_ord).norm
  obtain ⟨N, hN⟩ := exists_pow_half_le (by positivity : (0 : ℝ) < δ / 4)
  have hev : ∀ᶠ n : ℕ in atTop,
      ‖svN S (m + 1) (trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)))‖ ≤ B := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h4 : 4 * (1 / 2 : ℝ) ^ n ≤ δ := by
      have hpow := (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hN
      linarith
    have hmem : trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) ∈
        shellS (m + 1) (δ / 2) :=
      mem_shellS_of_near hδ (pow_half_pos n) h4 hu_shell
        (fun x hx k ↦ near_of_trS_prodBump_ne_zero (pow_half_pos n) hx k)
    have hbd := hB _ hmem
    have hint : ∫ x : SpacetimeN (m + 1),
        ‖trS u (prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1)) x‖ = 1 := by
      have htr := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun x : SpacetimeN (m + 1) ↦ ‖prodBump ((1 / 2 : ℝ) ^ n) (pow_half_pos n) (m + 1) x‖) u
      exact htr.trans (integral_norm_prodBump _ _ _)
    rw [hint, mul_one] at hbd
    exact hbd
  exact le_of_tendsto ht hev

/-! ## Section 4. Row E7: The Bridge and Unconditional Closure of Wall W0 (`TubeWall S`) -/

include ho4 hreal in
/-- **ROW E7, INTEGRABILITY AND BRIDGE:** for every off-diagonal test function `F` whose support
    has strictly ordered times, `x ↦ F.1 x * tubeKernel ... m (wickDiff m x)` is integrable and
    `S (m + 1) F = ∫ x, F.1 x * tubeKernel ... m (wickDiff m x)`. -/
theorem tubeKernel_bridge_and_integrable (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1))
    (hord : ∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 →
      ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) :
    Integrable (fun x : SpacetimeN (m + 1) ↦
        F.1 x * tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m x)) ∧
      S (m + 1) F = ∫ x : SpacetimeN (m + 1),
        F.1 x * tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m x) := by
  obtain ⟨δ, R, hδ, hR, hFsep⟩ := F.2
  have hF_shell : F.1 ∈ shellS (m + 1) (δ / 2) := by
    refine mem_shellS.mpr ⟨F.2, fun x hx i j hij ↦ ?_⟩
    have h1 := (hFsep x hx).2 i j hij
    have h2 : (δ / 2) ^ 2 ≤ δ ^ 2 := by nlinarith
    exact h2.trans h1
  obtain ⟨N₀, hN₀⟩ := exists_pow_half_le (by positivity : (0 : ℝ) < δ / 4)
  let β : ℕ → SchwartzMap (SpacetimeN (m + 1)) ℂ := fun k ↦
    prodBump ((1 / 2 : ℝ) ^ (N₀ + k)) (pow_half_pos _) (m + 1)
  have hΨ_shell : ∀ (k : ℕ) (u : SpacetimeN (m + 1)), F.1 u ≠ 0 →
      trS u (β k) ∈ shellS (m + 1) (δ / 2) := by
    intro k u hu
    have h4 : 4 * (1 / 2 : ℝ) ^ (N₀ + k) ≤ δ := by
      have hpow : (1 / 2 : ℝ) ^ (N₀ + k) ≤ (1 / 2 : ℝ) ^ N₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [hpow.trans hN₀]
    exact mem_shellS_of_near hδ (pow_half_pos _) h4 (hFsep u hu).2
      (fun x hx j ↦ near_of_trS_prodBump_ne_zero (pow_half_pos _) hx j)
  have hInt_L1 : ∀ k : ℕ,
      Integrable (fun u : SpacetimeN (m + 1) ↦ F.1 u • clsCLM (m + 1) (trS u (β k))) := fun k ↦
    integrable_smul_trCls (F.1.integrable (μ := volume)) (β k)
  -- Step 1 (E3 (b) + E2): `∫ F(u) S(Ψ^{N₀+k}_u) du → S(F)`.
  have ht_E2 : Tendsto
      (fun k : ℕ ↦ ∫ u : SpacetimeN (m + 1), F.1 u * svN S (m + 1) (trS u (β k)))
      atTop (𝓝 (S (m + 1) F)) := by
    have h1 := superposition_tendsto (hlaws.osHyp hC₀) (m + 1) (half_pos hδ)
      (fun _ u ↦ F.1 u) (fun k u ↦ trS u (β k)) hΨ_shell hInt_L1 hF_shell
      (tendsto_integral_smul_trCls_prodBump m N₀ F.1)
    rwa [svN_val] at h1
  -- Step 2 (DCT): `∫ F(u) S(Ψ^{N₀+k}_u) du → ∫ F(u) T m (wickDiff m u) du`.
  obtain ⟨Sb, hSb⟩ := exists_l1_extension (hlaws.osHyp hC₀) (m + 1) (half_pos hδ)
  obtain ⟨B, hB0, hB⟩ := svN_bound (hlaws.osHyp hC₀) (m + 1) (half_pos hδ)
  have hmeas_k : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun u : SpacetimeN (m + 1) ↦ F.1 u * svN S (m + 1) (trS u (β k))) volume := by
    intro k
    have heq : (fun u : SpacetimeN (m + 1) ↦ F.1 u * svN S (m + 1) (trS u (β k))) =
        fun u ↦ Sb (F.1 u • clsCLM (m + 1) (trS u (β k))) := by
      funext u
      exact (ext_smul_cls hSb (F.1 u) (trS u (β k)) (hΨ_shell k u)).symm
    rw [heq]
    exact (Sb.integrable_comp (hInt_L1 k)).aestronglyMeasurable
  have hbound_pt : ∀ (k : ℕ) (u : SpacetimeN (m + 1)),
      ‖F.1 u * svN S (m + 1) (trS u (β k))‖ ≤ B * ‖F.1 u‖ := by
    intro k u
    rw [norm_mul]
    by_cases hu : F.1 u = 0
    · simp only [hu, norm_zero, zero_mul, mul_zero, le_refl]
    · have hbd := hB _ (hΨ_shell k u hu)
      have hint : ∫ x : SpacetimeN (m + 1), ‖trS u (β k) x‖ = 1 := by
        have htr := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
          (fun x : SpacetimeN (m + 1) ↦ ‖β k x‖) u
        exact htr.trans (integral_norm_prodBump _ _ _)
      rw [hint, mul_one] at hbd
      calc ‖F.1 u‖ * ‖svN S (m + 1) (trS u (β k))‖ ≤ ‖F.1 u‖ * B :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ = B * ‖F.1 u‖ := mul_comm _ _
  have hbound_k : ∀ k : ℕ, ∀ᵐ u : SpacetimeN (m + 1) ∂volume,
      ‖F.1 u * svN S (m + 1) (trS u (β k))‖ ≤ B * ‖F.1 u‖ := fun k ↦
    Eventually.of_forall (hbound_pt k)
  have hpt : ∀ u : SpacetimeN (m + 1),
      Tendsto (fun k : ℕ ↦ F.1 u * svN S (m + 1) (trS u (β k))) atTop
        (𝓝 (F.1 u * tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m u))) := by
    intro u
    by_cases hu : F.1 u = 0
    · simp only [hu, zero_mul]
      exact tendsto_const_nhds
    · have h1 := tendsto_svN_prodBump_tubeKernel hC₀ hlaws ho4 hreal m u (hord u hu)
      have hshift : Tendsto (fun k : ℕ ↦ N₀ + k) atTop atTop :=
        (tendsto_add_atTop_nat N₀).congr fun k ↦ Nat.add_comm k N₀
      exact tendsto_const_nhds.mul (h1.comp hshift)
  have hdom_int : Integrable (fun u : SpacetimeN (m + 1) ↦ B * ‖F.1 u‖) :=
    (F.1.integrable (μ := volume)).norm.const_mul B
  have ht_DCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun u : SpacetimeN (m + 1) ↦ B * ‖F.1 u‖)
    hmeas_k hdom_int hbound_k (Eventually.of_forall hpt)
  have hInt_lim : Integrable (fun u : SpacetimeN (m + 1) ↦
      F.1 u * tubeKernel hC₀ hlaws ho4 hreal m (wickDiff m u)) :=
    hdom_int.mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas_k (Eventually.of_forall hpt))
      (Eventually.of_forall fun u ↦
        le_of_tendsto (hpt u).norm (Eventually.of_forall fun k ↦ hbound_pt k u))
  exact ⟨hInt_lim, tendsto_nhds_unique ht_E2 ht_DCT⟩

include hC₀ hlaws ho4 hreal in
/-- **ROW E7 — UNCONDITIONAL CLOSURE OF WALL W0 (`TubeWall S`, YM RECORD §5.2 (vii)).**
    Every family `S` with `1 ≤ C₀`, `OffDiagLimitLaws C₀ S`, `O(4)`-invariance `ho4`, and reality
    on real functions `hreal` satisfies `TubeWall S` unconditionally, with zero cone, bundle, or
    lattice hypotheses. -/
theorem offDiag_tubeWall : TubeWall S :=
  ⟨tubeKernel hC₀ hlaws ho4 hreal,
   tubeKernel_differentiableOn hC₀ hlaws ho4 hreal,
   fun m F hord ↦ (tubeKernel_bridge_and_integrable hC₀ hlaws ho4 hreal m F hord).2⟩

include hC₀ hlaws ho4 hreal in
/-- **ROW E7, TARGET FIELDS:** delivers `tubeFn`, `hTube_holo`, and `hTube_schwinger_bridge` in
    the exact form required by `GroundedYangMills4DCore`, directly from `offDiag_tubeWall` and
    `TubeWall.fields`. -/
theorem offDiag_tubeFields :
    ∃ tubeFn : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ,
      (∀ (m : ℕ) (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
        (∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) →
        DifferentiableAt ℂ
          (fun z : ℂ ↦ tubeFn m (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
          (ζ₀ j₀ μ₀)) ∧
      (∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
        (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
        S (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn m (wickDiff m x)) :=
  (offDiag_tubeWall hC₀ hlaws ho4 hreal).fields

end Laws

/-! ## Section 5. Known Answer 56.3 (a): The Fair Sign `modelS` -/

/-- The fair sign `modelS` is real on real test functions. -/
theorem modelS_real (n : ℕ) (F : OffDiagSchwartzSubmodule n)
    (hF : ∀ x : SpacetimeN n, (F.1 x).im = 0) : (modelS n F).im = 0 := by
  rw [modelS_apply]
  have h1 : ∀ x : SpacetimeN n, F.1 x = (((F.1 x).re : ℝ) : ℂ) := fun x ↦
    Complex.ext rfl (by rw [Complex.ofReal_im, hF x])
  have h2 : ∫ x : SpacetimeN n, F.1 x = ((∫ x : SpacetimeN n, (F.1 x).re : ℝ) : ℂ) := by
    rw [integral_congr_ae (Eventually.of_forall h1), integral_complex_ofReal]
  rw [h2]
  unfold evenWeight
  split_ifs
  · rw [one_mul, Complex.ofReal_im]
  · rw [zero_mul, Complex.zero_im]

/-- **KNOWN ANSWER 56.3 (a):** for the fair sign `modelS`, the forward-tube kernel `tubeKernel m`
    is identically the constant `evenWeight (m + 1)` (`1` for odd `m`, `0` for even `m`) on the
    entire forward tube. -/
theorem modelS_tubeKernel_eq_evenWeight (m : ℕ) {z : Fin m → Fin 4 → ℂ}
    (hz : ∀ j : Fin m, imVec4 (z j) ∈ ForwardCone4D) :
    tubeKernel le_rfl coin_limitLaws modelS_o4 modelS_real m z = evenWeight (m + 1) := by
  have hp : tubeCoord m z ∈ tubeSet m 3 := tubeCoord_mem_tubeSet_iff.mpr hz
  obtain ⟨s₀, hs₀, hpN⟩ := exists_pos_mem_tubeNarrow hp
  have hstep : tubeKernel le_rfl coin_limitLaws modelS_o4 modelS_real m z =
      Ts0 le_rfl coin_limitLaws modelS_o4 modelS_real hs₀ m (shiftGap s₀ (tubeCoord m z)) :=
    tubeKernelTP_eq_Ts0 le_rfl coin_limitLaws modelS_o4 modelS_real hs₀ m hpN
  rw [hstep]
  have hmem : shiftGap s₀ (tubeCoord m z) ∈ tubeSet m 3 := shiftGap_mem_tubeSet_iff.mpr hpN
  have hconst : ∀ n : ℕ,
      Gn (coin_limitLaws.osHyp le_rfl) hs₀ m n (shiftGap s₀ (tubeCoord m z)) =
        evenWeight (m + 1) := by
    intro n
    have hmem0 : shiftGap s₀ (tubeCoord m z) ∈ tubeNarrow m 0 :=
      mem_tubeSet_iff_mem_tubeNarrow_zero.mp hmem
    have hGd : DifferentiableOn ℂ (Gn (coin_limitLaws.osHyp le_rfl) hs₀ m n) (tubeNarrow m 0) :=
      (Gn_differentiableOn le_rfl coin_limitLaws modelS_o4 hs₀ m n).mono
        (tubeNarrow_subset_tubeSet m le_rfl)
    refine eqOn_tubeNarrow hGd (differentiableOn_const (evenWeight (m + 1))) (fun t y ht ↦ ?_) hmem0
    have hq : ∀ j, 0 < gapT s₀ (wposCfg s₀ t y) j := fun j ↦ by
      rw [gapT_wposCfg]
      exact ht j
    have heq : realPt t y =
        (fun j ↦ ((gapT s₀ (wposCfg s₀ t y) j : ℝ) : ℂ),
         fun j i ↦ ((gapY (wposCfg s₀ t y) j i : ℝ) : ℂ)) := by
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun i ↦ ?_)
      · exact congrArg (fun r : ℝ ↦ (r : ℂ)) (gapT_wposCfg s₀ t y j).symm
      · exact congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun (gapY_wposCfg s₀ t y j).symm i)
    rw [heq]
    have hwg := (wordG_gap le_rfl coin_limitLaws modelS_o4 modelS_real
      (rad_pos hs₀ n) (two_rad_le s₀ n) m (wposCfg s₀ t y) hq).symm
    change wordG (coin_limitLaws.osHyp le_rfl)
      (bumpLetterM s₀ (rad s₀ n) (rad_pos hs₀ n) (two_rad_le s₀ n)) m _ = evenWeight (m + 1)
    rw [hwg]
    have hsep : ∀ i j : Fin (m + 1), i ≠ j →
        (2 * s₀) ^ 2 ≤ euclidNormSq4 (wposCfg s₀ t y i - wposCfg s₀ t y j) :=
      sep_of_gapD (wposCfg s₀ t y) (by linarith) fun j ↦ by
        rw [gapD_wposCfg]
        linarith [ht j]
    have hsh : trS (wposCfg s₀ t y) (prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1)) ∈
        shellS (m + 1) (2 * s₀ / 2) :=
      mem_shellS_of_near (by linarith : (0 : ℝ) < 2 * s₀) (rad_pos hs₀ n)
        (by linarith [two_rad_le s₀ n]) hsep
        (fun x hx j ↦ near_of_trS_prodBump_ne_zero (rad_pos hs₀ n) hx j)
    rw [svN_of_mem (shellS_le _ _ hsh), modelS_apply]
    have hint : ∫ x : SpacetimeN (m + 1),
        trS (wposCfg s₀ t y) (prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1)) x = 1 := by
      have htr := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN (m + 1))))
        (fun x : SpacetimeN (m + 1) ↦ prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1) x)
        (wposCfg s₀ t y)
      exact htr.trans (integral_prodBump (rad s₀ n) (rad_pos hs₀ n) (m + 1))
    rw [hint, mul_one]
  have ht := Ts0_tendsto le_rfl coin_limitLaws modelS_o4 modelS_real hs₀ m hmem
  have ht' : Tendsto (fun n ↦ Gn (coin_limitLaws.osHyp le_rfl) hs₀ m n (shiftGap s₀ (tubeCoord m z)))
      atTop (𝓝 (evenWeight (m + 1))) :=
    tendsto_const_nhds.congr fun n ↦ (hconst n).symm
  exact tendsto_nhds_unique ht ht'

/-- The fair sign `modelS` satisfies `TubeWall modelS` unconditionally. -/
theorem coin_tubeWall : TubeWall modelS :=
  offDiag_tubeWall le_rfl coin_limitLaws modelS_o4 modelS_real

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.tubeCoord_mem_tubeSet_iff
#print axioms Aperanton.OffDiagTimeGap.tendsto_integral_smul_trCls_prodBump
#print axioms Aperanton.OffDiagTimeGap.exists_Ts0
#print axioms Aperanton.OffDiagTimeGap.Ts0_differentiableOn
#print axioms Aperanton.OffDiagTimeGap.Ts0_tendsto
#print axioms Aperanton.OffDiagTimeGap.Ts0_shiftGap_eq
#print axioms Aperanton.OffDiagTimeGap.tubeKernelTP_eq_Ts0
#print axioms Aperanton.OffDiagTimeGap.tubeKernelTP_differentiableOn
#print axioms Aperanton.OffDiagTimeGap.tubeKernel_eq_Ts0
#print axioms Aperanton.OffDiagTimeGap.tubeKernel_differentiableOn
#print axioms Aperanton.OffDiagTimeGap.tendsto_svN_prodBump_tubeKernel
#print axioms Aperanton.OffDiagTimeGap.norm_tubeKernel_wickDiff_le
#print axioms Aperanton.OffDiagTimeGap.tubeKernel_bridge_and_integrable
#print axioms Aperanton.OffDiagTimeGap.offDiag_tubeWall
#print axioms Aperanton.OffDiagTimeGap.offDiag_tubeFields
#print axioms Aperanton.OffDiagTimeGap.modelS_real
#print axioms Aperanton.OffDiagTimeGap.modelS_tubeKernel_eq_evenWeight
#print axioms Aperanton.OffDiagTimeGap.coin_tubeWall
