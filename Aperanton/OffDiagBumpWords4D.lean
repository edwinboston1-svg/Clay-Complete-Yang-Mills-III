/-
  Aperanton/OffDiagBumpWords4D.lean -- THE WORDS OF ONE BUMP: THE NORMALISED BUMP, ITS PRODUCT OVER THE
  POINTS, THE LETTER MADE OF IT, AND THE FUNCTION OF THE WORD AT ITS REAL POINTS AS THE FAMILY ON A
  TRANSLATED PRODUCT OF BUMPS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file): the objects of
  56.2 and the second sentence of row E4.

  The objects.
   `nbump ε`: the radial bump of radius `ε` at the origin divided by its integral; real, `≥ 0`,
   zero off the ball of radius `ε`, `∫ = 1`, `∫ ‖·‖ = 1`.
   `prodBump ε n`: its product over `n` points, `x ↦ ∏_k nbump ε (x k)`; `∫ = 1`, `∫ ‖·‖ = 1`.
   The translate `trS u (prodBump ε n)` is the function `Ψ^ε_u` of 56.2, `x ↦ ∏_k nbump ε (x k − u k)`.
   `bumpLetter s₀ ε` (`ε < s₀`): the letter with the function `nbump ε (· − s₀ e₀)`, the times
   `[s₀ − ε, s₀ + ε]` and the length `2 s₀`; its margin is `s₀ − ε`.  `bumpLetterM s₀ ε`
   (`2 ε ≤ s₀`): the same as a letter of margin at least `s₀ / 2`.
   `wordG hS Λ m`: the scalar product with the vacuum of the tube function of the word of the one
   letter `Λ` in each of its `m + 1` places; a function of the gaps and the complex translations.
   `gapT s₀ u`, `gapY u`: the time gaps of a configuration above `2 s₀`, and its space differences.

  What is proved.
   `mem_shellS_of_near`: a Schwartz function that vanishes unless every point is within `ε` of its
   centre, the centres pairwise at distance `δ ≥ 4 ε`, is in the shell `δ / 2`.
   `svN_shift`: the family does not move when every point is translated by one vector.
   For a family with the laws of a limit, the invariance under `O(4)` and reality:
   `wordG_differentiableOn` (on `tubeSet m 3`); `norm_wordG_le` (on a box, one bound for every
   letter whose function has `L¹` norm `1`); `wordG_ofReal` (at real gaps and real translations it
   is the family on the product of the translates of the function of the letter);
   `wordG_gap`: for a configuration `u` whose time gaps are above `2 s₀`,
       `svN S (m + 1) (trS u (prodBump ε (m + 1))) = wordG (bumpLetterM s₀ ε) m (gapT s₀ u, gapY u)`.
   That is the second sentence of row E4: `S (m+1) Ψ^ε_u = G^{s₀}_ε (gap_{s₀}(u))`.

  NOT proved here: rows E6, E7.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagWordProduct4D
import Aperanton.OffDiagConeDecay4D
import Aperanton.SchwartzL1Translates4D
import Aperanton.OffDiagTimeGapCarrier4D
import Aperanton.OffDiagRadialBump4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagTimeGap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime
open Aperanton.MellinGap (WordSystem trl orthant tubeSet eucl)
open Aperanton.OffDiagL1 (svN svN_val svN_of_mem shellS mem_shellS)
open Aperanton.L1Translates (trS trS_apply)
open Aperanton.OffDiagBoostCurves (datum_cwTube_differentiableOn datum_cwTube_ofReal_ofReal
  datum_norm_cwTube_le)

noncomputable section

/-! ## The normalised bump -/

/-- The integral of the radial bump of radius `ε` at the origin. -/
def bumpMass (ε : ℝ) (hε : 0 < ε) : ℝ := ∫ v : Spacetime4, (radialBump ε hε 0 v).re

lemma radialBump_zero_eq (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) :
    radialBump ε hε 0 v = (((radialBump ε hε 0 v).re : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact radialRaw_im ε 0 v

lemma radialBump_re_nonneg (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) :
    0 ≤ (radialBump ε hε 0 v).re := by
  show 0 ≤ (radialRaw ε 0 v).re
  unfold radialRaw
  rw [Complex.ofReal_re]
  exact Real.smoothTransition.nonneg _

lemma bumpMass_pos (ε : ℝ) (hε : 0 < ε) : 0 < bumpMass ε hε := by
  have hc : Continuous fun v : Spacetime4 ↦ (radialBump ε hε 0 v).re :=
    Complex.continuous_re.comp (radialBump ε hε 0).continuous
  have hcs : HasCompactSupport fun v : Spacetime4 ↦ (radialBump ε hε 0 v).re :=
    (radialRaw_hasCompactSupport hε 0).comp_left (g := Complex.re) Complex.zero_re
  have h0 : (radialBump ε hε 0 0).re ≠ 0 := by
    have e : (radialBump ε hε 0 0).re = 1 := by
      show (radialRaw ε 0 0).re = 1
      unfold radialRaw
      rw [Complex.ofReal_re, sub_zero, euclidNormSq4_zero, sub_zero,
        div_self (pow_ne_zero 2 hε.ne'), Real.smoothTransition.one]
    rw [e]
    exact one_ne_zero
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs
    (fun v ↦ radialBump_re_nonneg ε hε v) h0

/-- The radial bump of radius `ε` at the origin, divided by its integral. -/
def nbump (ε : ℝ) (hε : 0 < ε) : SchwartzMap Spacetime4 ℂ :=
  (((bumpMass ε hε)⁻¹ : ℝ) : ℂ) • radialBump ε hε 0

/-- The real profile of the normalised bump. -/
def nbR (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) : ℝ :=
  (bumpMass ε hε)⁻¹ * (radialBump ε hε 0 v).re

lemma nbump_eq (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) :
    nbump ε hε v = ((nbR ε hε v : ℝ) : ℂ) := by
  have h := radialBump_zero_eq ε hε v
  show (((bumpMass ε hε)⁻¹ : ℝ) : ℂ) * radialBump ε hε 0 v =
    (((bumpMass ε hε)⁻¹ * (radialBump ε hε 0 v).re : ℝ) : ℂ)
  rw [Complex.ofReal_mul, ← h]

lemma nbR_nonneg (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) : 0 ≤ nbR ε hε v :=
  mul_nonneg (inv_nonneg.mpr (bumpMass_pos ε hε).le) (radialBump_re_nonneg ε hε v)

lemma nbump_im (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) : (nbump ε hε v).im = 0 := by
  rw [nbump_eq]
  exact Complex.ofReal_im _

lemma norm_nbump (ε : ℝ) (hε : 0 < ε) (v : Spacetime4) : ‖nbump ε hε v‖ = nbR ε hε v := by
  rw [nbump_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nbR_nonneg ε hε v)]

lemma radialRaw_ne_zero_of_nbump {ε : ℝ} (hε : 0 < ε) {v : Spacetime4}
    (h : nbump ε hε v ≠ 0) : radialRaw ε 0 v ≠ 0 := by
  intro h0
  apply h
  show (((bumpMass ε hε)⁻¹ : ℝ) : ℂ) * radialRaw ε 0 v = 0
  rw [h0, mul_zero]

/-- The normalised bump vanishes off the ball of radius `ε`. -/
lemma lt_of_nbump_ne_zero {ε : ℝ} (hε : 0 < ε) {v : Spacetime4} (h : nbump ε hε v ≠ 0) :
    euclidNormSq4 v < ε ^ 2 := by
  have h2 := lt_of_radialRaw_ne_zero (radialRaw_ne_zero_of_nbump hε h)
  rwa [sub_zero] at h2

lemma abs_coord_lt_of_nbump_ne_zero {ε : ℝ} (hε : 0 < ε) {v : Spacetime4}
    (h : nbump ε hε v ≠ 0) (μ : Fin 4) : |v μ| < ε := by
  have h2 := abs_coord_lt_of_radialRaw_ne_zero hε (radialRaw_ne_zero_of_nbump hε h) μ
  simpa using h2

lemma integral_nbR (ε : ℝ) (hε : 0 < ε) : ∫ v : Spacetime4, nbR ε hε v = 1 := by
  show ∫ v : Spacetime4, (bumpMass ε hε)⁻¹ * (radialBump ε hε 0 v).re = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (bumpMass_pos ε hε).ne'

lemma integral_nbump (ε : ℝ) (hε : 0 < ε) : ∫ v : Spacetime4, nbump ε hε v = 1 := by
  have h1 : ∫ v : Spacetime4, nbump ε hε v = ∫ v : Spacetime4, ((nbR ε hε v : ℝ) : ℂ) :=
    integral_congr_ae (Eventually.of_forall fun v ↦ nbump_eq ε hε v)
  rw [h1, integral_complex_ofReal, integral_nbR, Complex.ofReal_one]

lemma integral_norm_nbump (ε : ℝ) (hε : 0 < ε) : ∫ v : Spacetime4, ‖nbump ε hε v‖ = 1 := by
  have h1 : ∫ v : Spacetime4, ‖nbump ε hε v‖ = ∫ v : Spacetime4, nbR ε hε v :=
    integral_congr_ae (Eventually.of_forall fun v ↦ norm_nbump ε hε v)
  rw [h1, integral_nbR]

lemma l1n_nbump (ε : ℝ) (hε : 0 < ε) : l1n (nbump ε hε) = 1 := integral_norm_nbump ε hε

/-! ## The product over the points -/

/-- The product of the normalised bump over `n` points. -/
def prodBump (ε : ℝ) (hε : 0 < ε) (n : ℕ) : SchwartzMap (SpacetimeN n) ℂ :=
  schwartzProdOfCpt n ε (fun _ ↦ nbump ε hε) hε
    (fun _ v hv ↦ (lt_of_nbump_ne_zero hε hv).le)

lemma prodBump_apply (ε : ℝ) (hε : 0 < ε) (n : ℕ) (x : SpacetimeN n) :
    prodBump ε hε n x = ∏ k : Fin n, nbump ε hε (x k) := rfl

lemma lt_of_prodBump_ne_zero {ε : ℝ} (hε : 0 < ε) {n : ℕ} {x : SpacetimeN n}
    (h : prodBump ε hε n x ≠ 0) (k : Fin n) : euclidNormSq4 (x k) < ε ^ 2 := by
  refine lt_of_nbump_ne_zero hε fun h0 ↦ h ?_
  rw [prodBump_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k) h0

lemma integral_prodBump (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∫ x : SpacetimeN n, prodBump ε hε n x = 1 := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin n) (E := fun _ ↦ Spacetime4)
    (𝕜 := ℂ) (fun _ v ↦ nbump ε hε v)
  have h1 : ∫ x : SpacetimeN n, prodBump ε hε n x =
      ∏ _k : Fin n, ∫ v : Spacetime4, nbump ε hε v := h
  rw [h1]
  simp only [integral_nbump, Finset.prod_const_one]

lemma integral_norm_prodBump (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∫ x : SpacetimeN n, ‖prodBump ε hε n x‖ = 1 := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin n) (E := fun _ ↦ Spacetime4)
    (𝕜 := ℝ) (fun _ v ↦ ‖nbump ε hε v‖)
  have h1 : ∫ x : SpacetimeN n, ‖prodBump ε hε n x‖ =
      ∫ x : SpacetimeN n, ∏ k : Fin n, ‖nbump ε hε (x k)‖ :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      show ‖prodBump ε hε n x‖ = ∏ k : Fin n, ‖nbump ε hε (x k)‖
      rw [prodBump_apply, norm_prod])
  have h2 : ∫ x : SpacetimeN n, ∏ k : Fin n, ‖nbump ε hε (x k)‖ =
      ∏ _k : Fin n, ∫ v : Spacetime4, ‖nbump ε hε v‖ := h
  rw [h1, h2]
  simp only [integral_norm_nbump, Finset.prod_const_one]

lemma trS_prodBump_apply (ε : ℝ) (hε : 0 < ε) (n : ℕ) (u x : SpacetimeN n) :
    trS u (prodBump ε hε n) x = ∏ k : Fin n, nbump ε hε (x k - u k) := rfl

lemma near_of_trS_prodBump_ne_zero {ε : ℝ} (hε : 0 < ε) {n : ℕ} {u x : SpacetimeN n}
    (h : trS u (prodBump ε hε n) x ≠ 0) (k : Fin n) : euclidNormSq4 (x k - u k) < ε ^ 2 :=
  lt_of_prodBump_ne_zero hε (x := x - u) h k

/-! ## The shell of a function that lives near separated centres -/

lemma euclidNormSq4_neg' (v : Spacetime4) : euclidNormSq4 (-v) = euclidNormSq4 v := by
  unfold euclidNormSq4
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  show (-(v μ)) ^ 2 = (v μ) ^ 2
  exact neg_sq (v μ)

/-- **A FUNCTION THAT LIVES WITHIN `ε` OF CENTRES PAIRWISE AT DISTANCE `δ ≥ 4 ε` IS IN THE SHELL
`δ / 2`.** -/
theorem mem_shellS_of_near {n : ℕ} {u : SpacetimeN n} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hεδ : 4 * ε ≤ δ)
    (hu : ∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (u i - u j))
    {G : SchwartzMap (SpacetimeN n) ℂ}
    (hG : ∀ x : SpacetimeN n, G x ≠ 0 → ∀ k : Fin n, euclidNormSq4 (x k - u k) < ε ^ 2) :
    G ∈ shellS n (δ / 2) := by
  have h16 : 16 * ε ^ 2 ≤ δ ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hεδ) (by linarith : (0 : ℝ) ≤ δ + 4 * ε)
    nlinarith [hp]
  have hsep : ∀ x : SpacetimeN n, G x ≠ 0 → ∀ i j : Fin n, i ≠ j →
      (δ / 2) ^ 2 ≤ euclidNormSq4 (x i - x j) := by
    intro x hx i j hij
    have h1 := hu i j hij
    have ha := hG x hx i
    have hb := hG x hx j
    have h2 := euclidNormSq4_le_two (u i - u j) (x i - x j)
    have h3 := euclidNormSq4_le_two (u i - u j - (x i - x j)) (-(x i - u i))
    have e1 : u i - u j - (x i - x j) - -(x i - u i) = x j - u j := by abel
    rw [e1, euclidNormSq4_neg'] at h3
    nlinarith [h1, h2, h3, ha, hb, h16]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2 * ε ^ 2 + 2 * ∑ i : Fin n, euclidNormSq4 (u i) + 1 :=
    ⟨_, rfl⟩
  have hsum : 0 ≤ ∑ i : Fin n, euclidNormSq4 (u i) :=
    Finset.sum_nonneg fun i _ ↦ euclidNormSq4_nonneg (u i)
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    have hsq := sq_nonneg ε
    linarith
  have hRR : R ≤ R ^ 2 := by
    have hp := mul_nonneg (by linarith : (0 : ℝ) ≤ R) (by linarith : (0 : ℝ) ≤ R - 1)
    nlinarith [hp]
  have hbd : ∀ x : SpacetimeN n, G x ≠ 0 → ∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2 := by
    intro x hx i
    have h1 := euclidNormSq4_le_two (x i) (u i)
    have h2 := hG x hx i
    have h3 : euclidNormSq4 (u i) ≤ ∑ j : Fin n, euclidNormSq4 (u j) :=
      Finset.single_le_sum (f := fun j : Fin n ↦ euclidNormSq4 (u j))
        (fun j _ ↦ euclidNormSq4_nonneg (u j)) (Finset.mem_univ i)
    have h4 : euclidNormSq4 (x i) ≤ R := by
      rw [hRdef]
      linarith
    exact h4.trans hRR
  have hoff : IsOffDiagTest n G :=
    ⟨δ / 2, R, half_pos hδ, lt_of_lt_of_le one_pos hR1,
      fun x hx ↦ ⟨fun i ↦ hbd x hx i, fun i j hij ↦ hsep x hx i j hij⟩⟩
  exact mem_shellS.mpr ⟨hoff, fun x hx i j hij ↦ hsep x hx i j hij⟩

/-! ## The letter of one bump -/

/-- **THE LETTER OF ONE BUMP**: the function `nbump ε (· − s₀ e₀)`, the times `[s₀ − ε, s₀ + ε]`,
the length `2 s₀`. -/
def bumpLetter (s₀ ε : ℝ) (hε : 0 < ε) (hεs : ε < s₀) : Letter where
  g := transFn (timeVec s₀) (nbump ε hε)
  a := s₀ - ε
  b := s₀ + ε
  c := 2 * s₀
  R := 2 * (ε + 1 + euclidNormSq4 (timeVec s₀))
  ha := sub_pos.mpr hεs
  hab := by linarith
  hbc := by linarith
  hR := by
    have h := euclidNormSq4_nonneg (timeVec s₀)
    linarith
  hreal := fun v ↦ nbump_im ε hε (v - timeVec s₀)
  hbdd := transFn_bdd hε (fun v hv ↦ (lt_of_nbump_ne_zero hε hv).le) (timeVec s₀)
  hslab := fun v hv ↦ by
    have h1 : nbump ε hε (v - timeVec s₀) ≠ 0 := hv
    have h2 := abs_coord_lt_of_nbump_ne_zero hε h1 0
    have e : (v - timeVec s₀) 0 = v 0 - s₀ := by
      show v 0 - timeVec s₀ 0 = v 0 - s₀
      rw [timeVec_time]
    rw [e] at h2
    have h3 := abs_lt.mp h2
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

lemma bumpLetter_margin (s₀ ε : ℝ) (hε : 0 < ε) (hεs : ε < s₀) :
    (bumpLetter s₀ ε hε hεs).margin = s₀ - ε := by
  show min (s₀ - ε) (2 * s₀ - (s₀ + ε)) = s₀ - ε
  have e : 2 * s₀ - (s₀ + ε) = s₀ - ε := by ring
  rw [e, min_self]

/-- The letter of one bump, as a letter of margin at least `s₀ / 2`. -/
def bumpLetterM (s₀ ε : ℝ) (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) : LetterM (s₀ / 2) :=
  ⟨bumpLetter s₀ ε hε (by linarith), by
    rw [bumpLetter_margin]
    linarith⟩

lemma bumpLetterM_g (s₀ ε : ℝ) (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) :
    (bumpLetterM s₀ ε hε hεs).1.g = transFn (timeVec s₀) (nbump ε hε) := rfl

lemma bumpLetterM_c (s₀ ε : ℝ) (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) :
    (bumpLetterM s₀ ε hε hεs).1.c = 2 * s₀ := rfl

lemma l1n_bumpLetterM (s₀ ε : ℝ) (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) :
    l1n (bumpLetterM s₀ ε hε hεs).1.g = 1 := by
  rw [bumpLetterM_g, l1n_transFn, l1n_nbump]

/-! ## The family is not moved by a translation of every point -/

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

lemma svN_of_not_mem' {n : ℕ} {G : SchwartzMap (SpacetimeN n) ℂ}
    (h : G ∉ OffDiagSchwartzSubmodule n) : svN S n G = 0 := by
  unfold svN
  exact dite_eq_right h

/-- **THE FAMILY DOES NOT MOVE WHEN EVERY POINT IS TRANSLATED BY ONE VECTOR.** -/
theorem svN_shift (hS : OffDiagOSHyp S) (n : ℕ) (a : Spacetime4)
    (G : SchwartzMap (SpacetimeN n) ℂ) :
    svN S n (trS (fun _ : Fin n ↦ a) G) = svN S n G := by
  by_cases h : G ∈ OffDiagSchwartzSubmodule n
  · have h' : trS (fun _ : Fin n ↦ a) G ∈ OffDiagSchwartzSubmodule n :=
      isOffDiagTest_schwartzShiftN a h
    rw [svN_of_mem h', svN_of_mem h]
    exact hS.shift n a ⟨G, h⟩
  · have h' : trS (fun _ : Fin n ↦ a) G ∉ OffDiagSchwartzSubmodule n := by
      intro hm
      apply h
      have h2 : trS (fun _ : Fin n ↦ -a) (trS (fun _ : Fin n ↦ a) G) ∈
          OffDiagSchwartzSubmodule n := isOffDiagTest_schwartzShiftN (-a) hm
      have e : trS (fun _ : Fin n ↦ -a) (trS (fun _ : Fin n ↦ a) G) = G := by
        ext x
        show G (x - (fun _ : Fin n ↦ -a) - fun _ : Fin n ↦ a) = G x
        congr 1
        funext k
        show x k - -a - a = x k
        abel
      rw [e] at h2
      exact h2
    rw [svN_of_not_mem' h', svN_of_not_mem' h]

/-! ## The function of the word of one letter -/

/-- **THE FUNCTION OF THE WORD OF ONE LETTER**: the scalar product with the vacuum of the tube
function of the word with the letter `Λ` in each of its `m + 1` places. -/
def wordG (hS : OffDiagOSHyp S) {μ : ℝ} (Λ : LetterM μ) (m : ℕ)
    (p : (Fin m → ℂ) × (Fin m → Fin 3 → ℂ)) : ℂ :=
  inner ℂ (osVacuumC (osDataOfOffDiag hS))
    ((wordSys hS μ).cwTube tauM m (fun _ ↦ [Λ]) p.1 p.2)

section Laws

variable {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
  (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagO4N n R F) = S n F)

include ho4 in
/-- The function of the word is differentiable over `ℂ` on the tube. -/
theorem wordG_differentiableOn {μ : ℝ} (hμ : 0 < μ) (Λ : LetterM μ) (m : ℕ) :
    DifferentiableOn ℂ (wordG (hlaws.osHyp hC₀) Λ m) (tubeSet m 3) := by
  have h := datum_cwTube_differentiableOn hC₀ hlaws ho4 hμ m (fun _ ↦ [Λ])
  have h2 : DifferentiableOn ℂ (fun p : (Fin m → ℂ) × (Fin m → Fin 3 → ℂ) ↦
      (innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))))
        ((wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ]) p.1 p.2)) (tubeSet m 3) :=
    (innerSL ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀)))).differentiable.comp_differentiableOn
      h
  exact h2

include ho4 in
/-- **ONE BOUND ON A BOX FOR EVERY LETTER WHOSE FUNCTION HAS `L¹` NORM `1`.** -/
theorem norm_wordG_le {μ : ℝ} (hμ : 0 < μ) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (m : ℕ) :
    ∃ M : ℝ, ∀ Λ : LetterM μ, l1n Λ.1.g = 1 →
      ∀ p : (Fin m → ℂ) × (Fin m → Fin 3 → ℂ),
        (∀ j, ‖p.1 j‖ ≤ Z ∧ eucl (fun k ↦ (p.2 j k).im) + g ≤ (p.1 j).re) →
        ‖wordG (hlaws.osHyp hC₀) Λ m p‖ ≤ M := by
  obtain ⟨C', -, hC'⟩ := datum_norm_cwTube_le hC₀ hlaws ho4 hμ hg hZ m
  refine ⟨C' (m + 1) * growA C₀ μ ^ (m + 1), fun Λ hΛ p hp ↦ ?_⟩
  have h2 : ∑ _j : Fin (m + 1), ([Λ] : List (LetterM μ)).length = m + 1 := by simp
  have e : nuL (growA C₀ μ) (lettersOf ([Λ] : List (LetterM μ))) = growA C₀ μ := by
    show nuL (growA C₀ μ) [Λ.1] = growA C₀ μ
    rw [nuL_cons, nuL_nil, hΛ, mul_one, mul_one]
  have h3 : ∏ _j : Fin (m + 1), nuL (growA C₀ μ) (lettersOf ([Λ] : List (LetterM μ))) =
      growA C₀ μ ^ (m + 1) := by
    rw [Finset.prod_const, e, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖(wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ]) p.1 p.2‖ ≤
      C' (∑ _j : Fin (m + 1), ([Λ] : List (LetterM μ)).length) *
        ∏ _j : Fin (m + 1), nuL (growA C₀ μ) (lettersOf ([Λ] : List (LetterM μ))) :=
    hC' (fun _ ↦ [Λ]) p.1 p.2 hp
  rw [h2, h3] at h1
  have h4 : ‖wordG (hlaws.osHyp hC₀) Λ m p‖ ≤
      ‖osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))‖ *
        ‖(wordSys (hlaws.osHyp hC₀) μ).cwTube tauM m (fun _ ↦ [Λ]) p.1 p.2‖ :=
    norm_inner_le_norm _ _
  rw [norm_osVacuumC, one_mul] at h4
  exact h4.trans h1

variable (hreal : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
  (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S n F).im = 0)

include ho4 hreal in
/-- **AT REAL GAPS AND REAL TRANSLATIONS THE FUNCTION OF THE WORD IS THE FAMILY ON THE PRODUCT OF
THE TRANSLATES OF THE FUNCTION OF THE LETTER.** -/
theorem wordG_ofReal {μ : ℝ} (hμ : 0 < μ) (Λ : LetterM μ) (m : ℕ) {t : Fin m → ℝ}
    (ht : ∀ j, 0 < t j) (y : Fin m → Fin 3 → ℝ) (G₀ : SchwartzMap (SpacetimeN (m + 1)) ℂ)
    (hG₀ : ∀ x : SpacetimeN (m + 1),
      G₀ x = ∏ k : Fin (m + 1), Λ.1.g (x k - wpos Λ.1.c m t y k)) :
    wordG (hlaws.osHyp hC₀) Λ m (fun j ↦ ((t j : ℝ) : ℂ), fun j k ↦ ((y j k : ℝ) : ℂ)) =
      svN S (m + 1) G₀ := by
  have h1 := datum_cwTube_ofReal_ofReal hC₀ hlaws ho4 hμ m (fun _ ↦ [Λ]) (t := t) ht y
  have h2 : wordG (hlaws.osHyp hC₀) Λ m
        (fun j ↦ ((t j : ℝ) : ℂ), fun j k ↦ ((y j k : ℝ) : ℂ)) =
      inner ℂ (chainVec (hlaws.osHyp hC₀) vac)
        (chainVec (hlaws.osHyp hC₀)
          ((wordSys (hlaws.osHyp hC₀) μ).wg m (trl tauM m (fun _ ↦ [Λ]) y) t)) :=
    congrArg (fun v ↦ inner ℂ (osVacuumC (osDataOfOffDiag (hlaws.osHyp hC₀))) v) h1
  rw [h2, inner_chainVec,
    kern_eq_pairVal (pairVal_symm_of_perm_o4 hlaws.perm ho4) (pairVal_im_eq_zero_of_real hreal)]
  exact pairVal_wordOne (hlaws.osHyp hC₀) Λ m t y ht G₀ hG₀

/-! ## The gaps of a configuration, and the centres of the word -/

/-- The time gaps of a configuration above `2 s₀`. -/
def gapT (s₀ : ℝ) {m : ℕ} (u : SpacetimeN (m + 1)) (j : Fin m) : ℝ :=
  u j.succ 0 - u j.castSucc 0 - 2 * s₀

/-- The space differences of a configuration. -/
def gapY {m : ℕ} (u : SpacetimeN (m + 1)) (j : Fin m) : Fin 3 → ℝ :=
  fun i ↦ u j.succ i.succ - u j.castSucc i.succ

/-- **THE CENTRES ARE THE POSITIONS OF THE WORD, MOVED BY THE FIRST CENTRE.** -/
lemma centre_eq_wpos (s₀ : ℝ) {m : ℕ} (u : SpacetimeN (m + 1)) :
    ∀ (k : ℕ) (hk : k < m + 1),
      u ⟨k, hk⟩ = wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + u 0
  | 0, hk => by
    have e : wpos (2 * s₀) m (gapT s₀ u) (gapY u) 0 + u 0 = u 0 := by
      rw [wpos_zero, zero_add]
    exact e.symm
  | k + 1, hk => by
    have hk' : k < m := Nat.lt_of_succ_lt_succ hk
    have ih := centre_eq_wpos s₀ u k (Nat.lt_succ_of_lt hk')
    have hstep := wpos_succ_sub (2 * s₀) m (gapT s₀ u) (gapY u) ⟨k, hk'⟩
    have hd : u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_succ_of_lt hk'⟩ =
        timeVec (2 * s₀ + gapT s₀ u ⟨k, hk'⟩) + spaceVec (gapY u ⟨k, hk'⟩) := by
      funext μ
      refine Fin.cases ?_ (fun i ↦ ?_) μ
      · show u ⟨k + 1, hk⟩ 0 - u ⟨k, Nat.lt_succ_of_lt hk'⟩ 0 =
          timeVec (2 * s₀ + (u ⟨k + 1, hk⟩ 0 - u ⟨k, Nat.lt_succ_of_lt hk'⟩ 0 - 2 * s₀)) 0 +
            spaceVec (gapY u ⟨k, hk'⟩) 0
        rw [timeVec_time, spaceVec_time]
        ring
      · show u ⟨k + 1, hk⟩ i.succ - u ⟨k, Nat.lt_succ_of_lt hk'⟩ i.succ =
          timeVec (2 * s₀ + gapT s₀ u ⟨k, hk'⟩) i.succ +
            (u ⟨k + 1, hk⟩ i.succ - u ⟨k, Nat.lt_succ_of_lt hk'⟩ i.succ)
        rw [timeVec_succ, zero_add]
    have hstep' : wpos (2 * s₀) m (gapT s₀ u) (gapY u) (k + 1) -
        wpos (2 * s₀) m (gapT s₀ u) (gapY u) k =
        timeVec (2 * s₀ + gapT s₀ u ⟨k, hk'⟩) + spaceVec (gapY u ⟨k, hk'⟩) := hstep
    have h1 : u ⟨k + 1, hk⟩ =
        (u ⟨k + 1, hk⟩ - u ⟨k, Nat.lt_succ_of_lt hk'⟩) + u ⟨k, Nat.lt_succ_of_lt hk'⟩ :=
      (sub_add_cancel _ _).symm
    rw [h1, hd, ← hstep', ih]
    abel

/-- The centres of the word of one bump with the gaps and the space differences of `u`: its first
centre is `s₀ e₀`. -/
def wordCentres (s₀ : ℝ) {m : ℕ} (u : SpacetimeN (m + 1)) : SpacetimeN (m + 1) :=
  fun k ↦ wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + timeVec s₀

lemma centre_eq (s₀ : ℝ) {m : ℕ} (u : SpacetimeN (m + 1)) (k : Fin (m + 1)) :
    u k = wordCentres s₀ u k + (u 0 - timeVec s₀) := by
  have h : u k = wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + u 0 := centre_eq_wpos s₀ u k k.2
  rw [h]
  show wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + u 0 =
    wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + timeVec s₀ + (u 0 - timeVec s₀)
  abel

include ho4 hreal in
/-- **ROW E4, ITS SECOND SENTENCE.**  For a configuration `u` whose time gaps are above `2 s₀`, the
family on the product of the bumps at `u` is the function of the word of one bump at the gaps
of `u`. -/
theorem wordG_gap {s₀ ε : ℝ} (hε : 0 < ε) (hεs : 2 * ε ≤ s₀) (m : ℕ) (u : SpacetimeN (m + 1))
    (hu : ∀ j : Fin m, 0 < gapT s₀ u j) :
    svN S (m + 1) (trS u (prodBump ε hε (m + 1))) =
      wordG (hlaws.osHyp hC₀) (bumpLetterM s₀ ε hε hεs) m
        (fun j ↦ ((gapT s₀ u j : ℝ) : ℂ), fun j k ↦ ((gapY u j k : ℝ) : ℂ)) := by
  have hs₀ : 0 < s₀ := by linarith
  have hG₀ : ∀ x : SpacetimeN (m + 1), trS (wordCentres s₀ u) (prodBump ε hε (m + 1)) x =
      ∏ k : Fin (m + 1), (bumpLetterM s₀ ε hε hεs).1.g
        (x k - wpos (bumpLetterM s₀ ε hε hεs).1.c m (gapT s₀ u) (gapY u) k) := by
    intro x
    show ∏ k : Fin (m + 1), nbump ε hε (x k - wordCentres s₀ u k) =
      ∏ k : Fin (m + 1), nbump ε hε
        (x k - wpos (2 * s₀) m (gapT s₀ u) (gapY u) k - timeVec s₀)
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    show nbump ε hε (x k - (wpos (2 * s₀) m (gapT s₀ u) (gapY u) k + timeVec s₀)) =
      nbump ε hε (x k - wpos (2 * s₀) m (gapT s₀ u) (gapY u) k - timeVec s₀)
    rw [sub_add_eq_sub_sub]
  have h1 := wordG_ofReal hC₀ hlaws ho4 hreal (half_pos hs₀) (bumpLetterM s₀ ε hε hεs) m hu
    (gapY u) (trS (wordCentres s₀ u) (prodBump ε hε (m + 1))) hG₀
  refine Eq.trans ?_ h1.symm
  have e : trS u (prodBump ε hε (m + 1)) =
      trS (fun _ : Fin (m + 1) ↦ u 0 - timeVec s₀)
        (trS (wordCentres s₀ u) (prodBump ε hε (m + 1))) := by
    ext x
    show prodBump ε hε (m + 1) (x - u) =
      prodBump ε hε (m + 1) (x - (fun _ : Fin (m + 1) ↦ u 0 - timeVec s₀) - wordCentres s₀ u)
    congr 1
    funext k
    show x k - u k = x k - (u 0 - timeVec s₀) - wordCentres s₀ u k
    rw [centre_eq s₀ u k]
    abel
  rw [e, svN_shift (hlaws.osHyp hC₀)]

end Laws

end

end Aperanton.OffDiagTimeGap

#print axioms Aperanton.OffDiagTimeGap.integral_prodBump
#print axioms Aperanton.OffDiagTimeGap.integral_norm_prodBump
#print axioms Aperanton.OffDiagTimeGap.mem_shellS_of_near
#print axioms Aperanton.OffDiagTimeGap.svN_shift
#print axioms Aperanton.OffDiagTimeGap.wordG_differentiableOn
#print axioms Aperanton.OffDiagTimeGap.norm_wordG_le
#print axioms Aperanton.OffDiagTimeGap.wordG_ofReal
#print axioms Aperanton.OffDiagTimeGap.wordG_gap
