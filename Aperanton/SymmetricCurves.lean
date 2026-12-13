/-
  Aperanton/SymmetricCurves.lean -- CURVES WHOSE GRAM DEPENDS ON THE SUM OF THE ANGLES: THE
  TRANSFER OF A SHIFT, THE SYMMETRY OF THE MOLLIFIED JETS, THEIR FACTORIAL BOUND FROM POSITIVITY,
  THE FAMILY OF JETS AND ITS GROUP, AND THE MOLLIFIED CURVE AS THE SERIES ON THE REAL AXIS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 49
  (staked alone, `84fde69100`, before any line of this file), rows M2, M3, M5, M7, M8.  No datum,
  no family of a field theory and no lattice in this file.

  `SumCurves v δ`: curves `v x : ℝ → K` with radii `δ x > 0`, continuous on `[−δ x, δ x]`, with
  `⟪v x θ, v y φ⟫ = ⟪v x θ′, v y φ′⟫` whenever `θ + φ = θ′ + φ′` in the intervals, the vectors
  `v x 0` spanning a dense subspace.  `wc v δ x` is `v x` cut to its interval.
  `molJet w k n = mol w (kD^[n] k) 0`.  `molFamily v δ` is the set of the jets
  `molJet (wc v δ x) k`, `k` a kernel of radius `< δ x`.

  What is proved.
   M2  `inner_mol_transfer`: `⟪mol w_x k (s + h), mol w_y l t⟫ = ⟪mol w_x k s, mol w_y l (t + h)⟫`
       for `r + |s| + |h| ≤ δ x`, `r′ + |t| + |h| ≤ δ y`.  Its ground is `inner_mol_mol`, the Gram
       of two mollified vectors as an iterated integral; no order of integration is exchanged.
   M3  `inner_mol_kD`: `⟪mol w_x (kD k) s, mol w_y l t⟫ = ⟪mol w_x k s, mol w_y (kD l) t⟫` for
       `r + |s| < δ x`, `r′ + |t| < δ y`;  `jetSym_molJet`.
   M5  `norm_mol_iterate_le`: for `r + |σ| + u/2 < δ x`, `u > 0`:
       `‖mol w_x (kD^[n] k) σ‖ (u/2)ⁿ ≤ √M n!`,
       `M = (‖mol w_x k (σ + u/2)‖² + ‖mol w_x k (σ − u/2)‖²)/2`.
   M7  `molFamily_jetFamily`: the family is a family of jets in the sense of section 48, so it
       has the group `jetGroup` with J4 to J6.
   M8  `jetF_molJet`: for `u > 0`, `2|s| < u`, `r + |s| + u/2 < δ x`:
       `jetF (molJet w_x k) s = mol w_x k s`.
       `jetGroup_molJet` (written after the first build): the group of the family carries
       `mol w_x k 0` to `jetF (molJet w_x k) (i t)` for `8|t| ≤ ρ`, `ρ` the radius of a bound.

  Classical (Fröhlich 1980; Klein and Landau 1981; S. Bernstein).  W = 0; the claim is the build.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.MollifiedCurve
public import Aperanton.SymmetricJetGroup

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate

namespace Aperanton.SymmetricJet

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## The Gram of two mollified vectors -/

/-- The inner product with a real multiple on the right. -/
lemma inner_real_smul_right (c : K) (a : ℝ) (b : K) :
    inner ℂ c (a • b) = (a : ℂ) * inner ℂ c b := by
  rw [← Complex.coe_smul, inner_smul_right]

/-- The inner product with a real multiple on the left. -/
lemma inner_real_smul_left (a : ℝ) (b c : K) :
    inner ℂ (a • b) c = (a : ℂ) * inner ℂ b c := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

/-- A vector against a mollified vector. -/
lemma inner_mol_right {w : ℝ → K} (hw : Integrable w) {r : ℝ} {l : ℝ → ℝ} (hl : IsKer r l)
    (c : K) (t : ℝ) :
    inner ℂ c (mol w l t) = ∫ φ, (l φ : ℂ) * inner ℂ c (w (φ + t)) := by
  unfold mol
  rw [← integral_inner (integrable_mol_integrand hw hl t) c]
  have e : (fun φ : ℝ ↦ inner ℂ c (l (φ - t) • w φ)) =
      fun φ : ℝ ↦ (fun ψ : ℝ ↦ (l ψ : ℂ) * inner ℂ c (w (ψ + t))) (φ - t) := by
    funext φ
    show inner ℂ c (l (φ - t) • w φ) = (l (φ - t) : ℂ) * inner ℂ c (w (φ - t + t))
    rw [inner_real_smul_right, sub_add_cancel]
  rw [e]
  exact integral_sub_right_eq_self (fun ψ : ℝ ↦ (l ψ : ℂ) * inner ℂ c (w (ψ + t))) t

/-- A mollified vector against a vector. -/
lemma inner_mol_left {w : ℝ → K} (hw : Integrable w) {r : ℝ} {k : ℝ → ℝ} (hk : IsKer r k)
    (c : K) (s : ℝ) :
    inner ℂ (mol w k s) c = ∫ θ, (k θ : ℂ) * inner ℂ (w (θ + s)) c := by
  have h1 := inner_mol_right hw hk c s
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [inner_conj_symm, ← integral_conj] at h2
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  show (starRingEnd ℂ) ((k θ : ℂ) * inner ℂ c (w (θ + s))) = (k θ : ℂ) * inner ℂ (w (θ + s)) c
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- **THE GRAM OF TWO MOLLIFIED VECTORS**, as an iterated integral. -/
theorem inner_mol_mol {w₁ w₂ : ℝ → K} (h₁ : Integrable w₁) (h₂ : Integrable w₂) {r r' : ℝ}
    {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) (s t : ℝ) :
    inner ℂ (mol w₁ k s) (mol w₂ l t) =
      ∫ φ, (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (w₁ (θ + s)) (w₂ (φ + t)) := by
  rw [inner_mol_right h₂ hl (mol w₁ k s) t]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  show (l φ : ℂ) * inner ℂ (mol w₁ k s) (w₂ (φ + t)) =
    (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (w₁ (θ + s)) (w₂ (φ + t))
  rw [inner_mol_left h₁ hk (w₂ (φ + t)) s]

/-! ## The hypothesis -/

variable {X : Type*}

/-- **THE HYPOTHESIS**: curves with radii, continuous on their intervals, whose Gram depends on the
sum of the angles there, and whose vectors at the angle `0` span a dense subspace. -/
structure SumCurves (v : X → ℝ → K) (δ : X → ℝ) : Prop where
  pos : ∀ x, 0 < δ x
  cont : ∀ x, ContinuousOn (v x) (Set.Icc (-(δ x)) (δ x))
  sum : ∀ x y θ θ' φ φ', |θ| ≤ δ x → |θ'| ≤ δ x → |φ| ≤ δ y → |φ'| ≤ δ y → θ + φ = θ' + φ' →
    inner ℂ (v x θ) (v y φ) = inner ℂ (v x θ') (v y φ')
  dense : Dense ((Submodule.span ℂ (Set.range fun x ↦ v x 0) : Submodule ℂ K) : Set K)

/-- The curve of `x`, cut to its interval. -/
def wc (v : X → ℝ → K) (δ : X → ℝ) (x : X) : ℝ → K := cutIcc (δ x) (v x)

lemma wc_of_abs_le {v : X → ℝ → K} {δ : X → ℝ} {x : X} {θ : ℝ} (h : |θ| ≤ δ x) :
    wc v δ x θ = v x θ := cutIcc_of_abs_le h

lemma SumCurves.integrable_wc {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) (x : X) :
    Integrable (wc v δ x) := integrable_cutIcc (hS.cont x)

/-! ## M2. The transfer of a shift -/

/-- **M2: THE TRANSFER OF A SHIFT.** -/
theorem inner_mol_transfer {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x y : X}
    {r r' : ℝ} {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) {s t h : ℝ}
    (hx : r + |s| + |h| ≤ δ x) (hy : r' + |t| + |h| ≤ δ y) :
    inner ℂ (mol (wc v δ x) k (s + h)) (mol (wc v δ y) l t) =
      inner ℂ (mol (wc v δ x) k s) (mol (wc v δ y) l (t + h)) := by
  rw [inner_mol_mol (hS.integrable_wc x) (hS.integrable_wc y) hk hl (s + h) t,
    inner_mol_mol (hS.integrable_wc x) (hS.integrable_wc y) hk hl s (t + h)]
  refine integral_congr_ae (Eventually.of_forall fun φ ↦ ?_)
  show (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (wc v δ x (θ + (s + h))) (wc v δ y (φ + t)) =
    (l φ : ℂ) * ∫ θ, (k θ : ℂ) * inner ℂ (wc v δ x (θ + s)) (wc v δ y (φ + (t + h)))
  by_cases hlφ : l φ = 0
  · rw [hlφ, Complex.ofReal_zero, zero_mul, zero_mul]
  · have hφ : |φ| ≤ r' := hl.supp φ hlφ
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    show (k θ : ℂ) * inner ℂ (wc v δ x (θ + (s + h))) (wc v δ y (φ + t)) =
      (k θ : ℂ) * inner ℂ (wc v δ x (θ + s)) (wc v δ y (φ + (t + h)))
    by_cases hkθ : k θ = 0
    · rw [hkθ, Complex.ofReal_zero, zero_mul, zero_mul]
    · have hθ : |θ| ≤ r := hk.supp θ hkθ
      have hs0 := abs_nonneg s
      have ht0 := abs_nonneg t
      have hh0 := abs_nonneg h
      have a1 : |θ + (s + h)| ≤ δ x := by
        have := abs_add_le θ (s + h)
        have := abs_add_le s h
        linarith
      have a2 : |θ + s| ≤ δ x := by
        have := abs_add_le θ s
        linarith
      have a3 : |φ + t| ≤ δ y := by
        have := abs_add_le φ t
        linarith
      have a4 : |φ + (t + h)| ≤ δ y := by
        have := abs_add_le φ (t + h)
        have := abs_add_le t h
        linarith
      rw [wc_of_abs_le a1, wc_of_abs_le a2, wc_of_abs_le a3, wc_of_abs_le a4,
        hS.sum x y (θ + (s + h)) (θ + s) (φ + t) (φ + (t + h)) a1 a2 a3 a4 (by ring)]

/-! ## M3. The symmetry -/

/-- **M3: THE SYMMETRY.** -/
theorem inner_mol_kD {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x y : X} {r r' : ℝ}
    {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) {s t : ℝ} (hx : r + |s| < δ x)
    (hy : r' + |t| < δ y) :
    inner ℂ (mol (wc v δ x) (kD k) s) (mol (wc v δ y) l t) =
      inner ℂ (mol (wc v δ x) k s) (mol (wc v δ y) (kD l) t) := by
  have hwx := hS.integrable_wc x
  have hwy := hS.integrable_wc y
  -- the two functions of the shift
  have hΦ : HasDerivAt (fun h : ℝ ↦ inner ℂ (mol (wc v δ x) k (s + h)) (mol (wc v δ y) l t))
      (inner ℂ (mol (wc v δ x) (kD k) s) (mol (wc v δ y) l t)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ mol (wc v δ x) k (s + h)) (mol (wc v δ x) (kD k) s) 0 := by
      have h0 : HasDerivAt (mol (wc v δ x) k) (mol (wc v δ x) (kD k) s) (s + 0) := by
        rw [add_zero]
        exact hasDerivAt_mol hwx hk s
      exact h0.comp_const_add s 0
    have h2 : HasDerivAt (fun _ : ℝ ↦ mol (wc v δ y) l t) (0 : K) 0 := hasDerivAt_const 0 _
    have h3 := HasDerivAt.inner ℂ h1 h2
    rw [inner_zero_right, zero_add] at h3
    exact h3
  have hΨ : HasDerivAt (fun h : ℝ ↦ inner ℂ (mol (wc v δ x) k s) (mol (wc v δ y) l (t + h)))
      (inner ℂ (mol (wc v δ x) k s) (mol (wc v δ y) (kD l) t)) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ ↦ mol (wc v δ x) k s) (0 : K) 0 := hasDerivAt_const 0 _
    have h2 : HasDerivAt (fun h : ℝ ↦ mol (wc v δ y) l (t + h)) (mol (wc v δ y) (kD l) t) 0 := by
      have h0 : HasDerivAt (mol (wc v δ y) l) (mol (wc v δ y) (kD l) t) (t + 0) := by
        rw [add_zero]
        exact hasDerivAt_mol hwy hl t
      exact h0.comp_const_add t 0
    have h3 := HasDerivAt.inner ℂ h1 h2
    rw [inner_zero_left, add_zero] at h3
    exact h3
  -- they agree near `0`
  have hη : 0 < min (δ x - r - |s|) (δ y - r' - |t|) := lt_min (by linarith) (by linarith)
  have hev : (fun h : ℝ ↦ inner ℂ (mol (wc v δ x) k (s + h)) (mol (wc v δ y) l t)) =ᶠ[𝓝 0]
      fun h : ℝ ↦ inner ℂ (mol (wc v δ x) k s) (mol (wc v δ y) l (t + h)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have h1 := (lt_min_iff.mp hh).1
    have h2 := (lt_min_iff.mp hh).2
    exact inner_mol_transfer hS hk hl (by linarith) (by linarith)
  exact (hΨ.congr_of_eventuallyEq hev).unique hΦ |>.symm

/-- The jet of a kernel: `n ↦ mol w (Dⁿ k) 0`. -/
def molJet (w : ℝ → K) (k : ℝ → ℝ) : ℕ → K := fun n ↦ mol w (kD^[n] k) 0

/-- **M3: THE JETS OF THE FAMILY ARE PAIRWISE SYMMETRIC.** -/
theorem jetSym_molJet {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x y : X} {r r' : ℝ}
    {k l : ℝ → ℝ} (hk : IsKer r k) (hl : IsKer r' l) (hx : r < δ x) (hy : r' < δ y) :
    JetSym (molJet (wc v δ x) k) (molJet (wc v δ y) l) := by
  intro n m
  show inner ℂ (mol (wc v δ x) (kD^[n + 1] k) 0) (mol (wc v δ y) (kD^[m] l) 0) =
    inner ℂ (mol (wc v δ x) (kD^[n] k) 0) (mol (wc v δ y) (kD^[m + 1] l) 0)
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact inner_mol_kD hS (hk.iterate n) (hl.iterate m) (by rw [abs_zero]; linarith)
    (by rw [abs_zero]; linarith)

/-! ## M5. The bound, at a centre -/

/-- The real part of the inner product is symmetric. -/
lemma re_inner_comm (x y : K) : (inner ℂ x y).re = (inner ℂ y x).re := by
  rw [← inner_conj_symm x y, Complex.conj_re]

/-- The real part of the inner product of a vector with itself is the square of its norm. -/
lemma re_inner_self (x : K) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The real part of an inner product with a real multiple on the right. -/
lemma re_inner_real_smul_right (c : K) (a : ℝ) (b : K) :
    (inner ℂ c (a • b)).re = a * (inner ℂ c b).re := by
  rw [inner_real_smul_right, Complex.re_ofReal_mul]

/-- The real part of an inner product with a real multiple on the left. -/
lemma re_inner_real_smul_left (a : ℝ) (b c : K) :
    (inner ℂ (a • b) c).re = a * (inner ℂ b c).re := by
  rw [inner_real_smul_left, Complex.re_ofReal_mul]

/-- The derivative of the real part of the inner product of two curves. -/
lemma hasDerivAt_re_inner {f g : ℝ → K} {f' g' : K} {τ : ℝ} (hf : HasDerivAt f f' τ)
    (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun σ : ℝ ↦ (inner ℂ (f σ) (g σ)).re)
      ((inner ℂ (f τ) g').re + (inner ℂ f' (g τ)).re) τ := by
  have h := HasDerivAt.inner ℂ hf hg
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ h
  rw [Complex.reCLM_apply, Complex.add_re] at h2
  exact h2

/-- **M5: THE BOUND, AT A CENTRE.**  For a kernel `k` of radius `r`, a centre `σ` and `u > 0` with
`r + |σ| + u/2 < δ x`: `‖mol w_x (Dⁿ k) σ‖ (u/2)ⁿ ≤ √M · n!`,
`M = (‖mol w_x k (σ + u/2)‖² + ‖mol w_x k (σ − u/2)‖²)/2`. -/
theorem norm_mol_iterate_le {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x : X} {r : ℝ}
    {k : ℝ → ℝ} (hk : IsKer r k) {σ u : ℝ} (hu : 0 < u) (hx : r + |σ| + u / 2 < δ x) (n : ℕ) :
    ‖mol (wc v δ x) (kD^[n] k) σ‖ * (u / 2) ^ n ≤
      Real.sqrt ((‖mol (wc v δ x) k (σ + u / 2)‖ ^ 2 + ‖mol (wc v δ x) k (σ - u / 2)‖ ^ 2) / 2) *
        (n.factorial : ℝ) := by
  have hw := hS.integrable_wc x
  set w : ℝ → K := wc v δ x with hwdef
  set a : ℕ → ℝ → K := fun m s ↦ mol w (kD^[m] k) s with hadef
  set d : ℝ := 2 * (δ x - r - |σ|) with hddef
  have hud : u < d := by
    rw [hddef]
    linarith
  -- the curves at the two moving points
  have hplus : ∀ m τ, HasDerivAt (fun τ : ℝ ↦ a m (σ + τ / 2)) ((1 / 2 : ℝ) • a (m + 1) (σ + τ / 2))
      τ := by
    intro m τ
    have h1 : HasDerivAt (fun τ : ℝ ↦ σ + τ / 2) (1 / 2 : ℝ) τ := by
      have h0 := ((hasDerivAt_id τ).div_const 2).const_add σ
      simpa using h0
    exact HasDerivAt.scomp (h := fun τ : ℝ ↦ σ + τ / 2) τ
      (hasDerivAt_mol_iterate hw hk m (σ + τ / 2)) h1
  have hminus : ∀ m τ, HasDerivAt (fun τ : ℝ ↦ a m (σ - τ / 2))
      ((-(1 / 2) : ℝ) • a (m + 1) (σ - τ / 2)) τ := by
    intro m τ
    have h1 : HasDerivAt (fun τ : ℝ ↦ σ - τ / 2) (-(1 / 2) : ℝ) τ := by
      have h0 := ((hasDerivAt_id τ).div_const 2).const_sub σ
      simpa using h0
    exact HasDerivAt.scomp (h := fun τ : ℝ ↦ σ - τ / 2) τ
      (hasDerivAt_mol_iterate hw hk m (σ - τ / 2)) h1
  -- the symmetry at one shift
  have hsym : ∀ m s, r + |s| < δ x →
      (inner ℂ (a m s) (a (m + 2) s)).re = (inner ℂ (a (m + 1) s) (a (m + 1) s)).re := by
    intro m s hs
    have h1 := inner_mol_kD hS (hk.iterate m) (hk.iterate (m + 1)) hs hs
    have e1 : kD (kD^[m] k) = kD^[m + 1] k := (Function.iterate_succ_apply' kD m k).symm
    have e2 : kD (kD^[m + 1] k) = kD^[m + 2] k := (Function.iterate_succ_apply' kD (m + 1) k).symm
    rw [e1, e2] at h1
    exact (congrArg Complex.re h1).symm
  have hrange : ∀ τ, |τ| < d → r + |σ + τ / 2| < δ x ∧ r + |σ - τ / 2| < δ x := by
    intro τ hτ
    rw [hddef] at hτ
    have h1 := abs_add_le σ (τ / 2)
    have h2 : |σ - τ / 2| ≤ |σ| + |τ / 2| := by
      have h0 := abs_add_le σ (-(τ / 2))
      rw [abs_neg, ← sub_eq_add_neg] at h0
      exact h0
    have h3 : |τ / 2| = |τ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> linarith
  -- the two sequences of real functions
  set E : ℕ → ℝ → ℝ := fun m τ ↦ (inner ℂ (a m (σ + τ / 2)) (a m (σ + τ / 2))).re +
    (inner ℂ (a m (σ - τ / 2)) (a m (σ - τ / 2))).re with hEdef
  set O : ℕ → ℝ → ℝ := fun m τ ↦ (inner ℂ (a m (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re -
    (inner ℂ (a m (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re with hOdef
  have hE : ∀ m τ, |τ| < d → HasDerivAt (E m) (O m τ) τ := by
    intro m τ _
    have h1 := hasDerivAt_re_inner (hplus m τ) (hplus m τ)
    have h2 := hasDerivAt_re_inner (hminus m τ) (hminus m τ)
    have h3 := h1.add h2
    have e : (inner ℂ (a m (σ + τ / 2)) ((1 / 2 : ℝ) • a (m + 1) (σ + τ / 2))).re +
        (inner ℂ ((1 / 2 : ℝ) • a (m + 1) (σ + τ / 2)) (a m (σ + τ / 2))).re +
        ((inner ℂ (a m (σ - τ / 2)) ((-(1 / 2) : ℝ) • a (m + 1) (σ - τ / 2))).re +
        (inner ℂ ((-(1 / 2) : ℝ) • a (m + 1) (σ - τ / 2)) (a m (σ - τ / 2))).re) = O m τ := by
      show _ = (inner ℂ (a m (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re -
        (inner ℂ (a m (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re
      have s1 : (inner ℂ (a (m + 1) (σ + τ / 2)) (a m (σ + τ / 2))).re =
          (inner ℂ (a m (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re := re_inner_comm _ _
      have s2 : (inner ℂ (a (m + 1) (σ - τ / 2)) (a m (σ - τ / 2))).re =
          (inner ℂ (a m (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re := re_inner_comm _ _
      rw [re_inner_real_smul_right, re_inner_real_smul_left, re_inner_real_smul_right,
        re_inner_real_smul_left, s1, s2]
      ring
    exact h3.congr_deriv e
  have hO : ∀ m τ, |τ| < d → HasDerivAt (O m) (E (m + 1) τ) τ := by
    intro m τ hτ
    obtain ⟨hr1, hr2⟩ := hrange τ hτ
    have h1 := hasDerivAt_re_inner (hplus m τ) (hplus (m + 1) τ)
    have h2 := hasDerivAt_re_inner (hminus m τ) (hminus (m + 1) τ)
    have h3 := h1.sub h2
    have e : (inner ℂ (a m (σ + τ / 2)) ((1 / 2 : ℝ) • a (m + 1 + 1) (σ + τ / 2))).re +
        (inner ℂ ((1 / 2 : ℝ) • a (m + 1) (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re -
        ((inner ℂ (a m (σ - τ / 2)) ((-(1 / 2) : ℝ) • a (m + 1 + 1) (σ - τ / 2))).re +
        (inner ℂ ((-(1 / 2) : ℝ) • a (m + 1) (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re) =
        E (m + 1) τ := by
      show _ = (inner ℂ (a (m + 1) (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re +
        (inner ℂ (a (m + 1) (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re
      have q1 : (inner ℂ (a m (σ + τ / 2)) (a (m + 1 + 1) (σ + τ / 2))).re =
          (inner ℂ (a (m + 1) (σ + τ / 2)) (a (m + 1) (σ + τ / 2))).re := hsym m (σ + τ / 2) hr1
      have q2 : (inner ℂ (a m (σ - τ / 2)) (a (m + 1 + 1) (σ - τ / 2))).re =
          (inner ℂ (a (m + 1) (σ - τ / 2)) (a (m + 1) (σ - τ / 2))).re := hsym m (σ - τ / 2) hr2
      rw [re_inner_real_smul_right, re_inner_real_smul_left, re_inner_real_smul_right,
        re_inner_real_smul_left, q1, q2]
      ring
    exact h3.congr_deriv e
  have hpos : ∀ m τ, |τ| < d → 0 ≤ E m τ := by
    intro m τ _
    show 0 ≤ (inner ℂ (a m (σ + τ / 2)) (a m (σ + τ / 2))).re +
      (inner ℂ (a m (σ - τ / 2)) (a m (σ - τ / 2))).re
    have h1 : 0 ≤ (inner ℂ (a m (σ + τ / 2)) (a m (σ + τ / 2))).re := by
      rw [re_inner_self]
      positivity
    have h2 : 0 ≤ (inner ℂ (a m (σ - τ / 2)) (a m (σ - τ / 2))).re := by
      rw [re_inner_self]
      positivity
    linarith
  have hO0 : ∀ m, O m 0 = 0 := by
    intro m
    show (inner ℂ (a m (σ + 0 / 2)) (a (m + 1) (σ + 0 / 2))).re -
      (inner ℂ (a m (σ - 0 / 2)) (a (m + 1) (σ - 0 / 2))).re = 0
    rw [zero_div, add_zero, sub_zero, sub_self]
  -- the bound
  have hb := evenDeriv_bound hE hO hpos hO0 n 0 u hu.le hud
  rw [zero_add] at hb
  -- read the two ends
  have hnsq : ∀ z : K, (inner ℂ z z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hE0 : E n 0 = 2 * ‖a n σ‖ ^ 2 := by
    show (inner ℂ (a n (σ + 0 / 2)) (a n (σ + 0 / 2))).re +
      (inner ℂ (a n (σ - 0 / 2)) (a n (σ - 0 / 2))).re = 2 * ‖a n σ‖ ^ 2
    rw [zero_div, add_zero, sub_zero, hnsq]
    ring
  have hEu : E 0 u = ‖mol w k (σ + u / 2)‖ ^ 2 + ‖mol w k (σ - u / 2)‖ ^ 2 := by
    show (inner ℂ (mol w k (σ + u / 2)) (mol w k (σ + u / 2))).re +
      (inner ℂ (mol w k (σ - u / 2)) (mol w k (σ - u / 2))).re =
      ‖mol w k (σ + u / 2)‖ ^ 2 + ‖mol w k (σ - u / 2)‖ ^ 2
    rw [hnsq (mol w k (σ + u / 2)), hnsq (mol w k (σ - u / 2))]
  rw [hE0, hEu] at hb
  -- from the squares to the norms
  set M : ℝ := (‖mol w k (σ + u / 2)‖ ^ 2 + ‖mol w k (σ - u / 2)‖ ^ 2) / 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hf2 : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast (2 * n).factorial_pos
  have hfn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have h1 : ‖a n σ‖ ^ 2 * u ^ (2 * n) ≤ M * ((2 * n).factorial : ℝ) := by
    have h2 : 2 * ‖a n σ‖ ^ 2 * u ^ (2 * n) ≤ 2 * M * ((2 * n).factorial : ℝ) := by
      have h3 := (div_le_iff₀ hf2).mp hb
      have e : 2 * M = ‖mol w k (σ + u / 2)‖ ^ 2 + ‖mol w k (σ - u / 2)‖ ^ 2 := by
        rw [hMdef]
        ring
      rw [e]
      exact h3
    linarith
  have hfac : ((2 * n).factorial : ℝ) ≤ 2 ^ (2 * n) * (n.factorial : ℝ) ^ 2 := by
    have h2 := factorial_add_le n n
    have e : n + n = 2 * n := by ring
    rw [e] at h2
    calc ((2 * n).factorial : ℝ) ≤ 2 ^ (2 * n) * (n.factorial : ℝ) * (n.factorial : ℝ) := h2
      _ = 2 ^ (2 * n) * (n.factorial : ℝ) ^ 2 := by ring
  have h4 : (‖a n σ‖ * (u / 2) ^ n) ^ 2 ≤ (Real.sqrt M * (n.factorial : ℝ)) ^ 2 := by
    have e1 : (‖a n σ‖ * (u / 2) ^ n) ^ 2 = ‖a n σ‖ ^ 2 * u ^ (2 * n) / 2 ^ (2 * n) := by
      rw [mul_pow, ← pow_mul, div_pow, mul_comm n 2]
      ring
    have e2 : (Real.sqrt M * (n.factorial : ℝ)) ^ 2 = M * (n.factorial : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hM0]
    rw [e1, e2, div_le_iff₀ (by positivity)]
    calc ‖a n σ‖ ^ 2 * u ^ (2 * n) ≤ M * ((2 * n).factorial : ℝ) := h1
      _ ≤ M * (2 ^ (2 * n) * (n.factorial : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hfac hM0
      _ = M * (n.factorial : ℝ) ^ 2 * 2 ^ (2 * n) := by ring
  have h5 : 0 ≤ Real.sqrt M * (n.factorial : ℝ) := by positivity
  exact (abs_le_of_sq_le_sq' h4 h5).2

/-! ## M7. The family and the group -/

/-- **THE FAMILY**: the jets of the kernels of radius below the radius of a curve. -/
def molFamily (v : X → ℝ → K) (δ : X → ℝ) : Set (ℕ → K) :=
  {y | ∃ (x : X) (r : ℝ) (k : ℝ → ℝ), r < δ x ∧ IsKer r k ∧ y = molJet (wc v δ x) k}

/-- **M7: THE FAMILY IS A FAMILY OF JETS** in the sense of section 48. -/
theorem molFamily_jetFamily {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) :
    JetFamily (molFamily v δ) where
  shift := by
    rintro _ ⟨x, r, k, hr, hk, rfl⟩
    refine ⟨x, r, kD k, hr, hk.kD_ker, ?_⟩
    funext n
    show mol (wc v δ x) (kD^[n + 1] k) 0 = mol (wc v δ x) (kD^[n] (kD k)) 0
    rw [Function.iterate_succ_apply]
  sym := by
    rintro _ ⟨x, r, k, hr, hk, rfl⟩ _ ⟨y, r', l, hr', hl, rfl⟩
    exact jetSym_molJet hS hk hl hr hr'
  bd := by
    rintro _ ⟨x, r, k, hr, hk, rfl⟩
    have hu : 0 < δ x - r := by linarith
    have hx : r + |(0 : ℝ)| + (δ x - r) / 2 < δ x := by
      rw [abs_zero]
      linarith
    exact ⟨_, (δ x - r) / 2, by linarith, fun n ↦ norm_mol_iterate_le hS hk hu hx n⟩
  dense := by
    set S : Submodule ℂ K :=
      Submodule.span ℂ (Set.range fun y : molFamily v δ ↦ (y : ℕ → K) 0) with hSdef
    have hgen : ∀ x, v x 0 ∈ closure (S : Set K) := by
      intro x
      have hw := hS.integrable_wc x
      have hc : ContinuousAt (wc v δ x) 0 := continuousAt_cutIcc_zero (hS.pos x) (hS.cont x)
      have hw0 : wc v δ x 0 = v x 0 := wc_of_abs_le (by
        rw [abs_zero]
        exact (hS.pos x).le)
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨r, k, hr0, hr, hk, hle⟩ := exists_ker_approx hw hc (hS.pos x) (half_pos hε)
      refine ⟨mol (wc v δ x) k 0, ?_, ?_⟩
      · exact Submodule.subset_span ⟨⟨molJet (wc v δ x) k, x, r, k, hr, hk, rfl⟩, rfl⟩
      · rw [dist_comm, dist_eq_norm, ← hw0]
        linarith
    have hle : ((Submodule.span ℂ (Set.range fun x ↦ v x 0) : Submodule ℂ K) : Set K) ⊆
        ((S.topologicalClosure : Submodule ℂ K) : Set K) := by
      refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨x, rfl⟩
      show v x 0 ∈ ((S.topologicalClosure : Submodule ℂ K) : Set K)
      rw [Submodule.topologicalClosure_coe]
      exact hgen x
    have hd : Dense ((S.topologicalClosure : Submodule ℂ K) : Set K) := hS.dense.mono hle
    have h1 := hd.closure_eq
    rw [Submodule.topologicalClosure_coe, closure_closure] at h1
    exact dense_iff_closure_eq.mpr h1

/-! ## M8. The mollified curve is the series of its jet on the real axis -/

/-- **M8: THE CURVE IS THE SERIES ON THE REAL AXIS.**  For the jet of `(x, k)`, `u > 0` and a real
`s` with `2|s| < u` and `r + |s| + u/2 < δ x`: `Σₙ (sⁿ/n!) • y(n) = mol w_x k s`. -/
theorem jetF_molJet {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x : X} {r : ℝ}
    {k : ℝ → ℝ} (hk : IsKer r k) {u s : ℝ} (hu : 0 < u) (hsu : 2 * |s| < u)
    (hx : r + |s| + u / 2 < δ x) :
    jetF (molJet (wc v δ x) k) (s : ℂ) = mol (wc v δ x) k s := by
  have hw := hS.integrable_wc x
  obtain ⟨B, hB0, hB⟩ := hk.bounded
  set w : ℝ → K := wc v δ x with hwdef
  set C : ℝ := B * ∫ θ, ‖w θ‖ with hCdef
  have hC0 : 0 ≤ C := mul_nonneg hB0 (integral_nonneg fun θ ↦ norm_nonneg _)
  set d : ℝ := δ x - r - u / 2 with hddef
  have hs0 := abs_nonneg s
  have hA : ∀ n σ, |σ| < d →
      HasDerivAt (fun τ : ℝ ↦ mol w (kD^[n] k) τ) (mol w (kD^[n + 1] k) σ) σ :=
    fun n σ _ ↦ hasDerivAt_mol_iterate hw hk n σ
  have hbd : ∀ n σ, |σ| < d → ‖mol w (kD^[n] k) σ‖ * (u / 2) ^ n ≤ C * (n.factorial : ℝ) := by
    intro n σ hσ
    rw [hddef] at hσ
    have key : ∀ h : ℝ, |σ| < δ x - r - h → r + |σ| + h < δ x := fun h hh ↦ by linarith only [hh]
    have h1 := norm_mol_iterate_le hS hk (σ := σ) hu (key _ hσ) n
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hm1 := norm_mol_le hw hk hB (σ + u / 2)
    have hm2 := norm_mol_le hw hk hB (σ - u / 2)
    have q1 : ‖mol w k (σ + u / 2)‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm1 2
    have q2 : ‖mol w k (σ - u / 2)‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm2 2
    rw [Real.sqrt_le_left hC0, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [q1, q2]
  have hu2 : (0 : ℝ) < u / 2 := half_pos hu
  have key2 : ∀ h : ℝ, r + |s| + h < δ x → |s| < δ x - r - h := fun h hh ↦ by linarith only [hh]
  have hsd : |s| < d := by
    rw [hddef]
    exact key2 _ hx
  have hsρ : |s| < u / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [hsu]
  have hsum := derivSeq_hasSum (A := fun n τ ↦ mol w (kD^[n] k) τ) hA hu2 hbd hsd hsρ
  have e : (fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • mol w (kD^[m] k) 0) =
      fun m ↦ jcoef (s : ℂ) m • molJet w k m := by
    funext m
    show (s ^ m / (m.factorial : ℝ)) • mol w (kD^[m] k) 0 =
      jcoef (s : ℂ) m • mol w (kD^[m] k) 0
    have ec : ((s ^ m / (m.factorial : ℝ) : ℝ) : ℂ) = jcoef (s : ℂ) m := by
      simp [jcoef]
    rw [← ec, Complex.coe_smul]
  rw [e] at hsum
  exact hsum.tsum_eq

/-- **M8, THE IMAGINARY AXIS** (the second sentence of the row; written after the first build of
this file, 2026-11-16 21:5x EST).  For the jet `y` of `(x, k)`, a bound `JetBd y C ρ` and
`8|t| ≤ ρ`: the group of the family at the time `t` carries `y 0 = mol w_x k 0` to
`Σₙ ((it)ⁿ/n!) • y(n)`.  With `jetF_molJet`: the one function `z ↦ Σₙ (zⁿ/n!) • y(n)` is the
mollified curve on the real axis and the orbit of the group on the imaginary axis. -/
theorem jetGroup_molJet {v : X → ℝ → K} {δ : X → ℝ} (hS : SumCurves v δ) {x : X} {r : ℝ}
    {k : ℝ → ℝ} (hk : IsKer r k) (hr : r < δ x) {C ρ : ℝ} (hρ : 0 < ρ)
    (hC : JetBd (molJet (wc v δ x) k) C ρ) {t : ℝ} (ht : 8 * |t| ≤ ρ) :
    jetGroup (molFamily_jetFamily hS) t (mol (wc v δ x) k 0) =
      jetF (molJet (wc v δ x) k) (Complex.I * (t : ℂ)) := by
  have hy : molJet (wc v δ x) k ∈ molFamily v δ := ⟨x, r, k, hr, hk, rfl⟩
  have h := jetGroup_series (molFamily_jetFamily hS) hy hρ hC ht
  exact h

end

end Aperanton.SymmetricJet

#print axioms Aperanton.SymmetricJet.inner_mol_mol
#print axioms Aperanton.SymmetricJet.inner_mol_transfer
#print axioms Aperanton.SymmetricJet.inner_mol_kD
#print axioms Aperanton.SymmetricJet.jetSym_molJet
#print axioms Aperanton.SymmetricJet.norm_mol_iterate_le
#print axioms Aperanton.SymmetricJet.molFamily_jetFamily
#print axioms Aperanton.SymmetricJet.jetF_molJet
#print axioms Aperanton.SymmetricJet.jetGroup_molJet
