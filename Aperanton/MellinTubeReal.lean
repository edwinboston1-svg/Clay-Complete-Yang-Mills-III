/-
  Aperanton/MellinTubeReal.lean -- THE TUBE AT THE REAL POINTS: AT REAL TRANSLATIONS THE TUBE
  FUNCTION IS THE VECTOR OF THE WORD WITH THE TRANSLATED LETTERS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), row T9 of 51.3, its second
  clause.  It is the eighth step of the node T of the wall W0.  No datum, no family of a field
  theory and no lattice in this file.

  THE PROOF.  With the Gaussian regulator `regR s q = exp(-Σ q²/(4 s²))` in the momenta:
   A  the regulated integral over the momenta tends to the integral as `s → ∞` (dominated
      convergence; the domination is T8's decay);
   B  for each `s > 0` the regulated integral is, by Fubini and the Gaussian integral in each
      momentum, `∫ (s^(rd) φ(s (y₀ - y))) • (e(y) • word(y)) dy`, with `φ` the Gaussian of
      integral one and `e(y) = exp(-Σ (y - y₀)²/4)`;
   C  that is an approximate identity: it tends to `e(y₀) • word(y₀) = word(y₀)`.

  What is proved.
   T9-b `TubeHyp.cwTube_ofReal`: under (O1) to (O5), for `Re ζ_j > 0` and real `y₀`,
        `cwTube r a ζ y₀ = cw r (trl τ r a y₀) ζ`.
   T9-d `TubeHyp.cwTube_ofReal_ofReal`: at real gaps and real translations it is the vector of
        the word with the translated letters.
   Its parts: `integral_gauss_mul_gwc1` (the Gaussian integral of the regulated window in one
        momentum), `TubeHyp.integral_regR_smul_cwq` (B), `tendsto_norm_pow_mul_phiG` (the decay
        the approximate identity asks).

  Classical in its parts.  `W = 0`; the claim is the build.  NOT proved here: T10, any statement
  about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinTube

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
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## Products over the gaps and the coordinates -/

/-- The integral of a product, over the gaps and the coordinates, of functions of one variable. -/
lemma integral_prod_prod {𝕜 : Type*} [RCLike 𝕜] {d r : ℕ} (f : Fin r → Fin d → ℝ → 𝕜) :
    ∫ q : Fin r → Fin d → ℝ, ∏ j, ∏ k, f j k (q j k) = ∏ j, ∏ k, ∫ t : ℝ, f j k t := by
  have h1 := integral_fintype_prod_eq_prod (𝕜 := 𝕜) (E := fun _ : Fin r ↦ (Fin d → ℝ))
    (fun (j : Fin r) (x : Fin d → ℝ) ↦ ∏ k, f j k (x k)) (μ := fun _ ↦ volume)
  refine h1.trans ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_fintype_prod_eq_prod (𝕜 := 𝕜) (E := fun _ : Fin d ↦ ℝ)
    (fun (k : Fin d) (t : ℝ) ↦ f j k t) (μ := fun _ ↦ volume)

lemma prod_prod_const {d r : ℕ} (x : ℝ) : ∏ _j : Fin r, ∏ _k : Fin d, x = x ^ (r * d) := by
  rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, ← pow_mul, mul_comm]

lemma finrank_gaps (r d : ℕ) : Module.finrank ℝ (Fin r → Fin d → ℝ) = r * d := by
  rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_fin_fun, smul_eq_mul]

/-! ## The Gaussian of integral one -/

/-- The Gaussian of integral one on the translations. -/
def phiG {d r : ℕ} (x : Fin r → Fin d → ℝ) : ℝ :=
  ∏ j, ∏ k, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x j k) ^ 2))

lemma phiG_nonneg {d r : ℕ} (x : Fin r → Fin d → ℝ) : 0 ≤ phiG x :=
  Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

lemma integral_phiG {d r : ℕ} : ∫ x : Fin r → Fin d → ℝ, phiG x = 1 := by
  have h2 : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    have h3 := integral_gaussian 1
    rw [div_one] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    show Real.exp (-t ^ 2) = Real.exp (-1 * t ^ 2)
    congr 1
    ring
  have h1 : ∫ t : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) = 1 := by
    rw [integral_const_mul, h2]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne'
  unfold phiG
  refine (integral_prod_prod (𝕜 := ℝ) (fun (_ : Fin r) (_ : Fin d) (t : ℝ) ↦
    (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2))).trans ?_
  exact Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ h1

/-- The decay the approximate identity asks of the Gaussian. -/
lemma tendsto_norm_pow_mul_phiG {d r : ℕ} (n : ℕ) :
    Tendsto (fun x : Fin r → Fin d → ℝ ↦ ‖x‖ ^ n * phiG x)
      (Bornology.cobounded (Fin r → Fin d → ℝ)) (𝓝 0) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((Real.sqrt Real.pi)⁻¹) ^ (r * d) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hφ : ∀ x : Fin r → Fin d → ℝ, phiG x ≤ A * Real.exp (-‖x‖ ^ 2) := by
    intro x
    have h2 : ∀ j : Fin r, ∏ k : Fin d, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(x j k) ^ 2)) =
        ((Real.sqrt Real.pi)⁻¹) ^ d * Real.exp (-(∑ k, (x j k) ^ 2)) := by
      intro j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.sum_neg_distrib]
    have h1 : phiG x = A * Real.exp (-(∑ j, ∑ k, (x j k) ^ 2)) := by
      unfold phiG
      rw [Finset.prod_congr rfl fun j _ ↦ h2 j, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib, ← pow_mul, hA,
        mul_comm d r]
    rw [h1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hA0
    have hS : 0 ≤ ∑ j, ∑ k, (x j k) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have h3 : ‖x‖ ≤ Real.sqrt (∑ j, ∑ k, (x j k) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      calc (x j k) ^ 2 ≤ ∑ k', (x j k') ^ 2 :=
            Finset.single_le_sum (f := fun k' ↦ (x j k') ^ 2) (fun i _ ↦ sq_nonneg _)
              (Finset.mem_univ k)
        _ ≤ ∑ j', ∑ k', (x j' k') ^ 2 :=
            Finset.single_le_sum (f := fun j' ↦ ∑ k', (x j' k') ^ 2)
              (fun i _ ↦ Finset.sum_nonneg fun k' _ ↦ sq_nonneg _) (Finset.mem_univ j)
    calc ‖x‖ ^ 2 ≤ (Real.sqrt (∑ j, ∑ k, (x j k) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = ∑ j, ∑ k, (x j k) ^ 2 := Real.sq_sqrt hS
  have h0 : Tendsto (fun t : ℝ ↦ A * (t ^ n * Real.exp (-t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul A
    rwa [mul_zero] at h
  have hup : Tendsto (fun x : Fin r → Fin d → ℝ ↦ A * (‖x‖ ^ n * Real.exp (-‖x‖)))
      (Bornology.cobounded (Fin r → Fin d → ℝ)) (𝓝 0) :=
    h0.comp tendsto_norm_cobounded_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (phiG_nonneg x)) ?_
  filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with x hx
  have h4 : Real.exp (-‖x‖ ^ 2) ≤ Real.exp (-‖x‖) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    nlinarith [norm_nonneg x]
  calc ‖x‖ ^ n * phiG x ≤ ‖x‖ ^ n * (A * Real.exp (-‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hφ x) (pow_nonneg (norm_nonneg _) _)
    _ ≤ ‖x‖ ^ n * (A * Real.exp (-‖x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hA0)
          (pow_nonneg (norm_nonneg _) _)
    _ = A * (‖x‖ ^ n * Real.exp (-‖x‖)) := by ring

/-! ## The regulator in the momenta -/

/-- The Gaussian regulator in the momenta. -/
def regR {d r : ℕ} (s : ℝ) (q : Fin r → Fin d → ℝ) : ℝ :=
  ∏ j, ∏ k, Real.exp (-((q j k) ^ 2 / (4 * s ^ 2)))

lemma regR_nonneg {d r : ℕ} (s : ℝ) (q : Fin r → Fin d → ℝ) : 0 ≤ regR s q :=
  Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le

lemma regR_le_one {d r : ℕ} (s : ℝ) (q : Fin r → Fin d → ℝ) : regR s q ≤ 1 := by
  have h1 : ∀ j : Fin r, ∏ k : Fin d, Real.exp (-((q j k) ^ 2 / (4 * s ^ 2))) ≤ 1 := by
    intro j
    refine (Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) (g := fun _ ↦ (1 : ℝ))
      fun k _ ↦ ?_).trans (le_of_eq Finset.prod_const_one)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  show ∏ j, ∏ k, Real.exp (-((q j k) ^ 2 / (4 * s ^ 2))) ≤ 1
  exact (Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le)
    (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ h1 j).trans (le_of_eq Finset.prod_const_one)

lemma continuous_regR {d r : ℕ} (s : ℝ) :
    Continuous (fun q : Fin r → Fin d → ℝ ↦ regR s q) := by
  unfold regR
  fun_prop

lemma integrable_regR {d r : ℕ} {s : ℝ} (hs : 0 < s) :
    Integrable (fun q : Fin r → Fin d → ℝ ↦ regR s q) := by
  unfold regR
  refine integrable_prod_prod (f := fun _ _ t ↦ Real.exp (-(t ^ 2 / (4 * s ^ 2)))) fun j k ↦ ?_
  have h := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (4 * s ^ 2))
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  show Real.exp (-(1 / (4 * s ^ 2)) * t ^ 2) = Real.exp (-(t ^ 2 / (4 * s ^ 2)))
  congr 1
  ring

lemma tendsto_regR {d r : ℕ} (q : Fin r → Fin d → ℝ) :
    Tendsto (fun s : ℝ ↦ regR s q) atTop (𝓝 1) := by
  have h1 : ∀ (j : Fin r) (k : Fin d),
      Tendsto (fun s : ℝ ↦ Real.exp (-((q j k) ^ 2 / (4 * s ^ 2)))) atTop (𝓝 1) := by
    intro j k
    have h2 : Tendsto (fun s : ℝ ↦ 4 * s ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    have h3 : Tendsto (fun s : ℝ ↦ (q j k) ^ 2 / (4 * s ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h2
    have h4 := (Real.continuous_exp.tendsto _).comp h3.neg
    rw [neg_zero, Real.exp_zero] at h4
    exact h4
  have h5 : Tendsto (fun s : ℝ ↦ ∏ j, ∏ k, Real.exp (-((q j k) ^ 2 / (4 * s ^ 2)))) atTop
      (𝓝 (∏ _j : Fin r, ∏ _k : Fin d, (1 : ℝ))) :=
    tendsto_finsetProd _ fun j _ ↦ tendsto_finsetProd _ fun k _ ↦ h1 j k
  unfold regR
  simpa using h5

lemma ofReal_regR {d r : ℕ} (s : ℝ) (q : Fin r → Fin d → ℝ) :
    ((regR s q : ℝ) : ℂ) =
      ∏ j, ∏ k, ((Real.exp (-((q j k) ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) := by
  unfold regR
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ Complex.ofReal_prod _ _

/-! ## The window at a real point -/

lemma norm_gwc1_ofReal (q y₀ y : ℝ) :
    ‖gwc1 q (y₀ : ℂ) y‖ = (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((y - y₀) ^ 2 / 4)) := by
  rw [gwc1_eq_gw1, norm_gw1, Complex.ofReal_re, Complex.ofReal_im]
  congr 2
  ring

/-- The size of the product of the windows at a real point: a Gaussian in the translations. -/
def gauR {d r : ℕ} (y₀ y : Fin r → Fin d → ℝ) : ℝ :=
  ∏ j, ∏ k, ((Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((y j k - y₀ j k) ^ 2 / 4)))

lemma gauR_nonneg {d r : ℕ} (y₀ y : Fin r → Fin d → ℝ) : 0 ≤ gauR y₀ y :=
  Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

lemma norm_gwc_prod_ofReal {d r : ℕ} (q y₀ y : Fin r → Fin d → ℝ) :
    ‖∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j)‖ = gauR y₀ y := by
  rw [norm_prod]
  unfold gauR
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  unfold gwc
  rw [norm_prod]
  exact Finset.prod_congr rfl fun k _ ↦ norm_gwc1_ofReal _ _ _

lemma integrable_gauR {d r : ℕ} (y₀ : Fin r → Fin d → ℝ) :
    Integrable (fun y : Fin r → Fin d → ℝ ↦ gauR y₀ y) := by
  unfold gauR
  refine integrable_prod_prod (f := fun j k t ↦
    (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((t - y₀ j k) ^ 2 / 4))) fun j k ↦ ?_
  have h := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right
    (y₀ j k)).const_mul (Real.sqrt (4 * Real.pi))⁻¹
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  show (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-(1 / 4) * (t - y₀ j k) ^ 2) =
    (Real.sqrt (4 * Real.pi))⁻¹ * Real.exp (-((t - y₀ j k) ^ 2 / 4))
  congr 2
  ring

/-- The Gaussian that the windows leave at the real point. -/
def eR {d r : ℕ} (y₀ y : Fin r → Fin d → ℝ) : ℝ :=
  ∏ j, ∏ k, Real.exp (-((y j k - y₀ j k) ^ 2 / 4))

lemma eR_nonneg {d r : ℕ} (y₀ y : Fin r → Fin d → ℝ) : 0 ≤ eR y₀ y :=
  Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le

lemma eR_self {d r : ℕ} (y₀ : Fin r → Fin d → ℝ) : eR y₀ y₀ = 1 := by
  unfold eR
  refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ ?_
  rw [sub_self, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]

lemma continuous_eR {d r : ℕ} (y₀ : Fin r → Fin d → ℝ) :
    Continuous (fun y : Fin r → Fin d → ℝ ↦ eR y₀ y) := by
  unfold eR
  fun_prop

lemma integrable_eR {d r : ℕ} (y₀ : Fin r → Fin d → ℝ) :
    Integrable (fun y : Fin r → Fin d → ℝ ↦ eR y₀ y) := by
  unfold eR
  refine integrable_prod_prod (f := fun j k t ↦ Real.exp (-((t - y₀ j k) ^ 2 / 4)))
    fun j k ↦ ?_
  have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right (y₀ j k)
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  show Real.exp (-(1 / 4) * (t - y₀ j k) ^ 2) = Real.exp (-((t - y₀ j k) ^ 2 / 4))
  congr 1
  ring

/-! ## The Gaussian integral of the regulated window, in one momentum and in all -/

/-- **The Gaussian integral of the regulated window in one momentum.** -/
lemma integral_gauss_mul_gwc1 {s : ℝ} (hs : 0 < s) (y₀ y : ℝ) :
    ∫ t : ℝ, ((Real.exp (-(t ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) * gwc1 t (y₀ : ℂ) y =
      ((s * Real.exp (-(s ^ 2 * (y₀ - y) ^ 2)) * Real.exp (-((y - y₀) ^ 2 / 4)) : ℝ) : ℂ) := by
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = -(((1 / (4 * s ^ 2) : ℝ)) : ℂ) := ⟨_, rfl⟩
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hbre : b.re < 0 := by
    rw [hb, Complex.neg_re, Complex.ofReal_re]
    have h : (0 : ℝ) < 1 / (4 * s ^ 2) := by positivity
    linarith
  have hpt : ∀ t : ℝ, ((Real.exp (-(t ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) * gwc1 t (y₀ : ℂ) y =
      (((Real.sqrt (4 * Real.pi))⁻¹ : ℝ) : ℂ) *
        Complex.exp (b * (t : ℂ) ^ 2 + (-(Complex.I * ((y : ℂ) - (y₀ : ℂ)))) * (t : ℂ) +
          (-((y : ℂ) - (y₀ : ℂ)) ^ 2 / 4)) := by
    intro t
    unfold gwc1
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [hb]
    push_cast
    ring
  have hpow : ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) = ((Real.sqrt (4 * Real.pi) * s : ℝ) : ℂ) := by
    have h1 : ((Real.pi : ℂ) / -b) = ((4 * Real.pi * s ^ 2 : ℝ) : ℂ) := by
      rw [hb, neg_neg]
      push_cast
      rw [div_div_eq_mul_div, div_one]
      ring
    have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hpos : (0 : ℝ) ≤ 4 * Real.pi * s ^ 2 := by positivity
    have h3 : Real.sqrt (4 * Real.pi * s ^ 2) = Real.sqrt (4 * Real.pi) * s := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi), Real.sqrt_sq hs.le]
    rw [h1, h2, ← Complex.ofReal_cpow hpos, ← h3, Real.sqrt_eq_rpow]
  have hexp : (-((y : ℂ) - (y₀ : ℂ)) ^ 2 / 4) -
      (-(Complex.I * ((y : ℂ) - (y₀ : ℂ)))) ^ 2 / (4 * b) =
      ((-(s ^ 2 * (y₀ - y) ^ 2) + -((y - y₀) ^ 2 / 4) : ℝ) : ℂ) := by
    have h4 : (-(Complex.I * ((y : ℂ) - (y₀ : ℂ)))) ^ 2 = -(((y : ℂ) - (y₀ : ℂ)) ^ 2) := by
      rw [neg_sq, mul_pow, Complex.I_sq]
      ring
    rw [h4, hb]
    push_cast
    field_simp
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    integral_cexp_quadratic hbre, hpow, hexp, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel_left₀ sqrt_four_pi_pos.ne', ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Real.exp_add, ← mul_assoc]

/-- The peak: the Gaussian integral over the momenta of the regulated windows. -/
def peakR {d r : ℕ} (s : ℝ) (y₀ y : Fin r → Fin d → ℝ) : ℝ :=
  ∏ j, ∏ k, (s * Real.exp (-(s ^ 2 * (y₀ j k - y j k) ^ 2)) *
    Real.exp (-((y j k - y₀ j k) ^ 2 / 4)))

/-- **The Gaussian integral over the momenta of the regulated windows.** -/
lemma integral_regR_mul_gwc {d r : ℕ} {s : ℝ} (hs : 0 < s) (y₀ y : Fin r → Fin d → ℝ) :
    ∫ q : Fin r → Fin d → ℝ,
        ((regR s q : ℝ) : ℂ) * ∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j) =
      ((peakR s y₀ y : ℝ) : ℂ) := by
  have hpt : ∀ q : Fin r → Fin d → ℝ,
      ((regR s q : ℝ) : ℂ) * ∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j) =
        ∏ j, ∏ k, (((Real.exp (-((q j k) ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) *
          gwc1 (q j k) ((y₀ j k : ℝ) : ℂ) (y j k)) := by
    intro q
    rw [ofReal_regR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    unfold gwc
    rw [← Finset.prod_mul_distrib]
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  refine (integral_prod_prod (𝕜 := ℂ) (fun (j : Fin r) (k : Fin d) (t : ℝ) ↦
    ((Real.exp (-(t ^ 2 / (4 * s ^ 2))) : ℝ) : ℂ) * gwc1 t ((y₀ j k : ℝ) : ℂ) (y j k))).trans ?_
  unfold peakR
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ ↦ integral_gauss_mul_gwc1 hs (y₀ j k) (y j k)

/-- The constant of the tube times the peak is the scaled Gaussian of integral one times the
Gaussian the windows leave. -/
lemma tubeC_mul_peakR {d r : ℕ} (s : ℝ) (y₀ y : Fin r → Fin d → ℝ) :
    WordSystem.tubeC r d * peakR s y₀ y =
      s ^ Module.finrank ℝ (Fin r → Fin d → ℝ) * phiG (s • (y₀ - y)) * eR y₀ y := by
  rw [finrank_gaps]
  unfold WordSystem.tubeC peakR phiG eR
  rw [← prod_prod_const (d := d) (r := r) ((Real.sqrt Real.pi)⁻¹),
    ← prod_prod_const (d := d) (r := r) s]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  have h1 : (s • (y₀ - y)) j k = s * (y₀ j k - y j k) := rfl
  rw [h1]
  have h2 : -(s * (y₀ j k - y j k)) ^ 2 = -(s ^ 2 * (y₀ j k - y j k) ^ 2) := by ring
  rw [h2]
  ring

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

namespace WordSystem

variable {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} {d : ℕ} {V : (Fin d → ℝ) → K →L[ℂ] K}
  {τ : (Fin d → ℝ) → ι → ι} {e : ι}

/-! ## B. Fubini, and the Gaussian integral in the momenta -/

/-- **B.** The regulated integral over the momenta, at a real point, is the integral of the
word against the peak. -/
theorem TubeHyp.integral_regR_smul_cwq (S : WordSystem K Gen ι)
    (H : S.TubeHyp ord nu c β V τ e) (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ}
    (hζ : ζ ∈ halfN r) (y₀ : Fin r → Fin d → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ q : Fin r → Fin d → ℝ,
        ((regR s q : ℝ) : ℂ) • S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q =
      ∫ y : Fin r → Fin d → ℝ, ((peakR s y₀ y : ℝ) : ℂ) • S.cw r (trl τ r a y) ζ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = cwBd c β ord nu r a ζ := ⟨_, rfl⟩
  have hcont : Continuous (fun z : (Fin r → Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
      (((regR s z.1 : ℝ) : ℂ) * ∏ j, gwc (z.1 j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (z.2 j)) •
        S.cw r (trl τ r a z.2) ζ) := by
    have h1 : Continuous (fun z : (Fin r → Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
        ((regR s z.1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_regR s).comp continuous_fst)
    exact (h1.mul (continuous_gwc_prod _)).smul
      ((H.continuous_cw S r a hζ).comp continuous_snd)
  have hint : Integrable (Function.uncurry fun (q y : Fin r → Fin d → ℝ) ↦
      (((regR s q : ℝ) : ℂ) * ∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j)) •
        S.cw r (trl τ r a y) ζ)
      ((volume : Measure (Fin r → Fin d → ℝ)).prod (volume : Measure (Fin r → Fin d → ℝ))) := by
    have hdom : Integrable (fun z : (Fin r → Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
        regR s z.1 * gauR y₀ z.2 * B)
        ((volume : Measure (Fin r → Fin d → ℝ)).prod
          (volume : Measure (Fin r → Fin d → ℝ))) :=
      ((integrable_regR hs).mul_prod (integrable_gauR y₀)).mul_const B
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    show ‖(((regR s z.1 : ℝ) : ℂ) * ∏ j, gwc (z.1 j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (z.2 j)) •
      S.cw r (trl τ r a z.2) ζ‖ ≤ regR s z.1 * gauR y₀ z.2 * B
    have hcw : ‖S.cw r (trl τ r a z.2) ζ‖ ≤ B := by
      rw [hB]
      exact H.norm_cw_le S r a z.2 hζ
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (regR_nonneg s z.1), norm_gwc_prod_ofReal z.1 y₀ z.2]
    exact mul_le_mul_of_nonneg_left hcw (mul_nonneg (regR_nonneg _ _) (gauR_nonneg _ _))
  have hswap := integral_integral_swap hint
  have hL : ∀ q : Fin r → Fin d → ℝ,
      ((regR s q : ℝ) : ℂ) • S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q =
        ∫ y : Fin r → Fin d → ℝ,
          (((regR s q : ℝ) : ℂ) * ∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j)) •
            S.cw r (trl τ r a y) ζ := by
    intro q
    show ((regR s q : ℝ) : ℂ) • ∫ y : Fin r → Fin d → ℝ,
        (∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j)) • S.cw r (trl τ r a y) ζ = _
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact (mul_smul _ _ _).symm
  have hR : ∀ y : Fin r → Fin d → ℝ,
      ∫ q : Fin r → Fin d → ℝ,
          (((regR s q : ℝ) : ℂ) * ∏ j, gwc (q j) (fun k ↦ ((y₀ j k : ℝ) : ℂ)) (y j)) •
            S.cw r (trl τ r a y) ζ =
        ((peakR s y₀ y : ℝ) : ℂ) • S.cw r (trl τ r a y) ζ := by
    intro y
    rw [integral_smul_const, integral_regR_mul_gwc hs]
  rw [integral_congr_ae (Eventually.of_forall hL)]
  refine hswap.trans ?_
  exact integral_congr_ae (Eventually.of_forall hR)

/-! ## T9, second clause -/

/-- **T9, SECOND CLAUSE.** At real translations the tube function is the vector of the word
with the translated letters. -/
theorem TubeHyp.cwTube_ofReal (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) (r : ℕ) (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ}
    (hζ : ζ ∈ halfN r) (y₀ : Fin r → Fin d → ℝ) :
    S.cwTube τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) = S.cw r (trl τ r a y₀) ζ := by
  -- the box of T8 at the real point
  obtain ⟨g, hg, hgle⟩ := exists_pos_le_of_forall_pos r (fun j ↦ (ζ j).re) hζ
  obtain ⟨ρ, hρ, C, hCm, hC1, hdec⟩ := H.cwf_decay S hcone hg (Z := ‖ζ‖) (norm_nonneg _) r
  have hbox : ∀ j, ‖ζ j‖ ≤ ‖ζ‖ ∧
      eucl (fun k ↦ (((y₀ j k : ℝ) : ℂ)).im) + g ≤ (ζ j).re := by
    intro j
    refine ⟨norm_le_pi_norm ζ j, ?_⟩
    have h0 : eucl (fun k ↦ (((y₀ j k : ℝ) : ℂ)).im) = 0 := by
      unfold eucl
      simp
    rw [h0, zero_add]
    exact hgle j
  have hbd : ∀ q : Fin r → Fin d → ℝ,
      ‖S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q‖ ≤
        C (∑ j, ord (a j)) * (∏ j, nu (a j)) * Real.exp (-(ρ * ∑ j, eucl (q j))) := fun q ↦
    (congrArg norm (S.cwq_eq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q)).trans_le
      (hdec a ζ q (fun j k ↦ (((y₀ j k : ℝ) : ℂ)).re) (fun j k ↦ (((y₀ j k : ℝ) : ℂ)).im) hbox)
  have hsm := H.stronglyMeasurable_cwq S r a hζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ))
  -- A: the regulator goes away
  have hA : Tendsto (fun s : ℝ ↦ ∫ q : Fin r → Fin d → ℝ,
      ((regR s q : ℝ) : ℂ) • S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q) atTop
      (𝓝 (∫ q : Fin r → Fin d → ℝ, S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q ↦ C (∑ j, ord (a j)) * (∏ j, nu (a j)) * Real.exp (-(ρ * ∑ j, eucl (q j))))
      (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun q ↦ ?_)
      ((integrable_exp_neg_sum_eucl hρ).const_mul _) (Eventually.of_forall fun q ↦ ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_regR s)).aestronglyMeasurable).smul
        hsm.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (regR_nonneg s q)]
      calc regR s q * ‖S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q‖
          ≤ 1 * ‖S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q‖ :=
            mul_le_mul_of_nonneg_right (regR_le_one s q) (norm_nonneg _)
        _ = ‖S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q‖ := one_mul _
        _ ≤ _ := hbd q
    · have h1 : Tendsto (fun s : ℝ ↦ ((regR s q : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_regR q)
      have h2 := h1.smul_const (S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q)
      rw [Complex.ofReal_one, one_smul] at h2
      exact h2
  have hA' : Tendsto (fun s : ℝ ↦ ((tubeC r d : ℝ) : ℂ) • ∫ q : Fin r → Fin d → ℝ,
      ((regR s q : ℝ) : ℂ) • S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q) atTop
      (𝓝 (S.cwTube τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)))) := hA.const_smul _
  -- C: the approximate identity
  obtain ⟨gf, hgf⟩ : ∃ gf : (Fin r → Fin d → ℝ) → K,
      gf = fun y ↦ eR y₀ y • S.cw r (trl τ r a y) ζ := ⟨_, rfl⟩
  have hgcont : Continuous gf := by
    rw [hgf]
    exact (continuous_eR y₀).smul (H.continuous_cw S r a hζ)
  have hgint : Integrable gf := by
    have hdom : Integrable (fun y : Fin r → Fin d → ℝ ↦ eR y₀ y * cwBd c β ord nu r a ζ) :=
      (integrable_eR y₀).mul_const _
    refine hdom.mono' hgcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [hgf]
    show ‖eR y₀ y • S.cw r (trl τ r a y) ζ‖ ≤ eR y₀ y * cwBd c β ord nu r a ζ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (eR_nonneg y₀ y)]
    exact mul_le_mul_of_nonneg_left (H.norm_cw_le S r a y hζ) (eR_nonneg y₀ y)
  have hC := tendsto_integral_comp_smul_smul_of_integrable'
    (μ := (volume : Measure (Fin r → Fin d → ℝ))) (φ := phiG) phiG_nonneg integral_phiG
    (tendsto_norm_pow_mul_phiG _) (g := gf) (x₀ := y₀) hgint hgcont.continuousAt
  have hval : gf y₀ = S.cw r (trl τ r a y₀) ζ := by
    rw [hgf]
    show eR y₀ y₀ • S.cw r (trl τ r a y₀) ζ = _
    rw [eR_self, one_smul]
  -- B: the two families are one, for `s > 0`
  have hBev : ∀ᶠ s : ℝ in atTop,
      ((tubeC r d : ℝ) : ℂ) • ∫ q : Fin r → Fin d → ℝ,
          ((regR s q : ℝ) : ℂ) • S.cwq τ r a ζ (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) q =
        ∫ y : Fin r → Fin d → ℝ,
          (s ^ Module.finrank ℝ (Fin r → Fin d → ℝ) * phiG (s • (y₀ - y))) • gf y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [H.integral_regR_smul_cwq S r a hζ y₀ hs, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hsc := tubeC_mul_peakR s y₀ y
    calc ((tubeC r d : ℝ) : ℂ) • (((peakR s y₀ y : ℝ) : ℂ) • S.cw r (trl τ r a y) ζ)
        = (((tubeC r d * peakR s y₀ y : ℝ)) : ℂ) • S.cw r (trl τ r a y) ζ := by
          rw [smul_smul, ← Complex.ofReal_mul]
      _ = (tubeC r d * peakR s y₀ y) • S.cw r (trl τ r a y) ζ := Complex.coe_smul _ _
      _ = (s ^ Module.finrank ℝ (Fin r → Fin d → ℝ) * phiG (s • (y₀ - y)) * eR y₀ y) •
            S.cw r (trl τ r a y) ζ := by rw [hsc]
      _ = (s ^ Module.finrank ℝ (Fin r → Fin d → ℝ) * phiG (s • (y₀ - y))) •
            (eR y₀ y • S.cw r (trl τ r a y) ζ) := by rw [mul_smul]
      _ = (s ^ Module.finrank ℝ (Fin r → Fin d → ℝ) * phiG (s • (y₀ - y))) • gf y := by
          rw [hgf]
  have hlim := tendsto_nhds_unique (hA'.congr' hBev) hC
  rw [hlim, hval]

/-- **T9, the last sentence.** At real gaps and real translations the tube function is the
vector of the word with the translated letters. -/
theorem TubeHyp.cwTube_ofReal_ofReal (S : WordSystem K Gen ι)
    (H : S.TubeHyp ord nu c β V τ e) (hcone : ConeDecay S.T V) (r : ℕ) (a : Fin (r + 1) → ι)
    {t : Fin r → ℝ} (ht : t ∈ orthant r) (y₀ : Fin r → Fin d → ℝ) :
    S.cwTube τ r a (fun j ↦ ((t j : ℝ) : ℂ)) (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) =
      S.vec (S.wg r (trl τ r a y₀) t) := by
  have hζ : (fun j ↦ ((t j : ℝ) : ℂ)) ∈ halfN r := by
    intro j
    show 0 < (((t j : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    exact ht j
  rw [H.cwTube_ofReal S hcone r a hζ y₀]
  exact S.cw_ofReal H.laws H.adj H.symm H.growth H.dense r (trl τ r a y₀) ht

end WordSystem

end

end Aperanton.MellinGap
