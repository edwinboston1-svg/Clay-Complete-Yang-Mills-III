/-
  Aperanton/MellinAverages.lean -- THE AVERAGES OF A WORD OVER THE TRANSLATIONS IN ITS GAPS, THEIR
  DOUBLING, AND THE ONE INEQUALITY IN WHICH THE CONE ENTERS ONCE.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51
  (staked alone, `d370e269ee`, before any line of this file was run), the last clause of row T5
  and row T6 of 51.3.  It is the fourth step of the node T of the wall W0.  No datum, no family
  of a field theory and no lattice in this file.

  `TubeHyp S ord ν c β V τ e`: the hypotheses (O1) to (O4) of 51.3 in one record.
  `cwf S τ r a ζ f = ∫ (∏_j f_j(y_j)) • cw r (trl τ r a y) ζ dy`: in each gap a weight `f_j` of the
  translation in the gap.
  `avgV V g x = ∫ g(y) • V y x dy`.
  `fourierF g p = ∫ g(y) e^{i Σ y_k p_k} dy`, `eucl p = √(Σ p_k²)`.
  `ConeDecay T V`, the hypothesis (O5): for `s > 0`, integrable `g`, and `κ` with
  `e^{-s·eucl p} ‖fourierF g p‖ ≤ κ` for all `p`: `‖T s (avgV V g x)‖ ≤ κ ‖x‖`.

  What is proved.
   T5  `cwf_doubling`, `cwf_doubling_iter`: the doubling of T3 for the averages, with the same
       gaps and the same weights in its three terms.
   T6  `cwf_cons_unit`: `cwf (e, a') ζ f = melE T (ζ 0) (avgV V (f 0) (cwf a' (tail ζ) (tail f)))`.
       `norm_cwf_cons_unit_le`: under `ConeDecay`, for `0 < s < Re ζ₀` and `κ` as in (O5) for
       `f 0` at `s`: `‖cwf (e, a') ζ f‖ ≤ cE (ζ 0 − s) · κ · ‖cwf a' (tail ζ) (tail f)‖`.
       `cwf_one_inequality`: THE ONE INEQUALITY,
       `‖cwf (b, a') ζ f‖^{2ⁿ} ≤ (cE (ζ 0 − s) · κ · ‖cwf a' (tail ζ) (tail f)‖)^{2ⁿ − 1} ·
        ‖cwf (b_n, a') ζ f‖`.
   Beside them: `norm_cwf_le`, the bound of an average with no cone: the product of the `L¹`
       norms of the weights times the bound of the word.

  Classical in its parts.  `W = 0`; the claim is the build.  NOT proved here: the rows T7 to T10,
  any statement about a family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinTranslations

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

/-! ## An integral over the translations in the gaps, the first gap integrated last -/

/-- An integral over `Fin (r + 1) → (Fin d → ℝ)`, the first coordinate integrated last. -/
lemma integral_fin_succ_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} (r : ℕ)
    {G : (Fin (r + 1) → Fin d → ℝ) → E} (hG : Integrable G) :
    ∫ y, G y = ∫ x : Fin d → ℝ, ∫ y : Fin r → Fin d → ℝ, G (Fin.cons x y) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm
  have hes : ∀ (x : Fin d → ℝ) (y : Fin r → Fin d → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm (x, y) =
        Fin.cons x y := by
    intro x y
    have h := congrFun
      (MeasurableEquiv.piFinSuccAbove_symm_apply (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0) (x, y)
    rw [h]
    exact Fin.insertNth_zero' x y
  have h1 : ∫ y, G y = ∫ z : (Fin d → ℝ) × (Fin r → Fin d → ℝ),
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm z) :=
    (hmp.integral_comp' G).symm
  have hint : Integrable (fun z : (Fin d → ℝ) × (Fin r → Fin d → ℝ) ↦
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm z))
      ((volume : Measure (Fin d → ℝ)).prod (volume : Measure (Fin r → Fin d → ℝ))) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hG
  have h2 := integral_prod _ hint
  rw [h1]
  refine h2.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ (Fin d → ℝ)) 0).symm (x, y)) =
    G (Fin.cons x y)
  rw [hes]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A product of integrable weights against a continuous bounded function is integrable. -/
lemma integrable_prod_smul {d r : ℕ} {f : Fin r → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j))
    {G : (Fin r → Fin d → ℝ) → K} (hG : Continuous G) {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    Integrable (fun y : Fin r → Fin d → ℝ ↦ (∏ j, f j (y j)) • G y) := by
  have hp : Integrable (fun y : Fin r → Fin d → ℝ ↦ ∏ j, f j (y j)) :=
    Integrable.fintype_prod (f := fun (j : Fin r) (x : Fin d → ℝ) ↦ f j x)
      (μ := fun _ ↦ volume) hf
  refine (hp.norm.mul_const C).mono' (hp.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-- The norm of such an integral: the product of the `L¹` norms of the weights times the bound. -/
lemma norm_integral_prod_smul_le {d r : ℕ} {f : Fin r → (Fin d → ℝ) → ℂ}
    (hf : ∀ j, Integrable (f j)) {G : (Fin r → Fin d → ℝ) → K} {C : ℝ} (hC : ∀ y, ‖G y‖ ≤ C) :
    ‖∫ y : Fin r → Fin d → ℝ, (∏ j, f j (y j)) • G y‖ ≤ (∏ j, ∫ x, ‖f j x‖) * C := by
  have hp : Integrable (fun y : Fin r → Fin d → ℝ ↦ ∏ j, ‖f j (y j)‖) :=
    Integrable.fintype_prod (f := fun (j : Fin r) (x : Fin d → ℝ) ↦ ‖f j x‖)
      (μ := fun _ ↦ volume) (fun j ↦ (hf j).norm)
  have h1 : ‖∫ y : Fin r → Fin d → ℝ, (∏ j, f j (y j)) • G y‖ ≤
      ∫ y : Fin r → Fin d → ℝ, (∏ j, ‖f j (y j)‖) * C :=
    norm_integral_le_of_norm_le (hp.mul_const C) (Eventually.of_forall fun y ↦ by
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_left (hC y) (Finset.prod_nonneg fun j _ ↦ norm_nonneg _))
  have h2 : ∫ y : Fin r → Fin d → ℝ, (∏ j, ‖f j (y j)‖) * C = (∏ j, ∫ x, ‖f j x‖) * C := by
    rw [integral_mul_const]
    congr 1
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin r ↦ (Fin d → ℝ))
      (fun (j : Fin r) (x : Fin d → ℝ) ↦ ‖f j x‖) (μ := fun _ ↦ volume)
  rw [h2] at h1
  exact h1

/-! ## The semigroup at a complex time as a continuous linear map -/

/-- `melE T ζ` as a continuous linear map, for `Re ζ > 0`. -/
def melEL (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (hS : IsSymm T) (ζ : ℂ) (hζ : 0 < ζ.re) :
    K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := melE T ζ
      map_add' := melE_add hT hS hζ
      map_smul' := fun c v ↦ melE_smul T ζ c v }
    (cE ζ) (norm_melE_le hT hS · hζ)

lemma melEL_apply (T : ℝ → K →L[ℂ] K) (hT : IsContrSemi T) (hS : IsSymm T) (ζ : ℂ)
    (hζ : 0 < ζ.re) (v : K) : melEL T hT hS ζ hζ v = melE T ζ v := rfl

/-! ## The hypotheses, and the cone -/

variable {Gen ι : Type*}

/-- The hypotheses (O1) to (O4) of the stake. -/
structure WordSystem.TubeHyp (S : WordSystem K Gen ι) (ord : ι → ℕ) (nu : ι → ℝ) (c : ℝ) (β : ℕ)
    {d : ℕ} (V : (Fin d → ℝ) → K →L[ℂ] K) (τ : (Fin d → ℝ) → ι → ι) (e : ι) : Prop where
  laws : S.Laws
  adj : S.AdjInner
  symm : IsSymm S.T
  growth : S.Growth ord nu c β
  dense : Dense (Submodule.span ℂ (Set.range S.vec) : Set K)
  trans : S.TransLaws V τ
  unit : ∀ P : Gen, S.vec (S.pre e P) = S.vec P
  ord_unit : ord e = 0
  nu_unit : nu e ≤ 1
  ord_tau : ∀ (y : Fin d → ℝ) (a : ι), ord (τ y a) = ord a
  nu_tau : ∀ (y : Fin d → ℝ) (a : ι), nu (τ y a) ≤ nu a
  cont : ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ), t ∈ orthant r →
    Continuous (fun y : Fin r → Fin d → ℝ ↦ S.vec (S.wg r (trl τ r a y) t))
  V_cont : ∀ v : K, Continuous (fun y : Fin d → ℝ ↦ V y v)
  V_norm : ∀ (y : Fin d → ℝ) (v : K), ‖V y v‖ ≤ ‖v‖

/-- The Euclidean length of a momentum. -/
def eucl {d : ℕ} (p : Fin d → ℝ) : ℝ := Real.sqrt (∑ k, p k ^ 2)

/-- The transform of a weight of the translations. -/
def fourierF {d : ℕ} (g : (Fin d → ℝ) → ℂ) (p : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, g y * Complex.exp (Complex.I * ((∑ k, y k * p k : ℝ) : ℂ))

/-- The average of the translations of a vector against a weight. -/
def avgV {d : ℕ} (V : (Fin d → ℝ) → K →L[ℂ] K) (g : (Fin d → ℝ) → ℂ) (x : K) : K :=
  ∫ y : Fin d → ℝ, g y • V y x

/-- **(O5), the cone in the form used.** -/
def ConeDecay {d : ℕ} (T : ℝ → K →L[ℂ] K) (V : (Fin d → ℝ) → K →L[ℂ] K) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ g : (Fin d → ℝ) → ℂ, Integrable g → ∀ κ : ℝ,
    (∀ p : Fin d → ℝ, Real.exp (-(s * eucl p)) * ‖fourierF g p‖ ≤ κ) →
      ∀ x : K, ‖T s (avgV V g x)‖ ≤ κ * ‖x‖

namespace WordSystem

variable {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ} {d : ℕ} {V : (Fin d → ℝ) → K →L[ℂ] K}
  {τ : (Fin d → ℝ) → ι → ι} {e : ι}

/-! ## The averages -/

/-- The average of the word over the translations in its gaps, against the weights `f`. -/
def cwf (S : WordSystem K Gen ι) (τ : (Fin d → ℝ) → ι → ι) (r : ℕ) (a : Fin (r + 1) → ι)
    (ζ : Fin r → ℂ) (f : Fin r → (Fin d → ℝ) → ℂ) : K :=
  ∫ y : Fin r → Fin d → ℝ, (∏ j, f j (y j)) • S.cw r (trl τ r a y) ζ

/-- The bound of the word at complex gaps, with or without translations. -/
def cwBd (c : ℝ) (β : ℕ) (ord : ι → ℕ) (nu : ι → ℝ) (r : ℕ) (a : Fin (r + 1) → ι)
    (ζ : Fin r → ℂ) : ℝ :=
  (∏ j, Real.exp (ζ j).re) *
    (contK c β r (∑ j, ord (a j)) * (∏ j, nu (a j)) *
      ∏ j, (‖ζ j‖⁻¹ * (‖ζ j‖ / (ζ j).re) ^ (β * (∑ j, ord (a j)) * r + 2)))

lemma TubeHyp.continuous_cw (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    Continuous (fun y : Fin r → Fin d → ℝ ↦ S.cw r (trl τ r a y) ζ) :=
  S.continuous_cw_trl H.laws H.adj H.symm H.growth H.ord_tau H.nu_tau r a (H.cont r a) hζ

lemma TubeHyp.norm_cw_le (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (a : Fin (r + 1) → ι) (y : Fin r → Fin d → ℝ) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) :
    ‖S.cw r (trl τ r a y) ζ‖ ≤ cwBd c β ord nu r a ζ :=
  S.norm_cw_trl_le H.laws H.adj H.symm H.growth H.ord_tau H.nu_tau r a y hζ

lemma TubeHyp.integrable_cwf (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) {f : Fin r → (Fin d → ℝ) → ℂ}
    (hf : ∀ j, Integrable (f j)) :
    Integrable (fun y : Fin r → Fin d → ℝ ↦ (∏ j, f j (y j)) • S.cw r (trl τ r a y) ζ) :=
  integrable_prod_smul hf (H.continuous_cw S r a hζ) (fun y ↦ H.norm_cw_le S r a y hζ)

/-- The bound of an average with no cone. -/
theorem TubeHyp.norm_cwf_le (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (a : Fin (r + 1) → ι) {ζ : Fin r → ℂ} (hζ : ζ ∈ halfN r) {f : Fin r → (Fin d → ℝ) → ℂ}
    (hf : ∀ j, Integrable (f j)) :
    ‖S.cwf τ r a ζ f‖ ≤ (∏ j, ∫ x, ‖f j x‖) * cwBd c β ord nu r a ζ :=
  norm_integral_prod_smul_le hf (fun y ↦ H.norm_cw_le S r a y hζ)

/-! ## T5, the last clause. The doubling of the averages -/

/-- The identity of the adjoint for the averages. -/
theorem TubeHyp.inner_cwf_cons (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (b : ι) (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1))
    {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j)) :
    inner ℂ (S.cwf τ (r + 1) (Fin.cons b a') ζ f) (S.cwf τ (r + 1) (Fin.cons b a') ζ f) =
      inner ℂ (S.cwf τ (r + 1) (Fin.cons e a') ζ f)
        (S.cwf τ (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ f) := by
  refine inner_integral_integral_congr (H.integrable_cwf S (r + 1) _ hζ hf)
    (H.integrable_cwf S (r + 1) _ hζ hf) (H.integrable_cwf S (r + 1) _ hζ hf)
    (H.integrable_cwf S (r + 1) _ hζ hf) fun y y' ↦ ?_
  show inner ℂ ((∏ j, f j (y j)) • S.cw (r + 1) (trl τ (r + 1) (Fin.cons b a') y) ζ)
      ((∏ j, f j (y' j)) • S.cw (r + 1) (trl τ (r + 1) (Fin.cons b a') y') ζ) =
    inner ℂ ((∏ j, f j (y j)) • S.cw (r + 1) (trl τ (r + 1) (Fin.cons e a') y) ζ)
      ((∏ j, f j (y' j)) •
        S.cw (r + 1) (trl τ (r + 1) (Fin.cons (S.mul (S.adj b) b) a') y') ζ)
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, trl_cons, trl_cons,
    trl_cons, trl_cons,
    S.inner_cw_cons₂ H.laws H.adj H.symm H.growth H.dense H.unit r b _ _ hζ hζ]

/-- **T5.** The doubling of the averages. -/
theorem TubeHyp.cwf_doubling (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (b : ι) (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1))
    {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j)) :
    ‖S.cwf τ (r + 1) (Fin.cons b a') ζ f‖ ^ 2 ≤
      ‖S.cwf τ (r + 1) (Fin.cons e a') ζ f‖ *
        ‖S.cwf τ (r + 1) (Fin.cons (S.mul (S.adj b) b) a') ζ f‖ := by
  have h := H.inner_cwf_cons S r b a' hζ hf
  have h1 : ‖S.cwf τ (r + 1) (Fin.cons b a') ζ f‖ ^ 2 =
      RCLike.re (inner ℂ (S.cwf τ (r + 1) (Fin.cons b a') ζ f)
        (S.cwf τ (r + 1) (Fin.cons b a') ζ f)) :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, h]
  exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The doubling of the averages, iterated. -/
theorem TubeHyp.cwf_doubling_iter (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1))
    {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j)) (n : ℕ) :
    ‖S.cwf τ (r + 1) (Fin.cons b a') ζ f‖ ^ (2 ^ n) ≤
      ‖S.cwf τ (r + 1) (Fin.cons e a') ζ f‖ ^ (2 ^ n - 1) *
        ‖S.cwf τ (r + 1) (Fin.cons (S.doubled b n) a') ζ f‖ :=
  iter_sq_le (g := fun k ↦ ‖S.cwf τ (r + 1) (Fin.cons (S.doubled b k) a') ζ f‖)
    (fun k ↦ norm_nonneg _) (norm_nonneg _)
    (fun k ↦ H.cwf_doubling S r (S.doubled b k) a' hζ hf) n

/-! ## T6. The cone enters once -/

lemma TubeHyp.integrable_avgV (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    {g : (Fin d → ℝ) → ℂ} (hg : Integrable g) (x : K) :
    Integrable (fun y : Fin d → ℝ ↦ g y • V y x) := by
  refine (hg.norm.mul_const ‖x‖).mono' (hg.aestronglyMeasurable.smul
    (H.V_cont x).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (H.V_norm y x) (norm_nonneg _)

/-- **T6.** The average of the word that begins with the unit letter: the first gap is the
semigroup at its complex time applied to the average of the translations of the average of the
rest. -/
theorem TubeHyp.cwf_cons_unit (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e) (r : ℕ)
    (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ} (hζ : ζ ∈ halfN (r + 1))
    {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j)) :
    S.cwf τ (r + 1) (Fin.cons e a') ζ f =
      melE S.T (ζ 0) (avgV V (f 0) (S.cwf τ r a' (Fin.tail ζ) (Fin.tail f))) := by
  have hT := H.laws.semi
  have hζt : (Fin.tail ζ : Fin r → ℂ) ∈ halfN r := tail_mem_halfN hζ
  have hft : ∀ j : Fin r, Integrable ((Fin.tail f : Fin r → (Fin d → ℝ) → ℂ) j) :=
    fun j ↦ hf j.succ
  obtain ⟨L, hL⟩ : ∃ L : K →L[ℂ] K, L = melEL S.T hT H.symm (ζ 0) (hζ 0) := ⟨_, rfl⟩
  have hLa : ∀ v : K, L v = melE S.T (ζ 0) v := by
    intro v
    rw [hL]
    rfl
  have hint := H.integrable_cwf S (r + 1) (Fin.cons e a') hζ hf
  have hinner := H.integrable_cwf S r a' hζt hft
  show ∫ y : Fin (r + 1) → Fin d → ℝ,
      (∏ j, f j (y j)) • S.cw (r + 1) (trl τ (r + 1) (Fin.cons e a') y) ζ = _
  rw [integral_fin_succ_vec r hint]
  have hstep : ∀ x : Fin d → ℝ,
      ∫ y : Fin r → Fin d → ℝ, (∏ j, f j ((Fin.cons x y : Fin (r + 1) → Fin d → ℝ) j)) •
          S.cw (r + 1) (trl τ (r + 1) (Fin.cons e a') (Fin.cons x y)) ζ =
        L (f 0 x • V x (S.cwf τ r a' (Fin.tail ζ) (Fin.tail f))) := by
    intro x
    have h1 : ∀ y : Fin r → Fin d → ℝ,
        (∏ j, f j ((Fin.cons x y : Fin (r + 1) → Fin d → ℝ) j)) •
            S.cw (r + 1) (trl τ (r + 1) (Fin.cons e a') (Fin.cons x y)) ζ =
          f 0 x • (L.comp (V x))
            ((∏ j, (Fin.tail f : Fin r → (Fin d → ℝ) → ℂ) j (y j)) •
              S.cw r (trl τ r a' y) (Fin.tail ζ)) := by
      intro y
      rw [Fin.prod_univ_succ, Fin.cons_zero,
        S.cw_trl_cons_unit H.laws H.adj H.symm H.growth H.dense H.trans H.unit r a'
          (Fin.cons x y) hζ, Fin.cons_zero, Fin.tail_cons, (L.comp (V x)).map_smul,
        ContinuousLinearMap.comp_apply, hLa, smul_smul]
      rfl
    rw [integral_congr_ae (Eventually.of_forall h1), integral_smul,
      (L.comp (V x)).integral_comp_comm hinner, ContinuousLinearMap.comp_apply, L.map_smul]
    rfl
  rw [integral_congr_ae (Eventually.of_forall hstep),
    L.integral_comp_comm (H.integrable_avgV S (hf 0) _), hLa]
  rfl

/-- **T6.** The cone enters once: the average of the word that begins with the unit letter is
at most the constant of the semigroup, times the decay of the weight of the first gap, times the
average of the rest. -/
theorem TubeHyp.norm_cwf_cons_unit_le (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) (r : ℕ) (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ}
    (hζ : ζ ∈ halfN (r + 1)) {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j))
    {s κ : ℝ} (hs : 0 < s) (hsζ : s < (ζ 0).re)
    (hκ : ∀ p : Fin d → ℝ, Real.exp (-(s * eucl p)) * ‖fourierF (f 0) p‖ ≤ κ) :
    ‖S.cwf τ (r + 1) (Fin.cons e a') ζ f‖ ≤
      cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖ := by
  have hT := H.laws.semi
  have hre : 0 < (ζ 0 - (s : ℂ)).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hsplit : ζ 0 = (ζ 0 - (s : ℂ)) + (s : ℂ) := by ring
  rw [H.cwf_cons_unit S r a' hζ hf, hsplit, melE_add_real hT H.symm _ hs hre, ← hsplit]
  refine (norm_melE_le hT H.symm _ hre).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcone s hs (f 0) (hf 0) κ hκ _) (cE_nonneg hre)

/-- **T6, THE ONE INEQUALITY.** -/
theorem TubeHyp.cwf_one_inequality (S : WordSystem K Gen ι) (H : S.TubeHyp ord nu c β V τ e)
    (hcone : ConeDecay S.T V) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι) {ζ : Fin (r + 1) → ℂ}
    (hζ : ζ ∈ halfN (r + 1)) {f : Fin (r + 1) → (Fin d → ℝ) → ℂ} (hf : ∀ j, Integrable (f j))
    {s κ : ℝ} (hs : 0 < s) (hsζ : s < (ζ 0).re)
    (hκ : ∀ p : Fin d → ℝ, Real.exp (-(s * eucl p)) * ‖fourierF (f 0) p‖ ≤ κ) (n : ℕ) :
    ‖S.cwf τ (r + 1) (Fin.cons b a') ζ f‖ ^ (2 ^ n) ≤
      (cE (ζ 0 - (s : ℂ)) * κ * ‖S.cwf τ r a' (Fin.tail ζ) (Fin.tail f)‖) ^ (2 ^ n - 1) *
        ‖S.cwf τ (r + 1) (Fin.cons (S.doubled b n) a') ζ f‖ := by
  refine (H.cwf_doubling_iter S r b a' hζ hf n).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (H.norm_cwf_cons_unit_le S hcone r a' hζ hf hs hsζ hκ) _)
    (norm_nonneg _)

end WordSystem

end

end Aperanton.MellinGap
