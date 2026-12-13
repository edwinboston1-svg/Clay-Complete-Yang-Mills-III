/-
  Aperanton/OffDiagConeDecay4D.lean -- ROW C6, ITS LAST CLAUSE, AND ROW U0, ITS SECOND SENTENCE:
  THE DATUM OF A FAMILY WITH THE FOUR PROPERTIES AND THE INVARIANCE UNDER `O(4)` HAS THE CONE IN
  THE FORM (O5) OF SECTION 51.3, WITH `F` THE THREE TRANSLATIONS OF THE SPACE; SO T9 HOLDS FOR THE
  SYSTEM OF WORDS OF THE DATUM OF A FAMILY WITH THE LAWS OF A LIMIT.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 51.4,
  row C6 ("and (O5) with `F` the space of the three momenta"), and 51.5, row U0 ("With C6, T9 holds
  for it"); both staked 2026-11-17 05:42 EST, before any line of this file.  Nothing here is on a
  lattice.

  `T s = osSemigroupC D s`, `V y = Cx.map (spaceOp hS y)`, `μ_x = momentumMeasure … x`.
  `𝔉g p = fourierF g p = ∫ g(y) e^{i y·p} dy` and `V_g x = avgV V g x = ∫ g(y) • V y x dy`
  (`MellinAverages`).

  What is proved.
   `inner_avg_right`, `inner_avg_left`, `inner_avg_avg`: with no datum, the Gram of an average
       `∫ g(y) • w(y) dy` of vectors whose Gram is `⟪w y, w y'⟫ = ∫ conj(e y q) e y' q d(q) dμ(q)`
       (`|e| ≤ 1`, `d ≥ 0` integrable, `μ` finite) is `∫ |ĝ(q)|² d(q) dμ(q)`,
       `ĝ(q) = ∫ g(y) e y q dy`.  Two exchanges of integrals.
   `inner_semigroup_spaceOp`: for the datum,
       `⟪T s V y x, T s V y' x⟫ = ∫ conj(e_y(q)) e_{y'}(q) e^{-2 s q₀} dμ_x(q)`, `e_y(q) = e^{-i y·q⃗}`.
   `norm_sq_semigroup_avgV`: `‖T s (V_g x)‖² = ∫ |𝔉g(-q⃗)|² e^{-2 s q₀} dμ_x(q)`.
   C6, last clause  `datum_coneDecay`: `ConeDecay T V`: if `e^{-s|p|} |𝔉g(p)| ≤ κ` for every
       `p ∈ ℝ³`, then `‖T s (V_g x)‖ ≤ κ ‖x‖` for every vector `x`.  The cone enters once:
       `μ_x` is carried by the closed forward cone (`cone_all`), where `|q⃗| ≤ q₀`.
   U0, second sentence  `datum_cwTube_differentiableOn`, `datum_cwTube_ofReal_ofReal`,
       `datum_norm_cwTube_le`: the three clauses of T9 for the system of words of the datum of a
       family with the laws of a limit and the invariance under `O(4)`.

  NOT proved here: rows U1 to U4; the statement R of section 52; anything about a lattice (the
  hypotheses of A3 stay hypotheses).  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagConeAll4D
import Aperanton.OffDiagWordTube4D
import Aperanton.MellinTubeReal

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
open scoped ComplexConjugate

namespace Aperanton.OffDiagBoostCurves

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.MellinGap (WordSystem IsContrSemi IsSymm orthant halfN ConeDecay avgV fourierF eucl
  tubeSet trl)

noncomputable section

/-! ## A. The Gram of an average (no datum) -/

section Average

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- A vector against an average. -/
lemma inner_avg_right {g : Y → ℂ} {w : Y → K} (hw : Integrable (fun y ↦ g y • w y) ν) (c : K) :
    inner ℂ c (∫ y, g y • w y ∂ν) = ∫ y, g y * inner ℂ c (w y) ∂ν := by
  rw [← integral_inner hw c]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show inner ℂ c (g y • w y) = g y * inner ℂ c (w y)
  rw [inner_smul_right]

/-- An average against a vector. -/
lemma inner_avg_left {g : Y → ℂ} {w : Y → K} (hw : Integrable (fun y ↦ g y • w y) ν) (c : K) :
    inner ℂ (∫ y, g y • w y ∂ν) c = ∫ y, conj (g y) * inner ℂ (w y) c ∂ν := by
  have h1 := inner_avg_right hw c
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [inner_conj_symm, ← integral_conj] at h2
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show (starRingEnd ℂ) (g y * inner ℂ c (w y)) = conj (g y) * inner ℂ (w y) c
  rw [map_mul, inner_conj_symm]

variable [SFinite ν] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **THE GRAM OF AN AVERAGE.**  Vectors `w y` whose Gram is a superposition
`⟪w y, w y'⟫ = ∫ conj(e y q) e y' q d(q) dμ(q)` with `|e| ≤ 1`, `d ≥ 0` integrable and `μ` finite:
the squared norm of `∫ g(y) • w(y) dν(y)` is `∫ conj(ĝ) ĝ d dμ`, `ĝ(q) = ∫ g(y) e y q dν(y)`. -/
theorem inner_avg_avg {g : Y → ℂ} (hg : Integrable g ν) {w : Y → K}
    (hw : Integrable (fun y ↦ g y • w y) ν) {e : Y → Ω → ℂ}
    (he : Measurable (Function.uncurry e)) (he1 : ∀ (y : Y) (q : Ω), ‖e y q‖ ≤ 1) {d : Ω → ℝ}
    (hd : Integrable d μ) (hd0 : ∀ q : Ω, 0 ≤ d q)
    (hker : ∀ y y' : Y, inner ℂ (w y) (w y') =
      ∫ q, conj (e y q) * e y' q * ((d q : ℝ) : ℂ) ∂μ)
    {Gh : Ω → ℂ} (hGh : ∀ q : Ω, Gh q = ∫ y, g y * e y q ∂ν) :
    inner ℂ (∫ y, g y • w y ∂ν) (∫ y, g y • w y ∂ν) =
      ∫ q, conj (Gh q) * Gh q * ((d q : ℝ) : ℂ) ∂μ := by
  have hemeas : AEStronglyMeasurable (fun z : Y × Ω ↦ e z.1 z.2) (ν.prod μ) :=
    he.aestronglyMeasurable
  have hgfst : AEStronglyMeasurable (fun z : Y × Ω ↦ g z.1) (ν.prod μ) :=
    hg.aestronglyMeasurable.comp_fst
  have hdsnd : AEStronglyMeasurable (fun z : Y × Ω ↦ ((d z.2 : ℝ) : ℂ)) (ν.prod μ) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hd.aestronglyMeasurable).comp_snd
  have hN : ∀ q : Ω, ‖Gh q‖ ≤ ∫ y, ‖g y‖ ∂ν := by
    intro q
    rw [hGh q]
    refine norm_integral_le_of_norm_le hg.norm (Eventually.of_forall fun y ↦ ?_)
    show ‖g y * e y q‖ ≤ ‖g y‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (he1 y q)
  have hGm : AEStronglyMeasurable Gh μ := by
    have hsw : AEStronglyMeasurable (fun z : Ω × Y ↦ g z.2 * e z.2 z.1) (μ.prod ν) :=
      hg.aestronglyMeasurable.comp_snd.mul (he.comp measurable_swap).aestronglyMeasurable
    have h := hsw.integral_prod_right'
    have e1 : Gh = fun q : Ω ↦ ∫ y, (fun z : Ω × Y ↦ g z.2 * e z.2 z.1) (q, y) ∂ν :=
      funext hGh
    rw [e1]
    exact h
  -- the two inner products with an average
  have h1 : inner ℂ (∫ y, g y • w y ∂ν) (∫ y, g y • w y ∂ν) =
      ∫ y', g y' * ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν ∂ν := by
    rw [inner_avg_right hw (∫ y, g y • w y ∂ν)]
    refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
    show g y' * inner ℂ (∫ y, g y • w y ∂ν) (w y') =
      g y' * ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν
    rw [inner_avg_left hw (w y')]
  -- the first exchange: the inner average
  have h2 : ∀ y' : Y, ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν =
      ∫ q, conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ)) ∂μ := by
    intro y'
    have hey' : AEStronglyMeasurable (fun z : Y × Ω ↦ e y' z.2) (ν.prod μ) :=
      (he.of_uncurry_left (x := y')).aestronglyMeasurable.comp_snd
    have hint : Integrable (Function.uncurry fun (y : Y) (q : Ω) ↦
        conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ))) (ν.prod μ) := by
      refine Integrable.mono' (hg.norm.mul_prod hd) ?_ (Eventually.of_forall fun z ↦ ?_)
      · exact ((Complex.continuous_conj.comp_aestronglyMeasurable hgfst).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable hemeas)).mul (hey'.mul hdsnd)
      · show ‖conj (g z.1) * conj (e z.1 z.2) * (e y' z.2 * ((d z.2 : ℝ) : ℂ))‖ ≤
          ‖g z.1‖ * d z.2
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 z.2)]
        exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (he1 z.1 z.2))
          (mul_le_of_le_one_left (hd0 z.2) (he1 y' z.2))
          (mul_nonneg (norm_nonneg _) (hd0 z.2)) (norm_nonneg _)
    calc ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν
        = ∫ y, ∫ q, conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ)) ∂μ ∂ν := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          show conj (g y) * inner ℂ (w y) (w y') =
            ∫ q, conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ)) ∂μ
          rw [hker y y', ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          show conj (g y) * (conj (e y q) * e y' q * ((d q : ℝ) : ℂ)) =
            conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ))
          ring
      _ = ∫ q, ∫ y, conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ)) ∂ν ∂μ :=
          integral_integral_swap hint
      _ = ∫ q, conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ)) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          show ∫ y, conj (g y) * conj (e y q) * (e y' q * ((d q : ℝ) : ℂ)) ∂ν =
            conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ))
          rw [integral_mul_const, hGh q, ← integral_conj]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          show conj (g y) * conj (e y q) = conj (g y * e y q)
          rw [map_mul]
  -- the second exchange: the outer average
  have hint2 : Integrable (Function.uncurry fun (y' : Y) (q : Ω) ↦
      g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ)))) (ν.prod μ) := by
    refine Integrable.mono' (hg.norm.mul_prod (hd.const_mul (∫ y, ‖g y‖ ∂ν))) ?_
      (Eventually.of_forall fun z ↦ ?_)
    · exact hgfst.mul (((Complex.continuous_conj.comp_aestronglyMeasurable hGm).comp_snd).mul
        (hemeas.mul hdsnd))
    · show ‖g z.1 * (conj (Gh z.2) * (e z.1 z.2 * ((d z.2 : ℝ) : ℂ)))‖ ≤
        ‖g z.1‖ * ((∫ y, ‖g y‖ ∂ν) * d z.2)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hd0 z.2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hN z.2) (mul_le_of_le_one_left (hd0 z.2) (he1 z.1 z.2))
          (mul_nonneg (norm_nonneg _) (hd0 z.2)) (integral_nonneg fun y ↦ norm_nonneg _))
        (norm_nonneg _)
  rw [h1]
  calc ∫ y', g y' * ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν ∂ν
      = ∫ y', ∫ q, g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ))) ∂μ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
        show g y' * ∫ y, conj (g y) * inner ℂ (w y) (w y') ∂ν =
          ∫ q, g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ))) ∂μ
        rw [h2 y', ← integral_const_mul]
    _ = ∫ q, ∫ y', g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ))) ∂ν ∂μ :=
        integral_integral_swap hint2
    _ = ∫ q, conj (Gh q) * Gh q * ((d q : ℝ) : ℂ) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
        show ∫ y', g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ))) ∂ν =
          conj (Gh q) * Gh q * ((d q : ℝ) : ℂ)
        have e1 : (fun y' : Y ↦ g y' * (conj (Gh q) * (e y' q * ((d q : ℝ) : ℂ)))) =
            fun y' : Y ↦ conj (Gh q) * ((d q : ℝ) : ℂ) * (g y' * e y' q) := by
          funext y'
          ring
        rw [e1, integral_const_mul, ← hGh q]
        ring

end Average

/-! ## B. The phases of the translations of the space -/

/-- The momentum of the space of a point, with the sign of the transform of `MellinAverages`. -/
def negSpace (q : Spacetime4) : Fin 3 → ℝ := fun k ↦ -(q k.succ)

lemma sum_mul_negSpace (y : Fin 3 → ℝ) (q : Spacetime4) :
    ∑ k, y k * negSpace q k = minkowskiInner4 q (spaceVec y) := by
  rw [minkowski_spaceVec]
  show ∑ k : Fin 3, y k * -(q k.succ) = -∑ k : Fin 3, y k * q k.succ
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ mul_neg _ _

/-- On the closed forward cone the length of the momentum of the space is at most the energy. -/
lemma eucl_negSpace_le {q : Spacetime4} (hq : q ∈ ClosedForwardCone4D) :
    eucl (negSpace q) ≤ q 0 := by
  obtain ⟨h0, hsq⟩ := hq
  have hsum : ∑ k : Fin 3, negSpace q k ^ 2 ≤ q 0 ^ 2 := by
    rw [Fin.sum_univ_three]
    show (-(q 1)) ^ 2 + (-(q 2)) ^ 2 + (-(q 3)) ^ 2 ≤ q 0 ^ 2
    unfold minkowskiSq4 at hsq
    nlinarith [hsq]
  unfold eucl
  calc Real.sqrt (∑ k : Fin 3, negSpace q k ^ 2) ≤ Real.sqrt (q 0 ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = q 0 := Real.sqrt_sq h0

/-- The phase of a translation of the space is measurable in the pair. -/
lemma measurable_mPhase_spaceVec :
    Measurable (Function.uncurry fun (y : Fin 3 → ℝ) (q : Spacetime4) ↦
      mPhase (spaceVec y) q) := by
  have h1 : Continuous fun z : (Fin 3 → ℝ) × Spacetime4 ↦
      ((spaceVec z.1, z.2) : Spacetime4 × Spacetime4) :=
    (continuous_spaceVec.comp continuous_fst).prodMk continuous_snd
  have h2 : Continuous fun z : (Fin 3 → ℝ) × Spacetime4 ↦
      minkowskiInner4 z.2 (spaceVec z.1) := continuous_minkowski.comp h1
  have hc : Continuous fun z : (Fin 3 → ℝ) × Spacetime4 ↦ mPhase (spaceVec z.1) z.2 :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp h2))
  exact hc.measurable

variable {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}

/-- The transform of a weight at the momentum of the space of a point is its average against the
phases of the translations. -/
lemma fourierF_negSpace (g : (Fin 3 → ℝ) → ℂ) (q : Spacetime4) :
    fourierF g (negSpace q) = ∫ y : Fin 3 → ℝ, g y * mPhase (spaceVec y) q := by
  unfold fourierF
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show g y * Complex.exp (Complex.I * ((∑ k, y k * negSpace q k : ℝ) : ℂ)) =
    g y * mPhase (spaceVec y) q
  rw [sum_mul_negSpace]
  rfl

/-! ## C. The Gram of two translates under the semigroup -/

/-- The semigroup commutes with the translations of the space, on the complexified space. -/
lemma semigroup_spaceOp_comm (hS : OffDiagOSHyp S) {t : ℝ} (ht : 0 ≤ t) (z : Fin 3 → ℝ)
    (v : OSHilbertC (osDataOfOffDiag hS)) :
    osSemigroupC (osDataOfOffDiag hS) t (Cx.map (spaceOp hS z) v) =
      Cx.map (spaceOp hS z) (osSemigroupC (osDataOfOffDiag hS) t v) := by
  have h := congrArg Cx.map (spaceOp_commute_semigroup hS z ht)
  rw [Cx.map_mul, Cx.map_mul] at h
  exact (DFunLike.congr_fun h v).symm

/-- **THE GRAM OF TWO TRANSLATES OF A VECTOR UNDER THE SEMIGROUP**, as an integral against the
measure of the vector: `⟪T s V y x, T s V y' x⟫ = ∫ conj(e_y) e_{y'} e^{-2 s q₀} dμ_x`. -/
theorem inner_semigroup_spaceOp (hS : OffDiagOSHyp S) (x : OSHilbertC (osDataOfOffDiag hS))
    {s : ℝ} (hs : 0 < s) (y y' : Fin 3 → ℝ) :
    inner ℂ (osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x))
        (osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y') x)) =
      ∫ q : Spacetime4, conj (mPhase (spaceVec y) q) * mPhase (spaceVec y') q *
        ((Real.exp (-((s + s) * q 0)) : ℝ) : ℂ)
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x) := by
  -- the symmetry and the law of the semigroup
  have hadd : osSemigroupC (osDataOfOffDiag hS) (s + s) (Cx.map (spaceOp hS y') x) =
      osSemigroupC (osDataOfOffDiag hS) s
        (osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y') x)) :=
    DFunLike.congr_fun ((isContrSemi_os (osDataOfOffDiag hS)).add hs hs) _
  have e1 : inner ℂ (osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x))
        (osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y') x)) =
      inner ℂ (Cx.map (spaceOp hS y) x)
        (osSemigroupC (osDataOfOffDiag hS) (s + s) (Cx.map (spaceOp hS y') x)) := by
    rw [hadd]
    exact isSymm_os (osDataOfOffDiag hS) hs _ _
  -- the second translate through the first
  have hb : spaceVec y + (spaceVec y' - spaceVec y) = spaceVec y' := by abel
  have hy' : Cx.map (spaceOp hS y') x =
      Cx.map (spaceOp hS y)
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec y' - spaceVec y) x) := by
    rw [← stOp_spaceVec hS y
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec y' - spaceVec y) x),
      ← stOp_apply_add (offDiag_spaceTimeLaws hS), hb, stOp_spaceVec hS y' x]
  have e3 : inner ℂ (Cx.map (spaceOp hS y) x)
        (osSemigroupC (osDataOfOffDiag hS) (s + s) (Cx.map (spaceOp hS y') x)) =
      inner ℂ x (osSemigroupC (osDataOfOffDiag hS) (s + s)
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec y' - spaceVec y) x)) := by
    rw [hy', semigroup_spaceOp_comm hS (add_pos hs hs).le y, ← stOp_spaceVec hS y x,
      ← stOp_spaceVec hS y (osSemigroupC (osDataOfOffDiag hS) (s + s)
        (stOp (osST (osDataOfOffDiag hS) (spaceOp hS)) (spaceVec y' - spaceVec y) x))]
    exact inner_stOp (offDiag_spaceTimeLaws hS) (spaceVec y) x _
  have e4 := inner_semigroup_stOp_eq_integral (offDiag_spaceTimeLaws hS) (offDiag_h0 hS) x
    (add_pos hs hs) (spaceVec y' - spaceVec y)
  rw [e1, e3]
  refine e4.trans (integral_congr_ae (Eventually.of_forall fun q ↦ ?_))
  show ((Real.exp (-((s + s) * q 0)) : ℝ) : ℂ) * mPhase (spaceVec y' - spaceVec y) q =
    conj (mPhase (spaceVec y) q) * mPhase (spaceVec y') q *
      ((Real.exp (-((s + s) * q 0)) : ℝ) : ℂ)
  rw [mPhase_sub]
  ring

/-! ## D. The cone in the form (O5) -/

/-- **THE SQUARED NORM OF THE SEMIGROUP ON AN AVERAGE OF TRANSLATES.**
`‖T s (V_g x)‖² = ∫ |𝔉g(-q⃗)|² e^{-2 s q₀} dμ_x(q)`. -/
theorem norm_sq_semigroup_avgV (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {s : ℝ} (hs : 0 < s) {g : (Fin 3 → ℝ) → ℂ} (hg : Integrable g)
    (x : OSHilbertC (osDataOfOffDiag hS)) :
    ‖osSemigroupC (osDataOfOffDiag hS) s
        (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x)‖ ^ 2 =
      ∫ q : Spacetime4, ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x) := by
  have hcone : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x),
      q ∈ ClosedForwardCone4D := mem_ae_iff.mpr (cone_all hS ho4 x)
  -- the two integrable families
  have hVc : Continuous fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y) x :=
    continuous_cxmap_apply (continuous_spaceOp_apply hS) x
  have hVn : ∀ y : Fin 3 → ℝ, ‖Cx.map (spaceOp hS y) x‖ = ‖x‖ := fun y ↦
    Cx_norm_map_of_norm (norm_spaceOp hS y) x
  have hgV : Integrable (fun y : Fin 3 → ℝ ↦ g y • Cx.map (spaceOp hS y) x) := by
    refine (hg.norm.mul_const ‖x‖).mono'
      (hg.aestronglyMeasurable.smul hVc.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    show ‖g y • Cx.map (spaceOp hS y) x‖ ≤ ‖g y‖ * ‖x‖
    exact le_of_eq (by rw [norm_smul, hVn y])
  have hw : Integrable (fun y : Fin 3 → ℝ ↦
      g y • osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x)) := by
    have h := (osSemigroupC (osDataOfOffDiag hS) s).integrable_comp hgV
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    show osSemigroupC (osDataOfOffDiag hS) s (g y • Cx.map (spaceOp hS y) x) =
      g y • osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x)
    rw [map_smul]
  have hu : osSemigroupC (osDataOfOffDiag hS) s
        (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x) =
      ∫ y : Fin 3 → ℝ, g y • osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x) := by
    show osSemigroupC (osDataOfOffDiag hS) s
        (∫ y : Fin 3 → ℝ, g y • Cx.map (spaceOp hS y) x) = _
    rw [← (osSemigroupC (osDataOfOffDiag hS) s).integral_comp_comm hgV]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    show osSemigroupC (osDataOfOffDiag hS) s (g y • Cx.map (spaceOp hS y) x) =
      g y • osSemigroupC (osDataOfOffDiag hS) s (Cx.map (spaceOp hS y) x)
    rw [map_smul]
  -- the damping is integrable: the measure is carried by the cone
  have hdI : Integrable (fun q : Spacetime4 ↦ Real.exp (-((s + s) * q 0)))
      (momentumMeasure (offDiag_spaceTimeLaws hS) x) := by
    have hc : Continuous fun q : Spacetime4 ↦ Real.exp (-((s + s) * q 0)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)).neg
    refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
    filter_upwards [hcone] with q hq
    show ‖Real.exp (-((s + s) * q 0))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have h0 : 0 ≤ q 0 := hq.1
    nlinarith [mul_nonneg (add_pos hs hs).le h0]
  -- the Gram of the average
  have hG := inner_avg_avg (μ := momentumMeasure (offDiag_spaceTimeLaws hS) x) hg hw
    (e := fun (y : Fin 3 → ℝ) (q : Spacetime4) ↦ mPhase (spaceVec y) q)
    measurable_mPhase_spaceVec (fun y q ↦ (norm_mPhase (spaceVec y) q).le)
    (d := fun q : Spacetime4 ↦ Real.exp (-((s + s) * q 0))) hdI
    (fun q ↦ (Real.exp_pos _).le) (fun y y' ↦ inner_semigroup_spaceOp hS x hs y y')
    (Gh := fun q : Spacetime4 ↦ fourierF g (negSpace q)) (fun q ↦ fourierF_negSpace g q)
  rw [← hu] at hG
  have h1 : (fun q : Spacetime4 ↦ conj (fourierF g (negSpace q)) * fourierF g (negSpace q) *
        ((Real.exp (-((s + s) * q 0)) : ℝ) : ℂ)) =
      fun q : Spacetime4 ↦
        ((‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0)) : ℝ) : ℂ) := by
    funext q
    rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  rw [h1, integral_complex_ofReal] at hG
  have h2 := congrArg Complex.re hG
  rw [Complex.ofReal_re] at h2
  have h3 : (inner ℂ (osSemigroupC (osDataOfOffDiag hS) s
          (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x))
        (osSemigroupC (osDataOfOffDiag hS) s
          (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x))).re =
      ‖osSemigroupC (osDataOfOffDiag hS) s
          (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (osSemigroupC (osDataOfOffDiag hS) s
      (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x))
  exact h3.symm.trans h2

/-- **ROW C6, ITS LAST CLAUSE: (O5) FOR THE DATUM**, with `F` the three translations of the
space.  If `e^{-s|p|} |𝔉g(p)| ≤ κ` for every `p ∈ ℝ³`, then `‖T s (V_g x)‖ ≤ κ ‖x‖`. -/
theorem datum_coneDecay (hS : OffDiagOSHyp S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F) :
    ConeDecay (osSemigroupC (osDataOfOffDiag hS))
      (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) := by
  intro s hs g hg κ hκ x
  have hκ0 : 0 ≤ κ := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hκ 0)
  have hcone : ∀ᵐ q ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x),
      q ∈ ClosedForwardCone4D := mem_ae_iff.mpr (cone_all hS ho4 x)
  have hle : ∫ q : Spacetime4, ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0))
        ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x) ≤
      ∫ _q : Spacetime4, κ ^ 2 ∂(momentumMeasure (offDiag_spaceTimeLaws hS) x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun q ↦ ?_) (integrable_const _) ?_
    · show (0 : ℝ) ≤ ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0))
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · filter_upwards [hcone] with q hq
      show ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0)) ≤ κ ^ 2
      have h1 := eucl_negSpace_le hq
      have h2 : Real.exp (-((s + s) * q 0)) ≤ Real.exp (-(s * eucl (negSpace q))) ^ 2 := by
        have e : Real.exp (-(s * eucl (negSpace q))) ^ 2 =
            Real.exp (-(s * eucl (negSpace q)) + -(s * eucl (negSpace q))) := by
          rw [pow_two, ← Real.exp_add]
        rw [e]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1)]
      have h3 := hκ (negSpace q)
      have h4 : 0 ≤ Real.exp (-(s * eucl (negSpace q))) * ‖fourierF g (negSpace q)‖ :=
        mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      calc ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-((s + s) * q 0))
          ≤ ‖fourierF g (negSpace q)‖ ^ 2 * Real.exp (-(s * eucl (negSpace q))) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = (Real.exp (-(s * eucl (negSpace q))) * ‖fourierF g (negSpace q)‖) ^ 2 := by ring
        _ ≤ κ ^ 2 := pow_le_pow_left₀ h4 h3 2
  have hfin : ‖osSemigroupC (osDataOfOffDiag hS) s
      (avgV (fun y : Fin 3 → ℝ ↦ Cx.map (spaceOp hS y)) g x)‖ ^ 2 ≤ (κ * ‖x‖) ^ 2 := by
    rw [norm_sq_semigroup_avgV hS ho4 hs hg x]
    refine hle.trans (le_of_eq ?_)
    rw [integral_const, momentumMeasure_real_univ (offDiag_spaceTimeLaws hS) x, smul_eq_mul]
    ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hκ0 (norm_nonneg _))
    two_ne_zero).mp hfin

/-! ## E. Row U0, its second sentence: T9 for the datum -/

/-- **T9, FIRST CLAUSE, FOR THE DATUM**: the tube function of a word is differentiable over `ℂ`
in the gaps and the complex translations together, on the tube. -/
theorem datum_cwTube_differentiableOn {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {μ : ℝ} (hμ : 0 < μ) (r : ℕ) (a : Fin (r + 1) → List (LetterM μ)) :
    DifferentiableOn ℂ
      (fun p : (Fin r → ℂ) × (Fin r → Fin 3 → ℂ) ↦
        (wordSys (hlaws.osHyp hC₀) μ).cwTube tauM r a p.1 p.2) (tubeSet r 3) :=
  (wordSys_tubeHyp hC₀ hlaws hμ).differentiableOn_cwTube _
    (datum_coneDecay (hlaws.osHyp hC₀) ho4) r a

/-- **T9, SECOND CLAUSE AT REAL GAPS, FOR THE DATUM**: at real gaps and real translations the
tube function is the vector of the word with the translated letters. -/
theorem datum_cwTube_ofReal_ofReal {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {μ : ℝ} (hμ : 0 < μ) (r : ℕ) (a : Fin (r + 1) → List (LetterM μ)) {t : Fin r → ℝ}
    (ht : t ∈ orthant r) (y₀ : Fin r → Fin 3 → ℝ) :
    (wordSys (hlaws.osHyp hC₀) μ).cwTube tauM r a (fun j ↦ ((t j : ℝ) : ℂ))
        (fun j k ↦ ((y₀ j k : ℝ) : ℂ)) =
      chainVec (hlaws.osHyp hC₀) ((wordSys (hlaws.osHyp hC₀) μ).wg r (trl tauM r a y₀) t) :=
  (wordSys_tubeHyp hC₀ hlaws hμ).cwTube_ofReal_ofReal _
    (datum_coneDecay (hlaws.osHyp hC₀) ho4) r a ht y₀

/-- **T9, THIRD CLAUSE, FOR THE DATUM**: the bound of the tube function on a box, linear in the
sizes of the letters. -/
theorem datum_norm_cwTube_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hlaws : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n R F) = S n F)
    {μ : ℝ} (hμ : 0 < μ) {g Z : ℝ} (hg : 0 < g) (hZ : 0 ≤ Z) (r : ℕ) :
    ∃ C' : ℕ → ℝ, Monotone C' ∧ ∀ (a : Fin (r + 1) → List (LetterM μ)) (ζ : Fin r → ℂ)
      (w : Fin r → Fin 3 → ℂ),
        (∀ j, ‖ζ j‖ ≤ Z ∧ eucl (fun k ↦ (w j k).im) + g ≤ (ζ j).re) →
          ‖(wordSys (hlaws.osHyp hC₀) μ).cwTube tauM r a ζ w‖ ≤
            C' (∑ j, (a j).length) * ∏ j, nuL (growA C₀ μ) (lettersOf (a j)) :=
  (wordSys_tubeHyp hC₀ hlaws hμ).norm_cwTube_le _ (datum_coneDecay (hlaws.osHyp hC₀) ho4)
    hg hZ r

end

end Aperanton.OffDiagBoostCurves

#print axioms Aperanton.OffDiagBoostCurves.inner_avg_avg
#print axioms Aperanton.OffDiagBoostCurves.inner_semigroup_spaceOp
#print axioms Aperanton.OffDiagBoostCurves.norm_sq_semigroup_avgV
#print axioms Aperanton.OffDiagBoostCurves.datum_coneDecay
#print axioms Aperanton.OffDiagBoostCurves.datum_cwTube_differentiableOn
#print axioms Aperanton.OffDiagBoostCurves.datum_cwTube_ofReal_ofReal
#print axioms Aperanton.OffDiagBoostCurves.datum_norm_cwTube_le
