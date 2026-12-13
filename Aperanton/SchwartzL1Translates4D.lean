/-
  Aperanton/SchwartzL1Translates4D.lean -- ROW E3 OF THE CLAY SPEC PAGE'S SECTION 56: TWO FACTS IN
  `L¹` ABOUT THE CLASSES OF THE TRANSLATES OF A SCHWARTZ FUNCTION.  NO DATUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 56
  (staked alone, `b2a18acd41`, 2026-11-18 10:16 EST, before any line of this file), row E3.
  No datum, no family and no field theory in this file.

  The objects, on the configurations of `n` points `SpacetimeN n`, with Lebesgue measure.
   `trS u F`: the translate `x ↦ F (x - u)` of a Schwartz function.
   `trCls F u`: its class in `L¹`.

  What is proved.
   `norm_trCls` (`‖[F(· - u)]‖ = ∫ |F|`), `norm_trCls_sub`, `continuous_trCls` (the class of the
   translate is continuous in `u`: lane A6's `tendsto_integral_norm_comp_sub_sub`),
   `integrable_smul_trCls` (`u ↦ ω(u) [F(· - u)]` is Bochner integrable in `L¹` for `ω` integrable).
   `setIntCLM s`: the integral over a set as a continuous linear functional on `L¹`;
   `setIntCLM_integral_smul_trCls`: `∫_s (∫ ω(u) [F(· - u)] du) = ∫ ω(u) (∫_s F(x - u) dx) du`.
   E3 (a)  `integral_smul_trCls_comm`: for Schwartz functions `A`, `B` and a point `p`,
              `∫ A(u - p) [B(· - u)] du = ∫ B(u - p) [A(· - u)] du`   in `L¹`.
           Two elements of `L¹` with the same integral over every measurable set of finite measure
           are equal; the two set integrals are `∫_s ∫ A(u - p) B(x - u) du dx` and the same with
           `A`, `B` exchanged (`integral_mul_setIntegral_eq`: Fubini), and the inner integrals are
           equal by the reflection `u ↦ x + p - u` (`convK_comm`).
   E3 (b)  `norm_cls_sub_integral_le`: for Schwartz `F` and `β` with `∫ β = 1`, `∫ |β| = 1`,
           `β = 0` off the ball of radius `r`, and `M` a bound of `‖[F] - [F(· - h)]‖` for
           `‖h‖ ≤ r`:   `‖[F] - ∫ F(u) [β(· - u)] du‖ ≤ M`.

  Against the stake: the row is stated for Schwartz functions, which is what rows E6 and E7
  consume; a continuous function of compact support that is not smooth is not covered.  In (b)
  the supremum of the stake is any bound `M` of the differences.
  Classical (convolution is commutative; an approximate identity).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.RungSchwingerLimit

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

namespace Aperanton.L1Translates

open Aperanton.ClayYangMillsDefs Aperanton.RungSchwingerLimit

noncomputable section

variable {n : ℕ}

/-! ## The translates and their classes -/

/-- The translate `x ↦ F (x - u)` of a Schwartz function on the configurations of `n` points. -/
def trS (u : SpacetimeN n) (F : SchwartzMap (SpacetimeN n) ℂ) : SchwartzMap (SpacetimeN n) ℂ :=
  SchwartzMap.compSubConstCLM ℂ u F

lemma trS_apply (u : SpacetimeN n) (F : SchwartzMap (SpacetimeN n) ℂ) (x : SpacetimeN n) :
    trS u F x = F (x - u) := rfl

lemma trS_zero (F : SchwartzMap (SpacetimeN n) ℂ) : trS 0 F = F := by
  ext x
  rw [trS_apply, sub_zero]

/-- The class in `L¹` of the translate `x ↦ F (x - u)`. -/
def trCls (F : SchwartzMap (SpacetimeN n) ℂ) (u : SpacetimeN n) :
    Lp ℂ 1 (volume : Measure (SpacetimeN n)) :=
  (trS u F).toLp 1 volume

/-- The distance in `L¹` of the classes of two Schwartz functions. -/
lemma norm_toLp_sub (G H : SchwartzMap (SpacetimeN n) ℂ) :
    ‖G.toLp 1 volume - H.toLp 1 volume‖ = ∫ x : SpacetimeN n, ‖G x - H x‖ := by
  have h : G.toLp 1 volume - H.toLp 1 volume = (G - H).toLp 1 volume :=
    (map_sub (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n))) G H).symm
  rw [h]
  exact SchwartzMap.norm_toLp_one

lemma norm_trCls_sub (F : SchwartzMap (SpacetimeN n) ℂ) (u v : SpacetimeN n) :
    ‖trCls F u - trCls F v‖ = ∫ x : SpacetimeN n, ‖F (x - u) - F (x - v)‖ :=
  norm_toLp_sub (trS u F) (trS v F)

/-- The norm of the class of a translate is the integral of the function. -/
lemma norm_trCls (F : SchwartzMap (SpacetimeN n) ℂ) (u : SpacetimeN n) :
    ‖trCls F u‖ = ∫ x : SpacetimeN n, ‖F x‖ := by
  have h : ‖trCls F u‖ = ∫ x : SpacetimeN n, ‖F (x - u)‖ := SchwartzMap.norm_toLp_one
  rw [h]
  exact integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun y : SpacetimeN n ↦ ‖F y‖) u

/-- **THE CLASS OF THE TRANSLATE IS CONTINUOUS IN THE TRANSLATION.** -/
lemma continuous_trCls (F : SchwartzMap (SpacetimeN n) ℂ) : Continuous (trCls F) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsub : Tendsto (fun u : SpacetimeN n ↦ u - u₀) (𝓝 u₀) (𝓝 0) := by
    have hc : Continuous fun u : SpacetimeN n ↦ u - u₀ := continuous_id.sub continuous_const
    have h : Tendsto (fun u : SpacetimeN n ↦ u - u₀) (𝓝 u₀) (𝓝 (u₀ - u₀)) := hc.tendsto u₀
    rwa [sub_self] at h
  have h := (tendsto_integral_norm_comp_sub_sub n F).comp hsub
  refine h.congr fun u ↦ ?_
  show ∫ x : SpacetimeN n, ‖F (x - (u - u₀)) - F x‖ = ‖trCls F u - trCls F u₀‖
  rw [norm_trCls_sub]
  have h2 := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun y : SpacetimeN n ↦ ‖F (y - (u - u₀)) - F y‖) u₀
  refine h2.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  show ‖F (x - u₀ - (u - u₀)) - F (x - u₀)‖ = ‖F (x - u) - F (x - u₀)‖
  rw [sub_sub_sub_cancel_right]

/-- For an integrable weight, the weighted classes of the translates are Bochner integrable. -/
lemma integrable_smul_trCls {ω : SpacetimeN n → ℂ} (hω : Integrable ω)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    Integrable (fun u : SpacetimeN n ↦ ω u • trCls F u) := by
  refine (hω.norm.mul_const (∫ x : SpacetimeN n, ‖F x‖)).mono'
    (hω.aestronglyMeasurable.smul (continuous_trCls F).aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ ?_)
  show ‖ω u • trCls F u‖ ≤ ‖ω u‖ * ∫ x : SpacetimeN n, ‖F x‖
  exact le_of_eq (by rw [norm_smul, norm_trCls])

/-! ## The integral over a set, on `L¹` -/

/-- The integral over a set, as a continuous linear functional on `L¹`. -/
def setIntCLM (s : Set (SpacetimeN n)) :
    Lp ℂ 1 (volume : Measure (SpacetimeN n)) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (LpToLpRestrictCLM (SpacetimeN n) ℂ ℂ volume 1 s)

lemma setIntCLM_apply (s : Set (SpacetimeN n))
    (g : Lp ℂ 1 (volume : Measure (SpacetimeN n))) :
    setIntCLM s g = ∫ x in s, g x := by
  show L1.integralCLM' ℂ (LpToLpRestrictCLM (SpacetimeN n) ℂ ℂ volume 1 s g) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℂ s g)

lemma setIntCLM_trCls (s : Set (SpacetimeN n)) (F : SchwartzMap (SpacetimeN n) ℂ)
    (u : SpacetimeN n) : setIntCLM s (trCls F u) = ∫ x in s, F (x - u) := by
  rw [setIntCLM_apply]
  exact integral_congr_ae (ae_restrict_of_ae ((trS u F).coeFn_toLp 1 volume))

/-- The integral over a set of a superposition of classes of translates. -/
lemma setIntCLM_integral_smul_trCls {ω : SpacetimeN n → ℂ} (hω : Integrable ω)
    (F : SchwartzMap (SpacetimeN n) ℂ) (s : Set (SpacetimeN n)) :
    setIntCLM s (∫ u : SpacetimeN n, ω u • trCls F u) =
      ∫ u : SpacetimeN n, ω u * ∫ x in s, F (x - u) := by
  rw [← (setIntCLM s).integral_comp_comm (integrable_smul_trCls hω F)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  show setIntCLM s (ω u • trCls F u) = ω u * ∫ x in s, F (x - u)
  rw [map_smul, smul_eq_mul, setIntCLM_trCls]

/-! ## E3 (a). The two superpositions are one -/

/-- The kernel of the two superpositions: `x ↦ ∫ A (u - p) B (x - u) du`. -/
def convK (A B : SchwartzMap (SpacetimeN n) ℂ) (p x : SpacetimeN n) : ℂ :=
  ∫ u : SpacetimeN n, A (u - p) * B (x - u)

/-- The kernel is symmetric in the two functions: the reflection `u ↦ x + p - u`. -/
lemma convK_comm (A B : SchwartzMap (SpacetimeN n) ℂ) (p x : SpacetimeN n) :
    convK A B p x = convK B A p x := by
  have h := integral_sub_left_eq_self (fun u : SpacetimeN n ↦ B (u - p) * A (x - u))
    (volume : Measure (SpacetimeN n)) (x + p)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) h
  show A (u - p) * B (x - u) = B (x + p - u - p) * A (x - (x + p - u))
  have e1 : x + p - u - p = x - u := by abel
  have e2 : x - (x + p - u) = u - p := by abel
  rw [e1, e2, mul_comm]

/-- The product measure of Lebesgue measure and its restriction to a set is below the product. -/
lemma prod_restrict_le (s : Set (SpacetimeN n)) :
    (volume : Measure (SpacetimeN n)).prod ((volume : Measure (SpacetimeN n)).restrict s) ≤
      (volume : Measure (SpacetimeN n)).prod (volume : Measure (SpacetimeN n)) := by
  have h := Measure.prod_restrict (μ := (volume : Measure (SpacetimeN n)))
    (ν := (volume : Measure (SpacetimeN n))) Set.univ s
  rw [Measure.restrict_univ] at h
  rw [h]
  exact Measure.restrict_le_self

/-- The integrand of the two superpositions is integrable on the product. -/
lemma integrable_conv_kernel (A B : SchwartzMap (SpacetimeN n) ℂ) (p : SpacetimeN n)
    (s : Set (SpacetimeN n)) :
    Integrable (Function.uncurry fun (u x : SpacetimeN n) ↦ A (u - p) * B (x - u))
      ((volume : Measure (SpacetimeN n)).prod ((volume : Measure (SpacetimeN n)).restrict s)) := by
  have hA : Integrable (fun u : SpacetimeN n ↦ A (u - p)) :=
    (A.integrable (μ := (volume : Measure (SpacetimeN n)))).comp_sub_right p
  have hB : Integrable (fun x : SpacetimeN n ↦ B x) :=
    B.integrable (μ := (volume : Measure (SpacetimeN n)))
  have h := (hA.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hB).swap
  refine (h.mono_measure (prod_restrict_le s)).congr (Eventually.of_forall fun q ↦ ?_)
  rfl

/-- Fubini for the superposition: the integral over a set of the kernel. -/
lemma integral_mul_setIntegral_eq (A B : SchwartzMap (SpacetimeN n) ℂ) (p : SpacetimeN n)
    (s : Set (SpacetimeN n)) :
    ∫ u : SpacetimeN n, A (u - p) * ∫ x in s, B (x - u) = ∫ x in s, convK A B p x := by
  have h := integral_integral_swap (integrable_conv_kernel A B p s)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)) h
  show A (u - p) * ∫ x in s, B (x - u) = ∫ x in s, A (u - p) * B (x - u)
  exact (integral_const_mul _ _).symm

lemma integral_mul_setIntegral_comm (A B : SchwartzMap (SpacetimeN n) ℂ) (p : SpacetimeN n)
    (s : Set (SpacetimeN n)) :
    ∫ u : SpacetimeN n, A (u - p) * ∫ x in s, B (x - u) =
      ∫ u : SpacetimeN n, B (u - p) * ∫ x in s, A (x - u) := by
  rw [integral_mul_setIntegral_eq A B p s, integral_mul_setIntegral_eq B A p s]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ convK_comm A B p x)

/-- **ROW E3 (a): THE TWO SUPERPOSITIONS ARE ONE ELEMENT OF `L¹`.**  For Schwartz functions `A`, `B`
and a point `p`: `∫ A(u - p) [B(· - u)] du = ∫ B(u - p) [A(· - u)] du`. -/
theorem integral_smul_trCls_comm (A B : SchwartzMap (SpacetimeN n) ℂ) (p : SpacetimeN n) :
    ∫ u : SpacetimeN n, A (u - p) • trCls B u = ∫ u : SpacetimeN n, B (u - p) • trCls A u := by
  have hA : Integrable (fun u : SpacetimeN n ↦ A (u - p)) :=
    (A.integrable (μ := (volume : Measure (SpacetimeN n)))).comp_sub_right p
  have hB : Integrable (fun u : SpacetimeN n ↦ B (u - p)) :=
    (B.integrable (μ := (volume : Measure (SpacetimeN n)))).comp_sub_right p
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _)
    (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  have e1 := setIntCLM_apply s (∫ u : SpacetimeN n, A (u - p) • trCls B u)
  have e2 := setIntCLM_apply s (∫ u : SpacetimeN n, B (u - p) • trCls A u)
  refine e1.symm.trans (Eq.trans ?_ e2)
  rw [setIntCLM_integral_smul_trCls hA B s, setIntCLM_integral_smul_trCls hB A s]
  exact integral_mul_setIntegral_comm A B p s

/-! ## E3 (b). The superposition against a bump is near the function -/

/-- **ROW E3 (b).**  For Schwartz `F` and `β` with `∫ β = 1`, `∫ |β| = 1`, `β = 0` off the ball of
radius `r`, and `M` a bound of `‖[F] - [F(· - h)]‖` for `‖h‖ ≤ r`:
`‖[F] - ∫ F(u) [β(· - u)] du‖ ≤ M`. -/
theorem norm_cls_sub_integral_le (F β : SchwartzMap (SpacetimeN n) ℂ)
    (hβ1 : ∫ x : SpacetimeN n, β x = 1) (hβn : ∫ x : SpacetimeN n, ‖β x‖ = 1)
    {r M : ℝ} (hβr : ∀ x : SpacetimeN n, r < ‖x‖ → β x = 0)
    (hM : ∀ h : SpacetimeN n, ‖h‖ ≤ r → ‖trCls F 0 - trCls F h‖ ≤ M) :
    ‖F.toLp 1 volume - ∫ u : SpacetimeN n, F u • trCls β u‖ ≤ M := by
  have hβi : Integrable (fun u : SpacetimeN n ↦ β u) :=
    β.integrable (μ := (volume : Measure (SpacetimeN n)))
  have hcomm : ∫ u : SpacetimeN n, F u • trCls β u = ∫ u : SpacetimeN n, β u • trCls F u := by
    have h := integral_smul_trCls_comm F β 0
    simp only [sub_zero] at h
    exact h
  have h0 : F.toLp 1 volume = ∫ u : SpacetimeN n, β u • trCls F 0 := by
    rw [integral_smul_const, hβ1, one_smul]
    show F.toLp 1 volume = (trS 0 F).toLp 1 volume
    rw [trS_zero]
  have hi1 : Integrable (fun u : SpacetimeN n ↦ β u • trCls F 0) := hβi.smul_const _
  have hi2 : Integrable (fun u : SpacetimeN n ↦ β u • trCls F u) := integrable_smul_trCls hβi F
  rw [hcomm, h0, ← integral_sub hi1 hi2]
  have hg : Integrable (fun u : SpacetimeN n ↦ ‖β u‖ * M) := hβi.norm.mul_const M
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun u ↦ ?_)).trans (le_of_eq ?_)
  · show ‖β u • trCls F 0 - β u • trCls F u‖ ≤ ‖β u‖ * M
    rw [← smul_sub, norm_smul]
    by_cases hu : ‖u‖ ≤ r
    · exact mul_le_mul_of_nonneg_left (hM u hu) (norm_nonneg _)
    · simp only [hβr u (not_le.mp hu), norm_zero, zero_mul, le_refl]
  · rw [integral_mul_const, hβn, one_mul]

end

end Aperanton.L1Translates

#print axioms Aperanton.L1Translates.continuous_trCls
#print axioms Aperanton.L1Translates.setIntCLM_integral_smul_trCls
#print axioms Aperanton.L1Translates.integral_smul_trCls_comm
#print axioms Aperanton.L1Translates.norm_cls_sub_integral_le
