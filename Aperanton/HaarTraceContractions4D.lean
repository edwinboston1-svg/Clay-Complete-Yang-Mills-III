import Aperanton.UnitQuaternionTrace4D
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Measure

/-!
# Trace integrals for one independent link

We work on unit quaternions with their coordinate sigma algebra. All integrals
below are Bochner integrals. Only probability normalization and left invariance
are required from the measure. In particular, no moment formula is assumed.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory
namespace Link

def coordinates (x : Link) : ℝ × ℝ × ℝ × ℝ := (x.a, x.b, x.c, x.d)

instance : MeasurableSpace Link :=
  MeasurableSpace.comap coordinates inferInstance

theorem coordinates_measurable : Measurable coordinates := measurable_iff_comap_le.mpr le_rfl

theorem measurable_a : Measurable a := coordinates_measurable.fst
theorem measurable_b : Measurable b := coordinates_measurable.snd.fst
theorem measurable_c : Measurable c := coordinates_measurable.snd.snd.fst
theorem measurable_d : Measurable d := coordinates_measurable.snd.snd.snd

theorem measurable_of_coordinates {α : Type} [MeasurableSpace α] {f : α → Link}
    (ha : Measurable (fun x => (f x).a)) (hb : Measurable (fun x => (f x).b))
    (hc : Measurable (fun x => (f x).c)) (hd : Measurable (fun x => (f x).d)) :
    Measurable f := by
  have hg : Measurable (coordinates ∘ f) := ha.prodMk (hb.prodMk (hc.prodMk hd))
  apply measurable_iff_comap_le.mpr
  have h := measurable_iff_comap_le.mp hg
  rw [← MeasurableSpace.comap_comp] at h
  exact h

instance : MeasurableMul₂ Link where
  measurable_mul := by
    have A : Measurable (fun x : Link × Link => x.1.a) := measurable_a.comp measurable_fst
    have B : Measurable (fun x : Link × Link => x.1.b) := measurable_b.comp measurable_fst
    have C : Measurable (fun x : Link × Link => x.1.c) := measurable_c.comp measurable_fst
    have D : Measurable (fun x : Link × Link => x.1.d) := measurable_d.comp measurable_fst
    have E : Measurable (fun x : Link × Link => x.2.a) := measurable_a.comp measurable_snd
    have F : Measurable (fun x : Link × Link => x.2.b) := measurable_b.comp measurable_snd
    have G : Measurable (fun x : Link × Link => x.2.c) := measurable_c.comp measurable_snd
    have H : Measurable (fun x : Link × Link => x.2.d) := measurable_d.comp measurable_snd
    apply measurable_of_coordinates
    · exact (((A.mul E).sub (B.mul F)).sub (C.mul G)).sub (D.mul H)
    · exact (((A.mul F).add (B.mul E)).add (C.mul H)).sub (D.mul G)
    · exact (((A.mul G).sub (B.mul H)).add (C.mul E)).add (D.mul F)
    · exact (((A.mul H).add (B.mul G)).sub (C.mul F)).add (D.mul E)

instance : MeasurableInv Link where
  measurable_inv := measurable_of_coordinates measurable_a measurable_b.neg
    measurable_c.neg measurable_d.neg

theorem measurable_tr : Measurable tr := measurable_const.mul measurable_a

theorem abs_tr_le (x : Link) : |tr x| ≤ 2 := by
  have h : x.a^2 ≤ 1 := by
    linarith only [x.unit, sq_nonneg x.b, sq_nonneg x.c, sq_nonneg x.d]
  apply abs_le.mpr
  unfold tr
  constructor
  · linarith only [h, sq_nonneg (x.a + 1)]
  · linarith only [h, sq_nonneg (x.a - 1)]

variable (μ : Measure Link) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Average over four left translates. -/
theorem integrate_four (f : Link → ℝ) (hf : Integrable f μ) (v : ℝ)
    (h : ∀ x, f x + f (i * x) + f (j * x) + f (k * x) = 4 * v) :
    (∫ x, f x ∂μ) = v := by
  have hi (u : Link) : Integrable (fun x => f (u*x)) μ :=
    (measurePreserving_mul_left μ u).integrable_comp_of_integrable hf
  have he (u : Link) : (∫ x, f (u*x) ∂μ) = ∫ x, f x ∂μ :=
    (measurePreserving_mul_left μ u).integral_comp
      (MeasurableEquiv.mulLeft u).measurableEmbedding f
  have e : (∫ x, f x + f (i * x) + f (j * x) + f (k * x) ∂μ) = 4*v := by
    simp only [h, integral_const, probReal_univ, one_smul]
  have hi2 : Integrable (fun x => f x + f (i * x)) μ := hf.add (hi i)
  have hi3 : Integrable (fun x => f x + f (i * x) + f (j * x)) μ := hi2.add (hi j)
  rw [integral_add hi3 (hi k), integral_add hi2 (hi j), integral_add hf (hi i),
      he, he, he] at e
  linarith only [e]

theorem haar_trace_pair (p q : Link) :
    (∫ x, tr (x*p) * tr (x*q) ∂μ) = (1/2) * tr (p⁻¹*q) := by
  apply integrate_four
  · have hm : Measurable (fun x : Link => tr (x*p) * tr (x*q)) :=
      (measurable_tr.comp (measurable_id.mul_const p)).mul
        (measurable_tr.comp (measurable_id.mul_const q))
    apply (integrable_const (4:ℝ)).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_tr_le _) (abs_tr_le _) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  · intro x
    rw [translated_pair]
    ring

theorem haar_trace_sandwich (p q : Link) :
    (∫ x, tr (x*p*x*q) ∂μ) = -(1/2) * tr (p⁻¹*q) := by
  apply integrate_four
  · have hm : Measurable (fun x : Link => tr (x*p*x*q)) :=
      measurable_tr.comp (((measurable_id.mul_const p).mul measurable_id).mul_const q)
    apply (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs]
    exact abs_tr_le _
  · intro x
    rw [translated_sandwich]
    ring

theorem haar_trace_second_moment (p : Link) :
    (∫ x, tr (x*p) * tr (x*p) ∂μ) = 1 := by
  rw [haar_trace_pair, inv_mul_cancel, tr_one]
  norm_num

end Link
end WilsonStrip
