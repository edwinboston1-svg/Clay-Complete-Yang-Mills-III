import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Signed edge estimates and bounded sign separators

The spectral input is a density `f` against an arbitrary positive measure `μ`.
The moment identity and the estimate on the edge are hypotheses. The integral
on the edge remains signed throughout. The interval lemmas concern real
separator factors and their finite products.
-/

namespace Aperanton.WilsonSignedEdge4D

open MeasureTheory Set
set_option autoImplicit false
noncomputable section

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {edge middle : Set X} {p f h r : X → ℝ} {g E δ : ℝ}

/-- Both majorants need only be integrable on the regions where they apply.
The bounds hold almost everywhere for the corresponding restricted measures. -/
theorem signed_edge_local
    (he : MeasurableSet edge) (hm : MeasurableSet middle) (hd : Disjoint edge middle)
    (hpf : Integrable (fun x => p x * f x) μ)
    (hh : IntegrableOn h middle μ) (hr : IntegrableOn r (edge ∪ middle)ᶜ μ)
    (moment : (∫ x, p x * f x ∂μ) = g)
    (hedge : (∫ x in edge, p x * f x ∂μ) ≤ E)
    (hmid : ∀ᵐ x ∂μ.restrict middle, p x * f x ≤ h x)
    (hfast : ∀ᵐ x ∂μ.restrict (edge ∪ middle)ᶜ, p x * f x ≤ r x) :
    g ≤ E + (∫ x in middle, h x ∂μ) + ∫ x in (edge ∪ middle)ᶜ, r x ∂μ := by
  rw [← moment, ← integral_add_compl (he.union hm) hpf,
    setIntegral_union hd hm hpf.integrableOn hpf.integrableOn]
  exact add_le_add
    (add_le_add hedge (setIntegral_mono_ae_restrict hpf.integrableOn hh hmid))
    (setIntegral_mono_ae_restrict hpf.integrableOn hr hfast)

/-- Pointwise mismatch control on the middle region and a uniform fast bound.
Only the fast term is charged against the entire absolute mass. -/
theorem signed_edge
    (he : MeasurableSet edge) (hm : MeasurableSet middle) (hd : Disjoint edge middle)
    (hf : Integrable f μ) (hpf : Integrable (fun x => p x * f x) μ)
    (hh : IntegrableOn h middle μ) (hδ : 0 ≤ δ)
    (moment : (∫ x, p x * f x ∂μ) = g)
    (hedge : (∫ x in edge, p x * f x ∂μ) ≤ E)
    (hmid : ∀ x ∈ middle, p x * f x ≤ h x)
    (hfast : ∀ x ∈ (edge ∪ middle)ᶜ, p x * f x ≤ δ * |f x|) :
    g ≤ E + (∫ x in middle, h x ∂μ) + δ * ∫ x, |f x| ∂μ := by
  have hr := hf.abs.const_mul δ
  have loc := signed_edge_local he hm hd hpf hh hr.integrableOn moment hedge
    ((ae_restrict_iff' hm).mpr (Filter.Eventually.of_forall hmid))
    ((ae_restrict_iff' (he.union hm).compl).mpr (Filter.Eventually.of_forall hfast))
  apply loc.trans
  apply add_le_add le_rfl
  rw [← integral_const_mul]
  exact setIntegral_le_integral hr
    (Filter.Eventually.of_forall fun x => mul_nonneg hδ (abs_nonneg (f x)))

/-- The positive part is an integrable mismatch cost under the same assumptions
that make the signed moment finite. Keep the fast charge on the fast set. -/
theorem signed_edge_positive_part
    (he : MeasurableSet edge) (hm : MeasurableSet middle) (hd : Disjoint edge middle)
    (hf : Integrable f μ) (hpf : Integrable (fun x => p x * f x) μ)
    (moment : (∫ x, p x * f x ∂μ) = g)
    (hedge : (∫ x in edge, p x * f x ∂μ) ≤ E)
    (hfast : ∀ᵐ x ∂μ.restrict (edge ∪ middle)ᶜ, |p x| ≤ δ) :
    g ≤ E + (∫ x in middle, max (p x * f x) 0 ∂μ)
      + δ * ∫ x in (edge ∪ middle)ᶜ, |f x| ∂μ := by
  rw [← integral_const_mul]
  apply signed_edge_local he hm hd hpf hpf.pos_part.integrableOn
    (hf.abs.const_mul δ).integrableOn moment hedge
  · exact Filter.Eventually.of_forall fun x => le_max_left _ _
  · exact hfast.mono fun x hx => calc
      p x * f x ≤ |p x * f x| := le_abs_self _
      _ = |p x| * |f x| := abs_mul _ _
      _ ≤ δ * |f x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- A measurable filter bounded by one preserves integrability of a signed density. -/
theorem filtered_integrable (hf : Integrable f μ) (hp : AEStronglyMeasurable p μ)
    (hb : ∀ᵐ x ∂μ, |p x| ≤ 1) : Integrable (fun x => p x * f x) μ := by
  exact hf.bdd_mul (c := 1) hp (by simpa only [Real.norm_eq_abs] using hb)

end Integral

section Separators

variable {ι : Type*} {s : Finset ι} {a x b : ℝ} {H : ℝ → ℝ}

/-- No upper bound on the location of the root is needed. -/
theorem separator_bound {u : ℝ} (ha : 0 < a) (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hxu : x * u ≤ a) :
    |(1 - x / a) * u| ≤ 1 := by
  rw [sub_mul, one_mul, div_mul_eq_mul_div, abs_sub_le_iff]
  have hq : 0 ≤ x * u / a := div_nonneg (mul_nonneg hx hu) ha.le
  exact ⟨(sub_le_self _ hq).trans hu1,
    (sub_le_self _ hu).trans ((div_le_one ha).mpr hxu)⟩

theorem separator_nonneg (ha : 0 < a) (hx : x ≤ a) (hu : 0 ≤ H x) :
    0 ≤ (1 - x / a) * H x :=
  mul_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr hx)) hu

/-- On any interval ending at or before the root, a nonnegative antitone
envelope gives a nonnegative antitone separator. -/
theorem separator_antitoneOn (ha : 0 < a) (hb : b ≤ a)
    (hnn : ∀ x ∈ Icc 0 b, 0 ≤ H x) (hH : AntitoneOn H (Icc 0 b)) :
    AntitoneOn (fun x => (1 - x / a) * H x) (Icc 0 b) := by
  intro x hx y hy hxy
  exact mul_le_mul (sub_le_sub_left (div_le_div_of_nonneg_right hxy ha.le) 1)
    (hH hx hy hxy) (hnn y hy)
    (sub_nonneg.mpr ((div_le_one ha).mpr (hx.2.trans hb)))

/-- Finite products of nonnegative antitone functions are antitone. -/
theorem prod_antitoneOn {F : ι → ℝ → ℝ} {S : Set ℝ}
    (hnn : ∀ i ∈ s, ∀ x ∈ S, 0 ≤ F i x)
    (hanti : ∀ i ∈ s, AntitoneOn (F i) S) :
    AntitoneOn (fun x => ∏ i ∈ s, F i x) S := by
  intro x hx y hy hxy
  exact Finset.prod_le_prod₀ (fun i hi => hnn i hi y hy)
    (fun i hi => hanti i hi hx hy hxy)

variable {root : ι → ℝ} {env : ι → ℝ → ℝ}

theorem separator_prod_bound (hx : 0 ≤ x) (ha : ∀ i ∈ s, 0 < root i)
    (hu : ∀ i ∈ s, 0 ≤ env i x) (hu1 : ∀ i ∈ s, env i x ≤ 1)
    (hxu : ∀ i ∈ s, x * env i x ≤ root i) :
    |∏ i ∈ s, (1 - x / root i) * env i x| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi =>
    separator_bound (ha i hi) hx (hu i hi) (hu1 i hi) (hxu i hi))

theorem separator_prod_zero (hzero : ∀ i ∈ s, env i 0 = 1) :
    (∏ i ∈ s, (1 - 0 / root i) * env i 0) = 1 := by
  exact Finset.prod_eq_one fun i hi => by simp [hzero i hi]

theorem separator_prod_antitoneOn (ha : ∀ i ∈ s, 0 < root i)
    (hb : ∀ i ∈ s, b ≤ root i) (hnn : ∀ i ∈ s, ∀ x ∈ Icc 0 b, 0 ≤ env i x)
    (hanti : ∀ i ∈ s, AntitoneOn (env i) (Icc 0 b)) :
    AntitoneOn (fun x => ∏ i ∈ s, (1 - x / root i) * env i x) (Icc 0 b) := by
  apply prod_antitoneOn (F := fun i x => (1 - x / root i) * env i x)
  · exact fun i hi x hx => separator_nonneg (ha i hi) (hx.2.trans (hb i hi)) (hnn i hi x hx)
  · exact fun i hi => separator_antitoneOn (ha i hi) (hb i hi) (hnn i hi) (hanti i hi)

end Separators
end
end Aperanton.WilsonSignedEdge4D
