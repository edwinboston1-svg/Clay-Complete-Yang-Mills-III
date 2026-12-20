/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.MultiChannelOSReconstruction4D
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Mathlib.MeasureTheory.Measure.Support

/-!
# The finite positive energy threshold of the full field space

For any inhabitant of ClayCompleteYangMills4D the full translation representation determines
the energy law of every vector uniquely. The spectral set is the closed union of the supports.
The Fourier support conditions and a scalar excitation give its least positive energy. This
argument uses neither a separate spectral-measure hypothesis nor a discrete-particle premise.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.ClaySpecVacuumUnique4D Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.MultiChannelOSReconstruction4D

namespace Aperanton.FullEnergySpectrum4D

noncomputable section

private lemma freq_continuous : Continuous xi := by
  have h : Continuous xiVec := continuous_pi fun i ↦ by
    unfold xiVec
    split_ifs <;> fun_prop
  exact toEuc.continuous.comp h

/-- Fubini for the diagonal translation coefficient. -/
lemma pair_characteristic (μ : Measure Spacetime4) [IsFiniteMeasure μ]
    (f : SchwartzMap Spacetime4 ℂ) :
    (∫ x : Spacetime4, f x * ∫ q : Spacetime4,
        Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)) ∂μ) =
      ∫ q : Spacetime4, minkowskiFourier f q ∂μ := by
  simp_rw [← integral_const_mul]
  have hprod : Integrable (Function.uncurry fun (x q : Spacetime4) ↦
      f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ)))
      ((volume : Measure Spacetime4).prod μ) := by
    have hc : Continuous (Function.uncurry fun (x q : Spacetime4) ↦
        f x * Complex.exp (Complex.I * (minkowskiInner4 q x : ℂ))) := by
      unfold Function.uncurry minkowskiInner4
      exact (f.continuous.comp continuous_fst).mul (by fun_prop)
    refine (f.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [integral_integral_swap hprod]
  rfl

/-- Detect every energy outside a closed set by a nonnegative smooth Fourier bump.
    The minus sign in the frequency map fixes the sign of time energy. -/
lemma energy_of_fourier_support (μ : Measure Spacetime4) [IsFiniteMeasure μ]
    {D : Set Spacetime4} {E : Set ℝ} (hE : IsClosed E)
    (hD : ∀ q ∈ D, q 0 ∈ E)
    (hvan : ∀ f : SchwartzMap Spacetime4 ℂ, (∀ q ∈ D, minkowskiFourier f q = 0) →
        (∫ q : Spacetime4, minkowskiFourier f q ∂μ) = 0)
    {p : Spacetime4} (hp : p ∈ μ.support) : p 0 ∈ E := by
  by_contra h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hE.isOpen_compl.mem_nhds h)
  have hπ : 0 < 2 * Real.pi := by positivity
  let ρ := r / (2 * Real.pi)
  have hρ : 0 < ρ := div_pos hr hπ
  let b : ContDiffBump (xi p) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let Y : Spacetime4 → ℝ := fun q ↦ b (xi q)
  have hcont : Continuous Y := b.continuous.comp freq_continuous
  have hone : Y p = 1 := by
    simpa [Y] using b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hi : Integrable Y μ := by
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (b.nonneg' (xi q))]
    exact b.le_one
  obtain ⟨f, hf⟩ := exists_minkowskiFourier_eq (eucBump (xi p) ρ hρ)
  have hfD : ∀ q ∈ D, minkowskiFourier f q = 0 := by
    intro q hq
    rw [hf]
    apply eucBump_far
    have hrq : r ≤ dist (q 0) (p 0) :=
      le_of_not_gt fun lt ↦ (hball (Metric.mem_ball.mpr lt)) (hD q hq)
    have h0 := PiLp.norm_apply_le (xi q - xi p) (0 : Fin 4)
    have he : (xi q - xi p) 0 = -(q 0 - p 0) / (2 * Real.pi) := by
      change xi q 0 - xi p 0 = _
      rw [xi_apply, xi_apply, xiVec_zero, xiVec_zero]
      ring
    rw [he, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hπ] at h0
    rw [Real.dist_eq] at hrq
    rw [dist_eq_norm]
    exact le_trans (div_le_div_of_nonneg_right hrq hπ.le) h0
  have hf' : ∀ q : Spacetime4, minkowskiFourier f q = (Y q : ℂ) := hf
  have hzero := hvan f hfD
  simp_rw [hf'] at hzero
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hzero
  have hae : ∀ᵐ q ∂μ, Y q = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun q ↦ b.nonneg' (xi q)) hi).mp hzero
  have hs : {q | Y q ≠ 0} ∈ 𝓝 p :=
    (isOpen_ne_fun hcont continuous_const).mem_nhds (show Y p ≠ 0 by rw [hone]; exact one_ne_zero)
  exact (Measure.mem_support_iff_forall p |>.mp hp _ hs).ne' (ae_iff.mp hae)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {L : IsCompactConnectedSimpleLieGroup G}
  (Q : ClayCompleteYangMills4D G L)

/-- The actual joint measure of the translations of the full field space. -/
def joint (v : Q.jw1_local_poly.H_full) : Measure Spacetime4 :=
  bochnerMomMeasure Q.jw1_local_poly.U_full Q.jw1_local_poly.hU_full_one
    Q.jw1_local_poly.hU_full_mul Q.jw1_local_poly.hU_full_unitary
    Q.jw1_local_poly.hU_full_trans_cont v

instance joint_finite (v : Q.jw1_local_poly.H_full) : IsFiniteMeasure (joint Q v) := by
  unfold joint
  infer_instance

/-- The energy distribution of a vector, with the convention U(t) = exp(itH). -/
def energyLaw (v : Q.jw1_local_poly.H_full) : Measure ℝ := (joint Q v).map (fun p ↦ p 0)

instance energyLaw_finite (v : Q.jw1_local_poly.H_full) : IsFiniteMeasure (energyLaw Q v) :=
  Measure.isFiniteMeasure_map _ _

theorem energyLaw_spec (v : Q.jw1_local_poly.H_full) :
    (∀ t : ℝ, (∫ E : ℝ, Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) ∂energyLaw Q v) =
      ⟪v, Q.jw1_local_poly.U_full ⟨![t, 0, 0, 0], 1⟩ v⟫_ℂ) ∧
    (energyLaw Q v).real Set.univ = ‖v‖ ^ 2 := by
  have h := bochnerMomMeasure_spec Q.jw1_local_poly.U_full Q.jw1_local_poly.hU_full_one
    Q.jw1_local_poly.hU_full_mul Q.jw1_local_poly.hU_full_unitary
    Q.jw1_local_poly.hU_full_trans_cont v
  constructor
  · intro t
    have hc : Continuous (fun E : ℝ ↦ Complex.exp (Complex.I * ((E * t : ℝ) : ℂ))) := by
      fun_prop
    unfold energyLaw
    rw [integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable,
      ← h.1 ![t, 0, 0, 0]]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [minkowskiInner4]
  · unfold energyLaw Measure.real
    rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ]
    exact h.2

private lemma energyLaw_support (v : Q.jw1_local_poly.H_full) {D : Set Spacetime4} {E : Set ℝ}
    (hE : IsClosed E) (hD : ∀ q ∈ D, q 0 ∈ E)
    (hzero : ∀ f : SchwartzMap Spacetime4 ℂ, (∀ q ∈ D, minkowskiFourier f q = 0) →
      (∫ x : Spacetime4, f x * ⟪v, Q.jw1_local_poly.U_full ⟨x, 1⟩ v⟫_ℂ) = 0) :
    (energyLaw Q v).support ⊆ E := by
  have hvan : ∀ f : SchwartzMap Spacetime4 ℂ, (∀ q ∈ D, minkowskiFourier f q = 0) →
      (∫ q : Spacetime4, minkowskiFourier f q ∂joint Q v) = 0 := by
    intro f hf
    rw [← pair_characteristic]
    have h := (bochnerMomMeasure_spec Q.jw1_local_poly.U_full Q.jw1_local_poly.hU_full_one
      Q.jw1_local_poly.hU_full_mul
      Q.jw1_local_poly.hU_full_unitary Q.jw1_local_poly.hU_full_trans_cont v).1
    unfold joint
    simp_rw [h]
    exact hzero f hf
  refine Measure.support_subset_of_isClosed hE ?_
  change (energyLaw Q v) Eᶜ = 0
  unfold energyLaw
  rw [Measure.map_apply (measurable_pi_apply 0) hE.measurableSet.compl]
  exact measure_mono_null (fun p hp hmem ↦ hp (energy_of_fourier_support (joint Q v)
    hE hD hvan hmem)) Measure.measure_compl_support

theorem energy_support_all (v : Q.jw1_local_poly.H_full) :
    (energyLaw Q v).support ⊆ ({0} : Set ℝ) ∪ Set.Ici Q.jw1_local_poly.Δ_full := by
  refine energyLaw_support Q v (D := VacuumOrMassShell4D Q.jw1_local_poly.Δ_full)
    (isClosed_singleton.union isClosed_Ici) ?_ (Q.jw1_local_poly.hFourier_spec_all_full v v)
  intro p hp
  rcases hp with hp | hp
  · rw [Set.mem_singleton_iff] at hp
    subst p
    exact Or.inl rfl
  · exact Or.inr (le_energy_of_mem_shell Q.jw1_local_poly.hΔ_full_pos hp)

theorem energy_support_perp (v : Q.jw1_local_poly.H_full)
    (hv : ⟪Q.jw1_local_poly.Ω_full, v⟫_ℂ = 0) :
    (energyLaw Q v).support ⊆ Set.Ici Q.jw1_local_poly.Δ_full :=
  energyLaw_support Q v (D := PositiveMassShell4D Q.jw1_local_poly.Δ_full) isClosed_Ici
    (fun _ hp ↦ le_energy_of_mem_shell Q.jw1_local_poly.hΔ_full_pos hp)
    (fun f ↦ Q.jw1_local_poly.hFourier_spec_perp_full v v f hv)

/-- Any finite measure giving the same real-time coefficient is the same energy law. -/
theorem energyLaw_unique (v : Q.jw1_local_poly.H_full) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ t : ℝ, (∫ E : ℝ, Complex.exp (Complex.I * ((E * t : ℝ) : ℂ)) ∂ν) =
      ⟪v, Q.jw1_local_poly.U_full ⟨![t, 0, 0, 0], 1⟩ v⟫_ℂ) :
    ν = energyLaw Q v := by
  apply Measure.ext_of_charFun
  funext t
  have he : ∀ E : ℝ, (t : ℂ) * (E : ℂ) * Complex.I = Complex.I * ((E * t : ℝ) : ℂ) :=
    fun E ↦ by push_cast; ring
  rw [charFun_apply_real, charFun_apply_real]
  simp_rw [he, hν, (energyLaw_spec Q v).1]

theorem energy_vacuum : energyLaw Q Q.jw1_local_poly.Ω_full = Measure.dirac 0 := by
  have h : joint Q Q.jw1_local_poly.Ω_full = Measure.dirac 0 := by
    refine bochnerMomMeasure_ext fun x ↦ ?_
    have hv := (bochnerMomMeasure_spec Q.jw1_local_poly.U_full Q.jw1_local_poly.hU_full_one
      Q.jw1_local_poly.hU_full_mul Q.jw1_local_poly.hU_full_unitary
      Q.jw1_local_poly.hU_full_trans_cont Q.jw1_local_poly.Ω_full).1 x
    unfold joint
    rw [hv, Q.jw1_local_poly.hU_full_vacuum, inner_self_eq_norm_sq_to_K,
      Q.jw1_local_poly.hΩ_full_norm, integral_dirac]
    simp [minkowskiInner4]
  unfold energyLaw
  rw [h]
  exact Measure.map_dirac (f := fun p : Spacetime4 ↦ p 0) (0 : Spacetime4)

/-- Closed union of supports for the time translations on all channels. -/
def energySpectrum : Set ℝ :=
  closure (⋃ v : Q.jw1_local_poly.H_full, (energyLaw Q v).support)

theorem vacuum_in_energySpectrum : (0 : ℝ) ∈ energySpectrum Q := by
  apply subset_closure
  apply Set.mem_iUnion.mpr
  refine ⟨Q.jw1_local_poly.Ω_full, ?_⟩
  rw [energy_vacuum]
  exact (Measure.mem_support_iff_forall 0).mpr fun U hU ↦ by
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

theorem energySpectrum_bound :
    energySpectrum Q ⊆ ({0} : Set ℝ) ∪ Set.Ici Q.jw1_local_poly.Δ_full :=
  closure_minimal (Set.iUnion_subset (energy_support_all Q)) (isClosed_singleton.union isClosed_Ici)

/-- The nonzero scalar excitation has positive energy weight in a bounded interval. -/
theorem bounded_excitation :
    ∃ (v : Q.jw1_local_poly.H_full) (R : ℝ), ⟪Q.jw1_local_poly.Ω_full, v⟫_ℂ = 0 ∧
      Q.jw1_local_poly.Δ_full ≤ R ∧
      0 < energyLaw Q v (Set.Icc Q.jw1_local_poly.Δ_full R) := by
  obtain ⟨_, _, f, _, hv, hn⟩ := Q.jw1_local_poly.hExcited_scalar0pp
  let v := Q.jw1_local_poly.channelState (Q.jw1_local_poly.embedTag .scalar0pp) f
  have hne : energyLaw Q v ≠ 0 := by
    intro hz
    have he := (energyLaw_spec Q v).2
    rw [hz] at he
    have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    simp [Measure.real] at he
    exact hpos.ne' he.symm
  obtain ⟨E, he⟩ := Measure.nonempty_support hne
  have ht : Q.jw1_local_poly.Δ_full ≤ E := energy_support_perp Q v hv he
  have hp := (Measure.mem_support_iff_forall E).mp he (Set.Iio (E + 1))
    (Iio_mem_nhds (by linarith : E < E + 1))
  refine ⟨v, E + 1, hv, by linarith, lt_of_lt_of_le hp ?_⟩
  refine measure_mono_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := energyLaw Q v)] with x hx h
  exact ⟨energy_support_perp Q v hv hx, le_of_lt h⟩

/-- The allowed gaps have a positive, finite maximum. Its endpoint belongs to the
    energy spectrum. No isolated-particle or eigenvalue hypothesis is used. -/
theorem finite_positive_mass :
    ∃ m : ℝ, 0 < m ∧ Q.jw1_local_poly.Δ_full ≤ m ∧
      IsLeast (energySpectrum Q ∩ Set.Ioi 0) m ∧
      IsGreatest {d : ℝ | 0 < d ∧ Disjoint (energySpectrum Q) (Set.Ioo 0 d)} m := by
  obtain ⟨v, R, _, _, hv⟩ := bounded_excitation Q
  obtain ⟨E, hE, hEs⟩ := Measure.nonempty_inter_support_of_pos hv
  have hne : (energySpectrum Q ∩ Set.Ici Q.jw1_local_poly.Δ_full).Nonempty :=
    ⟨E, subset_closure (Set.mem_iUnion.mpr ⟨v, hEs⟩), hE.1⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, IsLeast (energySpectrum Q ∩ Set.Ici Q.jw1_local_poly.Δ_full) m :=
    ⟨_, (isClosed_closure.inter isClosed_Ici).isLeast_csInf hne
      ⟨Q.jw1_local_poly.Δ_full, fun _ hh ↦ hh.2⟩⟩
  have hp : 0 < m := Q.jw1_local_poly.hΔ_full_pos.trans_le hm.1.2
  have hmin : IsLeast (energySpectrum Q ∩ Set.Ioi 0) m := by
    refine ⟨⟨hm.1.1, hp⟩, fun E h ↦ hm.2 ⟨h.1, ?_⟩⟩
    exact (energySpectrum_bound Q h.1).resolve_left (show E ≠ 0 from ne_of_gt h.2)
  refine ⟨m, hp, hm.1.2, hmin, ⟨hp, Set.disjoint_left.mpr ?_⟩, ?_⟩
  · exact fun _ he hd ↦ hd.2.not_ge (hmin.2 ⟨he, hd.1⟩)
  · exact fun _ hd ↦ le_of_not_gt fun hlt ↦
      Set.disjoint_left.mp hd.2 hmin.1.1 ⟨hp, hlt⟩

end
end Aperanton.FullEnergySpectrum4D
