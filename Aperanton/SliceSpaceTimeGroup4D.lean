/-
  Aperanton/SliceSpaceTimeGroup4D.lean -- THE TRANSLATIONS OF SPACE AND TIME ON THE HILBERT
  SPACE OF THE DATUM OF THE BOX FIELDS: ONE STRONGLY CONTINUOUS UNITARY REPRESENTATION OF `ℝ × ℝ³`
  THAT FIXES THE VACUUM.

  The pieces are `SliceBoxDatum4D` (the unitary group `boxU` of the translations of the space),
  lane A7's real-time evolution `osRealTime`, and `SliceTimeContinuity4D.boxDatum_hcont` (the
  hypothesis under which lane A7's evolution is unitary).  This module puts them together.

  What is proved, for every gauge carrier, every schedule, every `M ≠ 0` and `a_UV > 0`, on the
  complexified Osterwalder-Schrader space of `boxDatum`:
   1. `boxUC s`, the complexified operator of the translation of the space by `s`:
      `norm_boxUC`, `boxUC_zero`, `boxUC_add`, `boxUC_vacuum`, `continuous_boxUC_apply`,
      `boxUC_commute_realTime`.
   2. `stU t s = osRealTime t * boxUC s`: `stU_zero`, `stU_add` (a representation of the group
      `ℝ × ℝ³`), `norm_stU` (by isometries), `stU_mul_neg`, `stU_neg_mul` (each is invertible,
      so unitary), `stU_vacuum`, `continuous_stU_apply` (jointly strongly continuous).
   3. `boxDatum_evolve_gap`: under the gap `Δ`, the evolution `e^{-zH}` contracts the complex
      orthogonal complement of the vacuum at the rate `Δ · Re z`.
   4. `su2_spaceTime`: for SU(2) along the last cold couplings of the base `M`, all of the
      above with the gap `(13/80)/(M a_UV)`, with no hypothesis.

  Scope.  Every statement of items 1 to 3 holds for every schedule, the zero schedule included,
  where the datum is trivial (`su2_boxDatum_trivial_zero_schedule`,
  `su2_volDatum_conn_zero_zero_schedule`): this is a structure, and it certifies no theory.
  NOT proved: the generators and the joint spectrum of the energy and the momenta; the cubic
  group; any rotation; a boost; the fields as operators; a nonzero connected correlation.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceTimeContinuity4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.SliceSpaceTimeGroup4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.ClayYangMillsDefs Aperanton.LastColdCoupling Aperanton.SliceGapAlongLastCold
open Aperanton.SliceGapEveryVolume Aperanton.SliceVolumeDatum4D Aperanton.SliceVolumeSpace4D
open Aperanton.SliceSpaceShift4D Aperanton.SliceBoxDatum4D Aperanton.OSRealTime
open Aperanton.SliceTimeContinuity4D

noncomputable section

section Group

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-! ## Part 1. The translations of the space on the complexified space -/

/-- The complexified operator of the translation of the space by `s`. -/
def boxUC (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    OSHilbertC (boxDatum C β M ha).toOSData →L[ℂ] OSHilbertC (boxDatum C β M ha).toOSData :=
  Cx.map (boxU C β M ha s)

theorem norm_boxUC (ha : 0 < a_UV) (s : Fin 3 → ℝ)
    (x : OSHilbertC (boxDatum C β M ha).toOSData) : ‖boxUC C β M ha s x‖ = ‖x‖ := by
  have h : ‖boxUC C β M ha s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Cx.norm_sq, Cx.norm_sq]
    show ‖boxU C β M ha s x.re‖ ^ 2 + ‖boxU C β M ha s x.im‖ ^ 2 = _
    rw [norm_boxU, norm_boxU]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem boxUC_zero (ha : 0 < a_UV) : boxUC C β M ha 0 = 1 := by
  unfold boxUC
  rw [boxU_zero, Cx.map_one]

theorem boxUC_add (ha : 0 < a_UV) (s s' : Fin 3 → ℝ) :
    boxUC C β M ha (s + s') = boxUC C β M ha s * boxUC C β M ha s' := by
  unfold boxUC
  rw [boxU_add, Cx.map_mul]

theorem boxUC_vacuum (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    boxUC C β M ha s (osVacuumC (boxDatum C β M ha).toOSData) =
      osVacuumC (boxDatum C β M ha).toOSData := by
  show Cx.map (boxU C β M ha s) (Cx.ofReal (osVacuum (boxDatum C β M ha).toOSData)) =
    Cx.ofReal (osVacuum (boxDatum C β M ha).toOSData)
  rw [Cx.map_ofReal, boxU_vacuum]

theorem continuous_boxUC_apply (ha : 0 < a_UV) (x : OSHilbertC (boxDatum C β M ha).toOSData) :
    Continuous fun s : Fin 3 → ℝ ↦ boxUC C β M ha s x := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 := (boxU_continuous C β M ha x.re).tendsto s₀
  have h2 := (boxU_continuous C β M ha x.im).tendsto s₀
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 h2
  have hsum := h1.add h2
  rw [add_zero] at hsum
  show Tendsto (fun s : Fin 3 → ℝ ↦ boxUC C β M ha s x) (𝓝 s₀) (𝓝 (boxUC C β M ha s₀ x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s ↦ norm_nonneg _) (fun s ↦ ?_) hsum
  exact Cx.norm_le_re_add_im (boxUC C β M ha s x - boxUC C β M ha s₀ x)

theorem boxUC_commute_realTime (ha : 0 < a_UV) (s : Fin 3 → ℝ) (t : ℝ) :
    boxUC C β M ha s * osRealTime (boxDatum C β M ha).toOSData t =
      osRealTime (boxDatum C β M ha).toOSData t * boxUC C β M ha s :=
  boxU_commute_osRealTime C β M ha s t

/-! ## Part 2. The group of the translations of space and time -/

/-- **THE OPERATOR OF THE TRANSLATION BY THE TIME `t` AND THE VECTOR `s` OF THE SPACE.** -/
def stU (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ) :
    OSHilbertC (boxDatum C β M ha).toOSData →L[ℂ] OSHilbertC (boxDatum C β M ha).toOSData :=
  osRealTime (boxDatum C β M ha).toOSData t * boxUC C β M ha s

theorem stU_apply (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ)
    (x : OSHilbertC (boxDatum C β M ha).toOSData) :
    stU C β M ha t s x = osRealTime (boxDatum C β M ha).toOSData t (boxUC C β M ha s x) := rfl

theorem stU_zero (ha : 0 < a_UV) : stU C β M ha 0 0 = 1 := by
  unfold stU
  rw [osRealTime_zero _ (boxDatum_hcont C β M ha), boxUC_zero, one_mul]

/-- **A REPRESENTATION OF THE GROUP `ℝ × ℝ³`.** -/
theorem stU_add (ha : 0 < a_UV) (t t' : ℝ) (s s' : Fin 3 → ℝ) :
    stU C β M ha (t + t') (s + s') = stU C β M ha t s * stU C β M ha t' s' := by
  unfold stU
  rw [osRealTime_add, boxUC_add]
  calc osRealTime (boxDatum C β M ha).toOSData t * osRealTime (boxDatum C β M ha).toOSData t' *
        (boxUC C β M ha s * boxUC C β M ha s')
      = osRealTime (boxDatum C β M ha).toOSData t *
          ((osRealTime (boxDatum C β M ha).toOSData t' * boxUC C β M ha s) *
            boxUC C β M ha s') := by simp only [mul_assoc]
    _ = osRealTime (boxDatum C β M ha).toOSData t *
          ((boxUC C β M ha s * osRealTime (boxDatum C β M ha).toOSData t') *
            boxUC C β M ha s') := by rw [boxUC_commute_realTime]
    _ = osRealTime (boxDatum C β M ha).toOSData t * boxUC C β M ha s *
          (osRealTime (boxDatum C β M ha).toOSData t' * boxUC C β M ha s') := by
        simp only [mul_assoc]

/-- **BY ISOMETRIES.** -/
theorem norm_stU (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ)
    (x : OSHilbertC (boxDatum C β M ha).toOSData) : ‖stU C β M ha t s x‖ = ‖x‖ := by
  rw [stU_apply, norm_osRealTime_apply, osRealTime_zero _ (boxDatum_hcont C β M ha)]
  show ‖boxUC C β M ha s x‖ = ‖x‖
  exact norm_boxUC C β M ha s x

theorem stU_mul_neg (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ) :
    stU C β M ha t s * stU C β M ha (-t) (-s) = 1 := by
  rw [← stU_add, add_neg_cancel, add_neg_cancel, stU_zero]

theorem stU_neg_mul (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ) :
    stU C β M ha (-t) (-s) * stU C β M ha t s = 1 := by
  rw [← stU_add, neg_add_cancel, neg_add_cancel, stU_zero]

/-- **IT FIXES THE VACUUM.** -/
theorem stU_vacuum (ha : 0 < a_UV) (t : ℝ) (s : Fin 3 → ℝ) :
    stU C β M ha t s (osVacuumC (boxDatum C β M ha).toOSData) =
      osVacuumC (boxDatum C β M ha).toOSData := by
  rw [stU_apply, boxUC_vacuum, osRealTime_vacuum]

/-- **JOINTLY STRONGLY CONTINUOUS.** -/
theorem continuous_stU_apply (ha : 0 < a_UV) (x : OSHilbertC (boxDatum C β M ha).toOSData) :
    Continuous fun p : ℝ × (Fin 3 → ℝ) ↦ stU C β M ha p.1 p.2 x := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, s₀⟩
  have hW := continuous_boxUC_apply C β M ha x
  have hU := continuous_osRealTime_apply (boxDatum C β M ha).toOSData (boxUC C β M ha s₀ x)
  have h1 : Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦
      ‖boxUC C β M ha p.2 x - boxUC C β M ha s₀ x‖) (𝓝 (t₀, s₀)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
        ‖boxUC C β M ha p.2 x - boxUC C β M ha s₀ x‖ :=
      ((hW.comp continuous_snd).sub continuous_const).norm
    have h := hc.tendsto (t₀, s₀)
    simpa using h
  have h2 : Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦
      ‖osRealTime (boxDatum C β M ha).toOSData p.1 (boxUC C β M ha s₀ x) -
        osRealTime (boxDatum C β M ha).toOSData t₀ (boxUC C β M ha s₀ x)‖)
      (𝓝 (t₀, s₀)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
        ‖osRealTime (boxDatum C β M ha).toOSData p.1 (boxUC C β M ha s₀ x) -
          osRealTime (boxDatum C β M ha).toOSData t₀ (boxUC C β M ha s₀ x)‖ :=
      ((hU.comp continuous_fst).sub continuous_const).norm
    have h := hc.tendsto (t₀, s₀)
    simpa using h
  have hsum := h1.add h2
  rw [add_zero] at hsum
  show Tendsto (fun p : ℝ × (Fin 3 → ℝ) ↦ stU C β M ha p.1 p.2 x) (𝓝 (t₀, s₀))
    (𝓝 (stU C β M ha t₀ s₀ x))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun p ↦ norm_nonneg _) (fun p ↦ ?_) hsum
  have e : stU C β M ha p.1 p.2 x - stU C β M ha t₀ s₀ x =
      osRealTime (boxDatum C β M ha).toOSData p.1
          (boxUC C β M ha p.2 x - boxUC C β M ha s₀ x) +
        (osRealTime (boxDatum C β M ha).toOSData p.1 (boxUC C β M ha s₀ x) -
          osRealTime (boxDatum C β M ha).toOSData t₀ (boxUC C β M ha s₀ x)) := by
    rw [stU_apply, stU_apply, map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  have hle := ContinuousLinearMap.le_opNorm (osRealTime (boxDatum C β M ha).toOSData p.1)
    (boxUC C β M ha p.2 x - boxUC C β M ha s₀ x)
  have h1le := norm_osRealTime_le (boxDatum C β M ha).toOSData p.1
  have hmul := mul_le_mul_of_nonneg_right h1le
    (norm_nonneg (boxUC C β M ha p.2 x - boxUC C β M ha s₀ x))
  rw [one_mul] at hmul
  exact hle.trans hmul

/-! ## Part 3. The gap in complex time -/

/-- **UNDER THE GAP, THE EVOLUTION CONTRACTS THE COMPLEX ORTHOGONAL COMPLEMENT OF THE VACUUM AT
THE RATE `Δ · Re z`.** -/
theorem boxDatum_evolve_gap (ha : 0 < a_UV) {Δ : ℝ}
    (hgap : OSHasMassGap (boxDatum C β M ha).toOSData Δ)
    {x : OSHilbertC (boxDatum C β M ha).toOSData}
    (hx : ⟪osVacuumC (boxDatum C β M ha).toOSData, x⟫_ℂ = 0) {z : ℂ} (hz : 0 < z.re) :
    ‖osEvolve (boxDatum C β M ha).toOSData z x‖ ≤ Real.exp (-Δ * z.re) * ‖x‖ :=
  norm_osEvolve_apply_le_of_gap (boxDatum C β M ha).toOSData
    (fun {t} ht ψ hψ ↦ (hgap.2.1 ht ψ hψ).1) hx hz

end Group

/-! ## Part 4. SU(2) along the last cold couplings of the base -/

/-- **FOR SU(2), WITH NO HYPOTHESIS**: the datum of the box fields along the last cold couplings
of the base `M` has the gap `(13/80)/(M a_UV)`, and the translations of space and time act on
its Hilbert space by a strongly continuous unitary representation of `ℝ × ℝ³` that fixes the
vacuum. -/
theorem su2_spaceTime (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData
        ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) ∧
      stU su2GaugeCarrier (lastColdSchedule M) M ha 0 0 = 1 ∧
      (∀ (t t' : ℝ) (s s' : Fin 3 → ℝ),
        stU su2GaugeCarrier (lastColdSchedule M) M ha (t + t') (s + s') =
          stU su2GaugeCarrier (lastColdSchedule M) M ha t s *
            stU su2GaugeCarrier (lastColdSchedule M) M ha t' s') ∧
      (∀ (t : ℝ) (s : Fin 3 → ℝ)
        (x : OSHilbertC (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData),
        ‖stU su2GaugeCarrier (lastColdSchedule M) M ha t s x‖ = ‖x‖) ∧
      (∀ (t : ℝ) (s : Fin 3 → ℝ),
        stU su2GaugeCarrier (lastColdSchedule M) M ha t s
            (osVacuumC (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData) =
          osVacuumC (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData) ∧
      (∀ x : OSHilbertC (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData,
        Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
          stU su2GaugeCarrier (lastColdSchedule M) M ha p.1 p.2 x) :=
  ⟨su2_boxDatum_gap M ha, stU_zero _ _ M ha, fun t t' s s' ↦ stU_add _ _ M ha t t' s s',
    fun t s x ↦ norm_stU _ _ M ha t s x, fun t s ↦ stU_vacuum _ _ M ha t s,
    fun x ↦ continuous_stU_apply _ _ M ha x⟩

end

end Aperanton.SliceSpaceTimeGroup4D

#print axioms Aperanton.SliceSpaceTimeGroup4D.norm_boxUC
#print axioms Aperanton.SliceSpaceTimeGroup4D.stU_zero
#print axioms Aperanton.SliceSpaceTimeGroup4D.stU_add
#print axioms Aperanton.SliceSpaceTimeGroup4D.norm_stU
#print axioms Aperanton.SliceSpaceTimeGroup4D.stU_mul_neg
#print axioms Aperanton.SliceSpaceTimeGroup4D.stU_vacuum
#print axioms Aperanton.SliceSpaceTimeGroup4D.continuous_stU_apply
#print axioms Aperanton.SliceSpaceTimeGroup4D.boxDatum_evolve_gap
#print axioms Aperanton.SliceSpaceTimeGroup4D.su2_spaceTime
