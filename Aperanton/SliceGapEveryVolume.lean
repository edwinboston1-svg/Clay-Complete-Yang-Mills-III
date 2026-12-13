/-
  Aperanton/SliceGapEveryVolume.lean -- THE GAP OF THE DATUM OF THE TIME-SLICE FIELDS DOES NOT
  SHRINK WHEN THE SPATIAL TORUS IS DOUBLED: UNIFORMITY OVER THE FINITE TORI.

  Lane A5's datum `SliceFieldDatum4D.sliceDatum C β M ha` exists at every base side `M`, and at the
  base `2^r M` it is the datum on the spatial torus of the physical side `2 · 2^r · M · a_UV`.
  Theorem A at that base gives the gap `(13/80)/(2^r M a_UV)`, which shrinks with the torus.  Here
  the schedule is kept that of the base `M`, and the gap is proved NOT to shrink.

  The mechanism is the doubling law of the kernel, `InterfaceICrit.hdoub`:
  `A(β, N) ≤ 1/80 → A(β, 2N) ≤ 68 A(β, N)²`.  Iterated, in the relative form
  (`dyad_defect_le`):  `68 A(β, 2^r N) ≤ (68 A(β, N))^(2^r)`.  The cluster rate of the big torus is
  `(68 A(β, 2^r N))^(R / (2^r N))`, and the exponent `2^r` cancels the side `2^r` (`rpow_dyad`):
  it is at most `(68 A(β, N))^(R / N)`, the rate of the base.

  What is proved, for every gauge carrier `C`, every schedule `β`, every `M ≠ 0`, `a_UV > 0`, `r`.
   1. `dyad_defect_le`, `cold_dyad` (the second is `W9Walk.lemma_W1` with `aW_le_bar`).
   2. `interfaceStateT_dyad`: the lattice states of the torus `2^r M` satisfy the kernel's `I-STATE`
      AT THE BASE `M`: they cluster at the rate of the defect of the base rung.
   3. `slice_gap_every_volume`: if the rungs of the base `M` are cold along `β`, the datum on the
      torus `2^r M` has `OSHasMassGap` with the gap `(13/80)/(M a_UV)`, the same for every `r`.
   4. `su2_slice_gap_every_volume`: for SU(2) along `lastColdSchedule M`, with no hypothesis.
      `su2_dyad_rung_defect_le`: there the big torus's own rungs have `68 A ≤ (17/20)^(2^r)`.
   5. THE CONTROL: `su2_slice_gap_every_volume_zero_schedule`,
      `su2_slice_trivial_every_volume_zero_schedule`: the same gap statement holds along the zero
      schedule at every `r`, where the datum has no connected correlation across a positive time.

  What is NOT proved.  This is a statement about each finite torus.  There is no single algebra of
  observables across `r` here, so there is no state on the space `ℝ³`, no limit in the spatial
  volume, and no rotation.  No nonzero connected correlation is proved on any torus; by the
  control, the gap statement alone certifies no theory.  The four-dimensional continuum gap is
  not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceGapAlongLastCold
import Aperanton.W9TheoremW

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.SliceGapEveryVolume

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.LastColdCoupling Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.SliceGapAlongLastCold

noncomputable section

/-! ## Part 1. The doublings at one coupling, in the relative form -/

/-- A side at the bar stays at the bar under every number of doublings (`W9Walk.lemma_W1`). -/
theorem cold_dyad {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ) (N : ℕ)
    (h : A β N ≤ 1 / 80) (r : ℕ) : A β (2 ^ r * N) ≤ 1 / 80 :=
  le_trans (W9Walk.lemma_W1 IC β N h r) (W9Walk.aW_le_bar r)

/-- **THE DOUBLINGS IN THE RELATIVE FORM**: `68 A(β, 2^r N) ≤ (68 A(β, N))^(2^r)` for a side at
the bar. -/
theorem dyad_defect_le {A : ℝ → ℕ → ℝ} (IC : InterfaceICrit A) (β : ℝ) (N : ℕ)
    (h : A β N ≤ 1 / 80) (r : ℕ) :
    68 * A β (2 ^ r * N) ≤ (68 * A β N) ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hcold := cold_dyad IC β N h r
    have hd := IC.hdoub β (2 ^ r * N) hcold
    have h0 := IC.hA_nonneg β (2 ^ r * N)
    have h68 : (0 : ℝ) ≤ 68 * A β (2 ^ r * N) := mul_nonneg (by norm_num) h0
    have hside : 2 ^ (r + 1) * N = 2 * (2 ^ r * N) := by ring
    rw [hside]
    calc 68 * A β (2 * (2 ^ r * N))
        ≤ 68 * (68 * A β (2 ^ r * N) ^ 2) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = (68 * A β (2 ^ r * N)) ^ 2 := by ring
      _ ≤ ((68 * A β N) ^ (2 ^ r)) ^ 2 := pow_le_pow_left₀ h68 ih 2
      _ = (68 * A β N) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

/-- **THE EXPONENT `2^r` CANCELS THE SIDE `2^r`.** -/
theorem rpow_dyad {u v : ℝ} (hu : 0 ≤ u) {r : ℕ} (huv : u ≤ v ^ (2 ^ r)) (hv : 0 ≤ v)
    {N : ℕ} (hN : 0 < N) (R : ℕ) :
    u ^ ((R : ℝ) / ((2 ^ r * N : ℕ) : ℝ)) ≤ v ^ ((R : ℝ) / (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : ((2 : ℝ) ^ r) ≠ 0 := by positivity
  have hexp : (0 : ℝ) ≤ (R : ℝ) / ((2 ^ r * N : ℕ) : ℝ) := by positivity
  calc u ^ ((R : ℝ) / ((2 ^ r * N : ℕ) : ℝ))
      ≤ (v ^ (2 ^ r)) ^ ((R : ℝ) / ((2 ^ r * N : ℕ) : ℝ)) := Real.rpow_le_rpow hu huv hexp
    _ = v ^ ((R : ℝ) / (N : ℝ)) := by
        rw [← Real.rpow_natCast v (2 ^ r), ← Real.rpow_mul hv]
        congr 1
        push_cast
        field_simp

/-! ## Part 2. The torus `2^r M` read at the base `M` -/

instance instNeZeroDyad (r M : ℕ) [NeZero M] : NeZero (2 ^ r * M) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero r two_ne_zero) (NeZero.ne M)⟩

lemma rungN_dyad (r M m : ℕ) : rungN (2 ^ r * M) m = 2 ^ r * rungN M m := by
  unfold rungN
  ring

section General

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The constant of lane A5's cluster bound is not negative. -/
lemma Ksup_nonneg' (ha : 0 < a_UV) (x : Obs G M) (m : ℕ) :
    0 ≤ SliceFieldState4D.Ksup ha x m := by
  unfold SliceFieldState4D.Ksup
  split_ifs with hx
  · positivity
  · exact le_rfl

/-- **`I-STATE` OF THE TORUS `2^r M`, AT THE BASE `M`**: the lattice states of the big torus
cluster at the rate of the defect of the base rung. -/
theorem interfaceStateT_dyad (ha : 0 < a_UV) (r : ℕ) :
    InterfaceStateT (swapDefect4D G C.wilsonPlaq) a_UV β M
      (sliceDatum C β (2 ^ r * M) ha) (evLat C β (2 ^ r * M) ha) (SliceFieldState4D.Ksup ha) := by
  refine ⟨fun x hx m R hcold ↦ ?_⟩
  have IC := C.interfaceICrit_swapDefect4D
  have hN : 0 < rungN M m := rungN_pos (NeZero.pos M) m
  have hcold_r : swapDefect4D G C.wilsonPlaq (β m) (rungN (2 ^ r * M) m) ≤ 1 / 80 := by
    rw [rungN_dyad]
    exact cold_dyad IC (β m) (rungN M m) hcold r
  have h := evLat_cluster_Ksup C β (2 ^ r * M) ha hx m R hcold_r
  refine le_trans h ?_
  refine mul_le_mul_of_nonneg_left ?_ (Ksup_nonneg' (2 ^ r * M) ha x m)
  rw [rungN_dyad]
  exact rpow_dyad (mul_nonneg (by norm_num) (IC.hA_nonneg _ _))
    (dyad_defect_le IC (β m) (rungN M m) hcold r)
    (mul_nonneg (by norm_num) (IC.hA_nonneg _ _)) hN R

/-- The representation scheme of the torus `2^r M` at the base `M`. -/
def dyadScheme (ha : 0 < a_UV) (r : ℕ) :
    RepresentationScheme (swapDefect4D G C.wilsonPlaq) a_UV β M where
  l := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
  hl_neBot := (Filter.hyperfilter ℕ).neBot
  hl_atTop := hyperfilter_le_atTop
  datum := sliceDatum C β (2 ^ r * M) ha
  evLat := evLat C β (2 ^ r * M) ha
  Ksup := SliceFieldState4D.Ksup ha
  state := interfaceStateT_dyad C β M ha r
  e1Along := interfaceE1Along_sliceDatum C β (2 ^ r * M) ha (SliceFieldState4D.Ksup ha)
    (fun x _ ↦ ⟨SliceFieldState4D.Ksup ha x 0, fun _ ↦ le_refl _⟩)

/-- The datum of the scheme is lane A5's datum on the torus `2^r M`. -/
theorem dyadScheme_datum (ha : 0 < a_UV) (r : ℕ) :
    (dyadScheme C β M ha r).datum = sliceDatum C β (2 ^ r * M) ha := rfl

/-- **THE GAP DOES NOT SHRINK WITH THE TORUS.**  If the rungs of the base `M` are cold along `β`,
the datum of the time-slice fields on the torus `2^r M` has the gap `(13/80)/(M a_UV)`. -/
theorem slice_gap_every_volume (ha : 0 < a_UV) (r : ℕ)
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    OSHasMassGap (sliceDatum C β (2 ^ r * M) ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  RepresentationScheme.continuum_bridge_of_cold_rungs ha
    (fun b N ↦ (C.interfaceICrit_swapDefect4D).hA_nonneg b N) (NeZero.pos M) hcold
    (dyadScheme C β M ha r)

end General

/-! ## Part 3. SU(2) along the last cold couplings of the base, and the control -/

/-- **FOR SU(2), WITH NO HYPOTHESIS**: along the last cold couplings of the base `M`, the datum
on the torus `2^r M` has the gap `(13/80)/(M a_UV)`, for every `r`. -/
theorem su2_slice_gap_every_volume (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) (r : ℕ) :
    OSHasMassGap (sliceDatum su2GaugeCarrier (lastColdSchedule M) (2 ^ r * M) ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  slice_gap_every_volume su2GaugeCarrier (lastColdSchedule M) M ha r
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)

/-- Along that schedule the rungs of the big torus are colder than the bar:
`68 A ≤ (17/20)^(2^r)`. -/
theorem su2_dyad_rung_defect_le (M : ℕ) [NeZero M] (r m : ℕ) :
    68 * swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (lastColdSchedule M m)
        (rungN (2 ^ r * M) m) ≤ (17 / 20 : ℝ) ^ (2 ^ r) := by
  rw [rungN_dyad]
  have h := dyad_defect_le su2GaugeCarrier.interfaceICrit_swapDefect4D (lastColdSchedule M m)
    (rungN M m) (cold_along_lastColdSchedule (NeZero.pos M) m) r
  rw [bar_along_lastColdSchedule (NeZero.pos M) m] at h
  have e : (68 * (1 / 80) : ℝ) = 17 / 20 := by norm_num
  rw [e] at h
  exact h

/-- THE CONTROL, first half: the same gap statement along the zero schedule, at every `r`. -/
theorem su2_slice_gap_every_volume_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    (r : ℕ) :
    OSHasMassGap (sliceDatum su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  slice_gap_every_volume su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha r
    (fun m ↦ by
      rw [swapDefect4D_beta_zero]
      norm_num)

/-- THE CONTROL, second half: along the zero schedule the datum of every torus carries no
connected correlation across a positive time. -/
theorem su2_slice_trivial_every_volume_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ}
    (ha : 0 < a_UV) (r : ℕ) {x : Obs SU2Group (2 ^ r * M)}
    (hx : x ∈ posAlg SU2Group (2 ^ r * M)) {t : ℝ} (ht : 0 < t) :
    ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha (reflAlg x * transAlg t x) =
      (ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha x) ^ 2 :=
  ev_trivial_of_defect_tendsto_zero su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha
    (by
      simp only [swapDefect4D_beta_zero]
      exact tendsto_const_nhds)
    hx ht

end

end Aperanton.SliceGapEveryVolume

#print axioms Aperanton.SliceGapEveryVolume.dyad_defect_le
#print axioms Aperanton.SliceGapEveryVolume.interfaceStateT_dyad
#print axioms Aperanton.SliceGapEveryVolume.slice_gap_every_volume
#print axioms Aperanton.SliceGapEveryVolume.su2_slice_gap_every_volume
#print axioms Aperanton.SliceGapEveryVolume.su2_dyad_rung_defect_le
#print axioms Aperanton.SliceGapEveryVolume.su2_slice_gap_every_volume_zero_schedule
#print axioms Aperanton.SliceGapEveryVolume.su2_slice_trivial_every_volume_zero_schedule
