/-
  Aperanton/UnboundedColdRetype4D.lean -- THE RETYPED COLD FIELD ON THE CANONICAL SPINE:
  (UNB) EQUALS THE FRONTIER BUNDLE AT EVERY COMPACT CONNECTED SIMPLE LIE GROUP, FEEDS THE CROWN
  WELD AND THE GENUINE WILSON-EXPECTATION `Slice*` CONTINUUM TOWER, AND STRICTLY SEPARATES
  `ColdUnbounded` FROM `ColdWithARate`.

  The page: DOCS/III-LAST-COLD-RATE-CONTROL-TWELVE-LAWS-OF-THE-KERNEL-DO-NOT-GIVE-THE-RATE.md,
  sections 9.1–9.8 (staked before code at 12b07d493d, f95ae19c46, and 149c13e1be).
  With the seven-module in-place spine retype (`T1`–`T9`) applied across `W4RetypedWeld`,
  `ContinuumRungBridge4D`, `LatticeSchwingerO4`, `ClayYangMillsDefs`, `BlockedWitnessTransport`,
  `SpinTelegraphWitness`, and `ClayCrownTheorem`, the proof-of-concept `*U` shadow duplicate
  structures (`DirectRung0WeldU`, `InterfaceRungsOrbit2U`, `WindowedRungsU`,
  `ConstructedFrom4DHaarHeatKernelLatticeU`, `NonAbelian4DCrossoverAndBlockedBridgeU`) are
  withdrawn (dated 2026-11-16, section 9.5 A.6 / 9.7 Commit 2) so the tree carries one canonical
  notion of rate-free orbit (`W4Bridge.DirectRung0Weld`), cold schedule
  (`ContinuumRungBridge4D.ColdUnbounded`), and frontier bundle
  (`ClayYangMillsDefs.NonAbelian4DCrossoverAndBlockedBridge`).

  Contents on the canonical retyped spine:
  - `T10` (`coldUnbounded_of_unboundedCold`, `unboundedCold_of_coldUnbounded`): `Nat.findGreatest`
    schedule extraction from `(UNB)` via the far law (`32 * N`) and zero law alone.
  - `T11` (`carrier_coldUnbounded_iff_unboundedCold`): at every gauge carrier and every base side
    `M > 0`, `(∃ c : ColdUnbounded (swapDefect4D G C.wilsonPlaq), c.M = M) ↔ UnboundedCold ...`.
  - `T12` (`bridge_nonempty_iff_unboundedCold`, `bridge_nonempty_iff_tendsto_lastColdScheduleOf`,
    `su2_bridge_iff_unboundedCold`): at every compact connected simple Lie group `(G, L)`,
    `Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier) ↔ UnboundedCold ...`.
  - `Q9c` (`universal_crown_weld_of_unboundedCold`): chains `(UNB)` directly into the canonical
    `ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld`.
  - `Q9d`–`Q9e` (`universal_slice_weakCoupling_gap_of_unboundedCold`,
    `su2_slice_full_spaceTime_continuum_of_unboundedCold`): `(UNB)` supplies the missing
    `Tendsto (lastColdScheduleOf G L M) atTop atTop` weak-coupling limit on the genuine
    carrier-coupled Wilson-expectation `Slice*` continuum tower (`sliceScheme`, `boxVolCarrier`,
    `su2_spaceTime`).
  - `sqrtAnalyticModel_softLaws_and_strict_separation`: proves in the kernel that `ColdUnbounded`
    is strictly weaker than `ColdWithARate` under all twelve `SoftLaws`, real-analyticity on
    `(0, +∞)`, and global `192 N⁴` Lipschitz continuity.

  WHAT THIS IS NOT (LAW 51).  A proof of `(UNB)` or of the unconditional four-dimensional continuum
  Yang-Mills mass gap.  In `T12` and `Q9c`, the abstract `BlockedContinuumLimitWitness` slot of
  `NonAbelian4DCrossoverAndBlockedBridge` is inhabited by the group-blind
  `SpinTelegraphWitness.spinWitness`; genuine carrier-coupled Wilson expectations live in `Q9d`–`Q9e`
  (`Slice*` continuum tower), `Peristrophe.carrier_plaq_schwinger_limit`, and
  `VerticalCurvatureConstruct4D`'s `Q27`–`Q28` (`OffDiagSpaceTime4D` cube field).
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ClayCrownTheorem
import Aperanton.SpinTelegraphWitness
import Aperanton.SliceBoxFields4D
import Aperanton.SliceSpaceTimeGroup4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.style.maxHeartbeats false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Aperanton.UnboundedColdRetype

open Filter Topology
open scoped RealInnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold

/-! ## `T2` / `T10`. Schedule Extraction From `(UNB)` onto Canonical `ColdUnbounded` -/

/-- Alias for `ColdWithARate.toColdUnbounded`: every cold schedule with a linear rate forgets its
    rate to inhabit `ContinuumRungBridge4D.ColdUnbounded`. -/
def coldUnbounded_of_coldWithARate {A : ℝ → ℕ → ℝ} (c : ColdWithARate A) : ColdUnbounded A :=
  c.toColdUnbounded

/-- The level the schedule of `coldUnbounded_of_unboundedCold` uses at the rung `m`: the largest
`k ≤ m` whose witness side, times `32`, is at most `rungN M m` (`0` when there is none). -/
def schedLevel (N : ℝ → ℕ) (M m : ℕ) : ℕ :=
  Nat.findGreatest (fun k : ℕ ↦ 32 * N (k : ℝ) ≤ rungN M m) m

/-- The schedule: the witness coupling at that level, or `0` where its side is too large. -/
noncomputable def schedCoupling (b : ℝ → ℝ) (N : ℝ → ℕ) (M m : ℕ) : ℝ :=
  if 32 * N (schedLevel N M m : ℝ) ≤ rungN M m then b (schedLevel N M m : ℝ) else 0

/-- **`T10` (`coldUnbounded_of_unboundedCold`):** For every defect function with the far law and the
    zero law, `(UNB)` gives a cold schedule of every base side `M > 0` whose couplings tend to
    infinity. -/
theorem coldUnbounded_of_unboundedCold {A : ℝ → ℕ → ℝ}
    (hfar : ∀ (β : ℝ) (N M : ℕ), 0 < N → A β N ≤ 1 / 80 → 32 * N ≤ M → A β M ≤ 1 / 80)
    (hzero : ∀ N : ℕ, A 0 N ≤ 1 / 80) (hU : UnboundedCold A) {M : ℕ} (hM : 0 < M) :
    ∃ c : ColdUnbounded A, c.M = M := by
  have hU' : ∀ B : ℝ, ∃ β, B ≤ β ∧ ∃ N : ℕ, 0 < N ∧ A β N ≤ 1 / 80 := hU
  choose b hb N hN hc using hU'
  refine ⟨{
    M := M
    hM := hM
    β_cold := schedCoupling b N M
    hβ_tendsto := ?_
    hcold := ?_ }, rfl⟩
  · refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_ge B
    filter_upwards [(tendsto_rungN hM).eventually_ge_atTop (32 * N (K : ℝ)),
      eventually_ge_atTop K] with m hm hKm
    have hspec : 32 * N (schedLevel N M m : ℝ) ≤ rungN M m :=
      Nat.findGreatest_spec (P := fun k : ℕ ↦ 32 * N (k : ℝ) ≤ rungN M m) hKm hm
    have hle : K ≤ schedLevel N M m :=
      Nat.le_findGreatest (P := fun k : ℕ ↦ 32 * N (k : ℝ) ≤ rungN M m) hKm hm
    simp only [schedCoupling, hspec, ↓reduceIte]
    have h1 : (K : ℝ) ≤ (schedLevel N M m : ℝ) := by exact_mod_cast hle
    linarith [hb (schedLevel N M m : ℝ)]
  · intro m
    by_cases h : 32 * N (schedLevel N M m : ℝ) ≤ rungN M m
    · simp only [schedCoupling, h, ↓reduceIte]
      exact hfar _ _ _ (hN _) (hc _) h
    · simp only [schedCoupling, h, ↓reduceIte]
      exact hzero _

/-- Every `ColdUnbounded` schedule gives `(UNB)`. -/
theorem unboundedCold_of_coldUnbounded {A : ℝ → ℕ → ℝ} (c : ColdUnbounded A) :
    UnboundedCold A := by
  intro B
  obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atTop.mp c.hβ_tendsto B)
  exact ⟨c.β_cold m, hm m le_rfl, rungN c.M m, rungN_pos c.hM m, c.hcold m⟩

/-! ## `T11`. Carrier Equivalence Between `ColdUnbounded` and `UnboundedCold` -/

section Carrier

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **`T11` (`carrier_coldUnbounded_iff_unboundedCold`):** At every gauge carrier and every base
    side `M > 0`, a cold schedule of base `M` whose couplings tend to infinity exists iff `(UNB)`. -/
theorem carrier_coldUnbounded_iff_unboundedCold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {M : ℕ} (hM : 0 < M) :
    (∃ c : ColdUnbounded (swapDefect4D G C.wilsonPlaq), c.M = M) ↔
      UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  constructor
  · rintro ⟨c, -⟩
    exact unboundedCold_of_coldUnbounded c
  · intro hU
    refine coldUnbounded_of_unboundedCold (fun β N M' hN h hNM ↦ ?_) (fun N ↦ ?_) hU hM
    · exact (carrier_far C β hN h hNM).2.trans (by norm_num)
    · rw [swapDefect4D_beta_zero]
      norm_num

end Carrier

/-! ## `T12` / `Q8`. Canonical Frontier Bundle Equals `(UNB)` at Every Simple Lie Group -/

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **`T12` (`bridge_nonempty_iff_unboundedCold`):** On the canonical retyped spine, at every
    compact connected simple Lie group `(G, L)`, `NonAbelian4DCrossoverAndBlockedBridge G L.carrier`
    is inhabited iff `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)`.
    *(Law 51: `BlockedContinuumLimitWitness` is inhabited in the backward direction by the
    group-blind `SpinTelegraphWitness.spinWitness`; see `Q9d`–`Q9e` below for the genuine
    carrier-coupled Wilson-expectation `Slice*` continuum tower.)* -/
theorem bridge_nonempty_iff_unboundedCold :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier) ↔
      UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  constructor
  · rintro ⟨B⟩
    exact unboundedCold_of_coldUnbounded B.coldUnb
  · intro hU
    obtain ⟨c, hc⟩ :=
      (carrier_coldUnbounded_iff_unboundedCold G L.carrier (by norm_num : 0 < 2 * 1)).mpr hU
    exact ⟨{
      M_UV := 1
      hM_UV := one_pos
      a_UV := 1
      ha_UV := one_pos
      coldUnb := c
      hcoldM := hc
      hDefect_cont := fun N _ ↦
        Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
      hHot_above := fun m ↦ by
        obtain ⟨b, hb⟩ := exists_hot_threshold_of G L (rungN_pos c.hM m)
        exact ⟨max (c.β_cold m) (b + 1), le_max_left _ _,
          (hb _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))).le⟩
      blockedOfOrbit := fun D hD ↦
        Aperanton.SpinTelegraphWitness.spinWitness G L.carrier 1 one_pos 1 one_pos D.β
          (fun m ↦ by
            have h := D.hbar m
            rw [hD] at h
            exact h) }⟩

/-- **`T12` with `U3` (`bridge_nonempty_iff_tendsto_lastColdScheduleOf`):** The canonical frontier
    bundle is inhabited iff `Tendsto (lastColdScheduleOf G L M) atTop atTop` for any `M > 0`. -/
theorem bridge_nonempty_iff_tendsto_lastColdScheduleOf {M : ℕ} (hM : 0 < M) :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge G L.carrier) ↔
      Tendsto (lastColdScheduleOf G L M) atTop atTop :=
  (bridge_nonempty_iff_unboundedCold G L).trans
    (unboundedCold_iff_tendsto_lastColdScheduleOf G L hM)

end Simple

/-- **`T12` on `SU(2)` (`su2_bridge_iff_unboundedCold`).** -/
theorem su2_bridge_iff_unboundedCold :
    Nonempty (NonAbelian4DCrossoverAndBlockedBridge SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier) ↔
      UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq) :=
  bridge_nonempty_iff_unboundedCold SU2Group su2IsCompactConnectedSimpleLieGroup

/-! ## `Q9c`–`Q9e` & Strict Separation on the Canonical Retyped Spine -/

noncomputable section FullCrownAndSlice

open Aperanton.W4Bridge Aperanton.OSRealTime Aperanton.SliceGapAlongLastCold

/-- **`Q9c` (`universal_crown_weld_of_unboundedCold`):** For every compact connected simple Lie
    group `(G, L)` and any `M_UV > 0`, `a_UV > 0`, `(UNB)` directly instantiates the canonical
    `ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld` to construct `𝒬 : WightmanQFT4D G`
    satisfying `ConstructedFrom4DHaarHeatKernelLattice G L.carrier 𝒬` with derived physical mass gap
    `Δ_phys = (13/80) / (2 * M_UV * a_UV) > 0`.
    *(Law 51: `BlockedContinuumLimitWitness` is filled by `SpinTelegraphWitness.spinWitness`; see
    `Q9d`–`Q9e` below for the genuine Wilson-expectation `Slice*` continuum tower.)* -/
theorem universal_crown_weld_of_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (M_UV : ℕ) (hM_UV : 0 < M_UV) (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    let Δ_phys : ℝ := Aperanton.AntiphonaMasseySatake.derivedPhysicalGap M_UV a_UV
    0 < Δ_phys ∧
    Δ_phys = (13 / 80 : ℝ) / (2 * (M_UV : ℝ) * a_UV) ∧
    ∃ 𝒬 : WightmanQFT4D G,
      ConstructedFrom4DHaarHeatKernelLattice G L.carrier 𝒬 ∧
      SatisfiesOS0PrimeToOS4 𝒬 ∧
      SatisfiesWightmanW0ToW5WithPoincare 𝒬 Δ_phys ∧
      HasSpectralMassGap 𝒬 Δ_phys ∧
      HasPositiveTimeVarianceQFT 𝒬 ∧
      NonTrivialInteracting4D 𝒬 ∧
      AdmitsLanglandsKapustinWittenDual L.quotientDatum := by
  obtain ⟨c, hcM⟩ :=
    (carrier_coldUnbounded_iff_unboundedCold G L.carrier
      (Nat.mul_pos (by decide) hM_UV : 0 < 2 * M_UV)).mpr hU
  let B : NonAbelian4DCrossoverAndBlockedBridge G L.carrier := {
    M_UV := M_UV
    hM_UV := hM_UV
    a_UV := a_UV
    ha_UV := ha_UV
    coldUnb := c
    hcoldM := hcM
    hDefect_cont := fun N _ ↦
      Aperanton.Ekpyrosis.continuous_swapDefect4D G L.carrier.continuous_wilsonPlaq N
    hHot_above := fun m ↦ by
      obtain ⟨b, hb⟩ := exists_hot_threshold_of G L (rungN_pos c.hM m)
      exact ⟨max (c.β_cold m) (b + 1), le_max_left _ _,
        (hb _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))).le⟩
    blockedOfOrbit := fun D hD ↦
      Aperanton.SpinTelegraphWitness.spinWitness G L.carrier M_UV hM_UV a_UV ha_UV D.β
        (fun m ↦ by
          have h := D.hbar m
          rw [hD] at h
          exact h) }
  exact Aperanton.ClayCrownTheorem.yang_mills_4d_retyped_continuum_crown_weld G L B

/-- **`Q9d` (`universal_slice_weakCoupling_gap_of_unboundedCold`):** On the genuine Wilson-expectation
    `SliceFieldState4D` tower, for every compact connected simple Lie group `(G, L)` and every
    `M ≠ 0`, `a_UV > 0`, `(UNB)` yields `Tendsto (lastColdScheduleOf G L M) atTop atTop` together
    with exact bar warmth `= 1/80` and `OSHasMassGap` `(13 / 80) / (M * a_UV)` on `sliceScheme`. -/
theorem universal_slice_weakCoupling_gap_of_unboundedCold
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    (hU : UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)) :
    Tendsto (lastColdScheduleOf G L M) atTop atTop ∧
    (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (lastColdScheduleOf G L M m) (rungN M m) =
      1 / 80) ∧
    OSHasMassGap
      (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
        (lastColdScheduleOf G L M) M ha).datum.toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  ⟨(unboundedCold_iff_tendsto_lastColdScheduleOf G L (NeZero.pos M)).mp hU,
    fun m ↦ lastColdOf_bar G L (rungN_pos (NeZero.pos M) m),
    general_slice_gap_along_lastCold L M ha⟩

lemma su2_lastColdSchedule_eq_of (M : ℕ) :
    Aperanton.SliceGapAlongLastCold.lastColdSchedule M =
      lastColdScheduleOf SU2Group su2IsCompactConnectedSimpleLieGroup M := rfl

open scoped InnerProductSpace in
/-- **`Q9e` (`su2_slice_full_spaceTime_continuum_of_unboundedCold`):** On `SU(2)`, `(UNB)` supplies the
    missing `Tendsto (lastColdSchedule M) atTop atTop` weak-coupling limit flagged in
    `SliceGapAlongLastCold.lean` and `SliceBoxFields4D.lean`, welding weak-coupling divergence to
    both `boxVolCarrier` and the `ℝ × ℝ³` strongly continuous unitary spacetime group `su2_spaceTime`. -/
theorem su2_slice_full_spaceTime_continuum_of_unboundedCold
    (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    (hU : UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)) :
    let β := Aperanton.SliceGapAlongLastCold.lastColdSchedule M
    let 𝔅 := Aperanton.SliceBoxFields4D.boxVolCarrier su2GaugeCarrier β M ha
    let Δ : ℝ := (13 / 80 : ℝ) / ((M : ℝ) * a_UV)
    Tendsto β atTop atTop ∧
    (∀ m : ℕ, swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β m) (rungN M m) = 1 / 80) ∧
    OSHasMassGap 𝔅.osData Δ ∧
    (∀ {ψ : Aperanton.OSRealTime.OSHilbertC 𝔅.osData},
      ⟪Aperanton.OSRealTime.osVacuumC 𝔅.osData, ψ⟫_ℂ = 0 →
      ∀ {z : ℂ}, 0 < z.re →
        ‖Aperanton.OSRealTime.osEvolve 𝔅.osData z ψ‖ ≤ Real.exp (-Δ * z.re) * ‖ψ‖) ∧
    OSHasMassGap (Aperanton.SliceBoxDatum4D.boxDatum su2GaugeCarrier β M ha).toOSData Δ ∧
    (∀ x : Aperanton.OSRealTime.OSHilbertC
        (Aperanton.SliceBoxDatum4D.boxDatum su2GaugeCarrier β M ha).toOSData,
      Continuous fun p : ℝ × (Fin 3 → ℝ) ↦
        Aperanton.SliceSpaceTimeGroup4D.stU su2GaugeCarrier β M ha p.1 p.2 x) := by
  intro β 𝔅 Δ
  have htend : Tendsto β atTop atTop := by
    change Tendsto (Aperanton.SliceGapAlongLastCold.lastColdSchedule M) atTop atTop
    rw [su2_lastColdSchedule_eq_of M]
    exact (unboundedCold_iff_tendsto_lastColdScheduleOf
      SU2Group su2IsCompactConnectedSimpleLieGroup (NeZero.pos M)).mp hU
  have hcap := Aperanton.SliceBoxFields4D.su2_boxVolDatum_capstone M ha
  have hst := Aperanton.SliceSpaceTimeGroup4D.su2_spaceTime M ha
  exact ⟨htend,
    fun m ↦ Aperanton.SliceGapAlongLastCold.bar_along_lastColdSchedule (NeZero.pos M) m,
    hcap.1, hcap.2.2.2.2.2, hst.1, hst.2.2.2.2.2⟩

/-- **Strict separation (`sqrtAnalyticModel_softLaws_and_strict_separation`):** `sqrtAnalyticModel`
    satisfies all twelve `SoftLaws`, real-analyticity at every `β > 0`, and `192 N⁴` Lipschitz
    continuity, inhabits canonical `ContinuumRungBridge4D.ColdUnbounded`, and has
    `IsEmpty (ColdWithARate sqrtAnalyticModel)` — proving in the kernel that `ColdUnbounded` is
    strictly weaker than `ColdWithARate`. -/
theorem sqrtAnalyticModel_softLaws_and_strict_separation :
    Aperanton.LastColdRateControl.SoftLaws sqrtAnalyticModel ∧
    (∀ {β : ℝ}, 0 < β → ∀ N : ℕ, AnalyticAt ℝ (fun b ↦ sqrtAnalyticModel b N) β) ∧
    (∀ (β β' : ℝ) (N : ℕ), |sqrtAnalyticModel β' N - sqrtAnalyticModel β N| ≤
      192 * (N : ℝ) ^ 4 * |β' - β|) ∧
    Nonempty (ColdUnbounded sqrtAnalyticModel) ∧
    IsEmpty (ColdWithARate sqrtAnalyticModel) := by
  refine ⟨softLaws_analyticProfile one_le_sqrtRungScale sqrtRungScale_mono,
    fun hβ N ↦ analyticAt_analyticProfile one_le_sqrtRungScale hβ N,
    abs_analyticProfile_sub_le_192 one_le_sqrtRungScale, ?_, ?_⟩
  · refine ⟨{
      M := 1
      hM := one_pos
      β_cold := fun m ↦ sqrtRungScale (rungN 1 m) / 80
      hβ_tendsto := ?_
      hcold := fun m ↦
        analyticProfile_cold_of_le one_le_sqrtRungScale (rungN_pos one_pos m) le_rfl }⟩
    refine tendsto_atTop.mpr fun B ↦ ?_
    set m₀ : ℕ := ⌈max (80 * B) 0⌉₊ ^ 2 + 1
    refine eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩
    have hlog : Nat.log 13 (rungN 1 m) = m := by
      unfold rungN
      rw [mul_one]
      exact Nat.log_pow (by norm_num) m
    unfold sqrtRungScale
    rw [hlog]
    have hm_sq : (⌈max (80 * B) 0⌉₊ : ℝ) ^ 2 ≤ (m : ℝ) := by
      have : ⌈max (80 * B) 0⌉₊ ^ 2 ≤ m := by dsimp [m₀] at hm; omega
      exact_mod_cast this
    have hsqrt_ge : (⌈max (80 * B) 0⌉₊ : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le hm_sq
    have h80B : 80 * B ≤ (⌈max (80 * B) 0⌉₊ : ℝ) :=
      (le_max_left _ _).trans (Nat.le_ceil _)
    linarith
  · refine ⟨fun c ↦ ?_⟩
    have hlt_scale : ∀ m : ℕ, c.β_cold m < sqrtRungScale (rungN c.M m) := by
      intro m
      by_contra hge
      have hpos : 0 < sqrtRungScale (rungN c.M m) :=
        lt_of_lt_of_le one_pos (one_le_sqrtRungScale _)
      have h1 : 1 ≤ max (c.β_cold m) 0 / sqrtRungScale (rungN c.M m) :=
        (one_le_div hpos).mpr ((not_lt.mp hge).trans (le_max_left _ _))
      have hgt := actrl_gt_bar_of_one_le h1 (rungN_pos c.hM m)
      exact not_lt_of_ge (c.hcold m) hgt
    set L₀ : ℕ := Nat.log 13 c.M + 1
    have hrung_log : ∀ m : ℕ, Nat.log 13 (rungN c.M m) ≤ m + L₀ := by
      intro m
      have hM_lt : c.M < 13 ^ L₀ := Nat.lt_pow_succ_log_self (by decide) c.M
      have hr_lt : rungN c.M m < 13 ^ (m + L₀) := by
        unfold rungN
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left hM_lt (pow_pos (by decide) m)
      exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (rungN_pos c.hM m).ne' hr_lt)
    have hδ2 : 0 < c.δ / 2 := half_pos c.hδ
    set rhs : ℝ := max (2 - c.β_lo) 1 + (c.δ / 2) * (L₀ : ℝ) + 1 / (2 * c.δ)
    set K : ℕ := ⌈rhs / (c.δ / 2)⌉₊ + 1
    have hlin := c.hβ_lin K
    have hlt := hlt_scale K
    unfold sqrtRungScale at hlt
    have hlog_le : (Nat.log 13 (rungN c.M K) : ℝ) ≤ (K : ℝ) + (L₀ : ℝ) := by
      exact_mod_cast hrung_log K
    have hyoung : Real.sqrt ((K : ℝ) + (L₀ : ℝ)) ≤
        (c.δ / 2) * ((K : ℝ) + (L₀ : ℝ)) + 1 / (2 * c.δ) := by
      set s := Real.sqrt ((K : ℝ) + (L₀ : ℝ))
      have hs_sq : s ^ 2 = (K : ℝ) + (L₀ : ℝ) := Real.sq_sqrt (by positivity)
      have hpos : 0 < c.δ := c.hδ
      rw [show (c.δ / 2) * ((K : ℝ) + (L₀ : ℝ)) + 1 / (2 * c.δ) =
        (c.δ ^ 2 * s ^ 2 + 1) / (2 * c.δ) by rw [hs_sq]; field_simp [hpos.ne']]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (c.δ * s - 1)]
    have hsqrt_le : Real.sqrt (Nat.log 13 (rungN c.M K) : ℝ) ≤
        (c.δ / 2) * ((K : ℝ) + (L₀ : ℝ)) + 1 / (2 * c.δ) :=
      (Real.sqrt_le_sqrt hlog_le).trans hyoung
    have hK_ge : rhs / (c.δ / 2) ≤ (K : ℝ) := by
      have h1 : (⌈rhs / (c.δ / 2)⌉₊ : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show ⌈rhs / (c.δ / 2)⌉₊ ≤ K by dsimp [K]; omega)
      exact (Nat.le_ceil _).trans h1
    have hK_mul : rhs ≤ (K : ℝ) * (c.δ / 2) := (div_le_iff₀ hδ2).mp hK_ge
    have h2_sub : 2 - c.β_lo ≤ max (2 - c.β_lo) 1 := le_max_left _ _
    dsimp [rhs] at hK_mul
    linarith

end FullCrownAndSlice

end Aperanton.UnboundedColdRetype

#print axioms Aperanton.UnboundedColdRetype.coldUnbounded_of_coldWithARate
#print axioms Aperanton.UnboundedColdRetype.coldUnbounded_of_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.unboundedCold_of_coldUnbounded
#print axioms Aperanton.UnboundedColdRetype.carrier_coldUnbounded_iff_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.bridge_nonempty_iff_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.bridge_nonempty_iff_tendsto_lastColdScheduleOf
#print axioms Aperanton.UnboundedColdRetype.su2_bridge_iff_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.universal_crown_weld_of_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.universal_slice_weakCoupling_gap_of_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.su2_slice_full_spaceTime_continuum_of_unboundedCold
#print axioms Aperanton.UnboundedColdRetype.sqrtAnalyticModel_softLaws_and_strict_separation
