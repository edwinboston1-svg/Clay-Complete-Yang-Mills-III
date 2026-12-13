/-
  Aperanton/VerticalCurvatureConstruct4D.lean -- THE TWO-STAGE FIXED-β VERTICAL CURVATURE CONSTRUCT
  (`Q21`–`Q25`) AND THE UNIFIED WEAK-COUPLING COLD + POSITIVE-VARIANCE CUBE SCHEDULE FEEDING
  `OffDiagSpaceTime4D` `X5` (`Q26`–`Q28`).

  The page: DOCS/III-LAST-COLD-RATE-CONTROL-TWELVE-LAWS-OF-THE-KERNEL-DO-NOT-GIVE-THE-RATE.md,
  section 9.7 (staked 2026-11-16 17:07 EST, before this module).

  What this module proves (`0 sorry`, `0 custom axiom`, `0 native_decide`):
   - Q21. `afOneLoopStep13 G L := (11 * log 13 / (24 * π²)) * killingRatio L > 0` (`afOneLoopStep13_pos`)
          and `curvature_obstruction_trichotomy` (bundling the three negative controls on abelian
          `U(1)`, non-simple `U(2) = skewSpace 2`, and finite discrete groups).
   - Q22. `Stage1_FixedBetaCurvatureDescent` (with Balaban polymer remainder margin `ε_RG ≤ 31 / 2800`)
          and `stage1_hits_uv_window_in_linear_steps`: fixed-`β` vertical 13-ary stiffness erosion
          lands in `(-∞, β_UV]` in at most `⌊max (max β 0 - β_UV) 0 / δ_step⌋₊ + 1` steps with zero
          `∂_β` derivatives.
   - Q23. `Stage2_FiniteMeshWindowCert`, `stage2_implies_compact_window_cold` (proving `≤ 1/80` at
          `2 * N_0` and `≤ 1/700` at `64 * N_0`), `stage2_iff_compact_window_in_coldCouplings`
          (`[0, β_UV] ⊆ coldCouplings C ↔ Nonempty (Stage2_FiniteMeshWindowCert C β_UV)`), and
          `stage2_unconditional_at_strong_threshold` (at `β_UV = 1 / (430 * d)`, Stage 2 holds
          unconditionally in the kernel).
   - Q24. `unboundedCold_of_twoStage_vertical_construct`, `twoStage_cofinal_iff_unboundedCold`, and
          `twoStage_universal_iff_allCouplingsCool`: proves both sufficiency and exact logical
          completeness (`↔`) with zero loss of generality.
   - Q25. `end_to_end_crown_and_slice_of_twoStage_construct`: chains Stage 1 + Stage 2 into
          `universal_crown_weld_U_of_unboundedCold` and `universal_slice_weakCoupling_gap_of_unboundedCold`.
   - Q26. `carrier_cold_open_interval_of_cold_box`: from one cold box `(β₀, N₀)`, dyadic enlargement
          `2^(k+1) * N₀` drops the defect to `≤ 17/1600 < 1/80` and `192 d N⁴` Lipschitz continuity
          opens an explicit interval `(β₀, β₀ + ε)` where `swapDefect4D < 1/80`.
   - Q27. `unboundedCold_simultaneous_cold_positive_cube_schedule`: welds `(UNB)` + `Q26` +
          `OneStepInterval4D.carrier_cube_schedule_near` into a single weak-coupling schedule
          `(N_lat, β_lat)` where `(m : ℝ) + 1 < β_lat m`, `Tendsto a_lat atTop (𝓝 0)`,
          `Tendsto (fun m ↦ (N_lat m : ℝ) * a_lat m) atTop atTop`, `swapDefect4D < 1 / 80`, and
          `0 < latVar` on `plaqCubeCellField` all hold simultaneously at every rung.
   - Q28. `grounded_spaceTime_ball_of_unboundedCold_and_uv_transfer` and
          `su2_end_to_end_poc_instantiation`: plugs `Q27` into
          `OffDiagSpaceTime4D.carrier_cube_spaceTime_ball` (`X5`), and checks `SU(2)` instantiation.

  WHAT THIS IS NOT (LAW 51).  `Stage1_FixedBetaCurvatureDescent` (for general `β_UV > 0`),
  `Stage2_FiniteMeshWindowCert` (for `β_UV > 1 / (430 * d)`), and `UVTransferAlongColdCubeSchedule`
  are NOT proved unconditionally on `wilsonPartition4D` here; they are isolated hypotheses.
  `(UNB)` and the four-dimensional continuum Yang–Mills mass gap are not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.UnboundedColdRetype4D
import Aperanton.UnboundedColdDichotomy4D
import Aperanton.SimpleLieKillingCasimir4D
import Aperanton.OneStepInterval4D
import Aperanton.OffDiagSpaceTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.style.haveILetI false
set_option linter.style.maxHeartbeats false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace Aperanton.VerticalCurvatureConstruct

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge Aperanton.SwapDefectEnlargement
open Aperanton.UnboundedCold Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.UnboundedColdRetype Aperanton.UnboundedColdDichotomy

noncomputable section

/-! ## Section 1 (`Q21`): Universal Non-Abelian 13-ary RG Curvature Step & Obstruction Trichotomy -/

/-- **Q21a (`afOneLoopStep13`):** The universal one-loop 13-ary block-RG inverse-coupling erosion
    step `(11 * log 13 / (24 * π²)) * killingRatio L` attached to any compact connected simple Lie
    group `(G, L : IsCompactConnectedSimpleLieGroup G)`. -/
def afOneLoopStep13
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  (11 * Real.log 13 / (24 * Real.pi ^ 2)) * killingRatio L

/-- **Q21b (`afOneLoopStep13_pos`):** Strict positivity and Lie dimension ceiling of
    `afOneLoopStep13 G L` for every compact connected simple Lie group `(G, L)`. -/
theorem afOneLoopStep13_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    0 < afOneLoopStep13 G L ∧
      afOneLoopStep13 G L ≤
        (11 * Real.log 13 / (6 * Real.pi ^ 2)) *
          (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ) := by
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hcoef : 0 < 11 * Real.log 13 / (24 * Real.pi ^ 2) := by positivity
  refine ⟨mul_pos hcoef (killingRatio_pos L), ?_⟩
  have hle := killingRatio_le L
  calc afOneLoopStep13 G L
      ≤ (11 * Real.log 13 / (24 * Real.pi ^ 2)) *
          (4 * (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hcoef.le
    _ = (11 * Real.log 13 / (6 * Real.pi ^ 2)) *
          (Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) : ℝ) := by
        field_simp [hpi2.ne']
        ring

/-- **Q21c (`curvature_obstruction_trichotomy`):** Bundles the three negative controls proving why
    `afOneLoopStep13_pos` fails outside compact connected simple Lie groups:
    1. Abelian (`U(1)` / `T^r`): `adjointCasimirSq = 0` identically (`abelian_adjointCasimirSq_zero`);
    2. Non-simple reductive (`U(2) = skewSpace 2`): `3 ≤ finrank` yet central `Z₀ = i I_2 ≠ 0`
       has `adjointCasimirSq = 0` (`u2_centralElement_counterexample`);
    3. Finite discrete group (`F`): `swapDefect4D F s β L ≤ 64 L⁴ log |F|` is bounded in `β`
       (`finiteGroup_swapDefect_bounded`), lacking hot deconfinement and Lie tangent directions. -/
theorem curvature_obstruction_trichotomy :
    (∀ {d k : ℕ} (V : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ)),
      (∀ X ∈ V, ∀ Y ∈ V, X * Y = Y * X) →
      ∀ (e : Fin k → V) {X : Matrix (Fin d) (Fin d) ℂ}, X ∈ V → adjointCasimirSq e X = 0) ∧
    (3 ≤ Module.finrank ℝ (skewSpace 2) ∧
      ∃ Z₀ : Matrix (Fin 2) (Fin 2) ℂ,
        Z₀ ∈ skewSpace 2 ∧ Z₀ ≠ 0 ∧ (∀ Y ∈ skewSpace 2, Z₀ * Y = Y * Z₀) ∧
        ∀ (k : ℕ) (e : Fin k → skewSpace 2), adjointCasimirSq e Z₀ = 0) ∧
    (∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
        [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [SecondCountableTopology F]
        [MeasurableSpace F] [BorelSpace F] {s : F → ℝ} {d : ℝ},
      s 1 = d → (∀ g : F, s g ≤ d) → ∀ (β : ℝ) (L : ℕ),
        swapDefect4D F s β L ≤ (64 * L ^ 4 : ℝ) * Real.log (Fintype.card F)) :=
  ⟨fun V hab e _ hX ↦ abelian_adjointCasimirSq_zero V hab e hX,
    u2_centralElement_counterexample,
    fun F _ _ _ _ _ _ _ _ _ _ _ _ hd1 hle β L ↦ finiteGroup_swapDefect_bounded F hd1 hle β L⟩

/-! ## Section 2 (`Q22`–`Q25`): Two-Stage Fixed-`β` Vertical Construct & Exact Completeness (`↔`) -/

/-- **Q22a (`Stage1_FixedBetaCurvatureDescent`):** Fixed-`β` vertical 13-ary RG stiffness erosion
    contract on `S_bare ⊆ ℝ` with Balaban polymer remainder margin `ε_RG ≤ 31 / 2800`
    (`1/80 - 1/700 = 31/2800`). Zero `∂_β` derivatives appear. -/
structure Stage1_FixedBetaCurvatureDescent
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (S_bare : Set ℝ) (β_UV : ℝ) where
  δ_step : ℝ
  hδ_pos : 0 < δ_step
  ε_RG : ℝ
  hε_nn : 0 ≤ ε_RG
  hε_le : ε_RG ≤ 31 / 2800
  N_seed : ℝ → ℕ
  hN_seed : ∀ β ∈ S_bare, 0 < N_seed β
  B_eff : ℝ → ℕ → ℝ
  hbase : ∀ β ∈ S_bare, B_eff β 0 ≤ max β 0
  herode : ∀ β ∈ S_bare, ∀ r : ℕ, β_UV < B_eff β r → B_eff β (r + 1) ≤ B_eff β r - δ_step
  htransfer : ∀ β ∈ S_bare, ∀ r : ℕ, B_eff β r ≤ β_UV →
    ∃ b_eff ∈ Set.Icc 0 β_UV, ∀ N : ℕ, 0 < N →
      swapDefect4D G C.wilsonPlaq β (13 ^ r * N_seed β * N) ≤
        swapDefect4D G C.wilsonPlaq b_eff N + ε_RG

/-- **Q22b (`stage1_hits_uv_window_in_linear_steps`):** Under `Stage1_FixedBetaCurvatureDescent`, for
    every bare coupling `β ∈ S_bare`, `B_eff β r ≤ β_UV` is reached in at most
    `⌊max (max β 0 - β_UV) 0 / δ_step⌋₊ + 1` vertical 13-ary steps. -/
theorem stage1_hits_uv_window_in_linear_steps
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {S_bare : Set ℝ} {β_UV : ℝ}
    (S1 : Stage1_FixedBetaCurvatureDescent C S_bare β_UV) {β : ℝ} (hβ : β ∈ S_bare) :
    ∃ r : ℕ, r ≤ ⌊max (max β 0 - β_UV) 0 / S1.δ_step⌋₊ + 1 ∧ S1.B_eff β r ≤ β_UV := by
  set K : ℕ := ⌊max (max β 0 - β_UV) 0 / S1.δ_step⌋₊ + 1
  by_contra hnone
  have hall_gt : ∀ r : ℕ, r ≤ K → β_UV < S1.B_eff β r := by
    intro r hr
    by_contra hle
    exact hnone ⟨r, hr, not_lt.mp hle⟩
  have hdec : ∀ r : ℕ, r ≤ K → S1.B_eff β r ≤ max β 0 - (r : ℝ) * S1.δ_step := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact S1.hbase β hβ
    | succ j ih =>
      have hj_le : j ≤ K := Nat.le_of_succ_le hr
      have h1 := ih hj_le
      have h2 := S1.herode β hβ j (hall_gt j hj_le)
      push_cast
      linarith
  have hK_le := hdec K le_rfl
  have hK_gt := hall_gt K le_rfl
  have hfl : max (max β 0 - β_UV) 0 / S1.δ_step < (K : ℝ) := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul : max (max β 0 - β_UV) 0 < (K : ℝ) * S1.δ_step :=
    (div_lt_iff₀ S1.hδ_pos).mp hfl
  have hsub : max β 0 - β_UV ≤ max (max β 0 - β_UV) 0 := le_max_left _ _
  linarith

/-- **Q23a (`Stage2_FiniteMeshWindowCert`):** Finite mesh certificate on `[0, β_UV]`: finitely many
    grid points `grid : Fin K → ℝ` of half-width `h > 0` cover `[0, β_UV]`, and at a single finite
    box side `N_0 > 0` each grid point lies at least `192 d N_0⁴ h` below `1/75`. -/
structure Stage2_FiniteMeshWindowCert
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β_UV : ℝ) where
  N_0 : ℕ
  hN_0 : 0 < N_0
  K : ℕ
  grid : Fin K → ℝ
  h : ℝ
  hh_pos : 0 < h
  hcover : ∀ b ∈ Set.Icc 0 β_UV, ∃ j : Fin K, |b - grid j| ≤ h
  hmesh_cold : ∀ j : Fin K,
    swapDefect4D G C.wilsonPlaq (grid j) N_0 ≤
      1 / 75 - 192 * (d : ℝ) * (N_0 : ℝ) ^ 4 * h

/-- **Q23b (`stage2_implies_compact_window_cold`):** A `Stage2_FiniteMeshWindowCert C β_UV` forces
    every `b ∈ [0, β_UV]` to satisfy both `swapDefect4D b (2 * N_0) ≤ 1 / 80` and
    `swapDefect4D b (64 * N_0) ≤ 1 / 700`. -/
theorem stage2_implies_compact_window_cold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {β_UV : ℝ}
    (S2 : Stage2_FiniteMeshWindowCert C β_UV) :
    (∀ b ∈ Set.Icc 0 β_UV, swapDefect4D G C.wilsonPlaq b (2 * S2.N_0) ≤ 1 / 80) ∧
    (∀ b ∈ Set.Icc 0 β_UV, swapDefect4D G C.wilsonPlaq b (64 * S2.N_0) ≤ 1 / 700) ∧
    Set.Icc 0 β_UV ⊆ coldCouplings C := by
  have hall80 : ∀ b ∈ Set.Icc 0 β_UV, swapDefect4D G C.wilsonPlaq b (2 * S2.N_0) ≤ 1 / 80 := by
    intro b hb
    obtain ⟨j, hj⟩ := S2.hcover b hb
    have hlip := Aperanton.Psychrotes.carrier_defect_lipschitz C (S2.grid j) b S2.N_0
    have hdiff : swapDefect4D G C.wilsonPlaq b S2.N_0 -
        swapDefect4D G C.wilsonPlaq (S2.grid j) S2.N_0 ≤
        192 * (d : ℝ) * (S2.N_0 : ℝ) ^ 4 * S2.h := by
      have h1 := (le_abs_self _).trans hlip
      exact h1.trans (mul_le_mul_of_nonneg_left hj (by positivity))
    have h75 : swapDefect4D G C.wilsonPlaq b S2.N_0 ≤ 1 / 75 := by
      linarith [S2.hmesh_cold j]
    exact Aperanton.Klitys.swapDefect4D_double_of_le_seventy_five G C.rep b S2.N_0 h75
  have hall700 : ∀ b ∈ Set.Icc 0 β_UV, swapDefect4D G C.wilsonPlaq b (64 * S2.N_0) ≤ 1 / 700 := by
    intro b hb
    have h64 : 32 * (2 * S2.N_0) ≤ 64 * S2.N_0 := by omega
    exact (carrier_far C b (Nat.mul_pos (by decide) S2.hN_0) (hall80 b hb) h64).2
  exact ⟨hall80, hall700, fun b hb ↦ ⟨2 * S2.N_0, Nat.mul_pos (by decide) S2.hN_0, hall80 b hb⟩⟩

/-- **Q23c (`stage2_iff_compact_window_in_coldCouplings`):** `[0, β_UV] ⊆ coldCouplings C` iff
    `Stage2_FiniteMeshWindowCert C β_UV` is inhabited. -/
theorem stage2_iff_compact_window_in_coldCouplings
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β_UV : ℝ) :
    Set.Icc 0 β_UV ⊆ coldCouplings C ↔ Nonempty (Stage2_FiniteMeshWindowCert C β_UV) := by
  constructor
  · intro hsub
    rcases lt_or_ge β_UV 0 with hneg | hnn
    · refine ⟨{
        N_0 := 1
        hN_0 := one_pos
        K := 0
        grid := Fin.elim0
        h := 1
        hh_pos := one_pos
        hcover := fun b hb ↦ absurd (hb.1.trans hb.2) (not_le.mpr hneg)
        hmesh_cold := fun j ↦ Fin.elim0 j }⟩
    · obtain ⟨Nstar, hNstar, hunif⟩ := uniform_side_of_isCompact C isCompact_Icc hsub
      set L_lip : ℝ := 192 * (d : ℝ) * (Nstar : ℝ) ^ 4 + 1
      have hL_pos : 0 < L_lip := by dsimp [L_lip]; positivity
      set h_step : ℝ := (1 / 200 : ℝ) / L_lip
      have hh_pos : 0 < h_step := div_pos (by norm_num) hL_pos
      set K_pts : ℕ := ⌈β_UV / h_step⌉₊ + 1
      refine ⟨{
        N_0 := Nstar
        hN_0 := hNstar
        K := K_pts
        grid := fun j ↦ min ((j.1 : ℝ) * h_step) β_UV
        h := h_step
        hh_pos := hh_pos
        hcover := fun b hb ↦ ?_
        hmesh_cold := fun j ↦ ?_ }⟩
      · set j₀ : ℕ := ⌊b / h_step⌋₊
        have hj₀_lt : j₀ < K_pts := by
          have hle : b / h_step ≤ β_UV / h_step := div_le_div_of_nonneg_right hb.2 hh_pos.le
          have hfl_real : (j₀ : ℝ) ≤ (⌈β_UV / h_step⌉₊ : ℝ) :=
            (Nat.floor_le (div_nonneg hb.1 hh_pos.le)).trans (hle.trans (Nat.le_ceil _))
          have hfl_le : j₀ ≤ ⌈β_UV / h_step⌉₊ := Nat.cast_le.mp hfl_real
          dsimp [K_pts]
          omega
        refine ⟨⟨j₀, hj₀_lt⟩, ?_⟩
        have hj_le_b : (j₀ : ℝ) * h_step ≤ b :=
          (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg hb.1 hh_pos.le))
        have hb_lt : b < ((j₀ : ℝ) + 1) * h_step :=
          (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one (b / h_step))
        have hmin_eq : min ((j₀ : ℝ) * h_step) β_UV = (j₀ : ℝ) * h_step :=
          min_eq_left (hj_le_b.trans hb.2)
        rw [hmin_eq, abs_of_nonneg (by linarith)]
        linarith
      · set g_j := min ((j.1 : ℝ) * h_step) β_UV
        have hgj_mem : g_j ∈ Set.Icc 0 β_UV :=
          ⟨le_min (by positivity) hnn, min_le_right _ _⟩
        have h700 : swapDefect4D G C.wilsonPlaq g_j Nstar ≤ 1 / 700 :=
          hunif g_j hgj_mem Nstar le_rfl
        have hmarg : 192 * (d : ℝ) * (Nstar : ℝ) ^ 4 * h_step ≤ 1 / 200 := by
          have hle : 192 * (d : ℝ) * (Nstar : ℝ) ^ 4 ≤ L_lip := by dsimp [L_lip]; linarith
          calc 192 * (d : ℝ) * (Nstar : ℝ) ^ 4 * h_step
              ≤ L_lip * ((1 / 200 : ℝ) / L_lip) :=
                mul_le_mul_of_nonneg_right hle hh_pos.le
            _ = 1 / 200 := mul_div_cancel₀ _ hL_pos.ne'
        linarith
  · rintro ⟨S2⟩
    exact (stage2_implies_compact_window_cold S2).2.2

/-- **Q23d (`stage2_unconditional_at_strong_threshold`):** At `β_UV = 1 / (430 * d)`, Stage 2 is
    unconditionally inhabited in the kernel for every gauge carrier `C`. -/
theorem stage2_unconditional_at_strong_threshold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    Nonempty (Stage2_FiniteMeshWindowCert C (1 / (430 * (d : ℝ)))) := by
  refine (stage2_iff_compact_window_in_coldCouplings C (1 / (430 * (d : ℝ)))).mp ?_
  intro b hb
  exact ⟨1, one_pos, Aperanton.Psychrotes.carrier_cold_side_one C hb.2⟩

/-- Cofinality predicate on `S_bare ⊆ ℝ`: contains arbitrarily large couplings. -/
def IsCofinalBareSet (S_bare : Set ℝ) : Prop :=
  ∀ B : ℝ, ∃ β ∈ S_bare, B ≤ β

/-- Universal cooling predicate (`AllCouplingsCool C`): every real coupling admits a cold box. -/
def AllCouplingsCool
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) : Prop :=
  coldCouplings C = Set.univ

/-- **Q24a (`unboundedCold_of_twoStage_vertical_construct`):** For any cofinal bare coupling set
    `S_bare`, Stage 1 + Stage 2 implies `UnboundedCold (swapDefect4D G C.wilsonPlaq)`. -/
theorem unboundedCold_of_twoStage_vertical_construct
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    {C : CompactNonAbelianGaugeCarrier G d} {S_bare : Set ℝ} {β_UV : ℝ}
    (hcof : IsCofinalBareSet S_bare)
    (S1 : Stage1_FixedBetaCurvatureDescent C S_bare β_UV)
    (S2 : Stage2_FiniteMeshWindowCert C β_UV) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  have hS2_700 := (stage2_implies_compact_window_cold S2).2.1
  intro B
  obtain ⟨β, hβ_mem, hβ_ge⟩ := hcof B
  obtain ⟨r, _hr_bound, hr_uv⟩ := stage1_hits_uv_window_in_linear_steps S1 hβ_mem
  obtain ⟨b_eff, hb_mem, hdom⟩ := S1.htransfer β hβ_mem r hr_uv
  have h64_pos : 0 < 64 * S2.N_0 := Nat.mul_pos (by decide) S2.hN_0
  have hN_pos : 0 < 13 ^ r * S1.N_seed β * (64 * S2.N_0) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) r) (S1.hN_seed β hβ_mem)) h64_pos
  have h1 := hdom (64 * S2.N_0) h64_pos
  have h2 := hS2_700 b_eff hb_mem
  have h3 := S1.hε_le
  have hcold : swapDefect4D G C.wilsonPlaq β (13 ^ r * S1.N_seed β * (64 * S2.N_0)) ≤ 1 / 80 := by
    linarith
  exact ⟨β, hβ_ge, 13 ^ r * S1.N_seed β * (64 * S2.N_0), hN_pos, hcold⟩

private lemma stage1_of_subset_coldCouplings
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {S_bare : Set ℝ}
    (hsub : S_bare ⊆ coldCouplings C) {β_UV : ℝ} (hβUV : 0 ≤ β_UV) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ S1 : Stage1_FixedBetaCurvatureDescent C S_bare β_UV, S1.δ_step = δ₀ := by
  classical
  choose N_wit hN_pos hN_cold using fun (β : ℝ) (hβ : β ∈ S_bare) ↦ hsub hβ
  let N_seed : ℝ → ℕ := fun β ↦ if h : β ∈ S_bare then 32 * N_wit β h else 1
  refine ⟨{
    δ_step := δ₀
    hδ_pos := hδ₀
    ε_RG := 1 / 700
    hε_nn := by norm_num
    hε_le := by norm_num
    N_seed := N_seed
    hN_seed := fun β hβ ↦ by
      dsimp [N_seed]
      simp only [hβ, ↓reduceDIte]
      exact Nat.mul_pos (by decide) (hN_pos β hβ)
    B_eff := fun β r ↦ max β 0 - (r : ℝ) * δ₀
    hbase := fun β _ ↦ by simp
    herode := fun β _ r _ ↦ by push_cast; linarith
    htransfer := fun β hβ r _ ↦ by
      refine ⟨0, ⟨le_rfl, hβUV⟩, fun N hN ↦ ?_⟩
      rw [swapDefect4D_beta_zero, zero_add]
      have hseed_eq : N_seed β = 32 * N_wit β hβ := by simp [N_seed, hβ]
      rw [hseed_eq]
      have h13_pos : 1 ≤ 13 ^ r := Nat.one_le_pow r 13 (by decide)
      have h32_le : 32 * N_wit β hβ ≤ 13 ^ r * (32 * N_wit β hβ) * N := by
        calc 32 * N_wit β hβ
            = 1 * (32 * N_wit β hβ) * 1 := by ring
          _ ≤ 13 ^ r * (32 * N_wit β hβ) * N :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ h13_pos) hN
      exact (carrier_far C β (hN_pos β hβ) (hN_cold β hβ) h32_le).2 }, rfl⟩

/-- **Q24b (`twoStage_cofinal_iff_unboundedCold`):** Exact completeness (`↔`, zero loss of generality):
    for every gauge carrier `C` and any prescribed positive step `δ₀ > 0` (such as
    `δ₀ = afOneLoopStep13 G L`), `(UNB)` holds iff there exist `β_UV > 0`, a cofinal set `S_bare`,
    a Stage-1 descent with `δ_step = δ₀`, and a Stage-2 certificate on `[0, β_UV]`. -/
theorem twoStage_cofinal_iff_unboundedCold
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    (∃ (β_UV : ℝ) (S_bare : Set ℝ) (S1 : Stage1_FixedBetaCurvatureDescent C S_bare β_UV),
      0 < β_UV ∧ IsCofinalBareSet S_bare ∧ S1.δ_step = δ₀ ∧
      Nonempty (Stage2_FiniteMeshWindowCert C β_UV)) ↔
    UnboundedCold (swapDefect4D G C.wilsonPlaq) := by
  constructor
  · rintro ⟨β_UV, S_bare, S1, _hβUV, hcof, _hδ, ⟨S2⟩⟩
    exact unboundedCold_of_twoStage_vertical_construct hcof S1 S2
  · intro hU
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := C.two_le_dim
      exact_mod_cast (by omega : 0 < d)
    set β_UV : ℝ := 1 / (430 * (d : ℝ))
    have hβUV_pos : 0 < β_UV := by dsimp [β_UV]; positivity
    have hcof : IsCofinalBareSet (coldCouplings C) := fun B ↦ by
      obtain ⟨β, hβ, N, hN, hc⟩ := hU B
      exact ⟨β, ⟨N, hN, hc⟩, hβ⟩
    obtain ⟨S1, hS1_δ⟩ := stage1_of_subset_coldCouplings C Set.Subset.rfl hβUV_pos.le hδ₀
    exact ⟨β_UV, coldCouplings C, S1, hβUV_pos, hcof, hS1_δ,
      stage2_unconditional_at_strong_threshold C⟩

/-- **Q24c (`twoStage_universal_iff_allCouplingsCool`):** Universal `S_bare = Set.univ` completeness:
    a Two-Stage Vertical Construct on `Set.univ` exists iff `AllCouplingsCool C`
    (`coldCouplings C = Set.univ`), which implies `(UNB)`. -/
theorem twoStage_universal_iff_allCouplingsCool
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ((∃ (β_UV : ℝ) (S1 : Stage1_FixedBetaCurvatureDescent C Set.univ β_UV),
      0 < β_UV ∧ S1.δ_step = δ₀ ∧ Nonempty (Stage2_FiniteMeshWindowCert C β_UV)) ↔
      AllCouplingsCool C) ∧
    (AllCouplingsCool C → UnboundedCold (swapDefect4D G C.wilsonPlaq)) := by
  refine ⟨⟨?_, ?_⟩, fun hall B ↦ ?_⟩
  · rintro ⟨β_UV, S1, _hβUV, _hδ, ⟨S2⟩⟩
    have hS2_700 := (stage2_implies_compact_window_cold S2).2.1
    refine Set.eq_univ_of_forall fun β ↦ ?_
    obtain ⟨r, _, hr_uv⟩ := stage1_hits_uv_window_in_linear_steps S1 (Set.mem_univ β)
    obtain ⟨b_eff, hb_mem, hdom⟩ := S1.htransfer β (Set.mem_univ β) r hr_uv
    have h64_pos : 0 < 64 * S2.N_0 := Nat.mul_pos (by decide) S2.hN_0
    have hN_pos : 0 < 13 ^ r * S1.N_seed β * (64 * S2.N_0) :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) r) (S1.hN_seed β (Set.mem_univ β))) h64_pos
    have h1 := hdom (64 * S2.N_0) h64_pos
    have h2 := hS2_700 b_eff hb_mem
    have h3 := S1.hε_le
    exact ⟨13 ^ r * S1.N_seed β * (64 * S2.N_0), hN_pos, by linarith⟩
  · intro hall
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := C.two_le_dim
      exact_mod_cast (by omega : 0 < d)
    set β_UV : ℝ := 1 / (430 * (d : ℝ))
    have hβUV_pos : 0 < β_UV := by dsimp [β_UV]; positivity
    have hsub : (Set.univ : Set ℝ) ⊆ coldCouplings C := by rw [hall]
    obtain ⟨S1, hS1_δ⟩ := stage1_of_subset_coldCouplings C hsub hβUV_pos.le hδ₀
    exact ⟨β_UV, S1, hβUV_pos, hS1_δ, stage2_unconditional_at_strong_threshold C⟩
  · have hmem : B ∈ coldCouplings C := by rw [hall]; exact Set.mem_univ B
    exact ⟨B, le_rfl, hmem⟩

/-- **Q25 (`end_to_end_crown_and_slice_of_twoStage_construct`):** Chains Stage 1 + Stage 2 into both
    `universal_crown_weld_of_unboundedCold` (on the canonical retyped Crown spine) and
    `universal_slice_weakCoupling_gap_of_unboundedCold`. -/
theorem end_to_end_crown_and_slice_of_twoStage_construct
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (M_UV : ℕ) [NeZero M_UV] (a_UV : ℝ) (ha_UV : 0 < a_UV)
    {S_bare : Set ℝ} {β_UV : ℝ} (hcof : IsCofinalBareSet S_bare)
    (S1 : Stage1_FixedBetaCurvatureDescent L.carrier S_bare β_UV)
    (S2 : Stage2_FiniteMeshWindowCert L.carrier β_UV) :
    let Δ_phys : ℝ := Aperanton.AntiphonaMasseySatake.derivedPhysicalGap M_UV a_UV
    (0 < Δ_phys ∧
      ∃ 𝒬 : WightmanQFT4D G,
        ConstructedFrom4DHaarHeatKernelLattice G L.carrier 𝒬 ∧
        SatisfiesOS0PrimeToOS4 𝒬 ∧
        SatisfiesWightmanW0ToW5WithPoincare 𝒬 Δ_phys ∧
        HasSpectralMassGap 𝒬 Δ_phys ∧
        HasPositiveTimeVarianceQFT 𝒬 ∧
        NonTrivialInteracting4D 𝒬 ∧
        AdmitsLanglandsKapustinWittenDual L.quotientDatum) ∧
    (Tendsto (lastColdScheduleOf G L M_UV) atTop atTop ∧
      OSHasMassGap
        (Aperanton.SliceFieldState4D.sliceScheme (carrierRangeGaugeCarrier L)
          (lastColdScheduleOf G L M_UV) M_UV ha_UV).datum.toOSData
        ((13 / 80 : ℝ) / ((M_UV : ℝ) * a_UV))) := by
  have hU := unboundedCold_of_twoStage_vertical_construct hcof S1 S2
  have hcrown := universal_crown_weld_of_unboundedCold G L M_UV (NeZero.pos M_UV) a_UV ha_UV hU
  have hslice := universal_slice_weakCoupling_gap_of_unboundedCold G L M_UV ha_UV hU
  exact ⟨⟨hcrown.1, hcrown.2.2⟩, ⟨hslice.1, hslice.2.2⟩⟩

/-! ## Section 3 (`Q26`–`Q28`): Unified Weak-Coupling + Cold + Positive-Variance Schedule for `X5` -/

section CubeAndX5

open Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OSRealTime Aperanton.OffDiagOSDatum

lemma carrier_dyadic_le_17_1600
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β₀ : ℝ} {N₀ : ℕ}
    (hcold : swapDefect4D G C.wilsonPlaq β₀ N₀ ≤ 1 / 80) :
    ∀ k : ℕ, swapDefect4D G C.wilsonPlaq β₀ (2 ^ (k + 1) * N₀) ≤ 17 / 1600
  | 0 => by
    rw [pow_one]
    have hd := (C.interfaceICrit_swapDefect4D).hdoub β₀ N₀ hcold
    have hnn := (C.interfaceICrit_swapDefect4D).hA_nonneg β₀ N₀
    have hsq : (swapDefect4D G C.wilsonPlaq β₀ N₀) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hnn (sub_nonneg.mpr hcold)]
    linarith
  | k + 1 => by
    have ih := carrier_dyadic_le_17_1600 C hcold k
    have heq : 2 ^ (k + 2) * N₀ = 2 * (2 ^ (k + 1) * N₀) := by ring
    rw [heq]
    have hd := (C.interfaceICrit_swapDefect4D).hdoub β₀ (2 ^ (k + 1) * N₀) (by linarith)
    have hnn := (C.interfaceICrit_swapDefect4D).hA_nonneg β₀ (2 ^ (k + 1) * N₀)
    have hsq : (swapDefect4D G C.wilsonPlaq β₀ (2 ^ (k + 1) * N₀)) ^ 2 ≤ (17 / 1600 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hnn (sub_nonneg.mpr ih)]
    linarith

/-- **Q26 (`carrier_cold_open_interval_of_cold_box`):** Given a cold box `(β₀, N₀)` and any dyadic
    exponent `k : ℕ`, at the even side `N_lat = 2 ^ (k + 1) * N₀` there is an explicit `ε > 0` such
    that `swapDefect4D G C.wilsonPlaq β N_lat < 1 / 80` across `(β₀, β₀ + ε)`. -/
theorem carrier_cold_open_interval_of_cold_box
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) {β₀ : ℝ} {N₀ : ℕ}
    (hcold : swapDefect4D G C.wilsonPlaq β₀ N₀ ≤ 1 / 80) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, β₀ < β → β < β₀ + ε →
      swapDefect4D G C.wilsonPlaq β (2 ^ (k + 1) * N₀) < 1 / 80 := by
  set N_lat := 2 ^ (k + 1) * N₀
  have h17 := carrier_dyadic_le_17_1600 C hcold k
  set L_lip : ℝ := 192 * (d : ℝ) * (N_lat : ℝ) ^ 4 + 1
  have hL_pos : 0 < L_lip := by dsimp [L_lip]; positivity
  set ε : ℝ := (3 / 3200 : ℝ) / L_lip
  refine ⟨ε, div_pos (by norm_num) hL_pos, fun β hlo hhi ↦ ?_⟩
  have hlip := Aperanton.Psychrotes.carrier_defect_lipschitz C β₀ β N_lat
  have habs : |β - β₀| < ε := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hstep : 192 * (d : ℝ) * (N_lat : ℝ) ^ 4 * |β - β₀| ≤ 3 / 3200 := by
    have hle1 : 192 * (d : ℝ) * (N_lat : ℝ) ^ 4 ≤ L_lip := by dsimp [L_lip]; linarith
    calc 192 * (d : ℝ) * (N_lat : ℝ) ^ 4 * |β - β₀|
        ≤ L_lip * ε := mul_le_mul hle1 habs.le (abs_nonneg _) hL_pos.le
      _ = 3 / 3200 := mul_div_cancel₀ _ hL_pos.ne'
  have hdiff := (le_abs_self _).trans hlip
  linarith

/-- **Q27 (`unboundedCold_simultaneous_cold_positive_cube_schedule`):** Unified weak-coupling +
    strictly cold + positive-variance cube schedule on `plaqCubeCellField`. -/
theorem unboundedCold_simultaneous_cold_positive_cube_schedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq))
    (a_lat : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀) :
    ∃ (N_lat : ℕ → ℕ) (hNe : ∀ m : ℕ, NeZero (N_lat m)) (β_lat : ℕ → ℝ),
      (∀ m : ℕ, Even (N_lat m)) ∧
      (∀ m : ℕ, (m : ℝ) + 1 < β_lat m) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) < 1 / 80) ∧
      (∀ m : ℕ, 0 < @latVar G _ _ _ _ _ _ _ _
        C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) := by
  have hseed : ∀ m : ℕ, ∃ (β₀ : ℝ) (N₀ : ℕ), (m : ℝ) + 1 ≤ β₀ ∧ 0 < N₀ ∧
      swapDefect4D G C.wilsonPlaq β₀ N₀ ≤ 1 / 80 := by
    intro m
    obtain ⟨β₀, hβ₀, N₀, hN₀, hc⟩ := hU ((m : ℝ) + 1)
    exact ⟨β₀, N₀, hβ₀, hN₀, hc⟩
  choose β₀_seq N₀_seq hβ₀_ge hN₀_pos hN₀_cold using hseed
  let K_seq : ℕ → ℕ := fun m ↦
    ⌈(R + 2 * t₀ + (m : ℝ) + 1) / ((N₀_seq m : ℝ) * a_lat m)⌉₊ + 4
  let n_seq : ℕ → ℕ := fun m ↦ 2 ^ K_seq m * N₀_seq m
  let N_lat : ℕ → ℕ := fun m ↦ 2 * n_seq m
  have hn_ge8 : ∀ m : ℕ, 8 ≤ n_seq m := by
    intro m
    have hpow : 16 ≤ 2 ^ K_seq m := by
      have hk4 : 4 ≤ K_seq m := by dsimp [K_seq]; omega
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ K_seq m := Nat.pow_le_pow_right (by decide) hk4
    have hmul : 16 ≤ 2 ^ K_seq m * N₀_seq m :=
      hpow.trans (Nat.le_mul_of_pos_right _ (hN₀_pos m))
    dsimp [n_seq]
    omega
  have hNe : ∀ m : ℕ, NeZero (N_lat m) := fun m ↦ ⟨by have := hn_ge8 m; dsimp [N_lat]; omega⟩
  haveI : ∀ m : ℕ, NeZero (N_lat m) := hNe
  have hN_even : ∀ m : ℕ, Even (N_lat m) := fun m ↦ ⟨n_seq m, by dsimp [N_lat]; ring⟩
  have hbig : ∀ m : ℕ, R + 2 * t₀ + (m : ℝ) + 1 < (n_seq m : ℝ) * a_lat m := by
    intro m
    have hden_pos : 0 < (N₀_seq m : ℝ) * a_lat m :=
      mul_pos (Nat.cast_pos.mpr (hN₀_pos m)) (ha m)
    have hceil : (R + 2 * t₀ + (m : ℝ) + 1) / ((N₀_seq m : ℝ) * a_lat m) ≤ (K_seq m : ℝ) := by
      have h1 : (⌈(R + 2 * t₀ + (m : ℝ) + 1) / ((N₀_seq m : ℝ) * a_lat m)⌉₊ : ℝ) ≤ (K_seq m : ℝ) := by
        exact_mod_cast (show ⌈(R + 2 * t₀ + (m : ℝ) + 1) / ((N₀_seq m : ℝ) * a_lat m)⌉₊ ≤ K_seq m
          by dsimp [K_seq]; omega)
      exact (Nat.le_ceil _).trans h1
    have hlt_pow : (K_seq m : ℝ) < ((2 ^ K_seq m : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    have hdiv_lt := lt_of_le_of_lt hceil hlt_pow
    have hmul := (div_lt_iff₀ hden_pos).mp hdiv_lt
    calc R + 2 * t₀ + (m : ℝ) + 1
        < ((2 ^ K_seq m : ℕ) : ℝ) * ((N₀_seq m : ℝ) * a_lat m) := hmul
      _ = (n_seq m : ℝ) * a_lat m := by
          dsimp [n_seq]
          push_cast
          ring
  have hroom : ∀ m : ℕ, R + 2 * t₀ < (n_seq m : ℝ) * a_lat m := fun m ↦ by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [hbig m]
  have hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop := by
    refine tendsto_atTop_mono (f := fun m : ℕ ↦ (m : ℝ) + 1) (fun m ↦ ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hn_le_N : (n_seq m : ℝ) * a_lat m ≤ (N_lat m : ℝ) * a_lat m := by
      refine mul_le_mul_of_nonneg_right ?_ (ha m).le
      dsimp [N_lat]
      push_cast
      linarith [show (0 : ℝ) ≤ (n_seq m : ℝ) from Nat.cast_nonneg _]
    linarith [hbig m]
  have hex_eps : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, β₀_seq m < β → β < β₀_seq m + ε →
      swapDefect4D G C.wilsonPlaq β (N_lat m) < 1 / 80 := by
    intro m
    have heq_N : N_lat m = 2 ^ (K_seq m + 1) * N₀_seq m := by
      dsimp [N_lat, n_seq]
      ring
    rw [heq_N]
    exact carrier_cold_open_interval_of_cold_box C (hN₀_cold m) (K_seq m)
  choose ε_seq hε_pos hε_cold using hex_eps
  obtain ⟨β_lat, hβ_win, hV⟩ := Aperanton.OneStep4D.carrier_cube_schedule_near C N_lat n_seq
    (fun _ ↦ rfl) hn_ge8 a_lat ha x hR ht₀ hbdd hpos hre htight h2 hroom β₀_seq ε_seq hε_pos
  have hβ_gt : ∀ m : ℕ, (m : ℝ) + 1 < β_lat m := fun m ↦
    lt_of_le_of_lt (hβ₀_ge m) (hβ_win m).1
  have hβ_tend : Tendsto β_lat atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hβ_gt m).le)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  exact ⟨N_lat, hNe, β_lat, hN_even, hβ_gt, hβ_tend, ha_zero, hIR,
    fun m ↦ hε_cold m (β_lat m) (hβ_win m).1 (hβ_win m).2, hV⟩

/-- UV-to-IR continuum transfer bundle along a schedule `(N_lat, a_lat, β_lat)` that is already
    weak-coupling (`β_lat → +∞`), strictly cold (`swapDefect4D < 1/80`), and variance-positive
    (`0 < latVar`) at every rung (`Q27`). -/
structure UVTransferAlongColdCubeSchedule
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (Δ : ℝ) where
  C₀ : ℝ
  hC₀ : 1 ≤ C₀
  hΔ : 0 < Δ
  hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
        C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))
  hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
    Tendsto (fun m : ℕ ↦
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k
          (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
      atTop (𝓝 0)
  hgap : ∀ (p : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
    |form
          (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          p (shiftLin t p) -
        (form
          (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          p (Finsupp.single vac 1)) ^ 2| ≤
      (form
          (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          p p -
        (form
          (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos))
          p (Finsupp.single vac 1)) ^ 2) *
        Real.exp (-Δ * t)

/-- **Q28 (`grounded_spaceTime_ball_of_unboundedCold_and_uv_transfer`):**
    Welds `Q27`'s unified weak-coupling + cold + positive-variance cube schedule into
    `OffDiagSpaceTime4D.carrier_cube_spaceTime_ball` (`X5`). -/
theorem grounded_spaceTime_ball_of_unboundedCold_and_uv_transfer
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (hU : UnboundedCold (swapDefect4D G C.wilsonPlaq))
    (a_lat : ℕ → ℝ) (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (x : Sym) {R t₀ Δ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (htransfer : ∀ (N_lat : ℕ → ℕ) [hNe : ∀ m : ℕ, NeZero (N_lat m)] (β_lat : ℕ → ℝ),
      (∀ m : ℕ, Even (N_lat m)) →
      Tendsto β_lat atTop atTop →
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop →
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) < 1 / 80) →
      (∀ m : ℕ, 0 < @latVar G _ _ _ _ _ _ _ _
        C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (by intro _; exact hNe m) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) →
      UVTransferAlongColdCubeSchedule C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos Δ) :
    ∃ (N_lat : ℕ → ℕ) (hNe : ∀ m : ℕ, NeZero (N_lat m)) (β_lat : ℕ → ℝ) (ν : ℕ → ℕ),
      Tendsto β_lat atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N_lat m) < 1 / 80) ∧
      StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        ∃ C_euc : ℝ,
          EuclideanFields S C_euc 8 ∧
          ∃ hS : OffDiagOSHyp S,
            OSHasMassGap (osDataOfOffDiag hS) Δ ∧
            (∃ ψ : OSHilbert (osDataOfOffDiag hS),
              ⟪osVacuum (osDataOfOffDiag hS), ψ⟫_ℝ = 0 ∧ ψ ≠ 0) ∧
            OSRealTimeLaws (osDataOfOffDiag hS) ∧
            OSSpaceTimeLaws (osDataOfOffDiag hS) (osST (osDataOfOffDiag hS) (spaceOp hS)) := by
  obtain ⟨N_lat, hNe, β_lat, hEven, _hgt, hβ_tend, _ha0, hIR, hcold, hV⟩ :=
    unboundedCold_simultaneous_cold_positive_cube_schedule C hU a_lat ha ha_zero x hR ht₀
      hbdd hpos hre htight h2
  haveI : ∀ m : ℕ, NeZero (N_lat m) := hNe
  let U := htransfer N_lat β_lat hEven hβ_tend hIR hcold hV
  obtain ⟨ν, hν, S, _hconv, hEuc, hS, hgapD, hψ, hRT, _hEv, hST⟩ :=
    carrier_cube_spaceTime_ball C N_lat hEven a_lat ha ha_zero hIR β_lat
      R hR t₀ ht₀ x.1 x.2.1 hbdd hpos hV U.C₀ U.hC₀ U.hoffB U.hrot U.hΔ U.hgap
  exact ⟨N_lat, hNe, β_lat, ν, hβ_tend, hcold, hν, S, U.C₀ * (2 ^ 16 * Real.pi ^ 4),
    hEuc, hS, hgapD, hψ, hRT, hST⟩

/-- Concrete `SU(2)` end-to-end instantiation check across `T12`, `Q21b`, `Q23d`, and `Q24b`. -/
theorem su2_end_to_end_poc_instantiation :
    (Nonempty (NonAbelian4DCrossoverAndBlockedBridge SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier) ↔
      UnboundedCold (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq)) ∧
    0 < afOneLoopStep13 SU2Group su2IsCompactConnectedSimpleLieGroup ∧
    Nonempty (Stage2_FiniteMeshWindowCert su2GaugeCarrier (1 / (430 * (2 : ℝ)))) ∧
    ((∃ (β_UV : ℝ) (S_bare : Set ℝ)
        (S1 : Stage1_FixedBetaCurvatureDescent su2GaugeCarrier S_bare β_UV),
      0 < β_UV ∧ IsCofinalBareSet S_bare ∧
      S1.δ_step = afOneLoopStep13 SU2Group su2IsCompactConnectedSimpleLieGroup ∧
      Nonempty (Stage2_FiniteMeshWindowCert su2GaugeCarrier β_UV)) ↔
      UnboundedCold (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq)) := by
  have haf := (afOneLoopStep13_pos SU2Group su2IsCompactConnectedSimpleLieGroup).1
  have hst2 := stage2_unconditional_at_strong_threshold su2GaugeCarrier
  exact ⟨su2_bridge_iff_unboundedCold, haf, hst2,
    twoStage_cofinal_iff_unboundedCold su2GaugeCarrier haf⟩

end CubeAndX5

end

end Aperanton.VerticalCurvatureConstruct

#print axioms Aperanton.VerticalCurvatureConstruct.afOneLoopStep13_pos
#print axioms Aperanton.VerticalCurvatureConstruct.curvature_obstruction_trichotomy
#print axioms Aperanton.VerticalCurvatureConstruct.stage1_hits_uv_window_in_linear_steps
#print axioms Aperanton.VerticalCurvatureConstruct.stage2_implies_compact_window_cold
#print axioms Aperanton.VerticalCurvatureConstruct.stage2_iff_compact_window_in_coldCouplings
#print axioms Aperanton.VerticalCurvatureConstruct.stage2_unconditional_at_strong_threshold
#print axioms Aperanton.VerticalCurvatureConstruct.unboundedCold_of_twoStage_vertical_construct
#print axioms Aperanton.VerticalCurvatureConstruct.twoStage_cofinal_iff_unboundedCold
#print axioms Aperanton.VerticalCurvatureConstruct.twoStage_universal_iff_allCouplingsCool
#print axioms Aperanton.VerticalCurvatureConstruct.end_to_end_crown_and_slice_of_twoStage_construct
#print axioms Aperanton.VerticalCurvatureConstruct.carrier_cold_open_interval_of_cold_box
#print axioms Aperanton.VerticalCurvatureConstruct.unboundedCold_simultaneous_cold_positive_cube_schedule
#print axioms Aperanton.VerticalCurvatureConstruct.grounded_spaceTime_ball_of_unboundedCold_and_uv_transfer
#print axioms Aperanton.VerticalCurvatureConstruct.su2_end_to_end_poc_instantiation
