/-
  Aperanton/UVEntranceTwoLoopMatch4D.lean -- The Two-Loop Schedule of LABELS: the `1 / √u` Drift
  of a Real Recursion, the Label of the Iterated `blockTheory` Record, and the Ball
  `UVTargetDressedBall`, Which Contains the Side Theory of Every Record (`M3`).

  Serves: `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`
  (`ec33e813be`, Row `M3`; read in its sections 11, 17, 20 and 22).
  `W = 0` on classical Gross–Wilczek / Politzer (1973) and Caswell / Jones (1974) universal
  two-loop gauge `β`-function coefficients (`11 / 3` and `34 / 3`, ratio `51 / 121`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.

  ## What this file holds

  - Statements about the two-loop schedule as a sequence of real numbers
    (`twoLoopSchedule_step_drift_telescope` and the private lemmas under it), and the recursion
    `uvCouplingStep` / `uvCouplingSeq` that the labels `β_orth` and `c_rect` of an iterated block
    step obey. The recursion holds the tadpole term `hhStepTadpole` of the block step.
  - `twoLoopSchedule_blockTheoryIter_tube_and_label_bound`: the iterated record that starts from
    Wilson's record on the schedule is in the tube, and its label is within
    `(1 / 2) * min c₁ 1 + Δ₁ / 12` of `twoLoopTargetCenter`, for every group.
  - `UVTargetDressedBall` and `FaithfulUVTargetDressedBall`, and what they contain:
    `dressedRecord_sideTheory_mem_uvTargetDressedBall` (the side theory of EVERY record with the
    carrier's plaquette function, for any target above the floor),
    `wilsonTheory_mem_uvTargetDressedBall_of_any_coupling` (Wilson's theory at every coupling),
    and `not_coldAt_uvTargetDressedBall` (so the ball is cold at no side).
  - `twoLoopSchedule_lands_in_uvTargetDressedBall` and its faithful form: the blocked theory of
    the schedule is in the ball. By the item above this holds for every record, so it says nothing
    about the schedule.

  ## What this file does not prove

  - No bound on a defect. Membership in `DressedUVTube` and in the ball reads labels, and the
    remainders of a record are free (the header of `DressedBlockedTheory4D`). The label bound of
    this file is a statement about real numbers that formulas define.
  - No crossover. No statement here concludes a cold box, and `not_coldAt_uvTargetDressedBall`
    proves that the ball as defined is cold at no side. Row `M4` of the page is not delivered and
    is false over this ball.
  - That the label of the iterated record stays within `1 / 2` of the centre for every group: the
    estimates give `(1 / 2) * min c₁ 1 + Δ₁ / 12`, which is at most `1 / 2` only for `c₁` up to
    about `0.896`.
  - `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/
import Aperanton.DressedBlockedTheory4D
import Aperanton.ColdClassHotWilsonGuard4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.UVEntranceTwoLoopMatch4D

noncomputable section

open Filter Set Topology Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GradedBridgeReduction4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.SymanzikPolymerLatticeReblock4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.DressedBlockedTheory4D

attribute [local instance] instNeZeroDyadicSide

/-! ## Section 1: Two-Loop `-24 - 4 + 6 = -22` Alignment & `twoLoopTargetCenter` (`M3.1`) -/

/-- Exact agreement between `OneLoopBackgroundDetShift4D.oneLoopBetaShift2` and
    `TwoLoopRescaledSchedule4D.oneLoopDyadicStep4D = oneLoopBetaSlope4D G L * Real.log 2`. -/
theorem oneLoopBetaShift2_eq_dyadicStep4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    oneLoopBetaShift2 G L = oneLoopDyadicStep4D G L ∧
    oneLoopBetaShift2 G L =
      ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * Real.log 2 := by
  have h := (oneLoopSlope_and_dyadicStep_pos G L).2.2.2
  refine ⟨?_, ?_⟩
  · unfold oneLoopBetaShift2
    exact h.symm
  · unfold oneLoopBetaShift2
    rw [← h]
    rfl

/-- Exact `SU(2)` alignment (`e015588612`, `M3.4`): two-loop heat-kernel `-24` + constant zero
    modes `-4` + Feynman-gauge `+6` equals `-22 = -6 * (11 / 3)`, matching
    `-(3 / 2) * oneLoopBetaSlope4D SU2Group su2IsCompactConnectedSimpleLieGroup`. -/
theorem su2_twoloop_swap_log_coeff_alignment :
    (-24 - 4 + 6 : ℝ) = -22 ∧
    (-22 : ℝ) = -6 * (11 / 3 : ℝ) ∧
    ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D SU2Group
        su2IsCompactConnectedSimpleLieGroup =
      11 / (6 * Real.pi ^ 2) ∧
    (-24 - 4 + 6 : ℝ) / (8 * Real.pi ^ 2) =
      -(3 / 2 : ℝ) * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D SU2Group
        su2IsCompactConnectedSimpleLieGroup := by
  have hsl := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2.2
  refine ⟨by norm_num, by norm_num, hsl, ?_⟩
  rw [hsl]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
  field_simp [hpi]
  ring

/-- `m`-independent IR target center `twoLoopBetaSchedule G L β_cross 0 0 =
    β_cross + c₁ * (51 / 121) * log(β_cross / c₁)`. -/
def twoLoopTargetCenter
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_cross : ℝ) : ℝ :=
  twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) 0

/-- Explicit step-error constant `8 * c₁ + 16 * max C_rem 0 / c₁²` controlling the `1 / √u`
    telescoping envelope along `twoLoopBetaSchedule`. -/
def twoLoopDriftEnvelopeConst
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (C_rem : ℝ) : ℝ :=
  let c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2

/-- Matched crossover floor `β_cross` above which `twoLoopBetaSchedule G L β_cross 0 m` tracks
    every `m`-step downward RG trajectory within `(1 / 2) * min c₁ 1 ≤ 1 / 2`. -/
def betaCrossMatchedFloor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (C_rem : ℝ) : ℝ :=
  let c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  let M := twoLoopDriftEnvelopeConst G L C_rem
  max (4 * c₁) (c₁ * (2 * M / min c₁ 1) ^ 2)

/-- Combined ultraviolet entrance floor ensuring both `1 / √u` two-loop tracking and
    `betaUVFloor G L + 2 * oneLoopBetaShift2 G L` tube invariance along every iterate. -/
def betaCrossEntranceFloor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  max (betaCrossMatchedFloor G L (cTwoLoopRemUV G L))
    (2 * betaUVFloor G L + 4 * oneLoopBetaShift2 G L)

/-- **M3 (`exists_betaCross_for_target`):**
    Scalar IVT inversion solving `twoLoopTargetCenter G L β_cross = β_target` for every
    `β_target ≥ twoLoopTargetCenter G L β_min` (`β_min ≥ 2 * c₁`). -/
theorem exists_betaCross_for_target
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_min β_target : ℝ} (hmin : 2 * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_min)
    (htgt : twoLoopTargetCenter G L β_min ≤ β_target) :
    ∃ β_cross : ℝ, β_min ≤ β_cross ∧ twoLoopTargetCenter G L β_cross = β_target := by
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hmin_pos : 0 < β_min := by linarith
  have hdiv_ge2 : 2 ≤ β_min / c₁ := (le_div_iff₀ hc₁).mpr hmin
  set b_hi := max β_min β_target
  have hlo_le_hi : β_min ≤ b_hi := le_max_left _ _
  have hhi_div : 2 ≤ b_hi / c₁ :=
    hdiv_ge2.trans (div_le_div_of_nonneg_right hlo_le_hi hc₁.le)
  have hlog_hi_pos : 0 < Real.log (b_hi / c₁) := Real.log_pos (by linarith)
  have hcenter_eq : ∀ x : ℝ, twoLoopTargetCenter G L x =
      x + c₁ * (51 / 121 : ℝ) * Real.log (x / c₁) := fun x ↦ by
    unfold twoLoopTargetCenter twoLoopBetaSchedule
    simp [c₁]
  have hhi_ge : β_target ≤ twoLoopTargetCenter G L b_hi := by
    rw [hcenter_eq]
    have h1 : β_target ≤ b_hi := le_max_right _ _
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (b_hi / c₁) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hlog_hi_pos.le
    linarith
  have hcont : ContinuousOn (twoLoopTargetCenter G L) (Set.Icc β_min b_hi) := by
    have hfun : twoLoopTargetCenter G L =
        fun x ↦ x + c₁ * (51 / 121 : ℝ) * Real.log (x / c₁) :=
      funext hcenter_eq
    rw [hfun]
    refine ContinuousOn.add continuousOn_id
      (continuousOn_const.mul (Real.continuousOn_log.comp
        (continuousOn_id.div_const c₁) fun x hx ↦ ?_))
    exact (div_pos (lt_of_lt_of_le hmin_pos hx.1) hc₁).ne'
  have hmem : β_target ∈ Set.Icc (twoLoopTargetCenter G L β_min)
      (twoLoopTargetCenter G L b_hi) := ⟨htgt, hhi_ge⟩
  obtain ⟨β_cross, h_in, h_eq⟩ := intermediate_value_Icc hlo_le_hi hcont hmem
  exact ⟨β_cross, h_in.1, h_eq⟩

/-! ## Section 2: `UVTargetDressedBall` and What It Contains: Wilson's Theory at Every Coupling
and the Side Theory of Every Record (`M3.2`) -/

/-- **M3/M4 (`UVTargetDressedBall`):**
    Target dressed ball inside `Set (SideTheory G)` around `β_target` at torus side `M₀`.
    Contains **zero** `ColdAt`, `theoryDefect ≤ 1 / 80`, or `swapDefect4D` predicates (`P-M4`),
    and is non-empty for every `β_target ≥ betaUVFloor G L`
    (`bareWilson_mem_uvTargetDressedBall`). -/
def UVTargetDressedBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] :
    Set (GradedBridgeReduction4D.SideTheory G) :=
  { S | ∃ T : DressedUVTheory G M₀,
      T.sideTheory = S ∧
      T.s_plaq = L.carrier.wilsonPlaq ∧
      InDressedUVTube G L T ∧
      |T.β_orth - β_target| ≤ 1 / 2 }

/-- Faithful-carrier companion of `UVTargetDressedBall` (`F : FaithfulGaugeCarrier G d_F`,
    including reducible `Spin(4k)` Dirac spinors `S_+ ⊕ S_-`). -/
def FaithfulUVTargetDressedBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F : FaithfulGaugeCarrier G d_F)
    (β_target : ℝ) (M₀ : ℕ) [NeZero M₀] :
    Set (GradedBridgeReduction4D.SideTheory G) :=
  { S | ∃ T : DressedUVTheory G M₀,
      T.sideTheory = S ∧
      T.s_plaq = F.wilsonPlaq ∧
      InDressedUVTube G L T ∧
      |T.β_orth - β_target| ≤ 1 / 2 }

/-- **M3 (`bareWilson_mem_dressedUVTube`):**
    For every continuous plaquette action `s` and every stiffness `β ≥ betaUVFloor G L`,
    `bareWilsonDressedUV G hs hβ0 M` lies inside `InDressedUVTube G L`. -/
theorem bareWilson_mem_dressedUVTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {s : G → ℝ} (hs : Continuous s) {β : ℝ} (hβ : betaUVFloor G L ≤ β)
    (M : ℕ) [NeZero M] :
    let hβ0 : 0 ≤ β := le_trans (betaUVFloor_ge_four_and_pos G L).2.1.le hβ
    InDressedUVTube G L (bareWilsonDressedUV G hs hβ0 M) := by
  intro hβ0
  obtain ⟨_, hfloor_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < β := lt_of_lt_of_le hfloor_pos hβ
  have hΔ_nn : 0 ≤ cRectGenUV G L := by
    unfold cRectGenUV
    exact (oneLoopBetaShift2_pos G L).1.le
  have hnorm0 : PerturbativeUVDriftCone4D.polymerBanachNorm
      PerturbativeUVDriftCone4D.kappaBanachUV (torusSpan4D (boxFull4D M))
      (fun _ : Finset (Site4D (boxFull4D M)) ↦ (0 : ℝ)) = 0 := by
    unfold PerturbativeUVDriftCone4D.polymerBanachNorm
    simp
  have hnorm0_h : PerturbativeUVDriftCone4D.polymerBanachNorm
      PerturbativeUVDriftCone4D.kappaBanachUV (torusSpan4D (boxHalf4D M))
      (fun _ : Finset (Site4D (boxHalf4D M)) ↦ (0 : ℝ)) = 0 := by
    unfold PerturbativeUVDriftCone4D.polymerBanachNorm
    simp
  refine ⟨⟨hβ, ?_, ?_⟩, ⟨hβ, ?_, ?_⟩, fun _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · change |(0 : ℝ)| ≤ 4 * cRectGenUV G L / β
    rw [abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hΔ_nn) hβ_pos.le
  · change PerturbativeUVDriftCone4D.polymerBanachNorm PerturbativeUVDriftCone4D.kappaBanachUV
      (torusSpan4D (boxFull4D M)) (fun _ ↦ 0) ≤ _
    rw [hnorm0]
    positivity
  · change |(0 : ℝ)| ≤ 4 * cRectGenUV G L / β
    rw [abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hΔ_nn) hβ_pos.le
  · change PerturbativeUVDriftCone4D.polymerBanachNorm PerturbativeUVDriftCone4D.kappaBanachUV
      (torusSpan4D (boxHalf4D M)) (fun _ ↦ 0) ≤ _
    rw [hnorm0_h]
    positivity
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · change |(0 : ℝ) - 0| ≤ _
    rw [sub_self, abs_zero]
    positivity

/-- Explicit non-emptiness check (`P-M4`): for every `β_target ≥ betaUVFloor G L` (`≫ 1 / 36`),
    `UVTargetDressedBall G L β_target M₀` contains
    `wilsonTheory G L.carrier.continuous_wilsonPlaq β_target`. -/
theorem bareWilson_mem_uvTargetDressedBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβ : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀] :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_target ∈
      UVTargetDressedBall G L β_target M₀ := by
  have hβ0 : 0 ≤ β_target := le_trans (betaUVFloor_ge_four_and_pos G L).2.1.le hβ
  refine ⟨bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ0 M₀, rfl, rfl,
    bareWilson_mem_dressedUVTube G L L.carrier.continuous_wilsonPlaq hβ M₀, ?_⟩
  change |β_target - β_target| ≤ 1 / 2
  rw [sub_self, abs_zero]
  norm_num

/-- Wilson's weight at the coupling `β_bare` is `exp k` times the dressed weight at the coupling
    `β_orth` with no rectangle term, no patch term, no long polymer, and the remainder
    `wilsonAction4D s (β_bare - β_orth) - k`. -/
private theorem wilsonDensity_eq_dressed {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β_bare β_orth k : ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s β_bare U =
      Real.exp k * dressedBoltzmann4D s (β_orth - 8 * 0) 0
        (fun U' ↦ DressedDobrushinColdBase4D.localPatchAction4D
            (fun _ : DressedDobrushinColdBase4D.PatchLinkIdx 2 → G ↦ β_orth * 0 + 0) U' +
          pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) U' +
          (wilsonAction4D s (β_bare - β_orth) U' - k)) U + 0 := by
  unfold dressedBoltzmann4D symanzikPolymerTilt DressedDobrushinColdBase4D.localPatchAction4D
    pinnedLongPolymerAction4D wilsonBoltzmann4D wilsonAction4D
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, Finset.sum_const_zero,
    ← Real.exp_add]
  congr 1
  ring

/-- The same with the constant written as a square, the form of the full box. -/
private theorem wilsonDensity_eq_dressed_sq {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β_bare β_orth a : ℝ) (V : Link4D N → G) :
    wilsonBoltzmann4D s β_bare V =
      Real.exp a ^ 2 * dressedBoltzmann4D s (β_orth - 8 * 0) 0
        (fun V' ↦ DressedDobrushinColdBase4D.localPatchAction4D
            (fun _ : DressedDobrushinColdBase4D.PatchLinkIdx 2 → G ↦ β_orth * 0 + 0) V' +
          pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) V' +
          (wilsonAction4D s (β_bare - β_orth) V' - (a + a))) V + 0 := by
  rw [sq, ← Real.exp_add]
  exact wilsonDensity_eq_dressed s β_bare β_orth (a + a) V

/-- The Wilson action is continuous in the configuration. -/
private theorem continuous_wilsonAction4D_at {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (δ : ℝ) :
    Continuous (wilsonAction4D (N := N) s δ) :=
  continuous_const.mul
    (continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p))

/-- The polymer norm of the zero activity is zero. -/
private theorem polymerBanachNorm_zero_activity {ι : Type*} [Fintype ι] (κ : ℝ)
    (size : ι → ℕ) :
    PerturbativeUVDriftCone4D.polymerBanachNorm κ size (fun _ ↦ (0 : ℝ)) = 0 := by
  unfold PerturbativeUVDriftCone4D.polymerBanachNorm
  simp

/-- The Wilson action of the vacuum configuration on the half box of side `M`. -/
private noncomputable def wilsonVacAct {G : Type*} [Group G] (s : G → ℝ) (δ : ℝ) (M : ℕ)
    [NeZero M] : ℝ :=
  wilsonAction4D (N := boxHalf4D M) s δ (fun _ ↦ (1 : G))

/-- Wilson's theory at the coupling `β_bare`, as a dressed record with the label `β_orth`: no
    rectangle term, no patch term, no long polymer, no large-field part; the difference of the
    two couplings is in `z_half` and in the two remainders. -/
private noncomputable def wilsonAsDressed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {β_bare : ℝ} (hβ : 0 ≤ β_bare) (β_orth : ℝ)
    (M : ℕ) [NeZero M] : DressedUVTheory G M where
  sideTheory := GradedBridgeReduction4D.wilsonTheory G hs β_bare
  β_orth := β_orth
  c_rect := 0
  Φ_cl := fun _ ↦ 0
  Φ_loc := fun _ ↦ 0
  W_pin_h := fun _ _ ↦ 0
  W_pin_f := fun _ _ ↦ 0
  K_poly_h := fun _ ↦ 0
  K_poly := fun _ ↦ 0
  hΦ_cl_cont := continuous_const
  hΦ_cl_vac := rfl
  hΦ_cont := continuous_const
  hW_h_cont := fun _ ↦ continuous_const
  hW_f_cont := fun _ ↦ continuous_const
  hW_h_long := fun _ _ _ ↦ rfl
  hW_f_long := fun _ _ _ ↦ rfl
  hW_h_pinned := fun _ _ _ ↦ rfl
  hW_f_pinned := fun _ _ _ ↦ rfl
  hK_h_nonneg := fun _ ↦ le_rfl
  hK_h_pinned := fun _ _ ↦ rfl
  hW_h_le_K := fun _ _ ↦ by simp
  hK_nonneg := fun _ ↦ le_rfl
  hK_pinned := fun _ _ ↦ rfl
  hW_f_le_K := fun _ _ ↦ by simp
  s_plaq := s
  hs_cont := hs
  β_bare := β_bare
  hβ_bare := hβ
  sharpnesses := []
  hsharp_pos := by intro _ h; cases h
  hpush := rfl
  hside_pos := fun _ _ ↦ ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _⟩
  z_half := Real.exp (wilsonVacAct s (β_bare - β_orth) M)
  hz_half_pos := Real.exp_pos _
  R_wrap_h := fun U ↦ wilsonAction4D s (β_bare - β_orth) U - wilsonVacAct s (β_bare - β_orth) M
  R_wrap_f := fun V ↦ wilsonAction4D s (β_bare - β_orth) V -
    (wilsonVacAct s (β_bare - β_orth) M + wilsonVacAct s (β_bare - β_orth) M)
  E_lf_h := fun _ ↦ 0
  E_lf_f := fun _ ↦ 0
  hR_h_cont := (continuous_wilsonAction4D_at hs _).sub continuous_const
  hR_f_cont := (continuous_wilsonAction4D_at hs _).sub continuous_const
  hE_h_cont := continuous_const
  hE_f_cont := continuous_const
  hE_h_nonneg := fun _ ↦ le_rfl
  hE_f_nonneg := fun _ ↦ le_rfl
  hR_h_vac := by
    change wilsonAction4D s (β_bare - β_orth) (fun _ ↦ (1 : G)) -
      wilsonVacAct s (β_bare - β_orth) M = 0
    unfold wilsonVacAct
    exact sub_self _
  hdensity_half := fun U ↦ by
    change wilsonBoltzmann4D s β_bare U = _
    exact wilsonDensity_eq_dressed s β_bare β_orth (wilsonVacAct s (β_bare - β_orth) M) U
  hdensity_full := fun V ↦ by
    change wilsonBoltzmann4D s β_bare V = _
    exact wilsonDensity_eq_dressed_sq s β_bare β_orth (wilsonVacAct s (β_bare - β_orth) M) V

/-- A record whose label `β_orth` is above the floor and whose rectangle coefficient, polymer
    bounds and patch potential are zero is in the tube.  The tube reads these five fields of the
    record and no other. -/
private theorem inDressedUVTube_of_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    (T : DressedUVTheory G M) (hβ : betaUVFloor G L ≤ T.β_orth)
    (hc : T.c_rect = 0) (hK : T.K_poly = fun _ ↦ 0) (hKh : T.K_poly_h = fun _ ↦ 0)
    (hΦ : T.Φ_loc = fun _ ↦ 0) :
    InDressedUVTube G L T := by
  obtain ⟨_, hfloor_pos, hCkp_pos⟩ := betaUVFloor_ge_four_and_pos G L
  have hβ_pos : 0 < T.β_orth := lt_of_lt_of_le hfloor_pos hβ
  have hΔ_nn : 0 ≤ cRectGenUV G L := by
    unfold cRectGenUV
    exact (oneLoopBetaShift2_pos G L).1.le
  have hrect : |(0 : ℝ)| ≤ 4 * cRectGenUV G L / T.β_orth := by
    rw [abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) hΔ_nn) hβ_pos.le
  have h2 : (0 : ℝ) ≤ 2 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  have h4 : (0 : ℝ) ≤ 4 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  have h8 : (0 : ℝ) ≤ 8 * cKpUV G L * Real.exp (-(cLfUV * betaUVFloor G L)) :=
    mul_nonneg (mul_nonneg (by norm_num) hCkp_pos.le) (Real.exp_pos _).le
  unfold InDressedUVTube
  rw [hc, hK, hKh, hΦ]
  refine ⟨⟨hβ, hrect, ?_⟩, ⟨hβ, hrect, ?_⟩, ?_, ?_⟩
  · exact (polymerBanachNorm_zero_activity _ _).le.trans h2
  · exact (polymerBanachNorm_zero_activity _ _).le.trans h2
  · intro p
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact h4
  · intro s ω g g'
    change |(0 : ℝ) - 0| ≤ _
    rw [sub_self, abs_zero]
    exact h8

/-- The ball around `β_target` contains Wilson's theory at every coupling: the record
    `wilsonAsDressed` carries the label `β_target` whatever the coupling `β`. -/
theorem wilsonTheory_mem_uvTargetDressedBall_of_any_coupling
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    {β : ℝ} (hβ : 0 ≤ β) :
    GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈
      UVTargetDressedBall G L β_target M₀ := by
  refine ⟨wilsonAsDressed L.carrier.continuous_wilsonPlaq hβ β_target M₀, rfl, rfl, ?_, ?_⟩
  · exact inDressedUVTube_of_zero L _ hβt rfl rfl rfl rfl
  · change |β_target - β_target| ≤ 1 / 2
    rw [sub_self, abs_zero]
    norm_num

/-- The ball is cold at no side, by the guard `ColdClassHotWilsonGuard4D`. -/
theorem not_coldAt_uvTargetDressedBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) (M₀ : ℕ) [NeZero M₀]
    (M : ℕ) [NeZero M] :
    ¬ GradedBridgeReduction4D.ColdAt G (UVTargetDressedBall G L β_target M₀) M :=
  ColdClassHotWilsonGuard4D.not_coldAt_of_forall_wilsonTheory_mem L fun _ hβ ↦
    wilsonTheory_mem_uvTargetDressedBall_of_any_coupling L hβt M₀ hβ

/-- The core of a record with no patch term and no polymer, at the label `β'`. -/
private noncomputable def zeroCore {G : Type*} [Group G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (β' : ℝ) : (Link4D N → G) → ℝ :=
  fun U' ↦ DressedDobrushinColdBase4D.localPatchAction4D
      (fun _ : DressedDobrushinColdBase4D.PatchLinkIdx 2 → G ↦ β' * 0 + 0) U' +
    pinnedLongPolymerAction4D (fun _ _ ↦ (0 : ℝ)) U'

/-- The dressed weight at the label `β'` with no rectangle term, no patch term, no polymer and
    no remainder. -/
private noncomputable def zeroDressedWeight {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β' : ℝ) : (Link4D N → G) → ℝ :=
  dressedBoltzmann4D s (β' - 8 * 0) 0 (zeroCore β')

private lemma zeroDressedWeight_eq {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β' : ℝ) :
    (zeroDressedWeight s β' : (Link4D N → G) → ℝ) = wilsonBoltzmann4D s β' := by
  funext U
  unfold zeroDressedWeight zeroCore dressedBoltzmann4D symanzikPolymerTilt
    DressedDobrushinColdBase4D.localPatchAction4D pinnedLongPolymerAction4D
  simp

private lemma zeroDressedWeight_pos {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β' : ℝ) (U : Link4D N → G) :
    0 < zeroDressedWeight s β' U :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private lemma continuous_zeroDressedWeight {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β' : ℝ) :
    Continuous (zeroDressedWeight s β' : (Link4D N → G) → ℝ) := by
  rw [zeroDressedWeight_eq]
  exact continuous_wilsonBoltzmann4D G hs β'

private lemma continuous_log_of_pos' {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    Continuous (fun x ↦ Real.log (f x)) :=
  continuousOn_univ.mp (Real.continuousOn_log.comp hf.continuousOn fun x _ ↦ (hpos x).ne')

private lemma dressedBoltzmann4D_add_remainder {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β c : ℝ) (K R : (Link4D N → G) → ℝ)
    (U : Link4D N → G) :
    dressedBoltzmann4D s β c (fun U' ↦ K U' + R U') U =
      dressedBoltzmann4D s β c K U * Real.exp (R U) := by
  unfold dressedBoltzmann4D symanzikPolymerTilt
  rw [← add_assoc, Real.exp_add, mul_assoc]

/-- A positive weight is `z` times the dressed weight whose remainder is the logarithm of its ratio
    to `z` times the dressed weight without remainder. -/
private lemma weight_eq_relabelled_dressed {G : Type*} [Group G] {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (s : G → ℝ) (β' z : ℝ) (hz : 0 < z) (w : (Link4D N → G) → ℝ)
    (hw : ∀ U, 0 < w U) (U : Link4D N → G) :
    w U = z * dressedBoltzmann4D s (β' - 8 * 0) 0
      (fun U' ↦ zeroCore β' U' + Real.log (w U' / (z * zeroDressedWeight s β' U'))) U + 0 := by
  have hb : 0 < zeroDressedWeight s β' U := zeroDressedWeight_pos s β' U
  have hden : 0 < z * zeroDressedWeight s β' U := mul_pos hz hb
  have hq : 0 < w U / (z * zeroDressedWeight s β' U) := div_pos (hw U) hden
  rw [dressedBoltzmann4D_add_remainder, Real.exp_log hq, add_zero]
  have hc : z * (zeroDressedWeight s β' U * (w U / (z * zeroDressedWeight s β' U))) = w U := by
    field_simp [hden.ne']
  exact hc.symm

/-- The ratio, at the vacuum configuration of the half box, of the side weight to the dressed
    weight at `β'` without remainder. -/
private noncomputable def relabelZ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
    (T : DressedUVTheory G M) (β' : ℝ) : ℝ :=
  (T.sideTheory M).half (fun _ ↦ 1) /
    zeroDressedWeight (N := boxHalf4D M) T.s_plaq β' (fun _ ↦ 1)

private lemma relabelZ_pos {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
    (T : DressedUVTheory G M) (β' : ℝ) : 0 < relabelZ T β' :=
  div_pos ((T.hside_pos M).1 _) (zeroDressedWeight_pos _ _ _)

/-- The record `T` re-labelled at `β'`: the same side theory, plaquette function, bare coupling and
    blocking history; no rectangle term, no patch term, no polymer, no large-field part; the side
    weights carried by `z_half` and the two remainders. -/
private noncomputable def relabelledRecord {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : ℕ} [NeZero M]
    (T : DressedUVTheory G M) (β' : ℝ) : DressedUVTheory G M where
  sideTheory := T.sideTheory
  β_orth := β'
  c_rect := 0
  Φ_cl := fun _ ↦ 0
  Φ_loc := fun _ ↦ 0
  W_pin_h := fun _ _ ↦ 0
  W_pin_f := fun _ _ ↦ 0
  K_poly_h := fun _ ↦ 0
  K_poly := fun _ ↦ 0
  hΦ_cl_cont := continuous_const
  hΦ_cl_vac := rfl
  hΦ_cont := continuous_const
  hW_h_cont := fun _ ↦ continuous_const
  hW_f_cont := fun _ ↦ continuous_const
  hW_h_long := fun _ _ _ ↦ rfl
  hW_f_long := fun _ _ _ ↦ rfl
  hW_h_pinned := fun _ _ _ ↦ rfl
  hW_f_pinned := fun _ _ _ ↦ rfl
  hK_h_nonneg := fun _ ↦ le_rfl
  hK_h_pinned := fun _ _ ↦ rfl
  hW_h_le_K := fun _ _ ↦ by simp
  hK_nonneg := fun _ ↦ le_rfl
  hK_pinned := fun _ _ ↦ rfl
  hW_f_le_K := fun _ _ ↦ by simp
  s_plaq := T.s_plaq
  hs_cont := T.hs_cont
  β_bare := T.β_bare
  hβ_bare := T.hβ_bare
  sharpnesses := T.sharpnesses
  hsharp_pos := T.hsharp_pos
  hpush := T.hpush
  hside_pos := T.hside_pos
  z_half := relabelZ T β'
  hz_half_pos := relabelZ_pos T β'
  R_wrap_h := fun U ↦ Real.log ((T.sideTheory M).half U /
    (relabelZ T β' * zeroDressedWeight T.s_plaq β' U))
  R_wrap_f := fun V ↦ Real.log ((T.sideTheory M).full V /
    (relabelZ T β' ^ 2 * zeroDressedWeight T.s_plaq β' V))
  E_lf_h := fun _ ↦ 0
  E_lf_f := fun _ ↦ 0
  hR_h_cont := continuous_log_of_pos'
    ((T.sideTheory M).half_cont.div
      (continuous_const.mul (continuous_zeroDressedWeight T.hs_cont β'))
      fun U ↦ (mul_pos (relabelZ_pos T β') (zeroDressedWeight_pos _ _ U)).ne')
    fun U ↦ div_pos ((T.hside_pos M).1 U)
      (mul_pos (relabelZ_pos T β') (zeroDressedWeight_pos _ _ U))
  hR_f_cont := continuous_log_of_pos'
    ((T.sideTheory M).full_cont.div
      (continuous_const.mul (continuous_zeroDressedWeight T.hs_cont β'))
      fun V ↦ (mul_pos (pow_pos (relabelZ_pos T β') 2) (zeroDressedWeight_pos _ _ V)).ne')
    fun V ↦ div_pos ((T.hside_pos M).2 V)
      (mul_pos (pow_pos (relabelZ_pos T β') 2) (zeroDressedWeight_pos _ _ V))
  hE_h_cont := continuous_const
  hE_f_cont := continuous_const
  hE_h_nonneg := fun _ ↦ le_rfl
  hE_f_nonneg := fun _ ↦ le_rfl
  hR_h_vac := by
    have hb_ne : zeroDressedWeight (N := boxHalf4D M) T.s_plaq β' (fun _ ↦ 1) ≠ 0 :=
      (zeroDressedWeight_pos _ _ _).ne'
    have hw_ne : (T.sideTheory M).half (fun _ ↦ 1) ≠ 0 := ((T.hside_pos M).1 _).ne'
    have h1 : (T.sideTheory M).half (fun _ ↦ 1) /
        (relabelZ T β' * zeroDressedWeight (N := boxHalf4D M) T.s_plaq β' (fun _ ↦ 1)) = 1 := by
      unfold relabelZ
      field_simp [hb_ne, hw_ne]
    exact (congrArg Real.log h1).trans Real.log_one
  hdensity_half := fun U ↦
    weight_eq_relabelled_dressed T.s_plaq β' (relabelZ T β') (relabelZ_pos T β')
      (T.sideTheory M).half (T.hside_pos M).1 U
  hdensity_full := fun V ↦
    weight_eq_relabelled_dressed T.s_plaq β' (relabelZ T β' ^ 2) (pow_pos (relabelZ_pos T β') 2)
      (T.sideTheory M).full (T.hside_pos M).2 V

/-- **`G1`:** the ball around any target above the floor contains the side theory of EVERY
    record whose plaquette function is the carrier's, whatever its labels and whether or not it is
    in the tube: the record re-labelled at the target is in the tube and at distance `0`. -/
theorem dressedRecord_sideTheory_mem_uvTargetDressedBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) {M₀ : ℕ} [NeZero M₀]
    (T : DressedUVTheory G M₀) (hsT : T.s_plaq = L.carrier.wilsonPlaq) :
    T.sideTheory ∈ UVTargetDressedBall G L β_target M₀ := by
  refine ⟨relabelledRecord T β_target, rfl, hsT, ?_, ?_⟩
  · exact inDressedUVTube_of_zero L _ hβt rfl rfl rfl rfl
  · change |β_target - β_target| ≤ 1 / 2
    rw [sub_self, abs_zero]
    norm_num

/-- **`G1`**, faithful-carrier form. -/
theorem dressedRecord_sideTheory_mem_faithfulUVTargetDressedBall
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F : FaithfulGaugeCarrier G d_F)
    {β_target : ℝ} (hβt : betaUVFloor G L ≤ β_target) {M₀ : ℕ} [NeZero M₀]
    (T : DressedUVTheory G M₀) (hsT : T.s_plaq = F.wilsonPlaq) :
    T.sideTheory ∈ FaithfulUVTargetDressedBall G L F β_target M₀ := by
  refine ⟨relabelledRecord T β_target, rfl, hsT, ?_, ?_⟩
  · exact inDressedUVTube_of_zero L _ hβt rfl rfl rfl rfl
  · change |β_target - β_target| ≤ 1 / 2
    rw [sub_self, abs_zero]
    norm_num

/-! ## Section 3: the `1 / √u` Telescoping, the Recursion of the Labels, the Label Bound of the
Iterated Record, and the Landing Theorems (`M3.3`) -/

private lemma log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h1 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlo : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_half
  have hhi : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  exact ⟨hlo, hhi⟩

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hx_eq : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [hx_eq, Real.log_pow]
    push_cast
    rfl
  have hub := Real.log_le_sub_one_of_pos hs
  linarith

private lemma log_step_sub_div_bounds {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    0 ≤ Real.log (u + d) - Real.log u - d / (u + d) ∧
    Real.log (u + d) - Real.log u - d / (u + d) ≤ d ^ 2 / (u * (u + d)) := by
  have hu' : 0 < u + d := by linarith
  have hq1 : 0 < (u + d) / u := div_pos hu' hu
  have hq2 : 0 < u / (u + d) := div_pos hu hu'
  have hub1 := Real.log_le_sub_one_of_pos hq1
  have hub2 := Real.log_le_sub_one_of_pos hq2
  rw [Real.log_div hu'.ne' hu.ne'] at hub1
  rw [Real.log_div hu.ne' hu'.ne'] at hub2
  have heq1 : (u + d) / u - 1 = d / u := by field_simp [hu.ne']; ring
  have heq2 : 1 - u / (u + d) = d / (u + d) := by field_simp [hu'.ne']; ring
  have heq3 : d / u - d / (u + d) = d ^ 2 / (u * (u + d)) := by
    field_simp [hu.ne', hu'.ne']
    ring
  exact ⟨by linarith, by linarith⟩

private lemma inv_sqrt_step_ge {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    d / (2 * (u + d) * Real.sqrt (u + d)) ≤
      1 / Real.sqrt u - 1 / Real.sqrt (u + d) := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  · set su := Real.sqrt u
    set sv := Real.sqrt (u + d)
    have hu' : 0 < u + d := by linarith
    have hsu : 0 < su := Real.sqrt_pos.mpr hu
    have hsv : 0 < sv := Real.sqrt_pos.mpr hu'
    have hmul_sv : sv * sv = u + d := Real.mul_self_sqrt hu'.le
    have hmul_su : su * su = u := Real.mul_self_sqrt hu.le
    have hd_eq : (sv - su) * (sv + su) = d := by nlinarith
    have hden_pos : 0 < su * sv * (sv + su) := by positivity
    have hden_le : su * sv * (sv + su) ≤ 2 * (u + d) * sv := by
      have h1 : su * sv ≤ u + d := by nlinarith
      have h2 : sv + su ≤ 2 * sv := by
        have := Real.sqrt_le_sqrt (by linarith : u ≤ u + d)
        linarith
      nlinarith
    have hdiv_le : d / (2 * (u + d) * sv) ≤ d / (su * sv * (sv + su)) :=
      div_le_div_of_nonneg_left hd_pos.le hden_pos hden_le
    have hident : d / (su * sv * (sv + su)) = 1 / su - 1 / sv := by
      rw [← hd_eq]
      have hsum_ne : sv + su ≠ 0 := (add_pos hsv hsu).ne'
      field_simp [hsu.ne', hsv.ne', hsum_ne]
    linarith

private lemma three_rates_le_four_inv_sqrt_diff {u : ℝ} (hu4 : 4 ≤ u) :
    let d := Real.log 2
    let Δs := 1 / Real.sqrt u - 1 / Real.sqrt (u + d)
    d ^ 2 / (u * (u + d)) ≤ 4 * Δs ∧
    (d * Real.log (u + d)) / (u + d) ^ 2 ≤ 4 * Δs ∧
    1 / (u + d) ^ 2 ≤ 4 * Δs := by
  intro d Δs
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds
  have hd_nn : 0 ≤ d := by linarith
  have hu_pos : 0 < u := by linarith
  have hu' : 0 < u + d := by linarith
  set sv := Real.sqrt (u + d)
  have hsv : 0 < sv := Real.sqrt_pos.mpr hu'
  have hsv_sq : sv ^ 2 = u + d := Real.sq_sqrt hu'.le
  have hbase : d / (2 * (u + d) * sv) ≤ Δs := inv_sqrt_step_ge hu_pos hd_nn
  have hsv_le_u : sv ≤ u := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ u)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : d ^ 2 / (u * (u + d)) ≤ 4 * Δs := by
    have hnum : d ^ 2 ≤ 2 * d := by nlinarith
    have hden : (u + d) * sv ≤ u * (u + d) :=
      (mul_le_mul_of_nonneg_left hsv_le_u hu'.le).trans_eq (mul_comm _ _)
    have hstep : d ^ 2 / (u * (u + d)) ≤ (2 * d) / ((u + d) * sv) := by
      calc d ^ 2 / (u * (u + d))
          ≤ (2 * d) / (u * (u + d)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * d) / ((u + d) * sv) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have heq4 : (2 * d) / ((u + d) * sv) = 4 * (d / (2 * (u + d) * sv)) := by
      field_simp [hu'.ne', hsv.ne']
      ring
    linarith
  have h2 : (d * Real.log (u + d)) / (u + d) ^ 2 ≤ 4 * Δs := by
    have hln : Real.log (u + d) ≤ 2 * sv := log_le_two_mul_sqrt hu'
    have hstep : (d * Real.log (u + d)) / (u + d) ^ 2 ≤ (d * (2 * sv)) / (u + d) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hln hd_nn) (by positivity)
    have heq4 : (d * (2 * sv)) / (u + d) ^ 2 = 4 * (d / (2 * (u + d) * sv)) := by
      rw [← hsv_sq]
      field_simp [hsv.ne']
      ring
    linarith
  have h3 : 1 / (u + d) ^ 2 ≤ 4 * Δs := by
    have hden : 2 * (u + d) * sv ≤ 4 * d * (u + d) ^ 2 := by nlinarith
    have hstep : 1 / (u + d) ^ 2 ≤ (4 * d) / (2 * (u + d) * sv) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have heq4 : (4 * d) / (2 * (u + d) * sv) = 4 * (d / (2 * (u + d) * sv)) := by ring
    linarith
  exact ⟨h1, h2, h3⟩

private def twoLoopReducedU
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_cross : ℝ) (n : ℕ) : ℝ :=
  β_cross / ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L + (n : ℝ) * Real.log 2

private lemma twoLoopBetaSchedule_zero_eq_cu
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (β_cross : ℝ) (n : ℕ) :
    twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n =
      ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * twoLoopReducedU G L β_cross n +
        ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
          Real.log (twoLoopReducedU G L β_cross n) := by
  have hc₁ : 0 < ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L :=
    (oneLoopSlope_and_dyadicStep_pos G L).1
  unfold twoLoopBetaSchedule twoLoopReducedU
  dsimp only
  rw [add_zero]
  have h1 : β_cross + (n : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L *
        Real.log 2) =
      ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L *
        (β_cross / ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L +
          (n : ℝ) * Real.log 2) := by
    field_simp [hc₁.ne']
  linarith

private lemma refTwoLoop_step_defect_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβ4 : 4 * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross)
    (j : ℕ) :
    |twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (j + 1) -
        twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) j -
        oneLoopBetaShift2 G L -
        ((51 / 121 : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 *
            Real.log 2) /
          twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (j + 1)| ≤
      4 * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L *
        (1 / Real.sqrt (twoLoopReducedU G L β_cross j) -
          1 / Real.sqrt (twoLoopReducedU G L β_cross (j + 1))) := by
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  set Δ₁ := oneLoopBetaShift2 G L
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  set B := fun n : ℕ ↦ twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n
  set u := twoLoopReducedU G L β_cross
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hΔ₁ : Δ₁ = c₁ * Real.log 2 := (oneLoopBetaShift2_eq_dyadicStep4D G L).2
  obtain ⟨hd_lo, _⟩ := log_two_bounds
  have hd_nn : 0 ≤ Real.log 2 := by linarith
  have hu0 : 4 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβ4
  have huj4 : 4 ≤ u j := by
    dsimp [u, twoLoopReducedU]
    have hj_nn : 0 ≤ (j : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg j) hd_nn
    linarith
  have huj1_eq : u (j + 1) = u j + Real.log 2 := by
    dsimp [u, twoLoopReducedU]; push_cast; ring
  have huj1_pos : 0 < u (j + 1) := by linarith
  have hlog_uj1_pos : 0 < Real.log (u (j + 1)) := Real.log_pos (by linarith)
  have hB_eq : ∀ n : ℕ, B n = c₁ * u n + c₁ * (51 / 121 : ℝ) * Real.log (u n) :=
    twoLoopBetaSchedule_zero_eq_cu G L β_cross
  have hBj1_ge : c₁ * u (j + 1) ≤ B (j + 1) := by
    rw [hB_eq (j + 1)]
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hlog_uj1_pos.le
    linarith
  have hBj1_pos : 0 < B (j + 1) := lt_of_lt_of_le (mul_pos hc₁ huj1_pos) hBj1_ge
  have hsplit : B (j + 1) - B j - Δ₁ - c₂ / B (j + 1) =
      c₁ * (51 / 121 : ℝ) *
        (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) +
      c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) := by
    have hlin_step : B (j + 1) - B j - Δ₁ =
        c₁ * (51 / 121 : ℝ) * (Real.log (u (j + 1)) - Real.log (u j)) := by
      rw [hB_eq (j + 1), hB_eq j, hΔ₁]
      have hcu : c₁ * u (j + 1) = c₁ * u j + c₁ * Real.log 2 := by rw [huj1_eq]; ring
      linarith
    have hc2_div : c₂ * (1 / (c₁ * u (j + 1))) =
        c₁ * (51 / 121 : ℝ) * (Real.log 2 / u (j + 1)) := by
      dsimp [c₂]; field_simp [hc₁.ne', huj1_pos.ne']
    have hc2_sub : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) =
        c₂ * (1 / (c₁ * u (j + 1))) - c₂ / B (j + 1) := by ring
    rw [hlin_step]; linarith [hc2_div, hc2_sub]
  obtain ⟨hp1_nn, hp1_ub⟩ := log_step_sub_div_bounds (by linarith : 0 < u j) hd_nn
  rw [← huj1_eq] at hp1_nn hp1_ub
  have hp2_nn : 0 ≤ 1 / (c₁ * u (j + 1)) - 1 / B (j + 1) := by
    have hle := one_div_le_one_div_of_le (mul_pos hc₁ huj1_pos) hBj1_ge
    linarith
  have hp2_ub : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) ≤
      c₁ * (51 / 121 : ℝ) ^ 2 *
        ((Real.log 2 * Real.log (u (j + 1))) / u (j + 1) ^ 2) := by
    have hdiff : B (j + 1) - c₁ * u (j + 1) =
        c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)) := by rw [hB_eq (j + 1)]; ring
    have hfrac : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) =
        (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) /
          (c₁ * u (j + 1) * B (j + 1)) := by
      have h1 : 1 / (c₁ * u (j + 1)) - 1 / B (j + 1) =
          (B (j + 1) - c₁ * u (j + 1)) / (c₁ * u (j + 1) * B (j + 1)) := by
        field_simp [hc₁.ne', huj1_pos.ne', hBj1_pos.ne']
      rw [h1, hdiff, ← mul_div_assoc]
    rw [hfrac]
    have hden_ge : (c₁ * u (j + 1)) ^ 2 ≤ c₁ * u (j + 1) * B (j + 1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hBj1_ge (mul_pos hc₁ huj1_pos).le
    have hstep : (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) /
          (c₁ * u (j + 1) * B (j + 1)) ≤
        (c₂ * (c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)))) / (c₁ * u (j + 1)) ^ 2 :=
      div_le_div_of_nonneg_left (by dsimp [c₂]; positivity) (by positivity) hden_ge
    refine hstep.trans (le_of_eq ?_)
    dsimp [c₂]; field_simp [hc₁.ne', huj1_pos.ne']
  obtain ⟨hr1, hr2, _⟩ := three_rates_le_four_inv_sqrt_diff huj4
  rw [← huj1_eq] at hr1 hr2
  have htot_nn : 0 ≤ B (j + 1) - B j - Δ₁ - c₂ / B (j + 1) := by
    rw [hsplit]
    have t1 : 0 ≤ c₁ * (51 / 121 : ℝ) *
        (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hp1_nn
    have t2 : 0 ≤ c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) :=
      mul_nonneg (by dsimp [c₂]; positivity) hp2_nn
    linarith
  change |B (j + 1) - B j - Δ₁ - c₂ / B (j + 1)| ≤ _
  rw [abs_of_nonneg htot_nn, hsplit]
  set Δs := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hb1 : c₁ * (51 / 121 : ℝ) *
      (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) ≤
      c₁ * (51 / 121 : ℝ) * (4 * Δs) :=
    mul_le_mul_of_nonneg_left (hp1_ub.trans hr1) (by positivity)
  have hb2 : c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1)) ≤
      c₁ * (51 / 121 : ℝ) ^ 2 * (4 * Δs) :=
    hp2_ub.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
  have hDelta_nn : 0 ≤ Δs := by
    have := inv_sqrt_step_ge (by linarith : 0 < u j) hd_nn
    rw [← huj1_eq] at this
    exact le_trans (by positivity) this
  calc c₁ * (51 / 121 : ℝ) *
        (Real.log (u (j + 1)) - Real.log (u j) - Real.log 2 / u (j + 1)) +
      c₂ * (1 / (c₁ * u (j + 1)) - 1 / B (j + 1))
    _ ≤ c₁ * (51 / 121 : ℝ) * (4 * Δs) + c₁ * (51 / 121 : ℝ) ^ 2 * (4 * Δs) :=
        add_le_add hb1 hb2
    _ = ((51 / 121 : ℝ) + (51 / 121 : ℝ) ^ 2) * (4 * c₁ * Δs) := by ring
    _ ≤ 1 * (4 * c₁ * Δs) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4 * c₁ * Δs := one_mul _

private lemma twoLoopSchedule_single_downward_step
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C_rem β_cross β_cur β_next : ℝ}
    (hβ4 : 4 * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross)
    (j : ℕ)
    (hek_c1 : |β_cur - twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (j + 1)| ≤
      ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L)
    (hrk : |β_next - (β_cur - oneLoopBetaShift2 G L -
        (51 / 121 : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 *
          Real.log 2 / β_cur)| ≤
      max C_rem 0 / β_cur ^ 2) :
    |β_next - twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) j| ≤
      |β_cur - twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (j + 1)| +
        twoLoopDriftEnvelopeConst G L C_rem *
          (1 / Real.sqrt (twoLoopReducedU G L β_cross j) -
            1 / Real.sqrt (twoLoopReducedU G L β_cross (j + 1))) := by
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  set Δ₁ := oneLoopBetaShift2 G L
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  set B := fun n : ℕ ↦ twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n
  set u := twoLoopReducedU G L β_cross
  set Δs := 1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds
  have hd_nn : 0 ≤ Real.log 2 := by linarith
  have hu0 : 4 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβ4
  have huj4 : 4 ≤ u j := by
    dsimp [u, twoLoopReducedU]
    have hj_nn : 0 ≤ (j : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg j) hd_nn
    linarith
  have huj1_eq : u (j + 1) = u j + Real.log 2 := by
    dsimp [u, twoLoopReducedU]; push_cast; ring
  have huj1_ge4 : 4 ≤ u (j + 1) := by linarith
  have huj1_pos : 0 < u (j + 1) := by linarith
  have hBj1_ge : c₁ * u (j + 1) ≤ B (j + 1) := by
    dsimp only [B]
    rw [twoLoopBetaSchedule_zero_eq_cu G L β_cross (j + 1)]
    have hln : 0 < Real.log (u (j + 1)) := Real.log_pos (by linarith)
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u (j + 1)) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    linarith
  have hBj1_ge4c : 4 * c₁ ≤ B (j + 1) := by
    have h4c : c₁ * 4 ≤ c₁ * u (j + 1) := mul_le_mul_of_nonneg_left huj1_ge4 hc₁.le
    linarith
  have hBj1_pos : 0 < B (j + 1) := by linarith
  have hβ_half : (1 / 2 : ℝ) * B (j + 1) ≤ β_cur := by
    linarith [hBj1_ge4c, (abs_le.mp hek_c1).1]
  have hβ_cu : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ≤ β_cur :=
    le_trans (mul_le_mul_of_nonneg_left hBj1_ge (by norm_num)) hβ_half
  have hβ_pos : 0 < β_cur := by linarith [mul_pos hc₁ huj1_pos]
  obtain ⟨_, _, hr3⟩ := three_rates_le_four_inv_sqrt_diff huj4
  rw [← huj1_eq] at hr3
  have hlip : |c₂ * (1 / B (j + 1) - 1 / β_cur)| ≤ 4 * c₁ * Δs := by
    have hdiff_eq : c₂ * (1 / B (j + 1) - 1 / β_cur) =
        c₂ * (β_cur - B (j + 1)) / (B (j + 1) * β_cur) := by
      field_simp [hBj1_pos.ne', hβ_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul,
      abs_of_pos (by dsimp [c₂]; positivity : 0 < c₂),
      abs_of_pos (mul_pos hBj1_pos hβ_pos)]
    have hden : (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ B (j + 1) * β_cur := by
      have hm := mul_le_mul hBj1_ge hβ_cu (by positivity) hBj1_pos.le
      linarith [show (c₁ * u (j + 1)) * ((1 / 2 : ℝ) * (c₁ * u (j + 1))) =
        (1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hnum : c₂ * |β_cur - B (j + 1)| ≤ (1 / 2 : ℝ) * c₁ ^ 3 := by
      have hc2_le : c₂ ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
        dsimp [c₂]
        have hm1 : (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2 ≤
            (51 / 121 : ℝ) * c₁ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hd_hi.le (by positivity)
        have hm2 : (51 / 121 : ℝ) * c₁ ^ 2 * 1 ≤ (1 / 2 : ℝ) * c₁ ^ 2 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg c₁)
        exact hm1.trans hm2
      calc c₂ * |β_cur - B (j + 1)|
          ≤ ((1 / 2 : ℝ) * c₁ ^ 2) * c₁ :=
            mul_le_mul hc2_le hek_c1 (abs_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * c₁ ^ 3 := by ring
    have hstep1 : c₂ * |β_cur - B (j + 1)| / (B (j + 1) * β_cur) ≤
        ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) := by
      calc c₂ * |β_cur - B (j + 1)| / (B (j + 1) * β_cur)
          ≤ ((1 / 2 : ℝ) * c₁ ^ 3) / (B (j + 1) * β_cur) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hsimp : ((1 / 2 : ℝ) * c₁ ^ 3) / ((1 / 2 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        c₁ * (1 / u (j + 1) ^ 2) := by
      field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hstep1
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hr3 hc₁.le).trans_eq (by ring))
  have hrem_bd : max C_rem 0 / β_cur ^ 2 ≤
      (16 * max C_rem 0 / c₁ ^ 2) * Δs := by
    have hsq : (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 ≤ β_cur ^ 2 := by
      have hp := pow_le_pow_left₀ (by positivity) hβ_cu 2
      linarith [show ((1 / 2 : ℝ) * (c₁ * u (j + 1))) ^ 2 =
        (1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2 by ring]
    have hstep1 : max C_rem 0 / β_cur ^ 2 ≤
        max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hsq
    have hsimp : max C_rem 0 / ((1 / 4 : ℝ) * (c₁ * u (j + 1)) ^ 2) =
        (4 * max C_rem 0 / c₁ ^ 2) * (1 / u (j + 1) ^ 2) := by
      field_simp [hc₁.ne', huj1_pos.ne']
    rw [hsimp] at hstep1
    have hmul := mul_le_mul_of_nonneg_left hr3
      (by positivity : 0 ≤ 4 * max C_rem 0 / c₁ ^ 2)
    exact hstep1.trans (hmul.trans_eq (by ring))
  have hδB := refTwoLoop_step_defect_le G L hβ4 j
  set r_step := β_next - (β_cur - Δ₁ - c₂ / β_cur)
  set δ_ref := B (j + 1) - B j - Δ₁ - c₂ / B (j + 1)
  have hdecomp : β_next - B j =
      (β_cur - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_cur) + r_step + δ_ref := by
    dsimp [r_step, δ_ref]; ring
  have htri : |β_next - B j| ≤
      |β_cur - B (j + 1)| + |c₂ * (1 / B (j + 1) - 1 / β_cur)| +
        |r_step| + |δ_ref| := by
    rw [hdecomp]
    linarith [abs_add_le
      ((β_cur - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_cur) + r_step) δ_ref,
      abs_add_le ((β_cur - B (j + 1)) + c₂ * (1 / B (j + 1) - 1 / β_cur)) r_step,
      abs_add_le (β_cur - B (j + 1)) (c₂ * (1 / B (j + 1) - 1 / β_cur))]
  have hinc : |c₂ * (1 / B (j + 1) - 1 / β_cur)| + |r_step| + |δ_ref| ≤
      twoLoopDriftEnvelopeConst G L C_rem * Δs := by
    unfold twoLoopDriftEnvelopeConst
    dsimp only
    change |c₂ * (1 / B (j + 1) - 1 / β_cur)| + |r_step| + |δ_ref| ≤
      (8 * c₁ + 16 * max C_rem 0 / c₁ ^ 2) * Δs
    linarith [hlip, hrk, hrem_bd, hδB]
  linarith

/-- **M3 (`twoLoopSchedule_step_drift_telescope`):**
    Elementary `1 / √u` telescoping bound proving that any `m`-step downward sequence starting at
    `twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m` stays above `(1 / 2) * B(m - k)` and lands
    within `1 / 2` of `twoLoopTargetCenter G L β_cross`. -/
theorem twoLoopSchedule_step_drift_telescope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {C_rem β_cross : ℝ} (hβc : betaCrossMatchedFloor G L C_rem ≤ β_cross)
    (m : ℕ) (βseq : ℕ → ℝ)
    (h0 : βseq 0 = twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m)
    (hstep : ∀ k < m,
      (1 / 2 : ℝ) * twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (m - k) ≤ βseq k →
      |βseq (k + 1) - (βseq k - oneLoopBetaShift2 G L -
        (51 / 121 : ℝ) * (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) ^ 2 *
          Real.log 2 / βseq k)| ≤
          max C_rem 0 / (βseq k) ^ 2) :
    (∀ k ≤ m,
      |βseq k - twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (m - k)| ≤
        (1 / 2 : ℝ) * min (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) 1 ∧
      (1 / 2 : ℝ) * twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) (m - k) ≤ βseq k) ∧
    |βseq m - twoLoopTargetCenter G L β_cross| ≤ 1 / 2 := by
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  set M := twoLoopDriftEnvelopeConst G L C_rem
  set B := fun n : ℕ ↦ twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n
  set u := twoLoopReducedU G L β_cross
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hmin_pos : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hM_pos : 0 < M := by
    dsimp [M, twoLoopDriftEnvelopeConst]
    have h2 : 0 ≤ 16 * max C_rem 0 / c₁ ^ 2 := by positivity
    linarith
  have hβ4 : 4 * c₁ ≤ β_cross := le_trans (le_max_left _ _) hβc
  have hβ_sq : c₁ * (2 * M / min c₁ 1) ^ 2 ≤ β_cross := le_trans (le_max_right _ _) hβc
  obtain ⟨hd_lo, _⟩ := log_two_bounds
  have hd_nn : 0 ≤ Real.log 2 := by linarith
  have hu0_ge4 : 4 ≤ u 0 := by
    dsimp [u, twoLoopReducedU]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (le_div_iff₀ hc₁).mpr hβ4
  have hu_ge_u0 : ∀ n : ℕ, u 0 ≤ u n := fun n ↦ by
    dsimp [u, twoLoopReducedU]
    have hn : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) hd_nn
    linarith
  have hcap_u0 : M * (1 / Real.sqrt (u 0)) ≤ (1 / 2 : ℝ) * min c₁ 1 := by
    have hsq_le : (2 * M / min c₁ 1) ^ 2 ≤ u 0 := by
      dsimp [u, twoLoopReducedU]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (le_div_iff₀ hc₁).mpr (by linarith [hβ_sq])
    have hrt_le : 2 * M / min c₁ 1 ≤ Real.sqrt (u 0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * M / min c₁ 1)]
      exact Real.sqrt_le_sqrt hsq_le
    have hsu0 : 0 < Real.sqrt (u 0) := Real.sqrt_pos.mpr (by linarith)
    have hm1 := (div_le_iff₀ hmin_pos).mp hrt_le
    rw [mul_one_div]
    exact (div_le_iff₀ hsu0).mpr (by linarith)
  have hB_ge4c : ∀ n : ℕ, 4 * c₁ ≤ B n := fun n ↦ by
    have hun : 4 ≤ u n := le_trans hu0_ge4 (hu_ge_u0 n)
    have hln : 0 < Real.log (u n) := Real.log_pos (by linarith)
    have h2 : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (u n) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    have h4c : c₁ * 4 ≤ c₁ * u n := mul_le_mul_of_nonneg_left hun hc₁.le
    have hBeq := twoLoopBetaSchedule_zero_eq_cu G L β_cross n
    linarith
  have hind : ∀ k ≤ m,
      |βseq k - B (m - k)| ≤
        M * (1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m)) := by
    intro k
    induction k with
    | zero => intro _; simp [h0, B]
    | succ k ih =>
      intro hk_le
      have hk_lt : k < m := Nat.lt_of_succ_le hk_le
      set j := m - 1 - k
      have hmk1 : m - k = j + 1 := by omega
      have hmk2 : m - (k + 1) = j := by omega
      have hik := ih (Nat.le_of_lt hk_lt)
      rw [hmk1] at hik
      have hinv_le : 1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m) ≤
          1 / Real.sqrt (u 0) := by
        have h1 : 1 / Real.sqrt (u (j + 1)) ≤ 1 / Real.sqrt (u 0) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
            (Real.sqrt_le_sqrt (hu_ge_u0 (j + 1)))
        have h2 : 0 ≤ 1 / Real.sqrt (u m) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
        linarith
      have hek_cap : |βseq k - B (j + 1)| ≤ (1 / 2 : ℝ) * min c₁ 1 :=
        hik.trans ((mul_le_mul_of_nonneg_left hinv_le hM_pos.le).trans hcap_u0)
      have hek_c1 : |βseq k - B (j + 1)| ≤ c₁ :=
        hek_cap.trans (by linarith [min_le_left c₁ 1])
      have hβk_half : (1 / 2 : ℝ) * B (j + 1) ≤ βseq k := by
        linarith [hB_ge4c (j + 1), (abs_le.mp hek_c1).1]
      have hrk := hstep k hk_lt (by rwa [hmk1])
      have hstep_j := twoLoopSchedule_single_downward_step G L hβ4 j hek_c1 hrk
      rw [hmk2]
      calc |βseq (k + 1) - B j|
          ≤ |βseq k - B (j + 1)| +
              M * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) := hstep_j
        _ ≤ M * (1 / Real.sqrt (u (j + 1)) - 1 / Real.sqrt (u m)) +
              M * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u (j + 1))) :=
            add_le_add hik le_rfl
        _ = M * (1 / Real.sqrt (u j) - 1 / Real.sqrt (u m)) := by ring
  have hall : ∀ k ≤ m,
      |βseq k - B (m - k)| ≤ (1 / 2 : ℝ) * min c₁ 1 ∧
      (1 / 2 : ℝ) * B (m - k) ≤ βseq k := by
    intro k hk
    have hik := hind k hk
    have hinv_le : 1 / Real.sqrt (u (m - k)) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := by
      have h1 : 1 / Real.sqrt (u (m - k)) ≤ 1 / Real.sqrt (u 0) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_sqrt (hu_ge_u0 (m - k)))
      have h2 : 0 ≤ 1 / Real.sqrt (u m) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    have hbd : |βseq k - B (m - k)| ≤ (1 / 2 : ℝ) * min c₁ 1 :=
      hik.trans ((mul_le_mul_of_nonneg_left hinv_le hM_pos.le).trans hcap_u0)
    have hc1_bd : |βseq k - B (m - k)| ≤ c₁ :=
      hbd.trans (by linarith [min_le_left c₁ 1])
    exact ⟨hbd, by linarith [hB_ge4c (m - k), (abs_le.mp hc1_bd).1]⟩
  refine ⟨hall, ?_⟩
  have hm := (hall m le_rfl).1
  rw [Nat.sub_self] at hm
  exact hm.trans (by linarith [min_le_right c₁ 1])

/-- Pure `(β_orth, c_rect)` mirror of `DressedBlockedTheory4D.blockTheory`, avoiding dependent
    `Eq.rec` casts along `dyadicSide (m - k) M₀`. -/
def uvCouplingStep
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (n : ℕ) (bc : ℝ × ℝ) : ℝ × ℝ :=
  let β := bc.1
  let c := bc.2
  let Δ₁ := oneLoopBetaShift2 G L
  let c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  let c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  (β - Δ₁ - hhStepTadpole G L n - c₂ / β + (1 / 4 : ℝ) * c / β,
   (1 / 4 : ℝ) * c - (1 / 24 : ℝ) * Δ₁ / β)

/-- Forward coupling sequence iterating `uvCouplingStep`. -/
def uvCouplingSeq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (n₀ : ℕ) (bc₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => bc₀
  | k + 1 => uvCouplingStep G L (n₀ + k) (uvCouplingSeq G L n₀ bc₀ k)

private lemma uvCouplingSeq_step_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (n₀ : ℕ) (bc₀ : ℝ × ℝ) (k : ℕ) :
    uvCouplingSeq G L (n₀ + 1) (uvCouplingStep G L n₀ bc₀) k =
      uvCouplingSeq G L n₀ bc₀ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change uvCouplingStep G L (n₀ + 1 + k)
        (uvCouplingSeq G L (n₀ + 1) (uvCouplingStep G L n₀ bc₀) k) =
      uvCouplingStep G L (n₀ + (k + 1)) (uvCouplingSeq G L n₀ bc₀ (k + 1))
    rw [ih, show n₀ + 1 + k = n₀ + (k + 1) by omega]

private lemma blockTheoryIter_couplings_eq_seq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (r : ℕ) (T : DressedUVTheory G (dyadicSide r M₀)) :
    ((blockTheoryIter G L r T).β_orth, (blockTheoryIter G L r T).c_rect) =
      uvCouplingSeq G L T.sharpnesses.length (T.β_orth, T.c_rect) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [blockTheoryIter]
    have hstep : ((DressedBlockedTheory4D.blockTheory G L T).β_orth,
        (DressedBlockedTheory4D.blockTheory G L T).c_rect) =
        uvCouplingStep G L T.sharpnesses.length (T.β_orth, T.c_rect) := rfl
    have hlen1 : ((DressedBlockedTheory4D.blockTheory G L T).sharpnesses).length =
        T.sharpnesses.length + 1 := by
      change (T.sharpnesses ++ [_]).length = T.sharpnesses.length + 1
      simp
    rw [ih (DressedBlockedTheory4D.blockTheory G L T), hstep, hlen1, uvCouplingSeq_step_shift]

private lemma blockTheoryIter_mem_tube_of_seq_floor
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀] (hM₀ : 4 ≤ M₀)
    (r : ℕ) (T : DressedUVTheory G (dyadicSide r M₀))
    (htube : InDressedUVTube G L T)
    (hfloor : ∀ k < r,
      betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤
        (uvCouplingSeq G L T.sharpnesses.length (T.β_orth, T.c_rect) k).1) :
    InDressedUVTube G L (blockTheoryIter G L r T) ∧
    (blockTheoryIter G L r T).s_plaq = T.s_plaq ∧
    ((blockTheoryIter G L r T).sharpnesses).length = T.sharpnesses.length + r := by
  induction r with
  | zero => exact ⟨htube, rfl, rfl⟩
  | succ r ih =>
    have hLr : 4 ≤ dyadicSide r M₀ := le_trans hM₀ (dyadicSide_ge r)
    have h0 : betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ T.β_orth :=
      hfloor 0 (Nat.zero_lt_succ r)
    obtain ⟨htube', _, _, _⟩ := blockTheory_step_dressedTube G L hLr T htube h0
    have hstep : ((DressedBlockedTheory4D.blockTheory G L T).β_orth,
        (DressedBlockedTheory4D.blockTheory G L T).c_rect) =
        uvCouplingStep G L T.sharpnesses.length (T.β_orth, T.c_rect) := rfl
    have hlen1 : ((DressedBlockedTheory4D.blockTheory G L T).sharpnesses).length =
        T.sharpnesses.length + 1 := by
      change (T.sharpnesses ++ [_]).length = T.sharpnesses.length + 1
      simp
    have hfloor' : ∀ k < r,
        betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤
          (uvCouplingSeq G L (DressedBlockedTheory4D.blockTheory G L T).sharpnesses.length
            ((DressedBlockedTheory4D.blockTheory G L T).β_orth,
              (DressedBlockedTheory4D.blockTheory G L T).c_rect) k).1 := by
      intro k hk
      rw [hstep, hlen1, uvCouplingSeq_step_shift]
      exact hfloor (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨hit_tube, hit_s, hit_len⟩ :=
      ih (DressedBlockedTheory4D.blockTheory G L T) htube' hfloor'
    refine ⟨hit_tube, hit_s, ?_⟩
    change ((blockTheoryIter G L r (DressedBlockedTheory4D.blockTheory G L T)).sharpnesses).length =
      T.sharpnesses.length + (r + 1)
    omega

/-- The floor of the tube lies below every point of the matched two-loop schedule. -/
private lemma betaUVFloor_le_twoLoopSchedule
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross) (n : ℕ) :
    betaUVFloor G L ≤ twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n := by
  have hc₁ : 0 < ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L :=
    (oneLoopSlope_and_dyadicStep_pos G L).1
  have hβ_match : betaCrossMatchedFloor G L (cTwoLoopRemUV G L) ≤ β_cross :=
    le_trans (le_max_left _ _) hβc
  have huv2 : 2 * betaUVFloor G L + 4 * oneLoopBetaShift2 G L ≤ β_cross :=
    le_trans (le_max_right _ _) hβc
  have hΔ_pos : 0 < oneLoopBetaShift2 G L := (oneLoopBetaShift2_pos G L).1
  obtain ⟨hfl4, _, _⟩ := betaUVFloor_ge_four_and_pos G L
  have h4c : 4 * ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤ β_cross :=
    le_trans (le_max_left _ _) hβ_match
  have hu0 : 4 ≤ β_cross / ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L :=
    (le_div_iff₀ hc₁).mpr h4c
  obtain ⟨hd_lo, _⟩ := log_two_bounds
  have hun : 4 ≤ twoLoopReducedU G L β_cross n := by
    unfold twoLoopReducedU
    have : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  have hln : 0 < Real.log (twoLoopReducedU G L β_cross n) := Real.log_pos (by linarith)
  have hBeq := twoLoopBetaSchedule_zero_eq_cu G L β_cross n
  have hcu : β_cross ≤
      ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * twoLoopReducedU G L β_cross n := by
    have h1 : β_cross / ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L ≤
        twoLoopReducedU G L β_cross n := by
      unfold twoLoopReducedU
      have : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    have hm := mul_le_mul_of_nonneg_left h1 hc₁.le
    have hdiv : ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L *
        (β_cross / ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) = β_cross := by
      field_simp [hc₁.ne']
    linarith
  have hlog_nn : 0 ≤ ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L * (51 / 121 : ℝ) *
      Real.log (twoLoopReducedU G L β_cross n) :=
    mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
  linarith

private lemma blockTheoryIter_s_plaq_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (r : ℕ) (T : DressedUVTheory G (dyadicSide r M₀)) :
    (blockTheoryIter G L r T).s_plaq = T.s_plaq := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (DressedBlockedTheory4D.blockTheory G L T)

private lemma blockTheoryIter_β_bare_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (r : ℕ) (T : DressedUVTheory G (dyadicSide r M₀)) :
    (blockTheoryIter G L r T).β_bare = T.β_bare := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (DressedBlockedTheory4D.blockTheory G L T)

private lemma blockTheoryIter_sharpnesses_length
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M₀ : ℕ} [NeZero M₀]
    (r : ℕ) (T : DressedUVTheory G (dyadicSide r M₀)) :
    (blockTheoryIter G L r T).sharpnesses.length = T.sharpnesses.length + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hlen1 : ((DressedBlockedTheory4D.blockTheory G L T).sharpnesses).length =
        T.sharpnesses.length + 1 := by
      change (T.sharpnesses ++ [_]).length = T.sharpnesses.length + 1
      simp
    have h := ih (DressedBlockedTheory4D.blockTheory G L T)
    change ((blockTheoryIter G L r (DressedBlockedTheory4D.blockTheory G L T)).sharpnesses).length =
      T.sharpnesses.length + (r + 1)
    omega

private lemma blockAlong_wilsonTheory_congr
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s s' : G → ℝ} (hs : Continuous s) (hs' : Continuous s') (hss : s = s')
    (as : List ℝ) {β β' : ℝ} (hββ : β = β') :
    GradedBridgeReduction4D.blockAlong G hs as (GradedBridgeReduction4D.wilsonTheory G hs β) =
      GradedBridgeReduction4D.blockAlong G hs' as
        (GradedBridgeReduction4D.wilsonTheory G hs' β') := by
  subst hss hββ
  rfl

/-- **M3 (`twoLoopSchedule_lands_in_uvTargetDressedBall`):**
    For every `32 ≤ M₀`, `β_cross ≥ betaCrossEntranceFloor G L`, and every UV rung `m : ℕ`,
    applying `m` exact `blockTheory` steps to bare Wilson at
    `twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m` on `dyadicSide m M₀ = dyadicConfBase M₀ m`
    lands inside `UVTargetDressedBall G L (twoLoopTargetCenter G L β_cross) M₀` with exact
    swap-defect equality (`ε_j = 0`). -/
theorem twoLoopSchedule_lands_in_uvTargetDressedBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      T_m.sideTheory ∈ UVTargetDressedBall G L (twoLoopTargetCenter G L β_cross) M₀ ∧
      (∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
        T_m.sideTheory =
          GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq as
            (GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_m)) ∧
      dressedTheoryDefect4D G T_m M₀ =
        swapDefect4D G L.carrier.wilsonPlaq β_m (dyadicConfBase M₀ m) := by
  intro β_m
  have _hM₀ : 32 ≤ M₀ := hM₀
  have hβ_nn : 0 ≤ β_m :=
    (betaUVFloor_ge_four_and_pos G L).2.1.le.trans (betaUVFloor_le_twoLoopSchedule G L hβc m)
  refine ⟨hβ_nn, ?_⟩
  set T₀ := bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀)
  set T_m := blockTheoryIter G L m T₀
  have hs_m : T_m.s_plaq = L.carrier.wilsonPlaq := blockTheoryIter_s_plaq_eq G L m T₀
  have hcen : betaUVFloor G L ≤ twoLoopTargetCenter G L β_cross :=
    betaUVFloor_le_twoLoopSchedule G L hβc 0
  have hmem_ball : T_m.sideTheory ∈
      UVTargetDressedBall G L (twoLoopTargetCenter G L β_cross) M₀ :=
    dressedRecord_sideTheory_mem_uvTargetDressedBall L hcen T_m hs_m
  have hlen_clean : T_m.sharpnesses.length = m := by
    have hlen_m := blockTheoryIter_sharpnesses_length G L m T₀
    have h0_len : T₀.sharpnesses.length = 0 := rfl
    rw [h0_len, zero_add] at hlen_m
    exact hlen_m
  have hpush_m : ∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
      T_m.sideTheory =
        GradedBridgeReduction4D.blockAlong G L.carrier.continuous_wilsonPlaq as
          (GradedBridgeReduction4D.wilsonTheory G L.carrier.continuous_wilsonPlaq β_m) := by
    refine ⟨T_m.sharpnesses, hlen_clean, T_m.hsharp_pos, ?_⟩
    have hbare_eq : T_m.β_bare = β_m := blockTheoryIter_β_bare_eq G L m T₀
    exact T_m.hpush.trans
      (blockAlong_wilsonTheory_congr G T_m.hs_cont _ hs_m T_m.sharpnesses hbare_eq)
  have hdef_eq : dressedTheoryDefect4D G T_m M₀ =
      swapDefect4D G L.carrier.wilsonPlaq β_m (dyadicConfBase M₀ m) := by
    rw [dressedTheoryDefect_blockTheoryIter_eq G L m T₀,
      dressedTheoryDefect4D_bareWilson G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀)]
    rw [dyadicSide_eq_mul_pow m M₀]
    rfl
  exact ⟨hmem_ball, hpush_m, hdef_eq⟩

/-- Faithful-carrier companion of `twoLoopSchedule_lands_in_uvTargetDressedBall`. -/
theorem faithful_twoLoopSchedule_lands_in_uvTargetDressedBall
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {d_F : ℕ} (F : FaithfulGaugeCarrier G d_F)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    let hs_F : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G hs_F hβ_nn (dyadicSide m M₀))
      T_m.sideTheory ∈ FaithfulUVTargetDressedBall G L F (twoLoopTargetCenter G L β_cross) M₀ ∧
      (∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
        T_m.sideTheory =
          GradedBridgeReduction4D.blockAlong G hs_F as
            (GradedBridgeReduction4D.wilsonTheory G hs_F β_m)) ∧
      dressedTheoryDefect4D G T_m M₀ =
        swapDefect4D G F.wilsonPlaq β_m (dyadicConfBase M₀ m) := by
  intro β_m hs_F
  have _hM₀ : 32 ≤ M₀ := hM₀
  have hβ_nn : 0 ≤ β_m :=
    (betaUVFloor_ge_four_and_pos G L).2.1.le.trans (betaUVFloor_le_twoLoopSchedule G L hβc m)
  refine ⟨hβ_nn, ?_⟩
  set T₀ := bareWilsonDressedUV G hs_F hβ_nn (dyadicSide m M₀)
  set T_m := blockTheoryIter G L m T₀
  have hs_m : T_m.s_plaq = F.wilsonPlaq := blockTheoryIter_s_plaq_eq G L m T₀
  have hcen : betaUVFloor G L ≤ twoLoopTargetCenter G L β_cross :=
    betaUVFloor_le_twoLoopSchedule G L hβc 0
  have hmem_ball : T_m.sideTheory ∈
      FaithfulUVTargetDressedBall G L F (twoLoopTargetCenter G L β_cross) M₀ :=
    dressedRecord_sideTheory_mem_faithfulUVTargetDressedBall L F hcen T_m hs_m
  have hlen_clean : T_m.sharpnesses.length = m := by
    have hlen_m := blockTheoryIter_sharpnesses_length G L m T₀
    have h0_len : T₀.sharpnesses.length = 0 := rfl
    rw [h0_len, zero_add] at hlen_m
    exact hlen_m
  have hpush_m : ∃ as : List ℝ, as.length = m ∧ (∀ a ∈ as, 0 < a) ∧
      T_m.sideTheory =
        GradedBridgeReduction4D.blockAlong G hs_F as
          (GradedBridgeReduction4D.wilsonTheory G hs_F β_m) := by
    refine ⟨T_m.sharpnesses, hlen_clean, T_m.hsharp_pos, ?_⟩
    have hbare_eq : T_m.β_bare = β_m := blockTheoryIter_β_bare_eq G L m T₀
    exact T_m.hpush.trans
      (blockAlong_wilsonTheory_congr G T_m.hs_cont hs_F hs_m T_m.sharpnesses hbare_eq)
  have hdef_eq : dressedTheoryDefect4D G T_m M₀ =
      swapDefect4D G F.wilsonPlaq β_m (dyadicConfBase M₀ m) := by
    rw [dressedTheoryDefect_blockTheoryIter_eq G L m T₀,
      dressedTheoryDefect4D_bareWilson G hs_F hβ_nn (dyadicSide m M₀)]
    rw [dyadicSide_eq_mul_pow m M₀]
    rfl
  exact ⟨hmem_ball, hpush_m, hdef_eq⟩

/-- The recursion WITH the tadpole, started at the schedule's rung `m` with no blocking made: it
    stays above the floor of the tube, and its label after `m` steps is within
    `(1 / 2) * min c₁ 1 + Δ₁ / 12` of the centre (the telescoped drift plus the tadpole sum). -/
private lemma uvCouplingSeq_tadpole_drift_bounds
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross) (m : ℕ) :
    let B := fun n : ℕ ↦ twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) n
    let seq := uvCouplingSeq G L 0 (B m, 0)
    (∀ k < m, betaUVFloor G L + 2 * oneLoopBetaShift2 G L ≤ (seq k).1) ∧
    |(seq m).1 - twoLoopTargetCenter G L β_cross| ≤
      (1 / 2) * min (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) 1 +
        oneLoopBetaShift2 G L / 12 := by
  intro B seq
  obtain ⟨htad, htad_sum, -, -⟩ := hhStepTadpole_pos_and_hasSum G L
  set c₁ := ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L
  set Δ₁ := oneLoopBetaShift2 G L
  set c₂ := (51 / 121 : ℝ) * c₁ ^ 2 * Real.log 2
  have hc₁ : 0 < c₁ := (oneLoopSlope_and_dyadicStep_pos G L).1
  have hΔ₁_eq : Δ₁ = c₁ * Real.log 2 := (oneLoopBetaShift2_eq_dyadicStep4D G L).2
  obtain ⟨hd_lo, hd_hi⟩ := log_two_bounds
  have hΔ₁_pos : 0 < Δ₁ := by rw [hΔ₁_eq]; positivity
  have hΔ₁_le : Δ₁ ≤ c₁ := by
    rw [hΔ₁_eq]
    exact mul_le_of_le_one_right hc₁.le hd_hi.le
  have hτ_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, hhStepTadpole G L i ≤ Δ₁ / 12 := fun k ↦ by
    have h := sum_le_hasSum (Finset.range k) (fun i _ ↦ (htad i).1.le) htad_sum
    linarith
  have hβ_match : betaCrossMatchedFloor G L (cTwoLoopRemUV G L) ≤ β_cross :=
    le_trans (le_max_left _ _) hβc
  have hβ_uv2 : 2 * betaUVFloor G L + 4 * Δ₁ ≤ β_cross :=
    le_trans (le_max_right _ _) hβc
  have hB_ge_cross : ∀ n : ℕ, β_cross ≤ B n := fun n ↦ by
    have hβ4 : 4 * c₁ ≤ β_cross := le_trans (le_max_left _ _) hβ_match
    have hu0 : 4 ≤ β_cross / c₁ := (le_div_iff₀ hc₁).mpr hβ4
    have hun : β_cross / c₁ ≤ twoLoopReducedU G L β_cross n := by
      unfold twoLoopReducedU
      have : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) (by linarith)
      linarith
    have hln : 0 < Real.log (twoLoopReducedU G L β_cross n) := Real.log_pos (by linarith)
    have hBeq := twoLoopBetaSchedule_zero_eq_cu G L β_cross n
    have hcu : β_cross ≤ c₁ * twoLoopReducedU G L β_cross n := by
      have hm := mul_le_mul_of_nonneg_left hun hc₁.le
      have h1 : c₁ * (β_cross / c₁) = β_cross := by field_simp [hc₁.ne']
      linarith
    have hlog_nn : 0 ≤ c₁ * (51 / 121 : ℝ) * Real.log (twoLoopReducedU G L β_cross n) :=
      mul_nonneg (mul_nonneg hc₁.le (by norm_num)) hln.le
    linarith
  -- Inductively prove `|c_k| ≤ 4 * cRectGenUV G L / β_k` whenever `(1 / 2) * B(m - j) ≤ β_j`
  have hrect_ind : ∀ k ≤ m,
      (∀ j ≤ k, (1 / 2 : ℝ) * B (m - j) ≤ (seq j).1) →
      |(seq k).2| ≤ 4 * cRectGenUV G L / (seq k).1 := by
    intro k
    induction k with
    | zero =>
      intro _ hhalf
      have h0_ge : (1 / 2 : ℝ) * B m ≤ (seq 0).1 := by simpa using hhalf 0 le_rfl
      have hBm := hB_ge_cross m
      obtain ⟨hfl4, _, _⟩ := betaUVFloor_ge_four_and_pos G L
      have hpos : 0 < (seq 0).1 := by linarith
      change |(0 : ℝ)| ≤ 4 * cRectGenUV G L / (seq 0).1
      rw [abs_zero]
      exact div_nonneg (mul_nonneg (by norm_num) (by unfold cRectGenUV; positivity)) hpos.le
    | succ k ih =>
      intro hk_le hhalf
      have hck := ih (Nat.le_of_lt (Nat.lt_of_succ_le hk_le))
        (fun j hj ↦ hhalf j (Nat.le_succ_of_le hj))
      have hβk_lo : betaUVFloor G L + 2 * Δ₁ ≤ (seq k).1 := by
        have h1 := hhalf k (Nat.le_succ k)
        have h2 := hB_ge_cross (m - k)
        linarith
      obtain ⟨hfl4, _, _⟩ := betaUVFloor_ge_four_and_pos G L
      have hβk_ge4 : 4 ≤ (seq k).1 := by linarith
      have hβk_pos : 0 < (seq k).1 := by linarith
      have hβk1_lo : betaUVFloor G L + 2 * Δ₁ ≤ (seq (k + 1)).1 := by
        have h1 := hhalf (k + 1) le_rfl
        have h2 := hB_ge_cross (m - (k + 1))
        linarith
      have hβk1_pos : 0 < (seq (k + 1)).1 := by linarith
      have hrem_abs : |(1 / 4 : ℝ) * (seq k).2 / (seq k).1| ≤
          cRectGenUV G L / (seq k).1 ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hβk_pos]
        calc (1 / 4 : ℝ) * |(seq k).2| / (seq k).1
            ≤ (1 / 4 : ℝ) * (4 * cRectGenUV G L / (seq k).1) / (seq k).1 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hck (by norm_num)) hβk_pos.le
          _ = cRectGenUV G L / (seq k).1 ^ 2 := by ring
      have hrem_le_Δ : cRectGenUV G L / (seq k).1 ^ 2 ≤ (1 / 4 : ℝ) * Δ₁ := by
        change Δ₁ / (seq k).1 ^ 2 ≤ (1 / 4 : ℝ) * Δ₁
        rw [div_le_iff₀ (sq_pos_of_pos hβk_pos)]
        nlinarith [mul_le_mul hβk_ge4 hβk_ge4 (by norm_num) hβk_pos.le]
      have hc2_nn : 0 ≤ c₂ / (seq k).1 := by dsimp [c₂]; positivity
      have htk : 0 < hhStepTadpole G L (0 + k) := (htad (0 + k)).1
      have hβk1_le : (seq (k + 1)).1 ≤ 2 * (seq k).1 := by
        have hstep_eq : (seq (k + 1)).1 =
            (seq k).1 - Δ₁ - hhStepTadpole G L (0 + k) - c₂ / (seq k).1 +
              (1 / 4 : ℝ) * (seq k).2 / (seq k).1 := rfl
        have hub := (abs_le.mp hrem_abs).2
        linarith
      have hratio : 1 / (seq k).1 ≤ 2 / (seq (k + 1)).1 := by
        rw [div_le_div_iff₀ hβk_pos hβk1_pos]; linarith
      have hC_nn : 0 ≤ cRectGenUV G L := by unfold cRectGenUV; positivity
      have h1 : (1 / 4 : ℝ) * |(seq k).2| ≤ 2 * cRectGenUV G L / (seq (k + 1)).1 := by
        calc (1 / 4 : ℝ) * |(seq k).2|
            ≤ (1 / 4 : ℝ) * (4 * cRectGenUV G L / (seq k).1) := by linarith
          _ = cRectGenUV G L * (1 / (seq k).1) := by ring
          _ ≤ cRectGenUV G L * (2 / (seq (k + 1)).1) := mul_le_mul_of_nonneg_left hratio hC_nn
          _ = 2 * cRectGenUV G L / (seq (k + 1)).1 := by ring
      have h2 : |-(1 / 24 : ℝ) * Δ₁ / (seq k).1| ≤ 2 * cRectGenUV G L / (seq (k + 1)).1 := by
        have hδ : |-(1 / 24 : ℝ) * Δ₁ / (seq k).1| ≤ cRectGenUV G L / (seq k).1 := by
          rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24),
            abs_of_pos hΔ₁_pos, abs_of_pos hβk_pos]
          unfold cRectGenUV
          exact div_le_div_of_nonneg_right (by linarith) hβk_pos.le
        calc |-(1 / 24 : ℝ) * Δ₁ / (seq k).1|
            ≤ cRectGenUV G L * (1 / (seq k).1) := by rw [← div_eq_mul_one_div]; exact hδ
          _ ≤ cRectGenUV G L * (2 / (seq (k + 1)).1) := mul_le_mul_of_nonneg_left hratio hC_nn
          _ = 2 * cRectGenUV G L / (seq (k + 1)).1 := by ring
      have hc_eq : (seq (k + 1)).2 =
          (1 / 4 : ℝ) * (seq k).2 + (-(1 / 24 : ℝ) * Δ₁ / (seq k).1) := by
        change (1 / 4 : ℝ) * (seq k).2 - (1 / 24 : ℝ) * Δ₁ / (seq k).1 = _
        ring
      rw [hc_eq]
      calc |(1 / 4 : ℝ) * (seq k).2 + (-(1 / 24 : ℝ) * Δ₁ / (seq k).1)|
          ≤ |(1 / 4 : ℝ) * (seq k).2| + |-(1 / 24 : ℝ) * Δ₁ / (seq k).1| := abs_add_le _ _
        _ = (1 / 4 : ℝ) * |(seq k).2| + |-(1 / 24 : ℝ) * Δ₁ / (seq k).1| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        _ ≤ 4 * cRectGenUV G L / (seq (k + 1)).1 := by
            have h4 : 4 * cRectGenUV G L / (seq (k + 1)).1 =
                2 * cRectGenUV G L / (seq (k + 1)).1 + 2 * cRectGenUV G L / (seq (k + 1)).1 := by
              ring
            linarith
  -- The telescoped drift along the schedule, plus the tadpole sum
  set M_env := twoLoopDriftEnvelopeConst G L (cTwoLoopRemUV G L)
  set u := twoLoopReducedU G L β_cross
  have hmin_pos : 0 < min c₁ 1 := lt_min hc₁ one_pos
  have hM_pos : 0 < M_env := by
    dsimp [M_env, twoLoopDriftEnvelopeConst]
    have h2 : 0 ≤ 16 * max (cTwoLoopRemUV G L) 0 / c₁ ^ 2 := by positivity
    linarith
  have hβ4 : 4 * c₁ ≤ β_cross := le_trans (le_max_left _ _) hβ_match
  have hβ_sq : c₁ * (2 * M_env / min c₁ 1) ^ 2 ≤ β_cross := le_trans (le_max_right _ _) hβ_match
  have hu0_ge4 : 4 ≤ u 0 := by
    dsimp [u, twoLoopReducedU]; simp only [Nat.cast_zero, zero_mul, add_zero]
    exact (le_div_iff₀ hc₁).mpr hβ4
  have hu_ge_u0 : ∀ n : ℕ, u 0 ≤ u n := fun n ↦ by
    dsimp [u, twoLoopReducedU]
    have : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  have hcap_u0 : M_env * (1 / Real.sqrt (u 0)) ≤ (1 / 2 : ℝ) * min c₁ 1 := by
    have hsq_le : (2 * M_env / min c₁ 1) ^ 2 ≤ u 0 := by
      dsimp [u, twoLoopReducedU]; simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (le_div_iff₀ hc₁).mpr (by linarith [hβ_sq])
    have hrt_le : 2 * M_env / min c₁ 1 ≤ Real.sqrt (u 0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * M_env / min c₁ 1)]
      exact Real.sqrt_le_sqrt hsq_le
    have hsu0 : 0 < Real.sqrt (u 0) := Real.sqrt_pos.mpr (by linarith)
    have hm1 := (div_le_iff₀ hmin_pos).mp hrt_le
    rw [mul_one_div]
    exact (div_le_iff₀ hsu0).mpr (by linarith)
  have hB_ge4c : ∀ n : ℕ, 4 * c₁ ≤ B n := fun n ↦ by linarith [hB_ge_cross n]
  have hinv_any : ∀ n : ℕ,
      M_env * (1 / Real.sqrt (u n) - 1 / Real.sqrt (u m)) ≤ (1 / 2 : ℝ) * min c₁ 1 := fun n ↦ by
    have hinv : 1 / Real.sqrt (u n) - 1 / Real.sqrt (u m) ≤ 1 / Real.sqrt (u 0) := by
      have h1 : 1 / Real.sqrt (u n) ≤ 1 / Real.sqrt (u 0) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
          (Real.sqrt_le_sqrt (hu_ge_u0 n))
      have h2 : 0 ≤ 1 / Real.sqrt (u m) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    exact (mul_le_mul_of_nonneg_left hinv hM_pos.le).trans hcap_u0
  have hmin_le := min_le_left c₁ 1
  have hind_all : ∀ k ≤ m,
      (∀ j ≤ k, |(seq j).1 - B (m - j)| ≤
        M_env * (1 / Real.sqrt (u (m - j)) - 1 / Real.sqrt (u m)) +
          ∑ i ∈ Finset.range j, hhStepTadpole G L i) := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      simp [seq, uvCouplingSeq, B]
    | succ k ih =>
      intro hk_le j hj
      rcases Nat.of_le_succ hj with hjk | rfl
      · exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hk_le)) j hjk
      · have hk_lt : k < m := Nat.lt_of_succ_le hk_le
        have hprev := ih (Nat.le_of_lt hk_lt)
        have hbd_c1 : ∀ r ≤ k, |(seq r).1 - B (m - r)| ≤ c₁ := fun r hr ↦ by
          have hir := hprev r hr
          have hinv := hinv_any (m - r)
          have hτr := hτ_le r
          linarith
        have hhalf_k : ∀ r ≤ k, (1 / 2 : ℝ) * B (m - r) ≤ (seq r).1 := fun r hr ↦ by
          linarith [hB_ge4c (m - r), (abs_le.mp (hbd_c1 r hr)).1]
        have hck := hrect_ind k (Nat.le_of_lt hk_lt) hhalf_k
        have hβk_pos : 0 < (seq k).1 := by
          have := hhalf_k k le_rfl
          have := hB_ge4c (m - k)
          linarith
        have hrk : |((seq (k + 1)).1 + hhStepTadpole G L k) -
            ((seq k).1 - Δ₁ - c₂ / (seq k).1)| ≤
            max (cTwoLoopRemUV G L) 0 / (seq k).1 ^ 2 := by
          have heq_s : ((seq (k + 1)).1 + hhStepTadpole G L k) -
              ((seq k).1 - Δ₁ - c₂ / (seq k).1) =
              (1 / 4 : ℝ) * (seq k).2 / (seq k).1 := by
            change ((seq k).1 - Δ₁ - hhStepTadpole G L (0 + k) - c₂ / (seq k).1 +
              (1 / 4 : ℝ) * (seq k).2 / (seq k).1 + hhStepTadpole G L k) - _ = _
            rw [Nat.zero_add]
            ring
          rw [heq_s, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos hβk_pos]
          calc (1 / 4 : ℝ) * |(seq k).2| / (seq k).1
              ≤ (1 / 4 : ℝ) * (4 * cRectGenUV G L / (seq k).1) / (seq k).1 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hck (by norm_num)) hβk_pos.le
            _ = cTwoLoopRemUV G L / (seq k).1 ^ 2 := by unfold cTwoLoopRemUV; ring
            _ ≤ max (cTwoLoopRemUV G L) 0 / (seq k).1 ^ 2 :=
                div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        set j₀ := m - 1 - k
        have hmk1 : m - k = j₀ + 1 := by omega
        have hmk2 : m - (k + 1) = j₀ := by omega
        have hik := hprev k le_rfl
        rw [hmk1] at hik
        have hek_c1 : |(seq k).1 - B (j₀ + 1)| ≤ c₁ := by
          have h := hbd_c1 k le_rfl
          rw [hmk1] at h
          exact h
        have hstep_j := twoLoopSchedule_single_downward_step G L hβ4 j₀ hek_c1 hrk
        have hfin : |((seq (k + 1)).1 + hhStepTadpole G L k) - B j₀| ≤
            M_env * (1 / Real.sqrt (u j₀) - 1 / Real.sqrt (u m)) +
              ∑ i ∈ Finset.range k, hhStepTadpole G L i := by
          calc |((seq (k + 1)).1 + hhStepTadpole G L k) - B j₀|
              ≤ |(seq k).1 - B (j₀ + 1)| +
                  M_env * (1 / Real.sqrt (u j₀) - 1 / Real.sqrt (u (j₀ + 1))) := hstep_j
            _ ≤ (M_env * (1 / Real.sqrt (u (j₀ + 1)) - 1 / Real.sqrt (u m)) +
                  ∑ i ∈ Finset.range k, hhStepTadpole G L i) +
                  M_env * (1 / Real.sqrt (u j₀) - 1 / Real.sqrt (u (j₀ + 1))) :=
                add_le_add hik le_rfl
            _ = M_env * (1 / Real.sqrt (u j₀) - 1 / Real.sqrt (u m)) +
                  ∑ i ∈ Finset.range k, hhStepTadpole G L i := by ring
        have htk : 0 < hhStepTadpole G L k := (htad k).1
        have hf := abs_le.mp hfin
        rw [hmk2, Finset.sum_range_succ, abs_le]
        constructor <;> linarith [hf.1, hf.2]
  have hfull := hind_all m le_rfl
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hik := hfull k (Nat.le_of_lt hk)
    have hinv := hinv_any (m - k)
    have hτk := hτ_le k
    have hbd : |(seq k).1 - B (m - k)| ≤ c₁ := by linarith
    have hhalf : (1 / 2 : ℝ) * B (m - k) ≤ (seq k).1 := by
      linarith [hB_ge4c (m - k), (abs_le.mp hbd).1]
    have hBm := hB_ge_cross (m - k)
    linarith
  · have him := hfull m le_rfl
    rw [Nat.sub_self] at him
    have hinv := hinv_any 0
    have hτm := hτ_le m
    change |(seq m).1 - B 0| ≤ _
    linarith

/-- **`G3`, the label of the iterated record:** under the landing theorem's hypotheses the record
    `blockTheoryIter G L m (bareWilsonDressedUV … β_m (dyadicSide m M₀))` is in the tube, and its
    label is within `(1 / 2) * min c₁ 1 + Δ₁ / 12` of the centre, for every group. -/
theorem twoLoopSchedule_blockTheoryIter_tube_and_label_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M₀ : ℕ} [NeZero M₀] (hM₀ : 32 ≤ M₀)
    {β_cross : ℝ} (hβc : betaCrossEntranceFloor G L ≤ β_cross)
    (m : ℕ) :
    let β_m := twoLoopBetaSchedule G L β_cross (fun _ ↦ 0) m
    ∃ (hβ_nn : 0 ≤ β_m),
      let T_m := blockTheoryIter G L m
        (bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀))
      InDressedUVTube G L T_m ∧
      |T_m.β_orth - twoLoopTargetCenter G L β_cross| ≤
        (1 / 2) * min (ClayCompleteJaffeWittenTarget4D.oneLoopBetaSlope4D G L) 1 +
          oneLoopBetaShift2 G L / 12 := by
  intro β_m
  have hβ_uv : betaUVFloor G L ≤ β_m := betaUVFloor_le_twoLoopSchedule G L hβc m
  have hβ_nn : 0 ≤ β_m := (betaUVFloor_ge_four_and_pos G L).2.1.le.trans hβ_uv
  refine ⟨hβ_nn, ?_⟩
  set T₀ := bareWilsonDressedUV G L.carrier.continuous_wilsonPlaq hβ_nn (dyadicSide m M₀)
  set T_m := blockTheoryIter G L m T₀
  have htube0 : InDressedUVTube G L T₀ :=
    bareWilson_mem_dressedUVTube G L L.carrier.continuous_wilsonPlaq hβ_uv (dyadicSide m M₀)
  obtain ⟨hseq_floor, hland_bd⟩ := uvCouplingSeq_tadpole_drift_bounds G L hβc m
  have hM4 : 4 ≤ M₀ := by omega
  obtain ⟨htube_m, -, -⟩ :=
    blockTheoryIter_mem_tube_of_seq_floor G L hM4 m T₀ htube0 hseq_floor
  have hβ_eq : T_m.β_orth = (uvCouplingSeq G L 0 (β_m, 0) m).1 :=
    congrArg Prod.fst (blockTheoryIter_couplings_eq_seq G L m T₀)
  refine ⟨htube_m, ?_⟩
  rw [hβ_eq]
  exact hland_bd

end

end Aperanton.UVEntranceTwoLoopMatch4D
