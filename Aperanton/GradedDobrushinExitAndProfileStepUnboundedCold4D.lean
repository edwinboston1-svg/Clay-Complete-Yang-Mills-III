import Aperanton.StepAndExitUnboundedCold4D
import Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D

/-!
# The exit is a theorem where the window lies in the graded Dobrushin cold base, and (UNB) from a
  step with bounds that depend on the effective coupling
  (`Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D`)

Staked before any library text of this file in section 13.22 of
`STDLIB/build/aperanton/exothen2/unify/nullcone_2026-11-27/s4/PROPOSALS_2026-12-03.md`, rows
`GDX0` to `GDX9`. 2026-12-04.

## What this file proves

The closing row `SX2` of `Aperanton.StepAndExitUnboundedCold4D` takes two hypotheses: the step
`StepS` and the exit `ExitX`. The library's row `GKPD2b`
(`gradedKP_dressedCutMid_heatBath_poincare_unconditional`) proves, with no hypothesis on the
measure, the heat-bath Poincaré bound of the dressed cut-mid weights for a graded patch potential
where the constant `gradedKPDobrushinAlpha` is at most `1 - γ₀`. A potential of one range `r₀`
bounded by `B` is the graded potential of one scale, with the amplitude `B / ρ ^ r₀`. So the
exit holds where the window lies in that base.

- `GDX0` (`embedPatchIdx_self`), `GDX1` (`singleScaleWeight`,
  `gradedKPPatchPotential_singleScaleWeight`): a potential on the patch of range `r₀` is the
  graded potential of the family that carries it at the scale `r₀` and zero at the others.
- `GDX2` (`dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin`): the heat-bath
  Poincaré bound of the dressed cut-mid weight of a continuous potential of range `r₀` bounded
  by `B`, at `gradedKPDobrushinAlpha b β c_rect (B / ρ ^ r₀) ρ ≤ 1 - γ₀`.
- `GDX3` (`window_poincare_of_gradedDobrushin`): the hypothesis `hwin_poinc` of `SX3` and `SX4`,
  at `gradedKPDobrushinAlpha d β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀`.
- `GDX4` (`exists_minSide_exitX_of_gradedDobrushin`): `ExitX` at every side from some side on.
- `GDX5` (`unboundedCold_of_step_and_gradedDobrushinWindow`): `StepS` at the large sides gives a
  cold box of a side at least `N_min` at every bare coupling above the window, and `(UNB)`; no
  exit is taken.
- `GDX6` (`InProfileExitTube`, `StepSP`): the exit tube and the step with the bounds of the
  rectangle coefficient and of the patch potential given as functions `Cfun`, `Bfun` of the
  effective coupling.
- `GDX7` (`profileExit_cold_of_gradedDobrushin`): a record of the profile tube in the window is
  cold at every side from some side on, for monotone `Bfun`, `Cfun` with
  `gradedKPDobrushinAlpha d β_target (Cfun β_target) (Bfun β_target / ρ ^ r₀) ρ ≤ 1 - γ₀`.
- `GDX8` (`unboundedCold_of_profileStep_and_gradedDobrushinWindow`): `StepSP` at the large sides
  gives a cold box of a side at least `N_min` at every bare coupling above the window, and
  `(UNB)`.
- `GDX9a` (`theoryDefect_record_eq_swapDefect`): the dressed defect of a record at the side
  `M₀` is the swap defect of Wilson's weight at the bare coupling of the record, at the side
  `2 ^ k * M₀` for its `k` blockings.
- `GDX9b` (`exists_minSide_coldBox_of_windowRecord`): one record of the window at a side from
  some side on is a cold box of Wilson's weight at the bare coupling of the record.
- `GDX9c` (`unboundedCold_of_windowRecords`): `(UNB)` from records of the window at bare
  couplings as large as asked. No step is taken.

## The hypotheses its rows take

`GDX5` takes `hS : StepS` at the sides `M₀ ≥ 3 r₀ + 1` and the inequality `hsmall` on the
constants of the tube. `GDX8` takes `hS : StepSP` at those sides, the monotonicity of `Bfun` and
`Cfun`, and the inequality `hsmall` at the top `β_target` of the window. In `GDX5` the bounds
`B_Φ`, `C_rect` of the tube are constants along the whole flow; in `GDX8` they are asked small
at the window only.

No proof holes, no added postulates, no kernel-bypass evaluators.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option autoImplicit false

namespace Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.DressedDobrushinColdBase4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.DressedBlockedTheory4D
open Aperanton.CutSlabHeatBathCrossover4D
open Aperanton.CoupledSchurExitAndDressedHeatBath4D
open Aperanton.CubicColdBoxCriterion4D Aperanton.CubicColdBoxEquivalence4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.UnboundedCold (UnboundedCold)
open Aperanton.EvenParityJacobianAndFirstCrossingWeld4D
open Aperanton.GradedKoteckyPreissDobrushinAndScopedExit4D
open Aperanton.StepAndExitUnboundedCold4D

noncomputable section

/-! ## Section 1 (`GDX0`, `GDX1`). A potential of one range as a graded potential of one scale -/

/-- **`GDX0`.** The embedding of a patch into itself is the identity. -/
theorem embedPatchIdx_self {k : ℕ} (h : k ≤ k) (p : PatchLinkIdx k) :
    embedPatchIdx h p = p := by
  unfold embedPatchIdx
  exact Prod.ext (funext fun μ ↦ Fin.ext rfl) rfl

/-- **`GDX1`.** The family of scale potentials that carries `Φ` at the scale `r₀` and zero at
    every other scale. -/
def singleScaleWeight {G : Type*} (r₀ : ℕ) (Φ : (PatchLinkIdx r₀ → G) → ℝ) :
    ∀ k : ℕ, (PatchLinkIdx k → G) → ℝ :=
  fun k P ↦ if h : r₀ ≤ k then (if k ≤ r₀ then Φ (fun p ↦ P (embedPatchIdx h p)) else 0) else 0

/-- **`GDX1`.** The graded potential of the one-scale family is the potential itself. -/
theorem gradedKPPatchPotential_singleScaleWeight {G : Type*} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (Φ : (PatchLinkIdx r₀ → G) → ℝ) :
    gradedKPPatchPotential r₀ (singleScaleWeight r₀ Φ) = Φ := by
  funext P
  unfold gradedKPPatchPotential
  rw [Finset.sum_eq_single r₀]
  · rw [dite_eq_left (le_refl r₀)]
    unfold singleScaleWeight
    rw [dite_eq_left (le_refl r₀), ite_eq_left (le_refl r₀)]
    refine congrArg Φ (funext fun p ↦ ?_)
    change P (embedPatchIdx (le_refl r₀) (embedPatchIdx (le_refl r₀) p)) = P p
    simp only [embedPatchIdx_self]
  · intro k hk hne
    have hk_le : k ≤ r₀ := (Finset.mem_Icc.mp hk).2
    have hnot : ¬ r₀ ≤ k := fun h ↦ hne (le_antisymm hk_le h)
    rw [dite_eq_left hk_le]
    unfold singleScaleWeight
    rw [dite_eq_right hnot]
  · intro h
    exact absurd (Finset.mem_Icc.mpr ⟨hr₀, le_refl r₀⟩) h

/-- The scale potentials of the one-scale family are continuous. -/
theorem singleScaleWeight_continuous {G : Type*} [TopologicalSpace G] {r₀ : ℕ}
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ : Continuous Φ) (k : ℕ) :
    Continuous (singleScaleWeight r₀ Φ k) := by
  unfold singleScaleWeight
  by_cases h : r₀ ≤ k
  · by_cases h' : k ≤ r₀
    · simp only [dite_eq_left h, ite_eq_left h']
      exact hΦ.comp (continuous_pi fun p ↦ continuous_apply _)
    · simp only [dite_eq_left h, ite_eq_right h']
      exact continuous_const
  · simp only [dite_eq_right h]
    exact continuous_const

/-- The scale potentials of the one-scale family are bounded by `(B / ρ ^ r₀) ρ ^ k`. -/
theorem abs_singleScaleWeight_le {G : Type*} {r₀ : ℕ} {Φ : (PatchLinkIdx r₀ → G) → ℝ}
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) (hΦ : ∀ P, |Φ P| ≤ B)
    (k : ℕ) (P : PatchLinkIdx k → G) :
    |singleScaleWeight r₀ Φ k P| ≤ B / ρ ^ r₀ * ρ ^ k := by
  have hnn : 0 ≤ B / ρ ^ r₀ * ρ ^ k :=
    mul_nonneg (div_nonneg hB (pow_pos hρ r₀).le) (pow_pos hρ k).le
  unfold singleScaleWeight
  by_cases h : r₀ ≤ k
  · by_cases h' : k ≤ r₀
    · have hk : k = r₀ := le_antisymm h' h
      have hval : B / ρ ^ r₀ * ρ ^ k = B := by
        rw [hk, div_mul_cancel₀ B (pow_pos hρ r₀).ne']
      rw [dite_eq_left h, ite_eq_left h', hval]
      exact hΦ _
    · rw [dite_eq_left h, ite_eq_right h', abs_zero]
      exact hnn
  · rw [dite_eq_right h, abs_zero]
    exact hnn

/-! ## Section 2 (`GDX2` to `GDX5`). The exit in the graded Dobrushin cold base -/

/-- **`GDX2`.** The heat-bath Poincaré bound of the dressed cut-mid weight of a continuous
    potential of one range `r₀`, bounded by `B`, where the graded Dobrushin constant at the
    amplitude `B / ρ ^ r₀` is at most `1 - γ₀`: the library's `GKPD2b` at the one-scale
    family. -/
theorem dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (hN3 : ∀ μ : Fin 4, 3 ≤ N μ) (hrN : ∀ μ : Fin 4, r₀ < N μ)
    (L : ℕ) {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b)
    (β c_rect : ℝ) {B ρ γ₀ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (halpha : gradedKPDobrushinAlpha b β c_rect (B / ρ ^ r₀) ρ ≤ 1 - γ₀)
    {Φ : (PatchLinkIdx r₀ → G) → ℝ} (hΦ_cont : Continuous Φ) (hΦ_bd : ∀ P, |Φ P| ≤ B)
    {τ u : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {h : (Link4D N → G) → ℝ} {Kh : ℝ} (hh : Measure.Obs h Kh) :
    γ₀ * gibbsVar (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) h ≤
      heatBathDirichlet (probHaar G)
        (dressedCutMidBoltzmann4D (N := N) L s β c_rect Φ τ u) h := by
  have hA : 0 ≤ B / ρ ^ r₀ := div_nonneg hB (pow_pos hρ0 r₀).le
  have key := gradedKP_dressedCutMid_heatBath_poincare_unconditional (N := N) (K_s := r₀)
    hN3 hrN L hs hb β c_rect hA hρ0.le hρ1 hγ₀_0 hγ₀_1 halpha (singleScaleWeight r₀ Φ)
    (fun k _ ↦ singleScaleWeight_continuous hΦ_cont k)
    (fun k _ P ↦ abs_singleScaleWeight_le hB hρ0 hΦ_bd k P) hτ hu hh
  rwa [gradedKPPatchPotential_singleScaleWeight hr₀ Φ] at key

/-- The sides of the half box and of the full box of a side `M₀ ≥ 8 r₀`, `r₀ ≥ 1`. -/
private lemma box_sides_of_eight_mul_le {r₀ M₀ : ℕ} (hr₀ : 1 ≤ r₀) (hM : 8 * r₀ ≤ M₀) :
    (∀ μ : Fin 4, 3 ≤ boxHalf4D M₀ μ) ∧ (∀ μ : Fin 4, r₀ < boxHalf4D M₀ μ) ∧
    (∀ μ : Fin 4, 3 ≤ boxFull4D M₀ μ) ∧ (∀ μ : Fin 4, r₀ < boxFull4D M₀ μ) := by
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · fin_cases μ
    · change 3 ≤ M₀; omega
    · change 3 ≤ 2 * M₀; omega
    · change 3 ≤ 2 * M₀; omega
    · change 3 ≤ 2 * M₀; omega
  · fin_cases μ
    · change r₀ < M₀; omega
    · change r₀ < 2 * M₀; omega
    · change r₀ < 2 * M₀; omega
    · change r₀ < 2 * M₀; omega
  · fin_cases μ
    · change 3 ≤ 2 * M₀; omega
    · change 3 ≤ 2 * M₀; omega
    · change 3 ≤ 2 * M₀; omega
    · change 3 ≤ 2 * M₀; omega
  · fin_cases μ
    · change r₀ < 2 * M₀; omega
    · change r₀ < 2 * M₀; omega
    · change r₀ < 2 * M₀; omega
    · change r₀ < 2 * M₀; omega

/-- The graded Dobrushin constant is monotone in the sizes of the coupling and of the rectangle
    coefficient. -/
private lemma gradedKPDobrushinAlpha_mono {b β β' c c' A ρ : ℝ} (hb : 0 ≤ b)
    (hβ : |β| ≤ |β'|) (hc : |c| ≤ |c'|) :
    gradedKPDobrushinAlpha b β c A ρ ≤ gradedKPDobrushinAlpha b β' c' A ρ := by
  unfold gradedKPDobrushinAlpha
  have h1 : 18 * b * |β| ≤ 18 * b * |β'| := mul_le_mul_of_nonneg_left hβ (by positivity)
  have h2 : 90 * b * |c| ≤ 90 * b * |c'| := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith

/-- **`GDX3`.** The window Poincaré bound of the dressed cut-mid weights, the hypothesis
    `hwin_poinc` of `SX3` and `SX4`, where the graded Dobrushin constant of the tube is at most
    `1 - γ₀`. -/
theorem window_poincare_of_gradedDobrushin
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hfloor_nn : 0 ≤ β_floor)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀_0 : 0 ≤ γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∀ (M₀ : ℕ) [NeZero M₀], 8 * r₀ ≤ M₀ →
      ∀ {β_eff c_rect : ℝ}, β_floor ≤ β_eff → β_eff ≤ β_target → |c_rect| ≤ C_rect →
      ∀ {Φ : (PatchLinkIdx r₀ → G) → ℝ}, Continuous Φ → IsPatchGaugeInvariant Φ →
        (∀ p, |Φ p| ≤ B_Φ) →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxHalf4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxHalf4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          ∀ {f : (Link4D (boxFull4D M₀) → G) → ℝ} {Kf : ℝ},
            Measure.Obs f Kf → IsGaugeInvariantObs f →
            γ₀ * gibbsVar (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f ≤
              heatBathDirichlet (probHaar G)
                (dressedCutMidBoltzmann4D (N := boxFull4D M₀) M₀ F.wilsonPlaq
                  β_eff c_rect Φ τ u) f) := by
  intro M₀ _ hM β_eff c_rect hlo hhi hc Φ hΦc _ hΦb
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hβ_nn : 0 ≤ β_eff := hfloor_nn.trans hlo
  have hβabs : |β_eff| ≤ |β_target| := by
    rw [abs_of_nonneg hβ_nn, abs_of_nonneg (hβ_nn.trans hhi)]
    exact hhi
  have hcabs : |c_rect| ≤ |C_rect| := hc.trans (le_abs_self _)
  have halpha : gradedKPDobrushinAlpha (d : ℝ) β_eff c_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀ :=
    (gradedKPDobrushinAlpha_mono hd0 hβabs hcabs).trans hsmall
  have hb : ∀ g, |F.wilsonPlaq g| ≤ (d : ℝ) := fun g ↦ abs_charPlaq_le_dim G F.rep g
  obtain ⟨hH3, hHr, hF3, hFr⟩ := box_sides_of_eight_mul_le hr₀ hM
  refine ⟨fun τ hτ u hu {f} {Kf} hf _ ↦ ?_, fun τ hτ u hu {f} {Kf} hf _ ↦ ?_⟩
  · exact dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin hr₀ hH3 hHr M₀
      F.continuous_wilsonPlaq hb β_eff c_rect hBΦ hρ0 hρ1 hγ₀_0 hγ₀_1 halpha hΦc hΦb hτ hu hf
  · exact dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin hr₀ hF3 hFr M₀
      F.continuous_wilsonPlaq hb β_eff c_rect hBΦ hρ0 hρ1 hγ₀_0 hγ₀_1 halpha hΦc hΦb hτ hu hf

/-- **`GDX4`.** Where the graded Dobrushin constant of the tube is at most `1 - γ₀`, the exit X
    holds at every side from some side on. -/
theorem exists_minSide_exitX_of_gradedDobrushin
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
        ExitX G F r₀ B_Φ C_rect β_floor β_target M₀ :=
  exists_minSide_exitX_of_window_poincare G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hγ₀
    (window_poincare_of_gradedDobrushin G F r₀ (by omega) hBΦ hfloor_nn hρ0 hρ1 hγ₀.le hγ₀_1
      hsmall)

/-- **`GDX5`.** The step at the large sides, with a tube whose graded Dobrushin constant is at
    most `1 - γ₀`: a cold box of a side at least `N_min` at every bare coupling above the
    window, and (UNB). No exit is taken. -/
theorem unboundedCold_of_step_and_gradedDobrushinWindow
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target c_lo ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀)
    (hS : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      StepS G F r₀ B_Φ C_rect β_floor β_target c_lo M₀) :
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G F.wilsonPlaq β_bare N ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) :=
  unboundedCold_of_step_and_window_poincare G F r₀ hr₀ hBΦ hC_rect hfloor_nn hc_lo hfl_t hγ₀ hS
    (window_poincare_of_gradedDobrushin G F r₀ (by omega) hBΦ hfloor_nn hρ0 hρ1 hγ₀.le hγ₀_1
      hsmall)

/-! ## Section 3 (`GDX6`). The tube and the step with bounds that depend on the effective
    coupling -/

/-- **`GDX6`: the profile tube.** The exit tube of a record, with the bound of the rectangle
    coefficient and the bound of the patch potential given as functions `Cfun`, `Bfun` of the
    effective coupling of the record. The other clauses are those of
    `InGeneralRangeCoupledExitTube`. -/
structure InProfileExitTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_win β_lo β_hi : ℝ) (Bfun Cfun : ℝ → ℝ) {M₀ : ℕ} [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B_win M₀) : Prop where
  hβ_lo : β_lo ≤ T.β_eff
  hβ_hi : T.β_eff ≤ β_hi
  hrect_bd : |T.c_rect| ≤ Cfun T.β_eff
  hΦ_bd : ∀ p : PatchLinkIdx r₀ → G, |T.Φ_loc p| ≤ Bfun T.β_eff
  hRw_h_bd : ∀ U : Link4D (boxHalf4D M₀) → G, |T.R_wrap_h U| ≤ 1 / 2560
  hRw_f_bd : ∀ V : Link4D (boxFull4D M₀) → G, |T.R_wrap_f V| ≤ 1 / 1280
  hElf_h_l1 : ∫ U, |T.E_lf_h U| ∂(linkHaar4D G (boxHalf4D M₀)) ≤
    (1 / 5120 : ℝ) *
      (T.z_half * dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxHalf4D M₀)
        (fun U' ↦ localPatchAction4D T.Φ_loc U' + T.R_wrap_h U'))
  hElf_f_l1 : ∫ V, |T.E_lf_f V| ∂(linkHaar4D G (boxFull4D M₀)) ≤
    (1 / 2560 : ℝ) * (T.z_half ^ 2 *
      dressedPartition4D G F.wilsonPlaq T.β_eff T.c_rect (boxFull4D M₀)
        (fun V' ↦ localPatchAction4D T.Φ_loc V' + T.R_wrap_f V'))

/-- **`GDX6`: SP, the step in the profile tube, at the side `M₀`.** For every bare coupling
    above `β_target` and every record of it in the profile tube whose effective coupling is
    above `β_target`, there is a record with one more blocking, in the profile tube, whose
    effective coupling is lower by at least `c_lo`. -/
def StepSP
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (B_win β_floor β_target c_lo : ℝ) (Bfun Cfun : ℝ → ℝ)
    (M₀ : ℕ) [NeZero M₀] : Prop :=
  ∀ {β_bare : ℝ}, β_target < β_bare →
    ∀ (T : GeneralRangeCoupledExitTheory G d F r₀ B_win M₀),
      T.β_bare = β_bare →
      InProfileExitTube G F r₀ B_win β_floor β_bare Bfun Cfun T →
      β_target < T.β_eff →
      ∃ T' : GeneralRangeCoupledExitTheory G d F r₀ B_win M₀,
        T'.β_bare = β_bare ∧
        T'.sharpnesses.length = T.sharpnesses.length + 1 ∧
        InProfileExitTube G F r₀ B_win β_floor β_bare Bfun Cfun T' ∧
        c_lo ≤ T.β_eff - T'.β_eff

/-- A record of the exit tube at the constants `B_win`, `C_win` is in the profile tube where the
    profiles at its effective coupling are at least those constants. -/
theorem profileTube_of_tube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} {B_win C_win β_lo β_hi : ℝ} {Bfun Cfun : ℝ → ℝ} {M₀ : ℕ} [NeZero M₀]
    {T : GeneralRangeCoupledExitTheory G d F r₀ B_win M₀}
    (hT : InGeneralRangeCoupledExitTube G F r₀ B_win β_lo β_hi C_win T)
    (hB : B_win ≤ Bfun T.β_eff) (hC : C_win ≤ Cfun T.β_eff) :
    InProfileExitTube G F r₀ B_win β_lo β_hi Bfun Cfun T :=
  { hβ_lo := hT.hβ_lo
    hβ_hi := hT.hβ_hi
    hrect_bd := hT.hrect_bd.trans hC
    hΦ_bd := fun p ↦ (hT.hΦ_bd p).trans hB
    hRw_h_bd := hT.hRw_h_bd
    hRw_f_bd := hT.hRw_f_bd
    hElf_h_l1 := hT.hElf_h_l1
    hElf_f_l1 := hT.hElf_f_l1 }

/-- A record of the profile tube is in the exit tube at the constants `B_win`, `C_win` where
    the profiles at its effective coupling are at most those constants. -/
theorem tube_of_profileTube
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} (hr₀ : 2 ≤ r₀) {B_win C_win β_lo β_hi : ℝ} (hB_win : 0 ≤ B_win)
    {Bfun Cfun : ℝ → ℝ} {M₀ : ℕ} [NeZero M₀]
    {T : GeneralRangeCoupledExitTheory G d F r₀ B_win M₀}
    (hT : InProfileExitTube G F r₀ B_win β_lo β_hi Bfun Cfun T)
    (hB : Bfun T.β_eff ≤ B_win) (hC : Cfun T.β_eff ≤ C_win) :
    InGeneralRangeCoupledExitTube G F r₀ B_win β_lo β_hi C_win T :=
  { hr₀ := hr₀
    hBΦ_nn := hB_win
    hβ_lo := hT.hβ_lo
    hβ_hi := hT.hβ_hi
    hrect_bd := hT.hrect_bd.trans hC
    hΦ_bd := fun p ↦ (hT.hΦ_bd p).trans hB
    hRw_h_bd := hT.hRw_h_bd
    hRw_f_bd := hT.hRw_f_bd
    hElf_h_l1 := hT.hElf_h_l1
    hElf_f_l1 := hT.hElf_f_l1 }

/-! ## Section 4 (`GDX7`, `GDX8`). The exit of the profile tube, and (UNB) from the profile
    step -/

/-- The induction of the first crossing: a state above `β_target` falls by at least `c_lo`, so
    some state at most `β_target` is reached (the private row of
    `Aperanton.StepAndExitUnboundedCold4D`, restated). -/
private lemma crossing_step_ind'
    {P : ℕ → ℝ → Prop} {β_target c_lo : ℝ}
    (hstep : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
      ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β') :
    ∀ (n : ℕ) {k : ℕ} {β : ℝ},
      P k β → β_target < β → β - β_target < ((n + 1 : ℕ) : ℝ) * c_lo →
      ∃ m : ℕ, m ≤ k + (n + 1) ∧ ∃ β_m : ℝ, P m β_m ∧ β_m ≤ β_target
  | 0, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo⟩ := hstep k β hP hgt
      have hle_t : β' ≤ β_target := by push_cast at hlt; linarith
      exact ⟨k + 1, le_rfl, β', hP', hle_t⟩
  | n + 1, k, β, hP, hgt, hlt => by
      obtain ⟨β', hP', hlo⟩ := hstep k β hP hgt
      rcases le_or_gt β' β_target with hle_t | hgt'
      · exact ⟨k + 1, by omega, β', hP', hle_t⟩
      · have hlt' : β' - β_target < ((n + 1 : ℕ) : ℝ) * c_lo := by
          have hcast : ((n + 1 + 1 : ℕ) : ℝ) * c_lo = ((n + 1 : ℕ) : ℝ) * c_lo + c_lo := by
            push_cast; ring
          linarith
        obtain ⟨m, hm_le, β_m, hPm, hle_t⟩ :=
          crossing_step_ind' hstep n hP' hgt' hlt'
        exact ⟨m, by omega, β_m, hPm, hle_t⟩

/-- **`GDX7`.** For monotone profiles whose graded Dobrushin constant at the top of the window
    is at most `1 - γ₀`, every record of the profile tube in the window is cold at every side
    from some side on. -/
theorem profileExit_cold_of_gradedDobrushin
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {β_floor β_target ρ γ₀ : ℝ} {Bfun Cfun : ℝ → ℝ}
    (hBmono : Monotone Bfun) (hCmono : Monotone Cfun)
    (hBwin : 0 ≤ Bfun β_target) (hCwin : 0 ≤ Cfun β_target)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target (Cfun β_target)
      (Bfun β_target / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
        ∀ T : GeneralRangeCoupledExitTheory G d F r₀ (Bfun β_target) M₀,
          InProfileExitTube G F r₀ (Bfun β_target) β_floor β_target Bfun Cfun T →
          GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ ≤ 1 / 80 := by
  have htarget_nn : 0 ≤ β_target := hfloor_nn.trans hfl_t
  obtain ⟨M_min, h8r_min, h3r_min, hscale_min⟩ :=
    exists_exitSide_for_generalRange_heatBath_gap d r₀ hr₀ hBwin htarget_nn hCwin hγ₀
  refine ⟨M_min, h8r_min, h3r_min, fun M₀ _ hM T hT ↦ ?_⟩
  have htube : InGeneralRangeCoupledExitTube G F r₀ (Bfun β_target) β_floor β_target
      (Cfun β_target) T :=
    tube_of_profileTube G F hr₀ hBwin hT (hBmono hT.hβ_hi) (hCmono hT.hβ_hi)
  have hβeff_abs : |T.β_eff| ≤ β_target :=
    abs_le.mpr ⟨by linarith [htube.hβ_lo], htube.hβ_hi⟩
  obtain ⟨hlen, hgap⟩ := hscale_min hM hβeff_abs htube.hrect_bd
  obtain ⟨hh, hf⟩ := window_poincare_of_gradedDobrushin G F r₀ (by omega) hBwin hfloor_nn hρ0
    hρ1 hγ₀.le hγ₀_1 hsmall M₀ (h8r_min.trans hM) htube.hβ_lo htube.hβ_hi htube.hrect_bd
    T.hΦ_cont T.hΦ_gi htube.hΦ_bd
  exact generalRangeCoupledExit_cold_of_dressedCutMid_heatBath_gap
    G F r₀ M₀ T htube hγ₀.le hlen hgap hh hf

/-- **`GDX8`.** The profile step at the large sides, for monotone profiles whose graded
    Dobrushin constant at the top of the window is at most `1 - γ₀`: a cold box of a side at
    least `N_min` at every bare coupling above the window, and (UNB). -/
theorem unboundedCold_of_profileStep_and_gradedDobrushinWindow
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {β_floor β_target c_lo ρ γ₀ : ℝ} {Bfun Cfun : ℝ → ℝ}
    (hBmono : Monotone Bfun) (hCmono : Monotone Cfun)
    (hBwin : 0 ≤ Bfun β_target) (hCwin : 0 ≤ Cfun β_target)
    (hfloor_nn : 0 ≤ β_floor)
    (hc_lo : 0 < c_lo) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target (Cfun β_target)
      (Bfun β_target / ρ ^ r₀) ρ ≤ 1 - γ₀)
    (hS : ∀ (M₀ : ℕ) [NeZero M₀], 3 * r₀ + 1 ≤ M₀ →
      StepSP G F r₀ (Bfun β_target) β_floor β_target c_lo Bfun Cfun M₀) :
    (∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G F.wilsonPlaq β_bare N ≤ 1 / 80) ∧
    UnboundedCold (swapDefect4D G F.wilsonPlaq) := by
  obtain ⟨M_min, _, h3r_min, hexit⟩ :=
    profileExit_cold_of_gradedDobrushin G F r₀ hr₀ hBmono hCmono hBwin hCwin hfloor_nn hfl_t
      hρ0 hρ1 hγ₀ hγ₀_1 hsmall
  have hevery : ∀ {β_bare : ℝ}, β_target < β_bare → ∀ N_min : ℕ,
      ∃ N : ℕ, N_min ≤ N ∧ 0 < N ∧
        swapDefect4D G F.wilsonPlaq β_bare N ≤ 1 / 80 := by
    intro β_bare hhot N_min
    have hM₀_pos : 0 < max M_min (N_min + 1) :=
      lt_of_lt_of_le (Nat.succ_pos N_min) (le_max_right _ _)
    have : NeZero (max M_min (N_min + 1)) := ⟨hM₀_pos.ne'⟩
    have hM_ge : M_min ≤ max M_min (N_min + 1) := le_max_left _ _
    have htarget_nn : 0 ≤ β_target := hfloor_nn.trans hfl_t
    have hβ_nn : 0 ≤ β_bare := htarget_nn.trans hhot.le
    have hfl_le_bare : β_floor ≤ β_bare := hfl_t.trans hhot.le
    -- the records of the bare coupling `β_bare` in the profile tube, by their number of blockings
    let P : ℕ → ℝ → Prop := fun k β ↦
      ∃ T : GeneralRangeCoupledExitTheory G d F r₀ (Bfun β_target) (max M_min (N_min + 1)),
        T.β_bare = β_bare ∧
        T.sharpnesses.length = k ∧
        T.β_eff = β ∧
        InProfileExitTube G F r₀ (Bfun β_target) β_floor β_bare Bfun Cfun T
    obtain ⟨T₀, _, hT₀_bare, hT₀_nil, hT₀_eff, _, hT₀_tube⟩ :=
      bareWilson_mem_generalRangeCoupledExitTube G F r₀ (max M_min (N_min + 1)) hr₀ hBwin hCwin
        hβ_nn hfl_le_bare le_rfl
    have hT₀_ge : β_target ≤ T₀.β_eff := by
      rw [hT₀_eff]
      exact hhot.le
    have hP0 : P 0 β_bare :=
      ⟨T₀, hT₀_bare, by simp [hT₀_nil], hT₀_eff,
        profileTube_of_tube G F hT₀_tube (hBmono hT₀_ge) (hCmono hT₀_ge)⟩
    have hP_step : ∀ (k : ℕ) (β : ℝ), P k β → β_target < β →
        ∃ β' : ℝ, P (k + 1) β' ∧ c_lo ≤ β - β' := by
      rintro k β ⟨T, hTb, hTlen, rfl, hTtube⟩ hgt
      obtain ⟨T', hT'b, hT'len, hT'tube, hlo⟩ :=
        hS (max M_min (N_min + 1)) (h3r_min.trans hM_ge) hhot T hTb hTtube hgt
      exact ⟨T'.β_eff, ⟨T', hT'b, by rw [hT'len, hTlen], rfl, hT'tube⟩, hlo⟩
    let n : ℕ := Nat.floor ((β_bare - β_target) / c_lo)
    have hdiv_lt : (β_bare - β_target) / c_lo < ((n + 1 : ℕ) : ℝ) := by
      dsimp [n]
      exact_mod_cast Nat.lt_floor_add_one ((β_bare - β_target) / c_lo)
    have hlt : β_bare - β_target < ((n + 1 : ℕ) : ℝ) * c_lo :=
      (div_lt_iff₀ hc_lo).mp hdiv_lt
    obtain ⟨m, _, β_m, ⟨T_m, hTmb, hTmlen, hTmeff, hTmtube⟩, hle_t⟩ :=
      crossing_step_ind' hP_step n hP0 hhot hlt
    have hTm_win : InProfileExitTube G F r₀ (Bfun β_target) β_floor β_target Bfun Cfun T_m :=
      { hβ_lo := hTmtube.hβ_lo
        hβ_hi := hTmeff ▸ hle_t
        hrect_bd := hTmtube.hrect_bd
        hΦ_bd := hTmtube.hΦ_bd
        hRw_h_bd := hTmtube.hRw_h_bd
        hRw_f_bd := hTmtube.hRw_f_bd
        hElf_h_l1 := hTmtube.hElf_h_l1
        hElf_f_l1 := hTmtube.hElf_f_l1 }
    have htd_cold := hexit (max M_min (N_min + 1)) hM_ge T_m hTm_win
    have : NeZero (2 ^ T_m.sharpnesses.length * max M_min (N_min + 1)) :=
      ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) hM₀_pos.ne'⟩
    have htd_eq : GradedBridgeReduction4D.theoryDefect G T_m.sideTheory
          (max M_min (N_min + 1)) =
        swapDefect4D G F.wilsonPlaq β_bare (2 ^ m * max M_min (N_min + 1)) := by
      rw [T_m.hpush,
        GradedBridgeReduction4D.theoryDefect_blockAlong G F.continuous_wilsonPlaq
          T_m.sharpnesses _ (max M_min (N_min + 1)),
        GradedBridgeReduction4D.theoryDefect_wilsonTheory G F.continuous_wilsonPlaq
          T_m.hβ_bare (2 ^ T_m.sharpnesses.length * max M_min (N_min + 1)),
        hTmb, hTmlen]
    have hswap : swapDefect4D G F.wilsonPlaq β_bare (2 ^ m * max M_min (N_min + 1)) ≤ 1 / 80 :=
      htd_eq ▸ htd_cold
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 zero_lt_two
    have hN_ge : max M_min (N_min + 1) ≤ 2 ^ m * max M_min (N_min + 1) := by
      calc max M_min (N_min + 1) = 1 * max M_min (N_min + 1) := (one_mul _).symm
        _ ≤ 2 ^ m * max M_min (N_min + 1) := Nat.mul_le_mul_right _ h2m
    exact ⟨2 ^ m * max M_min (N_min + 1),
      (Nat.le_succ N_min).trans ((le_max_right M_min (N_min + 1)).trans hN_ge),
      lt_of_lt_of_le hM₀_pos hN_ge, hswap⟩
  refine ⟨hevery, ?_⟩
  intro β_min
  have hhot : β_target < max β_min (β_target + 1) :=
    lt_of_lt_of_le (lt_add_one β_target) (le_max_right _ _)
  obtain ⟨N, _, hN_pos, hswap⟩ := hevery hhot 1
  exact ⟨max β_min (β_target + 1), le_max_left _ _, N, hN_pos, hswap⟩

/-! ## Section 5 (`GDX9`). The cold box of one record of the window, and (UNB) from records of
    the window -/

/-- **`GDX9a`.** The dressed defect of a record at the side `M₀` is the swap defect of Wilson's
    weight at the bare coupling of the record, at the side `2 ^ k * M₀` for its `k`
    blockings. -/
theorem theoryDefect_record_eq_swapDefect
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {r₀ : ℕ} {B : ℝ} {M₀ : ℕ} [NeZero M₀]
    (T : GeneralRangeCoupledExitTheory G d F r₀ B M₀) :
    GradedBridgeReduction4D.theoryDefect G T.sideTheory M₀ =
      swapDefect4D G F.wilsonPlaq T.β_bare (2 ^ T.sharpnesses.length * M₀) := by
  have : NeZero (2 ^ T.sharpnesses.length * M₀) :=
    ⟨Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)) (NeZero.ne M₀)⟩
  rw [T.hpush,
    GradedBridgeReduction4D.theoryDefect_blockAlong G F.continuous_wilsonPlaq
      T.sharpnesses _ M₀,
    GradedBridgeReduction4D.theoryDefect_wilsonTheory G F.continuous_wilsonPlaq
      T.hβ_bare (2 ^ T.sharpnesses.length * M₀)]

/-- **`GDX9b`.** Where the graded Dobrushin constant of the tube is at most `1 - γ₀`: every
    record of the window, at every side from some side on, is a cold box of Wilson's weight at
    the bare coupling of the record. -/
theorem exists_minSide_coldBox_of_windowRecord
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      ∀ (M₀ : ℕ) [NeZero M₀], M_min ≤ M₀ →
        ∀ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
          InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T →
          swapDefect4D G F.wilsonPlaq T.β_bare (2 ^ T.sharpnesses.length * M₀) ≤ 1 / 80 := by
  obtain ⟨M_min, h8, h3, hX⟩ :=
    exists_minSide_exitX_of_gradedDobrushin G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hρ0 hρ1
      hγ₀ hγ₀_1 hsmall
  refine ⟨M_min, h8, h3, fun M₀ _ hM T hT ↦ ?_⟩
  rw [← theoryDefect_record_eq_swapDefect G F T]
  exact hX M₀ hM T hT

/-- **`GDX9c`.** Where the graded Dobrushin constant of the tube is at most `1 - γ₀`: records of
    the window, at sides from some side on and at bare couplings as large as asked, give
    (UNB). No step is taken. -/
theorem unboundedCold_of_windowRecords
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    {B_Φ C_rect β_floor β_target ρ γ₀ : ℝ}
    (hBΦ : 0 ≤ B_Φ) (hC_rect : 0 ≤ C_rect)
    (hfloor_nn : 0 ≤ β_floor) (hfl_t : β_floor ≤ β_target)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) (hγ₀_1 : γ₀ ≤ 1)
    (hsmall : gradedKPDobrushinAlpha (d : ℝ) β_target C_rect (B_Φ / ρ ^ r₀) ρ ≤ 1 - γ₀) :
    ∃ M_min : ℕ, 8 * r₀ ≤ M_min ∧ 3 * r₀ + 1 ≤ M_min ∧
      ((∀ B : ℝ, ∃ M₀ : ℕ, ∃ _ : NeZero M₀, M_min ≤ M₀ ∧
          ∃ T : GeneralRangeCoupledExitTheory G d F r₀ B_Φ M₀,
            B ≤ T.β_bare ∧
            InGeneralRangeCoupledExitTube G F r₀ B_Φ β_floor β_target C_rect T) →
        UnboundedCold (swapDefect4D G F.wilsonPlaq)) := by
  obtain ⟨M_min, h8, h3, hcold⟩ :=
    exists_minSide_coldBox_of_windowRecord G F r₀ hr₀ hBΦ hC_rect hfloor_nn hfl_t hρ0 hρ1
      hγ₀ hγ₀_1 hsmall
  refine ⟨M_min, h8, h3, fun hrec B ↦ ?_⟩
  obtain ⟨M₀, _, hM, T, hB, hT⟩ := hrec B
  exact ⟨T.β_bare, hB, 2 ^ T.sharpnesses.length * M₀,
    Nat.mul_pos (Nat.two_pow_pos _) (NeZero.pos M₀), hcold M₀ hM T hT⟩
end

end Aperanton.GradedDobrushinExitAndProfileStepUnboundedCold4D
