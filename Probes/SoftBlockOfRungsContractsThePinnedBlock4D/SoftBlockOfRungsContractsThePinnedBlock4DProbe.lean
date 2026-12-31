import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

/-!
# Probe of the soft block of rungs (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold Aperanton.RungOrbitUnboundedCold4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

/- PROBE 1 (the Dobrushin constant at the sharpness zero): it is 0. -/
example (b : ℝ) : softAlpha 0 b = 0 := by
  rw [softAlpha_eq]
  simp

/- PROBE 2 (the threshold in one number): at `amax b < 1 / 9216` the constant is below 1. -/
example (amax b : ℝ) (h : amax * b < 1 / 9216) : softAlpha amax b < 1 := by
  have h1 := softAlpha_le amax b
  linarith

/- PROBE 3 (the sharpness zero at the rungs `1` to `J - 1`, `J ≥ 3`): the likelihood of a
   coarsest field takes one value at all upper configurations. The flatness error is 0. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (hr : 0 < r) (hJ3 : 3 ≤ J)
    (h0 : ∀ i, 1 ≤ i → i < J → aSeq i = 0)
    (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    lowLik s aSeq Nc r J hJ hr (by omega) V ω' = lowLik s aSeq Nc r J hJ hr (by omega) V ω := by
  have hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ (0 : ℝ) := fun i h1 h2 ↦ by
    rw [h0 i h1 h2, abs_zero]
  have ha : softAlpha 0 b = 0 := by
    rw [softAlpha_eq]
    simp
  have hα : softAlpha 0 b < 1 := by
    rw [ha]
    norm_num
  have hE : softErr aSeq b 0 Nc r J = 0 := by
    unfold softErr
    rw [ha, zero_pow (by omega), mul_zero, zero_div]
  have h := lowLik_flat hs hb aSeq Nc r J hJ hr (by omega) (le_refl 0) hamax hα V ω ω'
  rw [hE] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/- PROBE 4 (the soft block at the sharpness zero, `J ≥ 3`): the factor is 0, the cut of
   root 973 read through the soft block. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (hJ3 : 3 ≤ J)
    (h0 : ∀ i, 1 ≤ i → i < J → aSeq i = 0)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) :
    OscLe (levelBlock s aSeq β Nc r 0 φ) 0 := by
  have hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ (0 : ℝ) := fun i h1 h2 ↦ by
    rw [h0 i h1 h2, abs_zero]
  have ha : softAlpha 0 b = 0 := by
    rw [softAlpha_eq]
    simp
  have hα : softAlpha 0 b < 1 := by
    rw [ha]
    norm_num
  have hE : softErr aSeq b 0 Nc r J = 0 := by
    unfold softErr
    rw [ha, zero_pow (by omega), mul_zero, zero_div]
  have hl : softLam aSeq b 0 Nc r J = 1 := by
    unfold softLam
    rw [hE, add_zero, div_self (botLo_pos aSeq b Nc).ne', one_pow]
  have h := levelBlock_zero_oscLe_of_softBlock hs hb aSeq β Nc r J hJ (by omega) (le_refl 0)
    hamax hα hφ hK
  rw [hl] at h
  simpa using h

/- PROBE 5 (no stiff rung above the block): every rung `J ≤ j < r` carries the free
   factor. -/
example (J r : ℕ) :
    ∏ j ∈ Finset.Ico J r,
        (if (fun _ : ℕ ↦ False) j then 1 + (fun _ : ℕ ↦ (0 : ℝ)) j else (16 : ℝ)) ≤
      (16 : ℝ) ^ ((Finset.Ico J r).filter (fun j ↦ ¬ (fun _ : ℕ ↦ False) j)).card *
        Real.exp (∑ j ∈ Finset.Ico J r, (fun _ : ℕ ↦ (0 : ℝ)) j) :=
  prod_Ico_two_regimes_le (fun _ ↦ False) (fun _ ↦ 0) (fun _ ↦ le_refl 0) J r

/- PROBE 6 (the walk of root 971 through the walk of this module): the three regimes of root
   971 give base cells of bounded oscillation, and the walk from base cells gives unbounded
   cold from the hypotheses of `unboundedCold_of_three_regimes`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M_b : ℕ} [NeZero M_b]
    {C_h C_f n_x : ℕ} {K_fine E ρ : ℝ} (hKf : 0 ≤ K_fine)
    (hc : 0 < ((C_h : ℝ) + (C_f : ℝ) / 2) *
      (2 * (K_fine * (16 : ℝ) ^ n_x * Real.exp E)) + ρ)
    (hreg : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M_b) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M_b) ≤ 1 / 75 →
      ∃ (aSeq_h aSeq_f : ℕ → ℝ) (V₀_h : Link4D (boxHalf4D M_b) → G)
        (V₀_f : Link4D (boxFull4D M_b) → G),
        ThreeRegimeRungsHyp L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k K_fine n_x E
          C_h ∧
        ThreeRegimeRungsHyp L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k K_fine n_x E
          C_f ∧
        |2 * pinnedBlock L.carrier.wilsonPlaq aSeq_h β (boxHalf4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_h -
            pinnedBlock L.carrier.wilsonPlaq aSeq_f β (boxFull4D M_b) k
              (plaqSum L.carrier.wilsonPlaq) V₀_f| ≤ ρ * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hs := L.carrier.continuous_wilsonPlaq
  have hK₀ : (0 : ℝ) ≤ K_fine * (16 : ℝ) ^ n_x * Real.exp E :=
    mul_nonneg (mul_nonneg hKf (by positivity)) (Real.exp_pos _).le
  refine unboundedCold_of_baseCells_osc L (M_b := M_b) hK₀ hc fun k β hβ hcold ↦ ?_
  obtain ⟨aSeq_h, aSeq_f, V₀_h, V₀_f, hh, hf, hsh⟩ := hreg k β hβ hcold
  exact ⟨aSeq_h, aSeq_f, V₀_h, V₀_f, baseCellsOsc_of_threeRegimeRungs hs hKf hh le_rfl,
    baseCellsOsc_of_threeRegimeRungs hs hKf hf le_rfl, hsh⟩
