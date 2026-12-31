import Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

/-!
# Probe of the slope of the swap defect through the pinned block (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.UnboundedCold
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D

/- PROBE 1 (no rung): the pinned block of the plaquette sum is the plaquette sum. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (V : Link4D Nc → G) :
    pinnedBlock s aSeq β Nc 0 (plaqSum s) V = plaqSum s V :=
  pinnedBlock_zero_rungs hs aSeq β Nc _ V

/- PROBE 2 (the sharpness 0, one rung or more): the pinned block does not move with the
   coarsest field. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hφ : Continuous φ)
    (V V' : Link4D Nc → G) :
    pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) φ V =
      pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) φ V' := by
  rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hφ V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hφ V']

/- PROBE 3 (the bed of the slope bound at the sharpness 0): the oscillation is 0, the centres
   are Wilson's means of the cells, and the bound is the mismatch of the centres alone. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) {M_b : ℕ} [NeZero M_b] (r : ℕ)
    {ι_h ι_f : Type*} [Fintype ι_h] [Fintype ι_f]
    (φ_h : ι_h → (Link4D (scaleBox4D (r + 1) (boxHalf4D M_b)) → G) → ℝ)
    (φ_f : ι_f → (Link4D (scaleBox4D (r + 1) (boxFull4D M_b)) → G) → ℝ)
    (hφ_h : ∀ c, Continuous (φ_h c)) (hφ_f : ∀ c, Continuous (φ_f c))
    (hsum_h : ∀ U, ∑ c, φ_h c U = plaqSum s U)
    (hsum_f : ∀ U, ∑ c, φ_f c U = plaqSum s U) :
    |defectSlope s β (2 ^ (r + 1) * M_b)| ≤
      |2 * ∑ c, ymExpect4D G s β (scaleBox4D (r + 1) (boxHalf4D M_b)) (φ_h c) -
        ∑ c, ymExpect4D G s β (scaleBox4D (r + 1) (boxFull4D M_b)) (φ_f c)| := by
  have h := abs_defectSlope_le_of_pinnedBlock_osc hs (fun _ ↦ 0) (fun _ ↦ 0) β (r + 1)
    φ_h φ_f hφ_h hφ_f hsum_h hsum_f
    (fun c ↦ ymExpect4D G s β (scaleBox4D (r + 1) (boxHalf4D M_b)) (φ_h c))
    (fun c ↦ ymExpect4D G s β (scaleBox4D (r + 1) (boxFull4D M_b)) (φ_f c))
    (K₀ := 0)
    (fun c V ↦ by
      rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β (boxHalf4D M_b) r (hφ_h c) V]
      simp)
    (fun c V ↦ by
      rw [pinnedBlock_zero_sharpness_eq_ymExpect4D hs β (boxFull4D M_b) r (hφ_f c) V]
      simp)
    le_rfl
  simpa using h

/- PROBE 4 (the count of the plan): sixteen cells a side in the full base box. -/
example : (16 : ℝ) * ((8 : ℕ) : ℝ) ^ 4 = 65536 := by norm_num
