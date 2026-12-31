import Aperanton.PinnedBlockOscillationAlongTheRungs4D

/-!
# Probe of the oscillation of the pinned block along the rungs (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.Klitys
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D

/- PROBE 1 (three rungs: one stiff with `ε = 0`, one soft, one that is neither): the product
   of the factors `1`, `1 / 2`, `16` is within the bound of the three regimes. -/
example :
    ∏ j ∈ Finset.range 3,
        (if j = 0 then 1 + (0 : ℝ) else if j = 1 then (1 / 2 : ℝ) else 16) ≤
      (16 : ℝ) ^ ((Finset.range 3).filter (fun j ↦ ¬ j = 0 ∧ ¬ j = 1)).card *
        Real.exp (∑ _j ∈ Finset.range 3, (0 : ℝ)) :=
  prod_three_regimes_le (fun j ↦ j = 0) (fun j ↦ j = 1) (fun _ ↦ 0) (fun _ ↦ le_rfl) 3

/- PROBE 2 (the level 0): the level block at the level 0 is the pinned block of root 970, at
   every trajectory. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ)
    (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r 0 φ V ω = levelBlock s aSeq β Nc r 0 φ V ω' := by
  rw [← pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V ω,
    ← pinnedBlock_eq_levelBlock_zero hs aSeq β Nc r hφ V ω']

/- PROBE 3 (the bed at the sharpness 0, one rung or more): the level block at the level 0
   has oscillation 0. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hφ : Continuous φ) :
    OscLe (levelBlock s (fun _ ↦ 0) β Nc (r + 1) 0 φ) 0 := by
  intro V ω V' ω'
  rw [← pinnedBlock_eq_levelBlock_zero hs (fun _ ↦ 0) β Nc (r + 1) hφ V ω,
    ← pinnedBlock_eq_levelBlock_zero hs (fun _ ↦ 0) β Nc (r + 1) hφ V' ω',
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hφ V,
    pinnedBlock_zero_sharpness_eq_ymExpect4D hs β Nc r hφ V']
  simp

/- PROBE 4 (the free factor with no child): the level block of the empty sum has
   oscillation 0. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    (φ' : ℕ → (Link4D (scaleBox4D r Nc) → G) → ℝ) :
    OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ (∅ : Finset ℕ), φ' c' U)) 0 := by
  have h := levelBlock_oscLe_sum_children hs aSeq β Nc r j (∅ : Finset ℕ) φ' (K := 0)
    (fun c' hc' ↦ absurd hc' (Finset.notMem_empty c'))
    (fun c' hc' ↦ absurd hc' (Finset.notMem_empty c'))
  simpa using h
