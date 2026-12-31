import Aperanton.OneRungMarkovStepAndKernelRatioContraction4D

/-!
# Probe of the one-rung Markov step and its contraction (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.OneRungMarkovStepAndKernelRatioContraction4D

/- PROBE 1 (the level 0 reads the coarsest field alone): at one coarsest field the level
   block at the level 0 takes one value at all trajectories. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r 0 φ V ω = levelBlock s aSeq β Nc r 0 φ V ω' :=
  levelBlock_eq_of_levelConfig_eq hs aSeq β Nc r (Nat.zero_le r) φ rfl

/- PROBE 2 (the finest level): the level block is the function at the finest
   configuration. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc r → G) :
    levelBlock s aSeq β Nc r r φ V ω = φ (trajTopConfig V ω) :=
  levelBlock_finest_eq hs aSeq β Nc r φ V ω

/- PROBE 3 (the sharpness zero through the ratio theorem): the factor is 0, the answer of
   root 973. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s (fun _ ↦ 0) β Nc (r + 1) (0 + 1) φ) K) :
    OscLe (levelBlock s (fun _ ↦ 0) β Nc (r + 1) 0 φ) 0 := by
  have h := levelBlock_oscLe_of_sharpness hs hb (fun _ ↦ 0) β Nc (r + 1) (Nat.succ_pos r)
    hφ hK
  simpa using h

/- PROBE 4 (a positive sharpness under the threshold): the soft rung statement. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hsm : a₀ * b * (Fintype.card (Link4D (scaleBox4D 0 Nc)) : ℝ) ≤ 1 / 256)
    {ι ι' : Type*} [Fintype ι'] [DecidableEq ι]
    (φ : ι → (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (φ' : ι' → (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ) (parent : ι' → ι)
    (hφ' : ∀ c', Continuous (φ' c'))
    (hsum : ∀ (c : ι) (U : Link4D (scaleBox4D (r + 1) Nc) → G),
      φ c U = ∑ c' ∈ Finset.univ.filter (fun c' ↦ parent c' = c), φ' c' U)
    (hcard : ∀ c : ι, (Finset.univ.filter (fun c' ↦ parent c' = c)).card ≤ 16)
    (hK : ∀ c' : ι', OscLe (levelBlock s (fun _ ↦ a₀) β Nc (r + 1) (0 + 1) (φ' c')) 2)
    (c : ι) :
    OscLe (levelBlock s (fun _ ↦ a₀) β Nc (r + 1) 0 (φ c)) (2 / 2) :=
  softRung_of_small_sharpness hs hb (fun _ ↦ a₀) β Nc (r + 1) (Nat.succ_pos r)
    (by rw [abs_of_pos ha₀]; exact hsm) φ φ' parent hφ' hsum hcard 2 (by norm_num) hK c
