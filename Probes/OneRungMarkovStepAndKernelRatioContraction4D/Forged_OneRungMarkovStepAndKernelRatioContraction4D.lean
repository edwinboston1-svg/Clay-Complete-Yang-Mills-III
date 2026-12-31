import Aperanton.OneRungMarkovStepAndKernelRatioContraction4D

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

/- THE KNOWN ANSWERS, FROM THE MODULE'S OWN LAWS: the level block at the level 0 reads the
   coarsest field alone; the level block at the finest level is the function at the finest
   configuration. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc (r + 1) → G) :
    levelBlock s aSeq β Nc (r + 1) 0 φ V ω = levelBlock s aSeq β Nc (r + 1) 0 φ V ω' :=
  levelBlock_eq_of_levelConfig_eq hs aSeq β Nc (r + 1) (Nat.zero_le _) φ rfl

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    levelBlock s aSeq β Nc (r + 1) (r + 1) φ V ω = φ (trajTopConfig V ω) :=
  levelBlock_finest_eq hs aSeq β Nc (r + 1) φ V ω

/- FORGED CONTROL. A false claim that must be rejected: the level block at the FINEST level
   reads the coarsest field alone. By the second known answer it would say that the function
   takes one value at all finest configurations over one coarsest field; a ladder of at
   least one rung has every finest configuration over every coarsest field, so the claim
   fails for every function that is not constant. The statement that holds (at the level 0)
   is taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (φ : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω ω' : TrajLink4D Nc (r + 1) → G) :
    levelBlock s aSeq β Nc (r + 1) (r + 1) φ V ω =
      levelBlock s aSeq β Nc (r + 1) (r + 1) φ V ω' := by
  have htrue : levelBlock s aSeq β Nc (r + 1) 0 φ V ω =
      levelBlock s aSeq β Nc (r + 1) 0 φ V ω' :=
    levelBlock_eq_of_levelConfig_eq hs aSeq β Nc (r + 1) (Nat.zero_le _) φ rfl
  exact htrue
