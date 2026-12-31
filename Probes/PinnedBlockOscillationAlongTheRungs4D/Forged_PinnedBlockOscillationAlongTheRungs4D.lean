import Aperanton.PinnedBlockOscillationAlongTheRungs4D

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

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: the oscillation of the level block of a sum
   over children is at most the NUMBER OF CHILDREN times a common bound of theirs. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {ι' : Type*} (t : Finset ι') (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ' : ∀ c' ∈ t, Continuous (φ' c')) {K : ℝ}
    (hK : ∀ c' ∈ t, OscLe (levelBlock s aSeq β Nc r (j + 1) (φ' c')) K) :
    OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U)) ((t.card : ℝ) * K) :=
  levelBlock_oscLe_sum_children hs aSeq β Nc r j t φ' hφ' hK

/- FORGED CONTROL. A false claim that must be rejected: the same hypotheses give the bound
   with the number of children left out (a rung that costs nothing with no rung statement).
   The statement that holds is taken from the module's law first; the false claim is then
   compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r j : ℕ)
    {ι' : Type*} (t : Finset ι') (φ' : ι' → (Link4D (scaleBox4D r Nc) → G) → ℝ)
    (hφ' : ∀ c' ∈ t, Continuous (φ' c')) {K : ℝ}
    (hK : ∀ c' ∈ t, OscLe (levelBlock s aSeq β Nc r (j + 1) (φ' c')) K) :
    OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U)) K := by
  have htrue :
      OscLe (levelBlock s aSeq β Nc r j (fun U ↦ ∑ c' ∈ t, φ' c' U)) ((t.card : ℝ) * K) :=
    levelBlock_oscLe_sum_children hs aSeq β Nc r j t φ' hφ' hK
  exact htrue
