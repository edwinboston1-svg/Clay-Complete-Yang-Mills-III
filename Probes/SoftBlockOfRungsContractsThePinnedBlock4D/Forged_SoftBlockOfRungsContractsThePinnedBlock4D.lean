import Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.PinnedBlockOscillationAlongTheRungs4D
open Aperanton.SoftBlockOfRungsContractsThePinnedBlock4D

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: the soft block with its factor
   `1 - softLam ^ 2`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ}
    (hamax0 : 0 ≤ amax) (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (hα : softAlpha amax b < 1)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) :
    OscLe (levelBlock s aSeq β Nc r 0 φ) ((1 - softLam aSeq b amax Nc r J ^ 2) * K) :=
  levelBlock_zero_oscLe_of_softBlock hs hb aSeq β Nc r J hJ h1J hamax0 hamax hα hφ hK

/- FORGED CONTROL. A false claim that must be rejected: the factor 0 in the place of
   `1 - softLam ^ 2` at every sharpness under the threshold. It would say that the pinned
   block of every continuous function takes one value at all coarsest fields as soon as the
   rungs `1` to `J - 1` are under the threshold, whatever the sharpness of the rung `0`. By
   the module's law the factor is `1 - softLam ^ 2`, and `softLam = 1` asks that the flatness
   error is 0 (the first probe's case, the sharpness zero). The statement that holds is
   taken from the module's law first; the false claim is then compared with it. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) {b : ℝ} (hb : ∀ g, |s g| ≤ b) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r J : ℕ) (hJ : J ≤ r) (h1J : 1 < J) {amax : ℝ}
    (hamax0 : 0 ≤ amax) (hamax : ∀ i, 1 ≤ i → i < J → |aSeq i| ≤ amax)
    (hα : softAlpha amax b < 1)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : OscLe (levelBlock s aSeq β Nc r J φ) K) :
    OscLe (levelBlock s aSeq β Nc r 0 φ) 0 := by
  have htrue : OscLe (levelBlock s aSeq β Nc r 0 φ)
      ((1 - softLam aSeq b amax Nc r J ^ 2) * K) :=
    levelBlock_zero_oscLe_of_softBlock hs hb aSeq β Nc r J hJ h1J hamax0 hamax hα hφ hK
  exact htrue
