/-
  Aperanton.FourPointCumulantThroughALadderOfRungs4D
  An exact identity with no hypothesis on the weight: through a ladder of block steps, the
  fourth-cumulant polynomial of four functions of the finest field under Wilson's mean equals
  that of their pinned blocks under the coarsest weight plus explicit defect terms (mean
  conditional covariances and the four-fold defect); the frame in which the four-point cumulant of
  the fourth named statement is carried through the rungs; it closes no named statement.
-/
import Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
import Aperanton.LatticePlanarSquareCumulant4D

set_option linter.style.header false

/-!
THE FOUR-POINT CUMULANT THROUGH A LADDER OF RUNGS

WHAT IT BINDS. Wilson's expectation `ymExpect4D` on the finest box `scaleBox4D r Nc` of a
ladder of `r` block steps with the stapled kernels of sharpnesses `aSeq`; the ladder's
coarsest weight `iterStapledBoltzmann4D` with its Gibbs mean; the pinned block `pinnedBlock`
of a function of the finest field (its mean at a fixed coarsest field); the connected
four-site cumulant `connSiteCumulant4`, in which the fourth named statement of the finish
line is typed.

WHAT IT PROVES.
* `ladderMean`, `cum4Of`, `pairDefect`, `pairCoarse`, `quadDefect` (definitions): the mean
  under the coarsest weight; the fourth-cumulant polynomial of four functions under a mean;
  the coarse mean of the pinned block of a product minus the product of the pinned blocks,
  for two and for four functions; the coarse mean of a product of two pinned blocks.
* `ladderMean_sub`: the coarsest mean of a difference of continuous functions.
* `ymExpect4D_eq_ladderMean_pinnedBlock`: Wilson's mean is the coarsest mean of the pinned
  block (the library's tower law in these words).
* `cum4Of_fine_sub_cum4Of_pinnedBlock`: THE LAW OF TOTAL CUMULANCE THROUGH THE LADDER, as an
  identity: the fourth-cumulant polynomial of four continuous functions of the finest field
  minus that of their pinned blocks under the coarsest weight is the four-fold defect minus,
  for each of the three pairings, the pair defect of one pair times the fine mean of the
  other pair plus the coarse pair mean of the first times the pair defect of the second.
* `connSiteCumulant4_eq_cum4Of`: the connected four-site cumulant is the fourth-cumulant
  polynomial of the centred values under Wilson's mean.

FROM WHICH HYPOTHESES. Continuity only. These are exact identities; no estimate is made, and
the sizes of the defects are what the fourth named statement asks beyond them.

THE DOMAIN. Compact second countable Hausdorff groups, every continuous plaquette function,
every coupling, every coarsest box, every number of rungs and every sharpness sequence.
-/

namespace Aperanton.FourPointCumulantThroughALadderOfRungs4D

open MeasureTheory
open Aperanton.LatticeGaugeModel4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.SlopeOfTheSwapDefectFromTheMeanSquareComparison4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.LatticePlanarSquareCumulant4D

/-- The mean of a function of the coarsest field under the ladder's coarsest weight. -/
noncomputable def ladderMean (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (ψ : (Link4D Nc → G) → ℝ) : ℝ :=
  Aperanton.Measure.gibbs (probHaar G) (iterStapledBoltzmann4D G s aSeq β Nc r) ψ

/-- The fourth-cumulant polynomial of four functions under a mean `E`: the mean of the
    product minus the three products of the means of the pairs. -/
noncomputable def cum4Of {Ω : Type*} (E : (Ω → ℝ) → ℝ) (F : Fin 4 → Ω → ℝ) : ℝ :=
  E (fun ω ↦ F 0 ω * F 1 ω * F 2 ω * F 3 ω) -
    E (fun ω ↦ F 0 ω * F 1 ω) * E (fun ω ↦ F 2 ω * F 3 ω) -
    E (fun ω ↦ F 0 ω * F 2 ω) * E (fun ω ↦ F 1 ω * F 3 ω) -
    E (fun ω ↦ F 0 ω * F 3 ω) * E (fun ω ↦ F 1 ω * F 2 ω)

/-- The pair defect: the coarse mean of the pinned block of a product of two functions minus
    the product of their pinned blocks (the mean conditional covariance). -/
noncomputable def pairDefect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B : (Link4D (scaleBox4D r Nc) → G) → ℝ) : ℝ :=
  ladderMean G s aSeq β Nc r (fun V ↦
    pinnedBlock s aSeq β Nc r (fun U ↦ A U * B U) V -
      pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V)

/-- The coarse mean of the product of the pinned blocks of two functions. -/
noncomputable def pairCoarse (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (A B : (Link4D (scaleBox4D r Nc) → G) → ℝ) : ℝ :=
  ladderMean G s aSeq β Nc r (fun V ↦
    pinnedBlock s aSeq β Nc r A V * pinnedBlock s aSeq β Nc r B V)

/-- The four-fold defect: the coarse mean of the pinned block of the product of four
    functions minus the product of their pinned blocks. -/
noncomputable def quadDefect (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (F : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ) : ℝ :=
  ladderMean G s aSeq β Nc r (fun V ↦
    pinnedBlock s aSeq β Nc r (fun U ↦ F 0 U * F 1 U * F 2 U * F 3 U) V -
      pinnedBlock s aSeq β Nc r (F 0) V * pinnedBlock s aSeq β Nc r (F 1) V *
        pinnedBlock s aSeq β Nc r (F 2) V * pinnedBlock s aSeq β Nc r (F 3) V)

/-- The coarsest mean of a difference of two continuous functions is the difference of the
    means. -/
theorem ladderMean_sub
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {f h : (Link4D Nc → G) → ℝ} (hf : Continuous f) (hh : Continuous h) :
    ladderMean G s aSeq β Nc r (fun V ↦ f V - h V) =
      ladderMean G s aSeq β Nc r f - ladderMean G s aSeq β Nc r h := by
  have hW : Continuous (iterStapledBoltzmann4D G s aSeq β Nc r) :=
    continuous_iterStapledWeight G hs aSeq Nc r (continuous_wilsonBoltzmann4D G hs β)
  have hf' : Integrable (fun V ↦ iterStapledBoltzmann4D G s aSeq β Nc r V * f V)
      (Aperanton.Measure.conf (probHaar G)) :=
    integrable_continuous_linkHaar4D G (hW.mul hf)
  have hh' : Integrable (fun V ↦ iterStapledBoltzmann4D G s aSeq β Nc r V * h V)
      (Aperanton.Measure.conf (probHaar G)) :=
    integrable_continuous_linkHaar4D G (hW.mul hh)
  unfold ladderMean Aperanton.Measure.gibbs
  rw [← sub_div]
  congr 1
  rw [← integral_sub hf' hh']
  apply integral_congr_ae
  filter_upwards with V
  ring

/-- Wilson's mean of a continuous function of the finest field is the coarsest mean of its
    pinned block. -/
theorem ymExpect4D_eq_ladderMean_pinnedBlock
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {φ : (Link4D (scaleBox4D r Nc) → G) → ℝ} (hφ : Continuous φ) :
    ymExpect4D G s β (scaleBox4D r Nc) φ =
      ladderMean G s aSeq β Nc r (pinnedBlock s aSeq β Nc r φ) :=
  ymExpect4D_eq_gibbs_pinnedBlock G hs aSeq β Nc r hφ

/-- **The law of total cumulance through a ladder of rungs.** For four continuous functions
    of the finest field: their fourth-cumulant polynomial under Wilson's mean minus that of
    their pinned blocks under the coarsest weight is the four-fold defect minus, for each of
    the three pairings, the pair defect of the first pair times the fine mean of the second
    pair plus the coarse pair mean of the first pair times the pair defect of the second. -/
theorem cum4Of_fine_sub_cum4Of_pinnedBlock
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    {F : Fin 4 → (Link4D (scaleBox4D r Nc) → G) → ℝ} (hF : ∀ i, Continuous (F i)) :
    cum4Of (ymExpect4D G s β (scaleBox4D r Nc)) F -
        cum4Of (ladderMean G s aSeq β Nc r) (fun i ↦ pinnedBlock s aSeq β Nc r (F i)) =
      quadDefect G s aSeq β Nc r F -
        (pairDefect G s aSeq β Nc r (F 0) (F 1) *
            ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ F 2 U * F 3 U) +
          pairCoarse G s aSeq β Nc r (F 0) (F 1) *
            pairDefect G s aSeq β Nc r (F 2) (F 3)) -
        (pairDefect G s aSeq β Nc r (F 0) (F 2) *
            ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ F 1 U * F 3 U) +
          pairCoarse G s aSeq β Nc r (F 0) (F 2) *
            pairDefect G s aSeq β Nc r (F 1) (F 3)) -
        (pairDefect G s aSeq β Nc r (F 0) (F 3) *
            ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ F 1 U * F 2 U) +
          pairCoarse G s aSeq β Nc r (F 0) (F 3) *
            pairDefect G s aSeq β Nc r (F 1) (F 2)) := by
  have c01 : Continuous (fun U ↦ F 0 U * F 1 U) := (hF 0).mul (hF 1)
  have c23 : Continuous (fun U ↦ F 2 U * F 3 U) := (hF 2).mul (hF 3)
  have c02 : Continuous (fun U ↦ F 0 U * F 2 U) := (hF 0).mul (hF 2)
  have c13 : Continuous (fun U ↦ F 1 U * F 3 U) := (hF 1).mul (hF 3)
  have c03 : Continuous (fun U ↦ F 0 U * F 3 U) := (hF 0).mul (hF 3)
  have c12 : Continuous (fun U ↦ F 1 U * F 2 U) := (hF 1).mul (hF 2)
  have c0123 : Continuous (fun U ↦ F 0 U * F 1 U * F 2 U * F 3 U) :=
    (((hF 0).mul (hF 1)).mul (hF 2)).mul (hF 3)
  have cm : ∀ i, Continuous (pinnedBlock s aSeq β Nc r (F i)) := fun i ↦
    continuous_pinnedBlock G hs aSeq β Nc r (hF i)
  have m01 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 0) V * pinnedBlock s aSeq β Nc r (F 1) V) :=
    (cm 0).mul (cm 1)
  have m23 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 2) V * pinnedBlock s aSeq β Nc r (F 3) V) :=
    (cm 2).mul (cm 3)
  have m02 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 0) V * pinnedBlock s aSeq β Nc r (F 2) V) :=
    (cm 0).mul (cm 2)
  have m13 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 1) V * pinnedBlock s aSeq β Nc r (F 3) V) :=
    (cm 1).mul (cm 3)
  have m03 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 0) V * pinnedBlock s aSeq β Nc r (F 3) V) :=
    (cm 0).mul (cm 3)
  have m12 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 1) V * pinnedBlock s aSeq β Nc r (F 2) V) :=
    (cm 1).mul (cm 2)
  have m0123 : Continuous (fun V ↦
      pinnedBlock s aSeq β Nc r (F 0) V * pinnedBlock s aSeq β Nc r (F 1) V *
        pinnedBlock s aSeq β Nc r (F 2) V * pinnedBlock s aSeq β Nc r (F 3) V) :=
    (((cm 0).mul (cm 1)).mul (cm 2)).mul (cm 3)
  have L4 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c0123) m0123
  have P01 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c01) m01
  have P23 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c23) m23
  have P02 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c02) m02
  have P13 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c13) m13
  have P03 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c03) m03
  have P12 := ladderMean_sub hs aSeq β Nc r
    (continuous_pinnedBlock G hs aSeq β Nc r c12) m12
  have T4 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c0123
  have T01 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c01
  have T23 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c23
  have T02 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c02
  have T13 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c13
  have T03 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c03
  have T12 := ymExpect4D_eq_ladderMean_pinnedBlock hs aSeq β Nc r c12
  simp only [cum4Of, quadDefect, pairDefect, pairCoarse]
  rw [L4, P01, P23, P02, P13, P03, P12, T4, T01, T23, T02, T13, T03, T12]
  ring

/-- The connected four-site cumulant of a lattice field is the fourth-cumulant polynomial of
    its centred values at the four sites under Wilson's mean. -/
theorem connSiteCumulant4_eq_cum4Of
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (σ : Fin 4 → Site4D N) :
    connSiteCumulant4 G s β N φ σ =
      cum4Of (ymExpect4D G s β N) (fun i ↦ centred s β N φ (σ i)) := by
  simp only [connSiteCumulant4, cum4Of, Fin.prod_univ_four]

end Aperanton.FourPointCumulantThroughALadderOfRungs4D
