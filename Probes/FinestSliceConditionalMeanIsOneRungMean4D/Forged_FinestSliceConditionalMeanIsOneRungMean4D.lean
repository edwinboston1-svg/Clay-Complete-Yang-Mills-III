import Aperanton.FinestSliceConditionalMeanIsOneRungMean4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D

/- FORGED CONTROL. A false claim that must be rejected: the slice's conditional mean is claimed
   to be TWICE the one-rung conditional mean. (The claim is false: for the constant function
   `1` both conditional means are `1`.) -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
    (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (P : TrajLink4D Nc (r + 1) → Prop) [DecidablePred P]
    (hP : ∀ p : TrajLink4D Nc (r + 1), P p → p.1.1 = r)
    (F : (Link4D (scaleBox4D (r + 1) Nc) → G) → ℝ)
    (V : Link4D Nc → G) (ω : TrajLink4D Nc (r + 1) → G) :
    trajCondExpect G s aSeq β₀ Nc (r + 1) P (fun ω' ↦ F (trajTopConfig V ω')) V ω =
      2 * stepSetCondExpect G (Nf := scaleBox4D (r + 1) Nc) (Nc := scaleBox4D r Nc)
        s (aSeq r) β₀ (finestLinkSet P) F
        (trajLevelConfig V ω r (Nat.le_succ r)) (trajTopConfig V ω) :=
  trajCondExpect_finestLevel_eq_stepSetCondExpect G hs aSeq β₀ Nc r P hP F V ω
