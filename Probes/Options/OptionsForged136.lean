/-
  OptionsForged136.lean -- G136 (the Clay spec page's section 79): row SM1 handed twists whose
  value at `0` is not known to be `1`.  `sum_sectorRatio` asks `τ 0 = 1`; here `τ a = 1` is known
  at another element `a`.
  Expected: REFUSED, one error, an application type mismatch at `h`.
-/
import Aperanton.ColdBoxSectorMeans4D

open Aperanton.LatticeGaugeModel4D Aperanton.CentreFluxSwapSplit4D
open Aperanton.ColdBoxSectorMeans4D

theorem forged136 {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {A : Type*} [AddCommGroup A] [Fintype A]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ) (τ : A → Fin 4 → G) (a : A)
    (h : τ a = 1) (U : Link4D N → G) :
    ∑ ψ : AddChar A ℂ, sectorRatio G s β τ ψ U = 1 :=
  sum_sectorRatio G s β (τ := τ) h U
