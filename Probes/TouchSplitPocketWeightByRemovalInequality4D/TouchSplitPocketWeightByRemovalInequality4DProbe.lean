import Aperanton.TouchSplitPocketWeightByRemovalInequality4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungFourPointRatioEnlargement4D
open Aperanton.TouchSplitPocketWeightByRemovalInequality4D

/- PROBE 1 (the gluing on a two-point index set). On `Bool` split by `b = true`, the glued
   function of `(fun _ ↦ 1, fun _ ↦ 2)` is `1` at `true` and `2` at `false`. -/
example : glueSplit (fun b : Bool ↦ b = true) ((fun _ ↦ (1 : ℕ)), (fun _ ↦ (2 : ℕ))) true = 1 :=
  glueSplit_of_pos (fun b : Bool ↦ b = true) ((fun _ ↦ (1 : ℕ)), (fun _ ↦ (2 : ℕ))) rfl

example : glueSplit (fun b : Bool ↦ b = true) ((fun _ ↦ (1 : ℕ)), (fun _ ↦ (2 : ℕ))) false = 2 :=
  glueSplit_of_neg (fun b : Bool ↦ b = true) ((fun _ ↦ (1 : ℕ)), (fun _ ↦ (2 : ℕ)))
    (by decide)

/- PROBE 2 (the degenerate instance: the empty region). No link touches the empty region, no
   plaquette touches it, no coarse link is active for it, and its cost is `0`. -/
example {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (e : Link4D Nf) :
    ¬ linkTouchesRegion hNf (∅ : Finset (Site4D Nc)) e :=
  fun h ↦ Or.elim h (Finset.notMem_empty _) (Finset.notMem_empty _)

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (a β : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    touchCost R hNf a β (∅ : Finset (Site4D Nc)) Vc U = 0 :=
  touchCost_empty R hNf a β Vc U

/- PROBE 3 (the gain with no bad cell). At `B = ∅` the hypothesis on the bad cells asks nothing
   and the gain reads `touchFactor ≤ C_K^|active| exp (-(0 * m))`. -/
example (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β)
    (Λ : Finset (Site4D Nc)) {δ_f δ_w : ℝ} (hδf : 0 ≤ δ_f) (hgap : 256 * δ_f ≤ δ_w)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    touchFactor G R hNf a β Λ Vc U ≤
      (Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2))) ^
          (regActiveCoarseLinks Nc Λ).card *
        Real.exp (-((((∅ : Finset (Site4D Nc)).card : ℕ) : ℝ) *
          min (β * δ_f) (a * (δ_w / 2 - 128 * δ_f)))) :=
  touchFactor_le_of_badCells G R hd hNf ha hβ Λ ∅ (Finset.empty_subset Λ) hδf hgap Vc U
    (fun z hz ↦ absurd hz (Finset.notMem_empty z))

/- PROBE 4 (the claim of the control is false). Both factors are positive, so the density of
   the block step equals their product with no constant only if `exp (β d |touch|) = 1`; at
   `β d |touch| = 1` the constant is `e > 1`. -/
example : ¬ (Real.exp 1 = 1) := by
  have h : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  intro heq
  linarith
