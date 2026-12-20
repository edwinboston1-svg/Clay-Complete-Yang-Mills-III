/-
  Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
  The engine of root 1407 in a fixed gauge of the kept links. The decimated weight of root 497 is
  gauge invariant; for a set of kept links that a gauge transformation sets to one, the covariance
  bound, the bound of the swap defect and the cold window of root 1407 ask the row sums of the
  Kantorovich matrix only at the kept links outside the set, and only over such links.
-/
import Aperanton.CrossoverColdWindowKantorovichEngine4D
import Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

set_option linter.style.header false

/-!
# The covariance decay of the decimated weight of SU(2) in a fixed gauge of the kept links

## What it binds
`decimated_cov_le_kantorovich`, `swapDefect4D_le_of_su2_krInterdep`,
`su2ColdWindowUpTo_of_krInterdep`, `decimated_plaq_condExp_lip_su2ChordDist` of root 1407;
`decimatedWeight`, `merge`, `KeptLink`, `CoverLink`, `IsCover`, `Measure.Free`,
`Measure.eq_of_free_of_agree`, `gibbs_wilson_eq_gibbs_decimated` of root 497; `gaugeTransform4D`,
`wilsonBoltzmann4D_gauge_invariant`, `plaquetteHolonomy4D_gaugeTransform`, `charPlaq_conj` of root
89; `swapInner` of `Aperanton.LocalShiftUnwrapping4D`; root 1305's `SU2ColdWindowUpTo`;
`cov_le_kantorovich_fixOn`, `condExp_bitrans`, `sweep_bitrans`, `gaugeAvg`, `gibbs_mul_gaugeAvg`
of
`Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage`.

## The statement it supplies
`su2ColdWindowUpTo_of_krInterdep_fixed` is the gate of root 1407 with the row sums asked only
outside a set of kept links that a gauge transformation sets to one.
`Aperanton.ColdWindowOfSU2FromTheOneLinkKantorovichStatementInAFixedGauge4D`
enters it with the matrix `rowC` of root 1524 and the forest of
`Aperanton.ForestOfFrozenKeptLinksOnAnEvenBoxThatAGaugeTransformationSetsToOne4D`.

## What it proves
* `lSrc`, `lTgt`, `kSrc`, `kTgt`, `cSrc`, `cTgt`, `merge_act`, `measurable_merge_cover`: the ends
  of the links; a gauge transformation of the cover links and of the kept links is the gauge
  transformation of the whole configuration.
* `decimatedWeight_act`: the decimated weight of a continuous class function is unchanged by every
  gauge transformation of the kept links.
* `kept_invariant_of_free_cover`: a gauge invariant function that reads no cover link, taken at
  the kept links with the cover links at one, is gauge invariant on the kept links.
* `Fixable`: a set of kept links that a gauge transformation sets to one.
* `decimated_cov_le_kantorovich_fixed`: the statement of `decimated_cov_le_kantorovich` for a gauge
  invariant function `g` and a set `A` with `Fixable A`, the row sums asked as
  `∀ x ∉ A, ∑ y, (if y ∈ A then 0 else C x y) ≤ α`.
* `abs_le_of_mul_cov_fixed`, `swapDefect4D_le_of_su2_krInterdep_fixed`: the bound of the swap
  defect, with the inner mean of the swap weight replaced by its gauge average.
* `su2ColdWindowUpTo_of_krInterdep_fixed`: the cold window.

## How the three theorems were written
Their texts are the texts of root 1407 with counted replacements (the hypothesis on the rows, the
call of the covariance bound, the gauge average); the program is kept in
`hand_20261210b/krwindow_1219/w187/` (`mk_GF3.py`).

## From which hypotheses
Those of the statements.

## The domain of the theorems
SU(2) with its fundamental character; boxes with every side even and at least three.
-/

set_option autoImplicit false

namespace Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.GroundedYangMillsSimplyConnected4D
open Aperanton.SpanningCutSetLayer2AJoinAndUnboundedColdGroundedWeld4D
open Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieKillingCasimir4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_of_unitary_det_one qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.BondMoveDecimation4D Aperanton.LayerBlockSplit4D
open Aperanton.LocalShiftUnwrapping4D Aperanton.DefectSlopeLocalShift4D
open Aperanton.SwapDefectEnlargement Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.S3MeridianW1AndKeptDobrushinRow4D
open Aperanton.FluxSurfaceGasTable
open Aperanton.InverseSquareKnabeAndPinnedBoxBismutWard4D
open Aperanton.FreeLandingColdCrossoverAndBulkCoexistenceFoil4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
open Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## The ends of the links, and the gauge transformations as translations -/

section Lattice

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [∀ μ, NeZero (N μ)] in
/-- The site a link leaves. -/
def lSrc (e : Link4D N) : Site4D N := e.1

omit [∀ μ, NeZero (N μ)] in
/-- The site a link enters. -/
def lTgt (e : Link4D N) : Site4D N := shiftSite4D e.1 e.2

/-- The site a kept link leaves. -/
def kSrc (e : KeptLink N) : Site4D N := e.1.1

/-- The site a kept link enters. -/
def kTgt (e : KeptLink N) : Site4D N := shiftSite4D e.1.1 e.1.2

/-- The site a cover link leaves. -/
def cSrc (e : CoverLink N) : Site4D N := e.1.1

/-- The site a cover link enters. -/
def cTgt (e : CoverLink N) : Site4D N := shiftSite4D e.1.1 e.1.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A gauge transformation of the cover links and of the kept links is the gauge
transformation of the whole configuration. -/
lemma merge_act (γ : Site4D N → G) (c : CoverLink N → G) (u : KeptLink N → G) :
    merge (act cSrc cTgt γ c) (act kSrc kTgt γ u) = gaugeTransform4D γ (merge c u) := by
  funext e
  by_cases h : IsCover e
  · rw [merge_cover _ _ h]
    simp [gaugeTransform4D, act, bitrans, cSrc, cTgt, merge_cover _ _ h]
  · rw [merge_kept _ _ h]
    simp [gaugeTransform4D, act, bitrans, kSrc, kTgt, merge_kept _ _ h]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- The whole configuration is a measurable function of the cover links. -/
lemma measurable_merge_cover (u₀ : KeptLink N → G) :
    Measurable fun c : CoverLink N → G ↦ merge c u₀ := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases h : IsCover e
  · simp only [merge_cover _ _ h]
    exact measurable_pi_apply _
  · simp only [merge_kept _ _ h]
    exact measurable_const

omit [T2Space G] in
/-- **THE DECIMATED WEIGHT IS GAUGE INVARIANT.** For a continuous class function, the decimated
weight is unchanged by every gauge transformation of the kept links. -/
theorem decimatedWeight_act {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ h u : G, s (h * u * h⁻¹) = s u) (t : ℝ) (γ : Site4D N → G)
    (u : KeptLink N → G) :
    decimatedWeight s t (act kSrc kTgt γ u) = decimatedWeight s t u := by
  unfold decimatedWeight
  have hmp : MeasurePreserving (act (G := G) (cSrc (N := N)) cTgt γ)
      (Measure.pi fun _ : CoverLink N ↦ probHaar G)
      (Measure.pi fun _ : CoverLink N ↦ probHaar G) := measurePreserving_bitrans _ _
  have hm : Measurable fun c : CoverLink N → G ↦
      wilsonBoltzmann4D s t (merge c (act kSrc kTgt γ u)) :=
    (continuous_wilsonBoltzmann4D G hs t).measurable.comp (measurable_merge_cover _)
  have h := integral_map (μ := Measure.pi fun _ : CoverLink N ↦ probHaar G)
    (φ := act (cSrc (N := N)) cTgt γ) hmp.measurable.aemeasurable
    (f := fun c ↦ wilsonBoltzmann4D s t (merge c (act kSrc kTgt γ u))) hm.aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [h]
  simp only [merge_act, wilsonBoltzmann4D_gauge_invariant s hconj]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **A GAUGE INVARIANT FUNCTION THAT READS NO COVER LINK**, taken at the kept links with the
cover links at one, is unchanged by every gauge transformation of the kept links. -/
theorem kept_invariant_of_free_cover {Φ : (Link4D N → G) → ℝ}
    (hfree : ∀ e : Link4D N, IsCover e → Measure.Free Φ e)
    (hinv : ∀ (γ : Site4D N → G) (U : Link4D N → G), Φ (gaugeTransform4D γ U) = Φ U)
    (γ : Site4D N → G) (u : KeptLink N → G) :
    Φ (merge (fun _ ↦ 1) (act kSrc kTgt γ u)) = Φ (merge (fun _ ↦ 1) u) := by
  have h1 : Φ (merge (fun _ ↦ 1) (act kSrc kTgt γ u)) =
      Φ (merge (act cSrc cTgt γ (fun _ ↦ 1)) (act kSrc kTgt γ u)) :=
    Measure.eq_of_free_of_agree (fun e ↦ IsCover e) hfree _ _ fun e he ↦ by
      rw [merge_kept _ _ he, merge_kept _ _ he]
  rw [h1, merge_act, hinv]

/-- **A set of kept links that a gauge transformation sets to one.** Every link of the set has an
end, different from its other end, that is an end of no other link of the set of rank at most
its own. -/
def Fixable (A : Finset (KeptLink N)) : Prop :=
  ∃ (own : KeptLink N → Site4D N) (rank : KeptLink N → ℕ),
    (∀ e ∈ A, (own e = kSrc e ∧ kTgt e ≠ kSrc e) ∨ (own e = kTgt e ∧ kSrc e ≠ kTgt e)) ∧
    ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e → own e ≠ kSrc e' ∧ own e ≠ kTgt e'

end Lattice

/-! ## The engine of root 1407 in a fixed gauge -/

/-- **THE COVARIANCE BOUND OF THE DECIMATED WEIGHT IN A FIXED GAUGE.** The statement of
`decimated_cov_le_kantorovich` of root 1407, for a gauge invariant function `g` and a set `A`
of kept links that a gauge transformation sets to one, with the row sums of the matrix asked
only at the kept links outside `A` and taken only over such links. The proof is the library's,
with the covariance bound taken in the fixed gauge. -/
theorem decimated_cov_le_kantorovich_fixed {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (h3 : ∀ μ : Fin 4, 3 ≤ N μ) (hE : ∀ μ : Fin 4, Even (N μ)) {k j : ℕ}
    (hN0 : N 0 = 2 * k + 2) (hkj : k = 2 * j + 3) {t α : ℝ}
    (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (C : KeptLink N → KeptLink N → ℝ) (hC0 : ∀ x y, 0 ≤ C x y)
    (hCW : KrInterdep (probHaar SU2Group) su2ChordDist
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C)
    (A : Finset (KeptLink N)) (hA : Fixable A)
    (hrow : ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) ≤ α)
    (hφ : RangeOne C (fun x : KeptLink N ↦ lev k x.1 / 2))
    (p : Plaquette4D N) (hp : (p.1 0).val = k)
    {g : (Link4D N → SU2Group) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * k + 1 → Measure.Free g e)
    (hginv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      g (gaugeTransform4D γ U) = g U) :
    |Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
          (fun U ↦ χ (plaquetteHolonomy4D U p) * g U) -
        Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ)
            (fun U ↦ χ (plaquetteHolonomy4D U p)) *
          Measure.gibbs (probHaar SU2Group)
            (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g| ≤
      Measure.gibbs (probHaar SU2Group) (wilsonBoltzmann4D χ t : (Link4D N → SU2Group) → ℝ) g *
        ((2 * (Fintype.card (KeptLink N) : ℝ)) *
          ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
          α ^ j / (1 - α)) := by
  have h2 : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  obtain ⟨W, hWdef⟩ : ∃ W : (Link4D N → SU2Group) → ℝ, W = wilsonBoltzmann4D χ t := ⟨_, rfl⟩
  rw [← hWdef]
  obtain ⟨mW, MW, hW⟩ : ∃ mW MW : ℝ, Measure.Weight W mW MW := by
    rw [hWdef]; exact ⟨_, _, wilson_weight (N := N) hχ su2_abs_charPlaq_le t⟩
  have hcf : ∀ {a e : Link4D N},
      (∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.CondFree (probHaar SU2Group) W a e := fun hno ↦ by
    rw [hWdef]; exact wilson_condFree χ t hno
  obtain ⟨a, ⟨hap, hac⟩, -⟩ := existsUnique_cover h2 hE p
  obtain ⟨f, hfdef⟩ : ∃ f : (Link4D N → SU2Group) → ℝ,
      f = fun U ↦ χ (plaquetteHolonomy4D U p) := ⟨_, rfl⟩
  have hf : Measure.Obs f 2 := by rw [hfdef]; exact plaq_obs hχ su2_abs_charPlaq_le p
  have hffree : ∀ e : Link4D N, e ∉ plaqBoundary p → Measure.Free f e := fun e he ω x ↦ by
    rw [hfdef]; exact congrArg χ (plaquetteHolonomy4D_update_of_not_mem ω he x)
  obtain ⟨f', hf'def⟩ : ∃ f' : (Link4D N → SU2Group) → ℝ,
      f' = Measure.condExp (probHaar SU2Group) W a f := ⟨_, rfl⟩
  have hf' : Measure.Obs f' 2 := by rw [hf'def]; exact Measure.condExp_obs hW a hf
  have hf'free : ∀ e : Link4D N,
      (e ≠ a → ∀ q : Plaquette4D N, a ∈ plaqBoundary q → e ∉ plaqBoundary q) →
      Measure.Free f' e := fun e he ↦ by
    rw [hf'def]
    by_cases hea : e = a
    · rw [hea]; exact Measure.free_condExp_self W a f
    · exact Measure.free_condExp hea (hcf (he hea)) (hffree e (he hea p hap))
  have hf'cov : ∀ e : Link4D N, IsCover e → Measure.Free f' e := fun e hec ↦
    hf'free e fun hea q haq ↦ not_mem_plaqBoundary_of_cover h2 hE hac hec (Ne.symm hea) haq
  have hgobs : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  obtain ⟨L, hLdef⟩ : ∃ L : List (Link4D N), L = (Finset.univ.filter (fun e : Link4D N ↦
      IsCover e ∧ (linkTime e = 0 ∨ linkTime e = 2 * k + 1))).toList := ⟨_, rfl⟩
  have hLmem : ∀ s : Link4D N, s ∈ L ↔
      IsCover s ∧ (linkTime s = 0 ∨ linkTime s = 2 * k + 1) := fun s ↦ by
    rw [hLdef, Finset.mem_toList, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : (Link4D N → SU2Group) → ℝ,
      g' = Measure.sweep (probHaar SU2Group) W L g := ⟨_, rfl⟩
  have hg'obs : Measure.Obs g' Mg := by rw [hg'def]; exact Measure.sweep_obs hW L hgobs
  have hg'lo : ∀ ω, mg ≤ g' ω := fun ω ↦ by rw [hg'def]; exact Measure.le_sweep hW L hgobs hg.lo ω
  have hLcf : ∀ s ∈ L, ∀ e : Link4D N, IsCover e → s ≠ e →
      Measure.CondFree (probHaar SU2Group) W s e := fun s hs e hec hse ↦
    hcf fun q hsq ↦ not_mem_plaqBoundary_of_cover h2 hE ((hLmem s).mp hs).1 hec hse hsq
  have hg'cov : ∀ e : Link4D N, IsCover e → Measure.Free g' e := fun e hec ↦ by
    rw [hg'def]
    by_cases heL : e ∈ L
    · exact Measure.free_sweep_mem L
        (fun s hs s' hs' hss ↦ hLcf s hs s' ((hLmem s').mp hs').1 hss) g e heL
    · have hne : ¬(linkTime e = 0 ∨ linkTime e = 2 * k + 1) :=
        fun h ↦ heL ((hLmem e).mpr ⟨hec, h⟩)
      exact Measure.free_sweep L (fun s hs hse ↦ hLcf s hs e hec hse)
        (hgfree e (fun h ↦ hne (Or.inl h)) (fun h ↦ hne (Or.inr h)))
  have hg'far : ∀ e : Link4D N,
      ¬(linkTime e = 2 * k ∨ linkTime e = 2 * k + 1 ∨ linkTime e = 0 ∨ linkTime e = 1) →
      Measure.Free g' e := fun e he ↦ by
    rw [hg'def]
    exact Measure.free_sweep L
      (fun s hs _ ↦ hcf (no_common_of_cut hN0 ((hLmem s).mp hs).2 he))
      (hgfree e (fun h ↦ he (Or.inr (Or.inr (Or.inl h)))) (fun h ↦ he (Or.inr (Or.inl h))))
  have hta := linkTime_of_mem hN0 hp hap
  have hga : Measure.Free g a := hgfree a (by omega) (by omega)
  have hfg : Measure.Obs (fun U ↦ g U * f U) (Mg * 2) :=
    ⟨hgobs.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hgobs.bd ω) (hf.bd ω) (abs_nonneg _) hgobs.nonneg_K⟩
  have hE1a : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    have e1 : (fun U ↦ f U * g U) = fun U ↦ g U * f U := funext fun U ↦ mul_comm _ _
    have e3 : (fun U ↦ f' U * g U) = fun U ↦ g U * f' U := funext fun U ↦ mul_comm _ _
    have e2 := Measure.gibbs_condExp (μ := probHaar SU2Group) hW a hfg
    rw [Measure.condExp_mul_of_free hga f, ← hf'def] at e2
    rw [e1, e3]; exact e2.symm
  have hE1b : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g' U) =
      Measure.gibbs (probHaar SU2Group) W (fun U ↦ f' U * g U) := by
    rw [hg'def]
    exact Measure.gibbs_mul_sweep hW hf' L (fun s hs ↦ hf'cov s ((hLmem s).mp hs).1) hgobs
  have hE3a : Measure.gibbs (probHaar SU2Group) W g' =
      Measure.gibbs (probHaar SU2Group) W g := by
    rw [hg'def]; exact Measure.gibbs_sweep hW L hgobs
  have hE2a : Measure.gibbs (probHaar SU2Group) W f' =
      Measure.gibbs (probHaar SU2Group) W f := by
    rw [hf'def]; exact Measure.gibbs_condExp hW a hf
  have htr : ∀ {Φ : (Link4D N → SU2Group) → ℝ} {K : ℝ}, Measure.Obs Φ K →
      (∀ e : Link4D N, IsCover e → Measure.Free Φ e) →
      Measure.gibbs (probHaar SU2Group) W Φ =
        Measure.gibbs (probHaar SU2Group)
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
          (fun u₀ ↦ Φ (merge (fun _ ↦ 1) u₀)) := fun hΦ hfree ↦ by
    rw [hWdef]; exact gibbs_wilson_eq_gibbs_decimated hχ su2_abs_charPlaq_le t hΦ hfree
  let F : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ f' (merge (fun _ ↦ 1) u₀)
  let Γ : (KeptLink N → SU2Group) → ℝ := fun u₀ ↦ g' (merge (fun _ ↦ 1) u₀)
  have hmm : Measurable fun u₀ : KeptLink N → SU2Group ↦
      merge (fun _ : CoverLink N ↦ (1 : SU2Group)) u₀ := measurable_merge_kept _
  have hFobs : Measure.Obs F 2 := ⟨hf'.meas.comp hmm, fun u₀ ↦ hf'.bd _⟩
  have hΓw : Measure.Weight Γ mg Mg :=
    ⟨hg'obs.meas.comp hmm, hg.mpos, fun u₀ ↦ hg'lo _,
      fun u₀ ↦ le_trans (le_abs_self _) (hg'obs.bd _)⟩
  have hD2 : Measure.gibbs (probHaar SU2Group) W f =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) F := by
    rw [← hE2a, htr hf' hf'cov]
  have hD3 : Measure.gibbs (probHaar SU2Group) W g =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) Γ := by
    rw [← hE3a, htr hg'obs hg'cov]
  have hfg' : Measure.Obs (fun U ↦ f' U * g' U) (2 * Mg) :=
    ⟨hf'.meas.mul hg'obs.meas, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul (hf'.bd ω) (hg'obs.bd ω) (abs_nonneg _) hf'.nonneg_K⟩
  have hfg'cov : ∀ e : Link4D N, IsCover e → Measure.Free (fun U ↦ f' U * g' U) e :=
    fun e hec ω x ↦ by
      change f' (Function.update ω e x) * g' (Function.update ω e x) = f' ω * g' ω
      rw [hf'cov e hec ω x, hg'cov e hec ω x]
  have hD1 : Measure.gibbs (probHaar SU2Group) W (fun U ↦ f U * g U) =
      Measure.gibbs (probHaar SU2Group) (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ)
        (fun u₀ ↦ F u₀ * Γ u₀) := by
    rw [hE1a, ← hE1b, htr hfg' hfg'cov]
  have hla : lev k a ≤ 1 := by unfold lev Nat.dist; omega
  let L_c : ℝ := 8 + 64 * t * Real.exp (32 * t)
  have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
  let d : KeptLink N → ℝ := fun x ↦ if commonPlaq a x.1 = 0 then 0 else L_c
  have hF_lip : LipBound su2ChordDist F d := by
    have h := decimated_plaq_condExp_lip_su2ChordDist h3 ht p a hac hap
    simpa [F, d, L_c, hf'def, hfdef, hWdef] using h
  have hdsum : ∑ x : KeptLink N, d x ≤ L_c * (Fintype.card (KeptLink N) : ℝ) := by
    have k1 : ∑ x : KeptLink N, d x ≤ ∑ _x : KeptLink N, L_c :=
      Finset.sum_le_sum fun x _ ↦ by dsimp [d]; split_ifs <;> linarith
    have k2 : (∑ _x : KeptLink N, L_c) = L_c * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hdlev : ∀ x : KeptLink N, 1 < lev k x.1 / 2 → d x = 0 := fun x hx ↦ by
    have hc : commonPlaq a x.1 = 0 := by
      unfold commonPlaq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq
      have k1 := lev_le_of_common_even hN0 hq.1 hq.2
      omega
    dsimp [d]; rw [ite_eq_left hc]
  have hΓfree : ∀ x : KeptLink N,
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) →
      ∀ ω v, Γ (Function.update ω x v) = Γ ω := fun x hx ω v ↦ by
    dsimp [Γ]; rw [merge_update_kept]; exact hg'far x.1 hx _ v
  have hreads : ∀ x : KeptLink N, lev k x.1 / 2 < 1 + j →
      ¬(linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) := by
    intro x hx h; unfold lev Nat.dist at hx; omega
  obtain ⟨mD, MD, hWD⟩ : ∃ mD MD : ℝ, Measure.Weight
      (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) mD MD :=
    ⟨_, _, decimated_weight hχ su2_abs_charPlaq_le t⟩
  have hWinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      W (gaugeTransform4D γ U) = W U := fun γ U ↦ by
    rw [hWdef]
    exact wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj SU2Group su2FundRep) t γ U
  have hfinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      f (gaugeTransform4D γ U) = f U := fun γ U ↦ by
    rw [hfdef]
    change χ (plaquetteHolonomy4D (gaugeTransform4D γ U) p) = χ (plaquetteHolonomy4D U p)
    rw [plaquetteHolonomy4D_gaugeTransform]
    exact charPlaq_conj SU2Group su2FundRep _ _
  have hf'inv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      f' (gaugeTransform4D γ U) = f' U := fun γ U ↦ by
    rw [hf'def]
    exact condExp_bitrans hW.meas hf.meas (fun e ↦ γ (lSrc e)) (fun e ↦ (γ (lTgt e))⁻¹)
      (hWinv γ) (hfinv γ) a U
  have hg'inv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
      g' (gaugeTransform4D γ U) = g' U := fun γ U ↦ by
    rw [hg'def]
    exact sweep_bitrans hW (fun e ↦ γ (lSrc e)) (fun e ↦ (γ (lTgt e))⁻¹) (hWinv γ) L hgobs
      (hginv γ) U
  have hDinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      decimatedWeight χ t (act kSrc kTgt γ u) = decimatedWeight χ t u := fun γ u ↦
    decimatedWeight_act hχ (charPlaq_conj SU2Group su2FundRep) t γ u
  have hFinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      F (act kSrc kTgt γ u) = F u := fun γ u ↦
    kept_invariant_of_free_cover hf'cov hf'inv γ u
  have hΓinv : ∀ (γ : Site4D N → SU2Group) (u : KeptLink N → SU2Group),
      Γ (act kSrc kTgt γ u) = Γ u := fun γ u ↦
    kept_invariant_of_free_cover hg'cov hg'inv γ u
  obtain ⟨own, rank, hown, hord⟩ := hA
  have hcov := cov_le_kantorovich_fixOn kSrc kTgt own rank A hown hord
    su2ChordDist_isBoundedPseudometric hWD hDinv C hC0 hCW α hα0 hα1 hrow
    (fun x : KeptLink N ↦ lev k x.1 / 2) hφ hFobs hFinv d hF_lip 1 j hdlev hΓw hΓinv
    (fun x : KeptLink N ↦
      linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨ linkTime x.1 = 1)
    hΓfree hreads
  rw [← hD1, ← hD2, ← hD3] at hcov
  have h1α : 0 < 1 - α := by linarith
  have hsr : (∑ x : KeptLink N,
      if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
        linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ 2 * (Fintype.card (KeptLink N) : ℝ) := by
    have hle : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) ≤ ∑ _x : KeptLink N, (2 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
    have heq : (∑ _x : KeptLink N, (2 : ℝ)) = 2 * (Fintype.card (KeptLink N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  have hd0 : 0 ≤ ∑ x : KeptLink N, d x := Finset.sum_nonneg fun x _ ↦ hF_lip.1 x
  have hB : (∑ x : KeptLink N,
        if (linkTime x.1 = 2 * k ∨ linkTime x.1 = 2 * k + 1 ∨ linkTime x.1 = 0 ∨
          linkTime x.1 = 1) then (2 : ℝ) else 0) * (∑ x : KeptLink N, d x) *
        α ^ j / (1 - α) ≤
      (2 * (Fintype.card (KeptLink N) : ℝ)) * (L_c * (Fintype.card (KeptLink N) : ℝ)) *
        α ^ j / (1 - α) := by
    rw [div_le_div_iff_of_pos_right h1α]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsr hdsum hd0 (by positivity))
      (pow_nonneg hα0 _)
  have hgpos : 0 ≤ Measure.gibbs (probHaar SU2Group) W g :=
    le_trans hg.mpos.le (Measure.le_gibbs_of_le hW hgobs mg hg.lo)
  subst hfdef
  exact le_trans hcov (mul_le_mul_of_nonneg_left hB hgpos)

/-- From a bound of a covariance by the mean to the difference of two means. -/
lemma abs_le_of_mul_cov_fixed {x y z B B' S : ℝ} (hS : 0 < S)
    (hUW : (x - y) * S = x * S - z) (hcov : |z - x * S| ≤ S * B') (hB : B' ≤ B) :
    |x - y| ≤ B := by
  have e1 : |x - y| * S = |(x - y) * S| := by rw [abs_mul, abs_of_pos hS]
  have h2 : |x - y| * S ≤ B * S := by
    rw [e1, hUW, abs_sub_comm]
    refine le_trans hcov ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hB hS.le
  exact le_of_mul_le_mul_right h2 hS

/-- **THE SWAP DEFECT FROM A KANTOROVICH FAMILY IN A FIXED GAUGE.** The statement of
`swapDefect4D_le_of_su2_krInterdep` of root 1407, with the row sums asked only outside a set of
kept links that a gauge transformation sets to one. The inner mean of the swap weight enters
through its gauge average, whose Gibbs means against a gauge invariant function are its own. -/
theorem swapDefect4D_le_of_su2_krInterdep_fixed (j : ℕ) {β α : ℝ}
    (hβ : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ t ∈ Set.Icc (0 : ℝ) β,
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∃ A : Finset (KeptLink N), Fixable A ∧
          ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤
      β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
        (α ^ j / (1 - α))) := by
  have hχ : Continuous (charPlaq SU2Group su2FundRep) := continuous_chi
  let Ms := spaceSides (4 * j + 7)
  let N := cons4 (4 * j + 7 + 1) Ms
  have hMs : ∀ a : Fin 3, 3 ≤ Ms a := fun _ ↦ by change 3 ≤ 2 * (4 * j + 7 + 1); omega
  have hMsE : ∀ a : Fin 3, Even (Ms a) := fun _ ↦ by
    change Even (2 * (4 * j + 7 + 1))
    exact even_two_mul _
  have hN0 : N 0 = 2 * (2 * j + 3) + 2 := by dsimp [N]; omega
  have h3 : ∀ μ : Fin 4, 3 ≤ N μ := fun μ ↦
    Fin.cases (by dsimp [N]; omega) (fun a ↦ hMs a) μ
  have hE : ∀ μ : Fin 4, Even (N μ) := fun μ ↦
    Fin.cases (by dsimp [N]; exact ⟨2 * j + 4, by omega⟩) (fun a ↦ hMsE a) μ
  have hcSN : Fintype.card (Site4D N) = 8 * (4 * j + 8) ^ 4 := by
    dsimp [N, Ms]; rw [card_site4D_cons4]
    simp only [spaceSides, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hcLN : Fintype.card (Link4D N) = 32 * (4 * j + 8) ^ 4 := by
    rw [card_link4D, ← card_site4D, hcSN]; ring
  have hcS : (Fintype.card (Site4D N) : ℝ) = 8 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcSN]; push_cast; ring
  have hcL : (Fintype.card (Link4D N) : ℝ) = 32 * ((4 * j + 8 : ℕ) : ℝ) ^ 4 := by
    rw [hcLN]; push_cast; ring
  have h1α : 0 < 1 - α := by linarith
  have hslope : ∀ t ∈ Set.Icc (0 : ℝ) β,
      |2 * ymExpect4D SU2Group χ t N (plaqSum χ) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms) (plaqSum χ)| ≤
        196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α)) := by
    intro t ht
    obtain ⟨C, hC0, hCW, ⟨A, hA, hrow⟩, hφ⟩ := hkr t ht
    obtain ⟨jj, hjj⟩ : ∃ jj : Fin (4 * j + 7), jj.val = 2 * j + 3 := ⟨⟨2 * j + 3, by omega⟩, rfl⟩
    have hL_mono : 8 + 64 * t * Real.exp (32 * t) ≤ 8 + 64 * β * Real.exp (32 * β) := by
      have hexp : Real.exp (32 * t) ≤ Real.exp (32 * β) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hm := mul_le_mul ht.2 hexp (Real.exp_pos _).le hβ
      linarith
    have hshift : ∀ p : Plaquette4D N, (p.1 0).val = 2 * j + 3 →
        |ymExpect4D SU2Group χ t N (fun U ↦ χ (plaquetteHolonomy4D U p)) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V) p))| ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
      intro p hp
      obtain ⟨mg, Mg, hg⟩ := swapInner_weight (Ms := Ms) (m := 4 * j + 7) hχ t
      have hgfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * (2 * j + 3) + 1 →
          Measure.Free (swapInner χ t Ms (4 * j + 7)) e := fun e h0 hm ω x ↦
        swapInner_update_of_inner χ t ω h0 (fun h ↦ hm (by omega)) x
      have hWw := wilson_weight (N := N) hχ su2_abs_charPlaq_le t
      have hWinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          wilsonBoltzmann4D χ t (gaugeTransform4D γ U) = wilsonBoltzmann4D χ t U := fun γ U ↦
        wilsonBoltzmann4D_gauge_invariant χ (charPlaq_conj SU2Group su2FundRep) t γ U
      have hfo := plaq_obs (N := N) hχ su2_abs_charPlaq_le p
      have hfinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          χ (plaquetteHolonomy4D (gaugeTransform4D γ U) p) = χ (plaquetteHolonomy4D U p) :=
        fun γ U ↦ by
          rw [plaquetteHolonomy4D_gaugeTransform]
          exact charPlaq_conj SU2Group su2FundRep _ _
      have hgo : Measure.Obs (swapInner χ t Ms (4 * j + 7)) Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
      have hav := gaugeAvg_weight (lSrc (N := N)) lTgt hg
      have havfree : ∀ e : Link4D N, linkTime e ≠ 0 → linkTime e ≠ 2 * (2 * j + 3) + 1 →
          Measure.Free (gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7))) e :=
        fun e h0 hm ω x ↦ gaugeAvg_free lSrc lTgt (hgfree e h0 hm) ω x
      have havinv : ∀ (γ : Site4D N → SU2Group) (U : Link4D N → SU2Group),
          gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7)) (gaugeTransform4D γ U) =
            gaugeAvg (lSrc (N := N)) lTgt (swapInner χ t Ms (4 * j + 7)) U :=
        fun γ U ↦ gaugeAvg_act lSrc lTgt hg.meas γ U
      have hcov := decimated_cov_le_kantorovich_fixed h3 hE hN0 rfl ht.1 hα0 hα1 C hC0 hCW
        A hA hrow hφ p hp hav havfree havinv
      have hconv := gibbs_mul_gaugeAvg (lSrc (N := N)) lTgt hWw hfo hgo hWinv hfinv
      rw [hconv.1, hconv.2] at hcov
      have hUW := unwrap_covariance hχ t Ms (4 * j + 7)
        (φ := fun U ↦ χ (plaquetteHolonomy4D U p))
        (hχ.comp (continuous_plaquetteHolonomy4D SU2Group p))
      have hpos := swapMean_pos hχ t Ms (4 * j + 7)
      have hcard : (Fintype.card (KeptLink N) : ℝ) ≤ (Fintype.card (Link4D N) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le _
      have hLt_nn : 0 ≤ 8 + 64 * t * Real.exp (32 * t) := by
        have := ht.1; positivity
      have hB : (2 * (Fintype.card (KeptLink N) : ℝ)) *
            ((8 + 64 * t * Real.exp (32 * t)) * (Fintype.card (KeptLink N) : ℝ)) *
            α ^ j / (1 - α) ≤
          (2 * (Fintype.card (Link4D N) : ℝ)) *
            ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
            α ^ j / (1 - α) := by
        rw [div_le_div_iff_of_pos_right h1α]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα0 _)
        refine mul_le_mul (by linarith) ?_ (mul_nonneg hLt_nn (Nat.cast_nonneg _)) (by positivity)
        exact mul_le_mul hL_mono hcard (Nat.cast_nonneg _) (by linarith)
      exact abs_le_of_mul_cov_fixed hpos hUW hcov hB
    have h1 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have h2 := ymExpect4D_plaqSum_eq_card_mul (G := SU2Group) hχ t
      (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms))
    have hcardN : Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) =
        2 * Fintype.card (Site4D N) := by
      dsimp [N]; rw [card_site4D_cons4, card_site4D_cons4]; ring
    have hcard : (Fintype.card (Site4D (cons4 (2 * (4 * j + 7 + 1)) Ms)) : ℝ) =
        2 * (Fintype.card (Site4D N) : ℝ) := by exact_mod_cast hcardN
    have hterm : ∀ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        |ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)))| ≤
        (2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α) := by
      intro pq
      have hfb : (fun V : Link4D (cons4 (2 * (4 * j + 7 + 1)) Ms) → SU2Group ↦
          χ (plaquetteHolonomy4D V
            (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) =
          fun V ↦ χ (plaquetteHolonomy4D (firstBlock SU2Group Ms (4 * j + 7) V)
            (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq)) :=
        funext fun V ↦ by rw [plaquetteHolonomy4D_firstBlock]
      rw [hfb]
      refine hshift _ ?_
      change (timeOf (4 * j + 7) jj.castSucc).val = 2 * j + 3
      rw [timeOf_val, Fin.val_castSucc, hjj]
    rw [h1, h2, hcard]
    have hsum : |∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
        (ymExpect4D SU2Group χ t N
            (fun U ↦ χ (plaquetteHolonomy4D U
              (consSite4D (timeOf (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))) -
          ymExpect4D SU2Group χ t (cons4 (2 * (4 * j + 7 + 1)) Ms)
            (fun V ↦ χ (plaquetteHolonomy4D V
              (consSite4D (timeLo (4 * j + 7) jj.castSucc) (0 : Site3D Ms), pq))))| ≤
        6 * ((2 * (Fintype.card (Link4D N) : ℝ)) *
          ((8 + 64 * β * Real.exp (32 * β)) * (Fintype.card (Link4D N) : ℝ)) *
          α ^ j / (1 - α)) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun pq _ ↦ hterm pq) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_orientedPlanes4D]
      norm_num
    rw [Finset.sum_sub_distrib] at hsum
    have heq : ∀ a A B : ℝ, 2 * (a * A) - 2 * a * B = 2 * a * (A - B) := fun a A B ↦ by ring
    have h2c : (0 : ℝ) ≤ 2 * (Fintype.card (Site4D N) : ℝ) := by positivity
    rw [heq, abs_mul, abs_of_nonneg h2c]
    have hstep := mul_le_mul_of_nonneg_left hsum h2c
    rw [hcS, hcL] at hstep
    rw [hcS]
    exact hstep.trans_eq (by ring)
  exact swapDefect4D_le_of_slope_bound hχ hβ (4 * j + 7) hslope

/-- **THE COLD WINDOW FROM A KANTOROVICH FAMILY IN A FIXED GAUGE.** A family of matrices of the
decimated weight on `[0, β_max]`, across the sides `4 j + 8`, whose row sums outside a set of
kept links that a gauge transformation sets to one, taken over the links outside the set, are
at most one `α < 1`, gives `SU2ColdWindowUpTo β_max`. -/
theorem su2ColdWindowUpTo_of_krInterdep_fixed {β_max α : ℝ}
    (hβ : 0 ≤ β_max) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hkr : ∀ (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ β_max →
      let N := cons4 (4 * j + 7 + 1) (spaceSides (4 * j + 7))
      ∃ C : KeptLink N → KeptLink N → ℝ,
        (∀ x y, 0 ≤ C x y) ∧
        KrInterdep (probHaar SU2Group) su2ChordDist
          (decimatedWeight χ t : (KeptLink N → SU2Group) → ℝ) C ∧
        (∃ A : Finset (KeptLink N), Fixable A ∧
          ∀ x, x ∉ A → ∑ y, (if y ∈ A then 0 else C x y) ≤ α) ∧
        RangeOne C (fun x : KeptLink N ↦ lev (2 * j + 3) x.1 / 2)) :
    SU2ColdWindowUpTo β_max := by
  let A_c : ℝ := β_max * (196608 * (8 + 64 * β_max * Real.exp (32 * β_max)))
  have hA_nn : 0 ≤ A_c := by dsimp [A_c]; positivity
  obtain ⟨j, hj⟩ := exists_decBound_le hA_nn hα0 hα1
  refine ⟨32 * (4 * j + 7 + 1), fun N hN β hβ0 hβ_le ↦ ?_⟩
  have hside : swapDefect4D SU2Group χ β (4 * j + 7 + 1) ≤ 1 / 80 := by
    have h := swapDefect4D_le_of_su2_krInterdep_fixed j hβ0 hα0 hα1
      (fun t ht ↦ hkr j t ht.1 (ht.2.trans hβ_le))
    have hL_mono : 8 + 64 * β * Real.exp (32 * β) ≤ 8 + 64 * β_max * Real.exp (32 * β_max) := by
      have hexp : Real.exp (32 * β) ≤ Real.exp (32 * β_max) := Real.exp_le_exp.mpr (by linarith)
      have hm := mul_le_mul hβ_le hexp (Real.exp_pos _).le hβ
      linarith
    have hprod_le : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) ≤ A_c := by
      dsimp [A_c]
      have h1 : 196608 * (8 + 64 * β * Real.exp (32 * β)) ≤
          196608 * (8 + 64 * β_max * Real.exp (32 * β_max)) := by linarith
      exact mul_le_mul hβ_le h1 (by positivity) hβ
    have hfac_nn : 0 ≤ ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by
      have h1α : 0 < 1 - α := by linarith
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 12) (div_nonneg (pow_nonneg hα0 j) h1α.le)
    have hmul := mul_le_mul_of_nonneg_right hprod_le hfac_nn
    have hrew1 : β * (196608 * (8 + 64 * β * Real.exp (32 * β))) *
        (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        β * (196608 * (8 + 64 * β * Real.exp (32 * β)) * ((4 * j + 8 : ℕ) : ℝ) ^ 12 *
          (α ^ j / (1 - α))) := by ring
    have hrew2 : A_c * (((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α))) =
        A_c * ((4 * j + 8 : ℕ) : ℝ) ^ 12 * (α ^ j / (1 - α)) := by ring
    linarith
  have hfar := carrier_far su2GaugeCarrier β (N := 4 * j + 7 + 1) (by omega) hside (M := N) hN
  exact hfar.1.trans hside

end

end Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D
