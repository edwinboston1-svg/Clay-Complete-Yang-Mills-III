/-
  Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
  For a weight with a set of coordinates fixed to one: the one-site conditional expectations
  under a coordinatewise translation, the Kantorovich matrix, the Gibbs means and the Kantorovich
  covariance bound of root 1293 with the row sums taken over the coordinates that are not fixed.
  The gauge average of a function, and its Gibbs means against a gauge invariant function.
-/
import Aperanton.KantorovichDobrushinAndS3Hessian4D
import Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

set_option linter.style.header false

/-!
# Gibbs means and Kantorovich rows under a fixing of coordinates, and the gauge average

## What it binds
`Measure.gibbs`, `Measure.cond`, `Measure.zsite`, `Measure.condExp`, `Measure.sweep`,
`Measure.Weight`, `Measure.Obs` of `Aperanton.DobrushinMeasure`; `KrInterdep`, `KrBounded`,
`LipBound`, `IsBoundedPseudometric`, `cov_le_kantorovich` of root 1293; `RangeOne` of
`Aperanton.Dobrushin`; `bitrans`, `act`, `fixOn`, `integral_eq_integral_fixOn_of_act` of
`Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates`.

## The statement it supplies
`cov_le_kantorovich_fixOn` is the covariance bound that `decimated_cov_le_kantorovich_fixed` of
`Aperanton.CovarianceDecayOfTheDecimatedWeightOfSU2InAFixedGaugeOfTheKeptLinks4D`
calls where root 1407 calls `cov_le_kantorovich`; `condExp_bitrans` and `sweep_bitrans` give the
gauge invariance of its two functions; `gibbs_mul_gaugeAvg` is how the inner mean of the swap
weight enters `swapDefect4D_le_of_su2_krInterdep_fixed`.

## What it proves
* `condExp_bitrans`, `sweep_bitrans`: a one-site conditional expectation, and a sweep, of an
  unchanged function under an unchanged weight is unchanged by a coordinatewise translation.
* `krInterdep_comp_fixOn`: a Kantorovich matrix of the weight `W`, with the rows and the columns of
  the fixed coordinates put to zero, is a Kantorovich matrix of the weight `W ∘ fixOn A`.
* `gibbs_eq_gibbs_fixOn`: for a gauge invariant weight and function, the Gibbs mean is the Gibbs
  mean of the fixed function under the fixed weight.
* `cov_le_kantorovich_fixOn`: the bound of `cov_le_kantorovich` for a gauge invariant weight and
  two gauge invariant functions, with the hypothesis on the rows
  `∀ s ∉ A, ∑ t, (if t ∈ A then 0 else C s t) ≤ α`.
* `gaugeAvg`, `measurable_act`, `gaugeAvg_act`, `gaugeAvg_weight`, `gaugeAvg_free`: the gauge
  average of a function is gauge invariant, is a weight with the bounds of the function, and reads
  no coordinate that the function does not read.
* `integral_mul_gaugeAvg`, `gibbs_mul_gaugeAvg`: under a gauge invariant weight the Gibbs mean of a
  gauge invariant function times the gauge average of a function, and the Gibbs mean of the gauge
  average, are those of the function itself.

## From which hypotheses
Those of the statements.

## The domain of the theorems
A compact topological group with its Borel sets and its normalised Haar measure, second countable
for the gauge average; finite sets of coordinates and of sites.
-/

set_option autoImplicit false

namespace Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## One-site conditional expectations under a translation -/

omit [Fintype S] in
/-- **A one-site conditional expectation of an unchanged function, under an unchanged weight, is
unchanged by a coordinatewise translation.** -/
theorem condExp_bitrans {W f : (S → G) → ℝ} (hWm : Measurable W) (hfm : Measurable f)
    (a b : S → G) (hW : ∀ u, W (bitrans a b u) = W u) (hf : ∀ u, f (bitrans a b u) = f u)
    (s : S) (u : S → G) :
    Measure.condExp (probHaar G) W s f (bitrans a b u) =
      Measure.condExp (probHaar G) W s f u := by
  have hmp := measurePreserving_bilateral_mul G (a s) (b s)
  have hupd : ∀ v : G, Function.update (bitrans a b u) s (a s * v * b s) =
      bitrans a b (Function.update u s v) := fun v ↦ (bitrans_update a b u s v).symm
  have hz : Measure.zsite (probHaar G) W s (bitrans a b u) =
      Measure.zsite (probHaar G) W s u := by
    unfold Measure.zsite
    have h := integral_map (μ := probHaar G) (φ := fun v : G ↦ a s * v * b s)
      hmp.measurable.aemeasurable (f := fun g ↦ W (Function.update (bitrans a b u) s g))
      (hWm.comp (measurable_update _)).aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [h]
    simp only [hupd, hW]
  unfold Measure.condExp Measure.cond
  rw [hz]
  have h := integral_map (μ := probHaar G) (φ := fun v : G ↦ a s * v * b s)
    hmp.measurable.aemeasurable
    (f := fun g ↦ W (Function.update (bitrans a b u) s g) / Measure.zsite (probHaar G) W s u *
      f (Function.update (bitrans a b u) s g))
    (((hWm.comp (measurable_update _)).div_const _).mul
      (hfm.comp (measurable_update _))).aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [h]
  simp only [hupd, hW, hf]

omit [Fintype S] in
/-- The same for a sweep. -/
theorem sweep_bitrans [Finite S] {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (a b : S → G) (hWi : ∀ u, W (bitrans a b u) = W u) (L : List S) :
    ∀ {f : (S → G) → ℝ} {K : ℝ}, Measure.Obs f K → (∀ u, f (bitrans a b u) = f u) →
      ∀ u, Measure.sweep (probHaar G) W L f (bitrans a b u) =
        Measure.sweep (probHaar G) W L f u := by
  have := Fintype.ofFinite S
  induction L with
  | nil =>
    intro f K _ hf u
    exact hf u
  | cons s L ih =>
    intro f K hfo hf u
    exact ih (Measure.condExp_obs hW s hfo)
      (fun u ↦ condExp_bitrans hW.meas hfo.meas a b hWi hf s u) u

/-! ## The weight with a set of coordinates fixed -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- **THE KANTOROVICH MATRIX OF THE FIXED WEIGHT.** A matrix of the weight `W`, with the rows and
the columns of the fixed coordinates put to zero, is a matrix of the weight `W ∘ fixOn A`. -/
theorem krInterdep_comp_fixOn {μ : MeasureTheory.Measure G} [IsProbabilityMeasure μ]
    {ρ : G → G → ℝ} {W : (S → G) → ℝ} {C : S → S → ℝ} (A : Finset S)
    (hWpos : ∀ ω, 0 < W ω) (hCW : KrInterdep μ ρ W C) :
    KrInterdep μ ρ (fun u ↦ W (fixOn A u))
      (fun s t ↦ if s ∈ A ∨ t ∈ A then 0 else C s t) := by
  intro s t hst ω h
  unfold KrBounded
  by_cases hs : s ∈ A
  · have hc : ∀ (ω' : S → G) (g : G),
        Measure.cond μ (fun u ↦ W (fixOn A u)) s ω' g = 1 := by
      intro ω' g
      unfold Measure.cond Measure.zsite
      simp only [fixOn_update_of_mem hs]
      rw [integral_const]
      simp [(hWpos (fixOn A ω')).ne']
    refine ⟨by simp [hs], fun ψ _ _ ↦ ?_⟩
    simp [hc, hs]
  · by_cases ht : t ∈ A
    · have hc : Measure.cond μ (fun u ↦ W (fixOn A u)) s (Function.update ω t h) =
          Measure.cond μ (fun u ↦ W (fixOn A u)) s ω := by
        funext g
        unfold Measure.cond Measure.zsite
        have hk : ∀ g' : G, fixOn A (Function.update (Function.update ω t h) s g') =
            fixOn A (Function.update ω s g') := fun g' ↦ by
          rw [Function.update_comm hst.symm, fixOn_update_of_mem ht]
        simp only [hk]
      refine ⟨by simp [ht], fun ψ _ _ ↦ ?_⟩
      rw [hc]
      simp [ht]
    · have hc : ∀ ω' : S → G, Measure.cond μ (fun u ↦ W (fixOn A u)) s ω' =
          Measure.cond μ W s (fixOn A ω') := by
        intro ω'
        funext g
        unfold Measure.cond Measure.zsite
        simp only [fixOn_update_of_not_mem hs]
      have hu : fixOn A (Function.update ω t h) = Function.update (fixOn A ω) t h :=
        fixOn_update_of_not_mem ht ω h
      have hval : fixOn A ω t = ω t := by simp [fixOn, ht]
      have hb := hCW s t hst (fixOn A ω) h
      unfold KrBounded at hb
      rw [hc, hc, hu]
      rw [hval] at hb
      simpa [hs, ht] using hb

/-- **THE GIBBS MEAN IN A FIXED GAUGE.** For a weight and a function unchanged by every gauge
transformation, the Gibbs mean is the Gibbs mean of the fixed function under the fixed weight. -/
theorem gibbs_eq_gibbs_fixOn {T : Type*} (src tgt : S → T)
    {W h : (S → G) → ℝ} {m M K : ℝ} (hW : Measure.Weight W m M) (hh : Measure.Obs h K)
    (hWinv : ∀ (γ : T → G) (u : S → G), W (act src tgt γ u) = W u)
    (hhinv : ∀ (γ : T → G) (u : S → G), h (act src tgt γ u) = h u)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e' ∧ own e ≠ tgt e') :
    Measure.gibbs (probHaar G) W h =
      Measure.gibbs (probHaar G) (fun u ↦ W (fixOn A u)) (fun u ↦ h (fixOn A u)) := by
  have hWo : Measure.Obs W M := ⟨hW.meas, fun ω ↦ hW.abs_le ω⟩
  have hWh : Measure.Obs (fun u ↦ W u * h u) (M * K) :=
    ⟨hW.meas.mul hh.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hW.abs_le ω) (hh.bd ω) (abs_nonneg _) hWo.nonneg_K⟩
  have h1 := integral_eq_integral_fixOn_of_act src tgt hWh
    (fun γ u ↦ by rw [hWinv, hhinv]) own rank A hown hord
  have h2 := integral_eq_integral_fixOn_of_act src tgt hWo hWinv own rank A hown hord
  unfold Measure.gibbs
  rw [h1, h2]

/-- **THE COVARIANCE BOUND IN A FIXED GAUGE.** The Kantorovich covariance bound of the library,
for a weight and two functions unchanged by every gauge transformation, asks the row sums of
the matrix only at the coordinates that are not fixed, and only over such coordinates. -/
theorem cov_le_kantorovich_fixOn {T : Type*} (src tgt : S → T)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e' ∧ own e ≠ tgt e')
    {ρ_dist : G → G → ℝ} {D_max : ℝ} (hρ : IsBoundedPseudometric ρ_dist D_max)
    {W : (S → G) → ℝ} {m M : ℝ} (hW : Measure.Weight W m M)
    (hWinv : ∀ (γ : T → G) (u : S → G), W (act src tgt γ u) = W u)
    (C : S → S → ℝ) (hC : ∀ s t, 0 ≤ C s t) (hCW : KrInterdep (probHaar G) ρ_dist W C)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hrow : ∀ s, s ∉ A → ∑ t, (if t ∈ A then 0 else C s t) ≤ α)
    (φ : S → ℕ) (hφ : RangeOne C φ)
    {f : (S → G) → ℝ} {K : ℝ} (hf : Measure.Obs f K)
    (hfinv : ∀ (γ : T → G) (u : S → G), f (act src tgt γ u) = f u)
    (d : S → ℝ) (hfd : LipBound ρ_dist f d) (a R : ℕ) (hd : ∀ t, a < φ t → d t = 0)
    {g : (S → G) → ℝ} {mg Mg : ℝ} (hg : Measure.Weight g mg Mg)
    (hginv : ∀ (γ : T → G) (u : S → G), g (act src tgt γ u) = g u)
    (reads : S → Prop) [DecidablePred reads]
    (hfree : ∀ s, ¬ reads s → ∀ ω x, g (Function.update ω s x) = g ω)
    (hreads : ∀ t, φ t < a + R → ¬ reads t) :
    |Measure.gibbs (probHaar G) W (fun ω ↦ f ω * g ω) -
        Measure.gibbs (probHaar G) W f * Measure.gibbs (probHaar G) W g| ≤
      Measure.gibbs (probHaar G) W g *
        ((∑ t, if reads t then D_max else 0) * (∑ t, d t) * α ^ R / (1 - α)) := by
  have hgo : Measure.Obs g Mg := ⟨hg.meas, fun ω ↦ hg.abs_le ω⟩
  have hfg : Measure.Obs (fun ω ↦ f ω * g ω) (K * Mg) :=
    ⟨hf.meas.mul hg.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf.bd ω) (hgo.bd ω) (abs_nonneg _) hf.nonneg_K⟩
  have e1 := gibbs_eq_gibbs_fixOn src tgt hW hfg hWinv
    (fun γ u ↦ by rw [hfinv, hginv]) own rank A hown hord
  have e2 := gibbs_eq_gibbs_fixOn src tgt hW hf hWinv hfinv own rank A hown hord
  have e3 := gibbs_eq_gibbs_fixOn src tgt hW hgo hWinv hginv own rank A hown hord
  have hW' : Measure.Weight (fun u ↦ W (fixOn A u)) m M :=
    ⟨hW.meas.comp (measurable_fixOn A), hW.mpos, fun ω ↦ hW.lo _, fun ω ↦ hW.hi _⟩
  have hC' : ∀ s t, 0 ≤ (if s ∈ A ∨ t ∈ A then 0 else C s t) := fun s t ↦ by
    split_ifs
    · exact le_rfl
    · exact hC s t
  have hrow' : ∀ s, ∑ t, (if s ∈ A ∨ t ∈ A then 0 else C s t) ≤ α := fun s ↦ by
    by_cases hs : s ∈ A
    · simp [hs, hα0]
    · simpa [hs] using hrow s hs
  have hφ' : RangeOne (fun s t ↦ if s ∈ A ∨ t ∈ A then 0 else C s t) φ := fun s t hst ↦ by
    change (if s ∈ A ∨ t ∈ A then 0 else C s t) = 0
    rw [hφ s t hst]
    simp
  have hf' : Measure.Obs (fun u ↦ f (fixOn A u)) K :=
    ⟨hf.meas.comp (measurable_fixOn A), fun ω ↦ hf.bd _⟩
  have hfd' : LipBound ρ_dist (fun u ↦ f (fixOn A u)) d := by
    refine ⟨hfd.1, fun s ω x x' ↦ ?_⟩
    change |f (fixOn A (Function.update ω s x)) - f (fixOn A (Function.update ω s x'))| ≤
      d s * ρ_dist x x'
    by_cases hs : s ∈ A
    · rw [fixOn_update_of_mem hs, fixOn_update_of_mem hs, sub_self, abs_zero]
      exact mul_nonneg (hfd.1 s) (hρ.2.2.2.1 x x')
    · rw [fixOn_update_of_not_mem hs, fixOn_update_of_not_mem hs]
      exact hfd.2 s (fixOn A ω) x x'
  have hg' : Measure.Weight (fun u ↦ g (fixOn A u)) mg Mg :=
    ⟨hg.meas.comp (measurable_fixOn A), hg.mpos, fun ω ↦ hg.lo _, fun ω ↦ hg.hi _⟩
  have hfree' : ∀ s, ¬ reads s → ∀ ω x,
      g (fixOn A (Function.update ω s x)) = g (fixOn A ω) := fun s hs ω x ↦ by
    by_cases hsA : s ∈ A
    · rw [fixOn_update_of_mem hsA]
    · rw [fixOn_update_of_not_mem hsA]
      exact hfree s hs (fixOn A ω) x
  have hcov := cov_le_kantorovich (μ := probHaar G) hρ hW' _ hC'
    (krInterdep_comp_fixOn A hW.pos hCW) α hα0 hα1 hrow' φ hφ' hf' d hfd' a R hd hg' reads
    hfree' hreads
  rw [e1, e2, e3]
  exact hcov

/-! ## The gauge average of a function -/

section Average

variable [SecondCountableTopology G]
variable {T : Type*} [Fintype T]

/-- The gauge average of a function of the configurations. -/
def gaugeAvg (src tgt : S → T) (g : (S → G) → ℝ) (u : S → G) : ℝ :=
  ∫ γ : T → G, g (act src tgt γ u) ∂(Measure.pi fun _ : T ↦ probHaar G)

omit [Fintype S] [DecidableEq S] [CompactSpace G] [Fintype T] in
/-- The action is measurable in the transformation and the configuration together. -/
lemma measurable_act (src tgt : S → T) [Finite S] :
    Measurable fun p : (S → G) × (T → G) ↦ act src tgt p.2 p.1 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun p : (S → G) × (T → G) ↦ p.2 (src i) * p.1 i * (p.2 (tgt i))⁻¹
  exact (((measurable_pi_apply (src i)).comp measurable_snd).mul
    ((measurable_pi_apply i).comp measurable_fst)).mul
    ((measurable_pi_apply (tgt i)).comp measurable_snd).inv

omit [Fintype S] [DecidableEq S] in
/-- **The gauge average is unchanged by every gauge transformation.** -/
theorem gaugeAvg_act [Finite S] (src tgt : S → T) {g : (S → G) → ℝ} (hg : Measurable g)
    (γ₀ : T → G) (u : S → G) :
    gaugeAvg src tgt g (act src tgt γ₀ u) = gaugeAvg src tgt g u := by
  unfold gaugeAvg
  have hmp := measurePreserving_bitrans (S := T) (G := G) (fun _ ↦ 1) γ₀
  have hbt : ∀ γ : T → G, bitrans (fun _ ↦ 1) γ₀ γ = γ * γ₀ := fun γ ↦ by
    funext t
    simp [bitrans]
  have hm : Measurable fun γ : T → G ↦ g (act src tgt γ u) :=
    hg.comp ((measurable_act src tgt).comp (measurable_const.prodMk measurable_id))
  have h := integral_map (μ := Measure.pi fun _ : T ↦ probHaar G)
    (φ := bitrans (fun _ ↦ 1) γ₀) hmp.measurable.aemeasurable
    (f := fun γ ↦ g (act src tgt γ u)) hm.aestronglyMeasurable
  rw [hmp.map_eq] at h
  rw [h]
  simp only [hbt, act_mul]

omit [Fintype S] [DecidableEq S] in
/-- The gauge average of a weight is a weight with the same bounds. -/
theorem gaugeAvg_weight [Finite S] (src tgt : S → T) {g : (S → G) → ℝ} {mg Mg : ℝ}
    (hg : Measure.Weight g mg Mg) : Measure.Weight (gaugeAvg src tgt g) mg Mg := by
  classical
  have := Fintype.ofFinite S
  have hjoint : Measurable fun p : (S → G) × (T → G) ↦ g (act src tgt p.2 p.1) :=
    hg.meas.comp (measurable_act src tgt)
  have hint : ∀ u : S → G, Integrable (fun γ : T → G ↦ g (act src tgt γ u))
      (Measure.pi fun _ : T ↦ probHaar G) := fun u ↦
    Measure.integrable_of_abs_le _ _
      (hjoint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Mg
      fun γ ↦ hg.abs_le _
  refine ⟨?_, hg.mpos, fun u ↦ ?_, fun u ↦ ?_⟩
  · exact (hjoint.stronglyMeasurable.integral_prod_right'
      (ν := Measure.pi fun _ : T ↦ probHaar G)).measurable
  · have h := integral_mono (integrable_const mg) (hint u) fun γ ↦ hg.lo _
    simpa [gaugeAvg] using h
  · have h := integral_mono (hint u) (integrable_const Mg) fun γ ↦ hg.hi _
    simpa [gaugeAvg] using h

omit [Fintype S] [SecondCountableTopology G] in
/-- The gauge average does not read a coordinate that the function does not read. -/
theorem gaugeAvg_free (src tgt : S → T) {g : (S → G) → ℝ} {e : S}
    (hfree : ∀ ω x, g (Function.update ω e x) = g ω) (ω : S → G) (x : G) :
    gaugeAvg src tgt g (Function.update ω e x) = gaugeAvg src tgt g ω := by
  unfold gaugeAvg act
  simp only [bitrans_update, hfree]

omit [DecidableEq S] in
/-- **THE MEAN AGAINST THE GAUGE AVERAGE.** The integral of an unchanged function times the gauge
average of a function is the integral of the unchanged function times the function. -/
theorem integral_mul_gaugeAvg (src tgt : S → T) {Φ g : (S → G) → ℝ} {K Kg : ℝ}
    (hΦ : Measure.Obs Φ K) (hg : Measure.Obs g Kg)
    (hΦinv : ∀ (γ : T → G) (u : S → G), Φ (act src tgt γ u) = Φ u) :
    ∫ u, Φ u * gaugeAvg src tgt g u ∂(Measure.conf (probHaar G)) =
      ∫ u, Φ u * g u ∂(Measure.conf (probHaar G)) := by
  classical
  have hjoint : Measurable fun p : (S → G) × (T → G) ↦ Φ p.1 * g (act src tgt p.2 p.1) :=
    (hΦ.meas.comp measurable_fst).mul (hg.meas.comp (measurable_act src tgt))
  have hint : Integrable (fun p : (S → G) × (T → G) ↦ Φ p.1 * g (act src tgt p.2 p.1))
      ((Measure.conf (probHaar G)).prod (Measure.pi fun _ : T ↦ probHaar G)) :=
    Measure.integrable_of_abs_le _ _ hjoint.aestronglyMeasurable (K * Kg) fun p ↦ by
      rw [abs_mul]
      exact mul_le_mul (hΦ.bd _) (hg.bd _) (abs_nonneg _) hΦ.nonneg_K
  have hswap := integral_integral_swap
    (f := fun (u : S → G) (γ : T → G) ↦ Φ u * g (act src tgt γ u)) hint
  have hl : ∀ u : S → G, Φ u * gaugeAvg src tgt g u =
      ∫ γ : T → G, Φ u * g (act src tgt γ u) ∂(Measure.pi fun _ : T ↦ probHaar G) := fun u ↦ by
    unfold gaugeAvg
    rw [integral_const_mul]
  have hin : ∀ γ : T → G, ∫ u, Φ u * g (act src tgt γ u) ∂(Measure.conf (probHaar G)) =
      ∫ u, Φ u * g u ∂(Measure.conf (probHaar G)) := fun γ ↦ by
    have hmp : MeasurePreserving (act src tgt γ) (Measure.conf (probHaar G))
        (Measure.conf (probHaar G)) := measurePreserving_bitrans _ _
    have h := integral_map (μ := Measure.conf (probHaar G)) (φ := act src tgt γ)
      hmp.measurable.aemeasurable (f := fun u ↦ Φ u * g u)
      (hΦ.meas.mul hg.meas).aestronglyMeasurable
    rw [hmp.map_eq] at h
    rw [h]
    simp only [hΦinv]
  simp only [hl]
  rw [hswap]
  simp only [hin]
  simp

omit [DecidableEq S] in
/-- **THE GIBBS MEANS AGAINST THE GAUGE AVERAGE.** Under a weight unchanged by every gauge
transformation, the Gibbs mean of an unchanged function times the gauge average of a function,
and the Gibbs mean of the gauge average, are those of the function itself. -/
theorem gibbs_mul_gaugeAvg (src tgt : S → T) {W f g : (S → G) → ℝ} {m M K Kg : ℝ}
    (hW : Measure.Weight W m M) (hf : Measure.Obs f K) (hg : Measure.Obs g Kg)
    (hWinv : ∀ (γ : T → G) (u : S → G), W (act src tgt γ u) = W u)
    (hfinv : ∀ (γ : T → G) (u : S → G), f (act src tgt γ u) = f u) :
    Measure.gibbs (probHaar G) W (fun u ↦ f u * gaugeAvg src tgt g u) =
        Measure.gibbs (probHaar G) W (fun u ↦ f u * g u) ∧
      Measure.gibbs (probHaar G) W (gaugeAvg src tgt g) = Measure.gibbs (probHaar G) W g := by
  classical
  have hWo : Measure.Obs W M := ⟨hW.meas, fun ω ↦ hW.abs_le ω⟩
  have hWf : Measure.Obs (fun u ↦ W u * f u) (M * K) :=
    ⟨hW.meas.mul hf.meas, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hW.abs_le ω) (hf.bd ω) (abs_nonneg _) hWo.nonneg_K⟩
  have h1 := integral_mul_gaugeAvg src tgt hWf hg (fun γ u ↦ by rw [hWinv, hfinv])
  have h2 := integral_mul_gaugeAvg src tgt hWo hg hWinv
  unfold Measure.gibbs
  refine ⟨?_, by rw [h2]⟩
  simp only [← mul_assoc]
  rw [h1]

end Average

end

end Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage
