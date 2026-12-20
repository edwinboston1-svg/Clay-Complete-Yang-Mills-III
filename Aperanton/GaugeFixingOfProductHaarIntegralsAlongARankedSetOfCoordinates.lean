/-
  Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
  Gauge fixing of an integral against a product of Haar measures of a compact group. The integral
  of a bounded measurable function that every gauge transformation leaves unchanged is the integral
  of the function with a ranked set of coordinates set to one.
-/
import Aperanton.KantorovichDobrushinAndS3Hessian4D

set_option linter.style.header false

/-!
# Gauge fixing of product Haar integrals along a ranked set of coordinates

## What it binds
`Measure.conf`, `Measure.Obs`, `Measure.gibbs_condExp`, `Measure.integrable_of_abs_le` of
`Aperanton.DobrushinMeasure`; `probHaar` of `Aperanton.CompactHaarPeterWeyl`;
`measurePreserving_bilateral_mul` of root 89.

## The statement it supplies
`integral_eq_integral_fixOn_of_act` is the step by which `gibbs_eq_gibbs_fixOn` and
`cov_le_kantorovich_fixOn` of
`Aperanton.GibbsMeansAndKantorovichRowsUnderAFixingOfCoordinatesAndTheGaugeAverage`
pass from a gauge invariant weight to the weight with a set of coordinates fixed to one.

## What it proves
* `bitrans`, `bitrans_update`, `measurePreserving_bitrans`: the coordinatewise two-sided
  translation `u ↦ (a i · u i · b i)` preserves the product of the Haar measures.
* `act`, `act_mul`: the gauge transformation of the configurations on the edges `S` of a graph on
  `T`, by a function on `T`, as such a translation.
* `integral_eq_integral_update_one`: the integral of a bounded measurable function is the integral
  of the function with one coordinate set to one, when for every value of that coordinate a
  translation that leaves the function unchanged carries the value to one. The integral with the
  coordinate held at `v` does not depend on `v`.
* `fixOn`, `measurable_fixOn`, `fixOn_empty`, `fixOn_update_of_mem`, `fixOn_update_of_not_mem`,
  `fixOn_insert`: the configuration with the coordinates of a set put to one.
* `integral_eq_integral_fixOn`: a ranked set of coordinates set to one, by induction on the
  coordinate of largest rank.
* `integral_eq_integral_fixOn_of_act`: the same for the gauge transformations, when every edge `e`
  of the set has an end `own e`, different from its other end, that is an end of no other edge of
  the set of rank at most that of `e`.

## From which hypotheses
Those of the statements.

## The domain of the theorems
A compact topological group with its Borel sets and its normalised Haar measure; a finite set of
coordinates.
-/

set_option autoImplicit false

namespace Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates

open MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D

noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Coordinatewise two-sided translations -/

/-- The coordinatewise two-sided translation of a configuration. -/
def bitrans (a b : S → G) (u : S → G) : S → G := fun i ↦ a i * u i * b i

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A translation of an updated configuration is the update of the translated one. -/
lemma bitrans_update (a b : S → G) (u : S → G) (e : S) (v : G) :
    bitrans a b (Function.update u e v) = Function.update (bitrans a b u) e (a e * v * b e) := by
  funext i
  by_cases h : i = e
  · subst h
    simp [bitrans]
  · simp [bitrans, h]

omit [DecidableEq S] in
/-- **A coordinatewise two-sided translation preserves the product of the Haar measures.** -/
theorem measurePreserving_bitrans (a b : S → G) :
    MeasurePreserving (bitrans a b) (Measure.pi fun _ : S ↦ probHaar G)
      (Measure.pi fun _ : S ↦ probHaar G) := by
  have h := measurePreserving_pi (fun _ : S ↦ probHaar G) (fun _ : S ↦ probHaar G)
    (f := fun i v ↦ a i * v * b i) fun i ↦ measurePreserving_bilateral_mul G (a i) (b i)
  exact h

/-- The translation by a function of the two ends of each coordinate: the gauge transformation
of the configurations on the edges `S` of a graph on `T`, by a function on `T`. -/
def act {T : Type*} (src tgt : S → T) (γ : T → G) (u : S → G) : S → G :=
  bitrans (fun i ↦ γ (src i)) (fun i ↦ (γ (tgt i))⁻¹) u

omit [Fintype S] [DecidableEq S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The action of a product is the composition of the actions. -/
lemma act_mul {T : Type*} (src tgt : S → T) (γ γ' : T → G) (u : S → G) :
    act src tgt (γ * γ') u = act src tgt γ (act src tgt γ' u) := by
  funext i
  simp [act, bitrans, mul_assoc]

/-! ## One coordinate -/

/-- **ONE COORDINATE SET TO ONE.** The integral, against the product of the Haar measures, of a
bounded measurable function is the integral of the function with one coordinate set to one,
when for every value of that coordinate a translation that leaves the function unchanged carries
the value to one. -/
theorem integral_eq_integral_update_one {H : (S → G) → ℝ} {K : ℝ}
    (hH : Measure.Obs H K) (e : S)
    (hinv : ∀ v : G, ∃ a b : S → G, a e * v * b e = 1 ∧ ∀ u, H (bitrans a b u) = H u) :
    ∫ u, H u ∂(Measure.conf (probHaar G)) =
      ∫ u, H (Function.update u e 1) ∂(Measure.conf (probHaar G)) := by
  have hG1 : Measurable fun u : S → G ↦ H (Function.update u e 1) :=
    hH.meas.comp measurable_update_left
  -- the integral with the coordinate held at `v` does not depend on `v`
  have hA : ∀ v : G, ∫ u, H (Function.update u e v) ∂(Measure.conf (probHaar G)) =
      ∫ u, H (Function.update u e 1) ∂(Measure.conf (probHaar G)) := by
    intro v
    obtain ⟨a, b, hab, hinvab⟩ := hinv v
    have hmp : MeasurePreserving (bitrans a b) (Measure.conf (probHaar G))
        (Measure.conf (probHaar G)) := measurePreserving_bitrans a b
    have h1 : ∀ u, H (Function.update u e v) = H (Function.update (bitrans a b u) e 1) := by
      intro u
      rw [← hinvab (Function.update u e v), bitrans_update, hab]
    have h2 := integral_map (μ := Measure.conf (probHaar G)) (φ := bitrans a b)
      hmp.measurable.aemeasurable (f := fun u ↦ H (Function.update u e 1))
      hG1.aestronglyMeasurable
    rw [hmp.map_eq] at h2
    rw [h2]
    exact integral_congr_ae (Filter.Eventually.of_forall h1)
  -- the integral is the integral of the mean over the coordinate
  have hW1 : Measure.Weight (fun _ : S → G ↦ (1 : ℝ)) 1 1 :=
    ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hce : ∀ u : S → G, Measure.condExp (probHaar G) (fun _ ↦ (1 : ℝ)) e H u =
      ∫ v, H (Function.update u e v) ∂(probHaar G) := by
    intro u
    have hone : ∫ _g : G, (1 : ℝ) ∂(probHaar G) = 1 := by simp
    unfold Measure.condExp Measure.cond Measure.zsite
    simp only [hone, div_one, one_mul]
  have hB : ∫ u, (∫ v, H (Function.update u e v) ∂(probHaar G)) ∂(Measure.conf (probHaar G)) =
      ∫ u, H u ∂(Measure.conf (probHaar G)) := by
    have h := Measure.gibbs_condExp (μ := probHaar G) hW1 e hH
    have hone : ∫ _ω : S → G, (1 : ℝ) ∂(Measure.conf (probHaar G)) = 1 := by simp
    unfold Measure.gibbs at h
    rw [hone, div_one, div_one] at h
    simp only [one_mul] at h
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ (hce u).symm)
  -- exchange of the two integrals
  have hjoint : Measurable fun p : (S → G) × G ↦ H (Function.update p.1 e p.2) :=
    hH.meas.comp measurable_update'
  have hint : Integrable (fun p : (S → G) × G ↦ H (Function.update p.1 e p.2))
      ((Measure.conf (probHaar G)).prod (probHaar G)) :=
    Measure.integrable_of_abs_le _ _ hjoint.aestronglyMeasurable K fun p ↦ hH.bd _
  have hswap := integral_integral_swap (f := fun (u : S → G) (v : G) ↦ H (Function.update u e v))
    hint
  rw [← hB, hswap]
  simp only [hA]
  simp

/-! ## A ranked set of coordinates -/

/-- The configuration with the coordinates of `A` set to one. -/
def fixOn (A : Finset S) (u : S → G) : S → G := fun i ↦ if i ∈ A then 1 else u i

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma measurable_fixOn (A : Finset S) : Measurable (fixOn A : (S → G) → (S → G)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  unfold fixOn
  by_cases h : i ∈ A
  · simp only [h, ite_true]
    exact measurable_const
  · simp only [h, ite_false]
    exact measurable_pi_apply i

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
lemma fixOn_empty (u : S → G) : fixOn ∅ u = u := by
  funext i
  simp [fixOn]

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Fixing forgets the value at a fixed coordinate. -/
lemma fixOn_update_of_mem {A : Finset S} {e : S} (he : e ∈ A) (u : S → G) (v : G) :
    fixOn A (Function.update u e v) = fixOn A u := by
  funext i
  unfold fixOn
  by_cases h : i ∈ A
  · simp [h]
  · have hie : i ≠ e := fun hh ↦ h (hh ▸ he)
    simp [h, hie]

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Fixing commutes with an update at a coordinate that is not fixed. -/
lemma fixOn_update_of_not_mem {A : Finset S} {e : S} (he : e ∉ A) (u : S → G) (v : G) :
    fixOn A (Function.update u e v) = Function.update (fixOn A u) e v := by
  funext i
  unfold fixOn
  by_cases hie : i = e
  · subst hie
    simp [he]
  · simp [hie]

omit [Fintype S] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Fixing one more coordinate. -/
lemma fixOn_insert (A : Finset S) (e : S) (u : S → G) :
    fixOn (insert e A) u = fixOn A (Function.update u e 1) := by
  funext i
  unfold fixOn
  by_cases hie : i = e
  · subst hie
    simp
  · simp [Finset.mem_insert, hie]

/-- **A RANKED SET OF COORDINATES SET TO ONE.** If every coordinate `e` of `A` and every value
`v` have a translation that leaves the function unchanged, carries `v` to one at `e`, and does
not move the coordinates of `A` of rank at most that of `e`, then the integral of the function
is the integral of the function with all coordinates of `A` set to one. -/
theorem integral_eq_integral_fixOn {H : (S → G) → ℝ} {K : ℝ} (hH : Measure.Obs H K)
    (rank : S → ℕ) (A : Finset S)
    (hstep : ∀ e ∈ A, ∀ v : G, ∃ a b : S → G, a e * v * b e = 1 ∧
      (∀ u, H (bitrans a b u) = H u) ∧
      ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e → a e' = 1 ∧ b e' = 1) :
    ∫ u, H u ∂(Measure.conf (probHaar G)) =
      ∫ u, H (fixOn A u) ∂(Measure.conf (probHaar G)) := by
  have key : ∀ A : Finset S,
      (∀ e ∈ A, ∀ v : G, ∃ a b : S → G, a e * v * b e = 1 ∧
        (∀ u, H (bitrans a b u) = H u) ∧
        ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e → a e' = 1 ∧ b e' = 1) →
      ∫ u, H u ∂(Measure.conf (probHaar G)) =
        ∫ u, H (fixOn A u) ∂(Measure.conf (probHaar G)) := by
    intro A
    refine Finset.induction_on_max_value rank A ?_ ?_
    · intro _
      simp only [fixOn_empty]
    · intro e s hes hmax ih hst
      have ih' := ih fun e₀ he₀ v ↦ by
        obtain ⟨a, b, hab, hinv, hone⟩ := hst e₀ (Finset.mem_insert_of_mem he₀) v
        exact ⟨a, b, hab, hinv, fun e' he' ↦ hone e' (Finset.mem_insert_of_mem he')⟩
      rw [ih']
      have hH' : Measure.Obs (fun u ↦ H (fixOn s u)) K :=
        ⟨hH.meas.comp (measurable_fixOn s), fun u ↦ hH.bd _⟩
      have h1 := integral_eq_integral_update_one hH' e fun v ↦ by
        obtain ⟨a, b, hab, hinv, hone⟩ := hst e (Finset.mem_insert_self e s) v
        refine ⟨a, b, hab, fun u ↦ ?_⟩
        have hcomm : fixOn s (bitrans a b u) = bitrans a b (fixOn s u) := by
          funext i
          unfold fixOn bitrans
          by_cases hi : i ∈ s
          · have hie : i ≠ e := fun hh ↦ hes (hh ▸ hi)
            obtain ⟨ha1, hb1⟩ := hone i (Finset.mem_insert_of_mem hi) hie (hmax i hi)
            simp [hi, ha1, hb1]
          · simp [hi]
        change H (fixOn s (bitrans a b u)) = H (fixOn s u)
        rw [hcomm, hinv]
      rw [h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change H (fixOn s (Function.update u e 1)) = H (fixOn (insert e s) u)
      rw [fixOn_insert]
  exact key A hstep

/-- **GAUGE FIXING ON A RANKED SET OF EDGES.** For a function of the configurations on the edges
`S` of a graph on `T`, unchanged by every gauge transformation: if every edge `e` of `A` has an
end `own e`, different from its other end, that is an end of no other edge of `A` of rank at
most that of `e`, then the integral of the function is its integral with the edges of `A` set
to one. -/
theorem integral_eq_integral_fixOn_of_act {T : Type*} (src tgt : S → T)
    {H : (S → G) → ℝ} {K : ℝ} (hH : Measure.Obs H K)
    (hinv : ∀ (γ : T → G) (u : S → G), H (act src tgt γ u) = H u)
    (own : S → T) (rank : S → ℕ) (A : Finset S)
    (hown : ∀ e ∈ A, (own e = src e ∧ tgt e ≠ src e) ∨ (own e = tgt e ∧ src e ≠ tgt e))
    (hord : ∀ e ∈ A, ∀ e' ∈ A, e' ≠ e → rank e' ≤ rank e →
      own e ≠ src e' ∧ own e ≠ tgt e') :
    ∫ u, H u ∂(Measure.conf (probHaar G)) =
      ∫ u, H (fixOn A u) ∂(Measure.conf (probHaar G)) := by
  classical
  refine integral_eq_integral_fixOn hH rank A fun e he v ↦ ?_
  rcases hown e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun i ↦ Function.update (fun _ : T ↦ (1 : G)) (own e) v⁻¹ (src i),
      fun i ↦ (Function.update (fun _ : T ↦ (1 : G)) (own e) v⁻¹ (tgt i))⁻¹, ?_,
      fun u ↦ hinv _ u, fun e' he' hne hr ↦ ?_⟩
    · simp [h1, h2]
    · obtain ⟨k1, k2⟩ := hord e he e' he' hne hr
      simp [k1.symm, k2.symm]
  · refine ⟨fun i ↦ Function.update (fun _ : T ↦ (1 : G)) (own e) v (src i),
      fun i ↦ (Function.update (fun _ : T ↦ (1 : G)) (own e) v (tgt i))⁻¹, ?_,
      fun u ↦ hinv _ u, fun e' he' hne hr ↦ ?_⟩
    · simp [h1, h2]
    · obtain ⟨k1, k2⟩ := hord e he e' he' hne hr
      simp [k1.symm, k2.symm]

end

end Aperanton.GaugeFixingOfProductHaarIntegralsAlongARankedSetOfCoordinates
