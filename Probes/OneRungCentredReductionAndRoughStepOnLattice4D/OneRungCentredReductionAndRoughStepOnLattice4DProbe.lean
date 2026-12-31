import Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.OneRungCentredReductionAndRoughStepOnLattice4D

/- PROBE 1 (the arithmetic of the second line is attained). With `A = 3`, `C = 2`, `Dd = 0`,
   `e = 1`, `c = 1`, `eM = 2`, `eT = 0` the three premises hold and the bound
   `e + (c eM + c eT) = 3` is the value `|A|`. -/
example : |(3 : ℝ)| ≤ 1 + (1 * 2 + 1 * 0) :=
  abs_le_of_centred_residual (A := 3) (C := 2) (Dd := 0) (e := 1) (eM := 2) (eT := 0)
    (c := 1) (by norm_num) (by norm_num) (by norm_num)

example : |(3 : ℝ)| = 1 + (1 * 2 + 1 * 0) := by norm_num

/- PROBE 2 (the claim of the control is false). At the same numbers the three premises hold and
   `|A| ≤ e` does not. -/
example : ¬ (∀ {A C Dd e eM eT c : ℝ}, |A - (C - Dd)| ≤ e → |C| ≤ c * eM → |Dd| ≤ c * eT →
    |A| ≤ e) := by
  intro h
  have h3 := h (A := 3) (C := 2) (Dd := 0) (e := 1) (eM := 2) (eT := 0) (c := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h3

/- PROBE 3 (the domination tool gives root 914's bound). With `w` the constant `B` the tool
   returns `|E[f]| ≤ B` for a measurable `f` bounded by `B`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {f : (Link4D Nf → G) → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U| ≤ B := by
  have h := abs_stepSetCondExpect_le_of_abs_le G hs a β S (f := f) (w := fun _ ↦ B) hf
    measurable_const hb (Bw := |B|) (fun _ ↦ le_rfl) hb Vc U
  rw [stepSetCondExpect_const G hs a β S B Vc U] at h
  exact h

#print axioms concentricBlockBall_oneRung_centred_reduction
#print axioms concentricBlockAnnulus_oneRung_roughStep_split
