import Aperanton.OneRungNestedSetsClassTower4D

open MeasureTheory
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.ClassTowerCentredReductionAndRoughGroupRules4D
open Aperanton.OneRungNestedSetsClassTower4D

/- PROBE 1 (the conditional mean of a constant is the constant, so the claim of the control is
   false). The one-rung conditional mean of the constant 2 is never 1. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ (2 : ℝ)) Vc U ≠ 1 := by
  rw [stepSetCondExpect_const G hs a β S 2 Vc U]
  norm_num

/- PROBE 2 (three nested sets). The tower rule used twice: for `S_a ⊆ S_b ⊆ S` the mean over
   `S` of the mean over `S_b` of the mean over `S_a` is the mean over `S`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S_b S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S_b] [DecidablePred S]
    (hab : ∀ e : Link4D Nf, S_a e → S_b e) (hb : ∀ e : Link4D Nf, S_b e → S e)
    {f : (Link4D Nf → G) → ℝ} (hf_m : Measurable f) {B : ℝ} (hf_b : ∀ U, |f U| ≤ B)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_b
          (fun U'' ↦ stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U'') Vc U') Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S f Vc U := by
  have hg_m := measurable_stepSetCondExpect G (Nf := Nf) (Nc := Nc) hs a β S_a hf_m Vc
  have hg_b : ∀ U' : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a f Vc U'| ≤ B :=
    fun U' ↦ abs_stepSetCondExpect_le G hs a β S_a hf_m hf_b Vc U'
  rw [stepSetCondExpect_tower G hs a β S_b S hb hg_m hg_b Vc U]
  exact stepSetCondExpect_tower G hs a β S_a S (fun e he ↦ hb e (hab e he)) hf_m hf_b Vc U

/- PROBE 3 (the instance feeds root 912's centred reduction). On the tower of the one-rung
   conditional means over an increasing family of sets of fine links, for bounded measurable
   `Φ` and a measurable cutoff `χ₁` between 0 and 1: if the mean over the first set of
   `(Φ - c) χ₁` is at most `ε₁` at every configuration, then at every later set the centred
   value of `Φ` differs from the centred value of the residual `(Φ - c)(1 - χ₁)` by at most
   `2 ε₁`, the statement written with `stepSetCondExpect`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (Vc : Link4D Nc → G)
    (S : ℕ → Link4D Nf → Prop) [∀ m, DecidablePred (S m)]
    (hmono : ∀ (m : ℕ) (e : Link4D Nf), S m e → S (m + 1) e)
    (S_top : Link4D Nf → Prop) [DecidablePred S_top]
    (htop : ∀ (m : ℕ) (e : Link4D Nf), S m e → S_top e)
    (U_ref : Link4D Nf → G)
    {Φ χ₁ : (Link4D Nf → G) → ℝ} {B c ε₁ : ℝ}
    (hΦm : Measurable Φ) (hχm : Measurable χ₁)
    (hΦ : ∀ U, |Φ U| ≤ B) (hc : |c| ≤ B) (hχ : ∀ U, 0 ≤ χ₁ U ∧ χ₁ U ≤ 1)
    (hclean : ∀ U₀ : Link4D Nf → G,
      |stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (S 1)
        (fun U ↦ (Φ U - c) * χ₁ U) Vc U₀| ≤ ε₁) :
    ∀ {M : ℕ}, 1 ≤ M → ∀ U₀ : Link4D Nf → G,
      |((stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (S M) Φ Vc U₀ -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_top Φ Vc U_ref) -
        (stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β (S M)
            (fun U ↦ (Φ U - c) * (1 - χ₁ U)) Vc U₀ -
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_top
            (fun U ↦ (Φ U - c) * (1 - χ₁ U)) Vc U_ref))| ≤ 2 * ε₁ :=
  (cleanGroup_centered_reduction_on_class
    (stepSetClassTower G hs a β Vc S hmono S_top htop U_ref)
    (Φ := Φ) (χ₁ := χ₁) ⟨hΦm, B, hΦ⟩
    ⟨hχm, 1, fun U ↦ abs_le.mpr ⟨by linarith [(hχ U).1], (hχ U).2⟩⟩ hΦ hc hχ hclean).2.2

#print axioms stepSetCondExpect_tower
#print axioms stepSetClassTower
