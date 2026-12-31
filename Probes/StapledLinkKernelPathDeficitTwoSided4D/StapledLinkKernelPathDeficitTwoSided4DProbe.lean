import Aperanton.StapledLinkKernelPathDeficitTwoSided4D

open MeasureTheory Filter
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.StapledLinkKernelUniformSupBound4D
open Aperanton.StapledLinkKernelPathDeficitTwoSided4D

/- PROBE 1 (the claim of the control is false). The link kernel integrates to one over the
   coarse link value, so it is not at least 2 at every value. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nf Nc : Fin 4 → ℕ} (a : ℝ) (U : Link4D Nf → G) (ℓ : Link4D Nc) :
    ¬ ∀ v : G, (2 : ℝ) ≤ stapledLinkKer G (charPlaq G R) a U ℓ v := by
  intro h
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hint := integral_stapledLinkKer G hs a U ℓ
  have hker_cont : Continuous fun v : G ↦ stapledLinkKer G (charPlaq G R) a U ℓ v := by
    unfold stapledLinkKer
    simp_rw [stapledLinkAct_def]
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun η' _ ↦
      continuous_finsetSum _ fun σ _ ↦ hs.comp (continuous_const.mul continuous_id)))).div_const _
  have hle : ∫ _v : G, (2 : ℝ) ∂(probHaar G) ≤
      ∫ v : G, stapledLinkKer G (charPlaq G R) a U ℓ v ∂(probHaar G) :=
    integral_mono (integrable_const _)
      (hker_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h
  have h2 : ∫ _v : G, (2 : ℝ) ∂(probHaar G) = 2 := by simp
  rw [hint, h2] at hle
  norm_num at hle

/- PROBE 2 (the two sides are compatible). The lower side is below the constant of the upper
   side: `exp (-a Δ) ≤ e (4 d³ (1 + |a|))^(2 d²)`. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v : G) :
    Real.exp (-a * stapledPathDeficit R U ℓ v) ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + |a|)) ^ (d * (d * 2)) := by
  have h := stapledLinkKer_le_poly_mul_exp_deficit G R hd a U ℓ v v
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  exact (exp_neg_mul_deficit_le_stapledLinkKer G R ha U ℓ v).trans h

/- PROBE 3 (the use of the misalignment bound). If the reference value `v₀` has mean path
   deficit at most `ε` and `v` has deficit at least `δ` from `v₀`, the kernel at `v` is at most
   the constant times `exp (-a (δ / 2 - 2 ε))`, at every fine field. -/
example (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ} (R : ContUnitaryRep G d) (hd : 1 ≤ d)
    {Nf Nc : Fin 4 → ℕ} {a : ℝ} (ha : 0 ≤ a) (U : Link4D Nf → G) (ℓ : Link4D Nc) (v v₀ : G)
    {ε δ : ℝ} (hΔ : stapledPathDeficit R U ℓ v₀ ≤ ε)
    (hδ : δ ≤ (d : ℝ) - charPlaq G R (v₀⁻¹ * v)) :
    stapledLinkKer G (charPlaq G R) a U ℓ v ≤
      Real.exp 1 * (4 * (d : ℝ) ^ 3 * (1 + a)) ^ (d * (d * 2)) *
        Real.exp (-a * (δ / 2 - 2 * ε)) := by
  refine (stapledLinkKer_le_of_misaligned G R hd ha U ℓ v v₀).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have h := mul_le_mul_of_nonneg_left
    (show δ / 2 - 2 * ε ≤ ((d : ℝ) - charPlaq G R (v₀⁻¹ * v)) / 2 -
      2 * stapledPathDeficit R U ℓ v₀ by linarith) ha
  linarith

#print axioms exp_neg_mul_deficit_le_stapledLinkKer
#print axioms stapledLinkKer_le_of_misaligned
