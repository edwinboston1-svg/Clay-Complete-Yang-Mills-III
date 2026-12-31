import Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

/-!
# Probe of the covariance through the second moment of the slice mean (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.FinestSliceConditionalMeanIsOneRungMean4D
open Aperanton.OneRungNestedSetsClassTower4D
open Aperanton.CovarianceThroughTheSecondMomentOfTheSliceMeanAndFarHessianKernelEntries4D

/- PROBE 1 (the covariance with a constant). The known answer: a constant `k` has no
   covariance with any bounded measurable `Φ`. The module's law with `Ψ = k` and `d = k` has
   the right side `second moment of the slice mean · E_S[(k − k)²] = · 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) {BΦ : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ)
    (k : ℝ) (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * k) Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun _ ↦ k) Vc U = 0 := by
  have h := stepSetCondExpect_cov_sq_le_of_sliceMean G hs a β S_a S hsub hΦ_m
    (Ψ := fun _ ↦ k) measurable_const hΦ_b (BΨ := |k|) (fun _ ↦ le_rfl) Vc
    (fun _ _ ↦ rfl) 0 k U
  have hz : (fun _ : Link4D Nf → G ↦ (k - k) ^ 2) = fun _ ↦ (0 : ℝ) := by
    funext _
    ring
  rw [hz, stepSetCondExpect_const G hs a β S 0 Vc U, mul_zero] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))

/- PROBE 2 (a slice mean that is one number). The known answer: if the one-rung mean of `Φ`
   over `S_a` is the number `c` at every outside, `Φ` has no covariance with any `Ψ` off the
   slice. The pinned form at `ε = 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hΨ_off : ∀ (U' : Link4D Nf → G) (u : Subtype S_a → G),
      Ψ (patchLinks S_a u U') = Ψ U')
    (hone : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' = c)
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U = 0 := by
  have h := stepSetCondExpect_cov_sq_le_of_pinned G hs a β S_a S hsub hΦ_m hΨ_m hΦ_b hΨ_b Vc
    hΨ_off (c := c) (ε := 0) (fun U' ↦ by rw [hone U', sub_self, abs_zero]) 0 U
  rw [zero_pow two_ne_zero, zero_mul] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))

/- PROBE 3 (the Cauchy-Schwarz inequality at `h = 1`). The known answer: the square of a mean
   is at most the mean of the square. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ) (S : Link4D Nf → Prop) [DecidablePred S]
    {g : (Link4D Nf → G) → ℝ} (hg : Measurable g) {Bg : ℝ} (hgb : ∀ U, |g U| ≤ Bg)
    (Vc : Link4D Nc → G) (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S g Vc U ^ 2 ≤
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ g U' ^ 2) Vc U := by
  have h := stepSetCondExpect_mul_sq_le G hs a β S hg (h := fun _ ↦ (1 : ℝ)) measurable_const
    hgb (Bh := 1) (fun _ ↦ by rw [abs_one]) Vc U
  have h1 : (fun U' : Link4D Nf → G ↦ g U' * 1) = g := by
    funext U'
    ring
  have h2 : (fun _ : Link4D Nf → G ↦ (1 : ℝ) ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext _
    ring
  rw [h1, h2, stepSetCondExpect_const G hs a β S 1 Vc U, mul_one] at h
  exact h

/- PROBE 4 (a slice mean that is one number, with any observable). The known answer: if the
   one-rung mean of `Φ` over `S_a` is the number `c` at every outside, the covariance of `Φ`
   with EVERY bounded measurable `Ψ` under the mean of `S` is the mean over the outsides of
   `S_a` of their covariance under the mean of `S_a`. The total-covariance form at `ε = 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    (S_a S : Link4D Nf → Prop) [DecidablePred S_a] [DecidablePred S]
    (hsub : ∀ e : Link4D Nf, S_a e → S e)
    {Φ Ψ : (Link4D Nf → G) → ℝ} (hΦ_m : Measurable Φ) (hΨ_m : Measurable Ψ)
    {BΦ BΨ c : ℝ} (hΦ_b : ∀ U, |Φ U| ≤ BΦ) (hΨ_b : ∀ U, |Ψ U| ≤ BΨ)
    (Vc : Link4D Nc → G)
    (hone : ∀ U' : Link4D Nf → G,
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' = c)
    (U : Link4D Nf → G) :
    stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S (fun U' ↦ Φ U' * Ψ U') Vc U -
        stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Φ Vc U *
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S Ψ Vc U =
      stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S
        (fun U' ↦
          stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a (fun U'' ↦ Φ U'' * Ψ U'') Vc U' -
            stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Φ Vc U' *
              stepSetCondExpect G (Nf := Nf) (Nc := Nc) s a β S_a Ψ Vc U') Vc U := by
  have h := stepSetCondExpect_cov_sub_mean_sliceCov_sq_le_of_pinned G hs a β S_a S hsub hΦ_m
    hΨ_m hΦ_b hΨ_b Vc (c := c) (ε := 0) (fun U' ↦ by rw [hone U', sub_self, abs_zero]) 0 U
  rw [zero_pow two_ne_zero, zero_mul] at h
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _)))
