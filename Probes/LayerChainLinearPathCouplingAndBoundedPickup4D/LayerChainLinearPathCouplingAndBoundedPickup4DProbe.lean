import Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D
open Aperanton.LayerChainLinearPathCouplingAndBoundedPickup4D

/-- The two ends of the straight path. -/
example {D₀ : ℕ} (B₀ h : (Fin D₀ → ℝ) → ℝ) (x : Fin D₀ → ℝ) :
    linPath B₀ h 0 x = B₀ x ∧ linPath B₀ h 1 x = B₀ x + h x := by
  constructor
  · change B₀ x + 0 * h x = B₀ x
    ring
  · change B₀ x + 1 * h x = B₀ x + h x
    ring

/-- With no layer the sandwich is an equality: the exterior potential moves by `(t' - t) h`. -/
example {D : ℕ → ℕ} {a b : ℝ}
    (A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ)
    (B₀ h : (Fin (D 0) → ℝ) → ℝ) (t t' : ℝ) (y : Fin (D 0) → ℝ) :
    layeredExteriorV D a b A (linPath B₀ h) 0 t' y -
      layeredExteriorV D a b A (linPath B₀ h) 0 t y = (t' - t) * h y := by
  change (B₀ y + t' * h y) - (B₀ y + t * h y) = (t' - t) * h y
  ring

/-- The known answer of the subdivision with a telescoping term that matters:
    `Φ s = c s - s^2 / 2` and `G s = -s / 2` on `0 ≤ t ≤ t'`. -/
example (c t t' : ℝ) (ht : 0 ≤ t) (htt : t ≤ t') :
    (c * t' - t' ^ 2 / 2) - (c * t - t ^ 2 / 2) ≤ (t' - t) * c := by
  refine sub_le_of_uniform_subdivision (Φ := fun s ↦ c * s - s ^ 2 / 2)
    (G := fun s ↦ -s / 2) (M := t' / 2) htt ?_ ?_
  · intro s hs hs'
    rw [abs_le]
    constructor <;> linarith
  · intro s s' hs hss hs'
    have h0 : 0 ≤ s' := (ht.trans hs).trans hss
    nlinarith [mul_nonneg (sub_nonneg.mpr hss) h0]

/-- The known answer of the comparison of two densities: a density shifted by a constant
    gives no larger mean of a nonnegative function (the factor is `exp 0`). -/
example {D : ℕ} {a b c : ℝ} (hlt : a < b) {W g : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hg : Continuous g) (hg0 : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → 0 ≤ g x) :
    boxProbExpect D a b (fun x ↦ W x + c) g ≤ boxProbExpect D a b W g := by
  have hWc : Continuous fun x : Fin D → ℝ ↦ W x + c := hW.add continuous_const
  have hd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      c ≤ (W x + c) - W x ∧ (W x + c) - W x ≤ c :=
    fun x _ ↦ ⟨by linarith, by linarith⟩
  have h := boxProbExpect_le_exp_mul_of_diff_bounds (W := W) (W' := fun x ↦ W x + c)
    hlt hW hWc hg hg0 hd
  rwa [sub_self, Real.exp_zero, one_mul] at h

/-- Equal densities: the mean of a bounded function does not move. -/
example {D : ℕ} {a b BG : ℝ} (hlt : a < b) {W G : (Fin D → ℝ) → ℝ} (hW : Continuous W)
    (hG : Continuous G) (hGb : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) → |G x| ≤ BG) :
    |boxProbExpect D a b W G - boxProbExpect D a b W G| ≤ 0 := by
  have hd : ∀ x : Fin D → ℝ, (∀ i, x i ∈ Set.Icc a b) →
      (0 : ℝ) ≤ W x - W x ∧ W x - W x ≤ 0 :=
    fun x _ ↦ ⟨by linarith, by linarith⟩
  have h := boxProbExpect_abs_sub_le_of_diff_bounds hlt hW hW hG hGb hd
  rw [sub_zero, Real.exp_zero, sub_self (1 : ℝ), mul_zero] at h
  exact h
