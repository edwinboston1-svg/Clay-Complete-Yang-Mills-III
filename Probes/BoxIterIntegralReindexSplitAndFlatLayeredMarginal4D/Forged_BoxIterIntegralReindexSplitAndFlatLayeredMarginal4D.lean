import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

/- FORGED CONTROL. A false claim that must be rejected: behind one integrated layer the density
   of the innermost layer is claimed to be `A₀` alone, with the free energy of the layer left
   out. -/
example {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t))
    (hA : Continuous fun p : (Fin (D 1) → ℝ) × (Fin (D 0) → ℝ) ↦ A 0 p.1 p.2)
    {A₀ g : (Fin (D 1) → ℝ) → ℝ} (hA₀ : Continuous A₀) (hg : Continuous g) :
    boxProbExpect (flatDim D 1) a b
        (fun z ↦ A₀ (flatHead D 1 z) + flatLayeredDensity D A B 1 t z)
        (fun z ↦ g (flatHead D 1 z)) =
      boxProbExpect (D 1) a b (fun y ↦ A₀ y) g :=
  boxProbExpect_flatLayered_head_eq hlt hBc 1
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      exact hA) hA₀ hg
