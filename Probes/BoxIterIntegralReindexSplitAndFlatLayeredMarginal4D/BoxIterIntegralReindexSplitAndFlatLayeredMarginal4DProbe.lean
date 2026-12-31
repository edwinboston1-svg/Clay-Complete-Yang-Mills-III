import Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

open MeasureTheory
open Aperanton.PrekopaLeindlerAndHaarJacobianLogConcavity4D
open Aperanton.MarginalFreeEnergySandwichAndMixedDifferenceBound4D
open Aperanton.BoxIterIntegralReindexSplitAndFlatLayeredMarginal4D

/-- The two coordinates of a box of dimension `2` exchanged: the box integral is the same. -/
example {a b : ℝ} (hab : a ≤ b) {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral 2 a b (fun x ↦ f (fun j ↦ x ((Equiv.swap (0 : Fin 2) 1).symm j))) =
      boxIterIntegral 2 a b f :=
  boxIterIntegral_reindex hab (Equiv.swap (0 : Fin 2) 1) hf

/-- The known answer with an empty second group: the inner integral is the value at the empty
    vector. -/
example {a b : ℝ} (hab : a ≤ b) (D : ℕ) {f : (Fin (D + 0) → ℝ) → ℝ} (hf : Continuous f) :
    boxIterIntegral (D + 0) a b f =
      boxIterIntegral D a b (fun x ↦ f (Fin.append x Fin.elim0)) :=
  boxIterIntegral_append_split hab D 0 hf

/-- The known answer with no integrated layer: the flat box is the innermost layer, and the
    density is `A₀ + B t`. -/
example {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t))
    {A₀ g : (Fin (D 0) → ℝ) → ℝ} (hA₀ : Continuous A₀) (hg : Continuous g) :
    boxProbExpect (flatDim D 0) a b
        (fun z ↦ A₀ (flatHead D 0 z) + flatLayeredDensity D A B 0 t z)
        (fun z ↦ g (flatHead D 0 z)) =
      boxProbExpect (D 0) a b (fun x ↦ A₀ x + B t x) g :=
  boxProbExpect_flatLayered_head_eq hlt hBc 0 (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) hA₀ hg

/-- One integrated layer, written out: on the flat box of the two groups of coordinates the
    mean of a function of the first group is its mean under `A₀` plus the free energy of the
    second group. -/
example {D : ℕ → ℕ} {a b : ℝ} (hlt : a < b)
    {A : (k : ℕ) → (Fin (D (k + 1)) → ℝ) → (Fin (D k) → ℝ) → ℝ}
    {B : ℝ → (Fin (D 0) → ℝ) → ℝ} {t : ℝ} (hBc : Continuous (B t))
    (hA : Continuous fun p : (Fin (D 1) → ℝ) × (Fin (D 0) → ℝ) ↦ A 0 p.1 p.2)
    {A₀ g : (Fin (D 1) → ℝ) → ℝ} (hA₀ : Continuous A₀) (hg : Continuous g) :
    boxProbExpect (D 1 + D 0) a b
        (fun z ↦ A₀ (fun i ↦ z (Fin.castAdd (D 0) i)) +
          (A 0 (fun i ↦ z (Fin.castAdd (D 0) i)) (fun j ↦ z (Fin.natAdd (D 1) j)) +
            B t (fun j ↦ z (Fin.natAdd (D 1) j))))
        (fun z ↦ g (fun i ↦ z (Fin.castAdd (D 0) i))) =
      boxProbExpect (D 1) a b
        (fun y ↦ A₀ y + boxFreeEnergy (D 0) a b (fun x ↦ A 0 y x + B t x)) g :=
  boxProbExpect_flatLayered_head_eq hlt hBc 1
    (fun k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0
      exact hA) hA₀ hg
