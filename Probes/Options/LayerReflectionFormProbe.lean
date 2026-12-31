/-
  LayerReflectionFormProbe.lean -- known answers K69 for the module LayerReflectionForm4D (the
  Clay spec page's section 101, staked `03dfe9921f`; there K-LF2).

  The plaquette function is the constant `1` on an arbitrary compact group: a continuous class
  function that does not see the inversion, with one feature, the constant `1`.  Every
  hypothesis on the function, on its feature and on the block functions is discharged here.

    K69a  LF2 at `A = B = 1`, time extent four: the partition function is the form of the kernel
          of the reflection on the weight of a block.
    K69b  LF3 at `A = 1`: the hypotheses of the positivity can be met together.
    K69c  LF5 at `A = 1` and the combination with one product: the hypotheses of the shift can be
          met together, for any four distinct links (their existence on a torus with sides at
          least two is the next module's).
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.LayerReflectionForm4D

open MeasureTheory Aperanton.LatticeGaugeModel4D Aperanton.BondMoveDecimation4D
open Aperanton.LayerBlockSplit4D Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D

namespace Aperanton.Probes.LayerReflectionForm

/-- K69a. -/
theorem k69a {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] (β : ℝ) :
    wilsonPartition4D G (fun _ : G ↦ (1 : ℝ)) β (cons4 (2 * (1 + 1)) Ms) =
      form (blockHaar G Ms 1) (kMir (wilsonP (fun _ : G ↦ (1 : ℝ)) β))
        (halfW (wilsonP (fun _ : G ↦ (1 : ℝ)) β))
        (halfW (wilsonP (fun _ : G ↦ (1 : ℝ)) β)) :=
  wilsonPartition4D_eq_form continuous_const (fun _ _ ↦ rfl) (fun _ ↦ rfl) β Nat.one_pos

/-- The one feature of the constant function. -/
def b1 (G : Type*) : Unit → G → ℝ := fun _ _ ↦ 1

lemma hfeat1 (G : Type*) [Group G] (g u : G) :
    (fun _ : G ↦ (1 : ℝ)) (g * u⁻¹) = ∑ j : Unit, b1 G j g * b1 G j u := by
  simp [b1]

lemma hb1 (G : Type*) [TopologicalSpace G] (j : Unit) : Continuous (b1 G j) :=
  continuous_const

/-- K69b. -/
theorem k69b {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ymExpect4D G (fun _ : G ↦ (1 : ℝ)) β (cons4 (2 * (1 + 1)) Ms) (fun _ ↦ 1) :=
  ymExpect4D_layer_nonneg (Ms := Ms) (m := 1) continuous_const (fun _ _ ↦ rfl) (b := b1 G)
    (hb1 G) (hfeat1 G) hβ Nat.one_pos (A := fun _ ↦ 1) continuous_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ (mul_one (1 : ℝ)).symm)

/-- K69c. -/
theorem k69c {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {β : ℝ} (hβ : 0 < β)
    {ℓ : Fin 4 → Link3D Ms} (hℓ : Function.Injective ℓ) :
    ymExpect4D G (fun _ : G ↦ (1 : ℝ)) β (cons4 (2 * (1 + 1)) Ms) (fun _ ↦ 1) ^ 2 ≤
      ((∑ a : Unit, (fun _ : Unit ↦ (1 : ℝ)) a ^ 2) * shiftConst 4 β (4 * 1) *
          Real.exp (β * (4 * 1))) *
        ymExpect4D G (fun _ : G ↦ (1 : ℝ)) β (cons4 (2 * (1 + 1)) Ms) (fun _ ↦ 1) :=
  ymExpect4D_layer_shift (Ms := Ms) (m := 1) continuous_const (fun _ _ ↦ rfl) (b := b1 G)
    (hb1 G) (hfeat1 G) (Bd := 1) (fun _ ↦ le_of_eq abs_one) hβ Nat.one_pos
    hℓ (ι := fun (_ : Unit) (_ : Fin 4) ↦ ()) (fun a a' _ ↦ Subsingleton.elim a a')
    (fun _ : Unit ↦ (1 : ℝ)) (A := fun _ ↦ 1) continuous_const (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (Mo := fun _ ↦ 1) (fun _ _ ↦ rfl) (fun x ↦ by simp [b1])
    (fun _ _ ↦ (mul_one (1 : ℝ)).symm) (fun _ _ ↦ (mul_one (1 : ℝ)).symm)

end Aperanton.Probes.LayerReflectionForm

#print axioms Aperanton.Probes.LayerReflectionForm.k69a
#print axioms Aperanton.Probes.LayerReflectionForm.k69b
#print axioms Aperanton.Probes.LayerReflectionForm.k69c
