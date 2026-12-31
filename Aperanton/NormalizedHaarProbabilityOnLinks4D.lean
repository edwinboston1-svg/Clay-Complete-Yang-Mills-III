import Aperanton.CompactUnitQuaternionLinks4D
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Normalized Haar probability on unit quaternion links

The whole link space is compact with nonempty interior. Taking it as the
normalizing set gives a probability. Right translates are again left-invariant
probabilities, so uniqueness makes the measure right-invariant as well.
-/

set_option autoImplicit false

namespace WilsonStrip
open MeasureTheory

private def allLinks : TopologicalSpace.PositiveCompacts Link :=
  ⟨⟨Set.univ, isCompact_univ⟩, by
    change (interior (Set.univ : Set Link)).Nonempty
    rw [interior_univ]
    exact Set.univ_nonempty⟩

noncomputable def linkHaar : Measure Link := Measure.haarMeasure allLinks

instance : IsProbabilityMeasure linkHaar :=
  ⟨Measure.haarMeasure_self (K₀ := allLinks)⟩

instance : linkHaar.IsMulLeftInvariant := by
  unfold linkHaar
  infer_instance

theorem unique_link_probability (μ : Measure Link) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ = linkHaar := by
  exact ((Measure.haarMeasure_eq_iff allLinks μ).mpr (measure_univ (μ := μ))).symm

instance : linkHaar.IsMulRightInvariant where
  map_mul_right_eq_self z := by
    have : IsProbabilityMeasure (linkHaar.map (fun x => x * z)) := by
      constructor
      rw [Measure.map_apply (measurable_mul_const z) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    exact unique_link_probability _

noncomputable def productHaar (N : ℕ) : Measure (Fin N → Link) :=
  Measure.pi (fun _ : Fin N => linkHaar)

instance (N : ℕ) : IsProbabilityMeasure (productHaar N) := by
  unfold productHaar
  infer_instance

theorem product_haar_translations {N : ℕ} (n : ℕ) (hn : n < N) (b : Bool) (z : Link) :
    ∃ T : (Fin N → Link) → (Fin N → Link), MeasurePreserving T (productHaar N) (productHaar N) ∧
    ∀ u, (if b then (U (T u) n)⁻¹ else U (T u) n) =
      z * (if b then (U u n)⁻¹ else U u n) ∧ ∀ m, m ≠ n → U (T u) m = U u m :=
  change_one_link linkHaar n hn b z

end WilsonStrip
