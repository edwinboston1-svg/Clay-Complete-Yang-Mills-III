/-
  LayerReflectionConfigProbe.lean -- known answers K71 for the module LayerReflectionConfig4D
  (the Clay spec page's section 107, staked `2da8a2c36b`; there K-LC).

    K71a  the mirror of the constant configuration `1` is the constant configuration `1`.
    K71b  (i) applied at `F U = s (U_p)`, `p` a plaquette of space based at the time `0`: a
          function that is not constant meets the two hypotheses of (i).  It reads the half by
          the `OneStep4D.dependsOn_hol` of the kernel and HS1 of `CubeFieldHalfSupport4D` (its
          four links are links of space at the time `0`), and it is invariant at the two ends
          because the holonomy of a plaquette is conjugated by a gauge transformation.
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.LayerReflectionConfig4D
import Aperanton.CubeFieldHalfSupport4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.PlaquetteSliceCumulant4D Aperanton.CubeFieldHalfSupport4D
open Aperanton.LayerReflectionConfig4D

namespace Aperanton.Probes.LayerReflectionConfig

/-- K71a. -/
theorem k71a {N : Fin 4 → ℕ} {G : Type*} [Group G] :
    layerRefl (fun _ : Link4D N ↦ (1 : G)) = fun _ ↦ 1 := by
  funext e
  change (if e.2 = 0 then ((1 : G))⁻¹ else 1) = 1
  split_ifs <;> simp

/-- The four links of a plaquette of space based at the time `0` are outside the negative half
at every depth `q < N 0`. -/
lemma plaqSpace_reads {N : Fin 4 → ℕ} {q : ℕ} (hq : q < N 0) (p : Plaquette4D N)
    (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) :
    ∀ ℓ : Link4D N, LinkIn ℓ p → ¬ isNegHalfLink q ℓ := by
  have hp2 : p.2.1.2 ≠ 0 := fun h ↦ by
    have hlt : p.2.1.1 < p.2.1.2 := p.2.2
    rw [h] at hlt
    exact absurd hlt (Fin.not_lt_zero _)
  have h0 : p.1 0 = ((0 : ℤ) : ZMod (N 0)) := by rw [hp0, Int.cast_zero]
  have hs1 : shiftSite4D p.1 p.2.1.1 0 = ((0 : ℤ) : ZMod (N 0)) := by
    unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm hp1), h0]
  have hs2 : shiftSite4D p.1 p.2.1.2 0 = ((0 : ℤ) : ZMod (N 0)) := by
    unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm hp2), h0]
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := by omega
  rintro ℓ (rfl | rfl | rfl | rfl)
  · exact not_isNegHalfLink_of_time_lt hq (k := 0) le_rfl hq0 h0 (fun h ↦ absurd h hp1)
  · exact not_isNegHalfLink_of_time_lt hq (k := 0) le_rfl hq0 hs1 (fun h ↦ absurd h hp2)
  · exact not_isNegHalfLink_of_time_lt hq (k := 0) le_rfl hq0 hs2 (fun h ↦ absurd h hp1)
  · exact not_isNegHalfLink_of_time_lt hq (k := 0) le_rfl hq0 h0 (fun h ↦ absurd h hp2)

/-- K71b. -/
theorem k71b {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) (p : Plaquette4D N) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) :
    0 ≤ ymExpect4D G s β N
          (fun U ↦ s (plaquetteHolonomy4D (layerRefl U) p) * s (plaquetteHolonomy4D U p)) -
      ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)) ^ 2 := by
  have hq : m < N 0 := by
    rw [hN]
    change m < 2 * (m + 1)
    omega
  exact layer_refl_var_nonneg hN hm hs hconj hb hfeat hβ
    (F := fun U ↦ s (plaquetteHolonomy4D U p))
    (hs.comp (continuous_plaquetteHolonomy4D G p))
    (Aperanton.OneStep4D.dependsOn_hol (plaqSpace_reads hq p hp0 hp1) s)
    (EndInv.of_gauge_inv (fun g U ↦ by
      rw [plaquetteHolonomy4D_gaugeTransform, hconj]) m)

end Aperanton.Probes.LayerReflectionConfig

#print axioms Aperanton.Probes.LayerReflectionConfig.k71a
#print axioms Aperanton.Probes.LayerReflectionConfig.k71b
