import Aperanton.ColdCubeWindowCluster4D

/-!
# Probe of the window cluster (the Clay-synthesis page, section 9T)

K1: the closing theorem `coldCube_window_variance_cluster` at the group SU(2), as stated.

K2: the closing theorem applied to a function that is NOT a polynomial of plaquette variables:
the cosine of the character of one spatial plaquette of the first slice of the window. It is
continuous, gauge invariant, reads four links of that slice, and is bounded by one, so the
inequality holds for it with the constant `12 · 1²`. The library's theorem for polynomials of
the plaquettes of a window does not reach it.

Neither row proves a cold box: `swapDefect4D ≤ 1/80` is a hypothesis of both.
2026-11-29.
-/

set_option autoImplicit false

namespace Aperanton.ColdCubeWindowCluster4DProbe

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.RegionConditionalExpectation4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.ColdCubeWindowCluster4D

noncomputable section

/-- K1. The closing theorem at SU(2). -/
abbrev k1_su2 := @coldCube_window_variance_cluster SU2Group

section K2

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The cosine of the character of a spatial plaquette of the slice `t`. -/
def cosPlaq {d : ℕ} (R : ContUnitaryRep G d) {L : ℕ} {Ms : Fin 3 → ℕ} (t : ZMod L)
    (q : Plaquette3D Ms) (U : Link4D (cons4 L Ms) → G) : ℝ :=
  Real.cos (charPlaq G R (plaquetteHolonomy4D U (plaqSplitEquiv L Ms (Sum.inr (t, q)))))

/-- K2. The closing theorem for the cosine of the character of a plaquette. -/
theorem k2_cosPlaq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {k₀' w : ℕ} (hw : 1 ≤ w)
    (q : Plaquette3D (fun _ : Fin 3 ↦ 2 * M)) (j g' : ℕ)
    (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    |ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
          cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q (reflLinkConfig0 U) *
            cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q (shift0Conf (j : ℤ) U)) -
        ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
          (cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) (fun U ↦
              cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q (reflLinkConfig0 U) *
                cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q U) -
            ymExpect4D G (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M))
              (cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q) ^ 2) 0 +
        12 * (1 : ℝ) ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have hins : plaqInside (slabClosed ((k₀' + 1 : ℕ) : ZMod (2 * M)) w)
      (plaqSplitEquiv (2 * M) (fun _ : Fin 3 ↦ 2 * M)
        (Sum.inr (((k₀' + 1 : ℕ) : ZMod (2 * M)), q))) := by
    obtain ⟨x, ab⟩ := q
    have ht : inSeg ((k₀' + 1 : ℕ) : ZMod (2 * M)) (w + 1) ((k₀' + 1 : ℕ) : ZMod (2 * M)) :=
      ⟨0, Nat.succ_pos w, by rw [Nat.cast_zero, add_zero]⟩
    rw [plaqSplitEquiv_inr]
    unfold plaqInside
    dsimp only
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ]
    rw [slabClosed_spatial, slabClosed_spatial, slabClosed_spatial, slabClosed_spatial]
    exact ⟨ht, ht, ht, ht⟩
  refine coldCube_window_variance_cluster G R hβ hN₀ hcold k M hM hw
    (F := cosPlaq G R ((k₀' + 1 : ℕ) : ZMod (2 * M)) q) ?_ ?_ ?_ ?_ j g' hL hg'
  · exact Real.continuous_cos.comp ((continuous_charPlaq G R).comp
      (continuous_plaquetteHolonomy4D G _))
  · intro γ U
    unfold cosPlaq
    rw [plaquetteHolonomy4D_gaugeTransform, charPlaq_conj]
  · intro U₁ U₂ hU
    unfold cosPlaq
    rw [plaquetteHolonomy4D_congr_inside hU hins]
  · intro U
    exact Real.abs_cos_le_one _

end K2

end

#print axioms k2_cosPlaq

end Aperanton.ColdCubeWindowCluster4DProbe
