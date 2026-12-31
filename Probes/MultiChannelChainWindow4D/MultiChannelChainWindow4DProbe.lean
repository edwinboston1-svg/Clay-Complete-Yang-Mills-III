import Aperanton.MultiChannelChainWindow4D
import Aperanton.CubeMeshContraction4D

/-!
# Probe of the multi-channel chain window (the Clay-synthesis page, section 9V, module 2)

W1: the rung `mc_rung` at the group SU(2), as stated.

W2: THE HYPOTHESES OF `mc_rung` ARE MET TOGETHER BY A FIELD OF THE LIBRARY, ON THE CUBIC TORUS.
The cube field of a carrier, as a family over one channel with the sign `+1`: it is continuous,
gauge invariant, covariant under the cell reflection and the time shift, bounded by `1`, local
at the radius `1`. The torus is `cube4 (2M)`, handed to the rung through
`CubeMeshContraction4D.cube4_eq_cons4`. So the rung holds for it with the constant
`12 · (mcWinConst 1 x)²`.

Neither row proves a cold box: `swapDefect4D ≤ 1/80` is a hypothesis of both. 2026-11-29.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelChainWindow4DProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.CubeMeshContraction4D (cube4_eq_cons4)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D

noncomputable section

/-- W1. The rung at SU(2). -/
abbrev w1_su2 := @mc_rung SU2Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- W2. The rung at the cube field of a carrier on the cubic torus. -/
theorem w2_cubeField {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G C.rep) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a)
    (x : MCPChain Unit →₀ ℝ) {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.1) (v : Spacetime4), P.2.2.1 i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (hlow : (((1 : ℕ) : ℝ) + 1) * a ≤ t₁)
    (hroom : 2 * R₁ + (4 * ((1 : ℕ) : ℝ) + 4) * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    |mcForm (latMixS (cube4 (2 * M)) (charPlaq G C.rep) β a
          (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x
          (mcShiftLin (a * (j : ℝ)) x) -
        (mcForm (latMixS (cube4 (2 * M)) (charPlaq G C.rep) β a
          (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x
          (Finsupp.single (mcVac Unit) 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          max (mcForm (latMixS (cube4 (2 * M)) (charPlaq G C.rep) β a
              (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x x -
            (mcForm (latMixS (cube4 (2 * M)) (charPlaq G C.rep) β a
              (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x
              (Finsupp.single (mcVac Unit) 1)) ^ 2) 0 +
        12 * mcWinConst (fun _ : Unit ↦ (1 : ℝ)) x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) :=
  mc_rung C.rep hβ hN₀ hcold k M hM (cube4_eq_cons4 (2 * M)) ha
    (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))
    (fun _ σ ↦ continuous_plaqCubeCellField (continuous_charPlaq G C.rep) σ)
    (fun _ σ γ U ↦ by
      unfold plaqCubeCellField
      simp only [plaquetteHolonomy4D_gaugeTransform, charPlaq_conj])
    (fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (fun _ σ U ↦ by
      rw [one_mul]
      exact plaqCubeCellField_cellRefl0 (charPlaq G C.rep) (charPlaq_conj G C.rep)
        (charPlaq_inv G C.rep) σ U)
    (fun _ j σ U ↦ plaqCubeCellField_shift0 (charPlaq G C.rep) j σ U)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ σ U ↦ abs_plaqCubeCellField_le (charPlaq G C.rep) (abs_wilsonPlaq_le C)
      (wilsonPlaq_one_pos C) σ U)
    x 1 (fun _ _ _ σ U V h ↦ plaqCubeCellField_local (charPlaq G C.rep) σ U V h)
    hR₁ hbd j hlow hroom

end

end Aperanton.MultiChannelChainWindow4DProbe
