import Aperanton.MultiChannelLatticeChainForm4D
import Aperanton.CubeMeshContraction4D

/-!
# Probe of the multi-channel lattice chain form (the Clay-synthesis page, section 9V, module 1)

F1: the hypotheses of `mcForm_latMixS` are met together by a field of the library: the cube
field of a carrier, as a family over one channel with the sign `+1`, on any torus. So the
form of its lattice family is the Wilson expectation of the chain polynomials.

F2: the same against the vacuum: the mean of the chain polynomial.

Neither row is a statement at a cold box. 2026-11-29.
-/

set_option autoImplicit false

namespace Aperanton.MultiChannelLatticeChainForm4DProbe

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.CubeMeshContraction4D (cube4_eq_cons4)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- F1. The form identity at the cube field of a carrier. -/
theorem f1_cubeField {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a) (x y : MCPChain Unit →₀ ℝ) :
    mcForm (latMixS N (charPlaq G C.rep) β a
        (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x y =
      ymExpect4D G (charPlaq G C.rep) β N (fun U ↦
        mcChainPoly N a (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep)) x
            (reflLinkConfig0 U) *
          mcChainPoly N a (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep)) y U) :=
  mcForm_latMixS (continuous_charPlaq G C.rep) (charPlaq_conj G C.rep) (charPlaq_inv G C.rep) β ha
    (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))
    (fun _ σ ↦ continuous_plaqCubeCellField (continuous_charPlaq G C.rep) σ)
    (fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (fun _ σ U ↦ by
      rw [one_mul]
      exact plaqCubeCellField_cellRefl0 (charPlaq G C.rep) (charPlaq_conj G C.rep)
        (charPlaq_inv G C.rep) σ U)
    x y

/-- F2. The form against the vacuum at the cube field of a carrier. -/
theorem f2_cubeField_vac {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a) (x : MCPChain Unit →₀ ℝ) :
    mcForm (latMixS N (charPlaq G C.rep) β a
        (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))) (fun _ ↦ 1) x
        (Finsupp.single (mcVac Unit) 1) =
      ymExpect4D G (charPlaq G C.rep) β N
        (mcChainPoly N a (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep)) x) :=
  mcForm_latMixS_vac (continuous_charPlaq G C.rep) (charPlaq_conj G C.rep)
    (charPlaq_inv G C.rep) β ha
    (fun _ : Unit ↦ plaqCubeCellField (charPlaq G C.rep))
    (fun _ σ ↦ continuous_plaqCubeCellField (continuous_charPlaq G C.rep) σ)
    (fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (fun _ σ U ↦ by
      rw [one_mul]
      exact plaqCubeCellField_cellRefl0 (charPlaq G C.rep) (charPlaq_conj G C.rep)
        (charPlaq_inv G C.rep) σ U)
    x

end

end Aperanton.MultiChannelLatticeChainForm4DProbe
