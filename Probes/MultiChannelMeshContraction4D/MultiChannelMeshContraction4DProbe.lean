import Aperanton.MultiChannelMeshContraction4D

/-!
# Probe of the multi-channel mesh contraction (the Clay-synthesis page, 9V and 9W.4, module 3)

G1: the growth premise at constant bounds on the two-loop spacing, for doublings `k m ≥ m`.

G2: THE HYPOTHESES OF THE MESH CONTRACTION ON THE TWO-LOOP SCHEDULE ARE MET TOGETHER BY A FIELD
OF THE LIBRARY. The cube field of a carrier, as a family over one channel with the sign `+1`,
at every level: continuous, gauge invariant, covariant under the cell reflection and the time
shift, local at the radius `1`, bounded by `1`. So under one cold box at every level and
`m ≤ K m` its lattice family has the mesh contraction at the mesh `ℓ/M₁` and the rate
`log(20/17)/ℓ`, with the positive part of its own variance as the constant.

Neither row proves a cold box: the cold boxes are a hypothesis of G2. 2026-11-29.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CubeFieldWindow4D (plaqCubeCellField_shift0)
open Aperanton.MultiChannelOSReconstruction4D Aperanton.MultiChannelLatticeChainForm4D
open Aperanton.MultiChannelChainWindow4D Aperanton.MultiChannelMeshContraction4D

namespace Aperanton.MultiChannelMeshContraction4DProbe

noncomputable section

/-- G1. The growth at constant bounds. -/
theorem g1_const_bounds {ι : Type*} {ℓ : ℝ} (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (k : ℕ → ℕ)
    (hk : ∀ m : ℕ, m ≤ k m) (x : MCPChain ι →₀ ℝ) :
    Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) * mcWinConst (fun _ : ι ↦ (1 : ℝ)) x ^ 2)
      atTop (𝓝 0) :=
  growth_of_subExp_twoLoop hℓ M₁ k hk (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun _ _ hc ↦ Filter.Eventually.of_forall fun m ↦ Real.one_le_exp
      (div_nonneg hc.le ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).le)) x

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The cube field of a carrier as a family over one channel, on any torus. -/
abbrev cubeFam {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {N : Fin 4 → ℕ} :
    Unit → Site4D N → (Link4D N → G) → ℝ :=
  fun _ ↦ plaqCubeCellField (charPlaq G C.rep)

/-- G2. The mesh contraction on the two-loop schedule at the cube field of a carrier. -/
theorem g2_cubeField_twoLoop {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hKm : ∀ m : ℕ, m ≤ K m) (β : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 ≤ β m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G (charPlaq G C.rep) (β m) (dyadicConfBase M₁ m) ≤ 1 / 80)
    (x : MCPChain Unit →₀ ℝ) (n : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
      |mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G C.rep) (β m)
            (twoLoopSpacing ℓ M₁ m) (cubeFam C)) (fun _ ↦ 1) x
            (mcShiftLin ((n : ℝ) * (ℓ / (M₁ : ℝ))) x) -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G C.rep) (β m)
            (twoLoopSpacing ℓ M₁ m) (cubeFam C)) (fun _ ↦ 1) x
            (Finsupp.single (mcVac Unit) 1)) ^ 2| ≤
        max (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G C.rep) (β m)
              (twoLoopSpacing ℓ M₁ m) (cubeFam C)) (fun _ ↦ 1) x x -
            (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G C.rep) (β m)
              (twoLoopSpacing ℓ M₁ m) (cubeFam C)) (fun _ ↦ 1) x
              (Finsupp.single (mcVac Unit) 1)) ^ 2) 0 *
            Real.exp (-(Real.log (20 / 17) / ℓ) * ((n : ℝ) * (ℓ / (M₁ : ℝ)))) + e m :=
  mc_meshContraction_twoLoop C.rep hℓ M₁ K hK_top hKm β hβ hcold
    (fun _ _ ↦ plaqCubeCellField (charPlaq G C.rep))
    (fun _ _ σ ↦ continuous_plaqCubeCellField (continuous_charPlaq G C.rep) σ)
    (fun _ _ σ γ U ↦ by
      unfold plaqCubeCellField
      simp only [plaquetteHolonomy4D_gaugeTransform, charPlaq_conj])
    (fun _ ↦ 1) (fun _ ↦ one_mul 1)
    (fun _ _ σ U ↦ by
      rw [one_mul]
      exact plaqCubeCellField_cellRefl0 (charPlaq G C.rep) (charPlaq_conj G C.rep)
        (charPlaq_inv G C.rep) σ U)
    (fun _ _ j σ U ↦ plaqCubeCellField_shift0 (charPlaq G C.rep) j σ U)
    (fun _ ↦ 1)
    (by
      have h := (twoLoopSpacing_properties hℓ (NeZero.pos M₁)).2.2.2
      simpa using h)
    (fun _ _ σ U V h ↦ plaqCubeCellField_local (charPlaq G C.rep) σ U V h)
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun _ _ hc ↦ Filter.Eventually.of_forall fun m ↦ Real.one_le_exp
      (div_nonneg hc.le ((twoLoopSpacing_properties hℓ (NeZero.pos M₁)).1 m).le))
    (fun _ _ σ U ↦ abs_plaqCubeCellField_le (charPlaq G C.rep) (abs_wilsonPlaq_le C)
      (wilsonPlaq_one_pos C) σ U)
    x n

end

end Aperanton.MultiChannelMeshContraction4DProbe
