import Aperanton.MultiChannelMeshContraction4D

/-!
# Control 1 of the multi-channel mesh contraction: the boxes at the level 1/8

The statement of `mc_meshContraction_twoLoop` with the hypothesis on `swapDefect4D` at the
level `1/8` in the place of `1/80` at every level. The mesh contraction asks cold boxes.

The Clay-synthesis page, sections 9V and 9W.4. It must stop with exactly one error. 2026-11-29.
Written by the script s3/repair/c2/gen_probes_c2b.mjs.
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

namespace Aperanton.MultiChannelMeshContraction4DForged1

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {ι : Type*}

theorem forged_boxes_at_one_eighth {d : ℕ} (R : ContUnitaryRep G d) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (M₁ : ℕ) [NeZero M₁] (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    (hKm : ∀ m : ℕ, m ≤ K m) (β : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 ≤ β m)
    (hcold : ∀ m : ℕ, swapDefect4D G (charPlaq G R) (β m) (dyadicConfBase M₁ m) ≤ 1 / 8)
    (φ : ι → ∀ m : ℕ, Site4D (cube4 (twoLoopTorusSide M₁ K m)) →
      (Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m))),
      Continuous (φ α m σ))
    (hgauge : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (γ : Site4D (cube4 (twoLoopTorusSide M₁ K m)) → G)
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m σ (gaugeTransform4D γ U) = φ α m σ U)
    (θ : ι → ℝ) (hθ : ∀ α, θ α * θ α = 1)
    (hcell : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (cellRefl0 σ) U = θ α * φ α m σ (reflLinkConfig0 U))
    (hshift : ∀ (α : ι) (m : ℕ) (j : ℤ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      φ α m (shift0Site j σ) U = φ α m σ (shift0Conf j U))
    (r : ℕ → ℕ)
    (hr_zero : Tendsto (fun m : ℕ ↦ (r m : ℝ) * twoLoopSpacing ℓ M₁ m) atTop (𝓝 0))
    (hloc : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U V : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G),
      (∀ e : Link4D (cube4 (twoLoopTorusSide M₁ K m)),
        SiteNear4D (cube4 (twoLoopTorusSide M₁ K m)) (r m) σ e.1 → U e = V e) →
        φ α m σ U = φ α m σ V)
    (B : ι → ℕ → ℝ) (hB0 : ∀ (α : ι) (m : ℕ), 0 ≤ B α m)
    (hBsub : ∀ (α : ι) {c : ℝ}, 0 < c →
      ∀ᶠ m : ℕ in atTop, B α m ≤ Real.exp (c / twoLoopSpacing ℓ M₁ m))
    (hB : ∀ (α : ι) (m : ℕ) (σ : Site4D (cube4 (twoLoopTorusSide M₁ K m)))
      (U : Link4D (cube4 (twoLoopTorusSide M₁ K m)) → G), |φ α m σ U| ≤ B α m)
    (x : MCPChain ι →₀ ℝ) (n : ℕ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ m : ℕ in atTop,
      |mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (mcShiftLin ((n : ℝ) * (ℓ / (M₁ : ℝ))) x) -
          (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
            (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
            (Finsupp.single (mcVac ι) 1)) ^ 2| ≤
        max (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x x -
            (mcForm (latMixS (cube4 (twoLoopTorusSide M₁ K m)) (charPlaq G R) (β m)
              (twoLoopSpacing ℓ M₁ m) (fun α ↦ φ α m)) θ x
              (Finsupp.single (mcVac ι) 1)) ^ 2) 0 *
            Real.exp (-(Real.log (20 / 17) / ℓ) * ((n : ℝ) * (ℓ / (M₁ : ℝ)))) + e m :=
  mc_meshContraction_twoLoop R hℓ M₁ K hK_top hKm β hβ hcold φ hcont hgauge θ hθ hcell hshift
    r hr_zero hloc B hB0 hBsub hB x n

end

end Aperanton.MultiChannelMeshContraction4DForged1
