import Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

open MeasureTheory Filter
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.CovariantSoftBlockStep4D
open Aperanton.CarrierSmallBallRate4D
open Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.LocalBlockRegionCondChartConvexityAndTrajPyramidBridge4D
open Aperanton.CoarsePlaquetteFromGoodCellsAndFixedDatumWeld4D

/- Two facts on the unit configuration, used by the probes: its plaquettes have the deficit 0,
   and its corner paths are at the deficit 0 from the unit. -/
theorem probe_plaqDeficit_one_eq {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p) = 0 := by
  have h : plaquetteHolonomy4D (fun _ : Link4D N ↦ (1 : G)) p = 1 := by
    unfold plaquetteHolonomy4D
    simp
  rw [h, charPlaq_one_dim R]
  exact sub_self _

theorem probe_wireDeficit_one {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) {Nf : Fin 4 → ℕ} (x : Site4D Nf) (μ : Fin 4) :
    (d : ℝ) - charPlaq G R
      ((longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1) ≤ 0 := by
  have h : (longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) x μ)⁻¹ * 1 = 1 := by
    unfold longTwoStep
    simp
  rw [h, charPlaq_one_dim R]
  exact (sub_self _).le

/- PROBE 1 (the claim of the control is false). At the unit fine field and the unit coarse
   field the hypotheses of `CPG2` hold with `δ_f = δ_w = 0`, the theorem returns the bound
   `64 · 0 + 24 · 0`, and the deficit of the coarse plaquette is exactly 0: it is not at most
   `64 · 0 + 24 · 0 - 1`. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (pc : Plaquette4D Nc) :
    (d : ℝ) - charPlaq G R (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) pc) ≤
      64 * 0 + 24 * 0 :=
  coarsePlaquette_deficit_le_of_cell R hNf (U := fun _ : Link4D Nf ↦ (1 : G)) pc
    (fun q _ ↦ (probe_plaqDeficit_one_eq R q).le)
    (probe_wireDeficit_one R _ _) (probe_wireDeficit_one R _ _)
    (probe_wireDeficit_one R _ _) (probe_wireDeficit_one R _ _)

example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc : Fin 4 → ℕ} (pc : Plaquette4D Nc) :
    ¬ ((d : ℝ) - charPlaq G R (plaquetteHolonomy4D (fun _ : Link4D Nc ↦ (1 : G)) pc) ≤
      64 * 0 + 24 * 0 - 1) := by
  rw [probe_plaqDeficit_one_eq R pc]
  norm_num

/- PROBE 2. The 2-by-2 corner loop of the unit fine field has the deficit at most `16 · 0`. -/
example {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (z : Site4D Nc) {μ ν : Fin 4} (hne : μ ≠ ν) :
    (d : ℝ) - charPlaq G R
      (longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) (dblSite4D (Nf := Nf) z) μ *
          longTwoStep (fun _ : Link4D Nf ↦ (1 : G))
            (dblSite4D (Nf := Nf) (shiftSite4D z μ)) ν *
          (longTwoStep (fun _ : Link4D Nf ↦ (1 : G))
            (dblSite4D (Nf := Nf) (shiftSite4D z ν)) μ)⁻¹ *
        (longTwoStep (fun _ : Link4D Nf ↦ (1 : G)) (dblSite4D (Nf := Nf) z) ν)⁻¹) ≤
      16 * 0 :=
  cornerLoop22_deficit_le R hNf (U := fun _ : Link4D Nf ↦ (1 : G)) (z := z)
    (fun q _ ↦ (probe_plaqDeficit_one_eq R q).le) hne

/- PROBE 3. A coarse plaquette of deficit above `64 δ_f + 24 δ_w` forces a bad cell among its
   own cell and its two forward neighbour cells, at every fine configuration. -/
example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (L : IsCompactConnectedSimpleLieGroup G)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {δ_f δ_w : ℝ}
    (V : Link4D Nc → G) (U : Link4D Nf → G) (pc : Plaquette4D Nc)
    (hbig : 64 * δ_f + 24 * δ_w <
      (L.repDim : ℝ) - charPlaq G L.carrier.rep (plaquetteHolonomy4D V pc)) :
    (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w pc.1 ∨
      (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.1) ∨
      (V, U) ∈ cellBadStepEvent L hNf δ_f δ_w (shiftSite4D pc.1 pc.2.1.2) :=
  exists_badCell_of_coarsePlaquette_deficit_gt L hNf V U pc hbig
