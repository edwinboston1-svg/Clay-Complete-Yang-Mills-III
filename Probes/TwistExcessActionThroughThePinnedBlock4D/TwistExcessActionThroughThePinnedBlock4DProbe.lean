import Aperanton.TwistExcessActionThroughThePinnedBlock4D

/-!
# Probe of the excess action of the twist through the pinned block (known answers)
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory Finset
open scoped BigOperators
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.MultiscaleIteratedStapledTowerAndChartSubGaussianComposition4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D
open Aperanton.PeriodicBoxVortexSpreadAndCoPlaneStackStep4D
open Aperanton.PeriodicExcessActionDoublingAndDegenerateHypChecks4D
open Aperanton.SwapDefectSlopeThroughThePinnedBlock4D
open Aperanton.TwistExcessActionThroughThePinnedBlock4D

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/- PROBE 1 (two constants): at every ladder and every tilt, the pinned block of the constant
   `c'` is `c'` and the tilted pinned block of the constant `c` is `c`; the theorem with the
   oscillations 0 gives the difference of the mean of `c'` and the tilted mean of `c` equal
   to the mismatch `c' - c` of the centres. -/
example {s : G → ℝ} (hs : Continuous s) (aSeq aSeq' : ℕ → ℝ) (β : ℝ) (Nc : Fin 4 → ℕ)
    [∀ μ, NeZero (Nc μ)] (r : ℕ) {ρ : (Link4D (scaleBox4D r Nc) → G) → ℝ}
    (hρ : Continuous ρ) (hρpos : ∀ U, 0 < ρ U) (c c' : ℝ) :
    ymExpect4D G s β (scaleBox4D r Nc) (fun _ ↦ c') -
        ymExpect4D G s β (scaleBox4D r Nc) (fun U ↦ ρ U * c) /
          ymExpect4D G s β (scaleBox4D r Nc) ρ = c' - c := by
  have hplain : ∀ V : Link4D Nc → G,
      |pinnedBlock s aSeq β Nc r (fun _ ↦ c') V - c'| ≤ 0 := fun V ↦ by
    have h : pinnedBlock s aSeq β Nc r (fun _ ↦ c') V = c' :=
      iterTrajExpect_const G hs aSeq β Nc r V c'
    rw [h, sub_self, abs_zero]
  have htw : ∀ V : Link4D Nc → G,
      |tiltedPinnedBlock s aSeq' β Nc r ρ (fun _ ↦ c) V - c| ≤ 0 := fun V ↦ by
    rw [tiltedPinnedBlock_const hs aSeq' β Nc r hρ hρpos c V, sub_self, abs_zero]
  have h := abs_mean_sub_tiltedMean_sub_le_of_pinnedBlock_osc hs aSeq aSeq' β Nc r hρ hρpos
    (f := fun _ ↦ c) (f' := fun _ ↦ c') continuous_const continuous_const hplain htw
  rw [add_zero] at h
  have h0 := abs_nonpos_iff.mp h
  linarith

/- PROBE 2 (the trivial twist): the excess action of the trivial twist is 0 (root 837). -/
example (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (β : ℝ) :
    periodicVortexExcessAction G s β N 1 = 0 :=
  (periodicTwistRatio_zero_and_trivialTwist G s N 1 β).2.2.2.2

/- PROBE 3 (the sharpness zero): the bound of the theorem at the ladder of sharpness 0, with
   the centres the two pinned blocks at one coarsest field and the oscillations 0, is an
   equality: the excess action is the mismatch of the centres. -/
example {s : G → ℝ} (hs : Continuous s) (β : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)]
    (r : ℕ) (z : Fin 4 → G) (V₀ : Link4D Nc → G) :
    |periodicVortexExcessAction G s β (scaleBox4D (r + 1) Nc) z -
        (pinnedBlock s (fun _ ↦ 0) β Nc (r + 1) (twPlaqSum s 1) V₀ -
          tiltedPinnedBlock s (fun _ ↦ 0) β Nc (r + 1) (twRatio s β (timeTwist 0 z))
            (twPlaqSum s (timeTwist 0 z)) V₀)| ≤ 0 := by
  rw [← periodicVortexExcessAction_eq_centres_mismatch_zero_sharpness hs β Nc r z V₀ V₀,
    sub_self, abs_zero]

/- PROBE 4 (the walk at the bound 0): if the excess action is 0 on an interval of couplings,
   the twist ratio is the same at its two ends. -/
example {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (z : Fin 4 → G)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    (h0 : ∀ b ∈ Set.Icc β₁ β₂, periodicVortexExcessAction G s b N z = 0) :
    periodicTwistRatio G s β₂ N z = periodicTwistRatio G s β₁ N z := by
  have h := periodicTwistRatio_mul_exp_le_and_le_mul_exp hs N z hβ (B := 0)
    (fun b hb ↦ by rw [h0 b hb, abs_zero])
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  exact le_antisymm h.2 h.1
