import Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

set_option autoImplicit false

open Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.FineFibreGaussianShift4D
open Aperanton.IntegratedSliceLiftLawUnderHaarAlongAnyConfigurationFlow4D
open Aperanton.IntegratedSliceSecondDifferenceSofteningAlongAnyLift4D

/- PROBE. Known answers of the second difference along a lift.
   (1) Two potentials that differ from the middle one by the constants `c₁`, `c₂`, the fine
       configuration held: the free energies differ by the same constants, so the second
       difference is `c₁ + c₂`, and the fibre mean on the right is `c₁ + c₂`: the bound is
       attained. The instance of the theorem is taken here.
   (2) The same with any move that preserves the Haar measure on both sides.
   (3) The stapled kernel at three equal coarse fields: the observable on the right is `0`. -/

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Φ : (Link4D N → G) → ℝ} (hΦ : Continuous Φ)
    (c₁ c₂ : ℝ) :
    haarFreeEnergy (fun U ↦ Φ U + c₁) + haarFreeEnergy (fun U ↦ Φ U + c₂) -
        2 * haarFreeEnergy Φ ≤
      haarFibreMean Φ (fun U ↦ (Φ (id U) + c₁) + (Φ (id U) + c₂) - 2 * Φ U) :=
  haarFreeEnergy_secondDifference_le_of_lift (Tp := id) (Tm := id) continuous_id continuous_id
    (MeasurePreserving.id _) (MeasurePreserving.id _) (hΦ.add continuous_const)
    (hΦ.add continuous_const) hΦ

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (g : Link4D N → G)
    {Φp Φm Φ : (Link4D N → G) → ℝ} (hΦp : Continuous Φp) (hΦm : Continuous Φm)
    (hΦ : Continuous Φ) :
    haarFreeEnergy Φp + haarFreeEnergy Φm - 2 * haarFreeEnergy Φ ≤
      haarFibreMean Φ
        (fun U ↦ Φp (configRightMul g U) + Φm (configRightMul g U) - 2 * Φ U) :=
  haarFreeEnergy_secondDifference_le_of_lift (continuous_configRightMul g)
    (continuous_configRightMul g) (measurePreserving_configRightMul_linkHaar4D g)
    (measurePreserving_configRightMul_linkHaar4D g) hΦp hΦm hΦ

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)] {s : G → ℝ}
    (hs : Continuous s) (a β : ℝ) (V : Link4D Nc → G) :
    -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) +
        -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) -
        2 * -Real.log (ymExpect4D G s β Nf
          (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) ≤
      softFibreMean G s β (fun U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)
        (fun U ↦ 2 * Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V) -
          Real.log (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V)) :=
  stapled_integratedSlice_secondDifference_le_kernel hs a β V V V
