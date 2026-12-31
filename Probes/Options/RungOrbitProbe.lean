/-
  RungOrbitProbe.lean -- known answer K64 for (UNB) from the rung with a cold premise (module
  RungOrbitUnboundedCold4D; the Clay spec page's section 89, staked `ef794ebd82`).

    K64 (a) the zero defect with the step `β ↦ β + 1` from the base `0`: the law, a base and a
            term of the rung contract exist; the orbit is `m`; UR2 gives (UNB) for it, and UR1
            a cold schedule of base side `2`.  The theorem can fire.
        (b) SU(2) in its fundamental carrier: the kernel's own term of the contract (the
            identity step) at the base `0` has a bounded orbit (UR5).  The clause of UR4 is not
            met by it.
  Expected: accepted; every `#print axioms` line within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.RungOrbitUnboundedCold4D

open Filter Topology
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.UnboundedColdRetype
open Aperanton.RungOrbitUnboundedCold4D

namespace Aperanton.Probes.RungOrbit

/-- the zero defect -/
def zeroA : ℝ → ℕ → ℝ := fun _ _ ↦ 0

theorem zeroCrit : InterfaceICrit zeroA :=
  ⟨fun _ _ ↦ le_refl (0 : ℝ), fun _ _ _ ↦ by
    show (0 : ℝ) ≤ 68 * (0 : ℝ) ^ 2
    norm_num⟩

def zeroBase : InterfaceIBase zeroA 0 where
  L_ss := 1
  hL_ss := Nat.one_pos
  hcold := by
    show (0 : ℝ) ≤ 1 / 80
    norm_num

def zeroRung : InterfaceIRung3 zeroA 0 where
  step := fun β ↦ β + 1
  hstep_mem := fun β h ↦ by
    show (0 : ℝ) ≤ β + 1
    linarith
  hstep_mono := fun β β' _ h ↦ by
    show β + 1 ≤ β' + 1
    linarith
  ε := fun _ ↦ 0
  hR3 := fun _ _ _ _ ↦ by
    show (0 : ℝ) ≤ 0 + 0
    norm_num
  hε_sum := fun m ↦ by
    simp only [Finset.sum_const_zero]
    norm_num

/-- the orbit of the step `β ↦ β + 1` from `0` is `m` -/
theorem zeroRung_orbit (m : ℕ) : rungβ zeroRung m = (m : ℝ) := by
  induction m with
  | zero => exact Nat.cast_zero.symm
  | succ k ih =>
    rw [rungβ_succ, ih]
    exact (Nat.cast_succ k).symm

/-- K64 (a), by UR2. -/
theorem k64_zero_defect : UnboundedCold zeroA :=
  unboundedCold_of_rungs_of_unbounded zeroCrit zeroBase zeroRung fun B ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge B
    exact ⟨m, by rw [zeroRung_orbit]; exact hm⟩

/-- K64 (a), the orbit tends to infinity. -/
theorem k64_zero_tendsto : Tendsto (rungβ zeroRung) atTop atTop := by
  have h : rungβ zeroRung = fun m : ℕ ↦ (m : ℝ) := funext zeroRung_orbit
  rw [h]
  exact tendsto_natCast_atTop_atTop

/-- K64 (a), by UR1: the cold schedule has the base side `2`. -/
theorem k64_zero_schedule :
    (coldUnbounded_of_rungs zeroCrit zeroBase zeroRung k64_zero_tendsto).M = 2 := rfl

/-- K64 (b). -/
theorem k64_su2 :
    ¬ ∀ B : ℝ, ∃ m : ℕ,
      B ≤ rungβ (carrier_interfaceIRung3_equalCoupling su2GaugeCarrier 0) m :=
  equalCoupling_orbit_bounded SU2Group su2GaugeCarrier

end Aperanton.Probes.RungOrbit

#print axioms Aperanton.Probes.RungOrbit.k64_zero_defect
#print axioms Aperanton.Probes.RungOrbit.k64_zero_tendsto
#print axioms Aperanton.Probes.RungOrbit.k64_zero_schedule
#print axioms Aperanton.Probes.RungOrbit.k64_su2
