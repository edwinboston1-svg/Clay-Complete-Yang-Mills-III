/-
  Aperanton/RungOrbitUnboundedCold4D.lean

  (UNB) FROM THE RUNG WITH A COLD PREMISE, ALONG AN ORBIT THAT IS NOT BOUNDED.

  The Clay spec page, section 89 (staked alone, `ef794ebd82`, 2026-11-18 19:01 EST, before any
  line of this file).  Rows UR1 to UR5.

  THE GAP IT CLOSES (found by seat `iii-44`'s reading of the library).  The kernel types the
  rung with a cold premise, `InterfaceIRung3` of `MassGapChain`:
      `A β N ≤ 1/80 → A (step β) (13 N) ≤ A β N + ε β`,
  and proves that its rungs are cold (`rungs_cold`).  No file went from there to
  `UnboundedCold`.  This file does, by composition with the kernel's `ColdUnbounded`.

  WHAT IS PROVED.
    UR1  `coldUnbounded_of_rungs`, `unboundedCold_of_rungs`: with `InterfaceICrit`, a base and a
         term of the rung contract, an orbit that tends to `+∞` makes the rungs a cold schedule,
         and (UNB) holds.
    UR2  `unboundedCold_of_rungs_of_unbounded`: the same from an orbit that is not bounded above.
    UR3  `interfaceIBase_zero`: for a gauge carrier the base at the coupling `0` is free.
    UR4  `carrier_unboundedCold_of_rung3_from_zero`: a term of the rung contract at the base `0`
         whose orbit is not bounded above gives (UNB).  One contract, a cold premise, no band,
         no base to supply.
    UR5  `rungβ_of_fixed`, `rungβ_equalCoupling`, `equalCoupling_orbit_bounded`: the kernel's own
         term of the contract (the identity step) has a constant orbit, so it does not meet the
         clause of UR4.  The clause on the orbit carries the whole open statement.

    UR6  (the page's section 90, staked alone, `7b172e3084`)  `unboundedCold_of_dyadic_tendsto`,
         `unboundedCold_of_linear_slopes`, `sublevel_nonempty`: for a simple group, a slope of
         the DEFECT of the side `2^k M` at most `c (k + 1)` on the sublevel gives (UNB), through
         the kernel's `Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes`; and the sublevel of
         every side is not empty.  A second contract beside UR4; no slope is bounded here.

  WHAT IS REFUSED.  A reduction: no rung is proved at any coupling.  It is not the converse:
  (UNB) alone gives no term of the contract, which fixes the pace (thirteen in the side for one
  step).  The four-dimensional continuum gap is not proved.  No proof holes, no added
  postulates, no kernel-bypass evaluators.
-/
import Aperanton.UnboundedColdRetype4D
import Aperanton.SwapDefectSublevelSlopeAll4D

set_option linter.style.header false
set_option linter.style.setOption false

open Filter Topology

namespace Aperanton.RungOrbitUnboundedCold4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SwapDefectEnlargement Aperanton.UnboundedCold Aperanton.UnboundedColdRetype

noncomputable section

/-! ## UR1, UR2. A defect with the doubling law -/

section Abstract

variable {A : ℝ → ℕ → ℝ} {β_UV : ℝ}

/-- **UR1.** Cold rungs along an orbit that tends to infinity are a cold schedule whose
couplings tend to infinity. -/
def coldUnbounded_of_rungs (IC : InterfaceICrit A) (IB : InterfaceIBase A β_UV)
    (R3 : InterfaceIRung3 A β_UV) (horbit : Tendsto (rungβ R3) atTop atTop) :
    ColdUnbounded A where
  M := 2 * IB.L_ss
  hM := Nat.mul_pos (by norm_num) IB.hL_ss
  β_cold := rungβ R3
  hβ_tendsto := horbit
  hcold := fun m ↦ (rungs_cold IC IB R3 m).2

/-- **UR1, (UNB).** -/
theorem unboundedCold_of_rungs (IC : InterfaceICrit A) (IB : InterfaceIBase A β_UV)
    (R3 : InterfaceIRung3 A β_UV) (horbit : Tendsto (rungβ R3) atTop atTop) :
    UnboundedCold A :=
  unboundedCold_of_coldUnbounded (coldUnbounded_of_rungs IC IB R3 horbit)

/-- **UR2.** An orbit that is not bounded above is enough: no limit is asked. -/
theorem unboundedCold_of_rungs_of_unbounded (IC : InterfaceICrit A) (IB : InterfaceIBase A β_UV)
    (R3 : InterfaceIRung3 A β_UV) (horbit : ∀ B : ℝ, ∃ m : ℕ, B ≤ rungβ R3 m) :
    UnboundedCold A := by
  intro B
  obtain ⟨m, hm⟩ := horbit B
  exact ⟨rungβ R3 m, hm, rungN (2 * IB.L_ss) m,
    rungN_pos (Nat.mul_pos (by norm_num) IB.hL_ss) m, (rungs_cold IC IB R3 m).2⟩

/-- **UR5, the general form.** A step that fixes the base has the constant orbit. -/
theorem rungβ_of_fixed (R3 : InterfaceIRung3 A β_UV) (hfix : R3.step β_UV = β_UV) (m : ℕ) :
    rungβ R3 m = β_UV := by
  induction m with
  | zero => rfl
  | succ k ih => rw [rungβ_succ, ih, hfix]

end Abstract

/-! ## UR3, UR4, UR5. A gauge carrier -/

section Carrier

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **UR3.** The base at the coupling `0` is free: the defect vanishes there. -/
def interfaceIBase_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    InterfaceIBase (swapDefect4D G C.wilsonPlaq) 0 where
  L_ss := 1
  hL_ss := Nat.one_pos
  hcold := by
    rw [swapDefect4D_beta_zero]
    norm_num

/-- **UR4, ONE CONTRACT FOR (UNB).** A term of the rung contract at the base `0` whose orbit
from `0` is not bounded above gives (UNB). -/
theorem carrier_unboundedCold_of_rung3_from_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (R3 : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) 0)
    (horbit : ∀ B : ℝ, ∃ m : ℕ, B ≤ rungβ R3 m) :
    UnboundedCold (swapDefect4D G C.wilsonPlaq) :=
  unboundedCold_of_rungs_of_unbounded C.interfaceICrit_swapDefect4D (interfaceIBase_zero G C)
    R3 horbit

/-- **UR5.** The kernel's own term of the contract, the identity step, has the constant
orbit. -/
theorem rungβ_equalCoupling {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β_UV : ℝ) (m : ℕ) :
    rungβ (carrier_interfaceIRung3_equalCoupling C β_UV) m = β_UV :=
  rungβ_of_fixed (carrier_interfaceIRung3_equalCoupling C β_UV) rfl m

/-- **UR5, THE OTHER SIDE.** That term does not meet the clause of UR4: its orbit from `0`
is bounded. -/
theorem equalCoupling_orbit_bounded {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    ¬ ∀ B : ℝ, ∃ m : ℕ, B ≤ rungβ (carrier_interfaceIRung3_equalCoupling C 0) m := by
  intro h
  obtain ⟨m, hm⟩ := h 1
  rw [rungβ_equalCoupling G C 0 m] at hm
  exact (by norm_num : ¬ ((1 : ℝ) ≤ 0)) hm

end Carrier

/-! ## UR6. A simple group: (UNB) from a slope of the defect that grows like the logarithm of
the side -/

section Simple

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (L : IsCompactConnectedSimpleLieGroup G)

/-- **UR6a.** If the last cold couplings of the doublings of one base side tend to `+∞`,
there are cold boxes at couplings as large as asked.  (The three lines are seat `iii-6f`'s.) -/
theorem unboundedCold_of_dyadic_tendsto {M : ℕ} (hM : 0 < M)
    (ht : Tendsto (fun k : ℕ ↦ lastColdOf G L (2 ^ k * M)) atTop atTop) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  intro B
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp ht B).exists
  exact ⟨lastColdOf G L (2 ^ k * M), hk, 2 ^ k * M, Nat.mul_pos (pow_pos two_pos k) hM,
    lastColdOf_mem G L (Nat.mul_pos (pow_pos two_pos k) hM)⟩

/-- **UR6b, THE SECOND CONTRACT FOR (UNB).** On the sublevel of every doubling (at or above its
last cold coupling, with the defect at most `1/75`), a slope of the DEFECT of the periodic box
at most `c (k + 1)` gives (UNB).  The step to the limit is the kernel's
`Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes`: the harmonic series. -/
theorem unboundedCold_of_linear_slopes {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      Aperanton.Klitys.defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤ c * ((k : ℝ) + 1)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) :=
  unboundedCold_of_dyadic_tendsto G L hM
    (Aperanton.Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes G L hM hc hslope)

/-- **UR6c, THE CONTRACT ASKS SOMETHING AT EVERY SIDE.** The last cold coupling of a side is
in the sublevel of that side: the defect there is `1/80`. -/
theorem sublevel_nonempty {N : ℕ} (hN : 0 < N) :
    lastColdOf G L N ≤ lastColdOf G L N ∧
      swapDefect4D G L.carrier.wilsonPlaq (lastColdOf G L N) N ≤ 1 / 75 := by
  refine ⟨le_refl _, ?_⟩
  rw [lastColdOf_bar G L hN]
  norm_num

end Simple

end

end Aperanton.RungOrbitUnboundedCold4D

#print axioms Aperanton.RungOrbitUnboundedCold4D.coldUnbounded_of_rungs
#print axioms Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_rungs
#print axioms Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_rungs_of_unbounded
#print axioms Aperanton.RungOrbitUnboundedCold4D.rungβ_of_fixed
#print axioms Aperanton.RungOrbitUnboundedCold4D.interfaceIBase_zero
#print axioms Aperanton.RungOrbitUnboundedCold4D.carrier_unboundedCold_of_rung3_from_zero
#print axioms Aperanton.RungOrbitUnboundedCold4D.rungβ_equalCoupling
#print axioms Aperanton.RungOrbitUnboundedCold4D.equalCoupling_orbit_bounded
#print axioms Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_dyadic_tendsto
#print axioms Aperanton.RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes
#print axioms Aperanton.RungOrbitUnboundedCold4D.sublevel_nonempty
