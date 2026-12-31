/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-! # Negative Control `Forged4` for `Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D` -/

set_option autoImplicit false

namespace Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged4

open MeasureTheory Topology
open Aperanton Aperanton.ClayYangMillsDefs
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.LieExpHaarJacobian4D
open Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4D

/-- `Forged4`: Weakens `(hg_pos : 0 < g_ym)` to `(hg_bad : 0 ≤ g_ym)` in
    `simpleLie_izComm_groundState_floor` (free Laplacian `g_ym = 0` has zero gap). -/
theorem forged_izComm_zero_coupling
    (G : Type*) [inst1 : Group G] [inst2 : TopologicalSpace G] [inst3 : IsTopologicalGroup G]
    [inst4 : CompactSpace G] [inst5 : T2Space G] [inst6 : SecondCountableTopology G]
    [inst7 : MeasurableSpace G] [inst8 : BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {g_ym R : ℝ} (hg_bad : 0 ≤ g_ym) (hR : 0 < R)
    (ψ : (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) ×
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) → ℝ)
    (dψX dψY : Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) →
      (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) ×
        (Fin (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L)) → ℝ) → ℝ)
    (hψ_cont : Continuous ψ)
    (hdX_cont : ∀ i, Continuous (dψX i))
    (hdY_cont : ∀ i, Continuous (dψY i))
    (hsupp : ∀ p, (∃ k, R ≤ |p.1 k| ∨ R ≤ |p.2 k|) → ψ p = 0)
    (hderivX : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (Function.update X i s, Y))
        (dψX i (Function.update X i t, Y)) t)
    (hderivY : ∀ i X Y t,
      HasDerivAt (fun s ↦ ψ (X, Function.update Y i s))
        (dψY i (X, Function.update Y i t)) t) :
    0 < izCommFloor (lieDimSubgroup (carrierRange L) (isClosed_carrierRange L))
      (killingRatio L) g_ym :=
  (@simpleLie_izComm_groundState_floor G inst1 inst2 inst3 inst4 inst5 inst6 inst7 inst8
    L g_ym R hg_bad hR ψ dψX dψY hψ_cont hdX_cont hdY_cont hsupp hderivX hderivY).1

end Aperanton.KnabeHeatBathBlockAndInnerZoneCrossover4DForged4
