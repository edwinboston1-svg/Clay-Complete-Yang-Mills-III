/-
  CubeFieldHalfSupportProbe.lean -- known answers K70 for the module CubeFieldHalfSupport4D (the
  Clay spec page's section 107, staked `2da8a2c36b`; there K-HS).

    K70a  seat `iii-44`'s RS4 (`SiteReflectionSchwarz4D.not_isNegHalfLink_of_time`), at its own
          statement, by HS1: a second road to a theorem of record.
    K70b  seat `iii-44`'s RS5 (`plaqCubeCellField_posHalf`), at its own statement, by HS2.
    K70c  the half of the reflection through a layer: on a box of time extent `2 (m + 1)` the
          cube field of a cell of time `0 ≤ k < m` reads no link of the negative half at the
          depth `m`.
  Expected: accepted; the `#print axioms` lines within [propext, Classical.choice, Quot.sound].
-/
import Aperanton.CubeFieldHalfSupport4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.CubeFieldHalfSupport4D

namespace Aperanton.Probes.CubeFieldHalfSupport

/-- K70a. -/
theorem k70a {N : Fin 4 → ℕ} {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {e : Link4D N} {m : ℤ}
    (hm0 : 0 ≤ m) (hmn : m ≤ n) (hm : e.1 0 = ((m : ℤ) : ZMod (N 0)))
    (htl : e.2 = 0 → m < n) : ¬ isNegHalfLink n e :=
  not_isNegHalfLink_of_time_lt (by omega) hm0 hmn hm htl

/-- K70b. -/
theorem k70b {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} {n : ℕ} (hN0 : N 0 = 2 * n)
    (hn : 0 < n) {x : Site4D N} {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < n)
    (hx : x 0 = ((k : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V :=
  plaqCubeCellField_notNegHalf s (by omega) hk0 hkn hx U V hUV

/-- K70c. -/
theorem k70c {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} {m : ℕ}
    (hN0 : N 0 = 2 * (m + 1)) {x : Site4D N} {k : ℤ} (hk0 : 0 ≤ k) (hkm : k < m)
    (hx : x 0 = ((k : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink m e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V :=
  plaqCubeCellField_notNegHalf s (by omega) hk0 hkm hx U V hUV

end Aperanton.Probes.CubeFieldHalfSupport

#print axioms Aperanton.Probes.CubeFieldHalfSupport.k70a
#print axioms Aperanton.Probes.CubeFieldHalfSupport.k70b
#print axioms Aperanton.Probes.CubeFieldHalfSupport.k70c
