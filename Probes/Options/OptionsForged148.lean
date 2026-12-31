/-
  OptionsForged148.lean -- forgery G148 (the Clay spec page's section 107, there G-HS).
  HS2 (`plaqCubeCellField_notNegHalf`) at a cell of time `q`: `k ≤ q` handed where `k < q` is
  asked.  The cube of a cell of time `q` reads the links with a time side based at the time
  `q`, which are in the negative half at depth `q`: the statement is false there.
  Expected: not compiled; the first error an application type mismatch at the argument `hkq`.
-/
import Aperanton.CubeFieldHalfSupport4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.ContinuumO4Restoration4D Aperanton.CubeFieldHalfSupport4D

theorem g148 {G : Type*} [Group G] (s : G → ℝ) {N : Fin 4 → ℕ} {q : ℕ} (hq : q < N 0)
    {x : Site4D N} {k : ℤ} (hk0 : 0 ≤ k) (hkq : k ≤ q)
    (hx : x 0 = ((k : ℤ) : ZMod (N 0))) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink q e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V :=
  plaqCubeCellField_notNegHalf s hq hk0 hkq hx U V hUV
