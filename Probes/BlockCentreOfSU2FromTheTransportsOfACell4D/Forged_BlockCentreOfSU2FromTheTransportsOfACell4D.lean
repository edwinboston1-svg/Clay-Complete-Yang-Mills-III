/-
  A forged claim against the module BlockCentreOfSU2FromTheTransportsOfACell4D.
  STAKED 2026-12-19 BEFORE THE RUN: the claim below says that the block centre is unchanged
  under a coarse gauge transformation lifted constantly to each cell, the conjugation of the
  kernel's statement dropped. The compile is to end with LEAN_RC=1 and one error, a type
  mismatch at the term of the claim.
-/
import Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

set_option linter.style.header false

set_option autoImplicit false

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

theorem forged_blockCentre_blockLift {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (k : Site4D Nc → SU2Group)
    (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    blockCentre (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) y = blockCentre U y :=
  blockCentre_blockLift hNf k U y
