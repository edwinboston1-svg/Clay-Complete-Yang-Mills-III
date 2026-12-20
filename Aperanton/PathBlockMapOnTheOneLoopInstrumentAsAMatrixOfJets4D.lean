/-
  Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
  The path block map on the one-loop instrument as a matrix of jets: the reading, in the letters
  of root 1247's instrument, of the block map of the Wilson block step (root 458's
  `pathBlockConf`: the coarse link reads the product of the two fine links that leave the
  doubled site), on the direct sum of the eight momentum triples that one block step joins; its
  adjoint taken jet by jet; and the telescope of its block step: at every even side `2M ≥ 4` and
  every sharpness `a > 0`, the sum of the instrument's second-order coefficients at the eight
  triples is the rung's number of the path block map plus the coefficient of the operator its
  coarse fluctuations are left with, for the vector operator and for the ghost operator.
-/
import Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

set_option linter.style.header false

/-!
# The path block map on the one-loop instrument as a matrix of jets

## What it binds
Root 1247's instrument: its index `Idx N = Fin 4 × Fin N` (direction, site of the direction 1;
the directions 0, 1, 2, 3 of the index are the directions 1, 2, 3, 4 of the box), its complex
phases `complexPhases N` with `e m = exp(iπ m/N)`, the doubled cosine `cos2` of the background,
and `jexp D ph minus c`, the jet in `η = ε/8` of `ph · exp(∓ i ε c / 2)`, with which the
instrument's own stencils `stF2` and `stG` write the covariant step of the charged field along
the direction 2. Root 1513's telescope on the direct sum of a family of momentum triples.

## The hypothesis field it supplies
The field `hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ` of root 1513's
`sum_logDetJet2_vecOp_eq_telescope` and `sum_logDetJet2_ghOp_eq_telescope` (and of roots 1509
to 1511), for the map of the Wilson block step, by `PJ1`.

## What it defines and proves
* `PJ1` (`jetAdjoint`, `map_c0_jetAdjoint`). The adjoint of a matrix of jets taken jet by jet,
  the transpose of the conjugated entries; at zero amplitude it is the conjugate transpose.
* `PJ2` (`aliasTriple`, `pathP`, `pathPgh`). THE READING OF THE PATH BLOCK MAP. On the side
  `N = 2M`, a block step in the directions 2, 3, 4 joins the eight triples
  `(n2 + M b₂, n3 + M b₃, n4 + M b₄)`, `b ∈ {0, 1}³`, whose phases are `(± E2, ± E3, ± E4)`
  (`aliasTriple`). On the coarse link of the direction `μ` at the coarse site `X` of the
  direction 1, `pathP` reads the vector fluctuation of the direction `μ`: for the direction 1,
  the fine sites `2X` and `2X + 1` with the coefficient `1`; for the direction 2, the fine site
  `2X` with the coefficient `1 + jexp D E2 true (cos2 D (2X))` on the charged field and
  `1 + E2` on the neutral one (the second fine link is reached through the first, which
  carries the background); for the directions 3 and 4, the fine site `2X` with the coefficients
  `1 + E3` and `1 + E4`. `pathPgh` reads the ghost at the fine site `2X`.
* `PJ3` (`sum_logDetJet2_vecOp_pathBlock`, `sum_logDetJet2_ghOp_pathBlock`,
  `posRe_coarse_vecOp_pathBlock`). THE TELESCOPE OF THE BLOCK STEP OF THE PATH BLOCK MAP. At
  every `M ≥ 2`, both values of the two switches, every triple and every `a > 0`, with `P` the
  reading above, `Pd` its adjoint and `H` the block-diagonal matrix of the operators at the
  eight triples:
  `Σ_{k < 8} logDetJet2 (operator at the triple k)
    = logDetJet2 (H + a Pd P) + logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd)`,
  and the operator the coarse fluctuations are left with has a form of positive real part at
  zero amplitude.

## From which hypotheses
`PJ1`: none. `PJ3`: `M ≥ 2` (the side `2M ≥ 4`), `a > 0`.

## How it meets the other roots
Root 1512 holds the floor of the rung of this reading at the identity on the flat form,
uniform in the box. Root 1513 holds the telescope for every map on the direct sum; this module
writes the map of the Wilson block step and its adjoint, so that the telescope stands on it
with no hypothesis on the map. The top operator of a tower of such steps is read through root
1509's `inv_tower_eq_propagator`.

## The domain of the theorems
Every `M ≥ 2`, every momentum triple, both values of the two switches of the vector operator.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D

namespace Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-! ### The adjoint of a matrix of jets -/

/-- `PJ1` (`jetAdjoint`). The adjoint of a matrix of jets, taken jet by jet: the transpose of
the entries with every coefficient conjugated. -/
def jetAdjoint {m n : Type*} (P : Matrix m n (Jet2 ℂ)) : Matrix n m (Jet2 ℂ) :=
  (P.map (Jet2.map (starRingEnd ℂ)))ᵀ

/-- `PJ1` (`map_c0_jetAdjoint`). At zero amplitude the adjoint is the conjugate transpose. -/
theorem map_c0_jetAdjoint {m n : Type*} (P : Matrix m n (Jet2 ℂ)) :
    (jetAdjoint P).map Jet2.c0 = (P.map Jet2.c0)ᴴ := by
  ext i j
  rfl

/-! ### The reading of the path block map -/

/-- `PJ2` (`aliasTriple`). The eight momentum triples that one block step joins on the side
`2M`: `(n2 + M b₂, n3 + M b₃, n4 + M b₄)` with the bits `b₂, b₃, b₄` of `k < 8`. -/
def aliasTriple (M n2 n3 n4 : ℕ) (k : Fin 8) : ℕ × ℕ × ℕ :=
  (n2 + M * (k.val % 2), n3 + M * (k.val / 2 % 2), n4 + M * (k.val / 4))

/-- `PJ2` (`pathP`). The reading of the path block map on the vector fluctuations of the
instrument at the eight joined triples: the coarse index is (direction, coarse site of the
direction 1), the fine index ((direction, site of the direction 1), joined triple). -/
noncomputable def pathP (M : ℕ) (charged : Bool) (n2 n3 n4 : ℕ) :
    Matrix (Fin 4 × Fin M) (Idx (2 * M) × Fin 8) (Jet2 ℂ) :=
  Matrix.of fun i j ↦
    if i.1 = j.1.1 then
      (if j.1.1 = 0 then
        (if j.1.2.val = 2 * i.2.val ∨ j.1.2.val = 2 * i.2.val + 1 then 1 else 0)
      else if j.1.2.val = 2 * i.2.val then
        (if j.1.1 = 1 then
          1 + jexp (complexPhases (2 * M))
            ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 j.2).1 + 1)) true
            (if charged then cos2 (complexPhases (2 * M)) (2 * i.2.val) else 0)
        else if j.1.1 = 2 then
          1 + Jet2.C ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 j.2).2.1 + 1))
        else
          1 + Jet2.C ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 j.2).2.2 + 1)))
      else 0)
    else 0

/-- `PJ2` (`pathPgh`). The reading of the ghost at the fine site `2X`, on the eight joined
triples. -/
def pathPgh (M : ℕ) : Matrix (Fin 1 × Fin M) ((Fin 1 × Fin (2 * M)) × Fin 8) (Jet2 ℂ) :=
  Matrix.of fun i j ↦ if j.1.2.val = 2 * i.2.val then 1 else 0

/-! ### The telescope of the block step of the path block map -/

/-- `PJ3` (`sum_logDetJet2_vecOp_pathBlock`). THE TELESCOPE OF THE BLOCK STEP OF THE PATH BLOCK
MAP ON THE VECTOR OPERATOR: the sum of the second-order coefficients at the eight joined
triples is the rung's number plus the coefficient of the coarse operator. -/
theorem sum_logDetJet2_vecOp_pathBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∑ k : Fin 8, logDetJet2 (vecOp (complexPhases (2 * M)) (2 * M) c s
        (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
        (aliasTriple M n2 n3 n4 k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
              (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
          + constHom ((a : ℝ) : ℂ)
            • (jetAdjoint (pathP M c n2 n3 n4) * pathP M c n2 n3 n4))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (pathP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                    vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                      (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
                  + constHom ((a : ℝ) : ℂ)
                    • (jetAdjoint (pathP M c n2 n3 n4) * pathP M c n2 n3 n4))⁻¹
                * jetAdjoint (pathP M c n2 n3 n4))) :=
  sum_logDetJet2_vecOp_eq_telescope (2 * M) (by omega) c s (aliasTriple M n2 n3 n4)
    (pathP M c n2 n3 n4) (jetAdjoint (pathP M c n2 n3 n4)) ha (map_c0_jetAdjoint _)

/-- `PJ3` (`sum_logDetJet2_ghOp_pathBlock`). The same on the ghost operator. -/
theorem sum_logDetJet2_ghOp_pathBlock (M : ℕ) (hM : 2 ≤ M) (n2 n3 n4 : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∑ k : Fin 8, logDetJet2 (ghOp (complexPhases (2 * M)) (2 * M)
        (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
        (aliasTriple M n2 n3 n4 k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            ghOp (complexPhases (2 * M)) (2 * M) (aliasTriple M n2 n3 n4 k).1
              (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
          + constHom ((a : ℝ) : ℂ) • (jetAdjoint (pathPgh M) * pathPgh M))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 1 × Fin M) (Fin 1 × Fin M) (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (pathPgh M * ((Matrix.blockDiagonal fun k ↦
                    ghOp (complexPhases (2 * M)) (2 * M) (aliasTriple M n2 n3 n4 k).1
                      (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
                  + constHom ((a : ℝ) : ℂ) • (jetAdjoint (pathPgh M) * pathPgh M))⁻¹
                * jetAdjoint (pathPgh M))) :=
  sum_logDetJet2_ghOp_eq_telescope (2 * M) (by omega) (aliasTriple M n2 n3 n4)
    (pathPgh M) (jetAdjoint (pathPgh M)) ha (map_c0_jetAdjoint _)

/-- `PJ3` (`posRe_coarse_vecOp_pathBlock`). After the block step of the path block map on the
vector operator the coarse fluctuations are left with an operator of positive real form at
zero amplitude. -/
theorem posRe_coarse_vecOp_pathBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (pathP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                  (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
              + constHom ((a : ℝ) : ℂ)
                • (jetAdjoint (pathP M c n2 n3 n4) * pathP M c n2 n3 n4))⁻¹
            * jetAdjoint (pathP M c n2 n3 n4))).map Jet2.c0) :=
  posRe_coarse_of_posRe _ (pathP M c n2 n3 n4) (jetAdjoint (pathP M c n2 n3 n4)) ha
    (map_c0_jetAdjoint _)
    (posRe_blockDiagonal_vecOp_c0 (2 * M) (by omega) c s (aliasTriple M n2 n3 n4))

end Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
