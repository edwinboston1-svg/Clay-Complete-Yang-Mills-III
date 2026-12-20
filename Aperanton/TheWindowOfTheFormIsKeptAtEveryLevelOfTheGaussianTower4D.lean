/-
  Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D
  The window of the form is kept at every level of the Gaussian tower of block steps: over the
  complex numbers, with the map back the conjugate transpose of the map at zero amplitude,
  sharpnesses `a_j > 0`, maps with `‖P_j v‖² ≤ p_j ‖v‖²` at zero amplitude, and a floor `m > 0`
  of the bottom operator with `m ≤ a_j (1 − p_j)` at every step, every operator of the tower has
  the floor `m`, every operator above the bottom has the ceiling of its step's sharpness, and
  every rung has the floor `m`: the two bounds of one level are the two bounds of the next.
-/
import Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

set_option linter.style.header false

/-!
# The window of the form is kept at every level of the Gaussian tower

## What it binds
Root 1509's tower of block steps over the complex numbers (`posRe_tower`), its forms `reForm`,
`nsq`, `PosRe`, `rungOp`, `coarseOp`, its floor and ceiling of one step (`reForm_coarseOp_ge`,
`reForm_coarseOp_le`) and its values at zero amplitude (`map_c0_rung`, `map_c0_coarse`).

## The hypothesis fields it supplies
The field `hH : ∀ v, c * nsq v ≤ reForm H v` (the floor of the fine operator) of root 1509's
`reForm_coarseOp_ge`, at every level of a tower, from the floor of the bottom operator; and
with it the field `h0` of root 1509's `posRe_tower` at every level taken as a new bottom.

## What it proves
* `WK1` (`posRe_of_floor`, `le_floor_step`). A matrix with a positive floor has a form of
  positive real part; and for `0 < m`, `0 < a`, `0 < p` with `m ≤ a (1 − p)`:
  `m ≤ a m / (m + a p)`, the floor of one step at the floor `m` is at least `m`.
* `WK2` (`floor_coarseOp_of_floor`). ONE STEP KEEPS THE FLOOR. For complex matrices with
  `m ‖v‖² ≤ Re (v† H v)` and `‖P v‖² ≤ p ‖v‖²` at every `v`, `0 < m ≤ a (1 − p)`, `0 < p`:
  `m ‖w‖² ≤ Re (w† S w)` for `S = a · 1 − a² P (H + a P† P)⁻¹ P†`.
* `WK3` (`floor_tower`, `ceiling_tower`, `floor_rung_tower`, `window_tower`). THE WINDOW AT
  EVERY LEVEL. In a tower with `Pd_j = P_j†` at zero amplitude, `a_j > 0`,
  `‖P_j v‖² ≤ p_j ‖v‖²` at zero amplitude, `p_j > 0`, and `0 < m ≤ a_j (1 − p_j)` at every
  step, with `m ‖v‖² ≤ Re (v† H_0 v)` at zero amplitude: at every level `j`,
  `m ‖v‖² ≤ Re (v† H_j v)` and `m ‖v‖² ≤ Re (v† (H_j + a_j P_j† P_j) v)`, and at every level
  above the bottom `Re (w† H_{j+1} w) ≤ a_j ‖w‖²`.

## From which hypotheses
The conditions stated at each item. The condition `m ≤ a_j (1 − p_j)` with `m > 0` and `a_j > 0`
holds only for maps with `p_j < 1`: a map that averages with the weight of a contraction.

## How it meets the other roots
Root 1509 holds the floor `a c / (c + a p)` of one step from the floor `c` of the fine
operator; the map `c ↦ a c / (c + a p)` sends `c ≤ a (1 − p)` to a number at least `c`, so a
floor under `a (1 − p)` is kept by every step. Root 1262 names the lower bound of the rung
uniform in the box as one of the statements the block step asks; `WK3` gives the floor `m` of
every rung of a tower from the floor of the bottom operator. Root 1347 holds the two-sided
bound of the first rung of the flat form on blocks of sixteen sites.

## The domain of the theorems
Complex matrices on finite index types; every tower of finite index types, every level.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

namespace Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D

/-- `WK1` (`posRe_of_floor`). A matrix with a positive floor has a form of positive real
part. -/
theorem posRe_of_floor {n : Type*} [Fintype n] {M : Matrix n n ℂ} {m : ℝ} (hm : 0 < m)
    (h : ∀ v : n → ℂ, m * nsq v ≤ reForm M v) : PosRe M := by
  intro v hv
  have h1 := mul_pos hm (nsq_pos hv)
  have h2 := h v
  linarith

/-- `WK1` (`le_floor_step`). The floor of one step at the floor `m` is at least `m` where
`m ≤ a (1 − p)`. -/
theorem le_floor_step {m a p : ℝ} (hm : 0 < m) (ha : 0 < a) (hp : 0 < p)
    (hma : m ≤ a * (1 - p)) : m ≤ a * m / (m + a * p) := by
  have hq : 0 < m + a * p := by positivity
  have e : a * (1 - p) = a - a * p := by ring
  have h1 : m + a * p ≤ a := by linarith
  have h2 : m * (m + a * p) ≤ m * a := mul_le_mul_of_nonneg_left h1 hm.le
  rw [le_div_iff₀ hq]
  calc m * (m + a * p) ≤ m * a := h2
    _ = a * m := mul_comm _ _

/-- `WK2` (`floor_coarseOp_of_floor`). ONE STEP KEEPS THE FLOOR. -/
theorem floor_coarseOp_of_floor {k n : Type*} [Fintype k] [Fintype n] [DecidableEq k]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix k n ℂ) {a m p : ℝ} (ha : 0 < a)
    (hm : 0 < m) (hp : 0 < p) (hma : m ≤ a * (1 - p))
    (hH : ∀ v : n → ℂ, m * nsq v ≤ reForm H v)
    (hP : ∀ v : n → ℂ, nsq (P *ᵥ v) ≤ p * nsq v) (w : k → ℂ) :
    m * nsq w ≤ reForm (coarseOp H P a) w := by
  have hK : (rungOp H P a).det ≠ 0 :=
    det_ne_zero_of_posRe (posRe_add_smul H P ha.le (posRe_of_floor hm hH))
  have hfl := reForm_coarseOp_ge H P ha hm hp hH hP hK w
  calc m * nsq w ≤ a * m / (m + a * p) * nsq w :=
        mul_le_mul_of_nonneg_right (le_floor_step hm ha hp hma) (nsq_nonneg w)
    _ ≤ reForm (coarseOp H P a) w := hfl

section Tower

variable (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- `WK3` (`floor_tower`). THE FLOOR AT EVERY LEVEL: every operator of the tower has the floor
`m` at zero amplitude. -/
theorem floor_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a p : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hp : ∀ j, 0 < p j) {m : ℝ} (hm : 0 < m) (hma : ∀ j, m ≤ a j * (1 - p j))
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (hP : ∀ j (v : ι j → ℂ), nsq ((P j).map Jet2.c0 *ᵥ v) ≤ p j * nsq v)
    (h0 : ∀ v : ι 0 → ℂ, m * nsq v ≤ reForm ((H 0).map Jet2.c0) v)
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (j : ℕ) : ∀ v : ι j → ℂ, m * nsq v ≤ reForm ((H j).map Jet2.c0) v := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hK : PosRe (rungOp ((H j).map Jet2.c0) ((P j).map Jet2.c0) (a j)) :=
      posRe_add_smul _ _ (ha j).le (posRe_of_floor hm ih)
    have hKdet : det ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) ≠ 0 := by
      rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
      exact det_ne_zero_of_posRe hK
    intro w
    rw [hstep j, map_c0_coarse (H j) (P j) (Pd j) (a j) (hPd j) hKdet]
    exact floor_coarseOp_of_floor _ _ (ha j) hm (hp j) (hma j) ih (hP j) w

/-- `WK3` (`ceiling_tower`). THE CEILING ABOVE THE BOTTOM: the operator the coarse fluctuations
of the step `j` are left with has the ceiling `a_j` at zero amplitude. -/
theorem ceiling_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a p : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hp : ∀ j, 0 < p j) {m : ℝ} (hm : 0 < m) (hma : ∀ j, m ≤ a j * (1 - p j))
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (hP : ∀ j (v : ι j → ℂ), nsq ((P j).map Jet2.c0 *ᵥ v) ≤ p j * nsq v)
    (h0 : ∀ v : ι 0 → ℂ, m * nsq v ≤ reForm ((H 0).map Jet2.c0) v)
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (j : ℕ) (w : ι (j + 1) → ℂ) :
    reForm ((H (j + 1)).map Jet2.c0) w ≤ a j * nsq w := by
  have hfl := floor_tower ι H P Pd a p ha hp hm hma hPd hP h0 hstep j
  have hpos : PosRe ((H j).map Jet2.c0) := posRe_of_floor hm hfl
  have hK : PosRe (rungOp ((H j).map Jet2.c0) ((P j).map Jet2.c0) (a j)) :=
    posRe_add_smul _ _ (ha j).le hpos
  have hKdet : det ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) ≠ 0 := by
    rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
    exact det_ne_zero_of_posRe hK
  rw [hstep j, map_c0_coarse (H j) (P j) (Pd j) (a j) (hPd j) hKdet]
  exact reForm_coarseOp_le _ _ (ha j).le hpos w

/-- `WK3` (`floor_rung_tower`). THE FLOOR OF EVERY RUNG: the rung's operator of every level
has the floor `m` at zero amplitude. -/
theorem floor_rung_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a p : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hp : ∀ j, 0 < p j) {m : ℝ} (hm : 0 < m) (hma : ∀ j, m ≤ a j * (1 - p j))
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (hP : ∀ j (v : ι j → ℂ), nsq ((P j).map Jet2.c0 *ᵥ v) ≤ p j * nsq v)
    (h0 : ∀ v : ι 0 → ℂ, m * nsq v ≤ reForm ((H 0).map Jet2.c0) v)
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (j : ℕ) (v : ι j → ℂ) :
    m * nsq v
      ≤ reForm ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) v := by
  have hfl := floor_tower ι H P Pd a p ha hp hm hma hPd hP h0 hstep j v
  rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
  unfold rungOp
  rw [reForm_add, reForm_smul_conjTranspose_mul]
  have h2 := mul_nonneg (ha j).le (nsq_nonneg ((P j).map Jet2.c0 *ᵥ v))
  linarith

/-- `WK3` (`window_tower`). THE WINDOW AT EVERY LEVEL ABOVE THE BOTTOM:
`m ‖w‖² ≤ Re (w† H_{j+1} w) ≤ a_j ‖w‖²` at zero amplitude. -/
theorem window_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a p : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hp : ∀ j, 0 < p j) {m : ℝ} (hm : 0 < m) (hma : ∀ j, m ≤ a j * (1 - p j))
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (hP : ∀ j (v : ι j → ℂ), nsq ((P j).map Jet2.c0 *ᵥ v) ≤ p j * nsq v)
    (h0 : ∀ v : ι 0 → ℂ, m * nsq v ≤ reForm ((H 0).map Jet2.c0) v)
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (j : ℕ) (w : ι (j + 1) → ℂ) :
    m * nsq w ≤ reForm ((H (j + 1)).map Jet2.c0) w
      ∧ reForm ((H (j + 1)).map Jet2.c0) w ≤ a j * nsq w :=
  ⟨floor_tower ι H P Pd a p ha hp hm hma hPd hP h0 hstep (j + 1) w,
    ceiling_tower ι H P Pd a p ha hp hm hma hPd hP h0 hstep j w⟩

end Tower

end Aperanton.TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D
