/-
  Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
  The top of the Gaussian tower of block steps, for matrices of jets, as the bottom level is
  taken finer. With the levels counted from the top, the propagator at the top after the steps
  from the level `k` is an affine function of the propagator at the level `k`; the tops of the
  towers started at the levels `J + 1` and `J` differ by the composite map applied to the
  one-step defect of the propagator at the level `J`, at every order of the amplitude; at zero
  amplitude, with maps whose adjoints have a weight `r < 1` and a defect bounded in form by
  `B`, the forms of the top propagators converge, and the distance to the limit is at most
  `B ‖w‖² r^J / (1 − r)`.
-/
import Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

set_option linter.style.header false

/-!
# The top of the Gaussian tower settles at a geometric rate

## What it binds
Root 1509's one step in jets (`inv_coarse_eq_propagator`: the inverse of the operator the
coarse fluctuations are left with is `a⁻¹ · 1 + P H⁻¹ Pd`), its forms (`reForm`, `nsq`,
`PosRe`, `posRe_coarseOp`) and the values at zero amplitude (`map_c0_rung`, `map_c0_coarse`,
`map_c0_mul`); root 1247's matrices of jets.

## The statement it supplies
Root 1262 names, among the statements the block step asks beyond its telescope, the
convergence of the coarse Schur complements at the top of the tower. For the covariance of
the lattice Laplacian as a function of the momentum, roots 1444, 1445 and 1447 hold that
convergence (`softStep`, `fixedPointCov`, `tendsto_iterate_latticeCov`, the rate `4^(−J)`,
the tie to operators on plane waves). This module holds the same structure for the towers of
matrices of jets of roots 1262 and 1509: the identity of the increment of the top propagator
at every order of the amplitude, and from it the convergence of the forms at zero amplitude
from two inputs it names, the weight of the adjoints of the maps and the bound of the
one-step defect of the propagator.

## What it proves
* `TS1` (`topC`, `topCd`, `push`, `push_sub`). Levels are counted from the top. `push k Γ` is
  the propagator at the top after the steps from the level `k`:
  `push (k + 1) Γ = push k (s_k · 1 + Q_k Γ Qd_k)`, the matrix form of root 1444's `softStep`.
  It is affine: `push k Γ − push k Γ' = C_k (Γ − Γ') Cd_k`, with `C_k = Q_0 ⋯ Q_{k−1}`.
* `TS2` (`descend`, `inv_descend`). `descend k H` is the operator at the top after the block
  steps from the level `k`. With the map back the conjugate transpose of the map at zero
  amplitude, positive sharpnesses and `H` of positive real form at zero amplitude:
  `(descend k H)⁻¹ = push k H⁻¹`, and `descend k H` has positive real form at zero amplitude.
* `TS3` (`stepDefect`, `inv_descend_succ_sub`). THE INCREMENT OF THE TOP: for operators `G k`
  of positive real form at zero amplitude,
  `(descend (J+1) (G (J+1)))⁻¹ − (descend J (G J))⁻¹ = C_J · stepDefect J · Cd_J`, with
  `stepDefect J = b_J⁻¹ · 1 + Q_J (G (J+1))⁻¹ Qd_J − (G J)⁻¹`, as matrices of jets.
* `TS4` (`reForm_sub`, `reForm_conj`, `map_c0_topCd`, `nsq_topC`,
  `reForm_inv_top_succ_sub_le`). At zero amplitude, with `‖Q_k† w‖² ≤ q_k ‖w‖²` and the form
  of the defect at the level `J` bounded by `B ‖v‖²`: the forms of the two top propagators at
  `w` differ by at most `B (∏_{j<J} q_j) ‖w‖²`.
* `TS5` (`tendsto_reForm_inv_top`). THE TOP SETTLES: with `q_k = r < 1` and the bound `B` at
  every level, the forms of the top propagators at `w` converge, and the distance to the
  limit at the level `J` is at most `B ‖w‖² r^J / (1 − r)`.

## From which hypotheses
`TS1`: none. `TS2`, `TS3`: `b_k > 0`, the map back the conjugate transpose of the map at zero
amplitude, positive real form at zero amplitude. `TS4`, `TS5`: the weights and the bound of the
defect, as named.

## How it meets the other roots
Root 1509 holds the top propagator of a tower counted from the bottom; this module counts from
the top, so that towers of different heights share their upper maps. For the mean over the
block with the scaling of a field of dimension one, the two inputs of `TS5` are on file: root
1516's `sum_blockMean_le` (the weight one quarter) and root 1444's
`blockStep_latticeCov_sub_bounds` (the defect of the free covariance at one momentum lies in
`[−3/16, 1/8]`). `TS3` is an identity of jets: the first and second orders of the amplitude of
the top propagator move by the same composite map applied to the jets of the defect.

## The domain of the theorems
`TS1`: every commutative ring. `TS2` to `TS5`: matrices of 2-jets over the complex numbers.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

namespace Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D

/-! ## TS1. The propagator at the top is affine in the propagator at the level `k` -/

section Push

variable {R : Type*} [CommRing R]
variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- The composite of the maps from the level `k` to the top level `0`. -/
def topC (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R) : (k : ℕ) → Matrix (κ 0) (κ k) R
  | 0 => 1
  | k + 1 => topC Q k * Q k

/-- The composite of the maps back, from the top level `0` to the level `k`. -/
def topCd (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) : (k : ℕ) → Matrix (κ k) (κ 0) R
  | 0 => 1
  | k + 1 => Qd k * topCd Qd k

/-- The propagator at the top after the steps from the level `k`. -/
def push (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R) (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R)
    (s : ℕ → R) : (k : ℕ) → Matrix (κ k) (κ k) R → Matrix (κ 0) (κ 0) R
  | 0, Γ => Γ
  | k + 1, Γ => push Q Qd s k (s k • (1 : Matrix (κ k) (κ k) R) + Q k * Γ * Qd k)

theorem topC_zero (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R) : topC κ Q 0 = 1 := rfl

theorem topC_succ (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R) (k : ℕ) :
    topC κ Q (k + 1) = topC κ Q k * Q k := rfl

theorem topCd_zero (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) : topCd κ Qd 0 = 1 := rfl

theorem topCd_succ (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) (k : ℕ) :
    topCd κ Qd (k + 1) = Qd k * topCd κ Qd k := rfl

theorem push_zero (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R)
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) (s : ℕ → R) (Γ : Matrix (κ 0) (κ 0) R) :
    push κ Q Qd s 0 Γ = Γ := rfl

theorem push_succ (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R)
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) (s : ℕ → R) (k : ℕ)
    (Γ : Matrix (κ (k + 1)) (κ (k + 1)) R) :
    push κ Q Qd s (k + 1) Γ
      = push κ Q Qd s k (s k • (1 : Matrix (κ k) (κ k) R) + Q k * Γ * Qd k) := rfl

/-- `TS1` (`push_sub`). The propagator at the top is affine in the propagator at the level
`k`: `push k Γ − push k Γ' = C_k (Γ − Γ') Cd_k`. -/
theorem push_sub (Q : ∀ k, Matrix (κ k) (κ (k + 1)) R)
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) R) (s : ℕ → R) (k : ℕ) :
    ∀ Γ Γ' : Matrix (κ k) (κ k) R,
      push κ Q Qd s k Γ - push κ Q Qd s k Γ' = topC κ Q k * (Γ - Γ') * topCd κ Qd k := by
  induction k with
  | zero =>
    intro Γ Γ'
    rw [push_zero, push_zero, topC_zero, topCd_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    intro Γ Γ'
    rw [push_succ, push_succ, ih, topC_succ, topCd_succ, add_sub_add_left_eq_sub,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    simp only [Matrix.mul_assoc]

end Push

/-! ## TS2, TS3. The operator at the top and the increment of its inverse -/

section Descend

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- `TS2` (`descend`). The operator at the top after the block steps from the level `k`. -/
noncomputable def descend (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) :
    (k : ℕ) → Matrix (κ k) (κ k) (Jet2 ℂ) → Matrix (κ 0) (κ 0) (Jet2 ℂ)
  | 0, H => H
  | k + 1, H => descend Q Qd b k
      (constHom ((b k : ℝ) : ℂ) • (1 : Matrix (κ k) (κ k) (Jet2 ℂ))
        - constHom (((b k : ℝ) : ℂ) ^ 2)
          • (Q k * (H + constHom ((b k : ℝ) : ℂ) • (Qd k * Q k))⁻¹ * Qd k))

theorem descend_succ (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) (k : ℕ)
    (H : Matrix (κ (k + 1)) (κ (k + 1)) (Jet2 ℂ)) :
    descend κ Q Qd b (k + 1) H = descend κ Q Qd b k
      (constHom ((b k : ℝ) : ℂ) • (1 : Matrix (κ k) (κ k) (Jet2 ℂ))
        - constHom (((b k : ℝ) : ℂ) ^ 2)
          • (Q k * (H + constHom ((b k : ℝ) : ℂ) • (Qd k * Q k))⁻¹ * Qd k)) := rfl

/-- `TS2` (`inv_descend`). The operator at the top has positive real form at zero amplitude,
and its inverse is the propagator pushed to the top. -/
theorem inv_descend (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ) (k : ℕ) :
    ∀ H : Matrix (κ k) (κ k) (Jet2 ℂ), PosRe (H.map Jet2.c0) →
      PosRe ((descend κ Q Qd b k H).map Jet2.c0)
        ∧ (descend κ Q Qd b k H)⁻¹
          = push κ Q Qd (fun j ↦ constHom (((b j : ℝ) : ℂ))⁻¹) k H⁻¹ := by
  induction k with
  | zero =>
    intro H h
    exact ⟨h, rfl⟩
  | succ k ih =>
    intro H h
    have hK : PosRe (rungOp (H.map Jet2.c0) ((Q k).map Jet2.c0) (b k)) :=
      posRe_add_smul _ _ (hb k).le h
    have hKdet : det ((H + constHom ((b k : ℝ) : ℂ) • (Qd k * Q k)).map Jet2.c0) ≠ 0 := by
      rw [map_c0_rung H (Q k) (Qd k) (b k) (hQd k)]
      exact det_ne_zero_of_posRe hK
    have hS : PosRe ((constHom ((b k : ℝ) : ℂ) • (1 : Matrix (κ k) (κ k) (Jet2 ℂ))
        - constHom (((b k : ℝ) : ℂ) ^ 2)
          • (Q k * (H + constHom ((b k : ℝ) : ℂ) • (Qd k * Q k))⁻¹ * Qd k)).map
            Jet2.c0) := by
      rw [map_c0_coarse H (Q k) (Qd k) (b k) (hQd k) hKdet]
      exact posRe_coarseOp _ _ (hb k) h
    obtain ⟨hpos, hinv⟩ := ih _ hS
    refine ⟨hpos, ?_⟩
    rw [descend_succ, hinv, push_succ,
      inv_coarse_eq_propagator H (Q k) (Qd k) (Complex.ofReal_ne_zero.mpr (hb k).ne')
        (det_ne_zero_of_posRe h) hKdet]

/-- `TS3` (`stepDefect`). The one-step defect of the propagator at the level `J`:
`b_J⁻¹ · 1 + Q_J (G (J+1))⁻¹ Qd_J − (G J)⁻¹`. -/
noncomputable def stepDefect (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (J : ℕ) : Matrix (κ J) (κ J) (Jet2 ℂ) :=
  constHom (((b J : ℝ) : ℂ))⁻¹ • (1 : Matrix (κ J) (κ J) (Jet2 ℂ))
    + Q J * (G (J + 1))⁻¹ * Qd J - (G J)⁻¹

/-- `TS3` (`inv_descend_succ_sub`). THE INCREMENT OF THE TOP PROPAGATOR when the bottom level
is taken one level finer: the composite map applied to the one-step defect. -/
theorem inv_descend_succ_sub (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (hG : ∀ k, PosRe ((G k).map Jet2.c0)) (J : ℕ) :
    (descend κ Q Qd b (J + 1) (G (J + 1)))⁻¹ - (descend κ Q Qd b J (G J))⁻¹
      = topC κ Q J * stepDefect κ Q Qd b G J * topCd κ Qd J := by
  unfold stepDefect
  rw [(inv_descend κ Q Qd b hb hQd (J + 1) (G (J + 1)) (hG (J + 1))).2,
    (inv_descend κ Q Qd b hb hQd J (G J) (hG J)).2, push_succ, push_sub]

/-! ## TS4. The forms at zero amplitude -/

/-- `TS4` (`reForm_sub`). The form of a difference. -/
theorem reForm_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (w : n → ℂ) :
    reForm (A - B) w = reForm A w - reForm B w := by
  unfold reForm
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

/-- `TS4` (`reForm_conj`). The form of `C M C†` at `w` is the form of `M` at `C† w`. -/
theorem reForm_conj {m n : Type*} [Fintype m] [Fintype n] (C : Matrix n m ℂ)
    (M : Matrix m m ℂ) (w : n → ℂ) : reForm (C * M * Cᴴ) w = reForm M (Cᴴ *ᵥ w) := by
  unfold reForm
  have h := star_dotProduct_conjTranspose_mulVec Cᴴ w (M *ᵥ (Cᴴ *ᵥ w))
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]

/-- `TS4` (`map_c0_topCd`). At zero amplitude the composite of the maps back is the conjugate
transpose of the composite of the maps. -/
theorem map_c0_topCd (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ))
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ) (k : ℕ) :
    (topCd κ Qd k).map Jet2.c0 = ((topC κ Q k).map Jet2.c0)ᴴ := by
  induction k with
  | zero => rw [topCd_zero, topC_zero, map_c0_one, Matrix.conjTranspose_one]
  | succ k ih =>
    rw [topCd_succ, topC_succ, map_c0_mul, map_c0_mul, Matrix.conjTranspose_mul, ih, hQd k]

/-- `TS4` (`nsq_topC`). The weight of the adjoint of the composite map is the product of the
weights of the adjoints of the steps. -/
theorem nsq_topC (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ)) (q : ℕ → ℝ)
    (hq0 : ∀ k, 0 ≤ q k)
    (hq : ∀ k (w : κ k → ℂ), nsq (((Q k).map Jet2.c0)ᴴ *ᵥ w) ≤ q k * nsq w)
    (k : ℕ) (w : κ 0 → ℂ) :
    nsq (((topC κ Q k).map Jet2.c0)ᴴ *ᵥ w) ≤ (∏ j ∈ Finset.range k, q j) * nsq w := by
  induction k with
  | zero =>
    rw [topC_zero, map_c0_one, Matrix.conjTranspose_one, Matrix.one_mulVec,
      Finset.prod_range_zero, one_mul]
  | succ k ih =>
    rw [topC_succ, map_c0_mul, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
      Finset.prod_range_succ]
    calc nsq (((Q k).map Jet2.c0)ᴴ *ᵥ (((topC κ Q k).map Jet2.c0)ᴴ *ᵥ w))
        ≤ q k * nsq (((topC κ Q k).map Jet2.c0)ᴴ *ᵥ w) := hq k _
      _ ≤ q k * ((∏ j ∈ Finset.range k, q j) * nsq w) :=
          mul_le_mul_of_nonneg_left ih (hq0 k)
      _ = (∏ j ∈ Finset.range k, q j) * q k * nsq w := by ring

/-- `TS4` (`reForm_inv_top_succ_sub_le`). The forms of the top propagators of the towers
started at the levels `J + 1` and `J` differ by at most `B (∏_{j<J} q_j) ‖w‖²`. -/
theorem reForm_inv_top_succ_sub_le (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (hG : ∀ k, PosRe ((G k).map Jet2.c0))
    (q : ℕ → ℝ) (hq0 : ∀ k, 0 ≤ q k)
    (hq : ∀ k (w : κ k → ℂ), nsq (((Q k).map Jet2.c0)ᴴ *ᵥ w) ≤ q k * nsq w)
    {B : ℝ} (hB : 0 ≤ B) (J : ℕ)
    (hD : ∀ v : κ J → ℂ,
      |reForm ((stepDefect κ Q Qd b G J).map Jet2.c0) v| ≤ B * nsq v)
    (w : κ 0 → ℂ) :
    |reForm (((descend κ Q Qd b (J + 1) (G (J + 1)))⁻¹).map Jet2.c0) w
        - reForm (((descend κ Q Qd b J (G J))⁻¹).map Jet2.c0) w|
      ≤ B * (∏ j ∈ Finset.range J, q j) * nsq w := by
  have hid := inv_descend_succ_sub κ Q Qd b hb hQd G hG J
  have hmap : ((descend κ Q Qd b (J + 1) (G (J + 1)))⁻¹).map Jet2.c0
        - ((descend κ Q Qd b J (G J))⁻¹).map Jet2.c0
      = (topC κ Q J).map Jet2.c0 * (stepDefect κ Q Qd b G J).map Jet2.c0
        * ((topC κ Q J).map Jet2.c0)ᴴ := by
    rw [← map_c0_sub, hid, map_c0_mul, map_c0_mul, map_c0_topCd κ Q Qd hQd J]
  rw [← reForm_sub, hmap, reForm_conj]
  calc |reForm ((stepDefect κ Q Qd b G J).map Jet2.c0)
          (((topC κ Q J).map Jet2.c0)ᴴ *ᵥ w)|
      ≤ B * nsq (((topC κ Q J).map Jet2.c0)ᴴ *ᵥ w) := hD _
    _ ≤ B * ((∏ j ∈ Finset.range J, q j) * nsq w) :=
        mul_le_mul_of_nonneg_left (nsq_topC κ Q q hq0 hq J w) hB
    _ = B * (∏ j ∈ Finset.range J, q j) * nsq w := by ring

/-! ## TS5. The top settles -/

/-- `TS5` (`tendsto_reForm_inv_top`). THE TOP OF THE TOWER SETTLES AT A GEOMETRIC RATE: with
adjoints of weight `r < 1` and a one-step defect bounded in form by `B` at every level, the
forms of the top propagators at `w` converge as the bottom level is taken finer, and the
distance to the limit at the level `J` is at most `B ‖w‖² r^J / (1 − r)`. -/
theorem tendsto_reForm_inv_top (Q : ∀ k, Matrix (κ k) (κ (k + 1)) (Jet2 ℂ))
    (Qd : ∀ k, Matrix (κ (k + 1)) (κ k) (Jet2 ℂ)) (b : ℕ → ℝ) (hb : ∀ k, 0 < b k)
    (hQd : ∀ k, (Qd k).map Jet2.c0 = ((Q k).map Jet2.c0)ᴴ)
    (G : ∀ k, Matrix (κ k) (κ k) (Jet2 ℂ)) (hG : ∀ k, PosRe ((G k).map Jet2.c0))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hq : ∀ k (w : κ k → ℂ), nsq (((Q k).map Jet2.c0)ᴴ *ᵥ w) ≤ r * nsq w)
    {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ (J : ℕ) (v : κ J → ℂ),
      |reForm ((stepDefect κ Q Qd b G J).map Jet2.c0) v| ≤ B * nsq v)
    (w : κ 0 → ℂ) :
    ∃ L : ℝ,
      Tendsto (fun J ↦ reForm (((descend κ Q Qd b J (G J))⁻¹).map Jet2.c0) w) atTop (𝓝 L)
        ∧ ∀ J, |reForm (((descend κ Q Qd b J (G J))⁻¹).map Jet2.c0) w - L|
            ≤ B * nsq w * r ^ J / (1 - r) := by
  have hu : ∀ n, dist (reForm (((descend κ Q Qd b n (G n))⁻¹).map Jet2.c0) w)
      (reForm (((descend κ Q Qd b (n + 1) (G (n + 1)))⁻¹).map Jet2.c0) w)
      ≤ B * nsq w * r ^ n := by
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    have h := reForm_inv_top_succ_sub_le κ Q Qd b hb hQd G hG (fun _ ↦ r) (fun _ ↦ hr0) hq
      hB n (hD n) w
    rw [Finset.prod_const, Finset.card_range] at h
    calc |reForm (((descend κ Q Qd b (n + 1) (G (n + 1)))⁻¹).map Jet2.c0) w
            - reForm (((descend κ Q Qd b n (G n))⁻¹).map Jet2.c0) w|
        ≤ B * r ^ n * nsq w := h
      _ = B * nsq w * r ^ n := by ring
  have hc : CauchySeq (fun J ↦ reForm (((descend κ Q Qd b J (G J))⁻¹).map Jet2.c0) w) :=
    cauchySeq_of_le_geometric r (B * nsq w) hr1 hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun J ↦ ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto r (B * nsq w) hr1 hu hL J
  rwa [Real.dist_eq] at h

end Descend

end Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
