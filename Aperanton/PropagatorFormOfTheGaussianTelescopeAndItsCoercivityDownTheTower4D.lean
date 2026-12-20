/-
  Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
  The propagator form of the Gaussian telescope of the block step and its coercivity down the
  tower: the inverse of the operator the coarse fluctuations are left with is the constant
  `a⁻¹` plus the fine propagator carried by the two maps of the step; down a tower the top
  propagator is the accumulated constants plus the bottom propagator carried by the composite
  maps; every operator above the bottom is invertible at zero amplitude from the rungs alone;
  and over the complex numbers, with the map back the conjugate transpose of the map at zero
  amplitude and positive sharpnesses, a bottom operator whose form has positive real part makes
  every operator of the tower and every rung invertible, so the telescope down the tower holds
  from the bottom operator alone; the form of the coarse operator at a coarse field is the form
  of the fine operator at the minimiser plus the penalty, at most `a ‖w‖²` and at least
  `a c / (c + a p) ‖w‖²`.
-/
import Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D

set_option linter.style.header false

/-!
# The propagator form of the Gaussian telescope and its coercivity down the tower

## What it binds
Root 1262's telescope of one block step and of a tower of block steps (`logDetJet2_telescope`,
`logDetJet2_tower`) on root 1247's ring of 2-jets (`Jet2`, `constHom`, `c0Hom`, `det_c0`,
`logDetJet2`): a fine operator `H`, a map `P` of jets from the fine fluctuations to the coarse
ones, a map `Pd` back, a sharpness `a`, the rung's operator `H + a Pd P` and the operator
`a · 1 − a² P (H + a Pd P)⁻¹ Pd` the coarse fluctuations are left with.

## The hypothesis fields it supplies
The fields `hH : ∀ j, det ((H j).map Jet2.c0) ≠ 0` and
`hHa : ∀ j, det ((H j + constHom (a j) • (Pd j * P j)).map Jet2.c0) ≠ 0` of root 1262's
`logDetJet2_tower`, and the fields `hH`, `hHa` of its `logDetJet2_telescope`. `PF3` gives `hH`
at every level from `hH` at the bottom and `hHa`; `PF7` gives both fields at every level from
the bottom operator alone, over the complex numbers.

## What it proves
* `PF1` (`inv_add_smul_resolvent`, `sub_smul_mul_add_eq_one`, `schur_mul_propagator`,
  `inv_schur_eq_propagator`, `isUnit_det_schur`). THE PROPAGATOR FORM OF ONE STEP, IN EVERY
  COMMUTATIVE RING. For square `H`, maps `P`, `Pd`, and ring elements `a`, `b` with `a b = 1`,
  `H` and `K = H + a Pd P` of invertible determinant:
  `K⁻¹ + a K⁻¹ (Pd P) H⁻¹ = H⁻¹` and
  `(a · 1 − a² P K⁻¹ Pd) (b · 1 + P H⁻¹ Pd) = 1`.
  So the coarse operator is invertible and its inverse is `b · 1 + P H⁻¹ Pd`.
* `PF2` (`isUnit_det_of_c0`, `constHom_mul_inv`, `inv_coarse_eq_propagator`,
  `det_c0_coarse_ne_zero`). THE SAME IN THE RING OF JETS. For matrices of jets with `H` and
  `H + a Pd P` invertible at zero amplitude and `a ≠ 0`:
  `(a · 1 − a² P (H + a Pd P)⁻¹ Pd)⁻¹ = a⁻¹ · 1 + P H⁻¹ Pd`, with every order of the
  background carried, and the coarse operator is invertible at zero amplitude.
* `PF3` (`compP`, `compPd`, `accum`, `inv_tower_eq_propagator`, `logDetJet2_tower_of_bottom`).
  THE TOP PROPAGATOR OF A TOWER IN CLOSED FORM. With `Π_J = P_{J−1} ⋯ P_0`,
  `Πd_J = Pd_0 ⋯ Pd_{J−1}` and `A_0 = 0`, `A_{J+1} = a_J⁻¹ · 1 + P_J A_J Pd_J`:
  `(H J)⁻¹ = A_J + Π_J (H 0)⁻¹ Πd_J` at every height `J`, and every `H J` is invertible at
  zero amplitude. The telescope down the tower then asks the invertibility of the bottom
  operator and of the rungs only.
* `PF4` (`nsq`, `reForm`, `PosRe`, `re_star_mul_self`, `re_star_dotProduct_self`,
  `re_star_dotProduct_comm`, `star_dotProduct_conjTranspose_mulVec`, `nsq_nonneg`, `nsq_pos`,
  `nsq_add_le`, `reForm_add`, `reForm_smul_conjTranspose_mul`, `reForm_nonneg_of_posRe`,
  `det_ne_zero_of_posRe`, `posRe_add_smul`). THE REAL PART OF THE FORM. For a complex square
  matrix `M`, `reForm M w = Re (w† M w)`; `PosRe M` says it is positive at every `w ≠ 0`. Such
  a matrix has a nonzero determinant, and `H + a P† P` is such a matrix when `H` is and
  `a ≥ 0`, its form being `reForm H w + a ‖P w‖²`.
* `PF5` (`rungOp`, `coarseOp`, `schurMin`, `rungOp_mulVec_schurMin`, `coarseOp_mulVec`,
  `mulVec_schurMin`, `schur_form_aux`, `reForm_coarseOp`, `posRe_coarseOp`). THE FORM OF THE
  COARSE OPERATOR IS THE FORM AT THE MINIMISER PLUS THE PENALTY. With `K = H + a P† P`
  invertible, `S = a · 1 − a² P K⁻¹ P†` and `v = a K⁻¹ P† w`:
  `K v = a P† w`, `S w = a (w − P v)`, `H v = a P† (w − P v)` and
  `Re (w† S w) = Re (v† H v) + a ‖w − P v‖²`.
  So `S` has positive real form when `H` has and `a > 0`.
* `PF6` (`reForm_rungOp_schurMin`, `reForm_coarseOp_eq_sub`, `reForm_coarseOp_le`,
  `reForm_coarseOp_ge`). THE CEILING AND THE FLOOR OF THE COARSE OPERATOR.
  `Re (w† S w) = a ‖w‖² − Re (v† K v) ≤ a ‖w‖²`; and where `c ‖v‖² ≤ Re (v† H v)` and
  `‖P v‖² ≤ p ‖v‖²` at every `v`, with `a, c, p > 0`:
  `a c / (c + a p) · ‖w‖² ≤ Re (w† S w)`. For one mode of stiffness `κ` with `P = 1` the floor
  is the value `a κ / (κ + a)` of root 1262's one-mode bed.
* `PF7` (`map_c0_add`, `map_c0_sub`, `map_c0_mul`, `map_c0_inv`, `map_c0_rung`,
  `map_c0_coarse`, `posRe_tower`, `logDetJet2_tower_of_posRe`,
  `inv_tower_eq_propagator_of_posRe`). THE TELESCOPE DOWN A TOWER FROM THE BOTTOM OPERATOR
  ALONE. Over the complex numbers, with `Pd_j = P_j†` at zero amplitude, sharpnesses `a_j > 0`
  and the bottom operator of positive real form at zero amplitude: every operator of the tower
  has positive real form at zero amplitude, every rung is invertible there, and
  `logDetJet2 (H 0) = Σ_{j < J} logDetJet2 (H j + a_j Pd_j P_j) + logDetJet2 (H J)`, with the
  closed form of `PF3` for `(H J)⁻¹`.

## From which hypotheses
`PF1`: a commutative ring, `a b = 1`, the determinants of `H` and of `H + a Pd P` units.
`PF2`, `PF3`: a field, `a ≠ 0`, `H` and the rungs invertible at zero amplitude. `PF4` to `PF6`:
complex matrices; `PF5` and `PF6` with the rung's operator of nonzero determinant. `PF7`: the
three conditions stated there. No relation between `P` and `Pd` is used in `PF1` to `PF3`.

## How it meets the other roots
Root 1262 names what the block step asks beyond its telescope; the lower bound of the rung and
the operators at the top of a tower are two of the three. `PF7` gives the invertibility at
every level, `PF6` the two-sided bound of one step, `PF3` the top operator through its
propagator, `(H J)⁻¹ = A_J + Π_J (H 0)⁻¹ Πd_J`: the bottom propagator carried by the composite
of the maps, which is the form in which a top operator is compared along the sides. Root 1347
holds the two-sided bound `min 2 γ ‖X‖² ≤ flat + block penalty ≤ (16 + γ) ‖X‖²` of the first
rung of the flat form on blocks of sixteen sites.

## The domain of the theorems
`PF1`: every commutative ring and every pair of finite index types. `PF2`, `PF3`: every field,
every tower of finite index types, every height. `PF4` to `PF7`: the complex numbers.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D

namespace Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D

/-! ### The propagator form of one step, in every commutative ring -/

/-- `PF1` (`inv_add_smul_resolvent`). The resolvent identity of the rung:
`K⁻¹ + a K⁻¹ PdP H⁻¹ = H⁻¹` for `K = H + a PdP`. -/
theorem inv_add_smul_resolvent {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}
    [CommRing R] (H K PdP : Matrix n n R) (a : R) (hK : K = H + a • PdP)
    (hHu : IsUnit H.det) (hKu : IsUnit K.det) :
    K⁻¹ + a • (K⁻¹ * PdP * H⁻¹) = H⁻¹ := by
  have hKi : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hKu
  have hHi : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHu
  have h2 : K⁻¹ * (H + a • PdP) * H⁻¹ = K⁻¹ * H * H⁻¹ + a • (K⁻¹ * PdP * H⁻¹) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h3 : K⁻¹ * H * H⁻¹ = K⁻¹ := by rw [Matrix.mul_assoc, hHi, Matrix.mul_one]
  rw [h3] at h2
  rw [← h2, ← hK, hKi, Matrix.one_mul]

/-- `PF1` (`sub_smul_mul_add_eq_one`). From `X + a X Y = Y` and `a b = 1`:
`(a · 1 − a² X) (b · 1 + Y) = 1`. -/
theorem sub_smul_mul_add_eq_one {m : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [CommRing R] (X Y : Matrix m m R) (a b : R) (hab : a * b = 1)
    (hXY : X + a • (X * Y) = Y) :
    (a • (1 : Matrix m m R) - a ^ 2 • X) * (b • (1 : Matrix m m R) + Y) = 1 := by
  have h1 : b * a = 1 := by rw [mul_comm]; exact hab
  have h2 : b * a ^ 2 = a := by rw [pow_two, ← mul_assoc, h1, one_mul]
  have e1 : (a • (1 : Matrix m m R) - a ^ 2 • X) * (b • (1 : Matrix m m R))
      = (1 : Matrix m m R) - a • X := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, smul_smul, h1, h2, one_smul]
  have e2 : (a • (1 : Matrix m m R) - a ^ 2 • X) * Y = a • Y - a ^ 2 • (X * Y) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  have e3 : a • Y = a • X + a ^ 2 • (X * Y) := by
    have e4 : a • Y = a • (X + a • (X * Y)) := by rw [hXY]
    rw [e4, smul_add, smul_smul, pow_two]
  rw [Matrix.mul_add, e1, e2, e3]
  abel

/-- `PF1` (`schur_mul_propagator`). THE COARSE OPERATOR TIMES ITS PROPAGATOR IS ONE:
`(a · 1 − a² P (H + a Pd P)⁻¹ Pd) (b · 1 + P H⁻¹ Pd) = 1` for `a b = 1`. -/
theorem schur_mul_propagator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [CommRing R] (H : Matrix n n R) (P : Matrix m n R)
    (Pd : Matrix n m R) (a b : R) (hab : a * b = 1) (hHu : IsUnit H.det)
    (hKu : IsUnit (H + a • (Pd * P)).det) :
    (a • (1 : Matrix m m R) - a ^ 2 • (P * (H + a • (Pd * P))⁻¹ * Pd))
      * (b • (1 : Matrix m m R) + P * H⁻¹ * Pd) = 1 := by
  have hc := inv_add_smul_resolvent H (H + a • (Pd * P)) (Pd * P) a rfl hHu hKu
  have e : P * (H + a • (Pd * P))⁻¹ * Pd * (P * H⁻¹ * Pd)
      = P * ((H + a • (Pd * P))⁻¹ * (Pd * P) * H⁻¹) * Pd := by
    simp only [Matrix.mul_assoc]
  refine sub_smul_mul_add_eq_one _ _ a b hab ?_
  calc P * (H + a • (Pd * P))⁻¹ * Pd
        + a • (P * (H + a • (Pd * P))⁻¹ * Pd * (P * H⁻¹ * Pd))
      = P * ((H + a • (Pd * P))⁻¹
          + a • ((H + a • (Pd * P))⁻¹ * (Pd * P) * H⁻¹)) * Pd := by
        rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = P * H⁻¹ * Pd := by rw [hc]

/-- `PF1` (`inv_schur_eq_propagator`). The inverse of the coarse operator is
`b · 1 + P H⁻¹ Pd`. -/
theorem inv_schur_eq_propagator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [CommRing R] (H : Matrix n n R) (P : Matrix m n R)
    (Pd : Matrix n m R) (a b : R) (hab : a * b = 1) (hHu : IsUnit H.det)
    (hKu : IsUnit (H + a • (Pd * P)).det) :
    (a • (1 : Matrix m m R) - a ^ 2 • (P * (H + a • (Pd * P))⁻¹ * Pd))⁻¹
      = b • (1 : Matrix m m R) + P * H⁻¹ * Pd :=
  Matrix.inv_eq_right_inv (schur_mul_propagator H P Pd a b hab hHu hKu)

/-- `PF1` (`isUnit_det_schur`). The determinant of the coarse operator is a unit. -/
theorem isUnit_det_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [CommRing R] (H : Matrix n n R) (P : Matrix m n R)
    (Pd : Matrix n m R) (a b : R) (hab : a * b = 1) (hHu : IsUnit H.det)
    (hKu : IsUnit (H + a • (Pd * P)).det) :
    IsUnit (a • (1 : Matrix m m R) - a ^ 2 • (P * (H + a • (Pd * P))⁻¹ * Pd)).det := by
  have hd := congrArg Matrix.det (schur_mul_propagator H P Pd a b hab hHu hKu)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact IsUnit.of_mul_eq_one _ hd

/-! ### The same in the ring of jets -/

/-- `PF2` (`isUnit_det_of_c0`). A matrix of jets that is invertible at zero amplitude has a
determinant that is a unit of the ring of jets. -/
theorem isUnit_det_of_c0 {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (M : Matrix n n (Jet2 F)) (h : det (M.map Jet2.c0) ≠ 0) : IsUnit (det M) := by
  apply Jet2.isUnit_of_c0_ne_zero
  rw [det_c0]
  exact h

/-- `PF2` (`constHom_mul_inv`). A nonzero constant jet times the constant jet of the inverse
is one. -/
theorem constHom_mul_inv {F : Type*} [Field F] {a : F} (ha : a ≠ 0) :
    (constHom a : Jet2 F) * constHom a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ ha, map_one]

/-- `PF2` (`inv_coarse_eq_propagator`). THE PROPAGATOR OF THE COARSE FLUCTUATIONS, IN JETS:
`(a · 1 − a² P (H + a Pd P)⁻¹ Pd)⁻¹ = a⁻¹ · 1 + P H⁻¹ Pd`. -/
theorem inv_coarse_eq_propagator {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {F : Type*} [Field F] (H : Matrix n n (Jet2 F))
    (P : Matrix m n (Jet2 F)) (Pd : Matrix n m (Jet2 F)) {a : F} (ha : a ≠ 0)
    (hH : det (H.map Jet2.c0) ≠ 0)
    (hHa : det ((H + constHom a • (Pd * P)).map Jet2.c0) ≠ 0) :
    (constHom a • (1 : Matrix m m (Jet2 F))
        - constHom (a ^ 2) • (P * (H + constHom a • (Pd * P))⁻¹ * Pd))⁻¹
      = constHom a⁻¹ • (1 : Matrix m m (Jet2 F)) + P * H⁻¹ * Pd := by
  have h := inv_schur_eq_propagator H P Pd (constHom a) (constHom a⁻¹) (constHom_mul_inv ha)
    (isUnit_det_of_c0 H hH) (isUnit_det_of_c0 _ hHa)
  rw [← map_pow constHom a 2] at h
  exact h

/-- `PF2` (`det_c0_coarse_ne_zero`). The operator the coarse fluctuations are left with is
invertible at zero amplitude: the field `hH` of root 1262's tower at the next level. -/
theorem det_c0_coarse_ne_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {F : Type*} [Field F] (H : Matrix n n (Jet2 F))
    (P : Matrix m n (Jet2 F)) (Pd : Matrix n m (Jet2 F)) {a : F} (ha : a ≠ 0)
    (hH : det (H.map Jet2.c0) ≠ 0)
    (hHa : det ((H + constHom a • (Pd * P)).map Jet2.c0) ≠ 0) :
    det ((constHom a • (1 : Matrix m m (Jet2 F))
        - constHom (a ^ 2) • (P * (H + constHom a • (Pd * P))⁻¹ * Pd)).map Jet2.c0) ≠ 0 := by
  have hu := isUnit_det_schur H P Pd (constHom a) (constHom a⁻¹) (constHom_mul_inv ha)
    (isUnit_det_of_c0 H hH) (isUnit_det_of_c0 _ hHa)
  rw [← map_pow constHom a 2] at hu
  rw [← det_c0]
  exact (hu.map c0Hom).ne_zero

/-! ### The top propagator of a tower in closed form -/

section Tower

variable {F : Type*} [Field F]
variable (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- The composite of the maps of the steps, from the bottom level to the level `J`. -/
def compP (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F)) :
    (J : ℕ) → Matrix (ι J) (ι 0) (Jet2 F)
  | 0 => 1
  | J + 1 => P J * compP P J

/-- The composite of the maps back, from the level `J` to the bottom level. -/
def compPd (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) :
    (J : ℕ) → Matrix (ι 0) (ι J) (Jet2 F)
  | 0 => 1
  | J + 1 => compPd Pd J * Pd J

/-- The accumulated constants of the steps: `A_0 = 0`,
`A_{J+1} = a_J⁻¹ · 1 + P_J A_J Pd_J`. -/
def accum (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) :
    (J : ℕ) → Matrix (ι J) (ι J) (Jet2 F)
  | 0 => 0
  | J + 1 => constHom (a J)⁻¹ • (1 : Matrix (ι (J + 1)) (ι (J + 1)) (Jet2 F))
      + P J * accum P Pd a J * Pd J

theorem compP_zero (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F)) : compP ι P 0 = 1 := rfl

theorem compP_succ (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F)) (J : ℕ) :
    compP ι P (J + 1) = P J * compP ι P J := rfl

theorem compPd_zero (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) : compPd ι Pd 0 = 1 := rfl

theorem compPd_succ (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (J : ℕ) :
    compPd ι Pd (J + 1) = compPd ι Pd J * Pd J := rfl

theorem accum_zero (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) : accum ι P Pd a 0 = 0 := rfl

theorem accum_succ (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) (J : ℕ) :
    accum ι P Pd a (J + 1)
      = constHom (a J)⁻¹ • (1 : Matrix (ι (J + 1)) (ι (J + 1)) (Jet2 F))
        + P J * accum ι P Pd a J * Pd J := rfl

/-- `PF3` (`inv_tower_eq_propagator`). THE TOP PROPAGATOR OF A TOWER IN CLOSED FORM: every
operator of the tower is invertible at zero amplitude, and
`(H J)⁻¹ = A_J + Π_J (H 0)⁻¹ Πd_J`. -/
theorem inv_tower_eq_propagator (H : ∀ j, Matrix (ι j) (ι j) (Jet2 F))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) (ha : ∀ j, a j ≠ 0)
    (hH0 : det ((H 0).map Jet2.c0) ≠ 0)
    (hHa : ∀ j, det ((H j + constHom (a j) • (Pd j * P j)).map Jet2.c0) ≠ 0)
    (hstep : ∀ j, H (j + 1) = constHom (a j) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 F))
      - constHom (a j ^ 2) • (P j * (H j + constHom (a j) • (Pd j * P j))⁻¹ * Pd j))
    (J : ℕ) :
    det ((H J).map Jet2.c0) ≠ 0
      ∧ (H J)⁻¹ = accum ι P Pd a J + compP ι P J * (H 0)⁻¹ * compPd ι Pd J := by
  induction J with
  | zero =>
    refine ⟨hH0, ?_⟩
    rw [accum_zero, compP_zero, compPd_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  | succ J ih =>
    obtain ⟨hHJ, hinv⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [hstep J]
      exact det_c0_coarse_ne_zero (H J) (P J) (Pd J) (ha J) hHJ (hHa J)
    · rw [hstep J, inv_coarse_eq_propagator (H J) (P J) (Pd J) (ha J) hHJ (hHa J), hinv,
        accum_succ, compP_succ, compPd_succ, Matrix.mul_add, Matrix.add_mul, add_assoc]
      simp only [Matrix.mul_assoc]

/-- `PF3` (`logDetJet2_tower_of_bottom`). The telescope down a tower from the invertibility
of the bottom operator and of the rungs. -/
theorem logDetJet2_tower_of_bottom [CharZero F] (H : ∀ j, Matrix (ι j) (ι j) (Jet2 F))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 F))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 F)) (a : ℕ → F) (ha : ∀ j, a j ≠ 0)
    (hH0 : det ((H 0).map Jet2.c0) ≠ 0)
    (hHa : ∀ j, det ((H j + constHom (a j) • (Pd j * P j)).map Jet2.c0) ≠ 0)
    (hstep : ∀ j, H (j + 1) = constHom (a j) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 F))
      - constHom (a j ^ 2) • (P j * (H j + constHom (a j) • (Pd j * P j))⁻¹ * Pd j))
    (J : ℕ) :
    logDetJet2 (H 0)
      = ∑ j ∈ Finset.range J, logDetJet2 (H j + constHom (a j) • (Pd j * P j))
        + logDetJet2 (H J) :=
  logDetJet2_tower ι H P Pd a ha
    (fun j ↦ (inv_tower_eq_propagator ι H P Pd a ha hH0 hHa hstep j).1) hHa hstep J

end Tower

/-! ### The real part of the form of a complex matrix -/

/-- The squared norm of a complex vector. -/
def nsq {k : Type*} [Fintype k] (u : k → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

/-- The real part of the form of a complex square matrix: `Re (w† M w)`. -/
def reForm {n : Type*} [Fintype n] (M : Matrix n n ℂ) (w : n → ℂ) : ℝ :=
  (star w ⬝ᵥ M *ᵥ w).re

/-- The real part of the form is positive at every nonzero vector. -/
def PosRe {n : Type*} [Fintype n] (M : Matrix n n ℂ) : Prop :=
  ∀ w : n → ℂ, w ≠ 0 → 0 < reForm M w

theorem re_star_mul_self (z : ℂ) : (star z * z).re = Complex.normSq z := by
  have h : star z * z = ((Complex.normSq z : ℝ) : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [h, Complex.ofReal_re]

theorem re_star_dotProduct_self {k : Type*} [Fintype k] (u : k → ℂ) :
    (star u ⬝ᵥ u).re = nsq u := by
  unfold nsq
  rw [dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ re_star_mul_self (u i)

/-- The real part of `x† y` is the real part of `y† x`. -/
theorem re_star_dotProduct_comm {k : Type*} [Fintype k] (x y : k → ℂ) :
    (star x ⬝ᵥ y).re = (star y ⬝ᵥ x).re := by
  rw [dotProduct, dotProduct, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (star (x i) * y i).re = (star (y i) * x i).re
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The adjoint: `v† (P† r) = (P v)† r`. -/
theorem star_dotProduct_conjTranspose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℂ) (v : n → ℂ) (r : m → ℂ) :
    star v ⬝ᵥ (Pᴴ *ᵥ r) = star (P *ᵥ v) ⬝ᵥ r := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem nsq_nonneg {k : Type*} [Fintype k] (u : k → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem nsq_pos {k : Type*} [Fintype k] {u : k → ℂ} (hu : u ≠ 0) : 0 < nsq u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- `PF4` (`nsq_add_le`). The weighted inequality of two vectors:
`α β ‖x + y‖² ≤ (α + β) (α ‖x‖² + β ‖y‖²)`. -/
theorem nsq_add_le {k : Type*} [Fintype k] (x y : k → ℂ) (α β : ℝ) :
    α * β * nsq (x + y) ≤ (α + β) * (α * nsq x + β * nsq y) := by
  have key : ∀ i, α * β * Complex.normSq (x i + y i)
      ≤ (α + β) * (α * Complex.normSq (x i) + β * Complex.normSq (y i)) := by
    intro i
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (α * (x i).re - β * (y i).re),
      sq_nonneg (α * (x i).im - β * (y i).im)]
  calc α * β * nsq (x + y) = ∑ i, α * β * Complex.normSq (x i + y i) := by
        simp only [nsq, Finset.mul_sum, Pi.add_apply]
    _ ≤ ∑ i, (α + β) * (α * Complex.normSq (x i) + β * Complex.normSq (y i)) :=
        Finset.sum_le_sum fun i _ ↦ key i
    _ = (α + β) * (α * nsq x + β * nsq y) := by
        unfold nsq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]

theorem reForm_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (w : n → ℂ) :
    reForm (A + B) w = reForm A w + reForm B w := by
  unfold reForm
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

/-- `PF4` (`reForm_smul_conjTranspose_mul`). The form of `a P† P` is `a ‖P w‖²`. -/
theorem reForm_smul_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix m n ℂ) (a : ℝ) (w : n → ℂ) :
    reForm ((a : ℂ) • (Pᴴ * P)) w = a * nsq (P *ᵥ w) := by
  unfold reForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec, Complex.re_ofReal_mul, re_star_dotProduct_self]

theorem reForm_nonneg_of_posRe {n : Type*} [Fintype n] {M : Matrix n n ℂ} (h : PosRe M)
    (v : n → ℂ) : 0 ≤ reForm M v := by
  by_cases hv : v = 0
  · rw [hv]
    simp [reForm]
  · exact (h v hv).le

/-- `PF4` (`det_ne_zero_of_posRe`). A matrix whose form has positive real part has a nonzero
determinant. -/
theorem det_ne_zero_of_posRe {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ}
    (h : PosRe M) : M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h1 := h v hv
  unfold reForm at h1
  rw [hMv, dotProduct_zero, Complex.zero_re] at h1
  exact lt_irrefl _ h1

/-- `PF4` (`posRe_add_smul`). The rung's operator has positive real form when the fine
operator has. -/
theorem posRe_add_smul {m n : Type*} [Fintype m] [Fintype n] (H : Matrix n n ℂ)
    (P : Matrix m n ℂ) {a : ℝ} (ha : 0 ≤ a) (h : PosRe H) :
    PosRe (H + (a : ℂ) • (Pᴴ * P)) := by
  intro w hw
  rw [reForm_add, reForm_smul_conjTranspose_mul]
  have h1 := h w hw
  have h2 := mul_nonneg ha (nsq_nonneg (P *ᵥ w))
  linarith

/-! ### The form of the coarse operator -/

/-- The rung's operator at zero amplitude: `H + a P† P`. -/
def rungOp {m n : Type*} [Fintype m] (H : Matrix n n ℂ) (P : Matrix m n ℂ) (a : ℝ) :
    Matrix n n ℂ :=
  H + (a : ℂ) • (Pᴴ * P)

/-- The operator the coarse fluctuations are left with, at zero amplitude:
`a · 1 − a² P (H + a P† P)⁻¹ P†`. -/
noncomputable def coarseOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H : Matrix n n ℂ) (P : Matrix m n ℂ) (a : ℝ) : Matrix m m ℂ :=
  (a : ℂ) • (1 : Matrix m m ℂ) - (a : ℂ) ^ 2 • (P * (rungOp H P a)⁻¹ * Pᴴ)

/-- The minimiser of the fine form with the penalty at the coarse field `w`:
`v = a (H + a P† P)⁻¹ P† w`. -/
noncomputable def schurMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (P : Matrix m n ℂ) (a : ℝ) (w : m → ℂ) : n → ℂ :=
  (a : ℂ) • ((rungOp H P a)⁻¹ *ᵥ (Pᴴ *ᵥ w))

/-- `PF5` (`rungOp_mulVec_schurMin`). `K v = a P† w`. -/
theorem rungOp_mulVec_schurMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ} (hK : (rungOp H P a).det ≠ 0)
    (w : m → ℂ) :
    rungOp H P a *ᵥ schurMin H P a w = (a : ℂ) • (Pᴴ *ᵥ w) := by
  unfold schurMin
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK), Matrix.one_mulVec]

/-- `PF5` (`coarseOp_mulVec`). `S w = a (w − P v)`. -/
theorem coarseOp_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) (a : ℝ) (w : m → ℂ) :
    coarseOp H P a *ᵥ w = (a : ℂ) • (w - P *ᵥ schurMin H P a w) := by
  unfold coarseOp schurMin
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, smul_sub, Matrix.mulVec_smul, smul_smul,
    pow_two]

/-- `PF5` (`mulVec_schurMin`). `H v = a P† (w − P v)`. -/
theorem mulVec_schurMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ} (hK : (rungOp H P a).det ≠ 0)
    (w : m → ℂ) :
    H *ᵥ schurMin H P a w = (a : ℂ) • (Pᴴ *ᵥ (w - P *ᵥ schurMin H P a w)) := by
  have hKv := rungOp_mulVec_schurMin H P hK w
  have hKv' : rungOp H P a *ᵥ schurMin H P a w
      = H *ᵥ schurMin H P a w + (a : ℂ) • (Pᴴ *ᵥ (P *ᵥ schurMin H P a w)) := by
    unfold rungOp
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub, smul_sub, ← hKv, hKv']
  abel

/-- `PF5` (`schur_form_aux`). From `H v = a P† (w − P v)` and `S w = a (w − P v)`:
`w† S w = v† H v + a (w − P v)† (w − P v)`. -/
theorem schur_form_aux {m n : Type*} [Fintype m] [Fintype n] (H : Matrix n n ℂ)
    (P : Matrix m n ℂ) (a : ℂ) (S : Matrix m m ℂ) (w : m → ℂ) (v : n → ℂ)
    (hHv : H *ᵥ v = a • (Pᴴ *ᵥ (w - P *ᵥ v))) (hSw : S *ᵥ w = a • (w - P *ᵥ v)) :
    star w ⬝ᵥ (S *ᵥ w)
      = star v ⬝ᵥ (H *ᵥ v) + a * (star (w - P *ᵥ v) ⬝ᵥ (w - P *ᵥ v)) := by
  have e : P *ᵥ v + (w - P *ᵥ v) = w := by abel
  rw [hSw, hHv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    star_dotProduct_conjTranspose_mulVec, ← mul_add, ← add_dotProduct, ← star_add, e]

/-- `PF5` (`reForm_coarseOp`). THE FORM OF THE COARSE OPERATOR IS THE FORM OF THE FINE
OPERATOR AT THE MINIMISER PLUS THE PENALTY:
`Re (w† S w) = Re (v† H v) + a ‖w − P v‖²`. -/
theorem reForm_coarseOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ}
    (hK : (rungOp H P a).det ≠ 0) (w : m → ℂ) :
    reForm (coarseOp H P a) w
      = reForm H (schurMin H P a w) + a * nsq (w - P *ᵥ schurMin H P a w) := by
  unfold reForm
  rw [schur_form_aux H P (a : ℂ) (coarseOp H P a) w (schurMin H P a w)
    (mulVec_schurMin H P hK w) (coarseOp_mulVec H P a w), Complex.add_re,
    Complex.re_ofReal_mul, re_star_dotProduct_self]

/-- `PF5` (`posRe_coarseOp`). The operator the coarse fluctuations are left with has positive
real form when the fine operator has and the sharpness is positive. -/
theorem posRe_coarseOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ} (ha : 0 < a)
    (h : PosRe H) : PosRe (coarseOp H P a) := by
  have hK : (rungOp H P a).det ≠ 0 := det_ne_zero_of_posRe (posRe_add_smul H P ha.le h)
  intro w hw
  rw [reForm_coarseOp H P hK w]
  by_cases hv : schurMin H P a w = 0
  · have h0 : reForm H (0 : n → ℂ) = 0 := by simp [reForm]
    rw [hv, Matrix.mulVec_zero, sub_zero, h0, zero_add]
    exact mul_pos ha (nsq_pos hw)
  · have h1 := h _ hv
    have h2 := mul_nonneg ha.le (nsq_nonneg (w - P *ᵥ schurMin H P a w))
    linarith

/-! ### The ceiling and the floor of the coarse operator -/

/-- `PF6` (`reForm_rungOp_schurMin`). `Re (v† K v) = a Re (w† P v)`. -/
theorem reForm_rungOp_schurMin {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ} (hK : (rungOp H P a).det ≠ 0)
    (w : m → ℂ) :
    reForm (rungOp H P a) (schurMin H P a w)
      = a * (star w ⬝ᵥ (P *ᵥ schurMin H P a w)).re := by
  have hKv := rungOp_mulVec_schurMin H P hK w
  have hadj : star (Pᴴ *ᵥ w) ⬝ᵥ schurMin H P a w
      = star w ⬝ᵥ (P *ᵥ schurMin H P a w) := by
    have h := star_dotProduct_conjTranspose_mulVec Pᴴ w (schurMin H P a w)
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h.symm
  have hs : star ((a : ℝ) : ℂ) = ((a : ℝ) : ℂ) := Complex.conj_ofReal a
  unfold reForm
  rw [re_star_dotProduct_comm, hKv, star_smul, smul_dotProduct, smul_eq_mul, hadj, hs,
    Complex.re_ofReal_mul]

/-- `PF6` (`reForm_coarseOp_eq_sub`). `Re (w† S w) = a ‖w‖² − Re (v† K v)`. -/
theorem reForm_coarseOp_eq_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ}
    (hK : (rungOp H P a).det ≠ 0) (w : m → ℂ) :
    reForm (coarseOp H P a) w
      = a * nsq w - reForm (rungOp H P a) (schurMin H P a w) := by
  rw [reForm_rungOp_schurMin H P hK w]
  unfold reForm
  rw [coarseOp_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dotProduct_sub,
    Complex.sub_re, re_star_dotProduct_self]
  ring

/-- `PF6` (`reForm_coarseOp_le`). THE CEILING: `Re (w† S w) ≤ a ‖w‖²`. -/
theorem reForm_coarseOp_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a : ℝ} (ha : 0 ≤ a)
    (h : PosRe H) (w : m → ℂ) :
    reForm (coarseOp H P a) w ≤ a * nsq w := by
  have hKpos : PosRe (rungOp H P a) := posRe_add_smul H P ha h
  have hK : (rungOp H P a).det ≠ 0 := det_ne_zero_of_posRe hKpos
  rw [reForm_coarseOp_eq_sub H P hK w]
  have h1 := reForm_nonneg_of_posRe hKpos (schurMin H P a w)
  linarith

/-- `PF6` (`reForm_coarseOp_ge`). THE FLOOR: where `c ‖v‖² ≤ Re (v† H v)` and
`‖P v‖² ≤ p ‖v‖²` at every `v`, `a c / (c + a p) ‖w‖² ≤ Re (w† S w)`. -/
theorem reForm_coarseOp_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (H : Matrix n n ℂ) (P : Matrix m n ℂ) {a c p : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hp : 0 < p) (hH : ∀ v : n → ℂ, c * nsq v ≤ reForm H v)
    (hP : ∀ v : n → ℂ, nsq (P *ᵥ v) ≤ p * nsq v) (hK : (rungOp H P a).det ≠ 0)
    (w : m → ℂ) :
    a * c / (c + a * p) * nsq w ≤ reForm (coarseOp H P a) w := by
  have hq : 0 < c + a * p := by positivity
  have h1 := nsq_add_le (w - P *ᵥ schurMin H P a w) (P *ᵥ schurMin H P a w) (a * p) c
  rw [sub_add_cancel] at h1
  have h2 := hH (schurMin H P a w)
  have h3 := hP (schurMin H P a w)
  have hA : c * nsq (P *ᵥ schurMin H P a w) ≤ p * reForm H (schurMin H P a w) := by
    calc c * nsq (P *ᵥ schurMin H P a w) ≤ c * (p * nsq (schurMin H P a w)) :=
          mul_le_mul_of_nonneg_left h3 hc.le
      _ = p * (c * nsq (schurMin H P a w)) := by ring
      _ ≤ p * reForm H (schurMin H P a w) := mul_le_mul_of_nonneg_left h2 hp.le
  have hB : a * p * c * nsq w
      ≤ (a * p + c) * (p * (a * nsq (w - P *ᵥ schurMin H P a w)
          + reForm H (schurMin H P a w))) := by
    calc a * p * c * nsq w
        ≤ (a * p + c) * (a * p * nsq (w - P *ᵥ schurMin H P a w)
            + c * nsq (P *ᵥ schurMin H P a w)) := h1
      _ ≤ (a * p + c) * (a * p * nsq (w - P *ᵥ schurMin H P a w)
            + p * reForm H (schurMin H P a w)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = (a * p + c) * (p * (a * nsq (w - P *ᵥ schurMin H P a w)
            + reForm H (schurMin H P a w))) := by ring
  have hC : a * c * nsq w
      ≤ (c + a * p) * (reForm H (schurMin H P a w)
          + a * nsq (w - P *ᵥ schurMin H P a w)) := by
    have hD : p * (a * c * nsq w)
        ≤ p * ((c + a * p) * (reForm H (schurMin H P a w)
            + a * nsq (w - P *ᵥ schurMin H P a w))) := by
      calc p * (a * c * nsq w) = a * p * c * nsq w := by ring
        _ ≤ (a * p + c) * (p * (a * nsq (w - P *ᵥ schurMin H P a w)
              + reForm H (schurMin H P a w))) := hB
        _ = p * ((c + a * p) * (reForm H (schurMin H P a w)
              + a * nsq (w - P *ᵥ schurMin H P a w))) := by ring
    exact le_of_mul_le_mul_left hD hp
  rw [reForm_coarseOp H P hK w, div_mul_eq_mul_div, div_le_iff₀ hq]
  calc a * c * nsq w
      ≤ (c + a * p) * (reForm H (schurMin H P a w)
          + a * nsq (w - P *ᵥ schurMin H P a w)) := hC
    _ = (reForm H (schurMin H P a w) + a * nsq (w - P *ᵥ schurMin H P a w))
          * (c + a * p) := by ring

/-! ### The telescope down a tower from the bottom operator alone -/

theorem map_c0_add {κ κ' : Type*} {F : Type*} [Field F] (A B : Matrix κ κ' (Jet2 F)) :
    (A + B).map Jet2.c0 = A.map Jet2.c0 + B.map Jet2.c0 := by
  ext i j
  simp

theorem map_c0_sub {κ κ' : Type*} {F : Type*} [Field F] (A B : Matrix κ κ' (Jet2 F)) :
    (A - B).map Jet2.c0 = A.map Jet2.c0 - B.map Jet2.c0 := by
  ext i j
  simp

theorem map_c0_mul {κ κ' κ'' : Type*} [Fintype κ'] {F : Type*} [Field F]
    (A : Matrix κ κ' (Jet2 F)) (B : Matrix κ' κ'' (Jet2 F)) :
    (A * B).map Jet2.c0 = A.map Jet2.c0 * B.map Jet2.c0 :=
  Matrix.map_mul (f := c0Hom)

/-- `PF7` (`map_c0_inv`). The value at zero amplitude of the inverse is the inverse of the
value at zero amplitude. -/
theorem map_c0_inv {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (M : Matrix n n (Jet2 F)) (h : det (M.map Jet2.c0) ≠ 0) :
    (M⁻¹).map Jet2.c0 = (M.map Jet2.c0)⁻¹ := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_det_of_c0 M h)
  have h2 : M.map Jet2.c0 * (M⁻¹).map Jet2.c0 = 1 := by
    rw [← map_c0_mul, hmul, map_c0_one]
  exact (Matrix.inv_eq_right_inv h2).symm

/-- `PF7` (`map_c0_rung`). The rung's operator at zero amplitude. -/
theorem map_c0_rung {m n : Type*} [Fintype m] (H : Matrix n n (Jet2 ℂ))
    (P : Matrix m n (Jet2 ℂ)) (Pd : Matrix n m (Jet2 ℂ)) (a : ℝ)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ) :
    (H + constHom ((a : ℝ) : ℂ) • (Pd * P)).map Jet2.c0
      = rungOp (H.map Jet2.c0) (P.map Jet2.c0) a := by
  unfold rungOp
  rw [map_c0_add, map_c0_constHom_smul, map_c0_mul, hPd]

/-- `PF7` (`map_c0_coarse`). The operator the coarse fluctuations are left with, at zero
amplitude. -/
theorem map_c0_coarse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H : Matrix n n (Jet2 ℂ)) (P : Matrix m n (Jet2 ℂ)) (Pd : Matrix n m (Jet2 ℂ)) (a : ℝ)
    (hPd : Pd.map Jet2.c0 = (P.map Jet2.c0)ᴴ)
    (hK : det ((H + constHom ((a : ℝ) : ℂ) • (Pd * P)).map Jet2.c0) ≠ 0) :
    (constHom ((a : ℝ) : ℂ) • (1 : Matrix m m (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (P * (H + constHom ((a : ℝ) : ℂ) • (Pd * P))⁻¹ * Pd)).map Jet2.c0
      = coarseOp (H.map Jet2.c0) (P.map Jet2.c0) a := by
  unfold coarseOp
  rw [map_c0_sub, map_c0_constHom_smul, map_c0_one, map_c0_constHom_smul, map_c0_mul,
    map_c0_mul, map_c0_inv _ hK, map_c0_rung H P Pd a hPd, hPd]

section ComplexTower

variable (ι : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

/-- `PF7` (`posRe_tower`). Every operator of the tower has positive real form at zero
amplitude. -/
theorem posRe_tower (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (h0 : PosRe ((H 0).map Jet2.c0))
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (j : ℕ) : PosRe ((H j).map Jet2.c0) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hK : PosRe (rungOp ((H j).map Jet2.c0) ((P j).map Jet2.c0) (a j)) :=
      posRe_add_smul _ _ (ha j).le ih
    have hKdet : det ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) ≠ 0 := by
      rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
      exact det_ne_zero_of_posRe hK
    rw [hstep j, map_c0_coarse (H j) (P j) (Pd j) (a j) (hPd j) hKdet]
    exact posRe_coarseOp _ _ (ha j) ih

/-- `PF7` (`logDetJet2_tower_of_posRe`). THE TELESCOPE DOWN A TOWER FROM THE BOTTOM OPERATOR
ALONE: with the map back the conjugate transpose of the map at zero amplitude, positive
sharpnesses and a bottom operator of positive real form at zero amplitude, the second-order
coefficient of the bottom operator is the sum of the rungs' numbers plus the coefficient of
the operator at the top. -/
theorem logDetJet2_tower_of_posRe (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (h0 : PosRe ((H 0).map Jet2.c0))
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (J : ℕ) :
    logDetJet2 (H 0)
      = ∑ j ∈ Finset.range J,
          logDetJet2 (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))
        + logDetJet2 (H J) := by
  have hpos := posRe_tower ι H P Pd a ha hPd h0 hstep
  have hHa : ∀ j, det ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) ≠ 0 := by
    intro j
    rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
    exact det_ne_zero_of_posRe (posRe_add_smul _ _ (ha j).le (hpos j))
  exact logDetJet2_tower ι H P Pd (fun j ↦ ((a j : ℝ) : ℂ))
    (fun j ↦ Complex.ofReal_ne_zero.mpr (ha j).ne')
    (fun j ↦ det_ne_zero_of_posRe (hpos j)) hHa hstep J

/-- `PF7` (`inv_tower_eq_propagator_of_posRe`). The closed form of the top propagator from
the bottom operator alone. -/
theorem inv_tower_eq_propagator_of_posRe (H : ∀ j, Matrix (ι j) (ι j) (Jet2 ℂ))
    (P : ∀ j, Matrix (ι (j + 1)) (ι j) (Jet2 ℂ))
    (Pd : ∀ j, Matrix (ι j) (ι (j + 1)) (Jet2 ℂ)) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (hPd : ∀ j, (Pd j).map Jet2.c0 = ((P j).map Jet2.c0)ᴴ)
    (h0 : PosRe ((H 0).map Jet2.c0))
    (hstep : ∀ j, H (j + 1)
      = constHom ((a j : ℝ) : ℂ) • (1 : Matrix (ι (j + 1)) (ι (j + 1)) (Jet2 ℂ))
        - constHom (((a j : ℝ) : ℂ) ^ 2)
          • (P j * (H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j))⁻¹ * Pd j))
    (J : ℕ) :
    (H J)⁻¹ = accum ι P Pd (fun j ↦ ((a j : ℝ) : ℂ)) J
      + compP ι P J * (H 0)⁻¹ * compPd ι Pd J := by
  have hpos := posRe_tower ι H P Pd a ha hPd h0 hstep
  have hHa : ∀ j, det ((H j + constHom ((a j : ℝ) : ℂ) • (Pd j * P j)).map Jet2.c0) ≠ 0 := by
    intro j
    rw [map_c0_rung (H j) (P j) (Pd j) (a j) (hPd j)]
    exact det_ne_zero_of_posRe (posRe_add_smul _ _ (ha j).le (hpos j))
  exact (inv_tower_eq_propagator ι H P Pd (fun j ↦ ((a j : ℝ) : ℂ))
    (fun j ↦ Complex.ofReal_ne_zero.mpr (ha j).ne') (det_ne_zero_of_posRe h0) hHa hstep J).2

end ComplexTower

end Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
