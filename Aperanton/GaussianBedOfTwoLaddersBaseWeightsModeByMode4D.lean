/-
  Aperanton.GaussianBedOfTwoLaddersBaseWeightsModeByMode4D
  The bed of Task B3, Step 1, compiled on one-mode Gaussian ladders with whole-line integrals: the
  base weight of an r-rung ladder is the Gaussian of the precision P with 1/P = 1/p + the sum of
  the inverse sharpnesses, of the mass of the fine weight; with kernels tied to the coupling the
  two ladders' base precisions differ by (kappa' - kappa) times ONE form (the base form of the
  longer ladder) less the top rung's term kappa G1 G2 / alpha_r, so the base weight orders the two
  ladders from kappa (1 + G1/alpha_r) on and not from kappa; the defects read on the base weights
  agree at equal couplings whatever the ladder, and between two couplings they differ by half the
  excess of the modes of the full box over those of the two half boxes times log kappa' - log
  kappa; the base form of one rung on a lattice mode is the library's schurModeForm4D.
-/
import Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D

set_option linter.style.header false

/-!
# The Gaussian bed of the two ladders: the base weights mode by mode

Step 1 of Task B3 of the plan of the seven statements. On one mode a fine Gaussian weight of
the precision `p` passes a rung, an integral against the Gaussian kernel of the sharpness `a`,
and leaves the coarse mode with the precision `p a / (p + a)`, the parallel sum
(`integral_exp_mul_gaussianKernel`). A ladder of `r` rungs leaves the base mode with the
precision `P`, `1 / P = 1 / p + ∑ j, 1 / α j` (`inv_ladderPrecision`), and with kernels of
total mass one its base weight is `√(P / p) exp (-(P / 2) y ^ 2)` (`ladderWeight_eq`), of the
mass `√(2 π / p)` of the fine weight (`integral_ladderWeight`).

THE TWO LADDERS. With the kernels tied to the coupling (the rung `j` at the sharpness
`κ α j`, the fine precision `κ lam` on a mode of the eigenvalue `lam`) the base precision is
`κ G`, `G` the base form at the unit coupling (`tiedLadderWeight_eq`). The ladder of `r + 1`
rungs from the coupling `κ'` and the ladder of `r` rungs from `κ` that shares its `r` lower
rungs have the base forms `G₂ = G₁ α r / (G₁ + α r)` and `G₁` (`ladderPrecision_add_top`), and
`κ' G₂ - κ G₁ = (κ' - κ) G₂ - κ G₁ G₂ / α r` (`twoLadder_basePrecision_sub`): the logarithm of
the ratio of the two base weights (`twoLadder_baseWeight_ratio`) is `-(κ' - κ)` times ONE
form, the base form of the longer ladder, PLUS the term of the top rung. The base weight
orders the two ladders from the coupling `κ (1 + G₁ / α r)` on, mode by mode, and not from
`κ` (`twoLadder_basePrecision_le_iff`); the shift is below `α 0 / α r`
(`twoLadder_shift_lt`), which is `4 ^ (-r)` for sharpnesses that grow by the factor `4` per
rung away from the base (`dyadic_shift_lt`).

THE DEFECTS. The kernels have total mass one, so the partition function read on the base
weights is the one of the fine weights whatever the ladder: at one coupling the defects of
any two ladders agree (`ladderDefect_eq_of_ladders`), and between two couplings they differ
by half the excess of the modes of the full box over those of the two half boxes times
`log κ' - log κ` (`ladderDefect_sub`): `Δ₂ = 0` on the Gaussian model.

THE FORM OF THE LIBRARY. The base form of one rung at the sharpness `a_ker` on a mode of the
lattice Maxwell eigenvalue is `schurModeForm4D a_ker k` (`tied_oneRung_basePrecision`); on a
rough mode, of an eigenvalue at least `a_ker`, it lies in `[a_ker / 2, a_ker)`
(`schurModeForm4D_rough`).
-/

namespace Aperanton.GaussianBedOfTwoLaddersBaseWeightsModeByMode4D

open Aperanton.IntegratedSliceStiffnessFormAndCubicRemainder4D
  (schurModeForm4D latticeMaxwellModeEigenvalue4D)

/-- The Gaussian kernel of the sharpness `a` on one mode, of total mass one. -/
noncomputable def modeKernel (a u : ℝ) : ℝ :=
  Real.sqrt (a / (2 * Real.pi)) * Real.exp (-(a / 2) * u ^ 2)

/-- The precision one rung of the sharpness `a` leaves on the coarse mode: the parallel
sum. -/
noncomputable def rungPrecision (p a : ℝ) : ℝ := p * a / (p + a)

/-- The precision of the base mode after `r` rungs from the fine precision `p`. The rung
`j` has the sharpness `α j`; the rung `0` is the one nearest the base, the rung `r - 1` is
the top one. -/
noncomputable def ladderPrecision (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => p
  | r + 1, α => rungPrecision (ladderPrecision p r fun j => α (j + 1)) (α 0)

/-- The base weight of the ladder on one mode: the fine weight `exp (-(p / 2) x ^ 2)`
carried through `r` rungs, each an integral against the kernel of its sharpness. -/
noncomputable def ladderWeight (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, x => Real.exp (-(p / 2) * x ^ 2)
  | r + 1, α, y =>
    ∫ x : ℝ, ladderWeight p r (fun j => α (j + 1)) x * modeKernel (α 0) (y - x)

/-- The base weight on one mode of the ladder run from the coupling `κ` with the kernels
tied to the coupling: the rung `j` at the sharpness `κ α j`, on a mode of the eigenvalue
`lam`, of the fine precision `κ lam`. -/
noncomputable def tiedLadderWeight (κ lam : ℝ) (r : ℕ) (α : ℕ → ℝ) (y : ℝ) : ℝ :=
  ladderWeight (κ * lam) r (fun j => κ * α j) y

/-- The logarithm of the partition function of the base weights of a ladder over a finite
family of independent modes of the eigenvalues `lam k`: the sum of the logarithms of the
masses of the modes. -/
noncomputable def ladderLogPartition {ι : Type*} [Fintype ι] (κ : ℝ) (lam : ι → ℝ) (r : ℕ)
    (α : ℕ → ℝ) : ℝ :=
  ∑ k, Real.log (∫ y : ℝ, tiedLadderWeight κ (lam k) r α y)

/-- The swap defect of the Gaussian model read on the base weights of a ladder: twice the
logarithm of the partition function over the modes of the half box less the one over the
modes of the full box. -/
noncomputable def ladderDefect {ιh ιf : Type*} [Fintype ιh] [Fintype ιf] (κ : ℝ)
    (lamh : ιh → ℝ) (lamf : ιf → ℝ) (r : ℕ) (α : ℕ → ℝ) : ℝ :=
  2 * ladderLogPartition κ lamh r α - ladderLogPartition κ lamf r α

/-- **One rung on one mode.** The Gaussian weight of the precision `p` against the kernel
exponent of the sharpness `a` at the coarse value `y`: the completed square. -/
theorem integral_exp_mul_gaussianKernel {p a : ℝ} (hpa : 0 < p + a) (y : ℝ) :
    (∫ x : ℝ, Real.exp (-(p / 2) * x ^ 2) * Real.exp (-(a / 2) * (y - x) ^ 2)) =
      Real.sqrt (2 * Real.pi / (p + a)) * Real.exp (-(p * a / (p + a) / 2) * y ^ 2) := by
  have hi : (p + a) * (p + a)⁻¹ = 1 := mul_inv_cancel₀ hpa.ne'
  have key : ∀ x : ℝ,
      Real.exp (-(p / 2) * x ^ 2) * Real.exp (-(a / 2) * (y - x) ^ 2) =
        Real.exp (-(p * a / (p + a) / 2) * y ^ 2) *
          Real.exp (-((p + a) / 2) * (x - a * y / (p + a)) ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination (-(a * x * y) + a * y ^ 2 / 2 * (1 + a * (p + a)⁻¹)) * hi
  have h1 : (∫ x : ℝ, Real.exp (-(p / 2) * x ^ 2) * Real.exp (-(a / 2) * (y - x) ^ 2)) =
      ∫ x : ℝ, Real.exp (-(p * a / (p + a) / 2) * y ^ 2) *
        Real.exp (-((p + a) / 2) * (x - a * y / (p + a)) ^ 2) :=
    congrArg (fun f : ℝ → ℝ => ∫ x : ℝ, f x) (funext key)
  have hshift : (∫ x : ℝ, Real.exp (-((p + a) / 2) * (x - a * y / (p + a)) ^ 2)) =
      ∫ x : ℝ, Real.exp (-((p + a) / 2) * x ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self
      (fun x : ℝ => Real.exp (-((p + a) / 2) * x ^ 2)) (a * y / (p + a))
  have h2 : Real.pi / ((p + a) / 2) = 2 * Real.pi / (p + a) := by
    rw [div_div_eq_mul_div, mul_comm Real.pi 2]
  rw [h1, MeasureTheory.integral_const_mul, hshift, integral_gaussian, h2]
  exact mul_comm _ _

/-- The parallel sum of two positive precisions is positive. -/
theorem rungPrecision_pos {p a : ℝ} (hp : 0 < p) (ha : 0 < a) : 0 < rungPrecision p a := by
  unfold rungPrecision
  exact div_pos (mul_pos hp ha) (add_pos hp ha)

/-- The inverse of the parallel sum is the sum of the inverses. -/
theorem inv_rungPrecision {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (rungPrecision p a)⁻¹ = p⁻¹ + a⁻¹ := by
  have hp' : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  unfold rungPrecision
  rw [inv_div]
  linear_combination a⁻¹ * hp' + p⁻¹ * ha'

/-- One rung is homogeneous of degree one: a common factor of the precision and of the
sharpness is a factor of the parallel sum. -/
theorem rungPrecision_mul (κ p a : ℝ) (hκ : κ ≠ 0) :
    rungPrecision (κ * p) (κ * a) = κ * rungPrecision p a := by
  have hnum : κ * p * (κ * a) = κ * (κ * (p * a)) := by ring
  unfold rungPrecision
  rw [hnum, ← mul_add, mul_div_mul_left _ _ hκ, mul_div_assoc]

/-- The parallel sum is below the sharpness of the rung. -/
theorem rungPrecision_lt_right {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    rungPrecision p a < a := by
  have hs : (p + a) * (p + a)⁻¹ = 1 := mul_inv_cancel₀ (add_pos hp ha).ne'
  have hpos : 0 < a * a * (p + a)⁻¹ :=
    mul_pos (mul_pos ha ha) (inv_pos.mpr (add_pos hp ha))
  have hid : a - rungPrecision p a = a * a * (p + a)⁻¹ := by
    unfold rungPrecision
    linear_combination (-a) * hs
  linarith

/-- On a rough mode, of a precision at least the sharpness, the parallel sum is at least
half the sharpness. -/
theorem half_le_rungPrecision {p a : ℝ} (ha : 0 < a) (hpa : a ≤ p) :
    a / 2 ≤ rungPrecision p a := by
  have hp : 0 < p := lt_of_lt_of_le ha hpa
  have hs : (p + a) * (p + a)⁻¹ = 1 := mul_inv_cancel₀ (add_pos hp ha).ne'
  have hnn : 0 ≤ a * (p - a) * (p + a)⁻¹ / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hpa))
      (inv_nonneg.mpr (add_pos hp ha).le)) (by norm_num)
  have hid : rungPrecision p a - a / 2 = a * (p - a) * (p + a)⁻¹ / 2 := by
    unfold rungPrecision
    linear_combination (a / 2) * hs
  linarith

/-- The parallel sum takes from a precision the product of the two over the sharpness. -/
theorem sub_rungPrecision {G a : ℝ} (hG : 0 < G) (ha : 0 < a) :
    G - rungPrecision G a = G * rungPrecision G a / a := by
  have hs : (G + a) * (G + a)⁻¹ = 1 := mul_inv_cancel₀ (add_pos hG ha).ne'
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  unfold rungPrecision
  linear_combination (-G) * hs + (-(G ^ 2 * (G + a)⁻¹)) * ha'

/-- No rung: the base precision is the fine one. -/
theorem ladderPrecision_zero (p : ℝ) (α : ℕ → ℝ) : ladderPrecision p 0 α = p := rfl

/-- One more rung at the base: the parallel sum with its sharpness. -/
theorem ladderPrecision_succ (p : ℝ) (r : ℕ) (α : ℕ → ℝ) :
    ladderPrecision p (r + 1) α =
      rungPrecision (ladderPrecision p r fun j => α (j + 1)) (α 0) := rfl

/-- The ladder of one rung: the parallel sum of the fine precision with the sharpness. -/
theorem ladderPrecision_one (p : ℝ) (α : ℕ → ℝ) :
    ladderPrecision p 1 α = rungPrecision p (α 0) := rfl

/-- The base precision of a ladder with positive sharpnesses is positive. -/
theorem ladderPrecision_pos {p : ℝ} (hp : 0 < p) :
    ∀ (r : ℕ) (α : ℕ → ℝ), (∀ j < r, 0 < α j) → 0 < ladderPrecision p r α := by
  intro r
  induction r with
  | zero =>
    intro _ _
    exact hp
  | succ r ih =>
    intro α hα
    rw [ladderPrecision_succ]
    exact rungPrecision_pos (ih _ fun j hj => hα (j + 1) (Nat.succ_lt_succ hj))
      (hα 0 (Nat.succ_pos r))

/-- **The base precision of a ladder.** Its inverse is the inverse of the fine precision
plus the sum of the inverses of the sharpnesses of the rungs. -/
theorem inv_ladderPrecision {p : ℝ} (hp : 0 < p) :
    ∀ (r : ℕ) (α : ℕ → ℝ), (∀ j < r, 0 < α j) →
      (ladderPrecision p r α)⁻¹ = p⁻¹ + ∑ j ∈ Finset.range r, (α j)⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro α _
    rw [ladderPrecision_zero, Finset.sum_range_zero, add_zero]
  | succ r ih =>
    intro α hα
    have hα' : ∀ j < r, 0 < α (j + 1) := fun j hj => hα (j + 1) (Nat.succ_lt_succ hj)
    rw [ladderPrecision_succ, inv_rungPrecision (ladderPrecision_pos hp r _ hα')
      (hα 0 (Nat.succ_pos r)), ih _ hα', Finset.sum_range_succ']
    ring

/-- The base precision is homogeneous of degree one in the fine precision and the
sharpnesses together: kernels tied to the coupling give a base precision tied to it. -/
theorem ladderPrecision_mul {κ : ℝ} (hκ : κ ≠ 0) (p : ℝ) :
    ∀ (r : ℕ) (α : ℕ → ℝ),
      ladderPrecision (κ * p) r (fun j => κ * α j) = κ * ladderPrecision p r α := by
  intro r
  induction r with
  | zero =>
    intro _
    rfl
  | succ r ih =>
    intro α
    rw [ladderPrecision_succ, ladderPrecision_succ, ih fun j => α (j + 1),
      rungPrecision_mul _ _ _ hκ]

/-- The base precision of a ladder is below the sharpness of its rung nearest the base. -/
theorem ladderPrecision_succ_lt {p : ℝ} (hp : 0 < p) (r : ℕ) (α : ℕ → ℝ)
    (hα : ∀ j < r + 1, 0 < α j) : ladderPrecision p (r + 1) α < α 0 := by
  rw [ladderPrecision_succ]
  exact rungPrecision_lt_right
    (ladderPrecision_pos hp r _ fun j hj => hα (j + 1) (Nat.succ_lt_succ hj))
    (hα 0 (Nat.succ_pos r))

/-- **One more rung at the top.** With the same sharpnesses below, the base form of the
ladder of `r + 1` rungs is the parallel sum of the base form of the ladder of `r` rungs with
the sharpness of the top rung. -/
theorem ladderPrecision_add_top {p : ℝ} (hp : 0 < p) (r : ℕ) (α : ℕ → ℝ)
    (hα : ∀ j < r + 1, 0 < α j) :
    ladderPrecision p (r + 1) α = rungPrecision (ladderPrecision p r α) (α r) := by
  have hα' : ∀ j < r, 0 < α j := fun j hj => hα j (Nat.lt_succ_of_lt hj)
  apply inv_injective
  rw [inv_ladderPrecision hp (r + 1) α hα,
    inv_rungPrecision (ladderPrecision_pos hp r α hα') (hα r (Nat.lt_succ_self r)),
    inv_ladderPrecision hp r α hα', Finset.sum_range_succ]
  ring

/-- No rung: the base weight is the fine weight. -/
theorem ladderWeight_zero (p : ℝ) (α : ℕ → ℝ) (x : ℝ) :
    ladderWeight p 0 α x = Real.exp (-(p / 2) * x ^ 2) := rfl

/-- One more rung at the base: the integral against the kernel of its sharpness. -/
theorem ladderWeight_succ (p : ℝ) (r : ℕ) (α : ℕ → ℝ) (y : ℝ) :
    ladderWeight p (r + 1) α y =
      ∫ x : ℝ, ladderWeight p r (fun j => α (j + 1)) x * modeKernel (α 0) (y - x) := rfl

/-- One rung carries the Gaussian of the precision `P` with the constant `√(P / p)` to the
Gaussian of the parallel sum with the constant of the parallel sum: the mass is kept. -/
theorem oneRung_gaussian {p P a : ℝ} (hp : 0 < p) (hP : 0 < P) (ha : 0 < a) (y : ℝ) :
    (∫ x : ℝ, Real.sqrt (P / p) * Real.exp (-(P / 2) * x ^ 2) * modeKernel a (y - x)) =
      Real.sqrt (rungPrecision P a / p) * Real.exp (-(rungPrecision P a / 2) * y ^ 2) := by
  have hπ : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hA : 0 ≤ a / (2 * Real.pi) := by positivity
  have hB : 0 ≤ P / p := by positivity
  have key : ∀ x : ℝ,
      Real.sqrt (P / p) * Real.exp (-(P / 2) * x ^ 2) * modeKernel a (y - x) =
        Real.sqrt (P / p) * Real.sqrt (a / (2 * Real.pi)) *
          (Real.exp (-(P / 2) * x ^ 2) * Real.exp (-(a / 2) * (y - x) ^ 2)) := by
    intro x
    unfold modeKernel
    ring
  have h1 :
      (∫ x : ℝ, Real.sqrt (P / p) * Real.exp (-(P / 2) * x ^ 2) * modeKernel a (y - x)) =
        ∫ x : ℝ, Real.sqrt (P / p) * Real.sqrt (a / (2 * Real.pi)) *
          (Real.exp (-(P / 2) * x ^ 2) * Real.exp (-(a / 2) * (y - x) ^ 2)) :=
    congrArg (fun f : ℝ → ℝ => ∫ x : ℝ, f x) (funext key)
  have hconst : Real.sqrt (P / p) * Real.sqrt (a / (2 * Real.pi)) *
      Real.sqrt (2 * Real.pi / (P + a)) = Real.sqrt (P * a / (P + a) / p) := by
    rw [mul_assoc, ← Real.sqrt_mul hA, ← Real.sqrt_mul hB]
    congr 1
    linear_combination (P * p⁻¹ * a * (P + a)⁻¹) * hπ
  unfold rungPrecision
  rw [h1, MeasureTheory.integral_const_mul,
    integral_exp_mul_gaussianKernel (add_pos hP ha) y, ← mul_assoc, hconst]

/-- **The base weight of a ladder on one mode.** With kernels of total mass one the base
weight is the Gaussian of the base precision `P` with the constant `√(P / p)`. -/
theorem ladderWeight_eq {p : ℝ} (hp : 0 < p) :
    ∀ (r : ℕ) (α : ℕ → ℝ), (∀ j < r, 0 < α j) → ∀ y : ℝ,
      ladderWeight p r α y = Real.sqrt (ladderPrecision p r α / p) *
        Real.exp (-(ladderPrecision p r α / 2) * y ^ 2) := by
  intro r
  induction r with
  | zero =>
    intro α _ y
    rw [ladderWeight_zero, ladderPrecision_zero, div_self hp.ne', Real.sqrt_one, one_mul]
  | succ r ih =>
    intro α hα y
    have hα' : ∀ j < r, 0 < α (j + 1) := fun j hj => hα (j + 1) (Nat.succ_lt_succ hj)
    have h1 :
        (∫ x : ℝ, ladderWeight p r (fun j => α (j + 1)) x * modeKernel (α 0) (y - x)) =
          ∫ x : ℝ, Real.sqrt ((ladderPrecision p r fun j => α (j + 1)) / p) *
            Real.exp (-((ladderPrecision p r fun j => α (j + 1)) / 2) * x ^ 2) *
              modeKernel (α 0) (y - x) :=
      congrArg (fun f : ℝ → ℝ => ∫ x : ℝ, f x * modeKernel (α 0) (y - x))
        (funext fun x => ih _ hα' x)
    rw [ladderWeight_succ, ladderPrecision_succ, h1]
    exact oneRung_gaussian hp (ladderPrecision_pos hp r _ hα') (hα 0 (Nat.succ_pos r)) y

/-- **The mass of the base weight is the mass of the fine weight.** -/
theorem integral_ladderWeight {p : ℝ} (hp : 0 < p) (r : ℕ) (α : ℕ → ℝ)
    (hα : ∀ j < r, 0 < α j) :
    (∫ y : ℝ, ladderWeight p r α y) = Real.sqrt (2 * Real.pi / p) := by
  have hP : 0 < ladderPrecision p r α := ladderPrecision_pos hp r α hα
  have hPi : ladderPrecision p r α * (ladderPrecision p r α)⁻¹ = 1 :=
    mul_inv_cancel₀ hP.ne'
  have hB : 0 ≤ ladderPrecision p r α / p := by positivity
  have h1 : (∫ y : ℝ, ladderWeight p r α y) =
      ∫ y : ℝ, Real.sqrt (ladderPrecision p r α / p) *
        Real.exp (-(ladderPrecision p r α / 2) * y ^ 2) :=
    congrArg (fun f : ℝ → ℝ => ∫ y : ℝ, f y) (funext fun y => ladderWeight_eq hp r α hα y)
  rw [h1, MeasureTheory.integral_const_mul, integral_gaussian, ← Real.sqrt_mul hB]
  congr 1
  linear_combination (2 * Real.pi * p⁻¹) * hPi

/-- **The base weight with the kernels tied to the coupling.** The base precision is the
coupling times the base form at the unit coupling, and the constant does not see the
coupling. -/
theorem tiedLadderWeight_eq {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (r : ℕ) {α : ℕ → ℝ}
    (hα : ∀ j < r, 0 < α j) (y : ℝ) :
    tiedLadderWeight κ lam r α y = Real.sqrt (ladderPrecision lam r α / lam) *
      Real.exp (-(κ * ladderPrecision lam r α / 2) * y ^ 2) := by
  unfold tiedLadderWeight
  rw [ladderWeight_eq (mul_pos hκ hlam) r (fun j => κ * α j)
    (fun j hj => mul_pos hκ (hα j hj)) y, ladderPrecision_mul hκ.ne' lam r α,
    mul_div_mul_left _ _ hκ.ne']

/-- The mass of the base weight of a ladder tied to the coupling `κ` on a mode of the
eigenvalue `lam`: the mass of the fine weight, whatever the rungs. -/
theorem integral_tiedLadderWeight {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (r : ℕ)
    {α : ℕ → ℝ} (hα : ∀ j < r, 0 < α j) :
    (∫ y : ℝ, tiedLadderWeight κ lam r α y) = Real.sqrt (2 * Real.pi / (κ * lam)) := by
  unfold tiedLadderWeight
  exact integral_ladderWeight (mul_pos hκ hlam) r (fun j => κ * α j)
    fun j hj => mul_pos hκ (hα j hj)

/-- **The two base precisions.** With the kernels tied to the couplings, the base
precisions `κ' G₂` of the ladder of `r + 1` rungs and `κ G₁` of the ladder of `r` rungs
differ by `κ' - κ` times ONE form, the base form `G₂` of the longer ladder, less the term
of the top rung, `κ G₁ G₂ / α r`. -/
theorem twoLadder_basePrecision_sub {lam : ℝ} (hlam : 0 < lam) (κ κ' : ℝ) (r : ℕ)
    {α : ℕ → ℝ} (hα : ∀ j < r + 1, 0 < α j) :
    κ' * ladderPrecision lam (r + 1) α - κ * ladderPrecision lam r α =
      (κ' - κ) * ladderPrecision lam (r + 1) α -
        κ * (ladderPrecision lam r α * ladderPrecision lam (r + 1) α / α r) := by
  have hα' : ∀ j < r, 0 < α j := fun j hj => hα j (Nat.lt_succ_of_lt hj)
  have h := sub_rungPrecision (ladderPrecision_pos hlam r α hα') (hα r (Nat.lt_succ_self r))
  rw [← ladderPrecision_add_top hlam r α hα] at h
  linear_combination (-κ) * h

/-- **Whether the base weight orders the two ladders.** On a mode the base precision of
the ladder of `r + 1` rungs from `κ'` is at least that of the ladder of `r` rungs from `κ`
exactly from the coupling `κ (1 + G₁ / α r)` on, and not from `κ`. -/
theorem twoLadder_basePrecision_le_iff {lam κ κ' : ℝ} (hlam : 0 < lam) (r : ℕ)
    {α : ℕ → ℝ} (hα : ∀ j < r + 1, 0 < α j) :
    κ * ladderPrecision lam r α ≤ κ' * ladderPrecision lam (r + 1) α ↔
      κ * (1 + ladderPrecision lam r α / α r) ≤ κ' := by
  have hα' : ∀ j < r, 0 < α j := fun j hj => hα j (Nat.lt_succ_of_lt hj)
  have hG : 0 < ladderPrecision lam r α := ladderPrecision_pos hlam r α hα'
  have hG' : 0 < ladderPrecision lam (r + 1) α := ladderPrecision_pos hlam (r + 1) α hα
  have h := sub_rungPrecision hG (hα r (Nat.lt_succ_self r))
  rw [← ladderPrecision_add_top hlam r α hα] at h
  have h3 : κ * (1 + ladderPrecision lam r α / α r) * ladderPrecision lam (r + 1) α =
      κ * ladderPrecision lam r α := by
    linear_combination (-κ) * h
  constructor
  · intro hle
    refine le_of_mul_le_mul_right ?_ hG'
    rw [h3]
    exact hle
  · intro hle
    have h4 := mul_le_mul_of_nonneg_right hle hG'.le
    rw [h3] at h4
    exact h4

/-- The shift of the coupling at which the two base precisions agree on a mode, `G₁ / α r`
in units of `κ`, is below the ratio of the sharpnesses of the first and of the top rung. -/
theorem twoLadder_shift_lt {lam : ℝ} (hlam : 0 < lam) (r : ℕ) {α : ℕ → ℝ}
    (hα : ∀ j < r + 2, 0 < α j) :
    ladderPrecision lam (r + 1) α / α (r + 1) < α 0 / α (r + 1) := by
  have hG : ladderPrecision lam (r + 1) α < α 0 :=
    ladderPrecision_succ_lt hlam r α fun j hj => hα j (Nat.lt_succ_of_lt hj)
  have ha : 0 < (α (r + 1))⁻¹ := inv_pos.mpr (hα (r + 1) (Nat.lt_succ_self (r + 1)))
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hG ha

/-- For sharpnesses that grow by the factor `4` per rung away from the base, `a_ker 4 ^ j`
at the rung `j`, the shift is below `4 ^ (-(r + 1))`: summable in the number of rungs. -/
theorem dyadic_shift_lt {lam a_ker : ℝ} (hlam : 0 < lam) (ha : 0 < a_ker) (r : ℕ) :
    ladderPrecision lam (r + 1) (fun j => a_ker * 4 ^ j) / (a_ker * 4 ^ (r + 1)) <
      1 / 4 ^ (r + 1) := by
  have hα : ∀ j < r + 1, 0 < a_ker * (4 : ℝ) ^ j := fun j _ => by positivity
  have hG : ladderPrecision lam (r + 1) (fun j => a_ker * 4 ^ j) < a_ker * 4 ^ 0 :=
    ladderPrecision_succ_lt hlam r (fun j => a_ker * 4 ^ j) hα
  rw [pow_zero, mul_one] at hG
  have h4 : (0 : ℝ) < 4 ^ (r + 1) := by positivity
  have hlt := mul_lt_mul_of_pos_right hG (inv_pos.mpr (mul_pos ha h4))
  have hid : a_ker * (a_ker * 4 ^ (r + 1))⁻¹ = 1 / 4 ^ (r + 1) := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, one_div]
  rw [hid] at hlt
  rw [div_eq_mul_inv]
  exact hlt

/-- An exchange of constants between two products. -/
theorem mul_eq_div_mul_mul (C₁ C₂ E₁ E₂ E₁₂ : ℝ) (hC : C₁ ≠ 0) (hE : E₁₂ * E₁ = E₂) :
    C₂ * E₂ = C₂ / C₁ * E₁₂ * (C₁ * E₁) := by
  have h := mul_inv_cancel₀ hC
  rw [← hE]
  linear_combination (-(C₂ * E₁₂ * E₁)) * h

/-- **The ratio of the two base weights on a mode.** The base weight of the ladder of
`r + 1` rungs from the coupling `κ'` is the one of the ladder of `r` rungs from `κ` times a
constant and the Gaussian of the difference of the two base precisions. -/
theorem twoLadder_baseWeight_ratio {κ κ' lam : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ')
    (hlam : 0 < lam) (r : ℕ) {α : ℕ → ℝ} (hα : ∀ j < r + 1, 0 < α j) (y : ℝ) :
    tiedLadderWeight κ' lam (r + 1) α y =
      Real.sqrt (ladderPrecision lam (r + 1) α / lam) /
          Real.sqrt (ladderPrecision lam r α / lam) *
        Real.exp (-((κ' * ladderPrecision lam (r + 1) α - κ * ladderPrecision lam r α) / 2) *
          y ^ 2) *
        tiedLadderWeight κ lam r α y := by
  have hα' : ∀ j < r, 0 < α j := fun j hj => hα j (Nat.lt_succ_of_lt hj)
  have hG : 0 < ladderPrecision lam r α := ladderPrecision_pos hlam r α hα'
  have hC : Real.sqrt (ladderPrecision lam r α / lam) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hG hlam)).ne'
  have hE : Real.exp
      (-((κ' * ladderPrecision lam (r + 1) α - κ * ladderPrecision lam r α) / 2) * y ^ 2) *
        Real.exp (-(κ * ladderPrecision lam r α / 2) * y ^ 2) =
      Real.exp (-(κ' * ladderPrecision lam (r + 1) α / 2) * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [tiedLadderWeight_eq hκ' hlam (r + 1) hα y, tiedLadderWeight_eq hκ hlam r hα' y]
  exact mul_eq_div_mul_mul _ _ _ _ _ hC hE

/-- The logarithm of the partition function read on the base weights of a ladder: it does
not see the rungs. -/
theorem ladderLogPartition_eq {ι : Type*} [Fintype ι] {κ : ℝ} (hκ : 0 < κ) {lam : ι → ℝ}
    (hlam : ∀ k, 0 < lam k) (r : ℕ) {α : ℕ → ℝ} (hα : ∀ j < r, 0 < α j) :
    ladderLogPartition κ lam r α =
      ∑ k, (Real.log (2 * Real.pi / lam k) / 2 - Real.log κ / 2) := by
  unfold ladderLogPartition
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : 0 < lam k := hlam k
  have h1 : (0 : ℝ) ≤ 2 * Real.pi / lam k / κ := by positivity
  have h2 : 2 * Real.pi / lam k ≠ 0 := by positivity
  rw [integral_tiedLadderWeight hκ hl r hα, mul_comm κ (lam k), ← div_div,
    Real.log_sqrt h1, Real.log_div h2 hκ.ne', sub_div]

/-- **The defects agree on the Gaussian model.** At one coupling the defect read on the
base weights does not see the ladder: any numbers of rungs and any sharpnesses give the
same defect. -/
theorem ladderDefect_eq_of_ladders {ιh ιf : Type*} [Fintype ιh] [Fintype ιf] {κ : ℝ}
    (hκ : 0 < κ) {lamh : ιh → ℝ} {lamf : ιf → ℝ} (hlamh : ∀ k, 0 < lamh k)
    (hlamf : ∀ k, 0 < lamf k) (r₁ r₂ : ℕ) {α₁ α₂ : ℕ → ℝ} (hα₁ : ∀ j < r₁, 0 < α₁ j)
    (hα₂ : ∀ j < r₂, 0 < α₂ j) :
    ladderDefect κ lamh lamf r₂ α₂ = ladderDefect κ lamh lamf r₁ α₁ := by
  unfold ladderDefect
  rw [ladderLogPartition_eq hκ hlamh r₂ hα₂, ladderLogPartition_eq hκ hlamf r₂ hα₂,
    ladderLogPartition_eq hκ hlamh r₁ hα₁, ladderLogPartition_eq hκ hlamf r₁ hα₁]

/-- **`Δ₂ = 0` on the Gaussian model.** Between the couplings `κ` and `κ'` the defects of
any two ladders differ by half the excess of the modes of the full box over those of the
two half boxes, times `log κ' - log κ`: they agree at `κ' = κ`, and at every pair of
couplings when the two half boxes hold as many modes as the full box. -/
theorem ladderDefect_sub {ιh ιf : Type*} [Fintype ιh] [Fintype ιf] {κ κ' : ℝ} (hκ : 0 < κ)
    (hκ' : 0 < κ') {lamh : ιh → ℝ} {lamf : ιf → ℝ} (hlamh : ∀ k, 0 < lamh k)
    (hlamf : ∀ k, 0 < lamf k) (r₁ r₂ : ℕ) {α₁ α₂ : ℕ → ℝ} (hα₁ : ∀ j < r₁, 0 < α₁ j)
    (hα₂ : ∀ j < r₂, 0 < α₂ j) :
    ladderDefect κ' lamh lamf r₂ α₂ - ladderDefect κ lamh lamf r₁ α₁ =
      ((Fintype.card ιf : ℝ) - 2 * (Fintype.card ιh : ℝ)) / 2 *
        (Real.log κ' - Real.log κ) := by
  unfold ladderDefect
  rw [ladderLogPartition_eq hκ' hlamh r₂ hα₂, ladderLogPartition_eq hκ' hlamf r₂ hα₂,
    ladderLogPartition_eq hκ hlamh r₁ hα₁, ladderLogPartition_eq hκ hlamf r₁ hα₁]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The Schur mode form of the library is the parallel sum of the lattice Maxwell
eigenvalue of the mode with the sharpness of the kernel. -/
theorem schurModeForm4D_eq_rungPrecision (a_ker : ℝ) (k : Fin 4 → ℝ) :
    schurModeForm4D a_ker k = rungPrecision (latticeMaxwellModeEigenvalue4D k) a_ker := by
  unfold schurModeForm4D rungPrecision
  rw [mul_comm a_ker, add_comm a_ker]

/-- **The base weight of the plan's bed.** One rung with the kernel tied to the coupling,
at the sharpness `κ a_ker`, on a mode of the lattice Maxwell eigenvalue: the base precision
is `κ` times the Schur mode form of the library. -/
theorem tied_oneRung_basePrecision {κ : ℝ} (hκ : κ ≠ 0) (a_ker : ℝ) (k : Fin 4 → ℝ) :
    ladderPrecision (κ * latticeMaxwellModeEigenvalue4D k) 1 (fun _ => κ * a_ker) =
      κ * schurModeForm4D a_ker k := by
  rw [schurModeForm4D_eq_rungPrecision, ladderPrecision_one]
  exact rungPrecision_mul κ _ a_ker hκ

/-- On a rough mode of the base lattice, of an eigenvalue at least the sharpness `a_ker`,
the base form of the plan's bed lies between half the sharpness and the sharpness. -/
theorem schurModeForm4D_rough {a_ker : ℝ} (ha : 0 < a_ker) {k : Fin 4 → ℝ}
    (hk : a_ker ≤ latticeMaxwellModeEigenvalue4D k) :
    a_ker / 2 ≤ schurModeForm4D a_ker k ∧ schurModeForm4D a_ker k < a_ker := by
  rw [schurModeForm4D_eq_rungPrecision]
  exact ⟨half_le_rungPrecision ha hk, rungPrecision_lt_right (lt_of_lt_of_le ha hk) ha⟩

end Aperanton.GaussianBedOfTwoLaddersBaseWeightsModeByMode4D
