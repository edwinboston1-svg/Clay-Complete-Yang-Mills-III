/-
  Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D
  The four defect bounds of the tower theorem for the maps between the radii (root 1666's `cG`,
  `cQ`, `cQd`) follow from the same four bounds for root 1628's tower (`allG`, `allQ`, `allQd`),
  each with an explicit added term of second order in the weight. With them the second-order
  coefficient at the top of the tower of the centred steps with the matrix penalty converges
  from the four defect bounds of root 1628's tower and a floor of the sharpnesses. At zero
  amplitude the free operators of every depth have the operator norm at most 16.
-/
import Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D
import Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D

set_option linter.style.header false

/-!
# The four defect bounds between the radii, from those of the scalar tower

## What it binds
Root 1666's `cG`, `cQ`, `cQd`, `allT`, `allV`, `inv_allT`, `diagJet`, `diagJet_c0`,
`diagJet_c1`, `diagJet_c2`, `jn_opLevelNorm_eq`, `w1`, `vdescend`, `allP`, `allPd`,
`tendsto_logDetJet2_top_matrixPenalty`; root 1628's `allG`, `allQ`, `allQd`, `levelIdx`,
`levelSide`, `level_side_eq`, `level_side_ge`, `wordTriple`, `oneG`, `all_adjoint`,
`all_positive`; root 1564's `freeProp`, `map_c0_freeProp`, `map_c0_sandwich`, `map_c1_add`,
`map_c2_add`; root 1518's `jn`, `map_c1_mul`, `map_c2_mul`; root 1585's `opLevelNorm`; root
1614's `coefficientNorm`; root 1618's `levelAmplitude`, `level_range`, `level_succ`,
`amplitude_c0`; root 1619's `phaseCost`, `phase_variance_le`; root 1556's `phaseVariance`,
`phaseVariance_nonneg`; root 1624's `norm_alias_sum`; root 1629's `vector_propagator_bound`,
`vector_inverse`, `wave`, `invSymbol`, `wave_sq`; root 1623's `multiplier_inverse`,
`multiplier_norm`; root 1622's `dispersion`, `oddPhase`, `dispersion_floor`; root 1611's
`phase_unit`; root 1510's `posRe_vecOp_c0`; root 1509's `det_ne_zero_of_posRe`; root 1513's
`map_c0_blockDiagonal`; root 1597's `inv_blockDiagonal`; root 1661's `towerWeight`,
`tower_weight_positive`, `tower_contraction`.

## The statements it supplies
The order of work of 2026-12-19 at the snapshot `51ab8ce06a`
(`hand_20261210b/proofplan_1219/PLAN.pasted.md`), item 6: "control `I − K_j G_j`,
`I − G_j K_j`, `K_j (c Q_j Q_j* − I)`, `K_j (G_j Q_j − c Q_j G_{j+1}) K_{j+1}`" and "For a
variable penalty, prove the corresponding recursion or extract and sum its extra terms
explicitly."
* THE FOUR DEFECT FIELDS `hθ`, `hθ'`, `hα`, `hφ` OF ROOT 1666'S
  `tendsto_logDetJet2_top_matrixPenalty`, which are stated for the free operators between the
  inverse radii (`cG`) and the maps between the radii (`cQ`, `cQd`): `defects_between_the_radii`
  gives all four from the same four bounds for `allG`, `allQ`, `allQd`. The extra terms of the
  variable penalty are extracted one by one (`jn_theta_conj_le`, `jn_theta'_conj_le`,
  `jn_alpha_conj_le`, `jn_phi_conj_le`: each is `t²` times the operator norm of one matrix at
  zero amplitude) and bounded at every depth by one number (`jn_theta_cG_le`,
  `jn_theta'_cG_le`, `jn_alpha_c_le`, `jn_phi_c_le`).
* `tendsto_logDetJet2_top_matrixPenalty_of_tower_defects`: the convergence at the top of the
  tower with the matrix penalty, with every hypothesis a statement on root 1628's tower.
* THE CEILING OF THE FREE OPERATORS AT ZERO AMPLITUDE: `norm_vecOp_c0_le`, `norm_allG_c0_le`
  (at most 16 at every side `N ≥ 3`, every triple, every depth); root 1629 holds the floor (the
  propagator at most `(N/4)²`). `dispersion_le` is, on the dispersion, the ceiling that root
  1647's `energy_ceiling` holds for the energy of a unit phase tuple.

## What it proves
* `DR1` (`Pure2`, `pure2_add`, `pure2_sub`, `pure2_mul_left`, `pure2_mul_right`, `pure2_smul`,
  `pure2_diagJet_sub_one`, `jn_le_add_pure`, `jn_le_sub_pure`, `norm_c0_le_jn`). A matrix of
  jets is of pure second order when its value and its first order vanish. Sums, differences,
  products with any matrix and multiples by a jet of such matrices are of pure second order,
  with the second orders `A₀ Δ₂`, `Δ₂ B₀`, `c₀ Δ₂`; the diagonal of the jets `(1, 0, e i)`
  minus the unit is of pure second order with the second order `diagonal e`. Adding or
  subtracting a matrix of pure second order raises the weighted bound by at most `t² ‖Δ₂‖`.
* `DR2` (`cDiff`, `conj_eq_add`, `cDiff_pure`, `freeProp_conj`, `mDiff`, `mid_eq_add`,
  `mDiff_pure`, `pDiff1`, `pDiff2`, `left_eq_add`, `right_eq_add`, `pDiff1_pure`,
  `pDiff2_pure`, `jn_theta_conj_le`, `jn_theta'_conj_le`, `jn_alpha_conj_le`,
  `jn_phi_conj_le`). With `D = diagJet e`, `D' = diagJet e'`, `E = diagonal e`,
  `E' = diagonal e'`: `D G D = G + Δ` with `Δ` of pure second order, `Δ₂ = E G₀ + G₀ E`, and
  the free propagator of `D G D` is the one of `G`. The four defects of `D G D`, `Q D'`,
  `D' Qd`, `D' G' D'` are those of `G`, `Q`, `Qd`, `G'` plus matrices of pure second order,
  with the second orders `−G₀⁻¹ (E G₀ + G₀ E)`, `−(E G₀ + G₀ E) G₀⁻¹`,
  `G₀⁻¹ c₀ Q₀ (E' + E') Qd₀` and
  `G₀⁻¹ (G₀ Q₀ E' + (E G₀ + G₀ E) Q₀ − c₀ (Q₀ E' G'₀ + Q₀ (E' G'₀ + G'₀ E'))) G'₀⁻¹`.
* `DR3` (`opNorm_mul_le_of_le`, `norm_theta_extra_le`, `norm_theta'_extra_le`,
  `norm_alpha_extra_le`, `phi_extra_eq`, `norm_phi_extra_le`). With `‖K‖ ≤ κ`, `‖K'‖ ≤ κ'`,
  `‖E‖ ≤ ε`, `‖E'‖ ≤ ε'`, `‖G‖ ≤ γ`, `‖G'‖ ≤ γ'`, `‖Q‖ ≤ 1`, `‖Qd‖ ≤ 1` and
  `‖Q K' − c₀ K Q‖ ≤ p`, `K`, `K'` the inverses of `G`, `G'`: the four second orders have the
  operator norms at most `2 κ ε γ`, `2 κ ε γ`, `2 ‖c₀‖ κ ε'` and
  `κ ε γ p + ‖c₀‖ κ ε + ε κ' + 2 ‖c₀‖ κ ε' + p γ' ε' κ'`. `phi_extra_eq` writes the fourth
  through the intertwining defect `Q K' − c₀ K Q` at zero amplitude: every term has one
  propagator beside one diagonal of second orders.
* `DR4` (`kap`, `eps`, `omg`, `side_mul_amplitude`, `kap_mul_eps`, `kap_succ`, `eps_succ`,
  `allG_c0`, `det_allG_c0_ne_zero`, `norm_inv_allG_c0_le`, `norm_allV_scaled_le`,
  `norm_diagonal_neg_allV_le`, `norm_allQ_c0_le`, `normSq_one_sub_le_four`,
  `normSq_one_sub_oddPhase_le`, `dispersion_le`, `norm_vecOp_c0_le`, `norm_allG_c0_le`). On the
  one-loop instrument at the depth `J`: the free propagators at zero amplitude have the
  operator norm at most `kap M J = (N_J/4)²`, the second orders of the inverse roots of the
  radii at most `eps J = 4⁻ᴶ phaseCost²`, and `kap M J * eps J = omg M = (M/4)² phaseCost²` at
  every depth, the side of a depth times its amplitude being `M`; the two maps of root 1628's
  tower have the operator norm at most 1 at zero amplitude; the dispersion of the free
  operators is at most 16, and so is the operator norm of the free operators at zero amplitude.
* `DR5` (`cG_eq`, `cQ_eq`, `cQd_eq`, `jn_theta_cG_le`, `jn_theta'_cG_le`, `jn_alpha_c_le`,
  `phi_arith`, `jn_phi_c_le`, `defects_between_the_radii`,
  `tendsto_logDetJet2_top_matrixPenalty_of_tower_defects`). For `M ≥ 3`, a weight `t ≥ 0` and
  bounds `θ`, `θ'`, `α 2 ^ J`, `φ 2 ^ J` of the four defects of root 1628's tower with an
  intertwining factor `cj`: the four defects of `cG`, `cQ`, `cQd` have the bounds
  `θ + 32 t² omg M`, `θ' + 32 t² omg M`, `(α + t² ‖cj.c0‖ omg M) 2 ^ J` and
  `(φ + t² (32 omg M φ + (4 + 2 ‖cj.c0‖) omg M)) 2 ^ J`. For `0 < t ≤ w1` and sharpnesses with
  a positive floor, the second-order coefficient of the log determinant of
  `vdescend (levelIdx M) allP allPd allT b J (allG J)` converges as `J` grows.

## From which hypotheses
`DR1`, `DR2`: none. `DR3`: the stated bounds, and `K G = 1`, `G K = 1`, `G' K' = 1`,
`K' G' = 1` for the fourth. `DR4`: a side `M ≥ 3` for the propagators and the ceiling, `M ≥ 1`
for the maps. `DR5`: `M ≥ 3`; for `defects_between_the_radii` the four bounds on `allG`, `allQ`,
`allQd` at one weight `t ≥ 0`; for the convergence `0 < t ≤ w1`, `0 < b₀ ≤ b k` and the same
four bounds.

## The constants at the values their hypotheses force
`phaseCost = 13¹⁰ = 1.38 · 10¹¹` (root 1619), so `omg M = (M/4)² · 1.90 · 10²²`:
`omg 3 = 1.07 · 10²²` and `32 omg 3 = 3.42 · 10²³`. The convergence takes `t ≤ w1`, and
`w1 = towerWeight = 3.6 · 10⁻¹⁹²` (roots 1661, 1666), so `t² ≤ 1.3 · 10⁻³⁸³` and the added terms
are at most `32 t² omg M ≤ 4.9 · 10⁻³⁶¹ M²` for the two unit defects,
`‖cj.c0‖ · 1.6 · 10⁻³⁶² M²` for the composed maps and
`(32 φ + 4 + 2 ‖cj.c0‖) · 1.6 · 10⁻³⁶² M²` for the intertwining defect: at `M = 3` and
`‖cj.c0‖ = 4` they are `4.4 · 10⁻³⁶⁰`, `5.6 · 10⁻³⁶¹` and `(32 φ + 12) · 1.4 · 10⁻³⁶¹`. The four
bounds between the radii are those of root 1628's tower to more than 350 decimal places.
-/

set_option autoImplicit false

open Matrix Finset Filter
open scoped Topology
open scoped Matrix.Norms.L2Operator
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.TopOfTheGaussianTowerSettlesAtAGeometricRate4D
open Aperanton.SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D
open Aperanton.OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D
open Aperanton.OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D
open Aperanton.SchurBoundAndWeightForBothOrdersOfTheCentredReading4D
open Aperanton.TowerWithTheMatrixPenaltyIsTheScalarTowerOfTheConjugatedMaps4D

namespace Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D

/-! ## DR1. Matrices of jets of pure second order -/

section Pure

variable {l m n : Type*}

/-- `DR1` (`Pure2`). A matrix of jets whose value and first order vanish. -/
abbrev Pure2 (Δ : Matrix m n (Jet2 ℂ)) : Prop := Δ.map Jet2.c0 = 0 ∧ Δ.map Jet2.c1 = 0

theorem pure2_add {Δ Δ' : Matrix m n (Jet2 ℂ)} (h : Pure2 Δ) (h' : Pure2 Δ') :
    Pure2 (Δ + Δ') :=
  ⟨by rw [map_c0_add, h.1, h'.1, add_zero], by rw [map_c1_add, h.2, h'.2, add_zero]⟩

theorem pure2_sub {Δ Δ' : Matrix m n (Jet2 ℂ)} (h : Pure2 Δ) (h' : Pure2 Δ') :
    Pure2 (Δ - Δ') :=
  ⟨by rw [map_c0_sub, h.1, h'.1, sub_zero],
    by rw [Matrix.map_sub Jet2.c1 Jet2.sub_c1, h.2, h'.2, sub_zero]⟩

/-- `DR1` (`pure2_mul_left`). A product with a matrix of pure second order on the right is of
pure second order, with the second order `A₀ Δ₂`. -/
theorem pure2_mul_left [Fintype m] (A : Matrix l m (Jet2 ℂ)) {Δ : Matrix m n (Jet2 ℂ)}
    (h : Pure2 Δ) :
    Pure2 (A * Δ) ∧ (A * Δ).map Jet2.c2 = A.map Jet2.c0 * Δ.map Jet2.c2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_c0_mul, h.1, Matrix.mul_zero]
  · rw [map_c1_mul, h.1, h.2, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  · rw [map_c2_mul, h.1, h.2, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero]

/-- `DR1` (`pure2_mul_right`). A product with a matrix of pure second order on the left is of
pure second order, with the second order `Δ₂ B₀`. -/
theorem pure2_mul_right [Fintype m] {Δ : Matrix l m (Jet2 ℂ)} (h : Pure2 Δ)
    (B : Matrix m n (Jet2 ℂ)) :
    Pure2 (Δ * B) ∧ (Δ * B).map Jet2.c2 = Δ.map Jet2.c2 * B.map Jet2.c0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_c0_mul, h.1, Matrix.zero_mul]
  · rw [map_c1_mul, h.1, h.2, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  · rw [map_c2_mul, h.1, h.2, Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add]

/-- `DR1` (`pure2_smul`). A jet times a matrix of pure second order is of pure second order,
with the second order the value of the jet times `Δ₂`. -/
theorem pure2_smul (cj : Jet2 ℂ) {Δ : Matrix m n (Jet2 ℂ)} (h : Pure2 Δ) :
    Pure2 (cj • Δ) ∧ (cj • Δ).map Jet2.c2 = cj.c0 • Δ.map Jet2.c2 := by
  have h0 : ∀ i j, (Δ i j).c0 = 0 := fun i j ↦ congrFun (congrFun h.1 i) j
  have h1 : ∀ i j, (Δ i j).c1 = 0 := fun i j ↦ congrFun (congrFun h.2 i) j
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp [Matrix.smul_apply, Jet2.mul_c0, h0 i j]
  · ext i j
    simp [Matrix.smul_apply, Jet2.mul_c1, h0 i j, h1 i j]
  · ext i j
    simp [Matrix.smul_apply, Jet2.mul_c2, h0 i j, h1 i j]

/-- `DR1` (`pure2_diagJet_sub_one`). The diagonal of the jets `(1, 0, e i)` minus the unit is
of pure second order, with the second order the diagonal of `e`. -/
theorem pure2_diagJet_sub_one {ι : Type*} [DecidableEq ι] (e : ι → ℂ) :
    Pure2 (diagJet e - 1) ∧ (diagJet e - 1).map Jet2.c2 = Matrix.diagonal e := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [map_c0_sub, diagJet_c0, map_c0_one, sub_self]
  · rw [Matrix.map_sub Jet2.c1 Jet2.sub_c1, diagJet_c1, map_c1_one, sub_zero]
  · rw [Matrix.map_sub Jet2.c2 Jet2.sub_c2, diagJet_c2, map_c2_one, sub_zero]

end Pure

section PureNorm

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- `DR1` (`jn_le_add_pure`). Adding a matrix of pure second order raises the weighted bound by
at most `t²` times the operator norm of its second order. -/
theorem jn_le_add_pure {t : ℝ} {i j : ℕ} (Y Δ : Matrix (κ i) (κ j) (Jet2 ℂ)) (h : Pure2 Δ) :
    jn (opLevelNorm κ) t i j (Y + Δ)
      ≤ jn (opLevelNorm κ) t i j Y + t ^ 2 * ‖Δ.map Jet2.c2‖ := by
  have h3 := mul_le_mul_of_nonneg_left (norm_add_le (Y.map Jet2.c2) (Δ.map Jet2.c2))
    (sq_nonneg t)
  rw [jn_opLevelNorm_eq, jn_opLevelNorm_eq]
  unfold coefficientNorm
  rw [map_c0_add, map_c1_add, map_c2_add, h.1, h.2, add_zero, add_zero]
  linarith

/-- `DR1` (`jn_le_sub_pure`). The same for a difference. -/
theorem jn_le_sub_pure {t : ℝ} {i j : ℕ} (Y Δ : Matrix (κ i) (κ j) (Jet2 ℂ)) (h : Pure2 Δ) :
    jn (opLevelNorm κ) t i j (Y - Δ)
      ≤ jn (opLevelNorm κ) t i j Y + t ^ 2 * ‖Δ.map Jet2.c2‖ := by
  have h3 := mul_le_mul_of_nonneg_left (norm_sub_le (Y.map Jet2.c2) (Δ.map Jet2.c2))
    (sq_nonneg t)
  rw [jn_opLevelNorm_eq, jn_opLevelNorm_eq]
  unfold coefficientNorm
  rw [map_c0_sub, Matrix.map_sub Jet2.c1 Jet2.sub_c1, Matrix.map_sub Jet2.c2 Jet2.sub_c2, h.1,
    h.2, sub_zero, sub_zero]
  linarith

/-- `DR1` (`norm_c0_le_jn`). The operator norm of the value is at most the weighted bound. -/
theorem norm_c0_le_jn {t : ℝ} (ht : 0 ≤ t) {i j : ℕ} (X : Matrix (κ i) (κ j) (Jet2 ℂ)) :
    ‖X.map Jet2.c0‖ ≤ jn (opLevelNorm κ) t i j X := by
  have h1 := mul_nonneg ht (norm_nonneg (X.map Jet2.c1))
  have h2 := mul_nonneg (sq_nonneg t) (norm_nonneg (X.map Jet2.c2))
  rw [jn_opLevelNorm_eq]
  unfold coefficientNorm
  linarith

end PureNorm

/-! ## DR2. The four defects between two unit diagonals of jets -/

section Four

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `DR2` (`cDiff`). The difference between an operator taken between two copies of a unit
diagonal of jets and the operator. -/
def cDiff (e : m → ℂ) (G : Matrix m m (Jet2 ℂ)) : Matrix m m (Jet2 ℂ) :=
  (diagJet e - 1) * G + G * (diagJet e - 1) + (diagJet e - 1) * G * (diagJet e - 1)

theorem conj_eq_add (e : m → ℂ) (G : Matrix m m (Jet2 ℂ)) :
    diagJet e * G * diagJet e = G + cDiff e G := by
  unfold cDiff
  noncomm_ring

theorem cDiff_pure (e : m → ℂ) (G : Matrix m m (Jet2 ℂ)) :
    Pure2 (cDiff e G) ∧ (cDiff e G).map Jet2.c2
      = Matrix.diagonal e * G.map Jet2.c0 + G.map Jet2.c0 * Matrix.diagonal e := by
  obtain ⟨hF, hF2⟩ := pure2_diagJet_sub_one e
  obtain ⟨h1, h1c⟩ := pure2_mul_right hF G
  obtain ⟨h2, h2c⟩ := pure2_mul_left G hF
  obtain ⟨h3, h3c⟩ := pure2_mul_right h1 (diagJet e - 1)
  unfold cDiff
  refine ⟨pure2_add (pure2_add h1 h2) h3, ?_⟩
  rw [map_c2_add, map_c2_add, h1c, h2c, h3c, hF2, hF.1, Matrix.mul_zero, add_zero]

theorem freeProp_conj (e : m → ℂ) (G : Matrix m m (Jet2 ℂ)) :
    freeProp (diagJet e * G * diagJet e) = freeProp G := by
  unfold freeProp
  rw [map_c0_mul, map_c0_mul, diagJet_c0, Matrix.one_mul, Matrix.mul_one]

/-- `DR2` (`mDiff`). The difference of the composed maps. -/
def mDiff (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (Qd : Matrix n m (Jet2 ℂ)) :
    Matrix m m (Jet2 ℂ) :=
  Q * ((diagJet e' - 1) + (diagJet e' - 1) + (diagJet e' - 1) * (diagJet e' - 1)) * Qd

omit [Fintype m] [DecidableEq m] in
theorem mid_eq_add (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (Qd : Matrix n m (Jet2 ℂ)) :
    (Q * diagJet e') * (diagJet e' * Qd) = Q * Qd + mDiff e' Q Qd := by
  unfold mDiff
  have h : (diagJet e' - 1) + (diagJet e' - 1) + (diagJet e' - 1) * (diagJet e' - 1)
      = diagJet e' * diagJet e' - 1 := by
    noncomm_ring
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  abel

omit [Fintype m] [DecidableEq m] in
theorem mDiff_pure (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (Qd : Matrix n m (Jet2 ℂ)) :
    Pure2 (mDiff e' Q Qd) ∧ (mDiff e' Q Qd).map Jet2.c2
      = Q.map Jet2.c0 * (Matrix.diagonal e' + Matrix.diagonal e') * Qd.map Jet2.c0 := by
  obtain ⟨hF, hF2⟩ := pure2_diagJet_sub_one e'
  obtain ⟨hFF, hFFc⟩ := pure2_mul_left (diagJet e' - 1) hF
  have hS : Pure2 ((diagJet e' - 1) + (diagJet e' - 1) + (diagJet e' - 1) * (diagJet e' - 1)) :=
    pure2_add (pure2_add hF hF) hFF
  have hSc : ((diagJet e' - 1) + (diagJet e' - 1)
      + (diagJet e' - 1) * (diagJet e' - 1)).map Jet2.c2
      = Matrix.diagonal e' + Matrix.diagonal e' := by
    rw [map_c2_add, map_c2_add, hFFc, hF2, hF.1, Matrix.zero_mul, add_zero]
  obtain ⟨h1, h1c⟩ := pure2_mul_left Q hS
  obtain ⟨h2, h2c⟩ := pure2_mul_right h1 Qd
  unfold mDiff
  exact ⟨h2, by rw [h2c, h1c, hSc]⟩

/-- `DR2` (`pDiff1`). The difference of the first product of the intertwining defect. -/
def pDiff1 (e : m → ℂ) (e' : n → ℂ) (G : Matrix m m (Jet2 ℂ)) (Q : Matrix m n (Jet2 ℂ)) :
    Matrix m n (Jet2 ℂ) :=
  G * Q * (diagJet e' - 1) + cDiff e G * Q + cDiff e G * Q * (diagJet e' - 1)

/-- `DR2` (`pDiff2`). The difference of the second product of the intertwining defect. -/
def pDiff2 (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (G' : Matrix n n (Jet2 ℂ)) :
    Matrix m n (Jet2 ℂ) :=
  Q * (diagJet e' - 1) * G' + Q * cDiff e' G' + Q * (diagJet e' - 1) * cDiff e' G'

theorem left_eq_add (e : m → ℂ) (e' : n → ℂ) (G : Matrix m m (Jet2 ℂ))
    (Q : Matrix m n (Jet2 ℂ)) :
    (diagJet e * G * diagJet e) * (Q * diagJet e') = G * Q + pDiff1 e e' G Q := by
  unfold pDiff1
  have hQ : Q * diagJet e' = Q + Q * (diagJet e' - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [conj_eq_add e G, hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

omit [Fintype m] [DecidableEq m] in
theorem right_eq_add (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (G' : Matrix n n (Jet2 ℂ)) :
    (Q * diagJet e') * (diagJet e' * G' * diagJet e') = Q * G' + pDiff2 e' Q G' := by
  unfold pDiff2
  have hQ : Q * diagJet e' = Q + Q * (diagJet e' - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [conj_eq_add e' G', hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem pDiff1_pure (e : m → ℂ) (e' : n → ℂ) (G : Matrix m m (Jet2 ℂ))
    (Q : Matrix m n (Jet2 ℂ)) :
    Pure2 (pDiff1 e e' G Q) ∧ (pDiff1 e e' G Q).map Jet2.c2
      = G.map Jet2.c0 * Q.map Jet2.c0 * Matrix.diagonal e'
        + (Matrix.diagonal e * G.map Jet2.c0 + G.map Jet2.c0 * Matrix.diagonal e)
          * Q.map Jet2.c0 := by
  obtain ⟨hF, hF2⟩ := pure2_diagJet_sub_one e'
  obtain ⟨hD, hDc⟩ := cDiff_pure e G
  obtain ⟨h1, h1c⟩ := pure2_mul_left (G * Q) hF
  obtain ⟨h2, h2c⟩ := pure2_mul_right hD Q
  obtain ⟨h3, h3c⟩ := pure2_mul_right h2 (diagJet e' - 1)
  unfold pDiff1
  refine ⟨pure2_add (pure2_add h1 h2) h3, ?_⟩
  rw [map_c2_add, map_c2_add, h1c, h2c, h3c, hF2, hDc, hF.1, Matrix.mul_zero, add_zero,
    map_c0_mul]

omit [Fintype m] [DecidableEq m] in
theorem pDiff2_pure (e' : n → ℂ) (Q : Matrix m n (Jet2 ℂ)) (G' : Matrix n n (Jet2 ℂ)) :
    Pure2 (pDiff2 e' Q G') ∧ (pDiff2 e' Q G').map Jet2.c2
      = Q.map Jet2.c0 * Matrix.diagonal e' * G'.map Jet2.c0
        + Q.map Jet2.c0 * (Matrix.diagonal e' * G'.map Jet2.c0
          + G'.map Jet2.c0 * Matrix.diagonal e') := by
  obtain ⟨hF, hF2⟩ := pure2_diagJet_sub_one e'
  obtain ⟨hD, hDc⟩ := cDiff_pure e' G'
  obtain ⟨h0, h0c⟩ := pure2_mul_left Q hF
  obtain ⟨h1, h1c⟩ := pure2_mul_right h0 G'
  obtain ⟨h2, h2c⟩ := pure2_mul_left Q hD
  obtain ⟨h3, h3c⟩ := pure2_mul_left (Q * (diagJet e' - 1)) hD
  unfold pDiff2
  refine ⟨pure2_add (pure2_add h1 h2) h3, ?_⟩
  rw [map_c2_add, map_c2_add, h1c, h2c, h3c, h0c, hF2, hDc, h0.1, Matrix.zero_mul, add_zero]

end Four

section FourNorm

variable (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]

/-- `DR2` (`jn_theta_conj_le`). THE FIRST UNIT DEFECT BETWEEN THE RADII: its weighted bound is at
most the one of the operator itself plus `t² ‖G₀⁻¹ (E G₀ + G₀ E)‖`, `E` the diagonal of `e`. -/
theorem jn_theta_conj_le {t : ℝ} {J : ℕ} (e : κ J → ℂ) (G : Matrix (κ J) (κ J) (Jet2 ℂ)) :
    jn (opLevelNorm κ) t J J
        (1 - freeProp (diagJet e * G * diagJet e) * (diagJet e * G * diagJet e))
      ≤ jn (opLevelNorm κ) t J J (1 - freeProp G * G)
        + t ^ 2 * ‖(G.map Jet2.c0)⁻¹
            * (Matrix.diagonal e * G.map Jet2.c0 + G.map Jet2.c0 * Matrix.diagonal e)‖ := by
  obtain ⟨hp, hc⟩ := cDiff_pure e G
  obtain ⟨hp', hc'⟩ := pure2_mul_left (freeProp G) hp
  have hX : 1 - freeProp (diagJet e * G * diagJet e) * (diagJet e * G * diagJet e)
      = (1 - freeProp G * G) - freeProp G * cDiff e G := by
    rw [freeProp_conj, conj_eq_add e G, Matrix.mul_add, sub_add_eq_sub_sub]
  rw [hX]
  refine (jn_le_sub_pure κ _ _ hp').trans (le_of_eq ?_)
  rw [hc', hc, map_c0_freeProp]

/-- `DR2` (`jn_theta'_conj_le`). THE SECOND UNIT DEFECT BETWEEN THE RADII. -/
theorem jn_theta'_conj_le {t : ℝ} {J : ℕ} (e : κ J → ℂ) (G : Matrix (κ J) (κ J) (Jet2 ℂ)) :
    jn (opLevelNorm κ) t J J
        (1 - (diagJet e * G * diagJet e) * freeProp (diagJet e * G * diagJet e))
      ≤ jn (opLevelNorm κ) t J J (1 - G * freeProp G)
        + t ^ 2 * ‖(Matrix.diagonal e * G.map Jet2.c0 + G.map Jet2.c0 * Matrix.diagonal e)
            * (G.map Jet2.c0)⁻¹‖ := by
  obtain ⟨hp, hc⟩ := cDiff_pure e G
  obtain ⟨hp', hc'⟩ := pure2_mul_right hp (freeProp G)
  have hX : 1 - (diagJet e * G * diagJet e) * freeProp (diagJet e * G * diagJet e)
      = (1 - G * freeProp G) - cDiff e G * freeProp G := by
    rw [freeProp_conj, conj_eq_add e G, Matrix.add_mul, sub_add_eq_sub_sub]
  rw [hX]
  refine (jn_le_sub_pure κ _ _ hp').trans (le_of_eq ?_)
  rw [hc', hc, map_c0_freeProp]

/-- `DR2` (`jn_alpha_conj_le`). THE DEFECT OF THE COMPOSED MAPS BETWEEN THE RADII. -/
theorem jn_alpha_conj_le {t : ℝ} {J : ℕ} (e : κ J → ℂ) (e' : κ (J + 1) → ℂ)
    (G : Matrix (κ J) (κ J) (Jet2 ℂ)) (Q : Matrix (κ J) (κ (J + 1)) (Jet2 ℂ))
    (Qd : Matrix (κ (J + 1)) (κ J) (Jet2 ℂ)) (cj : Jet2 ℂ) :
    jn (opLevelNorm κ) t J J (freeProp (diagJet e * G * diagJet e)
        * (cj • ((Q * diagJet e') * (diagJet e' * Qd)) - 1))
      ≤ jn (opLevelNorm κ) t J J (freeProp G * (cj • (Q * Qd) - 1))
        + t ^ 2 * ‖(G.map Jet2.c0)⁻¹ * (cj.c0 • (Q.map Jet2.c0
            * (Matrix.diagonal e' + Matrix.diagonal e') * Qd.map Jet2.c0))‖ := by
  obtain ⟨hp, hc⟩ := mDiff_pure e' Q Qd
  obtain ⟨hp1, hc1⟩ := pure2_smul cj hp
  obtain ⟨hp2, hc2⟩ := pure2_mul_left (freeProp G) hp1
  have hX : freeProp (diagJet e * G * diagJet e)
        * (cj • ((Q * diagJet e') * (diagJet e' * Qd)) - 1)
      = freeProp G * (cj • (Q * Qd) - 1) + freeProp G * (cj • mDiff e' Q Qd) := by
    rw [freeProp_conj, mid_eq_add, smul_add, ← Matrix.mul_add]
    congr 1
    abel
  rw [hX]
  refine (jn_le_add_pure κ _ _ hp2).trans (le_of_eq ?_)
  rw [hc2, hc1, hc, map_c0_freeProp]

/-- `DR2` (`jn_phi_conj_le`). THE INTERTWINING DEFECT BETWEEN THE RADII. -/
theorem jn_phi_conj_le {t : ℝ} {J : ℕ} (e : κ J → ℂ) (e' : κ (J + 1) → ℂ)
    (G : Matrix (κ J) (κ J) (Jet2 ℂ)) (G' : Matrix (κ (J + 1)) (κ (J + 1)) (Jet2 ℂ))
    (Q : Matrix (κ J) (κ (J + 1)) (Jet2 ℂ)) (cj : Jet2 ℂ) :
    jn (opLevelNorm κ) t J (J + 1) (freeProp (diagJet e * G * diagJet e)
        * ((diagJet e * G * diagJet e) * (Q * diagJet e')
          - cj • ((Q * diagJet e') * (diagJet e' * G' * diagJet e')))
        * freeProp (diagJet e' * G' * diagJet e'))
      ≤ jn (opLevelNorm κ) t J (J + 1) (freeProp G * (G * Q - cj • (Q * G')) * freeProp G')
        + t ^ 2 * ‖(G.map Jet2.c0)⁻¹ * ((pDiff1 e e' G Q).map Jet2.c2
            - cj.c0 • (pDiff2 e' Q G').map Jet2.c2) * (G'.map Jet2.c0)⁻¹‖ := by
  obtain ⟨hp1, -⟩ := pDiff1_pure e e' G Q
  obtain ⟨hp2, -⟩ := pDiff2_pure e' Q G'
  obtain ⟨hs, hsc⟩ := pure2_smul cj hp2
  have hd : Pure2 (pDiff1 e e' G Q - cj • pDiff2 e' Q G') := pure2_sub hp1 hs
  have hdc : (pDiff1 e e' G Q - cj • pDiff2 e' Q G').map Jet2.c2
      = (pDiff1 e e' G Q).map Jet2.c2 - cj.c0 • (pDiff2 e' Q G').map Jet2.c2 := by
    rw [Matrix.map_sub Jet2.c2 Jet2.sub_c2, hsc]
  obtain ⟨hk, hkc⟩ := pure2_mul_left (freeProp G) hd
  obtain ⟨hk', hkc'⟩ := pure2_mul_right hk (freeProp G')
  have hX : freeProp (diagJet e * G * diagJet e)
        * ((diagJet e * G * diagJet e) * (Q * diagJet e')
          - cj • ((Q * diagJet e') * (diagJet e' * G' * diagJet e')))
        * freeProp (diagJet e' * G' * diagJet e')
      = freeProp G * (G * Q - cj • (Q * G')) * freeProp G'
        + freeProp G * (pDiff1 e e' G Q - cj • pDiff2 e' Q G') * freeProp G' := by
    rw [freeProp_conj, freeProp_conj, left_eq_add, right_eq_add, smul_add, ← Matrix.add_mul,
      ← Matrix.mul_add]
    congr 2
    abel
  rw [hX]
  refine (jn_le_add_pure κ _ _ hk').trans (le_of_eq ?_)
  rw [hkc', hkc, hdc, map_c0_freeProp, map_c0_freeProp]

end FourNorm

/-! ## DR3. Operator norms of the four extra terms -/

section Norms

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem opNorm_mul_le_of_le (A : Matrix l m ℂ) (B : Matrix m n ℂ) {a b : ℝ} (ha : ‖A‖ ≤ a)
    (hb : ‖B‖ ≤ b) : ‖A * B‖ ≤ a * b :=
  (Matrix.l2_opNorm_mul A B).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- `DR3` (`norm_theta_extra_le`). -/
theorem norm_theta_extra_le (K G E : Matrix m m ℂ) {κ ε γ : ℝ} (hκ : ‖K‖ ≤ κ) (hε : ‖E‖ ≤ ε)
    (hγ : ‖G‖ ≤ γ) : ‖K * (E * G + G * E)‖ ≤ 2 * (κ * ε * γ) := by
  have h := opNorm_mul_le_of_le K (E * G + G * E) hκ ((norm_add_le _ _).trans
    (add_le_add (opNorm_mul_le_of_le E G hε hγ) (opNorm_mul_le_of_le G E hγ hε)))
  linarith [h, (by ring : κ * (ε * γ + γ * ε) = 2 * (κ * ε * γ))]

/-- `DR3` (`norm_theta'_extra_le`). -/
theorem norm_theta'_extra_le (K G E : Matrix m m ℂ) {κ ε γ : ℝ} (hκ : ‖K‖ ≤ κ) (hε : ‖E‖ ≤ ε)
    (hγ : ‖G‖ ≤ γ) : ‖(E * G + G * E) * K‖ ≤ 2 * (κ * ε * γ) := by
  have h := opNorm_mul_le_of_le (E * G + G * E) K ((norm_add_le _ _).trans
    (add_le_add (opNorm_mul_le_of_le E G hε hγ) (opNorm_mul_le_of_le G E hγ hε))) hκ
  linarith [h, (by ring : (ε * γ + γ * ε) * κ = 2 * (κ * ε * γ))]

/-- `DR3` (`norm_alpha_extra_le`). -/
theorem norm_alpha_extra_le (K : Matrix m m ℂ) (Q : Matrix m n ℂ) (E' : Matrix n n ℂ)
    (Qd : Matrix n m ℂ) (c₀ : ℂ) {κ ε' : ℝ} (hκ : ‖K‖ ≤ κ) (hε' : ‖E'‖ ≤ ε') (hQ : ‖Q‖ ≤ 1)
    (hQd : ‖Qd‖ ≤ 1) : ‖K * (c₀ • (Q * (E' + E') * Qd))‖ ≤ 2 * (‖c₀‖ * (κ * ε')) := by
  have h1 : ‖Q * (E' + E') * Qd‖ ≤ 1 * (ε' + ε') * 1 :=
    opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hQ
      ((norm_add_le _ _).trans (add_le_add hε' hε'))) hQd
  have h2 : ‖c₀ • (Q * (E' + E') * Qd)‖ ≤ ‖c₀‖ * (1 * (ε' + ε') * 1) :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have h := opNorm_mul_le_of_le K _ hκ h2
  linarith [h, (by ring : κ * (‖c₀‖ * (1 * (ε' + ε') * 1)) = 2 * (‖c₀‖ * (κ * ε')))]

/-- `DR3` (`phi_extra_eq`). The second order added to the intertwining defect between the
radii, written through the intertwining defect `Q K' − c₀ K Q` at zero amplitude: every term
has one propagator beside one diagonal of second orders. -/
theorem phi_extra_eq (K G E : Matrix m m ℂ) (K' G' E' : Matrix n n ℂ) (Q : Matrix m n ℂ)
    (c₀ : ℂ) (hKG : K * G = 1) (hGK : G * K = 1) (hGK' : G' * K' = 1) (hKG' : K' * G' = 1) :
    K * (G * Q * E' + (E * G + G * E) * Q
        - c₀ • (Q * E' * G' + Q * (E' * G' + G' * E'))) * K'
      = K * E * G * (Q * K' - c₀ • (K * Q)) + c₀ • (K * E * Q) + E * Q * K'
        - c₀ • (K * Q * E') - c₀ • (K * Q * E') + (Q * K' - c₀ • (K * Q)) * G' * E' * K' := by
  have a1 : ∀ X : Matrix m n ℂ, K * (G * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hKG, Matrix.one_mul]
  have a2 : ∀ X : Matrix m n ℂ, G * (K * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hGK, Matrix.one_mul]
  have a4 : ∀ X : Matrix n n ℂ, K' * (G' * X) = X := fun X ↦ by
    rw [← Matrix.mul_assoc, hKG', Matrix.one_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, Matrix.mul_assoc, a1, a2, a4, hGK', Matrix.mul_one]
  abel

/-- `DR3` (`norm_phi_extra_le`). -/
theorem norm_phi_extra_le (K G E : Matrix m m ℂ) (K' G' E' : Matrix n n ℂ) (Q : Matrix m n ℂ)
    (c₀ : ℂ) (hKG : K * G = 1) (hGK : G * K = 1) (hGK' : G' * K' = 1) (hKG' : K' * G' = 1)
    {κ κ' ε ε' γ γ' p : ℝ} (hκ : ‖K‖ ≤ κ) (hκ' : ‖K'‖ ≤ κ') (hε : ‖E‖ ≤ ε) (hε' : ‖E'‖ ≤ ε')
    (hγ : ‖G‖ ≤ γ) (hγ' : ‖G'‖ ≤ γ') (hQ : ‖Q‖ ≤ 1) (hp : ‖Q * K' - c₀ • (K * Q)‖ ≤ p) :
    ‖K * (G * Q * E' + (E * G + G * E) * Q
        - c₀ • (Q * E' * G' + Q * (E' * G' + G' * E'))) * K'‖
      ≤ κ * ε * γ * p + ‖c₀‖ * (κ * ε * 1) + ε * 1 * κ' + 2 * (‖c₀‖ * (κ * 1 * ε'))
        + p * γ' * ε' * κ' := by
  rw [phi_extra_eq K G E K' G' E' Q c₀ hKG hGK hGK' hKG']
  have t1 : ‖K * E * G * (Q * K' - c₀ • (K * Q))‖ ≤ κ * ε * γ * p :=
    opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hκ hε) hγ) hp
  have t2 : ‖c₀ • (K * E * Q)‖ ≤ ‖c₀‖ * (κ * ε * 1) :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hκ hε) hQ) (norm_nonneg _))
  have t3 : ‖E * Q * K'‖ ≤ ε * 1 * κ' :=
    opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hε hQ) hκ'
  have t4 : ‖c₀ • (K * Q * E')‖ ≤ ‖c₀‖ * (κ * 1 * ε') :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
      (opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hκ hQ) hε') (norm_nonneg _))
  have t6 : ‖(Q * K' - c₀ • (K * Q)) * G' * E' * K'‖ ≤ p * γ' * ε' * κ' :=
    opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ (opNorm_mul_le_of_le _ _ hp hγ') hε') hκ'
  have n1 := norm_add_le (K * E * G * (Q * K' - c₀ • (K * Q)) + c₀ • (K * E * Q) + E * Q * K'
    - c₀ • (K * Q * E') - c₀ • (K * Q * E')) ((Q * K' - c₀ • (K * Q)) * G' * E' * K')
  have n2 := norm_sub_le (K * E * G * (Q * K' - c₀ • (K * Q)) + c₀ • (K * E * Q) + E * Q * K'
    - c₀ • (K * Q * E')) (c₀ • (K * Q * E'))
  have n3 := norm_sub_le (K * E * G * (Q * K' - c₀ • (K * Q)) + c₀ • (K * E * Q) + E * Q * K')
    (c₀ • (K * Q * E'))
  have n4 := norm_add_le (K * E * G * (Q * K' - c₀ • (K * Q)) + c₀ • (K * E * Q)) (E * Q * K')
  have n5 := norm_add_le (K * E * G * (Q * K' - c₀ • (K * Q))) (c₀ • (K * E * Q))
  linarith

end Norms

/-! ## DR4. The scales of the one-loop instrument -/

section Scales

open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.TwoCentredStepsWithTheVariablePenaltyAndTheResponseToASource4D
open Aperanton.UniformBoundsForTheStapledAndCentredJetAverages4D
open Aperanton.UniformOperatorBoundsOnAllWilsonAliasSums4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.FreeWilsonPropagatorsForEveryOddTripleAndEverySpin4D
open Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

/-- `DR4` (`kap`). The bound of the free propagators of the depth `J`: `(N_J / 4)²`. -/
noncomputable def kap (M J : ℕ) : ℝ := ((levelSide M J : ℝ) / 4) ^ 2

/-- `DR4` (`eps`). The bound of the second orders of the roots of the radii of the depth `J`:
`4⁻ᴶ phaseCost²`. -/
noncomputable def eps (J : ℕ) : ℝ := levelAmplitude J ^ 2 * phaseCost ^ 2

/-- `DR4` (`omg`). The product of the two bounds at one depth: `(M / 4)² phaseCost²`. -/
noncomputable def omg (M : ℕ) : ℝ := ((M : ℝ) / 4) ^ 2 * phaseCost ^ 2

theorem omg_nonneg (M : ℕ) : 0 ≤ omg M := by
  unfold omg
  positivity

theorem side_mul_amplitude (M J : ℕ) : (levelSide M J : ℝ) * levelAmplitude J = M := by
  have h2 : ((2 : ℝ) ^ J) ≠ 0 := pow_ne_zero J two_ne_zero
  rw [level_side_eq, levelAmplitude, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm ((2 : ℝ) ^ J) (M : ℝ), mul_assoc, mul_inv_cancel₀ h2, mul_one]

/-- `DR4` (`kap_mul_eps`). The side of a depth times its amplitude is the side of the depth
zero: the bound of the propagators times the bound of the second orders does not depend on the
depth. -/
theorem kap_mul_eps (M J : ℕ) : kap M J * eps J = omg M := by
  unfold kap eps omg
  have h := side_mul_amplitude M J
  calc ((levelSide M J : ℝ) / 4) ^ 2 * (levelAmplitude J ^ 2 * phaseCost ^ 2)
      = ((levelSide M J : ℝ) * levelAmplitude J / 4) ^ 2 * phaseCost ^ 2 := by ring
    _ = ((M : ℝ) / 4) ^ 2 * phaseCost ^ 2 := by rw [h]

theorem kap_succ (M J : ℕ) : kap M (J + 1) = 4 * kap M J := by
  unfold kap
  have h : (levelSide M (J + 1) : ℝ) = 2 * (levelSide M J : ℝ) := by
    have h0 : levelSide M (J + 1) = 2 * levelSide M J := by rw [levelSide]
    rw [h0, Nat.cast_mul, Nat.cast_ofNat]
  rw [h]
  ring

theorem eps_succ (J : ℕ) : eps (J + 1) = eps J / 4 := by
  unfold eps
  rw [level_succ]
  ring

theorem allG_c0 (M : ℕ) (c s : Bool) (T : Triple) (J : ℕ) :
    (allG M c s T J).map Jet2.c0
      = Matrix.blockDiagonal fun w ↦
          (oneG (levelSide M J) c s (wordTriple M T J w)).map Jet2.c0 := by
  rw [allG, amplitude_c0, map_c0_blockDiagonal]

theorem det_allG_c0_ne_zero (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (J : ℕ) :
    det ((allG M c s T J).map Jet2.c0) ≠ 0 :=
  det_ne_zero_of_posRe (all_positive M hM c s T J)

/-- `DR4` (`norm_inv_allG_c0_le`). The free propagators of the depth `J` at zero amplitude
have the operator norm at most `(N_J / 4)²`. -/
theorem norm_inv_allG_c0_le (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (J : ℕ) :
    ‖((allG M c s T J).map Jet2.c0)⁻¹‖ ≤ kap M J := by
  have hN : 3 ≤ levelSide M J := hM.trans (level_side_ge M J)
  have hinv : (Matrix.blockDiagonal fun w : Word J ↦
        (oneG (levelSide M J) c s (wordTriple M T J w)).map Jet2.c0)⁻¹
      = Matrix.blockDiagonal fun w : Word J ↦
          ((oneG (levelSide M J) c s (wordTriple M T J w)).map Jet2.c0)⁻¹ :=
    inv_blockDiagonal _ fun w ↦ isUnit_iff_ne_zero.mpr
      (det_ne_zero_of_posRe (posRe_vecOp_c0 (levelSide M J) hN c s _ _ _))
  unfold kap
  rw [allG_c0, hinv]
  refine norm_alias_sum _ (sq_nonneg _) fun w ↦ ?_
  have h := vector_propagator_bound (levelSide M J) hN c s (wordTriple M T J w).1
    (wordTriple M T J w).2.1 (wordTriple M T J w).2.2 0
  have e : coefficientNorm 0 (freeProp (vecOp (complexPhases (levelSide M J)) (levelSide M J)
      c s (wordTriple M T J w).1 (wordTriple M T J w).2.1 (wordTriple M T J w).2.2))
      = ‖((vecOp (complexPhases (levelSide M J)) (levelSide M J) c s (wordTriple M T J w).1
          (wordTriple M T J w).2.1 (wordTriple M T J w).2.2).map Jet2.c0)⁻¹‖ := by
    unfold coefficientNorm
    rw [map_c0_freeProp]
    ring
  rw [e] at h
  exact h

theorem norm_allV_scaled_le (M j : ℕ) (i : levelIdx M j) : ‖allV M j i‖ ≤ eps j := by
  obtain ⟨ha0, -⟩ := level_range j
  have hv0 := phaseVariance_nonneg (levelSide M j) i.1.1 i.1.2
  have hv := phase_variance_le (levelSide M j) i.1.1 i.1.2
  have hm := mul_le_mul_of_nonneg_left hv (sq_nonneg (levelAmplitude j))
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  unfold allV eps
  rw [norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hv0, h4]
  linarith

/-- `DR4` (`norm_diagonal_neg_allV_le`). The second orders of the inverse roots of the radii of
the depth `J` have the operator norm at most `4⁻ᴶ phaseCost²`. -/
theorem norm_diagonal_neg_allV_le (M j : ℕ) : ‖Matrix.diagonal (-allV M j)‖ ≤ eps j := by
  have h0 : 0 ≤ eps j := by
    unfold eps
    positivity
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun i ↦ ?_
  rw [Pi.neg_apply, norm_neg]
  exact norm_allV_scaled_le M j i

/-- `DR4` (`norm_allQ_c0_le`). At zero amplitude the two maps of root 1628's tower have the
operator norm at most `1`. -/
theorem norm_allQ_c0_le (M : ℕ) [NeZero M] (c : Bool) (T : Triple) (J : ℕ) :
    ‖(allQ M c T J).map Jet2.c0‖ ≤ 1 ∧ ‖(allQd M c T J).map Jet2.c0‖ ≤ 1 := by
  have h : coefficientNorm towerWeight (allQd M c T J) ≤ 1 := (tower_contraction M c T J).2
  have hd : ‖(allQd M c T J).map Jet2.c0‖ ≤ 1 := by
    unfold coefficientNorm at h
    have h1 := mul_nonneg tower_weight_positive.le (norm_nonneg ((allQd M c T J).map Jet2.c1))
    have h2 := mul_nonneg (sq_nonneg towerWeight)
      (norm_nonneg ((allQd M c T J).map Jet2.c2))
    linarith
  refine ⟨?_, hd⟩
  have e : ‖(allQ M c T J).map Jet2.c0‖ = ‖(allQd M c T J).map Jet2.c0‖ := by
    rw [all_adjoint, Matrix.l2_opNorm_conjTranspose]
  rw [e]
  exact hd

section Ceiling

open Aperanton.UniformJetBoundsOnTheWilsonBackgroundSteps4D
open Aperanton.QuantitativeAntiperiodicFloorAndTheFourthOrderDispersionDefect4D
open Aperanton.OperatorBoundsFromTheUnnormalisedWilsonPlaneWaves4D

theorem normSq_one_sub_le_four {z : ℂ} (hz : ‖z‖ = 1) : Complex.normSq (1 - z) ≤ 4 := by
  have h : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  rw [Complex.normSq_eq_norm_sq]
  calc ‖1 - z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 4 := by norm_num

theorem normSq_one_sub_oddPhase_le (N k : ℕ) : Complex.normSq (1 - oddPhase N k) ≤ 4 :=
  normSq_one_sub_le_four (phase_unit N (2 * k + 1))

/-- `DR4` (`dispersion_le`). The dispersion of the free operators, a sum of four squared chords
of the unit circle, is at most `16`. -/
theorem dispersion_le (N n₂ n₃ n₄ q : ℕ) : dispersion N n₂ n₃ n₄ q ≤ 16 := by
  have e : dispersion N n₂ n₃ n₄ q = Complex.normSq (1 - oddPhase N q)
      + Complex.normSq (1 - oddPhase N n₂) + Complex.normSq (1 - oddPhase N n₃)
      + Complex.normSq (1 - oddPhase N n₄) := rfl
  rw [e]
  linarith [normSq_one_sub_oddPhase_le N q, normSq_one_sub_oddPhase_le N n₂,
    normSq_one_sub_oddPhase_le N n₃, normSq_one_sub_oddPhase_le N n₄]

/-- `DR4` (`norm_vecOp_c0_le`). At zero amplitude the free vector operator of a side `N ≥ 3`
has the operator norm at most `16`: on the plane waves of root 1629 it is the multiplication
by the dispersion. -/
theorem norm_vecOp_c0_le (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n₂ n₃ n₄ : ℕ) :
    ‖(vecOp (complexPhases N) N c s n₂ n₃ n₄).map Jet2.c0‖ ≤ 16 := by
  have hp : 0 < N := by omega
  have hu : IsUnit ((vecOp (complexPhases N) N c s n₂ n₃ n₄).map Jet2.c0).det :=
    isUnit_iff_ne_zero.mpr (det_ne_zero_of_posRe (posRe_vecOp_c0 N hN c s n₂ n₃ n₄))
  have h0 : ∀ q, 0 < dispersion N n₂ n₃ n₄ q := fun q ↦
    lt_of_lt_of_le (by positivity) (dispersion_floor N hp n₂ n₃ n₄ q)
  have hd : ∀ j : Fin 4 × Fin N, invSymbol 4 N n₂ n₃ n₄ j ≠ 0 := fun j ↦ by
    change ((dispersion N n₂ n₃ n₄ j.2.val : ℂ))⁻¹ ≠ 0
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (h0 j.2.val).ne')
  have h := multiplier_inverse (vector_inverse N hN c s n₂ n₃ n₄)
    (Matrix.isUnit_nonsing_inv_det _ hu) hd
  rw [Matrix.nonsing_inv_nonsing_inv _ hu] at h
  refine multiplier_norm (Nat.cast_ne_zero.mpr hp.ne') (wave_sq 4 N hp) h (by norm_num)
    fun j ↦ ?_
  change ‖((dispersion N n₂ n₃ n₄ j.2.val : ℂ)⁻¹)⁻¹‖ ≤ 16
  rw [inv_inv, Complex.norm_real, Real.norm_of_nonneg (h0 j.2.val).le]
  exact dispersion_le N n₂ n₃ n₄ j.2.val

/-- `DR4` (`norm_allG_c0_le`). At zero amplitude the free operators of every depth have the
operator norm at most `16`. -/
theorem norm_allG_c0_le (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (J : ℕ) :
    ‖(allG M c s T J).map Jet2.c0‖ ≤ 16 := by
  have hN : 3 ≤ levelSide M J := hM.trans (level_side_ge M J)
  rw [allG_c0]
  exact norm_alias_sum _ (by norm_num) fun w ↦ norm_vecOp_c0_le (levelSide M J) hN c s
    (wordTriple M T J w).1 (wordTriple M T J w).2.1 (wordTriple M T J w).2.2

end Ceiling

end Scales

/-! ## DR5. The four defect bounds for the maps between the radii -/

section Transfer

open Aperanton.VariableSharpnessOfTheStapledJet4D
open Aperanton.AmplitudeSubstitutionAtEveryGaussianWilsonLevel4D
open Aperanton.AllLevelsOfTheCentredWilsonFourierReading4D
open Aperanton.OneWeightForTheCentredWilsonTowerAtAllDepths4D

theorem cG_eq (M : ℕ) (c s : Bool) (T : Triple) (J : ℕ) :
    cG M c s T J = diagJet (-allV M J) * allG M c s T J * diagJet (-allV M J) := by
  unfold cG
  rw [inv_allT]

theorem cQ_eq (M : ℕ) (c : Bool) (T : Triple) (J : ℕ) :
    cQ M c T J = allQ M c T J * diagJet (-allV M (J + 1)) := by
  unfold cQ
  rw [inv_allT]

theorem cQd_eq (M : ℕ) (c : Bool) (T : Triple) (J : ℕ) :
    cQd M c T J = diagJet (-allV M (J + 1)) * allQd M c T J := by
  unfold cQd
  rw [inv_allT]

/-- `DR5` (`jn_theta_cG_le`). The first unit defect of the free operators between the inverse
roots of the radii: at most the one of root 1628's tower plus `2 t² omg M Γ`. -/
theorem jn_theta_cG_le {t : ℝ} (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) {Γ : ℝ}
    (hΓ : ∀ J, ‖(allG M c s T J).map Jet2.c0‖ ≤ Γ) (J : ℕ) :
    jn (opLevelNorm (levelIdx M)) t J J (1 - freeProp (cG M c s T J) * cG M c s T J)
      ≤ jn (opLevelNorm (levelIdx M)) t J J
          (1 - freeProp (allG M c s T J) * allG M c s T J)
        + t ^ 2 * (2 * (omg M * Γ)) := by
  rw [cG_eq]
  refine (jn_theta_conj_le (levelIdx M) (-allV M J) (allG M c s T J)).trans ?_
  have hn := norm_theta_extra_le _ _ _ (norm_inv_allG_c0_le M hM c s T J)
    (norm_diagonal_neg_allV_le M J) (hΓ J)
  rw [kap_mul_eps] at hn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (sq_nonneg t))

/-- `DR5` (`jn_theta'_cG_le`). The second unit defect. -/
theorem jn_theta'_cG_le {t : ℝ} (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) {Γ : ℝ}
    (hΓ : ∀ J, ‖(allG M c s T J).map Jet2.c0‖ ≤ Γ) (J : ℕ) :
    jn (opLevelNorm (levelIdx M)) t J J (1 - cG M c s T J * freeProp (cG M c s T J))
      ≤ jn (opLevelNorm (levelIdx M)) t J J
          (1 - allG M c s T J * freeProp (allG M c s T J))
        + t ^ 2 * (2 * (omg M * Γ)) := by
  rw [cG_eq]
  refine (jn_theta'_conj_le (levelIdx M) (-allV M J) (allG M c s T J)).trans ?_
  have hn := norm_theta'_extra_le _ _ _ (norm_inv_allG_c0_le M hM c s T J)
    (norm_diagonal_neg_allV_le M J) (hΓ J)
  rw [kap_mul_eps] at hn
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (sq_nonneg t))

/-- `DR5` (`jn_alpha_c_le`). The defect of the composed maps between the radii: at most the one
of root 1628's tower plus `t² ‖c₀‖ omg M`, `c₀` the value of the intertwining factor. -/
theorem jn_alpha_c_le {t : ℝ} (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (cj : Jet2 ℂ)
    (J : ℕ) :
    jn (opLevelNorm (levelIdx M)) t J J
        (freeProp (cG M c s T J) * (cj • (cQ M c T J * cQd M c T J) - 1))
      ≤ jn (opLevelNorm (levelIdx M)) t J J
          (freeProp (allG M c s T J) * (cj • (allQ M c T J * allQd M c T J) - 1))
        + t ^ 2 * (‖cj.c0‖ * omg M) := by
  have : NeZero M := ⟨by omega⟩
  rw [cG_eq, cQ_eq, cQd_eq]
  refine (jn_alpha_conj_le (levelIdx M) (-allV M J) (-allV M (J + 1)) (allG M c s T J)
    (allQ M c T J) (allQd M c T J) cj).trans ?_
  obtain ⟨hQ, hQd⟩ := norm_allQ_c0_le M c T J
  have hn := norm_alpha_extra_le _ _ _ _ cj.c0 (norm_inv_allG_c0_le M hM c s T J)
    (norm_diagonal_neg_allV_le M (J + 1)) hQ hQd
  have hp : kap M J * eps (J + 1) = omg M / 4 := by
    rw [eps_succ, ← mul_div_assoc, kap_mul_eps]
  rw [hp] at hn
  have h0 : 0 ≤ ‖cj.c0‖ * omg M := mul_nonneg (norm_nonneg _) (omg_nonneg M)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn.trans ?_) (sq_nonneg t))
  linarith

theorem phi_arith {a a' b b' w Γ p c : ℝ} (hab : a * b = w) (ha'b : a' * b = 4 * w)
    (hab' : a * b' = w / 4) (ha'b' : a' * b' = w) (hc : 0 ≤ c) (hw : 0 ≤ w) :
    a * b * Γ * p + c * (a * b * 1) + b * 1 * a' + 2 * (c * (a * 1 * b')) + p * Γ * b' * a'
      ≤ 2 * (w * Γ) * p + (4 + 2 * c) * w := by
  have e1 : a * b * Γ * p = w * Γ * p := by rw [hab]
  have e2 : c * (a * b * 1) = c * w := by rw [mul_one, hab]
  have e3 : b * 1 * a' = 4 * w := by rw [mul_one, mul_comm, ha'b]
  have e4 : 2 * (c * (a * 1 * b')) = 2 * (c * (w / 4)) := by rw [mul_one, hab']
  have e5 : p * Γ * b' * a' = p * Γ * w := by rw [mul_assoc (p * Γ), mul_comm b' a', ha'b']
  rw [e1, e2, e3, e4, e5]
  nlinarith [mul_nonneg hc hw]

/-- `DR5` (`jn_phi_c_le`). The intertwining defect between the radii: at most a bound `p` of the
one of root 1628's tower plus `t² (2 omg M Γ p + (4 + 2 ‖c₀‖) omg M)`. -/
theorem jn_phi_c_le {t : ℝ} (ht : 0 ≤ t) (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple)
    (cj : Jet2 ℂ) {Γ p : ℝ} (hΓ : ∀ J, ‖(allG M c s T J).map Jet2.c0‖ ≤ Γ) (J : ℕ)
    (hφ : jn (opLevelNorm (levelIdx M)) t J (J + 1)
      (freeProp (allG M c s T J) * (allG M c s T J * allQ M c T J
        - cj • (allQ M c T J * allG M c s T (J + 1))) * freeProp (allG M c s T (J + 1))) ≤ p) :
    jn (opLevelNorm (levelIdx M)) t J (J + 1)
        (freeProp (cG M c s T J) * (cG M c s T J * cQ M c T J
          - cj • (cQ M c T J * cG M c s T (J + 1))) * freeProp (cG M c s T (J + 1)))
      ≤ p + t ^ 2 * (2 * (omg M * Γ) * p + (4 + 2 * ‖cj.c0‖) * omg M) := by
  have : NeZero M := ⟨by omega⟩
  have hd := det_allG_c0_ne_zero M hM c s T J
  have hd' := det_allG_c0_ne_zero M hM c s T (J + 1)
  have hu := isUnit_iff_ne_zero.mpr hd
  have hu' := isUnit_iff_ne_zero.mpr hd'
  have hp0 : ‖(allQ M c T J).map Jet2.c0 * ((allG M c s T (J + 1)).map Jet2.c0)⁻¹
      - cj.c0 • (((allG M c s T J).map Jet2.c0)⁻¹ * (allQ M c T J).map Jet2.c0)‖ ≤ p := by
    rw [← map_c0_sandwich (allG M c s T J) (allG M c s T (J + 1)) (allQ M c T J) cj hd hd']
    exact (norm_c0_le_jn (levelIdx M) ht _).trans hφ
  have hn := norm_phi_extra_le ((allG M c s T J).map Jet2.c0)⁻¹ ((allG M c s T J).map Jet2.c0)
    (Matrix.diagonal (-allV M J)) ((allG M c s T (J + 1)).map Jet2.c0)⁻¹
    ((allG M c s T (J + 1)).map Jet2.c0) (Matrix.diagonal (-allV M (J + 1)))
    ((allQ M c T J).map Jet2.c0) cj.c0 (Matrix.nonsing_inv_mul _ hu)
    (Matrix.mul_nonsing_inv _ hu) (Matrix.mul_nonsing_inv _ hu') (Matrix.nonsing_inv_mul _ hu')
    (norm_inv_allG_c0_le M hM c s T J) (norm_inv_allG_c0_le M hM c s T (J + 1))
    (norm_diagonal_neg_allV_le M J) (norm_diagonal_neg_allV_le M (J + 1)) (hΓ J) (hΓ (J + 1))
    (norm_allQ_c0_le M c T J).1 hp0
  have p10 : kap M (J + 1) * eps J = 4 * omg M := by
    rw [kap_succ, mul_assoc, kap_mul_eps]
  have p01 : kap M J * eps (J + 1) = omg M / 4 := by
    rw [eps_succ, ← mul_div_assoc, kap_mul_eps]
  have ha := phi_arith (Γ := Γ) (p := p) (kap_mul_eps M J) p10 p01 (kap_mul_eps M (J + 1))
    (norm_nonneg cj.c0) (omg_nonneg M)
  rw [cG_eq, cG_eq, cQ_eq]
  refine (jn_phi_conj_le (levelIdx M) (-allV M J) (-allV M (J + 1)) (allG M c s T J)
    (allG M c s T (J + 1)) (allQ M c T J) cj).trans ?_
  rw [(pDiff1_pure (-allV M J) (-allV M (J + 1)) (allG M c s T J) (allQ M c T J)).2,
    (pDiff2_pure (-allV M (J + 1)) (allQ M c T J) (allG M c s T (J + 1))).2]
  exact add_le_add hφ (mul_le_mul_of_nonneg_left (hn.trans ha) (sq_nonneg t))

/-- `DR5` (`defects_between_the_radii`). THE FOUR DEFECT FIELDS FOR THE MAPS BETWEEN THE RADII
FROM THOSE OF ROOT 1628'S TOWER. With bounds `θ`, `θ'` of the two unit defects of the free
propagators of the tower and `α 2 ^ J`, `φ 2 ^ J` of the defect of the composed maps and of the
intertwining defect, the same four defects of `cG`, `cQ`, `cQd` have the bounds
`θ + 32 t² omg M`, `θ' + 32 t² omg M`, `(α + t² ‖c₀‖ omg M) 2 ^ J` and
`(φ + t² (32 omg M φ + (4 + 2 ‖c₀‖) omg M)) 2 ^ J`. -/
theorem defects_between_the_radii {t : ℝ} (ht : 0 ≤ t) (M : ℕ) (hM : 3 ≤ M) (c s : Bool)
    (T : Triple) (cj : Jet2 ℂ) {θ θ' α φ : ℝ}
    (hθ : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - freeProp (allG M c s T J) * allG M c s T J) ≤ θ)
    (hθ' : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - allG M c s T J * freeProp (allG M c s T J)) ≤ θ')
    (hα : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (freeProp (allG M c s T J) * (cj • (allQ M c T J * allQd M c T J) - 1)) ≤ α * 2 ^ J)
    (hφ : ∀ J, jn (opLevelNorm (levelIdx M)) t J (J + 1)
      (freeProp (allG M c s T J) * (allG M c s T J * allQ M c T J
        - cj • (allQ M c T J * allG M c s T (J + 1))) * freeProp (allG M c s T (J + 1)))
        ≤ φ * 2 ^ J) :
    (∀ J, jn (opLevelNorm (levelIdx M)) t J J
        (1 - freeProp (cG M c s T J) * cG M c s T J) ≤ θ + t ^ 2 * (2 * (omg M * 16)))
    ∧ (∀ J, jn (opLevelNorm (levelIdx M)) t J J
        (1 - cG M c s T J * freeProp (cG M c s T J)) ≤ θ' + t ^ 2 * (2 * (omg M * 16)))
    ∧ (∀ J, jn (opLevelNorm (levelIdx M)) t J J
        (freeProp (cG M c s T J) * (cj • (cQ M c T J * cQd M c T J) - 1))
          ≤ (α + t ^ 2 * (‖cj.c0‖ * omg M)) * 2 ^ J)
    ∧ (∀ J, jn (opLevelNorm (levelIdx M)) t J (J + 1)
        (freeProp (cG M c s T J) * (cG M c s T J * cQ M c T J
          - cj • (cQ M c T J * cG M c s T (J + 1))) * freeProp (cG M c s T (J + 1)))
          ≤ (φ + t ^ 2 * (2 * (omg M * 16) * φ + (4 + 2 * ‖cj.c0‖) * omg M)) * 2 ^ J) := by
  have hΓ : ∀ J, ‖(allG M c s T J).map Jet2.c0‖ ≤ 16 := fun J ↦ norm_allG_c0_le M hM c s T J
  refine ⟨fun J ↦ ?_, fun J ↦ ?_, fun J ↦ ?_, fun J ↦ ?_⟩
  · exact (jn_theta_cG_le M hM c s T hΓ J).trans (add_le_add (hθ J) le_rfl)
  · exact (jn_theta'_cG_le M hM c s T hΓ J).trans (add_le_add (hθ' J) le_rfl)
  · have h := (jn_alpha_c_le M hM c s T cj J).trans (add_le_add (hα J) le_rfl)
    have h1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ t ^ 2 * (‖cj.c0‖ * omg M) :=
      mul_nonneg (sq_nonneg t) (mul_nonneg (norm_nonneg _) (omg_nonneg M))
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  · have h := jn_phi_c_le ht M hM c s T cj hΓ J (hφ J)
    have h1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ t ^ 2 * ((4 + 2 * ‖cj.c0‖) * omg M) :=
      mul_nonneg (sq_nonneg t) (mul_nonneg (by positivity) (omg_nonneg M))
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith

/-- `DR5` (`tendsto_logDetJet2_top_matrixPenalty_of_tower_defects`). THE CONVERGENCE AT THE TOP
OF THE TOWER WITH THE MATRIX PENALTY OF THE RADII, FROM THE FOUR DEFECT BOUNDS OF ROOT 1628'S
TOWER. For `M ≥ 3`, a weight `0 < t ≤ w1`, sharpnesses with a positive floor and the four
defect bounds of root 1585 for `allG`, `allQ`, `allQd` with the growth `2 ^ J`: the
second-order coefficient of the log determinant at the top of the tower of the centred steps
with the matrix penalty converges. -/
theorem tendsto_logDetJet2_top_matrixPenalty_of_tower_defects {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ w1) (M : ℕ) (hM : 3 ≤ M) (c s : Bool) (T : Triple) (b : ℕ → ℝ) (cj : Jet2 ℂ)
    {b₀ θ θ' α φ : ℝ} (hb₀ : 0 < b₀) (hfloor : ∀ k, b₀ ≤ b k)
    (hθ : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - freeProp (allG M c s T J) * allG M c s T J) ≤ θ)
    (hθ' : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (1 - allG M c s T J * freeProp (allG M c s T J)) ≤ θ')
    (hα : ∀ J, jn (opLevelNorm (levelIdx M)) t J J
      (freeProp (allG M c s T J) * (cj • (allQ M c T J * allQd M c T J) - 1)) ≤ α * 2 ^ J)
    (hφ : ∀ J, jn (opLevelNorm (levelIdx M)) t J (J + 1)
      (freeProp (allG M c s T J) * (allG M c s T J * allQ M c T J
        - cj • (allQ M c T J * allG M c s T (J + 1))) * freeProp (allG M c s T (J + 1)))
        ≤ φ * 2 ^ J) :
    ∃ ℓ : ℂ, Tendsto (fun J ↦ logDetJet2 (vdescend (levelIdx M) (allP M c T) (allPd M c T)
      (allT M) b J (allG M c s T J))) atTop (𝓝 ℓ) := by
  obtain ⟨h1, h2, h3, h4⟩ := defects_between_the_radii ht.le M hM c s T cj hθ hθ' hα hφ
  exact tendsto_logDetJet2_top_matrixPenalty ht ht1 M hM c s T b cj hb₀ hfloor h1 h2 h3 h4

end Transfer

end Aperanton.DefectBoundsBetweenTheRadiiFromThoseOfTheScalarTower4D
