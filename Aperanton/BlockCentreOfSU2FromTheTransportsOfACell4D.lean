/-
  Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
  The block centre of SU(2): from the mean of the 384 transports of root 469 that run from the
  doubled site of a coarse site to the sixteen corners of its cell, an element of SU(2) at
  every coarse site, defined at every fine field, continuous in the fine field, and conjugated
  by a coarse gauge transformation that is lifted constantly to each cell.
-/
import Aperanton.CovariantStapledBlockGauge4D

set_option linter.style.header false

/-!
# The block centre of SU(2) from the transports of a cell

## What it binds
Root 469's transports `fwdTransPath U z η σ` (from the site `z` to the corner `η`, the four
directions taken in the order `σ`), its doubled site `dblSite4D`, its lift `fineLiftGauge` of a
coarse gauge function, constant on each cell, the gauge change `gaugeTransform4D` of a link
field, and the group `SU2Group` with its two-dimensional carrier.

## The hypothesis field it supplies
The Haar identity of the centred stapled kernel (the module
`HaarIdentityOfTheCentredStapledKernel4D`, `integral_centred_stapledBlockKer`) takes a map `H`
from fine fields to coarse gauge functions with two hypotheses: `hH`, its continuity, and
`hcov`, the block conjugation law. This module supplies both for the group SU(2):
`continuous_blockCentre` and `blockCentre_blockLift`. It is the first calculation of the order
of work of 2026-12-19 on the stapled Wilson step: for the two-dimensional carrier, with `A` the
mean of the transports of a cell, `S = (A - Aᴴ)/2` and the centre `(1 + S)/√(1 + ‖S‖²/2)`.

## What it defines and proves
* `BC1` (`fsq`, `det_eq_half_fsq`, `mul_self_of_skew_traceless`). THE QUATERNION IDENTITY. For a
  traceless skew-Hermitian two by two matrix `S`: `S * S = -(‖S‖²/2) • 1` and
  `det S = ‖S‖²/2`, with `‖S‖²` the squared Frobenius norm `fsq S`.
* `BC2` (`centreMat`, `centreMat_conjTranspose_mul`, `centreMat_det`, `centreMat_conj`). THE
  CENTRE `(1 + S)/√(1 + ‖S‖²/2)` of such a matrix is unitary of determinant one, also at
  `S = 0`, and the centre of `k S kᴴ` is `k (centre S) kᴴ` for every unitary `k`.
* `BC3` (`transEnd`, `fwdTransPath_gauge`, `transEnd_apply`, `fineLiftGauge_cell`,
  `fwdTransPath_blockLift`). THE TRANSPORTS OF A CELL, for every group. A transport takes a
  gauge transformation at its two ends; it ends at the corner `η` for every order `σ`; the lift
  of a coarse gauge function takes the value at `y` at every corner of the cell of `y`; so
  under the lift of `k` every transport from the doubled site of `y` inside its cell is
  conjugated by `k y`.
* `BC4` (`mat`, `cellMean`, `cellSkew`, `blockCentre`, `cellMean_blockLift`,
  `blockCentre_blockLift`). THE BLOCK CENTRE AND ITS CONJUGATION LAW. `cellMean U y` is the mean
  in the carrier of the 384 transports of the cell of `y`, `cellSkew U y` its skew-Hermitian
  part, traceless because the trace of an element of SU(2) is real, and `blockCentre U y` the
  element of SU(2) whose matrix is the centre of `cellSkew U y`. Under the lift of `k`:
  `blockCentre (gaugeTransform4D (fineLiftGauge k) U) y = k y * blockCentre U y * (k y)⁻¹`.
* `BC5` (`continuous_blockCentre`). The block centre is a continuous function of the fine
  field.

## From which hypotheses
`BC1`, `BC2`: `Sᴴ = -S` and `trace S = 0`; the conjugation of `BC2`: `k` unitary. `BC3`, `BC4`:
the fine sides are twice the coarse sides, `Nf μ = 2 * Nc μ`. `BC5`: none.

## How it meets the other roots
Root 469 holds the transports, the stapled kernel and its covariance under every gauge change
of the fine field. Root 849 holds the Haar measure of the coarse gauge functions and its
invariance under left translations. The module `HaarIdentityOfTheCentredStapledKernel4D` takes
the block centre of this module as its map `H`.

## The domain of the theorems
`BC1`, `BC2`: two by two complex matrices. `BC3`: every group. `BC4`, `BC5`: the group SU(2)
with its two-dimensional carrier, every pair of boxes with `Nf μ = 2 * Nc μ`.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D

namespace Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

/-! ### Traceless skew-Hermitian two by two matrices -/

/-- `BC1` (`fsq`). The squared Frobenius norm of a two by two complex matrix. -/
def fsq (S : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq (S 0 0) + Complex.normSq (S 0 1) + Complex.normSq (S 1 0)
    + Complex.normSq (S 1 1)

theorem fsq_nonneg (S : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ fsq S := by
  unfold fsq
  have h0 := Complex.normSq_nonneg (S 0 0)
  have h1 := Complex.normSq_nonneg (S 0 1)
  have h2 := Complex.normSq_nonneg (S 1 0)
  have h3 := Complex.normSq_nonneg (S 1 1)
  linarith

theorem skew_entries {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S) (i j : Fin 2) :
    starRingEnd ℂ (S j i) = -S i j := by
  have h := congrFun (congrFun hS i) j
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
  exact h

theorem fsq_cast {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S) (ht : S.trace = 0) :
    ((fsq S : ℝ) : ℂ) = -(2 * (S 0 0 * S 0 0 + S 0 1 * S 1 0)) := by
  have e00 := skew_entries hS 0 0
  have e01 := skew_entries hS 1 0
  have e10 := skew_entries hS 0 1
  have e11 := skew_entries hS 1 1
  have ht' : S 0 0 + S 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at ht
    exact ht
  unfold fsq
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, e00, e01,
    e10, e11]
  linear_combination (S 0 0 - S 1 1) * ht'

/-- `BC1` (`det_eq_half_fsq`). The determinant of a traceless skew-Hermitian two by two
matrix is half its squared Frobenius norm. -/
theorem det_eq_half_fsq {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S) (ht : S.trace = 0) :
    S.det = ((fsq S / 2 : ℝ) : ℂ) := by
  have hc := fsq_cast hS ht
  have ht' : S 0 0 + S 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at ht
    exact ht
  rw [Matrix.det_fin_two]
  push_cast
  rw [hc]
  linear_combination (S 0 0) * ht'

/-- `BC1` (`mul_self_of_skew_traceless`). THE QUATERNION IDENTITY: the square of a traceless
skew-Hermitian two by two matrix is minus half its squared Frobenius norm times the
identity. -/
theorem mul_self_of_skew_traceless {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S)
    (ht : S.trace = 0) :
    S * S = -(((fsq S / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hc := fsq_cast hS ht
  have ht' : S 0 0 + S 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at ht
    exact ht
  have hhalf : ((fsq S / 2 : ℝ) : ℂ) = -(S 0 0 * S 0 0 + S 0 1 * S 1 0) := by
    push_cast
    rw [hc]
    ring
  rw [hhalf]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (S 0 1) * ht'
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (S 1 0) * ht'
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (S 1 1 - S 0 0) * ht'


/-! ### The centre matrix -/

/-- `BC2` (`centreMat`). THE CENTRE of a matrix `S`: `(1 + S) / √(1 + ‖S‖²/2)`. -/
noncomputable def centreMat (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt (1 + fsq S / 2))⁻¹ : ℝ) : ℂ) • (1 + S)

theorem scale_sq (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (((Real.sqrt (1 + fsq S / 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + fsq S / 2))⁻¹ : ℝ) : ℂ)
      * ((1 + fsq S / 2 : ℝ) : ℂ) = 1 := by
  have hpos : 0 < 1 + fsq S / 2 := by
    have := fsq_nonneg S
    linarith
  have hsq : Real.sqrt (1 + fsq S / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have h := Real.mul_self_sqrt hpos.le
  have hc : (Real.sqrt (1 + fsq S / 2))⁻¹ * (Real.sqrt (1 + fsq S / 2))⁻¹
      * (1 + fsq S / 2) = 1 := by
    calc (Real.sqrt (1 + fsq S / 2))⁻¹ * (Real.sqrt (1 + fsq S / 2))⁻¹ * (1 + fsq S / 2)
        = (Real.sqrt (1 + fsq S / 2))⁻¹ * (Real.sqrt (1 + fsq S / 2))⁻¹
            * (Real.sqrt (1 + fsq S / 2) * Real.sqrt (1 + fsq S / 2)) := by rw [h]
      _ = ((Real.sqrt (1 + fsq S / 2))⁻¹ * Real.sqrt (1 + fsq S / 2))
            * ((Real.sqrt (1 + fsq S / 2))⁻¹ * Real.sqrt (1 + fsq S / 2)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsq, mul_one]
  exact_mod_cast hc

/-- `BC2` (`centreMat_conjTranspose_mul`). The centre of a traceless skew-Hermitian matrix is
unitary. -/
theorem centreMat_conjTranspose_mul {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S)
    (ht : S.trace = 0) : (centreMat S)ᴴ * centreMat S = 1 := by
  have hSS := mul_self_of_skew_traceless hS ht
  have hstar : star (((Real.sqrt (1 + fsq S / 2))⁻¹ : ℝ) : ℂ)
      = (((Real.sqrt (1 + fsq S / 2))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hprod : (1 + -S) * (1 + S)
      = ((1 + fsq S / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : (1 + -S) * (1 + S) = 1 - S * S := by noncomm_ring
    rw [h1, hSS, sub_neg_eq_add]
    push_cast
    rw [add_smul, one_smul]
  unfold centreMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hS, hstar,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hprod, smul_smul, scale_sq, one_smul]

/-- `BC2` (`centreMat_det`). The centre of a traceless skew-Hermitian matrix has the
determinant one. -/
theorem centreMat_det {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S) (ht : S.trace = 0) :
    (centreMat S).det = 1 := by
  have hc := fsq_cast hS ht
  have ht' : S 0 0 + S 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at ht
    exact ht
  have hdet : (1 + S).det = ((1 + fsq S / 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne, zero_add]
    push_cast
    rw [hc]
    linear_combination (1 + S 0 0) * ht'
  unfold centreMat
  rw [Matrix.det_smul, Fintype.card_fin, hdet, pow_two, scale_sq]

/-- `BC2` (`centreMat_conj`). THE CENTRE CONJUGATES WITH ITS ARGUMENT: for a unitary `k`, the
centre of `k S kᴴ` is `k (centre S) kᴴ`. -/
theorem centreMat_conj {S k : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = -S) (ht : S.trace = 0)
    (hk : kᴴ * k = 1) (hk' : k * kᴴ = 1) :
    (k * S * kᴴ)ᴴ = -(k * S * kᴴ) ∧ (k * S * kᴴ).trace = 0
      ∧ centreMat (k * S * kᴴ) = k * centreMat S * kᴴ := by
  have hS' : (k * S * kᴴ)ᴴ = -(k * S * kᴴ) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have ht' : (k * S * kᴴ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul, ht]
  have hdetk : k.det * kᴴ.det = 1 := by
    rw [← Matrix.det_mul, hk', Matrix.det_one]
  have hdet : (k * S * kᴴ).det = S.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination S.det * hdetk
  have hf : fsq (k * S * kᴴ) = fsq S := by
    have h1 := det_eq_half_fsq hS' ht'
    have h2 := det_eq_half_fsq hS ht
    rw [hdet, h2] at h1
    have h3 := Complex.ofReal_injective h1
    linarith
  refine ⟨hS', ht', ?_⟩
  unfold centreMat
  rw [hf, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hk']

/-! ### The transports of a cell under a gauge transformation -/

open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D

section Transports

variable {G : Type*} [Group G] {Nf : Fin 4 → ℕ}

theorem condStepHol_gauge (g : Site4D Nf → G) (U : Link4D Nf → G) (y : Site4D Nf)
    (ν : Fin 4) (b : Bool) :
    condStepHol (gaugeTransform4D g U) y ν b
      = g y * condStepHol U y ν b * (g (condStepSite y ν b))⁻¹ := by
  cases b
  · simp [condStepHol, condStepSite]
  · simp [condStepHol, condStepSite, gaugeTransform4D]

/-- `BC3` (`transEnd`). The site where the transport of root 469's `fwdTransPath` ends. -/
def transEnd (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Site4D Nf :=
  condStepSite (condStepSite (condStepSite (condStepSite z (σ 0) (η (σ 0))) (σ 1) (η (σ 1)))
    (σ 2) (η (σ 2))) (σ 3) (η (σ 3))

/-- `BC3` (`fwdTransPath_gauge`). A transport takes a gauge transformation at its two ends. -/
theorem fwdTransPath_gauge (g : Site4D Nf → G) (U : Link4D Nf → G) (z : Site4D Nf)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (gaugeTransform4D g U) z η σ
      = g z * fwdTransPath U z η σ * (g (transEnd z η σ))⁻¹ := by
  unfold fwdTransPath transEnd
  dsimp only
  rw [condStepHol_gauge, condStepHol_gauge, condStepHol_gauge, condStepHol_gauge]
  group

theorem condStepSite_apply (w : Site4D Nf) (ν : Fin 4) (b : Bool) (μ : Fin 4) :
    condStepSite w ν b μ = w μ + (if b = true ∧ ν = μ then 1 else 0) := by
  cases b
  · simp [condStepSite]
  · by_cases h : ν = μ
    · subst h
      simp [condStepSite, shiftSite4D]
    · simp [condStepSite, shiftSite4D, h, Function.update_of_ne (Ne.symm h)]

theorem step_cond_iff (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (k μ : Fin 4) :
    (η (σ k) = true ∧ σ k = μ) ↔ (η μ = true ∧ k = σ.symm μ) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ h1, by rw [← h2, Equiv.symm_apply_apply]⟩
  · rintro ⟨h1, h2⟩
    have h3 : σ k = μ := by rw [h2, Equiv.apply_symm_apply]
    exact ⟨h3 ▸ h1, h3⟩

/-- `BC3` (`transEnd_apply`). The transport to the corner `η` ends at the corner `η`, for
every order `σ` of the four directions. -/
theorem transEnd_apply (z : Site4D Nf) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4))
    (μ : Fin 4) : transEnd z η σ μ = z μ + (if η μ = true then 1 else 0) := by
  unfold transEnd
  simp only [condStepSite_apply, step_cond_iff]
  generalize σ.symm μ = k₀
  by_cases h : η μ = true
  · fin_cases k₀ <;> simp [h]
  · simp [h]

omit [Group G] in
/-- `BC3` (`fineLiftGauge_cell`). The lift of a coarse gauge transformation, constant on
each cell, takes at every corner of the cell of `y` the value at `y`. -/
theorem fineLiftGauge_cell {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (k : Site4D Nc → G) (y : Site4D Nc) (w : Site4D Nf)
    (hw : ∀ μ, w μ = dblSite4D (Nf := Nf) y μ ∨ w μ = dblSite4D (Nf := Nf) y μ + 1) :
    fineLiftGauge (Nf := Nf) k w = k y := by
  unfold fineLiftGauge
  congr 1
  funext μ
  have hlt : (y μ).val < Nc μ := ZMod.val_lt (y μ)
  have hN := hNf μ
  rcases hw μ with h | h
  · rw [h]
    unfold dblSite4D
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mul_div_right _ (by decide : 0 < 2),
      ZMod.natCast_zmod_val]
  · rw [h]
    unfold dblSite4D
    rw [← Nat.cast_succ, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have e : (2 * (y μ).val + 1) / 2 = (y μ).val := by omega
    rw [e, ZMod.natCast_zmod_val]

/-- `BC3` (`fwdTransPath_blockLift`). UNDER A COARSE GAUGE TRANSFORMATION LIFTED CONSTANTLY
TO EACH CELL, EVERY TRANSPORT INSIDE THE CELL OF `y` IS CONJUGATED BY ITS VALUE AT `y`. -/
theorem fwdTransPath_blockLift {Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (k : Site4D Nc → G) (U : Link4D Nf → G)
    (y : Site4D Nc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    fwdTransPath (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) (dblSite4D y) η σ
      = k y * fwdTransPath U (dblSite4D y) η σ * (k y)⁻¹ := by
  have h1 : fineLiftGauge (Nf := Nf) k (dblSite4D y) = k y :=
    fineLiftGauge_cell hNf k y _ fun μ ↦ Or.inl rfl
  have h2 : fineLiftGauge (Nf := Nf) k (transEnd (dblSite4D y) η σ) = k y :=
    fineLiftGauge_cell hNf k y _ fun μ ↦ by
      rw [transEnd_apply]
      by_cases h : η μ = true
      · right
        simp [h]
      · left
        simp [h]
  rw [fwdTransPath_gauge, h1, h2]

end Transports

/-! ### The block centre of SU(2) -/

section SU2

/-- `BC4` (`mat`). The matrix of an element of SU(2) in its two-dimensional carrier. -/
def mat (g : SU2Group) : Matrix (Fin 2) (Fin 2) ℂ := (g.1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem mat_mul (g h : SU2Group) : mat (g * h) = mat g * mat h := rfl

theorem mat_conjTranspose_mul (g : SU2Group) : (mat g)ᴴ * mat g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp g.1.2

theorem mat_mul_conjTranspose (g : SU2Group) : mat g * (mat g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp g.1.2

theorem mat_inv (g : SU2Group) : mat g⁻¹ = (mat g)ᴴ := by
  have h1 : mat g⁻¹ * mat g = 1 := by
    rw [← mat_mul, inv_mul_cancel]
    rfl
  calc mat g⁻¹ = mat g⁻¹ * (mat g * (mat g)ᴴ) := by rw [mat_mul_conjTranspose, Matrix.mul_one]
    _ = (mat g⁻¹ * mat g) * (mat g)ᴴ := by rw [Matrix.mul_assoc]
    _ = (mat g)ᴴ := by rw [h1, Matrix.one_mul]

/-- The trace of an element of SU(2) is real. -/
theorem trace_mat_conjTranspose (g : SU2Group) : ((mat g)ᴴ).trace = (mat g).trace := by
  have hdet : (mat g).det = 1 := g.2
  have hadj : (mat g)ᴴ = (mat g).adjugate := by
    have h1 : (mat g).adjugate * mat g = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
    calc (mat g)ᴴ = ((mat g).adjugate * mat g) * (mat g)ᴴ := by rw [h1, Matrix.one_mul]
      _ = (mat g).adjugate * (mat g * (mat g)ᴴ) := by rw [Matrix.mul_assoc]
      _ = (mat g).adjugate := by rw [mat_mul_conjTranspose, Matrix.mul_one]
  rw [hadj, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

variable {Nc Nf : Fin 4 → ℕ}

/-- `BC4` (`cellMean`). The mean, in the carrier, of the 384 transports from the doubled site
of `y` to the sixteen corners of its cell, over the 24 orders of the four directions. -/
noncomputable def cellMean (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 384 : ℝ) : ℂ) • ∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
    mat (fwdTransPath U (dblSite4D y) η σ)

/-- `BC4` (`cellSkew`). Its skew-Hermitian part. -/
noncomputable def cellSkew (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (cellMean U y - (cellMean U y)ᴴ)

theorem cellSkew_conjTranspose (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    (cellSkew U y)ᴴ = -cellSkew U y := by
  unfold cellSkew
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, ← smul_neg, neg_sub]

theorem trace_cellMean_conjTranspose (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    ((cellMean U y)ᴴ).trace = (cellMean U y).trace := by
  have h : ∀ η : Fin 4 → Bool,
      (∑ σ : Equiv.Perm (Fin 4), mat (fwdTransPath U (dblSite4D y) η σ))ᴴ.trace
        = (∑ σ : Equiv.Perm (Fin 4), mat (fwdTransPath U (dblSite4D y) η σ)).trace := by
    intro η
    rw [Matrix.conjTranspose_sum, Matrix.trace_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ trace_mat_conjTranspose _
  unfold cellMean
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.conjTranspose_sum, Matrix.trace_sum, Matrix.trace_sum]
  simp only [h]

theorem cellSkew_trace (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    (cellSkew U y).trace = 0 := by
  unfold cellSkew
  rw [Matrix.trace_smul, Matrix.trace_sub, trace_cellMean_conjTranspose, sub_self, smul_zero]

/-- `BC4` (`blockCentre`). THE BLOCK CENTRE: the element of SU(2) that is the centre of the
skew-Hermitian part of the mean of the transports of the cell of `y`. -/
noncomputable def blockCentre (U : Link4D Nf → SU2Group) (y : Site4D Nc) : SU2Group :=
  ⟨⟨centreMat (cellSkew U y), Matrix.mem_unitaryGroup_iff'.mpr
      (centreMat_conjTranspose_mul (cellSkew_conjTranspose U y) (cellSkew_trace U y))⟩,
    centreMat_det (cellSkew_conjTranspose U y) (cellSkew_trace U y)⟩

theorem mat_blockCentre (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    mat (blockCentre U y) = centreMat (cellSkew U y) := rfl

theorem cellMean_blockLift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Site4D Nc → SU2Group) (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    cellMean (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) y
      = mat (k y) * cellMean U y * (mat (k y))ᴴ := by
  unfold cellMean
  simp only [fwdTransPath_blockLift hNf, mat_mul, mat_inv]
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- `BC4` (`blockCentre_blockLift`). THE BLOCK CONJUGATION LAW: under a coarse gauge
transformation `k` lifted constantly to each cell, the block centre at `y` is conjugated by
`k y`. -/
theorem blockCentre_blockLift [∀ μ, NeZero (Nc μ)] (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (k : Site4D Nc → SU2Group) (U : Link4D Nf → SU2Group) (y : Site4D Nc) :
    blockCentre (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) y
      = k y * blockCentre U y * (k y)⁻¹ := by
  have hS : cellSkew (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) y
      = mat (k y) * cellSkew U y * (mat (k y))ᴴ := by
    unfold cellSkew
    rw [cellMean_blockLift hNf]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  apply Subtype.ext
  apply Subtype.ext
  change centreMat (cellSkew (gaugeTransform4D (fineLiftGauge (Nf := Nf) k) U) y)
    = mat (k y) * centreMat (cellSkew U y) * mat (k y)⁻¹
  rw [hS, mat_inv]
  exact (centreMat_conj (cellSkew_conjTranspose U y) (cellSkew_trace U y)
    (mat_conjTranspose_mul (k y)) (mat_mul_conjTranspose (k y))).2.2

end SU2

/-! ### Continuity of the block centre -/

section Continuity

theorem continuous_fsq : Continuous fsq := by
  have h : ∀ i j : Fin 2,
      Continuous fun S : Matrix (Fin 2) (Fin 2) ℂ ↦ Complex.normSq (S i j) :=
    fun i j ↦ Complex.continuous_normSq.comp (continuous_apply_apply i j)
  exact (((h 0 0).add (h 0 1)).add (h 1 0)).add (h 1 1)

theorem continuous_centreMat : Continuous centreMat := by
  have hne : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, Real.sqrt (1 + fsq S / 2) ≠ 0 := fun S ↦
    Real.sqrt_ne_zero'.mpr (by have := fsq_nonneg S; linarith)
  have h1 : Continuous fun S : Matrix (Fin 2) (Fin 2) ℂ ↦ (Real.sqrt (1 + fsq S / 2))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_fsq.div_const 2))).inv₀ hne
  exact (Complex.continuous_ofReal.comp h1).smul (continuous_const.add continuous_id)

theorem continuous_mat : Continuous mat := continuous_subtype_val.comp continuous_subtype_val

theorem continuous_condStepHol {G : Type*} [Group G] [TopologicalSpace G] {Nf : Fin 4 → ℕ}
    (y : Site4D Nf) (ν : Fin 4) (b : Bool) :
    Continuous fun U : Link4D Nf → G ↦ condStepHol U y ν b := by
  cases b
  · simp only [condStepHol, Bool.cond_false]
    exact continuous_const
  · simp only [condStepHol, Bool.cond_true]
    exact continuous_apply (y, ν)

theorem continuous_fwdTransPath {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Nf : Fin 4 → ℕ} (z : Site4D Nf) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Continuous fun U : Link4D Nf → G ↦ fwdTransPath U z η σ := by
  unfold fwdTransPath
  dsimp only
  exact (((continuous_condStepHol _ _ _).mul (continuous_condStepHol _ _ _)).mul
    (continuous_condStepHol _ _ _)).mul (continuous_condStepHol _ _ _)

variable {Nc Nf : Fin 4 → ℕ}

theorem continuous_cellMean (y : Site4D Nc) :
    Continuous fun U : Link4D Nf → SU2Group ↦ cellMean U y := by
  unfold cellMean
  exact (continuous_finsetSum _ fun η _ ↦ continuous_finsetSum _ fun σ _ ↦
    continuous_mat.comp (continuous_fwdTransPath _ _ _)).const_smul (((1 / 384 : ℝ) : ℂ))

theorem continuous_cellSkew (y : Site4D Nc) :
    Continuous fun U : Link4D Nf → SU2Group ↦ cellSkew U y := by
  unfold cellSkew
  have h := continuous_cellMean (Nf := Nf) y
  exact (h.sub (Continuous.matrix_conjTranspose h)).const_smul (((1 / 2 : ℝ) : ℂ))

/-- `BC5` (`continuous_blockCentre`). THE BLOCK CENTRE IS A CONTINUOUS FUNCTION OF THE FINE
FIELD, at every fine field: the square root in its denominator is at least one. -/
theorem continuous_blockCentre :
    Continuous fun U : Link4D Nf → SU2Group ↦ (fun y : Site4D Nc ↦ blockCentre U y) := by
  refine continuous_pi fun y ↦ ?_
  have h : Continuous fun U : Link4D Nf → SU2Group ↦ centreMat (cellSkew U y) :=
    continuous_centreMat.comp (continuous_cellSkew y)
  exact Continuous.subtype_mk (Continuous.subtype_mk h _) _

end Continuity

end Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D
