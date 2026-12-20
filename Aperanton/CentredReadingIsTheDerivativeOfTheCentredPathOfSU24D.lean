/-
  Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D
  The linear centred reading of the transports is the centred reading of root 1544: the mean of
  the 192 centred paths of SU(2) is the unit plus the enumerated rows on the deviations of the
  links, up to `181 m²`; the floor, the contraction `17/36` and the gradient identity of the
  derivative of the centred path.
-/
import Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
import Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D

set_option linter.style.header false

/-!
# The centred reading is the derivative of the centred path of SU(2)

## What it binds
The linear centred reading `centredLin` and the mean `centredPathMean` of the 192 centred paths
of the module `DerivativeOfTheCentredPathOfSU2AtTheIdentity4D`; root 485's `linFwdTrans`; root
530's `cellLongWireAvg` and `cellFwdTransAvg`; root 1347's box (`Torus4D`, `blockSiteEquiv`,
`stepTorus`, `flatFeynmanForm`, `linkL2NormSq`, `frobNormSqC`); root 1516's `pathCorner`,
`transportTerm` and `stapledTransport`; root 1544's `centreTransport`, `centredReading`,
`cornerN`, `rowR`, `cellDiff`, `centredTransport_eq_rows`, `flat_centred_floor` and
`centredReading_siteGrad`; root 1545's `sum_centredReading_le`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step names the equality between the
enumerated rows and the derivative of the actual group expression as a statement to be
entered (its section 2, the flat derivative, and item 1 of its next proofs). This module holds
it: `centredPathMean_rows`, with the counts of root 1544 in the kernel and the remainder
`181 m²`. With it the floor of root 1544 and the contraction of root 1545 are statements on
the derivative of the centred path of roots 1535 and 1536 (`flat_centredLin_floor`,
`sum_centredLin_le`).

## What it proves
* `RD1` (`blockSite4D_eq`, `dblSite4D_eq`, `condStepSite_block`, `condStepSite_corner`). The
  sites of root 469 on the box with doubled sides are the sites of the corners of the blocks of
  root 1347; a conditional step from a corner of a block goes to the corner with one direction
  more.
* `RD2` (`linFwdTrans_eq`, `linFwdTrans_sub_eq`). The linear transport of root 485 from the
  doubled site of `y` is the sum over the steps the path takes of the field of the link at the
  corner the path has reached; its difference between a block and the neighbour of the block is
  the sum of the transport terms of root 1516.
* `RD3` (`cellFwdTransAvg_sub_eq`, `cellLin_sub_eq`, `cellLongWireAvg_eq`,
  `centredLin_eq_centredReading`). THE TIE: `centredLin A (y, μ) = centredReading A y μ`.
* `RD4` (`frobNormSqC_eq`, `sum_centredLin_le`, `flat_centredLin_floor`,
  `centredLin_siteGrad`). `frobNormSqC B = frobNorm B ^ 2`; the contraction `17/36`, the floor
  `min 1 (min (a/8) (6/37))` and the gradient identity, for the linear centred reading of the
  transports.
* `RD5` (`centredPathMean_reading`, `centredPathMean_rows`). THE DERIVATIVE OF THE CENTRED PATH
  IS THE CENTRED READING: at every field of SU(2) on a box with doubled sides whose deviations
  are at most `m`, the mean of the 192 centred paths of the coarse link `(y, μ)` is the unit,
  plus one eighth of the sum of the deviations of the direction `μ` over the sixteen sites of
  the block, plus the rows `rowR μ b ν / 384` on the differences of the deviations between the
  block and the neighbour of the block along `μ`, up to `181 m²`.

## The argument
The two boxes are one type: `Site4D` and `Torus4D` unfold to the same product, `shiftSite4D` and
`stepTorus` to the same update. The corner a transport has reached after `n` steps is
`cornerN η σ n` of root 1544 (`cornerN_succ`), so the four terms of `linFwdTrans` are the four
terms of the sum over the steps. The three means of the derivative module are the three parts of
`centredReading` after the real multiples are written as complex ones.

## From which hypotheses
None beyond what each names.

## The domain of the theorems
Every periodic box of four dimensions and the box with doubled sides, every matrix size; `RD5`:
SU(2).
-/

set_option autoImplicit false

open Matrix Finset
open scoped BigOperators
open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D (blockSite4D fineOffset boolStep condStepSite
  faceOffsets4D)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.CovariantStapledHessianWeld4D (cellLongWireAvg cellFwdTransAvg)

namespace Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}

/-! ## RD1. The sites of the transports, in the letters of the block of root 1347 -/

/-- `RD1` (`blockSite4D_eq`). The site `2 y + η` of root 469 is the site of the corner `η` of
the block of `y` of root 1347. -/
theorem blockSite4D_eq (y : Torus4D N) (η : Cube 4) :
    blockSite4D (Nf := fun μ ↦ 2 * N μ) y η = blockSiteEquiv (y, η) := by
  funext μ
  simp only [blockSite4D, dblSite4D, fineOffset, blockSiteEquiv, blockCoord1D, Pi.add_apply,
    Equiv.coe_fn_mk]
  by_cases h : η μ = true
  · simp [boolStep, h]
  · have h' : η μ = false := by simpa using h
    simp [boolStep, h']

/-- `RD1` (`dblSite4D_eq`). The doubled site is the corner of no direction. -/
theorem dblSite4D_eq (y : Torus4D N) :
    dblSite4D (Nf := fun μ ↦ 2 * N μ) y = blockSiteEquiv (y, fun _ ↦ false) := by
  funext μ
  simp [dblSite4D, blockSiteEquiv, blockCoord1D]

/-- `RD1` (`condStepSite_block`). A conditional step from a corner of a block. -/
theorem condStepSite_block (y : Torus4D N) (c : Cube 4) (ν : Fin 4) (b : Bool)
    (hc : c ν = false) :
    condStepSite (blockSiteEquiv (y, c)) ν b
      = blockSiteEquiv (y, if b = true then Function.update c ν true else c) := by
  cases b
  · simp [condStepSite]
  · simp only [condStepSite, Bool.cond_true, ↓reduceIte]
    exact stepTorus_blockSite_false y c ν hc

/-- `RD1` (`condStepSite_corner`). The step `k` of a transport, from the corner reached after
`n = k` steps to the corner reached after `n + 1`. -/
theorem condStepSite_corner (y : Torus4D N) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) (k : Fin 4)
    (n : ℕ) (hn : k.val = n) :
    condStepSite (blockSiteEquiv (y, cornerN η σ n)) (σ k) (η (σ k))
      = blockSiteEquiv (y, cornerN η σ (n + 1)) := by
  subst hn
  rw [cornerN_succ]
  exact condStepSite_block y _ _ _ (by simp [cornerN])

/-! ## RD2. The linear transports are the transport terms of root 1516 -/

/-- `RD2` (`linFwdTrans_eq`). The linear transport of root 485 from the doubled site of `y`:
the field of the link of the direction `σ k` at the corner the path has reached, for the steps
the path takes. -/
theorem linFwdTrans_eq (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ
      = ∑ k : Fin 4,
          if η (σ k) = true then A (blockSiteEquiv (y, pathCorner η σ k), σ k) else 0 := by
  have h0 : dblSite4D (Nf := fun μ ↦ 2 * N μ) y = blockSiteEquiv (y, cornerN η σ 0) := by
    rw [cornerN_zero]
    exact dblSite4D_eq y
  have s0 : condStepSite (blockSiteEquiv (y, cornerN η σ 0)) (σ 0) (η (σ 0))
      = blockSiteEquiv (y, cornerN η σ 1) := condStepSite_corner y η σ 0 0 rfl
  have s1 : condStepSite (blockSiteEquiv (y, cornerN η σ 1)) (σ 1) (η (σ 1))
      = blockSiteEquiv (y, cornerN η σ 2) := condStepSite_corner y η σ 1 1 rfl
  have s2 : condStepSite (blockSiteEquiv (y, cornerN η σ 2)) (σ 2) (η (σ 2))
      = blockSiteEquiv (y, cornerN η σ 3) := condStepSite_corner y η σ 2 2 rfl
  unfold linFwdTrans
  dsimp only
  rw [h0, s0, s1, s2, Fin.sum_univ_four]
  simp only [linCondStep, Bool.cond_eq_ite]
  rfl

/-- `RD2` (`linFwdTrans_sub_eq`). The linear transport at the block of `y` minus the linear
transport at the block of its neighbour along `μ` is the sum of the transport terms of root
1516. -/
theorem linFwdTrans_sub_eq (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) (η : Cube 4) (σ : Equiv.Perm (Fin 4)) :
    linFwdTrans A (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ
        - linFwdTrans A (dblSite4D (Nf := fun μ ↦ 2 * N μ) (shiftSite4D y μ)) η σ
      = ∑ k : Fin 4, transportTerm A y μ η σ k := by
  rw [linFwdTrans_eq, linFwdTrans_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold transportTerm
  by_cases h : η (σ k) = true
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

/-! ## RD3. The linear centred reading is the centred reading of root 1544 -/

/-- `RD3` (`cellFwdTransAvg_sub_eq`). The mean transport along the eight wires, at the block
of `y` minus at the block of its neighbour: the transport part of the stapled reading. -/
theorem cellFwdTransAvg_sub_eq
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N)
    (μ : Fin 4) :
    cellFwdTransAvg A y μ - cellFwdTransAvg A (shiftSite4D y μ) μ = stapledTransport A y μ := by
  unfold cellFwdTransAvg stapledTransport
  rw [← smul_sub, ← Finset.sum_sub_distrib, real_smul_eq]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ linFwdTrans_sub_eq A y μ η σ

/-- `RD3` (`cellLin_sub_eq`). The linear centre at the block of `y` minus the linear centre at
the block of its neighbour: the centre transport of root 1544. -/
theorem cellLin_sub_eq (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    cellLin A y - cellLin A (shiftSite4D y μ) = centreTransport A y μ := by
  unfold cellLin pathAvg centreTransport
  rw [← smul_sub, ← Finset.sum_sub_distrib, real_smul_eq]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ ↦ linFwdTrans_sub_eq A y μ η σ

/-- `RD3` (`cellLongWireAvg_eq`). The mean over the sixteen links of the direction. -/
theorem cellLongWireAvg_eq (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ)
    (y : Torus4D N) (μ : Fin 4) :
    cellLongWireAvg A (y, μ)
      = ((1 / 8 : ℝ) : ℂ) • ∑ ε : Cube 4, A (blockSiteEquiv (y, ε), μ) := by
  unfold cellLongWireAvg
  rw [real_smul_eq]
  congr 1
  exact Finset.sum_congr rfl fun ε _ ↦ by rw [blockSite4D_eq]

/-- `RD3` (`centredLin_eq_centredReading`). THE LINEAR CENTRED READING OF THE TRANSPORTS IS THE
CENTRED READING OF ROOT 1544: the derivative of the centred path, written with the linear
stapled paths of root 485 and the linear centres, is the map whose rows root 1544 counts. -/
theorem centredLin_eq_centredReading
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N)
    (μ : Fin 4) :
    centredLin A (y, μ) = centredReading A y μ := by
  rw [centredLin_eq_rows]
  unfold centredReading centredTransport
  rw [← cellFwdTransAvg_sub_eq, ← cellLin_sub_eq, cellLongWireAvg_eq]
  abel

/-! ## RD4. The floor, the contraction and the gradient identity, for the linear centred
reading of the transports -/

/-- `RD4` (`frobNormSqC_eq`). The squared norm of root 1347 is the square of the norm of the
library. -/
theorem frobNormSqC_eq (B : Matrix (Fin d) (Fin d) ℂ) : frobNormSqC B = frobNorm B ^ 2 := by
  rw [← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
  unfold frobNormSqC
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `RD4` (`sum_centredLin_le`). THE CONTRACTION: the linear centred reading of the transports
has the squared norm at most `17 / 36` of the squared norm of the field. -/
theorem sum_centredLin_le [∀ μ, NeZero (2 * N μ)]
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredLin A (y, μ))
      ≤ 17 / 36 * linkL2NormSq A := by
  simpa only [centredLin_eq_centredReading] using sum_centredReading_le A

/-- `RD4` (`flat_centredLin_floor`). THE FLOOR OF THE RUNG, for the linear centred reading of
the transports. -/
theorem flat_centredLin_floor [∀ μ, NeZero (2 * N μ)] {a : ℝ} (ha : 0 ≤ a)
    (A : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) :
    min 1 (min (a / 8) (6 / 37)) * linkL2NormSq A
      ≤ flatFeynmanForm A
        + a * ∑ y : Torus4D N, ∑ μ : Fin 4, frobNormSqC (centredLin A (y, μ)) := by
  simpa only [centredLin_eq_centredReading] using flat_centred_floor ha A

/-- `RD4` (`centredLin_siteGrad`). THE GRADIENT IDENTITY: on the gradient of a function of the
fine sites the linear centred reading of the transports is the mean of the function over the
sixteen sites of the block minus its mean over the block of the neighbour. -/
theorem centredLin_siteGrad [∀ μ, NeZero (2 * N μ)]
    (lam : Torus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N)
    (μ : Fin 4) :
    centredLin (siteGrad lam) (y, μ) = cellMean lam y - cellMean lam (stepTorus y μ) := by
  rw [centredLin_eq_centredReading]
  exact centredReading_siteGrad lam y μ

/-! ## RD5. The derivative of the centred path of SU(2) is the centred reading -/

/-- `RD5` (`centredPathMean_reading`). THE MEAN OF THE 192 CENTRED PATHS OF SU(2) IS THE UNIT
PLUS THE CENTRED READING OF ROOT 1544 ON THE DEVIATIONS, UP TO `181 m²`, at every field whose
deviations are at most `m`. -/
theorem centredPathMean_reading {U : Link4D (fun μ ↦ 2 * N μ) → SU2Group} {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Torus4D N) (μ : Fin 4) :
    frobNorm (centredPathMean U (y, μ) - 1 - centredReading (dev su2FundRep U) y μ)
      ≤ 181 * m ^ 2 := by
  rw [← centredLin_eq_centredReading]
  exact centredPathMean_lin hm0 hm (y, μ)

/-- `RD5` (`centredPathMean_rows`). THE SAME WITH THE ENUMERATED ROWS: the mean of the 192
centred paths is the unit, plus one eighth of the sum of the deviations of the direction over
the sixteen sites of the block, plus the rows `rowR / 384` of root 1544 on the differences of
the deviations between the block and its neighbour, up to `181 m²`. -/
theorem centredPathMean_rows {U : Link4D (fun μ ↦ 2 * N μ) → SU2Group} {m : ℝ}
    (hm0 : 0 ≤ m) (hm : ∀ e, frobNorm (dev su2FundRep U e) ≤ m) (y : Torus4D N) (μ : Fin 4) :
    frobNorm (centredPathMean U (y, μ) - 1
        - (((1 / 8 : ℝ) : ℂ) • (∑ ε : Cube 4, dev su2FundRep U (blockSiteEquiv (y, ε), μ))
          + ∑ b : Cube 4, ∑ ν : Fin 4, (((rowR μ b ν : ℝ) / 384 : ℝ) : ℂ)
              • cellDiff (dev su2FundRep U) y μ b ν)) ≤ 181 * m ^ 2 := by
  have h := centredPathMean_reading hm0 hm y μ
  unfold centredReading at h
  rw [centredTransport_eq_rows] at h
  exact h

end Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D
