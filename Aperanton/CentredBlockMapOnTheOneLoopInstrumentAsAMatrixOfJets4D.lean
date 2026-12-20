/-
  Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
  The centred block map on the one-loop instrument as a matrix of jets: the reading, in the
  letters of root 1247's instrument, of the linear part of the block map of the stapled step
  with the coarse field transformed by the block centres of root 1535, at the instrument's
  background, for the group SU(2); the identity by which this reading sends the gauge
  directions of the fine chain to the gauge directions of the coarse chain at every order of
  the amplitude, the coarse gauge parameter a mean of the transported fine parameters with
  weights that sum to one; and the telescope of its block step.
-/
import Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

/-!
# The centred block map on the one-loop instrument as a matrix of jets

## What it binds
Root 1519's walks of covariant steps (`walkRead`, `walkEnd`, `walkPos`, `sum_walkRead_mul`,
`walkEnd_mul_fac`), its steps of the instrument (`inx`, `ipv`, `sgnFac`, `cstFac`, `hlfFac`,
`adjFac`), its transport out of a site to a corner `outList`, its stapled map `stapledP` with
`stapledP_mul_grad`, `coarseStep`, `dblPos`, `endPos`, `planeEnd` and `phE`; root 1247's ring
of 2-jets with `constHom` and `Jet2.recip`; root 1514's `jetAdjoint` and `aliasTriple`; root
1513's telescope on the direct sum of the eight triples; root 1509's `PosRe`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in item 1 of its next
proofs, the gradient identity of the centred map, and in item 3 the jets in the background of
"this same centred map" and of its adjoint. Root 1519 holds the stapled map on the instrument
as a matrix of jets. This module holds the centred map on the same index sets: `centredP`,
every entry a jet in the amplitude of the background; its identity on the gauge directions
at every order of the amplitude (`centredP_mul_grad`); the coarse gauge parameter as a mean
with weights that sum to one (`gaugePar_charged`, `charged_weights`, `gaugePar_neutral`,
`neutral_weights`); and the telescope of its block step, the field `hPd` of root 1513's
`sum_logDetJet2_vecOp_eq_telescope` met by root 1514's `map_c0_jetAdjoint`.

## The derivation of the reading
With the fine field `exp(X) · B`, `B` the background, the transport from the doubled site of
a coarse site to the corner of its cell along a transport `q` is `(1 + t_q(X)) · S_q` to the
first order: `t_q` reads the links of the transport at their tails with the transport of the
fluctuation, and `S_q` is the diagonal matrix of a phase `s_q` and its conjugate. The mean of
the 384 transports is the diagonal matrix of `m = mean_q s_q` and its conjugate, plus
`mean_q t_q(X) S_q`. Root 1535's block centre is `(1 + S)/√(1 + ‖S‖²/2)` with `S` the skew
part of the mean: at the background `S` is the diagonal matrix of `i Im m` and its negative,
and the block centre is the diagonal matrix of the phase `(1 + i Im m)/√(1 + (Im m)²)` and its
conjugate. The linear part of the block centre, read in the Lie algebra after the inverse of
the block centre at the background, is the mean of the `t_q` with the weights
`conj(s_q)/(1 + i Im m)` on the charged field and `Re(s_q)/(1 + (Im m)²)` on the neutral
field. The coarse field of the centred kernel is paired with the stapled paths between the
block centres, `H_y⁻¹ Γ H_{y'}` (root 1535, and the derivative at the unit field in the
library's module on the derivative of the centred path): its linear part is the stapled
reading conjugated by the block centre at the start, which multiplies the charged field by
`(1 - i Im m)/(1 + i Im m)`, minus the reading of the block centre at the start, plus the
reading of the block centre at the end carried back along the coarse link. The phases `s_q`
are the products of the half factors `hlfFac` along the transport.

## What it defines and proves
* `CJ1` (`avgC`, `avgC_congr`, `sum_avgC_mul`, `avgC_add_mul`, `avgC_c0`). The mean over the
  sixteen corners of a cell and the 24 orders.
* `CJ2` (`outRead`, `outEnd`, `outPos`, `outHalfP`, `outHalfM`, `outHalfP_mul_outHalfM`,
  `outHalfP_c0`, `outHalfM_c0`, `sum_outRead_mul`). THE TRANSPORTS TO THE CORNERS. The
  reading of a transport on the covariant gradient of a function of the sites is its value
  at the start minus its transported value at the corner.
* `CJ3` (`cenP`, `cenM`, `cenI`, `den`, `denc`, `cenP_c0`, `cenM_c0`, `cenI_c0`, `den_c0`,
  `denc_c0`, `den_mul_recip`, `denc_mul_recip`, `cenTurn`, `cenTurnInv`, `cenTurn_mul_inv`).
  THE BLOCK CENTRE AT THE BACKGROUND: the jets of `m`, of its conjugate, of `i Im m`, of
  `1 ± i Im m`, and the turn `(1 - i Im m)/(1 + i Im m)` of the charged field with its
  inverse.
* `CJ4` (`cenWeight`, `cenRow`, `cenGrad`, `sum_cenRow_mul`, `recip_c0_of_c0`,
  `cenWeight_c0`, `cenTurn_c0`, `cenTurnInv_c0`). THE READING OF THE BLOCK CENTRE: the mean of
  the readings of the 384 transports with the weights of the derivation; on a covariant
  gradient it reads `cenGrad`. At zero amplitude every weight and every turn is one.
* `CJ5` (`centredStep`, `centredP`, `gaugePar`, `centredP_mul_grad`, `centredStep_c0`). THE
  CENTRED MAP AND ITS IDENTITY ON THE GAUGE DIRECTIONS. On the covariant gradient of a
  function `lam` of the fine sites, at every joined triple,
  `Σ_j centredP (μ, X) (j, k) · (grad lam) j
    = gaugePar lam (2X) - centredStep · gaugePar lam (end)`,
  an identity of jets. At zero amplitude the centred step is the transport of the plane
  wave.
* `CJ6` (`outPlane`, `outEnd_eq`, `half_add_half`, `gaugePar_charged`, `charged_weights`,
  `gaugePar_neutral`, `neutral_weights`). THE COARSE GAUGE PARAMETER IS A MEAN WITH WEIGHTS
  THAT SUM TO ONE. On the charged field it is `lam` at the site with the weight `1 - Re m`
  and the transported values of `lam` at the corners with the weights of the background
  phases, all over `1 + i Im m`; on the neutral field, the weight `1 + (Im m)² - Re m` and
  the real parts of the phases, all over `1 + (Im m)²`. The weights sum to one as jets.
* `CJ7` (`sum_logDetJet2_vecOp_centredBlock`, `posRe_coarse_vecOp_centredBlock`). THE
  TELESCOPE OF THE BLOCK STEP WITH THIS READING, at every `M ≥ 2`, both values of the two
  switches, every triple and every `a > 0`; the operator the coarse fluctuations are left
  with has a form of positive real part at zero amplitude.

## From which hypotheses
`CJ1` to `CJ6`: the laws of the complex phases; the statements hold at every `M`. `CJ7`:
`M ≥ 2`, `a > 0`.

## How it meets the other roots
Root 1519's `stapledP` is the first of the three parts of `centredP`. Root 1544 holds the
reading of the centred map at the unit field on root 1347's periodic box, with its rows, its
floor and its gradient identity; there the coarse gauge parameter is the mean of the sixteen
fine parameters, and here, at zero amplitude, every transport has the weight one
(`cenWeight_c0`) and the turn is one (`cenTurn_c0`). Roots 1513, 1517 and 1518 hold the
telescope and the top of a tower of such steps for every map on the direct sum.

## The domain of the theorems
`CJ1` to `CJ6`: every `M`, every momentum triple, both values of the charge switch. `CJ7`:
every `M ≥ 2`, both values of the two switches, every `a > 0`.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-! ## CJ1. The mean over the 384 transports of a cell -/

/-- `CJ1` (`avgC`). The mean over the sixteen corners of a cell and the 24 orders of the four
directions. -/
noncomputable def avgC (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) : Jet2 ℂ :=
  constHom (1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4), f ζ σ

theorem avgC_congr {f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ}
    (h : ∀ ζ σ, f ζ σ = g ζ σ) : avgC f = avgC g := by
  unfold avgC
  congr 1
  exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun σ _ ↦ h ζ σ

theorem sum_avgC_mul {ι : Type*} [Fintype ι]
    (F : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ι → Jet2 ℂ) (g : ι → Jet2 ℂ) :
    ∑ j, avgC (fun ζ σ ↦ F ζ σ j) * g j = avgC (fun ζ σ ↦ ∑ j, F ζ σ j * g j) := by
  unfold avgC
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  exact Finset.sum_comm

theorem avgC_add_mul (a b : Jet2 ℂ) (f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) :
    avgC (fun ζ σ ↦ a * f ζ σ + b * g ζ σ) = a * avgC f + b * avgC g := by
  unfold avgC
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem avgC_c0 (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ)
    (h : ∀ ζ σ, (f ζ σ).c0 = 1) : (avgC f).c0 = 1 := by
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hn : (16 * Nat.factorial 4 : ℕ) = 384 := by decide
  unfold avgC
  rw [Jet2.mul_c0, constHom_c0]
  simp only [Jet2.sum_c0, h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, hc, smul_smul, hn]
  norm_num

/-! ## CJ2. The transports from a site to the corners of its cell -/

section Out

/-- `CJ2` (`outRead`). The reading of the transport from the site `x₀` to the corner `ζ` of
its cell along the order `σ`: the links of the transport read at their tails with the
transport of the fluctuation from `x₀`, in the frame of the instrument. -/
noncomputable def outRead (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M))
    (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Idx (2 * M) → Jet2 ℂ :=
  walkRead inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (outList ζ σ) x₀ 1

/-- `CJ2` (`outEnd`). The transport of the fluctuation along the whole transport. -/
noncomputable def outEnd (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M))
    (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (outList ζ σ) x₀ 1).2

/-- `CJ2` (`outPos`). The site of the chain where the transport ends. -/
def outPos {M : ℕ} (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    Fin (2 * M) :=
  walkPos inx ipv (outList ζ σ) x₀

/-- `CJ2` (`outHalfP`). The background along the transport in the two-dimensional carrier:
the jet of the phase of its background holonomy. -/
noncomputable def outHalfP (M : ℕ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (hlfFac true) (hlfFac false) (outList ζ σ) x₀ 1).2

/-- `CJ2` (`outHalfM`). Its inverse, the conjugate phase. -/
noncomputable def outHalfM (M : ℕ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (hlfFac false) (hlfFac true) (outList ζ σ) x₀ 1).2

theorem outHalfP_mul_outHalfM (M : ℕ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : outHalfP M x₀ ζ σ * outHalfM M x₀ ζ σ = 1 := by
  have h := walkEnd_mul_fac (inx (N := 2 * M)) ipv (hlfFac true) (hlfFac false)
    (hlfFac false) (hlfFac true) (outList ζ σ) x₀ 1 1
  have e1 : (fun ν (y : Fin (2 * M)) ↦ hlfFac true ν y * hlfFac false ν y) = fun _ _ ↦ 1 := by
    funext ν y
    exact hlf_true_mul_false ν y
  have e2 : (fun ν (y : Fin (2 * M)) ↦ hlfFac false ν y * hlfFac true ν y) = fun _ _ ↦ 1 := by
    funext ν y
    exact hlf_false_mul_true ν y
  rw [e1, e2] at h
  have h2 : (1 : Jet2 ℂ) * 1 = outHalfP M x₀ ζ σ * outHalfM M x₀ ζ σ := by
    have h3 := congrArg Prod.snd h
    rw [walkEnd_one] at h3
    exact h3
  rw [← h2, mul_one]

theorem outHalfP_c0 (M : ℕ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (outHalfP M x₀ ζ σ).c0 = 1 :=
  walkEnd_c0_one _ _ _ _ (hlfFac_c0 true) (hlfFac_c0 false) _ _ _ rfl

theorem outHalfM_c0 (M : ℕ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    (outHalfM M x₀ ζ σ).c0 = 1 :=
  walkEnd_c0_one _ _ _ _ (hlfFac_c0 false) (hlfFac_c0 true) _ _ _ rfl

/-- `CJ2` (`sum_outRead_mul`). The reading of a transport on the covariant gradient of a
function of the sites: its value at the start minus its transported value at the corner. -/
theorem sum_outRead_mul (M : ℕ) (c : Bool) {E2 E3 E4 : ℂ} (h2 : starRingEnd ℂ E2 * E2 = 1)
    (h3 : starRingEnd ℂ E3 * E3 = 1) (h4 : starRingEnd ℂ E4 * E4 = 1) (x₀ : Fin (2 * M))
    (ζ : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), outRead M c E2 E3 E4 x₀ ζ σ j
        * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
      = lam x₀ - outEnd M c E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ) := by
  have h := sum_walkRead_mul inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    inx_ipv (adjFac_inv_mul c h2 h3 h4) lam (outList ζ σ) x₀ 1
  rw [one_mul, walkEnd_fst] at h
  exact h

end Out

/-! ## CJ3. The mean background of a cell and the block centre at the background -/

section Centre

/-- `CJ3` (`cenP`). The mean over the 384 transports of the background phases: the jet of
the number `m` of the derivation. -/
noncomputable def cenP (M : ℕ) (x₀ : Fin (2 * M)) : Jet2 ℂ := avgC (outHalfP M x₀)

/-- `CJ3` (`cenM`). The mean of the conjugate phases, the jet of the conjugate of `m`. -/
noncomputable def cenM (M : ℕ) (x₀ : Fin (2 * M)) : Jet2 ℂ := avgC (outHalfM M x₀)

/-- `CJ3` (`cenI`). Half the difference of the two means: the jet of `i Im m`. -/
noncomputable def cenI (M : ℕ) (x₀ : Fin (2 * M)) : Jet2 ℂ :=
  constHom (1 / 2 : ℂ) * (cenP M x₀ - cenM M x₀)

/-- `CJ3` (`den`). The jet of `1 + i Im m`. -/
noncomputable def den (M : ℕ) (x₀ : Fin (2 * M)) : Jet2 ℂ := 1 + cenI M x₀

/-- `CJ3` (`denc`). The jet of `1 - i Im m`. -/
noncomputable def denc (M : ℕ) (x₀ : Fin (2 * M)) : Jet2 ℂ := 1 - cenI M x₀

theorem cenP_c0 (M : ℕ) (x₀ : Fin (2 * M)) : (cenP M x₀).c0 = 1 :=
  avgC_c0 _ fun ζ σ ↦ outHalfP_c0 M x₀ ζ σ

theorem cenM_c0 (M : ℕ) (x₀ : Fin (2 * M)) : (cenM M x₀).c0 = 1 :=
  avgC_c0 _ fun ζ σ ↦ outHalfM_c0 M x₀ ζ σ

theorem cenI_c0 (M : ℕ) (x₀ : Fin (2 * M)) : (cenI M x₀).c0 = 0 := by
  unfold cenI
  rw [Jet2.mul_c0, Jet2.sub_c0, cenP_c0, cenM_c0, sub_self, mul_zero]

theorem den_c0 (M : ℕ) (x₀ : Fin (2 * M)) : (den M x₀).c0 = 1 := by
  unfold den
  rw [Jet2.add_c0, Jet2.one_c0, cenI_c0, add_zero]

theorem denc_c0 (M : ℕ) (x₀ : Fin (2 * M)) : (denc M x₀).c0 = 1 := by
  unfold denc
  rw [Jet2.sub_c0, Jet2.one_c0, cenI_c0, sub_zero]

theorem den_mul_recip (M : ℕ) (x₀ : Fin (2 * M)) : den M x₀ * Jet2.recip (den M x₀) = 1 := by
  apply Jet2.mul_recip
  rw [den_c0]
  exact one_ne_zero

theorem denc_mul_recip (M : ℕ) (x₀ : Fin (2 * M)) :
    denc M x₀ * Jet2.recip (denc M x₀) = 1 := by
  apply Jet2.mul_recip
  rw [denc_c0]
  exact one_ne_zero

/-- `CJ3` (`cenTurn`). THE TURN OF THE BLOCK CENTRE AT THE BACKGROUND on the charged field:
the jet of `(1 - i Im m) / (1 + i Im m)`, the square of the conjugate phase of the block
centre. On the neutral field it is one. -/
noncomputable def cenTurn (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) : Jet2 ℂ :=
  if c then denc M x₀ * Jet2.recip (den M x₀) else 1

/-- `CJ3` (`cenTurnInv`). Its inverse. -/
noncomputable def cenTurnInv (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) : Jet2 ℂ :=
  if c then den M x₀ * Jet2.recip (denc M x₀) else 1

theorem cenTurn_mul_inv (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) :
    cenTurn M c x₀ * cenTurnInv M c x₀ = 1 := by
  cases c
  · simp [cenTurn, cenTurnInv]
  · simp only [cenTurn, cenTurnInv, ↓reduceIte]
    linear_combination (denc M x₀ * Jet2.recip (denc M x₀)) * den_mul_recip M x₀
      + denc_mul_recip M x₀

end Centre

/-! ## CJ4. The reading of the block centre -/

section CentreRow

/-- `CJ4` (`cenWeight`). THE WEIGHT OF A TRANSPORT IN THE LINEAR PART OF THE BLOCK CENTRE at
the background: the conjugate phase of the transport over `1 + i Im m` on the charged field,
the real part of the phase over `1 + (Im m)²` on the neutral field. -/
noncomputable def cenWeight (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  if c then Jet2.recip (den M x₀) * outHalfM M x₀ ζ σ
  else Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
    * (constHom (1 / 2 : ℂ) * (outHalfP M x₀ ζ σ + outHalfM M x₀ ζ σ))

/-- `CJ4` (`cenRow`). THE READING OF THE BLOCK CENTRE of the cell of the site `x₀`: the
weighted mean of the readings of the 384 transports. -/
noncomputable def cenRow (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M))
    (j : Idx (2 * M)) : Jet2 ℂ :=
  avgC fun ζ σ ↦ cenWeight M c x₀ ζ σ * outRead M c E2 E3 E4 x₀ ζ σ j

/-- `CJ4` (`cenGrad`). The reading of the block centre on the covariant gradient of a
function of the sites. -/
noncomputable def cenGrad (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M))
    (lam : Fin (2 * M) → Jet2 ℂ) : Jet2 ℂ :=
  avgC fun ζ σ ↦ cenWeight M c x₀ ζ σ
    * (lam x₀ - outEnd M c E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ))

/-- `CJ4` (`sum_cenRow_mul`). The reading of the block centre on a covariant gradient. -/
theorem sum_cenRow_mul (M : ℕ) (c : Bool) {E2 E3 E4 : ℂ} (h2 : starRingEnd ℂ E2 * E2 = 1)
    (h3 : starRingEnd ℂ E3 * E3 = 1) (h4 : starRingEnd ℂ E4 * E4 = 1) (x₀ : Fin (2 * M))
    (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), cenRow M c E2 E3 E4 x₀ j
        * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
      = cenGrad M c E2 E3 E4 x₀ lam := by
  unfold cenRow cenGrad
  rw [sum_avgC_mul]
  refine avgC_congr fun ζ σ ↦ ?_
  rw [← sum_outRead_mul M c h2 h3 h4 x₀ ζ σ lam, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

theorem recip_c0_of_c0 {u : Jet2 ℂ} (h : u.c0 = 1) : (Jet2.recip u).c0 = 1 := by
  simp only [Jet2.recip, h, inv_one]

/-- `CJ4` (`cenWeight_c0`). At zero amplitude every transport has the weight one. -/
theorem cenWeight_c0 (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (cenWeight M c x₀ ζ σ).c0 = 1 := by
  unfold cenWeight
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Jet2.mul_c0, Jet2.add_c0, constHom_c0,
      recip_c0_of_c0 (den_c0 M x₀), recip_c0_of_c0 (denc_c0 M x₀), outHalfP_c0, outHalfM_c0]
    norm_num
  · simp only [↓reduceIte, Jet2.mul_c0, recip_c0_of_c0 (den_c0 M x₀), outHalfM_c0, mul_one]

theorem cenTurn_c0 (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) : (cenTurn M c x₀).c0 = 1 := by
  unfold cenTurn
  cases c
  · simp
  · simp only [↓reduceIte, Jet2.mul_c0, denc_c0, recip_c0_of_c0 (den_c0 M x₀), mul_one]

theorem cenTurnInv_c0 (M : ℕ) (c : Bool) (x₀ : Fin (2 * M)) :
    (cenTurnInv M c x₀).c0 = 1 := by
  unfold cenTurnInv
  cases c
  · simp
  · simp only [↓reduceIte, Jet2.mul_c0, den_c0, recip_c0_of_c0 (denc_c0 M x₀), mul_one]

end CentreRow

/-! ## CJ5. The centred block map as a matrix of jets -/

section Map

/-- `CJ5` (`centredStep`). The factor of the covariant step along a coarse link in the frame
of the block centres: the coarse step of the stapled map between the turns of the block
centres at its two ends. -/
noncomputable def centredStep (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    Jet2 ℂ :=
  cenTurn M c (dblPos X) * coarseStep M c E2 E3 E4 μ X * cenTurnInv M c (endPos μ X)

/-- `CJ5` (`centredP`). THE READING OF THE CENTRED BLOCK MAP on the vector fluctuations of the
instrument at the eight joined triples, a matrix of jets: the reading of the stapled map
turned by the block centre at the start of the coarse link, minus the reading of the block
centre at the start, plus the reading of the block centre at the end carried back along the
coarse link. -/
noncomputable def centredP (M : ℕ) (charged : Bool) (n2 n3 n4 : ℕ) :
    Matrix (Fin 4 × Fin M) (Idx (2 * M) × Fin 8) (Jet2 ℂ) :=
  Matrix.of fun i j ↦
    cenTurn M charged (dblPos i.2) * stapledP M charged n2 n3 n4 i j
      - cenRow M charged (phE M (aliasTriple M n2 n3 n4 j.2).1)
          (phE M (aliasTriple M n2 n3 n4 j.2).2.1) (phE M (aliasTriple M n2 n3 n4 j.2).2.2)
          (dblPos i.2) j.1
      + centredStep M charged (phE M (aliasTriple M n2 n3 n4 j.2).1)
          (phE M (aliasTriple M n2 n3 n4 j.2).2.1) (phE M (aliasTriple M n2 n3 n4 j.2).2.2)
          i.1 i.2
        * cenRow M charged (phE M (aliasTriple M n2 n3 n4 j.2).1)
          (phE M (aliasTriple M n2 n3 n4 j.2).2.1) (phE M (aliasTriple M n2 n3 n4 j.2).2.2)
          (endPos i.1 i.2) j.1

/-- `CJ5` (`gaugePar`). THE COARSE GAUGE PARAMETER that the centred map reads off a function
`lam` of the fine sites: `lam` at the site turned by the block centre, minus the reading of
the block centre on the gradient of `lam`. -/
noncomputable def gaugePar (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (lam : Fin (2 * M) → Jet2 ℂ)
    (x₀ : Fin (2 * M)) : Jet2 ℂ :=
  cenTurn M c x₀ * lam x₀ - cenGrad M c E2 E3 E4 x₀ lam

/-- `CJ5` (`centredP_mul_grad`). THE READING OF THE CENTRED MAP INTERTWINES THE GAUGE
DIRECTIONS, AT EVERY ORDER OF THE AMPLITUDE. On the covariant gradient of a function `lam` of
the fine sites, at every joined triple, the reading of the coarse link `(μ, X)` is the coarse
gauge parameter at the doubled site minus `centredStep` times the coarse gauge parameter at
the end of the coarse link. -/
theorem centredP_mul_grad (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M) (k : Fin 8)
    (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), centredP M c n2 n3 n4 i (j, k)
        * (lam j.2 - adjFac c true (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            j.1 j.2 * lam (inx j.1 j.2))
      = gaugePar M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            lam (dblPos i.2)
        - centredStep M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2
          * gaugePar M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            lam (endPos i.1 i.2) := by
  have hM : 0 < M := (Nat.zero_le i.2.val).trans_lt i.2.isLt
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = phE M (aliasTriple M n2 n3 n4 k).1 := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E3, E3 = phE M (aliasTriple M n2 n3 n4 k).2.1 := ⟨_, rfl⟩
  obtain ⟨E4, hE4⟩ : ∃ E4, E4 = phE M (aliasTriple M n2 n3 n4 k).2.2 := ⟨_, rfl⟩
  have h2 : starRingEnd ℂ E2 * E2 = 1 := by rw [hE2]; exact conj_phE_mul M hM _
  have h3 : starRingEnd ℂ E3 * E3 = 1 := by rw [hE3]; exact conj_phE_mul M hM _
  have h4 : starRingEnd ℂ E4 * E4 = 1 := by rw [hE4]; exact conj_phE_mul M hM _
  have hs := stapledP_mul_grad M c n2 n3 n4 i k lam
  rw [← hE2, ← hE3, ← hE4] at hs ⊢
  have hd := sum_cenRow_mul M c h2 h3 h4 (dblPos i.2) lam
  have he := sum_cenRow_mul M c h2 h3 h4 (endPos i.1 i.2) lam
  have ht := cenTurn_mul_inv M c (endPos i.1 i.2)
  have hsplit : ∑ j : Idx (2 * M), centredP M c n2 n3 n4 i (j, k)
        * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
      = cenTurn M c (dblPos i.2) * ∑ j : Idx (2 * M), stapledP M c n2 n3 n4 i (j, k)
            * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
        - ∑ j : Idx (2 * M), cenRow M c E2 E3 E4 (dblPos i.2) j
            * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
        + centredStep M c E2 E3 E4 i.1 i.2 * ∑ j : Idx (2 * M),
            cenRow M c E2 E3 E4 (endPos i.1 i.2) j
              * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [centredP, Matrix.of_apply, ← hE2, ← hE3, ← hE4]
    ring
  rw [hsplit, hs, hd, he]
  unfold gaugePar centredStep
  linear_combination
    (cenTurn M c (dblPos i.2) * coarseStep M c E2 E3 E4 i.1 i.2 * lam (endPos i.1 i.2)) * ht

/-- `CJ5` (`centredStep_c0`). At zero amplitude the centred step is the transport of the
plane wave along the coarse link. -/
theorem centredStep_c0 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    (centredStep M c E2 E3 E4 μ X).c0 = (planeEnd M E2 E3 E4 μ X).c0 := by
  unfold centredStep
  rw [Jet2.mul_c0, Jet2.mul_c0, cenTurn_c0, cenTurnInv_c0, coarseStep_c0, one_mul, mul_one]

end Map

/-! ## CJ6. The coarse gauge parameter is a mean with weights that sum to one -/

section Weights

/-- `CJ6` (`outPlane`). The transport of the plane wave and of the boundary signs along a
transport to a corner. -/
noncomputable def outPlane (M : ℕ) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (fun ν (y : Fin (2 * M)) ↦ sgnFac ν y * cstFac E2 E3 E4 ν)
    (fun ν y ↦ sgnFac ν y
      * cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν)
    (outList ζ σ) x₀ 1).2

/-- `CJ6` (`outEnd_eq`). The transport of the fluctuation to a corner: the transport of the
plane wave, times for the charged field the square of the background phase of the
transport. -/
theorem outEnd_eq (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    outEnd M c E2 E3 E4 x₀ ζ σ
      = outPlane M E2 E3 E4 x₀ ζ σ
        * (if c then outHalfP M x₀ ζ σ * outHalfP M x₀ ζ σ else 1) := by
  have e11 : (1 : Jet2 ℂ) * 1 = 1 := mul_one 1
  have hA := walkEnd_mul_fac (inx (N := 2 * M)) ipv
    (fun ν y ↦ sgnFac ν y * cstFac E2 E3 E4 ν)
    (fun ν y ↦ sgnFac ν y * cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν)
    (fun ν y ↦ if c then hlfFac true ν y * hlfFac true ν y else 1)
    (fun ν y ↦ if c then hlfFac false ν y * hlfFac false ν y else 1)
    (outList ζ σ) x₀ 1 1
  rw [e11] at hA
  have hA2 : outEnd M c E2 E3 E4 x₀ ζ σ = outPlane M E2 E3 E4 x₀ ζ σ
      * (walkEnd inx ipv
          (fun ν (y : Fin (2 * M)) ↦ if c then hlfFac true ν y * hlfFac true ν y else 1)
          (fun ν y ↦ if c then hlfFac false ν y * hlfFac false ν y else 1)
          (outList ζ σ) x₀ 1).2 :=
    congrArg Prod.snd hA
  rw [hA2]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [walkEnd_one]
  · simp only [↓reduceIte]
    have hH := walkEnd_mul_fac (inx (N := 2 * M)) ipv (hlfFac true) (hlfFac false)
      (hlfFac true) (hlfFac false) (outList ζ σ) x₀ 1 1
    rw [e11] at hH
    rw [hH]
    rfl

theorem half_add_half : constHom (1 / 2 : ℂ) + constHom (1 / 2 : ℂ) = (1 : Jet2 ℂ) := by
  rw [← map_add]
  have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
  rw [h1, map_one]

/-- `CJ6` (`gaugePar_charged`). THE COARSE GAUGE PARAMETER OF THE CHARGED FIELD: the value
at the site with the weight `1 - Re m`, and the transported values at the corners of the
384 transports with the weights of their background phases, all over `1 + i Im m`. -/
theorem gaugePar_charged (M : ℕ) (E2 E3 E4 : ℂ) (lam : Fin (2 * M) → Jet2 ℂ)
    (x₀ : Fin (2 * M)) :
    gaugePar M true E2 E3 E4 lam x₀
      = Jet2.recip (den M x₀) * ((denc M x₀ - cenM M x₀) * lam x₀
          + avgC fun ζ σ ↦ outPlane M E2 E3 E4 x₀ ζ σ * outHalfP M x₀ ζ σ
              * lam (outPos x₀ ζ σ)) := by
  have hPM := outHalfP_mul_outHalfM M x₀
  have hpt : avgC (fun ζ σ ↦ cenWeight M true x₀ ζ σ
        * (lam x₀ - outEnd M true E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ)))
      = avgC (fun ζ σ ↦ (Jet2.recip (den M x₀) * lam x₀) * outHalfM M x₀ ζ σ
          + (-Jet2.recip (den M x₀))
            * (outPlane M E2 E3 E4 x₀ ζ σ * outHalfP M x₀ ζ σ * lam (outPos x₀ ζ σ))) := by
    refine avgC_congr fun ζ σ ↦ ?_
    rw [outEnd_eq]
    simp only [cenWeight, ↓reduceIte]
    linear_combination (-(Jet2.recip (den M x₀) * outPlane M E2 E3 E4 x₀ ζ σ
      * outHalfP M x₀ ζ σ * lam (outPos x₀ ζ σ))) * hPM ζ σ
  have hM' : avgC (outHalfM M x₀) = cenM M x₀ := rfl
  unfold gaugePar cenGrad
  rw [hpt, avgC_add_mul, hM']
  simp only [cenTurn, ↓reduceIte]
  ring

/-- `CJ6` (`charged_weights`). The weights of the charged gauge parameter sum to one:
`(1 - i Im m - conj m) + m = 1 + i Im m`. -/
theorem charged_weights (M : ℕ) (x₀ : Fin (2 * M)) :
    Jet2.recip (den M x₀) * ((denc M x₀ - cenM M x₀) + cenP M x₀) = 1 := by
  have h := den_mul_recip M x₀
  have e : (denc M x₀ - cenM M x₀) + cenP M x₀ = den M x₀ := by
    unfold den denc cenI
    linear_combination (cenM M x₀ - cenP M x₀) * half_add_half
  rw [e, mul_comm]
  exact h

/-- `CJ6` (`gaugePar_neutral`). THE COARSE GAUGE PARAMETER OF THE NEUTRAL FIELD: the value at
the site with the weight `1 + (Im m)² - Re m`, and the transported values at the corners with
the weights of the real parts of the background phases, all over `1 + (Im m)²`. -/
theorem gaugePar_neutral (M : ℕ) (E2 E3 E4 : ℂ) (lam : Fin (2 * M) → Jet2 ℂ)
    (x₀ : Fin (2 * M)) :
    gaugePar M false E2 E3 E4 lam x₀
      = Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
        * ((den M x₀ * denc M x₀ - constHom (1 / 2 : ℂ) * (cenP M x₀ + cenM M x₀)) * lam x₀
          + avgC fun ζ σ ↦ constHom (1 / 2 : ℂ) * (outHalfP M x₀ ζ σ + outHalfM M x₀ ζ σ)
              * (outPlane M E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ))) := by
  have hd := den_mul_recip M x₀
  have hdc := denc_mul_recip M x₀
  have hpt : avgC (fun ζ σ ↦ cenWeight M false x₀ ζ σ
        * (lam x₀ - outEnd M false E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ)))
      = avgC (fun ζ σ ↦ (Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
            * constHom (1 / 2 : ℂ) * lam x₀) * outHalfP M x₀ ζ σ
          + (Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
            * constHom (1 / 2 : ℂ) * lam x₀) * outHalfM M x₀ ζ σ)
        + (-(Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)))
          * avgC (fun ζ σ ↦ constHom (1 / 2 : ℂ) * (outHalfP M x₀ ζ σ + outHalfM M x₀ ζ σ)
              * (outPlane M E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ))) := by
    have h1 := avgC_add_mul (1 : Jet2 ℂ) (-(Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)))
      (fun ζ σ ↦ (Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
            * constHom (1 / 2 : ℂ) * lam x₀) * outHalfP M x₀ ζ σ
          + (Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
            * constHom (1 / 2 : ℂ) * lam x₀) * outHalfM M x₀ ζ σ)
      (fun ζ σ ↦ constHom (1 / 2 : ℂ) * (outHalfP M x₀ ζ σ + outHalfM M x₀ ζ σ)
          * (outPlane M E2 E3 E4 x₀ ζ σ * lam (outPos x₀ ζ σ)))
    rw [one_mul] at h1
    rw [← h1]
    refine avgC_congr fun ζ σ ↦ ?_
    rw [outEnd_eq]
    simp only [cenWeight, Bool.false_eq_true, ↓reduceIte]
    ring
  have hP' : avgC (outHalfP M x₀) = cenP M x₀ := rfl
  have hM' : avgC (outHalfM M x₀) = cenM M x₀ := rfl
  unfold gaugePar cenGrad
  rw [hpt, avgC_add_mul, hP', hM']
  simp only [cenTurn, Bool.false_eq_true, ↓reduceIte]
  linear_combination (-(lam x₀ * (denc M x₀ * Jet2.recip (denc M x₀)))) * hd - lam x₀ * hdc

/-- `CJ6` (`neutral_weights`). The weights of the neutral gauge parameter sum to one. -/
theorem neutral_weights (M : ℕ) (x₀ : Fin (2 * M)) :
    Jet2.recip (den M x₀) * Jet2.recip (denc M x₀)
        * ((den M x₀ * denc M x₀ - constHom (1 / 2 : ℂ) * (cenP M x₀ + cenM M x₀))
          + constHom (1 / 2 : ℂ) * (cenP M x₀ + cenM M x₀)) = 1 := by
  have hd := den_mul_recip M x₀
  have hdc := denc_mul_recip M x₀
  linear_combination (denc M x₀ * Jet2.recip (denc M x₀)) * hd + hdc

end Weights

/-! ## CJ7. The telescope of the block step with the centred reading -/

/-- `CJ7` (`sum_logDetJet2_vecOp_centredBlock`). THE TELESCOPE OF THE BLOCK STEP WITH THE
READING OF THE CENTRED MAP ON THE VECTOR OPERATOR: the sum of the second-order coefficients
at the eight joined triples is the rung's number plus the coefficient of the coarse
operator. -/
theorem sum_logDetJet2_vecOp_centredBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∑ k : Fin 8, logDetJet2 (vecOp (complexPhases (2 * M)) (2 * M) c s
        (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
        (aliasTriple M n2 n3 n4 k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
              (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
          + constHom ((a : ℝ) : ℂ)
            • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4))
        + logDetJet2 (constHom ((a : ℝ) : ℂ)
              • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (centredP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                    vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                      (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
                  + constHom ((a : ℝ) : ℂ)
                    • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4))⁻¹
                * jetAdjoint (centredP M c n2 n3 n4))) :=
  sum_logDetJet2_vecOp_eq_telescope (2 * M) (by omega) c s (aliasTriple M n2 n3 n4)
    (centredP M c n2 n3 n4) (jetAdjoint (centredP M c n2 n3 n4)) ha (map_c0_jetAdjoint _)

/-- `CJ7` (`posRe_coarse_vecOp_centredBlock`). After the block step with the reading of the
centred map on the vector operator the coarse fluctuations are left with an operator of
positive real form at zero amplitude. -/
theorem posRe_coarse_vecOp_centredBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (centredP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                  (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
              + constHom ((a : ℝ) : ℂ)
                • (jetAdjoint (centredP M c n2 n3 n4) * centredP M c n2 n3 n4))⁻¹
            * jetAdjoint (centredP M c n2 n3 n4))).map Jet2.c0) :=
  posRe_coarse_of_posRe _ (centredP M c n2 n3 n4) (jetAdjoint (centredP M c n2 n3 n4)) ha
    (map_c0_jetAdjoint _)
    (posRe_blockDiagonal_vecOp_c0 (2 * M) (by omega) c s (aliasTriple M n2 n3 n4))

end Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
