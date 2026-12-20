/-
  Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
  The one-loop instrument at zero amplitude reads the periodic box on plane waves. A vector
  of the fine instrument at the eight joined momentum triples is a field of plane waves on
  the links of the periodic box of the side 4M; the centred reading of root 1544 of that
  field is the coarse plane wave times the centred map of the instrument at zero amplitude
  applied to the vector. So the contraction 17/36 of root 1545 and the floor of the centred
  rung of root 1544, proved on the periodic box, hold on the antiperiodic instrument, for
  every side, both families and every momentum triple: the centred map at zero amplitude
  multiplies the squared length by at most 8 · 17/36, and min(1, a, 6/37) is a floor of the
  sum of the squared covariant differences plus a times the squared length of the centred
  map.
-/
import Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D
import Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

/-!
# The one-loop instrument at zero amplitude reads the periodic box on plane waves

## What it binds
Root 1519's walks (`walkRead`, `walkEnd`, `walkPos`, `outList`, `stapledWalk`, `wires`), its
steps of the chain (`inx`, `ipv`, `nxt0`, `adjFac`, `hlfFac`, `sgnFac`, `cstFac`, `bd`), its
`dblPos`, `endPos`, `planeEnd` and `phE`; the centred map of the instrument `centredP` with
`cenRow`, `cenWeight`, `cenTurn` and `centredStep`; root 1514's `aliasTriple`; root 1247's
ring of 2-jets and its phases with their law; root 485's linear transports `linFwdTrans` and
`linStapledPath`; root 469's `dblSite4D`, `blockSite4D` and `faceOffsets4D`; root 1535's
`transEnd`; root 1544's `centredReading` and `flat_centred_floor`; root 1545's
`sum_centredReading_le`; root 1347's `flatFeynmanForm`, `linkL2NormSq` and `frobNormSqC`; the
library's `centredLin` with `centredLin_eq_centredReading`.

## The statement it supplies
The order of work of 2026-12-19 on the stapled Wilson step asks, in item 2 of its next
proofs, that the coercivity of the changed reading be verified in the periodic and in the
antiperiodic setting. Roots 1544 and 1545 hold the floor and the contraction of the centred
reading on the periodic box. This module holds both on the antiperiodic instrument of root
1247 at zero amplitude, for the centred map `centredP`, at every side `M ≥ 1`, both families
and every momentum triple:
* `sum_normSq_centredP_c0_le`: `‖P₀ w‖² ≤ 8 · (17/36) ‖w‖²` for every vector `w` of the fine
  instrument at the eight joined triples, `P₀` the centred map at zero amplitude. With the
  eight aliases normalised by `1/√8` the map and its adjoint multiply the squared length by
  at most `17/36`: the number below one that the fields `hQ0`, `hQd0` and `hρ` of root 1518's
  `tendsto_logDetJet2_top_of_bounds` ask of the zero-amplitude parts of the maps of a tower.
* `floor_centredP_c0`: `min 1 (min a (6/37)) ‖w‖² ≤ Σ_α ‖D_α w‖² + a ‖P₀ w‖²` for `a ≥ 0`,
  `D_α` the covariant forward differences of the chain with the phases of the triple.

## The route
A vector `w` of the fine instrument (direction, site of the chain of `2M` sites, one of the
eight joined triples) is spread on the links of the periodic box of the side `4M`: at the
link `(z, ν)` the sum over the eight aliases of the plane wave of the alias at `z` times the
component of `w` at `ν`, at the site of the chain under `z` and at the alias (`planeField`).
The plane wave is antiperiodic on the side `2M` along the chain and carries the phases of the
alias along the three other directions; on the box of the doubled side it is periodic.
1. A step of the box multiplies the plane wave by the factor of the step of the chain at zero
   amplitude, so the sum of a plane field along a walk of the box is the plane wave at the
   start times the reading of the walk on the chain (`sum_walkRead_proj`, `boxWalk_plane`).
2. Root 1544's centred reading is a mean of sums along walks (`boxRead`,
   `centredReading_apply_boxRead`), and the rows of `centredP` at zero amplitude are the same
   means of readings of walks of the chain (`sum_centredP_c0`). So the centred reading of
   the plane field at the coarse link `(y, μ)` is the coarse plane wave at `y` times the
   entry of `P₀ w` at `μ` and the site of the coarse chain under `y` (`boxRead_planeField`).
3. The eight aliases are orthogonal on the box. They differ by the signs `(-1)^(b · z)` on
   the three transverse coordinates; the eight unit shifts of those coordinates are
   bijections of the box that keep the site of the chain; the eight sign vectors are
   orthogonal (`had_orth`, `sum_normSq_aliasComb`). So the squared length of the plane field
   is `2 (4M)³` times that of `w` (`sum_normSq_planeField`), and the squared length of its
   centred reading is `2 (2M)³` times that of `P₀ w` (`sum_normSq_boxRead_planeField`).
4. The forward difference of the plane field of `w` along `α` is the plane field of `D_α w`
   (`planeField_shift`), so root 1347's flat form on it is `2 (4M)³ Σ_α ‖D_α w‖²`
   (`flatFeynmanForm_planeField`).
Root 1545's contraction and root 1544's floor on the box, divided by `2 (2M)³`, are the two
statements: `(4M)³ = 8 (2M)³` puts the factor `8` on the contraction and turns the sharpness
`8a` of the box into the sharpness `a` of the instrument.

## What it defines and proves
* `PW1` (`sum_walkRead_nil`, `sum_walkRead_cons_fwd`, `sum_walkRead_cons_bwd`,
  `sum_walkRead_append`, `sum_walkRead_proj`). Sums along the walks of root 1519; a field
  that a projection carries to a chain, with the factors of the chain, is read along a walk
  as the walk is read on the chain.
* `PW2` (`prevSite`, `shift_prevSite`, `prevSite_shift`, `boxWalk`, `boxEnd`, `boxWalk_nil`,
  `boxWalk_fwd`, `boxWalk_bwd`, `boxWalk_append`, `boxEnd_nil`, `boxEnd_fwd`, `boxEnd_bwd`,
  `boxEnd_append`, `boxWalk_out`, `boxEnd_out`, `boxWalk_back`, `boxWalk_stapled`). The sum
  of a function of the links of a periodic box along a walk; root 485's `linFwdTrans` and
  `linStapledPath` are such sums along `outList` and `stapledWalk`.
* `PW3` (`linCondStep_apply`, `linFwdTrans_apply`, `linStapledPath_apply`, `dblCoord_succ`,
  `transEnd_dbl`, `transEnd_dbl_shift`, `linStapledPath_eq_boxWalk`, `boxRead`,
  `centredReading_apply_boxRead`, `sum_normSq_boxRead_le`). Every entry of root 1544's
  centred reading is `boxRead` of the entries of the field: the mean over the 192 stapled
  walks of the coarse link, minus the mean over the 384 out-walks of the cell, plus the mean
  over the 384 out-walks of the neighbouring cell; the contraction `17/36` in that form.
* `PW4` (`chainPos`, `halfSign`, `planePhase`, `sgn0`, `cst0`, `fac0`, `val_add_one`,
  `chainPos_shift`, `sign_step`, `pow_val_add_one`, `planePhase_shift`, `chainPos_back`,
  `fac0_mul`, `planePhase_back`, `boxWalk_plane`). The plane wave of the chain of `m` sites
  on the periodic box of the side `2m`, and its factor at every step.
* `PW5` (`map_walkRead`, `sum_walkRead_scale`, `adjFac_c0`, `pathRead_c0`, `outRead_c0`,
  `chainSum`, `sum_centredP_c0`). The rows of the centred map of the instrument at zero
  amplitude as means of readings of walks of the chain.
* `PW6` (`sum_zmod_val`, `sum_zmod_mod`, `headTail`, `sum_chainPos`, `sum_sq_orth`,
  `sum_normSq_orth`, `hadE`, `had_orth`, `had_orth_real`, `shift_bij`, `chainPos_iter`,
  `planePhase_iter`, `bitShift`, `bitShift_bij`, `chainPos_bitShift`, `planePhase_bitShift`,
  `normSq_planePhase`, `phE_alias`, `phE_pow`, `normSq_of_conj_mul`, `normSq_aliasUnit`,
  `aliasWave`, `aliasWave_bitShift`, `normSq_aliasWave`, `aliasComb`, `aliasComb_bitShift`,
  `sum_eps_normSq_aliasComb`, `sum_normSq_aliasComb`, `planeField`,
  `sum_normSq_planeField`). The count `2 (2m)³` of the box over the chain; the orthogonality
  of the eight sign vectors; THE EIGHT ALIASES ARE ORTHOGONAL ON THE BOX; the squared length
  of the plane field.
* `PW7` (`sum3_comm`, `dbl_shift`, `boxWalk_sum`, `boxWalk_plane_chainSum`, `val_dbl`,
  `chainPos_dbl`, `chainPos_dbl_shift`, `planeEnd_c0`, `aliasSum`, `aliasEnd`,
  `sum_centredP_c0_alias`, `neg_one_pow_even`, `aliasWave_dbl`, `aliasWave_dbl_shift`,
  `boxWalk_planeField`, `boxRead_planeField`, `sum_normSq_boxRead_planeField`,
  `sum_normSq_centredP_c0_le`). THE CENTRED READING OF THE PLANE FIELD and THE CONTRACTION OF
  THE CENTRED MAP OF THE INSTRUMENT AT ZERO AMPLITUDE.
* `PW8` (`gradW`, `planeField_shift`, `flatFeynmanForm_planeField`, `floor_centredP_c0`).
  THE FLOOR OF THE CENTRED RUNG ON THE INSTRUMENT.

## The constants at the values their hypotheses force
`8 · 17/36 = 34/9`: the instrument's map carries the coefficient one on each of the eight
aliases, and `17/36 = 0.4722` after the normalisation by `1/√8`. The floor `min 1 (min a
(6/37))` is `a` for `a ≤ 6/37 = 0.1622` and `6/37` above it; it does not depend on the side.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D

/-! ## PW1. Sums along walks -/

section Walks

variable {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]

/-- `PW1` (`sum_walkRead_nil`). The empty walk reads nothing. -/
theorem sum_walkRead_nil (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) (x : X) (w : R)
    (g : Fin 4 × X → R) : ∑ i, walkRead nx pv fc fi [] x w i * g i = 0 := by
  simp [walkRead]

/-- `PW1` (`sum_walkRead_cons_fwd`). A step with a direction reads the link left behind. -/
theorem sum_walkRead_cons_fwd (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) (ν : Fin 4)
    (t : List (Fin 4 × Bool)) (x : X) (w : R) (g : Fin 4 × X → R) :
    ∑ i, walkRead nx pv fc fi ((ν, false) :: t) x w i * g i
      = w * g (ν, x) + ∑ i, walkRead nx pv fc fi t (nx ν x) (w * fc ν x) i * g i := by
  simp only [walkRead, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  rw [sum_single_mul]

/-- `PW1` (`sum_walkRead_cons_bwd`). A step against a direction reads the link walked back,
with the sign minus. -/
theorem sum_walkRead_cons_bwd (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) (ν : Fin 4)
    (t : List (Fin 4 × Bool)) (x : X) (w : R) (g : Fin 4 × X → R) :
    ∑ i, walkRead nx pv fc fi ((ν, true) :: t) x w i * g i
      = -(w * fi ν (pv ν x)) * g (ν, pv ν x)
        + ∑ i, walkRead nx pv fc fi t (pv ν x) (w * fi ν (pv ν x)) i * g i := by
  simp only [walkRead, ↓reduceIte, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [sum_single_mul]

/-- `PW1` (`sum_walkRead_append`). The reading of two walks one after the other. -/
theorem sum_walkRead_append (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R)
    (l₁ l₂ : List (Fin 4 × Bool)) (x : X) (w : R) (g : Fin 4 × X → R) :
    ∑ i, walkRead nx pv fc fi (l₁ ++ l₂) x w i * g i
      = ∑ i, walkRead nx pv fc fi l₁ x w i * g i
        + ∑ i, walkRead nx pv fc fi l₂ (walkEnd nx pv fc fi l₁ x w).1
            (walkEnd nx pv fc fi l₁ x w).2 i * g i := by
  induction l₁ generalizing x w with
  | nil => simp [walkRead, walkEnd]
  | cons s t ih =>
    obtain ⟨ν, b⟩ := s
    cases b
    · rw [List.cons_append, sum_walkRead_cons_fwd, sum_walkRead_cons_fwd, ih]
      simp only [walkEnd, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [List.cons_append, sum_walkRead_cons_bwd, sum_walkRead_cons_bwd, ih]
      simp only [walkEnd, ↓reduceIte]
      ring

/-- `PW1` (`sum_walkRead_proj`). THE PROJECTION OF A PLANE FIELD. Let `π` map the sites `Z`
of a box onto the sites `X` of the chain, and `φ` be a function of the sites of the box that
a step multiplies by the factor of the chain. The reading of a walk of the box, with no
factors, on the field `φ z · g (ν, π z)` is the reading of the same walk on the chain with
its factors, on `g`, started with the weight `φ` of the start. -/
theorem sum_walkRead_proj {Z : Type*} [Fintype Z] [DecidableEq Z]
    (nxZ pvZ : Fin 4 → Z → Z) (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R)
    (π : Z → X) (φ : Z → R)
    (hn : ∀ ν z, π (nxZ ν z) = nx ν (π z)) (hp : ∀ ν z, π (pvZ ν z) = pv ν (π z))
    (hφn : ∀ ν z, φ (nxZ ν z) = φ z * fc ν (π z))
    (hφp : ∀ ν z, φ (pvZ ν z) = φ z * fi ν (pv ν (π z)))
    (g : Fin 4 × X → R) (l : List (Fin 4 × Bool)) (z : Z) (W : R) :
    ∑ e : Fin 4 × Z, walkRead nxZ pvZ (fun _ _ ↦ (1 : R)) (fun _ _ ↦ (1 : R)) l z W e
        * (φ e.2 * g (e.1, π e.2))
      = ∑ j : Fin 4 × X, walkRead nx pv fc fi l (π z) (W * φ z) j * g j := by
  induction l generalizing z W with
  | nil => rw [sum_walkRead_nil, sum_walkRead_nil]
  | cons s t ih =>
    obtain ⟨ν, b⟩ := s
    cases b
    · rw [sum_walkRead_cons_fwd, sum_walkRead_cons_fwd, ih, hn, hφn]
      have e : W * 1 * (φ z * fc ν (π z)) = W * φ z * fc ν (π z) := by ring
      rw [e]
      ring
    · rw [sum_walkRead_cons_bwd, sum_walkRead_cons_bwd, ih, hp, hφp]
      have e : W * 1 * (φ z * fi ν (pv ν (π z))) = W * φ z * fi ν (pv ν (π z)) := by ring
      rw [e]
      ring

end Walks


/-! ## PW2. The linear transports of root 485 are sums along the walks of root 1519 -/

section BoxWalks

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D

variable {K : Fin 4 → ℕ} [∀ μ, NeZero (K μ)]

/-- `PW2` (`prevSite`). The step against a direction on the periodic box. -/
def prevSite (z : Site4D K) (ν : Fin 4) : Site4D K := Function.update z ν (z ν - 1)

omit [∀ μ, NeZero (K μ)] in
@[simp]
theorem shift_prevSite (z : Site4D K) (ν : Fin 4) : shiftSite4D (prevSite z ν) ν = z := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, prevSite]
  · simp [shiftSite4D, prevSite, h]

omit [∀ μ, NeZero (K μ)] in
@[simp]
theorem prevSite_shift (z : Site4D K) (ν : Fin 4) : prevSite (shiftSite4D z ν) ν = z := by
  funext ρ
  by_cases h : ρ = ν
  · subst h
    simp [shiftSite4D, prevSite]
  · simp [shiftSite4D, prevSite, h]

/-- `PW2` (`boxWalk`). The sum of a function of the links of the box along a walk of the box:
the reading of the walk with no factors. -/
noncomputable def boxWalk (F : Link4D K → ℂ) (l : List (Fin 4 × Bool)) (z : Site4D K) : ℂ :=
  ∑ e : Fin 4 × Site4D K,
    walkRead (fun ν z ↦ shiftSite4D z ν) (fun ν z ↦ prevSite z ν) (fun _ _ ↦ (1 : ℂ))
      (fun _ _ ↦ (1 : ℂ)) l z 1 e * F (e.2, e.1)

/-- `PW2` (`boxEnd`). The site at the end of a walk of the box. -/
def boxEnd (l : List (Fin 4 × Bool)) (z : Site4D K) : Site4D K :=
  walkPos (fun ν z ↦ shiftSite4D z ν) (fun ν z ↦ prevSite z ν) l z

theorem boxWalk_nil (F : Link4D K → ℂ) (z : Site4D K) : boxWalk F [] z = 0 := by
  unfold boxWalk
  exact sum_walkRead_nil _ _ _ _ _ _ _

theorem boxWalk_fwd (F : Link4D K → ℂ) (ν : Fin 4) (t : List (Fin 4 × Bool)) (z : Site4D K) :
    boxWalk F ((ν, false) :: t) z = F (z, ν) + boxWalk F t (shiftSite4D z ν) := by
  unfold boxWalk
  rw [sum_walkRead_cons_fwd]
  simp only [one_mul, mul_one]

theorem boxWalk_bwd (F : Link4D K → ℂ) (ν : Fin 4) (t : List (Fin 4 × Bool)) (z : Site4D K) :
    boxWalk F ((ν, true) :: t) z = -F (prevSite z ν, ν) + boxWalk F t (prevSite z ν) := by
  unfold boxWalk
  rw [sum_walkRead_cons_bwd]
  simp only [one_mul, mul_one, neg_mul]

theorem boxWalk_append (F : Link4D K → ℂ) (l₁ l₂ : List (Fin 4 × Bool)) (z : Site4D K) :
    boxWalk F (l₁ ++ l₂) z = boxWalk F l₁ z + boxWalk F l₂ (boxEnd l₁ z) := by
  unfold boxWalk boxEnd
  rw [sum_walkRead_append, walkEnd_fst, walkEnd_one]

omit [∀ μ, NeZero (K μ)] in
theorem boxEnd_nil (z : Site4D K) : boxEnd ([] : List (Fin 4 × Bool)) z = z := rfl

omit [∀ μ, NeZero (K μ)] in
theorem boxEnd_fwd (ν : Fin 4) (t : List (Fin 4 × Bool)) (z : Site4D K) :
    boxEnd ((ν, false) :: t) z = boxEnd t (shiftSite4D z ν) := by
  simp [boxEnd, walkPos]

omit [∀ μ, NeZero (K μ)] in
theorem boxEnd_bwd (ν : Fin 4) (t : List (Fin 4 × Bool)) (z : Site4D K) :
    boxEnd ((ν, true) :: t) z = boxEnd t (prevSite z ν) := by
  simp [boxEnd, walkPos]

omit [∀ μ, NeZero (K μ)] in
theorem boxEnd_append (l₁ l₂ : List (Fin 4 × Bool)) (z : Site4D K) :
    boxEnd (l₁ ++ l₂) z = boxEnd l₂ (boxEnd l₁ z) := by
  unfold boxEnd
  exact walkPos_append _ _ _ _ _

/-- `PW2` (`boxWalk_out`). THE LINEAR TRANSPORT OF ROOT 485 IS THE SUM ALONG THE OUT-WALK. -/
theorem boxWalk_out (F : Link4D K → ℂ) (z : Site4D K) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : boxWalk F (outList η σ) z = linFwdTrans F z η σ := by
  unfold outList linFwdTrans
  cases h0 : η (σ 0) <;> cases h1 : η (σ 1) <;> cases h2 : η (σ 2) <;> cases h3 : η (σ 3) <;>
    simp [boxWalk_nil, boxWalk_fwd, linCondStep, condStepSite, add_assoc]

omit [∀ μ, NeZero (K μ)] in
/-- `PW2` (`boxEnd_out`). The out-walk ends where the transport of root 469 ends. -/
theorem boxEnd_out (z : Site4D K) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    boxEnd (outList η σ) z = transEnd z η σ := by
  unfold outList transEnd
  cases h0 : η (σ 0) <;> cases h1 : η (σ 1) <;> cases h2 : η (σ 2) <;> cases h3 : η (σ 3) <;>
    simp [boxEnd_nil, boxEnd_fwd, condStepSite]

/-- `PW2` (`boxWalk_back`). The walk back from the end of a transport reads the transport with
the sign minus. -/
theorem boxWalk_back (F : Link4D K → ℂ) (z : Site4D K) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    boxWalk F (backList η σ) (transEnd z η σ) = -linFwdTrans F z η σ := by
  unfold backList transEnd linFwdTrans
  cases h0 : η (σ 0) <;> cases h1 : η (σ 1) <;> cases h2 : η (σ 2) <;> cases h3 : η (σ 3) <;>
    simp [boxWalk_nil, boxWalk_bwd, linCondStep, condStepSite]

/-- `PW2` (`boxWalk_stapled`). THE LINEAR STAPLED PATH IS THE SUM ALONG THE STAPLED WALK: out to
the wire, two links of the direction of the coarse link, and back by the transport of the site
`z'`, whenever the transport from `z'` ends two steps along `μ` from the end of the transport
from `z`. -/
theorem boxWalk_stapled (F : Link4D K → ℂ) (z z' : Site4D K) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4))
    (hend : shiftSite4D (shiftSite4D (transEnd z η σ) μ) μ = transEnd z' η σ) :
    boxWalk F (stapledWalk μ η σ) z
      = linFwdTrans F z η σ
        + (F (transEnd z η σ, μ) + F (shiftSite4D (transEnd z η σ) μ, μ))
        - linFwdTrans F z' η σ := by
  unfold stapledWalk
  rw [boxWalk_append, boxWalk_out, boxEnd_out, List.cons_append, List.cons_append,
    List.nil_append, boxWalk_fwd, boxWalk_fwd, hend, boxWalk_back]
  ring

end BoxWalks

/-! ## PW3. The centred reading of root 1544 is a mean of sums along walks -/

section BoxReading

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D (blockSite4D fineOffset boolStep condStepSite
  faceOffsets4D)
open Aperanton.OneLoopBackgroundDetShift4D
open Aperanton.BlockCentreOfSU2FromTheTransportsOfACell4D (transEnd transEnd_apply)
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (centredReading)
open Aperanton.GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D (sum_centredReading_le)
open Aperanton.DerivativeOfTheCentredPathOfSU2AtTheIdentity4D
open Aperanton.CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] {d : ℕ}

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] in
theorem linCondStep_apply {K : Fin 4 → ℕ} (X : Link4D K → Matrix (Fin d) (Fin d) ℂ)
    (y : Site4D K) (ν : Fin 4) (b : Bool) (i j : Fin d) :
    (linCondStep X y ν b) i j = linCondStep (fun e ↦ X e i j) y ν b := by
  cases b <;> rfl

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] in
theorem linFwdTrans_apply {K : Fin 4 → ℕ} (X : Link4D K → Matrix (Fin d) (Fin d) ℂ)
    (z : Site4D K) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (i j : Fin d) :
    (linFwdTrans X z η σ) i j = linFwdTrans (fun e ↦ X e i j) z η σ := by
  unfold linFwdTrans
  dsimp only
  simp only [Matrix.add_apply, linCondStep_apply]

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] in
theorem linStapledPath_apply {Kc K : Fin 4 → ℕ} (X : Link4D K → Matrix (Fin d) (Fin d) ℂ)
    (ℓ : Link4D Kc) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (i j : Fin d) :
    (linStapledPath X ℓ η σ) i j = linStapledPath (fun e ↦ X e i j) ℓ η σ := by
  unfold linStapledPath linLongTwoStep
  simp only [Matrix.add_apply, Matrix.sub_apply, linFwdTrans_apply]

omit [∀ μ, NeZero (2 * N μ)] in
/-- `PW3` (`dblCoord_succ`). The doubled coordinate of the next coarse site. -/
theorem dblCoord_succ {n : ℕ} [NeZero n] (a : ZMod n) :
    ((2 * (a + 1).val : ℕ) : ZMod (2 * n)) = ((2 * a.val : ℕ) : ZMod (2 * n)) + 2 := by
  have hv : (a + 1).val = (a.val + 1) % n := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have h1 : (2 * ((a.val + 1) % n) : ℕ) ≡ 2 * (a.val + 1) [MOD 2 * n] :=
    Nat.ModEq.mul_left' 2 (Nat.mod_modEq _ _)
  rw [hv, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1]
  push_cast
  ring

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero (2 * N μ)] in
/-- `PW3` (`transEnd_dbl`). The transport from the doubled site of `y` to the corner `η` ends
at the site `2 y + η` of root 469. -/
theorem transEnd_dbl (y : Site4D N) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    transEnd (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ = blockSite4D y η := by
  funext ρ
  rw [transEnd_apply]
  simp only [blockSite4D, fineOffset, Pi.add_apply]
  by_cases h : η ρ = true
  · simp [boolStep, h]
  · have h' : η ρ = false := by simpa using h
    simp [boolStep, h']

omit [∀ μ, NeZero (2 * N μ)] in
/-- `PW3` (`transEnd_dbl_shift`). Two steps along `μ` from the end of the transport of the
cell of `y` lead to the end of the transport of the cell of its neighbour. -/
theorem transEnd_dbl_shift (y : Site4D N) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    shiftSite4D (shiftSite4D (transEnd (dblSite4D (Nf := fun μ ↦ 2 * N μ) y) η σ) μ) μ
      = transEnd (dblSite4D (shiftSite4D y μ)) η σ := by
  funext ρ
  rw [transEnd_apply]
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, Function.update_self, transEnd_apply, dblSite4D]
    rw [dblCoord_succ]
    ring
  · simp only [shiftSite4D, Function.update_of_ne h, transEnd_apply, dblSite4D]

/-- `PW3` (`linStapledPath_eq_boxWalk`). The linear stapled path of root 485 on the box with
doubled sides is the sum along the stapled walk of root 1519 from the doubled site. -/
theorem linStapledPath_eq_boxWalk (F : Link4D (fun μ ↦ 2 * N μ) → ℂ) (y : Site4D N) (μ : Fin 4)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    linStapledPath F (y, μ) η σ = boxWalk F (stapledWalk μ η σ) (dblSite4D y) := by
  rw [boxWalk_stapled F _ _ μ η σ (transEnd_dbl_shift y μ η σ), transEnd_dbl]
  rfl

/-- `PW3` (`boxRead`). THE CENTRED READING AS A MEAN OF SUMS ALONG WALKS, on a complex function
of the links of the box with doubled sides: the mean over the 192 stapled walks of the coarse
link, minus the mean over the 384 out-walks of the cell, plus the mean over the 384 out-walks
of the neighbouring cell. -/
noncomputable def boxRead (F : Link4D (fun μ ↦ 2 * N μ) → ℂ) (y : Site4D N) (μ : Fin 4) : ℂ :=
  (1 / 192 : ℂ) * ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
      boxWalk F (stapledWalk μ η σ) (dblSite4D y)
    - (1 / 384 : ℂ) * ∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
        boxWalk F (outList η σ) (dblSite4D y)
    + (1 / 384 : ℂ) * ∑ η : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
        boxWalk F (outList η σ) (dblSite4D (shiftSite4D y μ))

/-- `PW3` (`centredReading_apply_boxRead`). Every entry of the centred reading of root 1544 of
a field of matrices is `boxRead` of the entries of the field. -/
theorem centredReading_apply_boxRead
    (X : LinkTorus4D (fun μ ↦ 2 * N μ) → Matrix (Fin d) (Fin d) ℂ) (y : Torus4D N)
    (μ : Fin 4) (i j : Fin d) :
    (centredReading X y μ) i j = boxRead (fun e ↦ X e i j) y μ := by
  rw [← centredLin_eq_centredReading]
  unfold centredLin cellLin pathAvg linStapledAvg boxRead
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    linStapledPath_apply, linFwdTrans_apply, linStapledPath_eq_boxWalk, boxWalk_out,
    Complex.real_smul]
  push_cast
  ring

/-- `PW3` (`sum_normSq_boxRead_le`). THE CONTRACTION IN WALK FORM, on complex functions of the
links: the sum over the coarse links of the squared modulus of `boxRead` is at most `17/36` of
the sum over the fine links of the squared modulus of the function. -/
theorem sum_normSq_boxRead_le (F : Link4D (fun μ ↦ 2 * N μ) → ℂ) :
    ∑ y : Site4D N, ∑ μ : Fin 4, Complex.normSq (boxRead F y μ)
      ≤ 17 / 36 * ∑ e : Link4D (fun μ ↦ 2 * N μ), Complex.normSq (F e) := by
  have h := sum_centredReading_le (N := N) (d := 1)
    (fun e ↦ Matrix.of fun _ _ ↦ F e)
  have e1 : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, frobNormSqC A = Complex.normSq (A 0 0) := by
    intro A
    unfold frobNormSqC
    simp [Complex.normSq_apply, sq]
  unfold linkL2NormSq at h
  simp only [e1, centredReading_apply_boxRead, Matrix.of_apply] at h
  exact h

end BoxReading

/-! ## PW4. The plane field on the periodic box of the doubled side -/

section Plane

open Aperanton Aperanton.LatticeGaugeModel4D

variable {m : ℕ} [NeZero m]

/-- `PW4` (`chainPos`). The site of the chain of `m` sites under a site of the periodic box
of the side `2 m`. -/
def chainPos (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) : Fin m :=
  ⟨(z 0).val % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- `PW4` (`halfSign`). The sign of the half of the box along the chain. -/
def halfSign (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) : ℂ := if (z 0).val < m then 1 else -1

/-- `PW4` (`planePhase`). THE PLANE WAVE of the instrument on the periodic box of the side
`2 m`: antiperiodic on the side `m` along the chain, the phases `E2`, `E3`, `E4` along the
other three directions. -/
noncomputable def planePhase (E2 E3 E4 : ℂ) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) : ℂ :=
  halfSign z * E2 ^ (z 1).val * E3 ^ (z 2).val * E4 ^ (z 3).val

/-- `PW4` (`sgn0`). The sign of the antiperiodic boundary of the chain, a complex number. -/
def sgn0 (ν : Fin 4) (x : Fin m) : ℂ := if ν = 0 then (if x.val + 1 = m then -1 else 1) else 1

/-- `PW4` (`cst0`). The phase of the plane wave along a direction. -/
def cst0 (E2 E3 E4 : ℂ) (ν : Fin 4) : ℂ :=
  if ν = 0 then 1 else if ν = 1 then E2 else if ν = 2 then E3 else E4

/-- `PW4` (`fac0`). The factor of a step of the chain at zero amplitude. -/
def fac0 (E2 E3 E4 : ℂ) (ν : Fin 4) (x : Fin m) : ℂ := sgn0 ν x * cst0 E2 E3 E4 ν

theorem val_add_one (a : ZMod (2 * m)) : (a + 1).val = (a.val + 1) % (2 * m) := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- `PW4` (`chainPos_shift`). A step of the box is a step of the chain. -/
theorem chainPos_shift (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) (ν : Fin 4) :
    chainPos (shiftSite4D z ν) = inx ν (chainPos z) := by
  by_cases h : ν = 0
  · subst h
    apply Fin.ext
    simp only [chainPos, shiftSite4D, Function.update_self, inx, ↓reduceIte, nxt0]
    rw [val_add_one, Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.mod_add_mod]
  · have h0 : (0 : Fin 4) ≠ ν := fun e ↦ h e.symm
    apply Fin.ext
    simp only [chainPos, shiftSite4D, Function.update_of_ne h0, inx, h, ↓reduceIte]

theorem sign_step (v : ℕ) (hv : v < 2 * m) :
    (if (v + 1) % (2 * m) < m then (1 : ℂ) else -1)
      = (if v < m then (1 : ℂ) else -1) * (if v % m + 1 = m then (-1 : ℂ) else 1) := by
  have hm := NeZero.pos m
  have h1 : v % m = if v < m then v else v - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.mp h), Nat.mod_eq_of_lt (by omega)]
  have h2 : (v + 1) % (2 * m) = if v + 1 = 2 * m then 0 else v + 1 := by
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem pow_val_add_one {E : ℂ} (hE : E ^ (2 * m) = 1) (a : ZMod (2 * m)) :
    E ^ (a + 1).val = E ^ a.val * E := by
  rw [val_add_one, ← pow_succ]
  conv_rhs =>
    rw [← Nat.div_add_mod (a.val + 1) (2 * m), pow_add, pow_mul, hE, one_pow, one_mul]

/-- `PW4` (`planePhase_shift`). A step of the box multiplies the plane wave by the factor of
the step of the chain. -/
theorem planePhase_shift {E2 E3 E4 : ℂ} (h2 : E2 ^ (2 * m) = 1) (h3 : E3 ^ (2 * m) = 1)
    (h4 : E4 ^ (2 * m) = 1) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) (ν : Fin 4) :
    planePhase E2 E3 E4 (shiftSite4D z ν)
      = planePhase E2 E3 E4 z * fac0 E2 E3 E4 ν (chainPos z) := by
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by
    fin_cases ν <;> simp
  · have hs := sign_step (m := m) (z 0).val (ZMod.val_lt _)
    have e0 : (shiftSite4D z 0) 0 = z 0 + 1 := by simp [shiftSite4D]
    have e1 : (shiftSite4D z 0) 1 = z 1 := by simp [shiftSite4D]
    have e2 : (shiftSite4D z 0) 2 = z 2 := by simp [shiftSite4D]
    have e3 : (shiftSite4D z 0) 3 = z 3 := by simp [shiftSite4D]
    simp only [planePhase, halfSign, e0, e1, e2, e3, val_add_one, hs, fac0, sgn0, cst0,
      chainPos, ↓reduceIte]
    ring_nf
  · have e0 : (shiftSite4D z 1) 0 = z 0 := by simp [shiftSite4D]
    have e1 : (shiftSite4D z 1) 1 = z 1 + 1 := by simp [shiftSite4D]
    have e2 : (shiftSite4D z 1) 2 = z 2 := by simp [shiftSite4D]
    have e3 : (shiftSite4D z 1) 3 = z 3 := by simp [shiftSite4D]
    simp only [planePhase, halfSign, e0, e1, e2, e3, pow_val_add_one h2, fac0, sgn0, cst0]
    simp
    ring_nf
  · have e0 : (shiftSite4D z 2) 0 = z 0 := by simp [shiftSite4D]
    have e1 : (shiftSite4D z 2) 1 = z 1 := by simp [shiftSite4D]
    have e2 : (shiftSite4D z 2) 2 = z 2 + 1 := by simp [shiftSite4D]
    have e3 : (shiftSite4D z 2) 3 = z 3 := by simp [shiftSite4D]
    simp only [planePhase, halfSign, e0, e1, e2, e3, pow_val_add_one h3, fac0, sgn0, cst0]
    simp
    ring_nf
  · have e0 : (shiftSite4D z 3) 0 = z 0 := by simp [shiftSite4D]
    have e1 : (shiftSite4D z 3) 1 = z 1 := by simp [shiftSite4D]
    have e2 : (shiftSite4D z 3) 2 = z 2 := by simp [shiftSite4D]
    have e3 : (shiftSite4D z 3) 3 = z 3 + 1 := by simp [shiftSite4D]
    simp only [planePhase, halfSign, e0, e1, e2, e3, pow_val_add_one h4, fac0, sgn0, cst0]
    simp
    ring_nf

/-- `PW4` (`chainPos_back`). A step back of the box is a step back of the chain. -/
theorem chainPos_back (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) (ν : Fin 4) :
    chainPos (prevSite z ν) = ipv ν (chainPos z) := by
  have h := chainPos_shift (prevSite z ν) ν
  rw [shift_prevSite] at h
  rw [h, ipv_inx]

omit [NeZero m] in
theorem fac0_mul {E2 E3 E4 E2' E3' E4' : ℂ} (h2 : E2' * E2 = 1) (h3 : E3' * E3 = 1)
    (h4 : E4' * E4 = 1) (ν : Fin 4) (x : Fin m) :
    fac0 E2' E3' E4' ν x * fac0 E2 E3 E4 ν x = 1 := by
  have hs : sgn0 ν x * sgn0 ν x = 1 := by
    unfold sgn0
    split_ifs <;> norm_num
  have hc : cst0 E2' E3' E4' ν * cst0 E2 E3 E4 ν = 1 := by
    unfold cst0
    split_ifs
    · exact one_mul 1
    · exact h2
    · exact h3
    · exact h4
  unfold fac0
  calc sgn0 ν x * cst0 E2' E3' E4' ν * (sgn0 ν x * cst0 E2 E3 E4 ν)
      = (sgn0 ν x * sgn0 ν x) * (cst0 E2' E3' E4' ν * cst0 E2 E3 E4 ν) := by ring
    _ = 1 := by rw [hs, hc, mul_one]

/-- `PW4` (`planePhase_back`). A step back of the box multiplies the plane wave by the factor
of the step back of the chain, the inverse factor of the link walked back. -/
theorem planePhase_back {E2 E3 E4 E2' E3' E4' : ℂ} (h2 : E2 ^ (2 * m) = 1)
    (h3 : E3 ^ (2 * m) = 1) (h4 : E4 ^ (2 * m) = 1) (c2 : E2' * E2 = 1) (c3 : E3' * E3 = 1)
    (c4 : E4' * E4 = 1) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) (ν : Fin 4) :
    planePhase E2 E3 E4 (prevSite z ν)
      = planePhase E2 E3 E4 z * fac0 E2' E3' E4' ν (ipv ν (chainPos z)) := by
  have h := planePhase_shift h2 h3 h4 (prevSite z ν) ν
  rw [shift_prevSite, chainPos_back] at h
  have hf := fac0_mul c2 c3 c4 ν (ipv ν (chainPos z))
  rw [h]
  linear_combination (-(planePhase E2 E3 E4 (prevSite z ν))) * hf

/-- `PW4` (`boxWalk_plane`). THE SUM OF A PLANE FIELD ALONG A WALK OF THE BOX is the plane wave
at the start times the reading of the walk on the chain at zero amplitude. -/
theorem boxWalk_plane {E2 E3 E4 E2' E3' E4' : ℂ} (h2 : E2 ^ (2 * m) = 1)
    (h3 : E3 ^ (2 * m) = 1) (h4 : E4 ^ (2 * m) = 1) (c2 : E2' * E2 = 1) (c3 : E3' * E3 = 1)
    (c4 : E4' * E4 = 1) (g : Fin 4 × Fin m → ℂ) (l : List (Fin 4 × Bool))
    (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    boxWalk (fun e ↦ planePhase E2 E3 E4 e.1 * g (e.2, chainPos e.1)) l z
      = ∑ j : Fin 4 × Fin m,
          walkRead inx ipv (fac0 E2 E3 E4) (fac0 E2' E3' E4') l (chainPos z)
            (1 * planePhase E2 E3 E4 z) j * g j := by
  unfold boxWalk
  exact sum_walkRead_proj (fun ν z ↦ shiftSite4D z ν) (fun ν z ↦ prevSite z ν) inx ipv
    (fac0 E2 E3 E4) (fac0 E2' E3' E4') chainPos (planePhase E2 E3 E4)
    (fun ν z ↦ chainPos_shift z ν) (fun ν z ↦ chainPos_back z ν)
    (fun ν z ↦ planePhase_shift h2 h3 h4 z ν)
    (fun ν z ↦ planePhase_back h2 h3 h4 c2 c3 c4 z ν) g l z 1

end Plane

/-! ## PW5. The rows of the instrument at zero amplitude -/

section ZeroAmplitude

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D (faceOffsets4D)
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-- `PW5` (`map_walkRead`). A homomorphism of rings carries the reading of a walk to the
reading with the images of the factors. -/
theorem map_walkRead {R S : Type*} [CommRing R] [CommRing S] {X : Type*} [DecidableEq X]
    (f : R →+* S) (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R)
    (l : List (Fin 4 × Bool)) (x : X) (w : R) (j : Fin 4 × X) :
    f (walkRead nx pv fc fi l x w j)
      = walkRead nx pv (fun ν y ↦ f (fc ν y)) (fun ν y ↦ f (fi ν y)) l x (f w) j := by
  induction l generalizing x w with
  | nil => simp [walkRead]
  | cons s t ih =>
    simp only [walkRead]
    split_ifs
    · rw [Pi.add_apply, Pi.add_apply, map_add, ih, map_mul]
      congr 1
      simp only [Pi.single_apply]
      split_ifs
      · rw [map_neg, map_mul]
      · exact map_zero f
    · rw [Pi.add_apply, Pi.add_apply, map_add, ih, map_mul]
      congr 1
      simp only [Pi.single_apply]
      split_ifs
      · rfl
      · exact map_zero f

/-- `PW5` (`sum_walkRead_scale`). The reading of a walk is linear in its starting weight. -/
theorem sum_walkRead_scale {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]
    (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) (g : Fin 4 × X → R)
    (l : List (Fin 4 × Bool)) (x : X) (a w : R) :
    ∑ j, walkRead nx pv fc fi l x (a * w) j * g j
      = a * ∑ j, walkRead nx pv fc fi l x w j * g j := by
  induction l generalizing x w with
  | nil => rw [sum_walkRead_nil, sum_walkRead_nil, mul_zero]
  | cons s t ih =>
    obtain ⟨ν, b⟩ := s
    cases b
    · rw [sum_walkRead_cons_fwd, sum_walkRead_cons_fwd,
        show a * w * fc ν x = a * (w * fc ν x) from mul_assoc _ _ _, ih]
      ring
    · rw [sum_walkRead_cons_bwd, sum_walkRead_cons_bwd,
        show a * w * fi ν (pv ν x) = a * (w * fi ν (pv ν x)) from mul_assoc _ _ _, ih]
      ring

/-- `PW5` (`adjFac_c0`). At zero amplitude the factor of a covariant step of the instrument is
the boundary sign times the phase of the plane wave. -/
theorem adjFac_c0 {N : ℕ} (c minus : Bool) (E2 E3 E4 : ℂ) (ν : Fin 4) (x : Fin N) :
    (adjFac c minus E2 E3 E4 ν x).c0 = fac0 E2 E3 E4 ν x := by
  have hh : (if c then hlfFac minus ν x * hlfFac minus ν x else (1 : Jet2 ℂ)).c0 = 1 := by
    cases c
    · rfl
    · simp only [↓reduceIte, Jet2.mul_c0, hlfFac_c0, mul_one]
  unfold adjFac fac0
  rw [Jet2.mul_c0, Jet2.mul_c0, hh, mul_one]
  congr 1
  · unfold sgnFac sgn0 bd bdSign
    split_ifs <;> simp
  · unfold cstFac cst0
    split_ifs <;> simp

/-- `PW5` (`pathRead_c0`). The reading of a stapled path at zero amplitude. -/
theorem pathRead_c0 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (j : Idx (2 * M)) :
    (pathRead M c E2 E3 E4 μ X η σ j).c0
      = walkRead inx ipv (fac0 E2 E3 E4)
          (fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
          (stapledWalk μ η σ) (dblPos X) 1 j := by
  have h := map_walkRead (c0Hom : Jet2 ℂ →+* ℂ) inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (stapledWalk μ η σ) (dblPos X) 1 j
  have e1 : (fun ν (y : Fin (2 * M)) ↦ c0Hom (adjFac c true E2 E3 E4 ν y))
      = fac0 E2 E3 E4 := by
    funext ν y
    exact adjFac_c0 c true E2 E3 E4 ν y
  have e2 : (fun ν (y : Fin (2 * M)) ↦ c0Hom (adjFac c false (starRingEnd ℂ E2)
      (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν y))
      = fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) := by
    funext ν y
    exact adjFac_c0 c false _ _ _ ν y
  rw [e1, e2, map_one] at h
  exact h

/-- `PW5` (`outRead_c0`). The reading of a transport to a corner at zero amplitude. -/
theorem outRead_c0 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (x₀ : Fin (2 * M)) (ζ : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (j : Idx (2 * M)) :
    (outRead M c E2 E3 E4 x₀ ζ σ j).c0
      = walkRead inx ipv (fac0 E2 E3 E4)
          (fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
          (outList ζ σ) x₀ 1 j := by
  have h := map_walkRead (c0Hom : Jet2 ℂ →+* ℂ) inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (outList ζ σ) x₀ 1 j
  have e1 : (fun ν (y : Fin (2 * M)) ↦ c0Hom (adjFac c true E2 E3 E4 ν y))
      = fac0 E2 E3 E4 := by
    funext ν y
    exact adjFac_c0 c true E2 E3 E4 ν y
  have e2 : (fun ν (y : Fin (2 * M)) ↦ c0Hom (adjFac c false (starRingEnd ℂ E2)
      (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν y))
      = fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) := by
    funext ν y
    exact adjFac_c0 c false _ _ _ ν y
  rw [e1, e2, map_one] at h
  exact h

/-- `PW5` (`chainSum`). The reading of a walk of the chain at zero amplitude on a function of
the fine index. -/
noncomputable def chainSum {N : ℕ} (E2 E3 E4 : ℂ) (l : List (Fin 4 × Bool)) (x : Fin N)
    (g : Fin 4 × Fin N → ℂ) : ℂ :=
  ∑ j : Fin 4 × Fin N, walkRead inx ipv (fac0 E2 E3 E4)
    (fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4)) l x 1 j * g j

/-- `PW5` (`sum_centredP_c0`). THE ROW OF THE CENTRED MAP AT ZERO AMPLITUDE on a function of
the fine index: the mean of the readings of the 192 stapled walks, minus the mean of the
readings of the 384 out-walks of the cell, plus the transport of the plane wave times the
mean of the readings of the 384 out-walks of the cell at the end of the coarse link. -/
theorem sum_centredP_c0 (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M) (k : Fin 8)
    (g : Fin 4 × Fin (2 * M) → ℂ) :
    ∑ j : Fin 4 × Fin (2 * M), (centredP M c n2 n3 n4 i (j, k)).c0 * g j
      = (1 / 192 : ℂ) * ∑ η ∈ wires i.1, ∑ σ : Equiv.Perm (Fin 4),
          chainSum (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
            (phE M (aliasTriple M n2 n3 n4 k).2.2) (stapledWalk i.1 η σ) (dblPos i.2) g
        - (1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
          chainSum (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
            (phE M (aliasTriple M n2 n3 n4 k).2.2) (outList ζ σ) (dblPos i.2) g
        + (planeEnd M (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2).c0
          * ((1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
            chainSum (phE M (aliasTriple M n2 n3 n4 k).1)
              (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
              (outList ζ σ) (endPos i.1 i.2) g) := by
  have hS : ∀ j : Fin 4 × Fin (2 * M), (stapledP M c n2 n3 n4 i (j, k)).c0
      = (1 / 192 : ℂ) * ∑ η ∈ wires i.1, ∑ σ : Equiv.Perm (Fin 4),
          walkRead inx ipv (fac0 (phE M (aliasTriple M n2 n3 n4 k).1)
              (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2))
            (fac0 (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).1))
              (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).2.1))
              (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).2.2)))
            (stapledWalk i.1 η σ) (dblPos i.2) 1 j := by
    intro j
    unfold stapledP avg
    simp only [Matrix.of_apply, Jet2.mul_c0, constHom_c0, Jet2.sum_c0, pathWeight_c0, one_mul,
      pathRead_c0]
  have hR : ∀ (x₀ : Fin (2 * M)) (j : Fin 4 × Fin (2 * M)),
      (cenRow M c (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
        (phE M (aliasTriple M n2 n3 n4 k).2.2) x₀ j).c0
      = (1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
          walkRead inx ipv (fac0 (phE M (aliasTriple M n2 n3 n4 k).1)
              (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2))
            (fac0 (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).1))
              (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).2.1))
              (starRingEnd ℂ (phE M (aliasTriple M n2 n3 n4 k).2.2)))
            (outList ζ σ) x₀ 1 j := by
    intro x₀ j
    unfold cenRow avgC
    simp only [Jet2.mul_c0, constHom_c0, Jet2.sum_c0, cenWeight_c0, one_mul, outRead_c0]
  have hP : ∀ j : Fin 4 × Fin (2 * M), (centredP M c n2 n3 n4 i (j, k)).c0
      = (stapledP M c n2 n3 n4 i (j, k)).c0
        - (cenRow M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            (dblPos i.2) j).c0
        + (planeEnd M (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2).c0
          * (cenRow M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            (endPos i.1 i.2) j).c0 := by
    intro j
    unfold centredP
    simp only [Matrix.of_apply, Jet2.add_c0, Jet2.sub_c0, Jet2.mul_c0, cenTurn_c0,
      centredStep_c0, one_mul]
  unfold chainSum
  simp only [hP, hS, hR, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun η _ ↦ Finset.sum_comm
    · congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_comm
  · congr 2
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_comm

end ZeroAmplitude

/-! ## PW6. Counts on the box and the eight aliases -/

section Count

open Aperanton Aperanton.LatticeGaugeModel4D

/-- `PW6` (`sum_zmod_val`). A sum over `ZMod n` of a function of the value is the sum over
the range. -/
theorem sum_zmod_val {n : ℕ} [NeZero n] (g : ℕ → ℝ) :
    ∑ a : ZMod n, g a.val = ∑ i ∈ Finset.range n, g i := by
  refine Finset.sum_nbij' (fun a ↦ a.val) (fun i ↦ (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro i _
    exact Finset.mem_univ _
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro a _
    rfl

variable {m : ℕ} [NeZero m]

/-- `PW6` (`sum_zmod_mod`). On `ZMod (2m)` a function of the value modulo `m` is summed twice
over `Fin m`. -/
theorem sum_zmod_mod (g : Fin m → ℝ) :
    ∑ a : ZMod (2 * m), g ⟨a.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ = 2 * ∑ x : Fin m, g x := by
  have hm := NeZero.pos m
  have h1 := sum_zmod_val (n := 2 * m) (fun i ↦ g ⟨i % m, Nat.mod_lt _ hm⟩)
  have h2 : ∑ i ∈ Finset.range (2 * m), g ⟨i % m, Nat.mod_lt _ hm⟩
      = 2 * ∑ i ∈ Finset.range m, g ⟨i % m, Nat.mod_lt _ hm⟩ := by
    rw [two_mul m, Finset.sum_range_add]
    have e : ∀ i, g ⟨(m + i) % m, Nat.mod_lt _ hm⟩ = g ⟨i % m, Nat.mod_lt _ hm⟩ := by
      intro i
      congr 1
      exact Fin.ext (Nat.add_mod_left m i)
    simp only [e]
    ring
  have h3 : ∑ i ∈ Finset.range m, g ⟨i % m, Nat.mod_lt _ hm⟩ = ∑ x : Fin m, g x := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g ⟨i % m, Nat.mod_lt _ hm⟩) m]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
  rw [← h3, ← h2]
  exact h1

/-- `PW6` (`headTail`). A function on `Fin 4` as its value at `0` and its three other
values. -/
def headTail (A : Type*) : (Fin 4 → A) ≃ A × (Fin 3 → A) where
  toFun z := (z 0, fun i ↦ z i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv z := by
    exact Fin.cons_self_tail z
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change (Fin.cons p.1 p.2 : Fin 4 → A) 0 = p.1
      exact Fin.cons_zero _ _
    · funext i
      change (Fin.cons p.1 p.2 : Fin 4 → A) i.succ = p.2 i
      exact Fin.cons_succ _ _ i

/-- `PW6` (`sum_chainPos`). THE COUNT OF THE BOX OVER THE CHAIN: on the periodic box of the
side `2m` a function of the site of the chain under a site of the box is summed `2 (2m)³`
times over the chain. -/
theorem sum_chainPos (g : Fin m → ℝ) :
    ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * m), g (chainPos z)
      = 2 * (2 * (m : ℝ)) ^ 3 * ∑ x : Fin m, g x := by
  have h1 : ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * m), g (chainPos z)
      = ∑ p : ZMod (2 * m) × (Fin 3 → ZMod (2 * m)),
          g ⟨p.1.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
    Fintype.sum_equiv (headTail (ZMod (2 * m))) _ _ (fun _ ↦ rfl)
  have h2 : ∑ p : ZMod (2 * m) × (Fin 3 → ZMod (2 * m)),
        g ⟨p.1.val % m, Nat.mod_lt _ (NeZero.pos m)⟩
      = ∑ a : ZMod (2 * m), ∑ _t : Fin 3 → ZMod (2 * m),
          g ⟨a.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
    Fintype.sum_prod_type' (fun (a : ZMod (2 * m)) (_ : Fin 3 → ZMod (2 * m)) ↦
      g ⟨a.val % m, Nat.mod_lt _ (NeZero.pos m)⟩)
  have hc : (Fintype.card (Fin 3 → ZMod (2 * m)) : ℝ) = (2 * (m : ℝ)) ^ 3 := by
    simp [ZMod.card]
  rw [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_zmod_mod, hc]
  ring

end Count

section Hadamard

/-- `PW6` (`sum_sq_orth`). A real matrix with orthogonal columns of the squared length `C`
multiplies the sum of the squares by `C`. -/
theorem sum_sq_orth {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (h : ι → κ → ℝ)
    (C : ℝ) (ho : ∀ k k', ∑ ε, h ε k * h ε k' = if k = k' then C else 0) (x : κ → ℝ) :
    ∑ ε, (∑ k, h ε k * x k) ^ 2 = C * ∑ k, x k ^ 2 := by
  have e1 : ∀ ε, (∑ k, h ε k * x k) ^ 2 = ∑ k, ∑ k', h ε k * h ε k' * (x k * x k') := by
    intro ε
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    ring
  have e2 : ∀ k, ∑ ε, ∑ k', h ε k * h ε k' * (x k * x k') = C * x k ^ 2 := by
    intro k
    rw [Finset.sum_comm]
    have e3 : ∀ k', ∑ ε, h ε k * h ε k' * (x k * x k')
        = (if k = k' then C else 0) * (x k * x k') := by
      intro k'
      rw [← Finset.sum_mul, ho]
    simp only [e3, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [e2]
  rw [Finset.mul_sum]

/-- `PW6` (`sum_normSq_orth`). The same for complex vectors and squared moduli. -/
theorem sum_normSq_orth {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (h : ι → κ → ℝ)
    (C : ℝ) (ho : ∀ k k', ∑ ε, h ε k * h ε k' = if k = k' then C else 0) (c : κ → ℂ) :
    ∑ ε, Complex.normSq (∑ k, (h ε k : ℂ) * c k) = C * ∑ k, Complex.normSq (c k) := by
  have hr := sum_sq_orth h C ho (fun k ↦ (c k).re)
  have hi := sum_sq_orth h C ho (fun k ↦ (c k).im)
  have e : ∀ ε, Complex.normSq (∑ k, (h ε k : ℂ) * c k)
      = (∑ k, h ε k * (c k).re) ^ 2 + (∑ k, h ε k * (c k).im) ^ 2 := by
    intro ε
    rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  simp only [e, Finset.sum_add_distrib]
  rw [hr, hi, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.normSq_apply]
  ring

/-- `PW6` (`hadE`). The exponent of the sign of the alias `k` under the pattern `ε` of unit
shifts of the three transverse coordinates. -/
def hadE (ε k : Fin 8) : ℕ :=
  k.val % 2 * (ε.val % 2) + k.val / 2 % 2 * (ε.val / 2 % 2) + k.val / 4 * (ε.val / 4)

/-- `PW6` (`had_orth`). The eight sign vectors are orthogonal, of the squared length 8. -/
theorem had_orth : ∀ k k' : Fin 8,
    ∑ ε : Fin 8, (-1 : ℤ) ^ hadE ε k * (-1 : ℤ) ^ hadE ε k' = if k = k' then 8 else 0 := by
  decide

theorem had_orth_real (k k' : Fin 8) :
    ∑ ε : Fin 8, (-1 : ℝ) ^ hadE ε k * (-1 : ℝ) ^ hadE ε k' = if k = k' then 8 else 0 := by
  have h := had_orth k k'
  have h' : ((∑ ε : Fin 8, (-1 : ℤ) ^ hadE ε k * (-1 : ℤ) ^ hadE ε k' : ℤ) : ℝ)
      = ((if k = k' then 8 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  exact h'

end Hadamard

section Shifts

open Aperanton Aperanton.LatticeGaugeModel4D

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem shift_bij (ν : Fin 4) :
    Function.Bijective (fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z ν) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ prevSite z ν, fun z ↦ prevSite_shift z ν, fun z ↦ shift_prevSite z ν⟩

/-- `PW6` (`chainPos_iter`). Steps along a transverse direction keep the site of the chain. -/
theorem chainPos_iter (ν : Fin 4) (hν : ν ≠ 0) (b : ℕ) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    chainPos ((fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z ν)^[b] z)
      = chainPos z := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', chainPos_shift, ih]
    simp [inx, hν]

/-- `PW6` (`planePhase_iter`). Steps along a transverse direction multiply the plane wave by
the powers of its phase. -/
theorem planePhase_iter {E2 E3 E4 : ℂ} (h2 : E2 ^ (2 * m) = 1) (h3 : E3 ^ (2 * m) = 1)
    (h4 : E4 ^ (2 * m) = 1) (ν : Fin 4) (hν : ν ≠ 0) (b : ℕ)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    planePhase E2 E3 E4 ((fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z ν)^[b] z)
      = planePhase E2 E3 E4 z * cst0 E2 E3 E4 ν ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hf : fac0 E2 E3 E4 ν (chainPos z) = cst0 E2 E3 E4 ν := by
      simp [fac0, sgn0, hν]
    rw [Function.iterate_succ_apply', planePhase_shift h2 h3 h4, ih, chainPos_iter ν hν b z,
      pow_succ, hf, mul_assoc]

/-- `PW6` (`bitShift`). The shift of the three transverse coordinates by the bits of `ε`. -/
def bitShift (ε : Fin 8) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) : Site4D (fun _ : Fin 4 ↦ 2 * m) :=
  (fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z 3)^[ε.val / 4]
    ((fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z 2)^[ε.val / 2 % 2]
      ((fun z : Site4D (fun _ : Fin 4 ↦ 2 * m) ↦ shiftSite4D z 1)^[ε.val % 2] z))

omit [NeZero m] in
theorem bitShift_bij (ε : Fin 8) : Function.Bijective (bitShift (m := m) ε) := by
  unfold bitShift
  exact ((shift_bij 3).iterate _).comp (((shift_bij 2).iterate _).comp ((shift_bij 1).iterate _))

theorem chainPos_bitShift (ε : Fin 8) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    chainPos (bitShift ε z) = chainPos z := by
  unfold bitShift
  rw [chainPos_iter 3 (by decide), chainPos_iter 2 (by decide), chainPos_iter 1 (by decide)]

/-- `PW6` (`planePhase_bitShift`). The plane wave under the shift by the bits of `ε`. -/
theorem planePhase_bitShift {E2 E3 E4 : ℂ} (h2 : E2 ^ (2 * m) = 1) (h3 : E3 ^ (2 * m) = 1)
    (h4 : E4 ^ (2 * m) = 1) (ε : Fin 8) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    planePhase E2 E3 E4 (bitShift ε z)
      = planePhase E2 E3 E4 z
        * (E2 ^ (ε.val % 2) * E3 ^ (ε.val / 2 % 2) * E4 ^ (ε.val / 4)) := by
  have e1 : cst0 E2 E3 E4 1 = E2 := by simp [cst0]
  have e2 : cst0 E2 E3 E4 2 = E3 := by simp [cst0]
  have e3 : cst0 E2 E3 E4 3 = E4 := by simp [cst0]
  unfold bitShift
  rw [planePhase_iter h2 h3 h4 3 (by decide), planePhase_iter h2 h3 h4 2 (by decide),
    planePhase_iter h2 h3 h4 1 (by decide), e1, e2, e3]
  ring

omit [NeZero m] in
theorem normSq_planePhase {E2 E3 E4 : ℂ} (h2 : Complex.normSq E2 = 1)
    (h3 : Complex.normSq E3 = 1) (h4 : Complex.normSq E4 = 1)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) : Complex.normSq (planePhase E2 E3 E4 z) = 1 := by
  have hs : Complex.normSq (halfSign z) = 1 := by
    unfold halfSign
    split_ifs <;> simp
  unfold planePhase
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hs, h2, h3, h4]
  simp

end Shifts

section Alias

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple)

/-- `PW6` (`phE_alias`). The phase of an alias is the phase times a sign. -/
theorem phE_alias (M : ℕ) (hM : 0 < M) (n b : ℕ) : phE M (n + M * b) = phE M n * (-1) ^ b := by
  have L := complexPhases_law (2 * M) (by omega)
  unfold phE
  rw [show 2 * (n + M * b) + 1 = (2 * n + 1) + (2 * M) * b by ring, L.e_add, L.e_mul, L.e_N]

/-- `PW6` (`phE_pow`). The phases are roots of unity of the order `4M`. -/
theorem phE_pow (M : ℕ) (hM : 0 < M) (n : ℕ) : phE M n ^ (2 * (2 * M)) = 1 := by
  have L := complexPhases_law (2 * M) (by omega)
  unfold phE
  rw [← L.e_mul, show (2 * n + 1) * (2 * (2 * M)) = 2 * (2 * n + 1) * (2 * M) by ring]
  exact L.e_two_mul_N _

theorem normSq_of_conj_mul {E : ℂ} (h : starRingEnd ℂ E * E = 1) : Complex.normSq E = 1 := by
  have h1 := Complex.normSq_eq_conj_mul_self (z := E)
  rw [h] at h1
  exact_mod_cast h1

theorem normSq_aliasUnit (M : ℕ) (hM : 0 < M) (n2 n3 n4 b2 b3 b4 : ℕ) :
    Complex.normSq (phE M n2 ^ b2 * phE M n3 ^ b3 * phE M n4 ^ b4) = 1 := by
  rw [map_mul, map_mul, map_pow, map_pow, map_pow,
    normSq_of_conj_mul (conj_phE_mul M hM n2), normSq_of_conj_mul (conj_phE_mul M hM n3),
    normSq_of_conj_mul (conj_phE_mul M hM n4)]
  simp

/-- `PW6` (`aliasWave`). The plane wave of the alias `k` on the periodic box of the side
`4M`. -/
noncomputable def aliasWave (M n2 n3 n4 : ℕ) (k : Fin 8)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) : ℂ :=
  planePhase (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
    (phE M (aliasTriple M n2 n3 n4 k).2.2) z

/-- `PW6` (`aliasWave_bitShift`). Under the shift by the bits of `ε` the wave of the alias `k`
takes a common phase and the sign `(-1)^(hadE ε k)`. -/
theorem aliasWave_bitShift (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (k ε : Fin 8)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    aliasWave M n2 n3 n4 k (bitShift ε z)
      = aliasWave M n2 n3 n4 k z
        * (phE M n2 ^ (ε.val % 2) * phE M n3 ^ (ε.val / 2 % 2) * phE M n4 ^ (ε.val / 4)
          * (-1) ^ hadE ε k) := by
  have hM := NeZero.pos M
  unfold aliasWave
  rw [planePhase_bitShift (phE_pow M hM _) (phE_pow M hM _) (phE_pow M hM _) ε z]
  congr 1
  simp only [aliasTriple, phE_alias M hM, mul_pow, ← pow_mul, hadE, pow_add]
  ring

theorem normSq_aliasWave (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (k : Fin 8)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    Complex.normSq (aliasWave M n2 n3 n4 k z) = 1 :=
  normSq_planePhase (normSq_of_conj_mul (conj_phE_mul M (NeZero.pos M) _))
    (normSq_of_conj_mul (conj_phE_mul M (NeZero.pos M) _))
    (normSq_of_conj_mul (conj_phE_mul M (NeZero.pos M) _)) z

/-- `PW6` (`aliasComb`). The sum of the eight alias waves against a function of the alias and
of the site of the chain. -/
noncomputable def aliasComb (M n2 n3 n4 : ℕ) [NeZero M] (a : Fin 8 → Fin (2 * M) → ℂ)
    (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) : ℂ :=
  ∑ k : Fin 8, aliasWave M n2 n3 n4 k z * a k (chainPos z)

theorem aliasComb_bitShift (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (a : Fin 8 → Fin (2 * M) → ℂ)
    (ε : Fin 8) (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    aliasComb M n2 n3 n4 a (bitShift ε z)
      = (phE M n2 ^ (ε.val % 2) * phE M n3 ^ (ε.val / 2 % 2) * phE M n4 ^ (ε.val / 4))
        * ∑ k : Fin 8, (((-1 : ℝ) ^ hadE ε k : ℝ) : ℂ)
            * (aliasWave M n2 n3 n4 k z * a k (chainPos z)) := by
  unfold aliasComb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [aliasWave_bitShift, chainPos_bitShift]
  push_cast
  ring

/-- `PW6` (`sum_eps_normSq_aliasComb`). At every site the squared moduli over the eight shifts
add up to eight times the squared moduli of the eight alias components. -/
theorem sum_eps_normSq_aliasComb (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ)
    (a : Fin 8 → Fin (2 * M) → ℂ) (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    ∑ ε : Fin 8, Complex.normSq (aliasComb M n2 n3 n4 a (bitShift ε z))
      = 8 * ∑ k : Fin 8, Complex.normSq (a k (chainPos z)) := by
  have hM := NeZero.pos M
  have e : ∀ ε : Fin 8, Complex.normSq (aliasComb M n2 n3 n4 a (bitShift ε z))
      = Complex.normSq (∑ k : Fin 8, (((-1 : ℝ) ^ hadE ε k : ℝ) : ℂ)
          * (aliasWave M n2 n3 n4 k z * a k (chainPos z))) := by
    intro ε
    rw [aliasComb_bitShift, map_mul, normSq_aliasUnit M hM, one_mul]
  simp only [e]
  rw [sum_normSq_orth (fun ε k ↦ (-1 : ℝ) ^ hadE ε k) 8 had_orth_real
    (fun k ↦ aliasWave M n2 n3 n4 k z * a k (chainPos z))]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, normSq_aliasWave, one_mul]

/-- `PW6` (`sum_normSq_aliasComb`). THE EIGHT ALIASES ARE ORTHOGONAL ON THE BOX: the sum over
the box of the squared modulus of the sum of the eight alias waves is the sum of the squared
moduli of the eight components. -/
theorem sum_normSq_aliasComb (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (a : Fin 8 → Fin (2 * M) → ℂ) :
    ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)), Complex.normSq (aliasComb M n2 n3 n4 a z)
      = ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          ∑ k : Fin 8, Complex.normSq (a k (chainPos z)) := by
  have hb : ∀ ε : Fin 8,
      ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          Complex.normSq (aliasComb M n2 n3 n4 a (bitShift ε z))
        = ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
            Complex.normSq (aliasComb M n2 n3 n4 a z) :=
    fun ε ↦ Fintype.sum_bijective (bitShift ε) (bitShift_bij ε) _ _ (fun _ ↦ rfl)
  have s1 : ∑ ε : Fin 8, ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
        Complex.normSq (aliasComb M n2 n3 n4 a (bitShift ε z))
      = 8 * ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          Complex.normSq (aliasComb M n2 n3 n4 a z) := by
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  have s2 : ∑ ε : Fin 8, ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
        Complex.normSq (aliasComb M n2 n3 n4 a (bitShift ε z))
      = 8 * ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          ∑ k : Fin 8, Complex.normSq (a k (chainPos z)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ sum_eps_normSq_aliasComb M n2 n3 n4 a z
  linarith

/-- `PW6` (`planeField`). THE PLANE FIELD OF A VECTOR OF THE FINE INSTRUMENT on the links of
the periodic box of the side `4M`: at the link `(z, ν)` the sum over the eight aliases of the
alias wave at `z` times the component of the vector at the direction `ν`, the site of the
chain under `z` and the alias. -/
noncomputable def planeField (M n2 n3 n4 : ℕ) [NeZero M]
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) (e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M))) : ℂ :=
  ∑ k : Fin 8, aliasWave M n2 n3 n4 k e.1 * w ((e.2, chainPos e.1), k)

/-- `PW6` (`sum_normSq_planeField`). The squared length of the plane field is `2 (4M)³` times
the squared length of the vector of the instrument. -/
theorem sum_normSq_planeField (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M)), Complex.normSq (planeField M n2 n3 n4 w e)
      = 2 * (2 * (2 * (M : ℝ))) ^ 3
        * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk) := by
  have h1 : ∑ e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
        Complex.normSq (planeField M n2 n3 n4 w e)
      = ∑ ν : Fin 4, ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          Complex.normSq (aliasComb M n2 n3 n4 (fun k x ↦ w ((ν, x), k)) z) :=
    (Fintype.sum_prod_type _).trans Finset.sum_comm
  have h3 : ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk)
      = ∑ x : Fin (2 * M), ∑ ν : Fin 4, ∑ k : Fin 8, Complex.normSq (w ((ν, x), k)) :=
    ((Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)).trans Finset.sum_comm
  have hc : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by norm_num
  calc ∑ e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M)), Complex.normSq (planeField M n2 n3 n4 w e)
      = ∑ ν : Fin 4, ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          Complex.normSq (aliasComb M n2 n3 n4 (fun k x ↦ w ((ν, x), k)) z) := h1
    _ = ∑ ν : Fin 4, ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          ∑ k : Fin 8, Complex.normSq (w ((ν, chainPos z), k)) :=
        Finset.sum_congr rfl fun ν _ ↦
          sum_normSq_aliasComb M n2 n3 n4 (fun k x ↦ w ((ν, x), k))
    _ = ∑ z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)), ∑ ν : Fin 4,
          ∑ k : Fin 8, Complex.normSq (w ((ν, chainPos z), k)) := Finset.sum_comm
    _ = 2 * (2 * ((2 * M : ℕ) : ℝ)) ^ 3
          * ∑ x : Fin (2 * M), ∑ ν : Fin 4, ∑ k : Fin 8, Complex.normSq (w ((ν, x), k)) :=
        sum_chainPos (m := 2 * M)
          (fun x ↦ ∑ ν : Fin 4, ∑ k : Fin 8, Complex.normSq (w ((ν, x), k)))
    _ = 2 * (2 * (2 * (M : ℝ))) ^ 3
          * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk) := by
        rw [h3, hc]

end Alias

/-! ## PW7. The centred reading of the plane field and the contraction on the instrument -/

section Coarse

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.CovariantSoftBlockStep4D (dblSite4D)
open Aperanton.CovariantStapledBlockGauge4D (faceOffsets4D)
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

theorem sum3_comm {A B C : Type*} (s : Finset A) (t : Finset B) (u : Finset C)
    (f : A → B → C → ℂ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- `PW7` (`dbl_shift`). The doubled site of the next coarse site is two steps from the
doubled site. -/
theorem dbl_shift {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (y : Site4D N) (μ : Fin 4) :
    dblSite4D (Nf := fun μ ↦ 2 * N μ) (shiftSite4D y μ)
      = shiftSite4D (shiftSite4D (dblSite4D y) μ) μ := by
  funext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [shiftSite4D, Function.update_self, dblSite4D]
    rw [dblCoord_succ]
    ring
  · simp only [shiftSite4D, Function.update_of_ne h, dblSite4D]

theorem boxWalk_sum {K : Fin 4 → ℕ} [∀ μ, NeZero (K μ)] {κ : Type*} [Fintype κ]
    (f : κ → Link4D K → ℂ) (l : List (Fin 4 × Bool)) (z : Site4D K) :
    boxWalk (fun e ↦ ∑ k, f k e) l z = ∑ k, boxWalk (f k) l z := by
  unfold boxWalk
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- `PW7` (`boxWalk_plane_chainSum`). The sum of a plane field along a walk of the box is the
plane wave at the start times the reading of the walk on the chain at zero amplitude. -/
theorem boxWalk_plane_chainSum {m : ℕ} [NeZero m] {E2 E3 E4 : ℂ} (h2 : E2 ^ (2 * m) = 1)
    (h3 : E3 ^ (2 * m) = 1) (h4 : E4 ^ (2 * m) = 1) (c2 : starRingEnd ℂ E2 * E2 = 1)
    (c3 : starRingEnd ℂ E3 * E3 = 1) (c4 : starRingEnd ℂ E4 * E4 = 1)
    (g : Fin 4 × Fin m → ℂ) (l : List (Fin 4 × Bool)) (z : Site4D (fun _ : Fin 4 ↦ 2 * m)) :
    boxWalk (fun e ↦ planePhase E2 E3 E4 e.1 * g (e.2, chainPos e.1)) l z
      = planePhase E2 E3 E4 z * chainSum E2 E3 E4 l (chainPos z) g := by
  rw [boxWalk_plane h2 h3 h4 c2 c3 c4 g l z, one_mul]
  have h := sum_walkRead_scale inx ipv (fac0 E2 E3 E4)
    (fac0 (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4)) g l (chainPos z)
    (planePhase E2 E3 E4 z) 1
  rw [mul_one] at h
  exact h

/-- `PW7` (`val_dbl`). The value of a doubled coordinate. -/
theorem val_dbl (M : ℕ) [NeZero M] (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) (ρ : Fin 4) :
    ((dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y) ρ).val = 2 * (y ρ).val := by
  have h : (y ρ).val < 2 * M := ZMod.val_lt (y ρ)
  have h2 : 2 * (y ρ).val < 2 * (2 * M) := by omega
  simp only [dblSite4D]
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt h2

/-- `PW7` (`chainPos_dbl`). The site of the fine chain under a doubled site is the doubled
site of the coarse chain. -/
theorem chainPos_dbl (M : ℕ) [NeZero M] (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) :
    chainPos (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y) = dblPos (chainPos y) := by
  apply Fin.ext
  simp only [chainPos, dblPos, val_dbl]
  exact Nat.mul_mod_mul_left 2 _ _

/-- `PW7` (`chainPos_dbl_shift`). Under the doubled site of the next coarse site along `μ`
lies the end of the coarse link of the chain. -/
theorem chainPos_dbl_shift (M : ℕ) [NeZero M] (y : Site4D (fun _ : Fin 4 ↦ 2 * M))
    (μ : Fin 4) :
    chainPos (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) (shiftSite4D y μ))
      = endPos μ (chainPos y) := by
  rw [dbl_shift, chainPos_shift, chainPos_shift, chainPos_dbl]
  unfold endPos inx
  split_ifs <;> rfl

/-- `PW7` (`planeEnd_c0`). The transport of a plane wave along a coarse link at zero amplitude
is the product of the factors of its two fine steps. -/
theorem planeEnd_c0 (M : ℕ) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    (planeEnd M E2 E3 E4 μ X).c0
      = fac0 E2 E3 E4 μ (dblPos X) * fac0 E2 E3 E4 μ (inx μ (dblPos X)) := by
  have hb : ∀ x : Fin (2 * M), (bd x).c0 = if x.val + 1 = 2 * M then (-1 : ℂ) else 1 := by
    intro x
    unfold bd bdSign
    split_ifs <;> simp
  have hc : (cstFac E2 E3 E4 μ).c0 = cst0 E2 E3 E4 μ := by
    unfold cstFac cst0
    split_ifs <;> simp
  unfold planeEnd fac0
  rw [Jet2.mul_c0, Jet2.mul_c0, hc]
  by_cases h : μ = 0
  · subst h
    simp only [↓reduceIte, Jet2.mul_c0, hb, inx, sgn0]
    ring
  · simp only [h, ↓reduceIte, Jet2.one_c0, sgn0]
    ring

/-- `PW7` (`aliasSum`). The reading of a walk of the chain at zero amplitude at the alias `k`
on the alias component of a vector of the fine instrument. -/
noncomputable def aliasSum (M n2 n3 n4 : ℕ) (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ)
    (k : Fin 8) (l : List (Fin 4 × Bool)) (x : Fin (2 * M)) : ℂ :=
  chainSum (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
    (phE M (aliasTriple M n2 n3 n4 k).2.2) l x (fun j ↦ w (j, k))

/-- `PW7` (`aliasEnd`). The transport of the wave of the alias `k` along a coarse link at zero
amplitude. -/
noncomputable def aliasEnd (M n2 n3 n4 : ℕ) (k : Fin 8) (μ : Fin 4) (X : Fin M) : ℂ :=
  (planeEnd M (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
    (phE M (aliasTriple M n2 n3 n4 k).2.2) μ X).c0

/-- `PW7` (`sum_centredP_c0_alias`). The row of the centred map at zero amplitude at the alias
`k` on a vector of the fine instrument. -/
theorem sum_centredP_c0_alias (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (μ : Fin 4) (X : Fin M)
    (k : Fin 8) (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ j : Fin 4 × Fin (2 * M), (centredP M c n2 n3 n4 (μ, X) (j, k)).c0 * w (j, k)
      = (1 / 192 : ℂ) * ∑ η ∈ wires μ, ∑ σ : Equiv.Perm (Fin 4),
          aliasSum M n2 n3 n4 w k (stapledWalk μ η σ) (dblPos X)
        - (1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
            aliasSum M n2 n3 n4 w k (outList ζ σ) (dblPos X)
        + aliasEnd M n2 n3 n4 k μ X * ((1 / 384 : ℂ) * ∑ ζ : Fin 4 → Bool,
            ∑ σ : Equiv.Perm (Fin 4), aliasSum M n2 n3 n4 w k (outList ζ σ) (endPos μ X)) :=
  sum_centredP_c0 M c n2 n3 n4 (μ, X) k (fun j ↦ w (j, k))

theorem neg_one_pow_even (b v : ℕ) : ((-1 : ℂ) ^ b) ^ (2 * v) = 1 := by
  rw [← pow_mul, mul_left_comm, pow_mul, neg_one_sq, one_pow]

/-- `PW7` (`aliasWave_dbl`). At the doubled sites the eight alias waves are one wave. -/
theorem aliasWave_dbl (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (k : Fin 8)
    (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) :
    aliasWave M n2 n3 n4 k (dblSite4D y)
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y) := by
  have hM := NeZero.pos M
  unfold aliasWave planePhase
  simp only [aliasTriple, phE_alias M hM, mul_pow, val_dbl, neg_one_pow_even, mul_one]

/-- `PW7` (`aliasWave_dbl_shift`). The alias wave at the doubled site of the next coarse site
is the wave at the doubled site times its transport along the coarse link. -/
theorem aliasWave_dbl_shift (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ) (k : Fin 8)
    (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) (μ : Fin 4) :
    aliasWave M n2 n3 n4 k (dblSite4D (shiftSite4D y μ))
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
        * aliasEnd M n2 n3 n4 k μ (chainPos y) := by
  have hM := NeZero.pos M
  rw [← aliasWave_dbl M n2 n3 n4 k y]
  unfold aliasEnd
  rw [planeEnd_c0]
  unfold aliasWave
  rw [dbl_shift, planePhase_shift (phE_pow M hM _) (phE_pow M hM _) (phE_pow M hM _),
    planePhase_shift (phE_pow M hM _) (phE_pow M hM _) (phE_pow M hM _), chainPos_shift,
    chainPos_dbl, mul_assoc]

/-- `PW7` (`boxWalk_planeField`). The sum of the plane field along a walk of the box. -/
theorem boxWalk_planeField (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) (l : List (Fin 4 × Bool))
    (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M))) :
    boxWalk (planeField M n2 n3 n4 w) l z
      = ∑ k : Fin 8, aliasWave M n2 n3 n4 k z * aliasSum M n2 n3 n4 w k l (chainPos z) := by
  have hM := NeZero.pos M
  have h := boxWalk_sum (fun (k : Fin 8) (e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M))) ↦
    aliasWave M n2 n3 n4 k e.1 * w ((e.2, chainPos e.1), k)) l z
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact boxWalk_plane_chainSum (phE_pow M hM _) (phE_pow M hM _) (phE_pow M hM _)
    (conj_phE_mul M hM _) (conj_phE_mul M hM _) (conj_phE_mul M hM _) (fun j ↦ w (j, k)) l z

/-- `PW7` (`boxRead_planeField`). THE CENTRED READING OF THE PLANE FIELD of a vector of the
fine instrument, at the coarse link `(y, μ)` of the periodic box, is the coarse plane wave at
`y` times the entry of the centred map of the instrument at zero amplitude applied to the
vector, at the direction `μ` and the site of the coarse chain under `y`. -/
theorem boxRead_planeField (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) (μ : Fin 4) :
    boxRead (N := fun _ : Fin 4 ↦ 2 * M) (planeField M n2 n3 n4 w) y μ
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
        * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
            (centredP M c n2 n3 n4 (μ, chainPos y) jk).c0 * w jk := by
  have hA : ∑ η ∈ faceOffsets4D μ, ∑ σ : Equiv.Perm (Fin 4),
        boxWalk (planeField M n2 n3 n4 w) (stapledWalk μ η σ)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
        * ∑ k : Fin 8, ∑ η ∈ wires μ, ∑ σ : Equiv.Perm (Fin 4),
            aliasSum M n2 n3 n4 w k (stapledWalk μ η σ) (dblPos (chainPos y)) := by
    simp only [boxWalk_planeField, chainPos_dbl, aliasWave_dbl, Finset.mul_sum]
    exact sum3_comm _ _ _ _
  have hB : ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
        boxWalk (planeField M n2 n3 n4 w) (outList ζ σ)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
        * ∑ k : Fin 8, ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
            aliasSum M n2 n3 n4 w k (outList ζ σ) (dblPos (chainPos y)) := by
    simp only [boxWalk_planeField, chainPos_dbl, aliasWave_dbl, Finset.mul_sum]
    exact sum3_comm _ _ _ _
  have hC : ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
        boxWalk (planeField M n2 n3 n4 w) (outList ζ σ)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) (shiftSite4D y μ))
      = planePhase (phE M n2) (phE M n3) (phE M n4)
          (dblSite4D (Nf := fun _ : Fin 4 ↦ 2 * (2 * M)) y)
        * ∑ k : Fin 8, aliasEnd M n2 n3 n4 k μ (chainPos y)
            * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
                aliasSum M n2 n3 n4 w k (outList ζ σ) (endPos μ (chainPos y)) := by
    simp only [boxWalk_planeField, chainPos_dbl_shift, aliasWave_dbl_shift, Finset.mul_sum]
    refine (sum3_comm _ _ _ _).trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ζ _ ↦
      Finset.sum_congr rfl fun σ _ ↦ ?_
    exact mul_assoc _ _ _
  have hR : ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
        (centredP M c n2 n3 n4 (μ, chainPos y) jk).c0 * w jk
      = (1 / 192 : ℂ) * ∑ k : Fin 8, ∑ η ∈ wires μ, ∑ σ : Equiv.Perm (Fin 4),
            aliasSum M n2 n3 n4 w k (stapledWalk μ η σ) (dblPos (chainPos y))
        - (1 / 384 : ℂ) * ∑ k : Fin 8, ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
            aliasSum M n2 n3 n4 w k (outList ζ σ) (dblPos (chainPos y))
        + (1 / 384 : ℂ) * ∑ k : Fin 8, aliasEnd M n2 n3 n4 k μ (chainPos y)
            * ∑ ζ : Fin 4 → Bool, ∑ σ : Equiv.Perm (Fin 4),
                aliasSum M n2 n3 n4 w k (outList ζ σ) (endPos μ (chainPos y)) := by
    rw [Fintype.sum_prod_type_right]
    simp only [sum_centredP_c0_alias]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  unfold boxRead
  rw [hA, hB, hC, hR]
  ring

/-- `PW7` (`sum_normSq_boxRead_planeField`). The squared length of the centred reading of the
plane field over the coarse links of the box is `2 (2M)³` times the squared length of the
centred map of the instrument at zero amplitude applied to the vector. -/
theorem sum_normSq_boxRead_planeField (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ y : Site4D (fun _ : Fin 4 ↦ 2 * M), ∑ μ : Fin 4,
        Complex.normSq (boxRead (N := fun _ : Fin 4 ↦ 2 * M) (planeField M n2 n3 n4 w) y μ)
      = 2 * (2 * (M : ℝ)) ^ 3 * ∑ i : Fin 4 × Fin M, Complex.normSq
          (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 i jk).c0 * w jk) := by
  have hM := NeZero.pos M
  have e : ∀ (y : Site4D (fun _ : Fin 4 ↦ 2 * M)) (μ : Fin 4),
      Complex.normSq (boxRead (N := fun _ : Fin 4 ↦ 2 * M) (planeField M n2 n3 n4 w) y μ)
        = Complex.normSq (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
            (centredP M c n2 n3 n4 (μ, chainPos y) jk).c0 * w jk) := by
    intro y μ
    rw [boxRead_planeField M c, map_mul, normSq_planePhase
      (normSq_of_conj_mul (conj_phE_mul M hM _)) (normSq_of_conj_mul (conj_phE_mul M hM _))
      (normSq_of_conj_mul (conj_phE_mul M hM _)), one_mul]
  simp only [e]
  rw [sum_chainPos (m := M) (fun X ↦ ∑ μ : Fin 4, Complex.normSq
    (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 (μ, X) jk).c0 * w jk))]
  congr 1
  exact ((Fintype.sum_prod_type (fun i : Fin 4 × Fin M ↦ Complex.normSq
    (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 i jk).c0 * w jk))).trans
    Finset.sum_comm).symm

/-- `PW7` (`sum_normSq_centredP_c0_le`). THE CONTRACTION OF THE CENTRED MAP OF THE INSTRUMENT AT
ZERO AMPLITUDE. For every side `M ≥ 1`, both families, every coarse momentum triple and every
vector `w` of the fine instrument at the eight joined triples, the squared length of the
centred map at zero amplitude applied to `w` is at most `8 · 17/36` of the squared length of
`w`: with the eight aliases normalised by `1/√8` the map is a contraction of the constant
`17/36`. -/
theorem sum_normSq_centredP_c0_le (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    ∑ i : Fin 4 × Fin M, Complex.normSq (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
        (centredP M c n2 n3 n4 i jk).c0 * w jk)
      ≤ 8 * (17 / 36) * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk) := by
  have hM := NeZero.pos M
  have h := sum_normSq_boxRead_le (N := fun _ : Fin 4 ↦ 2 * M) (planeField M n2 n3 n4 w)
  have hL := sum_normSq_boxRead_planeField M c n2 n3 n4 w
  have hF := sum_normSq_planeField M n2 n3 n4 w
  have h' : 2 * (2 * (M : ℝ)) ^ 3 * ∑ i : Fin 4 × Fin M, Complex.normSq
        (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 i jk).c0 * w jk)
      ≤ 17 / 36 * (2 * (2 * (2 * (M : ℝ))) ^ 3
          * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk)) := by
    rw [← hL, ← hF]
    exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < 2 * (2 * (M : ℝ)) ^ 3 := by
    have h3 := pow_pos (mul_pos (two_pos (α := ℝ)) hMr) 3
    linarith
  refine le_of_mul_le_mul_left ?_ hpos
  calc _ ≤ _ := h'
    _ = _ := by ring

end Coarse

/-! ## PW8. The floor of the centred rung on the instrument -/

section Floor

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D (aliasTriple)
open Aperanton.CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
open Aperanton.BalabanBlockPropagatorCoercivity4D
open Aperanton.CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D (centredReading
  flat_centred_floor)

/-- `PW8` (`gradW`). The covariant forward difference of a vector of the fine instrument along
the direction `α` at zero amplitude: the factor of the step of the chain times the component at
the next site, minus the component. -/
noncomputable def gradW (M n2 n3 n4 : ℕ) (α : Fin 4) (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ)
    (jk : (Fin 4 × Fin (2 * M)) × Fin 8) : ℂ :=
  fac0 (phE M (aliasTriple M n2 n3 n4 jk.2).1) (phE M (aliasTriple M n2 n3 n4 jk.2).2.1)
      (phE M (aliasTriple M n2 n3 n4 jk.2).2.2) α jk.1.2 * w ((jk.1.1, inx α jk.1.2), jk.2)
    - w jk

/-- `PW8` (`planeField_shift`). The forward difference of the plane field of a vector is the
plane field of the covariant forward difference of the vector. -/
theorem planeField_shift (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) (z : Site4D (fun _ : Fin 4 ↦ 2 * (2 * M)))
    (α ν : Fin 4) :
    planeField M n2 n3 n4 w (shiftSite4D z α, ν) - planeField M n2 n3 n4 w (z, ν)
      = planeField M n2 n3 n4 (gradW M n2 n3 n4 α w) (z, ν) := by
  have hM := NeZero.pos M
  unfold planeField
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold aliasWave gradW
  dsimp only
  rw [planePhase_shift (phE_pow M hM _) (phE_pow M hM _) (phE_pow M hM _), chainPos_shift]
  ring

/-- `PW8` (`flatFeynmanForm_planeField`). The flat form of root 1347 on the plane field of a
vector is `2 (4M)³` times the sum over the four directions of the squared lengths of the
covariant forward differences of the vector. -/
theorem flatFeynmanForm_planeField (M : ℕ) [NeZero M] (n2 n3 n4 : ℕ)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    flatFeynmanForm (N := fun _ : Fin 4 ↦ 2 * (2 * M)) (d := 1)
        (fun e ↦ Matrix.of fun _ _ ↦ planeField M n2 n3 n4 w e)
      = 2 * (2 * (2 * (M : ℝ))) ^ 3 * ∑ α : Fin 4,
          ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (gradW M n2 n3 n4 α w jk) := by
  have e1 : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, frobNormSqC A = Complex.normSq (A 0 0) := by
    intro A
    unfold frobNormSqC
    simp [Complex.normSq_apply, sq]
  have hs : ∀ (x : Torus4D (fun _ : Fin 4 ↦ 2 * (2 * M))) (α : Fin 4),
      stepTorus x α = shiftSite4D x α := fun _ _ ↦ rfl
  have h1 : ∑ μ : Fin 4, ∑ α : Fin 4, ∑ x : Torus4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
        Complex.normSq (planeField M n2 n3 n4 (gradW M n2 n3 n4 α w) (x, μ))
      = ∑ α : Fin 4, ∑ e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M)),
          Complex.normSq (planeField M n2 n3 n4 (gradW M n2 n3 n4 α w) e) := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
    exact (Fintype.sum_prod_type_right (fun e : Link4D (fun _ : Fin 4 ↦ 2 * (2 * M)) ↦
      Complex.normSq (planeField M n2 n3 n4 (gradW M n2 n3 n4 α w) e))).symm
  unfold flatFeynmanForm
  simp only [e1, Matrix.sub_apply, Matrix.of_apply, hs, planeField_shift]
  rw [h1]
  simp only [sum_normSq_planeField]
  rw [← Finset.mul_sum]

/-- `PW8` (`floor_centredP_c0`). THE FLOOR OF THE CENTRED RUNG ON THE INSTRUMENT, UNIFORM IN THE
SIDE. For every side `M ≥ 1`, both families, every coarse momentum triple, every sharpness
`a ≥ 0` and every vector `w` of the fine instrument at the eight joined triples: `min 1 (min a
(6/37))` times the squared length of `w` is at most the sum over the four directions of the
squared lengths of the covariant forward differences of `w`, plus `a` times the squared length
of the centred map at zero amplitude applied to `w`. The sharpness `a` of the instrument is
one eighth of the sharpness of the periodic box. -/
theorem floor_centredP_c0 (M : ℕ) [NeZero M] (c : Bool) (n2 n3 n4 : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (w : (Fin 4 × Fin (2 * M)) × Fin 8 → ℂ) :
    min 1 (min a (6 / 37)) * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk)
      ≤ ∑ α : Fin 4, ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
            Complex.normSq (gradW M n2 n3 n4 α w jk)
        + a * ∑ i : Fin 4 × Fin M, Complex.normSq (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8,
            (centredP M c n2 n3 n4 i jk).c0 * w jk) := by
  have hM := NeZero.pos M
  have e1 : ∀ A : Matrix (Fin 1) (Fin 1) ℂ, frobNormSqC A = Complex.normSq (A 0 0) := by
    intro A
    unfold frobNormSqC
    simp [Complex.normSq_apply, sq]
  have h := flat_centred_floor (N := fun _ : Fin 4 ↦ 2 * M) (d := 1) (a := 8 * a)
    (by positivity) (fun e ↦ Matrix.of fun _ _ ↦ planeField M n2 n3 n4 w e)
  have h8a : 8 * a / 8 = a := by ring
  rw [h8a] at h
  have hLL : linkL2NormSq (N := fun _ : Fin 4 ↦ 2 * (2 * M)) (d := 1)
        (fun e ↦ Matrix.of fun _ _ ↦ planeField M n2 n3 n4 w e)
      = 2 * (2 * (2 * (M : ℝ))) ^ 3
        * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk) := by
    unfold linkL2NormSq
    simp only [e1, Matrix.of_apply]
    exact sum_normSq_planeField M n2 n3 n4 w
  have hBR : ∑ y : Torus4D (fun _ : Fin 4 ↦ 2 * M), ∑ μ : Fin 4,
        frobNormSqC (centredReading (N := fun _ : Fin 4 ↦ 2 * M) (d := 1)
          (fun e ↦ Matrix.of fun _ _ ↦ planeField M n2 n3 n4 w e) y μ)
      = 2 * (2 * (M : ℝ)) ^ 3 * ∑ i : Fin 4 × Fin M, Complex.normSq
          (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 i jk).c0 * w jk) := by
    simp only [e1, centredReading_apply_boxRead, Matrix.of_apply]
    exact sum_normSq_boxRead_planeField M c n2 n3 n4 w
  have hFF := flatFeynmanForm_planeField M n2 n3 n4 w
  have h' : min 1 (min a (6 / 37)) * (2 * (2 * (2 * (M : ℝ))) ^ 3
        * ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (w jk))
      ≤ 2 * (2 * (2 * (M : ℝ))) ^ 3 * (∑ α : Fin 4,
            ∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, Complex.normSq (gradW M n2 n3 n4 α w jk))
        + 8 * a * (2 * (2 * (M : ℝ)) ^ 3 * ∑ i : Fin 4 × Fin M, Complex.normSq
            (∑ jk : (Fin 4 × Fin (2 * M)) × Fin 8, (centredP M c n2 n3 n4 i jk).c0 * w jk)) := by
    rw [← hLL, ← hFF, ← hBR]
    exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : (0 : ℝ) < 2 * (2 * (2 * (M : ℝ))) ^ 3 := by
    have h3 := pow_pos (mul_pos (two_pos (α := ℝ)) (mul_pos (two_pos (α := ℝ)) hMr)) 3
    linarith
  refine le_of_mul_le_mul_left ?_ hpos
  calc _ = _ := by ring
    _ ≤ _ := h'
    _ = _ := by ring

end Floor

end Aperanton.InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D
