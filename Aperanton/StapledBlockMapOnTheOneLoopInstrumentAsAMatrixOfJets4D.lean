/-
  Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
  The stapled block map on the one-loop instrument as a matrix of jets: the reading, in the
  letters of root 1247's instrument, of the linear part of the block map of the stapled block
  step (root 469's 192 paths of a coarse link) at the instrument's background, for the group
  SU(2) with its two-dimensional carrier; the identity by which this reading intertwines the
  gauge directions of the fine and of the coarse chain; its tie to root 1514's reading of the
  path block map; and the telescope of its block step.
-/
import Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

set_option linter.style.header false

/-!
# The stapled block map on the one-loop instrument as a matrix of jets

## What it binds
Root 1247's instrument: its ring of 2-jets `Jet2`, its index `Idx N = Fin 4 × Fin N`, its
complex phases `complexPhases N`, the doubled cosine `cos2` of the background, the boundary
sign `bdSign`, and `jexp D ph minus c`, the jet in `η = ε/8` of `ph · exp(∓ i ε c / 2)`. The
frame of its stencils `stU2`, `stU3`, `stU4`: the fluctuation of a link sits at the tail of
the link, and a step of the charged field along the direction 2 carries
`jexp D E2 true (cos2 D x)`. Root 469's stapled path of a coarse link: out of the doubled site
along an order `σ` of the four directions to a wire `η`, two links of the direction of the
coarse link, and back by the transport of the next doubled site (the shape of root 485's
`linStapledPath` and of root 1320's `stapledPathSteps`). Root 1514's `pathP`, `jetAdjoint`
and `aliasTriple`, and root 1513's telescope on the direct sum of a family of triples.

## The hypothesis field it supplies
Root 1262 names, among the statements the block step asks, the stapled map `P` with its jets
at the background. This module supplies that map for the group SU(2) with its
two-dimensional carrier: `stapledP`, a matrix of jets on the index sets of the instrument,
with the identity `stapledP_mul_grad` on the gauge directions and the tie `pathRead_wire0`
to root 1514. With it the field `hPd` of root 1513's `sum_logDetJet2_vecOp_eq_telescope` is
met for this map by root 1514's `map_c0_jetAdjoint`.

## The derivation of the reading
The stapled kernel of a coarse link depends on the fine field through the mean of the 192
path holonomies in the carrier (root 1320's `stapledMeanMat`). A mean of elements of SU(2)
in the two-dimensional carrier is a real multiple `r · g` of an element `g`; the kernel is
sharp at the coarse link `g`, with its sharpness multiplied by `r`. Write the fine field as
`exp(X) · B` with `B` the background, the frame of the instrument. To the first order in `X`
the holonomy of a path `p` is `(1 + h_p(X)) · H_p`: `h_p` reads every link of the path at its
tail with the transport of the fluctuation from the doubled site (`+` along a link, `-`
against it), and `H_p` is the background holonomy of the path, the diagonal matrix of a
phase `s_p` and its conjugate. The linear part of `g` is the traceless part of
`mean_p (h_p(X) H_p) · (mean_p H_p)⁻¹`. On the charged field it is the mean of the `h_p` with
the weights `s_p⁻¹ / mean_q s_q⁻¹`; on the neutral field, with the weights
`(s_p / mean_q s_q + s_p⁻¹ / mean_q s_q⁻¹) / 2`. The phase `s_p` is the product along the
path of the factors `exp(∓ i ε c / 4)` of its links of the direction 2, the square roots of
the instrument's factors: the jets `hlfFac`.

## What it defines and proves
* `SJ1` (`walkEnd`, `walkPos`, `walkRead`, `walkEnd_mul_fac`, `sum_walkRead_mul`). WALKS OF
  COVARIANT STEPS over any commutative ring and any set of sites. The transport of a walk
  under a product of two families of factors is the product of the two transports. THE
  READING OF A WALK ON A GRADIENT TELESCOPES: when walking back undoes walking forth, the
  reading on `lam x - fc ν x * lam (nx ν x)` is `w * lam x` minus the transported value at
  the end.
* `SJ2` (`nxt0`, `prv0`, `inx`, `ipv`, `bd`, `sgnFac`, `cstFac`, `hlfFac`, `adjFac`,
  `jexp_false_mul_true`, `adjFac_inv_mul`, `adjFac_one_charged`). THE STEPS OF THE
  INSTRUMENT. The factor `adjFac` of a covariant step of the fluctuation is the product of
  the boundary sign, the phase of the plane wave and, for the charged field, the square of
  the half factor; along the direction 1 of the index it is the instrument's
  `jexp D E2 true (cos2 D x)`, along the direction 0 its `bdSign`, along the directions 2
  and 3 the constants `E3`, `E4`. The step against a direction carries the inverse factor.
* `SJ3` (`outList`, `backList`, `stapledWalk`, `walkEnd_sgn_stapled`,
  `walkEnd_const_stapled`). THE STAPLED WALK. For a wire with `η μ = false` it ends two sites
  further along the direction 0 and at its start along the other directions, for every order
  `σ`; the phases of the plane wave of the transport out and of the transport back cancel.
* `SJ4` (`wires`, `avg`, `dblPos`, `endPos`, `phE`, `pathRead`, `pathEnd`, `pathHalfP`,
  `pathHalfM`, `planeEnd`, `halfMeanP`, `halfMeanM`, `pathEnd_eq`, `sum_pathRead_mul`). THE
  PATHS. The transport of the fluctuation along a stapled path is the transport `planeEnd`
  of the plane wave along the coarse link, the same on the 192 paths, times for the charged
  field the square of the path's background phase. The reading of a path on the covariant
  gradient of a function of the fine sites is its value at the doubled site minus its
  transported value at the end of the coarse link.
* `SJ5` (`pathWeight`, `stapledP`, `coarseStep`, `stapledP_mul_grad`). THE READING OF THE
  STAPLED MAP AND ITS INTERTWINING IDENTITY. `stapledP` is the mean over the eight wires and
  the 24 orders of the readings of the paths with the weights of the derivation above. On
  the covariant gradient of a function `lam` of the fine sites, at every joined triple,
  `Σ_j stapledP (μ, X) (j, k) · (grad lam) j = lam (2X) - coarseStep · lam (end)`,
  where for the charged field `coarseStep` is the transport of the plane wave times the
  ratio of the mean phase to the mean conjugate phase, and for the neutral field the
  transport of the plane wave.
* `SJ6` (`pathRead_wire0`, `pathWeight_c0`, `coarseStep_c0`). THE PATH THROUGH THE DOUBLED
  SITE READS THE PATH BLOCK MAP: on the wire with no step out the reading of a stapled path
  is the row of root 1514's `pathP`. At zero amplitude every path has the weight one and the
  coarse step is the transport of the plane wave.
* `SJ7` (`sum_logDetJet2_vecOp_stapledBlock`, `posRe_coarse_vecOp_stapledBlock`). THE
  TELESCOPE OF THE BLOCK STEP WITH THIS READING. At every `M ≥ 2`, both values of the two
  switches, every triple and every `a > 0`, with `P = stapledP`, `Pd` its adjoint and `H`
  the block-diagonal matrix of the operators at the eight triples:
  `Σ_{k < 8} logDetJet2 (operator at the triple k)
    = logDetJet2 (H + a Pd P) + logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd)`,
  and the operator the coarse fluctuations are left with has a form of positive real part at
  zero amplitude.

## From which hypotheses
`SJ1`: `nx ν (pv ν x) = x` and `fi ν x * fc ν x = 1` for the telescoping. `SJ2` to `SJ6`: the
laws of the complex phases; the statements hold at every `M`. `SJ7`: `M ≥ 2` (the side
`2M ≥ 4`), `a > 0`.

## How it meets the other roots
Root 1516 holds the reading of the stapled map at the identity on root 1347's flat form and
the floor of its rung, uniform in the box; by `pathWeight_c0` every path enters the mean
here with the weight one at zero amplitude, as in that reading. Root 1514 holds the reading
of the path block map, which `SJ6` shows to be the reading of the path through the doubled
site. Root 1320 holds in position space the covariant linear part of a stapled path at a
background, with the fluctuation written to the right of the background link
(`covStapledPathCurl`); the readings here are in the instrument's frame, the fluctuation at
the tail of the link. Root 1513 holds the telescope for every map on the direct sum, and
roots 1517 and 1518 the top of a tower of such steps.

## The domain of the theorems
`SJ1`: every commutative ring, every set of sites. `SJ2` to `SJ6`: every `M`, every momentum
triple, both values of the charge switch. `SJ7`: every `M ≥ 2`, both values of the two
switches, every `a > 0`.
-/

set_option autoImplicit false

open Matrix Finset
open Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
open Aperanton.GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D
open Aperanton.PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D
open Aperanton.FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D
open Aperanton.TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D
open Aperanton.PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

namespace Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D

/-! ### Walks of covariant steps -/

section Walk

variable {R : Type*} [CommRing R] {X : Type*}

/-- `SJ1` (`walkEnd`). The site and the transport at the end of a walk. A step is a direction
and a flag: `false` walks with the direction, `true` against it. With the direction the
transport is multiplied by the factor `fc` of the link left behind; against it, by the factor
`fi` of the link walked back. -/
def walkEnd (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) :
    List (Fin 4 × Bool) → X → R → X × R
  | [], x, w => (x, w)
  | s :: t, x, w =>
      if s.2 then walkEnd nx pv fc fi t (pv s.1 x) (w * fi s.1 (pv s.1 x))
      else walkEnd nx pv fc fi t (nx s.1 x) (w * fc s.1 x)

/-- `SJ1` (`walkPos`). The site at the end of a walk. -/
def walkPos (nx pv : Fin 4 → X → X) : List (Fin 4 × Bool) → X → X
  | [], x => x
  | s :: t, x => if s.2 then walkPos nx pv t (pv s.1 x) else walkPos nx pv t (nx s.1 x)

/-- `SJ1` (`walkRead`). The reading of a walk: every link walked is read at its tail with the
transport from the start of the walk to that tail, with the sign `+` along the direction and
`-` against it. -/
def walkRead [DecidableEq X] (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) :
    List (Fin 4 × Bool) → X → R → Fin 4 × X → R
  | [], _, _ => 0
  | s :: t, x, w =>
      if s.2 then
        Pi.single (s.1, pv s.1 x) (-(w * fi s.1 (pv s.1 x)))
          + walkRead nx pv fc fi t (pv s.1 x) (w * fi s.1 (pv s.1 x))
      else Pi.single (s.1, x) w + walkRead nx pv fc fi t (nx s.1 x) (w * fc s.1 x)

theorem walkEnd_fst (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R)
    (l : List (Fin 4 × Bool)) (x : X) (w : R) :
    (walkEnd nx pv fc fi l x w).1 = walkPos nx pv l x := by
  induction l generalizing x w with
  | nil => rfl
  | cons s t ih =>
    simp only [walkEnd, walkPos]
    split_ifs
    · exact ih _ _
    · exact ih _ _

theorem walkPos_append (nx pv : Fin 4 → X → X) (l₁ l₂ : List (Fin 4 × Bool)) (x : X) :
    walkPos nx pv (l₁ ++ l₂) x = walkPos nx pv l₂ (walkPos nx pv l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons s t ih =>
    simp only [List.cons_append, walkPos]
    split_ifs
    · exact ih _
    · exact ih _

theorem walkEnd_append (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R)
    (l₁ l₂ : List (Fin 4 × Bool)) (x : X) (w : R) :
    walkEnd nx pv fc fi (l₁ ++ l₂) x w
      = walkEnd nx pv fc fi l₂ (walkEnd nx pv fc fi l₁ x w).1 (walkEnd nx pv fc fi l₁ x w).2 := by
  induction l₁ generalizing x w with
  | nil => rfl
  | cons s t ih =>
    simp only [List.cons_append, walkEnd]
    split_ifs
    · exact ih _ _
    · exact ih _ _

/-- `SJ1` (`walkEnd_mul_fac`). The transport of a walk under a product of two families of
factors is the product of the two transports. -/
theorem walkEnd_mul_fac (nx pv : Fin 4 → X → X) (fc₁ fi₁ fc₂ fi₂ : Fin 4 → X → R)
    (l : List (Fin 4 × Bool)) (x : X) (w₁ w₂ : R) :
    walkEnd nx pv (fun ν y ↦ fc₁ ν y * fc₂ ν y) (fun ν y ↦ fi₁ ν y * fi₂ ν y) l x (w₁ * w₂)
      = ((walkEnd nx pv fc₁ fi₁ l x w₁).1,
          (walkEnd nx pv fc₁ fi₁ l x w₁).2 * (walkEnd nx pv fc₂ fi₂ l x w₂).2) := by
  induction l generalizing x w₁ w₂ with
  | nil => rfl
  | cons s t ih =>
    simp only [walkEnd]
    split_ifs
    · rw [mul_mul_mul_comm]
      exact ih _ _ _
    · rw [mul_mul_mul_comm]
      exact ih _ _ _

/-- A walk whose factors are all one carries its transport unchanged. -/
theorem walkEnd_one (nx pv : Fin 4 → X → X) (l : List (Fin 4 × Bool)) (x : X) (w : R) :
    (walkEnd nx pv (fun _ _ ↦ (1 : R)) (fun _ _ ↦ (1 : R)) l x w).2 = w := by
  induction l generalizing x w with
  | nil => rfl
  | cons s t ih =>
    simp only [walkEnd, mul_one]
    split_ifs
    · exact ih _ _
    · exact ih _ _

/-- The transport of a walk whose factors do not depend on the site is the product of the
factors of its steps. -/
theorem walkEnd_const (nx pv : Fin 4 → X → X) (c c' : Fin 4 → R) (l : List (Fin 4 × Bool))
    (x : X) (w : R) :
    (walkEnd nx pv (fun ν _ ↦ c ν) (fun ν _ ↦ c' ν) l x w).2
      = w * (l.map fun s ↦ if s.2 then c' s.1 else c s.1).prod := by
  induction l generalizing x w with
  | nil => simp [walkEnd]
  | cons s t ih =>
    simp only [walkEnd, List.map_cons, List.prod_cons]
    split_ifs
    · rw [ih, mul_assoc]
    · rw [ih, mul_assoc]

theorem sum_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (c : R) (g : ι → R) :
    ∑ i, (Pi.single a c : ι → R) i * g i = c * g a := by
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- `SJ1` (`sum_walkRead_mul`). THE READING OF A WALK ON A GRADIENT TELESCOPES. If walking
back undoes walking forth (`nx ν (pv ν x) = x`, `fi ν x * fc ν x = 1`), the reading of a walk
on the covariant gradient `lam x - fc ν x * lam (nx ν x)` of a function of the sites is the
value at the start minus the transported value at the end. -/
theorem sum_walkRead_mul [Fintype X] [DecidableEq X] (nx pv : Fin 4 → X → X)
    (fc fi : Fin 4 → X → R) (h1 : ∀ ν x, nx ν (pv ν x) = x) (h2 : ∀ ν x, fi ν x * fc ν x = 1)
    (lam : X → R) (l : List (Fin 4 × Bool)) (x : X) (w : R) :
    ∑ i : Fin 4 × X, walkRead nx pv fc fi l x w i * (lam i.2 - fc i.1 i.2 * lam (nx i.1 i.2))
      = w * lam x - (walkEnd nx pv fc fi l x w).2 * lam (walkEnd nx pv fc fi l x w).1 := by
  induction l generalizing x w with
  | nil => simp [walkRead, walkEnd]
  | cons s t ih =>
    simp only [walkRead, walkEnd]
    split_ifs with hs
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [ih, sum_single_mul]
      dsimp only
      rw [h1]
      linear_combination (w * lam x) * h2 s.1 (pv s.1 x)
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [ih, sum_single_mul]
      ring

end Walk


/-! ### The steps of the instrument -/

section Steps

variable {N : ℕ}

/-- `SJ2` (`nxt0`). The next site of the chain of the direction 1. -/
def nxt0 (x : Fin N) : Fin N :=
  ⟨(x.val + 1) % N, Nat.mod_lt _ ((Nat.zero_le x.val).trans_lt x.isLt)⟩

/-- `SJ2` (`prv0`). The site before. -/
def prv0 (x : Fin N) : Fin N :=
  ⟨(x.val + N - 1) % N, Nat.mod_lt _ ((Nat.zero_le x.val).trans_lt x.isLt)⟩

theorem nxt0_prv0 (x : Fin N) : nxt0 (prv0 x) = x := by
  have hx := x.isLt
  apply Fin.ext
  change ((x.val + N - 1) % N + 1) % N = x.val
  rcases Nat.eq_zero_or_pos x.val with h0 | hpos
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    have e : N - 1 + 1 = N := by omega
    rw [e, Nat.mod_self]
  · have e : x.val + N - 1 = (x.val - 1) + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x.val - 1 < N)]
    have e2 : x.val - 1 + 1 = x.val := by omega
    rw [e2, Nat.mod_eq_of_lt hx]

theorem prv0_nxt0 (x : Fin N) : prv0 (nxt0 x) = x := by
  have hx := x.isLt
  apply Fin.ext
  change ((x.val + 1) % N + N - 1) % N = x.val
  rcases Nat.lt_or_ge (x.val + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
    have e : x.val + 1 + N - 1 = x.val + N := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have e : x.val + 1 = N := by omega
    rw [e, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    omega

/-- `SJ2` (`inx`). The site after a step along the direction `ν` of the index: the chain
moves along the direction 0 alone. -/
def inx (ν : Fin 4) (x : Fin N) : Fin N := if ν = 0 then nxt0 x else x

/-- `SJ2` (`ipv`). The site after a step against the direction `ν`. -/
def ipv (ν : Fin 4) (x : Fin N) : Fin N := if ν = 0 then prv0 x else x

theorem inx_ipv (ν : Fin 4) (x : Fin N) : inx ν (ipv ν x) = x := by
  unfold inx ipv
  split_ifs
  · exact nxt0_prv0 x
  · rfl

theorem ipv_inx (ν : Fin 4) (x : Fin N) : ipv ν (inx ν x) = x := by
  unfold inx ipv
  split_ifs
  · exact prv0_nxt0 x
  · rfl

/-- `SJ2` (`bd`). The sign of the antiperiodic boundary on the step from the site `x` to the
next one, the instrument's `bdSign`. -/
def bd (x : Fin N) : Jet2 ℂ := bdSign N x.val Shift.fwd

theorem bd_mul_bd (x : Fin N) : bd x * bd x = 1 := by
  simp only [bd, bdSign]
  split_ifs <;> simp

/-- `SJ2` (`sgnFac`). The family of the signs: the boundary sign along the direction 0. -/
def sgnFac (ν : Fin 4) (x : Fin N) : Jet2 ℂ := if ν = 0 then bd x else 1

/-- `SJ2` (`cstFac`). The family of the phases of the plane wave: `E2, E3, E4` along the
directions 1, 2, 3 of the index. -/
def cstFac (E2 E3 E4 : ℂ) (ν : Fin 4) : Jet2 ℂ :=
  if ν = 0 then 1 else if ν = 1 then Jet2.C E2 else if ν = 2 then Jet2.C E3 else Jet2.C E4

/-- `SJ2` (`hlfFac`). The family of the background in the two-dimensional carrier: along the
direction 1 of the index the jet of `exp(∓ i ε c / 4)` at the doubled cosine `c` of the
site, the square root of the instrument's factor of the charged field. -/
noncomputable def hlfFac (minus : Bool) (ν : Fin 4) (x : Fin N) : Jet2 ℂ :=
  if ν = 1 then jexp (complexPhases N) 1 minus (cos2 (complexPhases N) x.val / 2) else 1

theorem jexp_c0 (E : ℂ) (m : Bool) (c : ℂ) : (jexp (complexPhases N) E m c).c0 = E := rfl

theorem jexp_true_c1 (E c : ℂ) :
    (jexp (complexPhases N) E true c).c1 = -(4 * (Complex.I * c * E)) := by
  simp only [jexp, dbl, complexPhases, ↓reduceIte]
  ring

theorem jexp_false_c1 (E c : ℂ) :
    (jexp (complexPhases N) E false c).c1 = 4 * (Complex.I * c * E) := by
  simp only [jexp, dbl, complexPhases, Bool.false_eq_true, ↓reduceIte]
  ring

theorem jexp_c2 (E : ℂ) (m : Bool) (c : ℂ) :
    (jexp (complexPhases N) E m c).c2 = -(8 * (c * c * E)) := by
  simp only [jexp, dbl]
  ring

/-- `SJ2` (`jexp_false_mul_true`). The two signs of the instrument's jet of a background link
are inverse to each other when the two phases are. -/
theorem jexp_false_mul_true {E E' : ℂ} (hE : E' * E = 1) (c : ℂ) :
    jexp (complexPhases N) E' false c * jexp (complexPhases N) E true c = 1 := by
  ext
  · simp only [Jet2.mul_c0, Jet2.one_c0, jexp_c0]
    exact hE
  · simp only [Jet2.mul_c1, Jet2.one_c1, jexp_c0, jexp_true_c1, jexp_false_c1]
    ring
  · simp only [Jet2.mul_c2, Jet2.one_c2, jexp_c0, jexp_true_c1, jexp_false_c1, jexp_c2]
    linear_combination (-16 * c ^ 2 * (E' * E)) * Complex.I_mul_I

theorem jexp_zero (E : ℂ) (m : Bool) : jexp (complexPhases N) E m 0 = Jet2.C E := by
  ext
  · rfl
  · cases m
    · rw [jexp_false_c1]
      simp
    · rw [jexp_true_c1]
      simp
  · rw [jexp_c2]
    simp

theorem hlf_false_mul_true (ν : Fin 4) (x : Fin N) :
    hlfFac false ν x * hlfFac true ν x = 1 := by
  unfold hlfFac
  split_ifs
  · exact jexp_false_mul_true (one_mul 1) _
  · exact one_mul 1

theorem hlf_true_mul_false (ν : Fin 4) (x : Fin N) :
    hlfFac true ν x * hlfFac false ν x = 1 := by
  rw [mul_comm]
  exact hlf_false_mul_true ν x

theorem hlfFac_c0 (m : Bool) (ν : Fin 4) (x : Fin N) : (hlfFac m ν x).c0 = 1 := by
  unfold hlfFac
  split_ifs
  · rfl
  · rfl

theorem sgnFac_mul_self (ν : Fin 4) (x : Fin N) : sgnFac ν x * sgnFac ν x = 1 := by
  unfold sgnFac
  split_ifs
  · exact bd_mul_bd x
  · exact one_mul 1

theorem cstFac_mul {E2 E3 E4 E2' E3' E4' : ℂ} (h2 : E2' * E2 = 1) (h3 : E3' * E3 = 1)
    (h4 : E4' * E4 = 1) (ν : Fin 4) : cstFac E2' E3' E4' ν * cstFac E2 E3 E4 ν = 1 := by
  unfold cstFac
  split_ifs
  · exact one_mul 1
  · rw [← Jet2.C_mul, h2]
    rfl
  · rw [← Jet2.C_mul, h3]
    rfl
  · rw [← Jet2.C_mul, h4]
    rfl

/-- `SJ2` (`adjFac`). THE FACTOR OF A COVARIANT STEP OF THE FLUCTUATION along the direction
`ν` of the index, in the frame of the instrument (the fluctuation of a link sits at its
tail): the sign of the boundary, the phase of the plane wave, and for the charged field the
square of the background factor of the two-dimensional carrier. `minus = true` is the step
with the direction, `minus = false` with the conjugate phases its inverse. -/
noncomputable def adjFac (charged minus : Bool) (E2 E3 E4 : ℂ) (ν : Fin 4) (x : Fin N) :
    Jet2 ℂ :=
  sgnFac ν x * cstFac E2 E3 E4 ν * (if charged then hlfFac minus ν x * hlfFac minus ν x else 1)

theorem adjFac_inv_mul (charged : Bool) {E2 E3 E4 E2' E3' E4' : ℂ} (h2 : E2' * E2 = 1)
    (h3 : E3' * E3 = 1) (h4 : E4' * E4 = 1) (ν : Fin 4) (x : Fin N) :
    adjFac charged false E2' E3' E4' ν x * adjFac charged true E2 E3 E4 ν x = 1 := by
  have hs := sgnFac_mul_self ν x
  have hc := cstFac_mul h2 h3 h4 ν
  have hh := hlf_false_mul_true ν x
  unfold adjFac
  cases charged
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    calc sgnFac ν x * cstFac E2' E3' E4' ν * (sgnFac ν x * cstFac E2 E3 E4 ν)
        = (sgnFac ν x * sgnFac ν x) * (cstFac E2' E3' E4' ν * cstFac E2 E3 E4 ν) := by ring
      _ = 1 := by rw [hs, hc, mul_one]
  · simp only [↓reduceIte]
    calc sgnFac ν x * cstFac E2' E3' E4' ν * (hlfFac false ν x * hlfFac false ν x)
          * (sgnFac ν x * cstFac E2 E3 E4 ν * (hlfFac true ν x * hlfFac true ν x))
        = (sgnFac ν x * sgnFac ν x) * (cstFac E2' E3' E4' ν * cstFac E2 E3 E4 ν)
            * ((hlfFac false ν x * hlfFac true ν x) * (hlfFac false ν x * hlfFac true ν x)) := by
          ring
      _ = 1 := by rw [hs, hc, hh, mul_one, mul_one]

/-- `SJ2` (`adjFac_one_charged`). Along the direction 1 of the index the factor of the
charged field is the instrument's `jexp D E2 true (cos2 D x)`, the factor of its stencils
`stU3`, `stF2`. -/
theorem adjFac_one_charged (E2 E3 E4 : ℂ) (x : Fin N) :
    adjFac true true E2 E3 E4 1 x
      = jexp (complexPhases N) E2 true (cos2 (complexPhases N) x.val) := by
  have h : adjFac true true E2 E3 E4 1 x
      = Jet2.C E2 * (jexp (complexPhases N) 1 true (cos2 (complexPhases N) x.val / 2)
          * jexp (complexPhases N) 1 true (cos2 (complexPhases N) x.val / 2)) := by
    simp [adjFac, sgnFac, cstFac, hlfFac]
  rw [h]
  ext
  · simp only [Jet2.mul_c0, Jet2.C_c0, jexp_c0]
    ring
  · simp only [Jet2.mul_c1, Jet2.mul_c0, Jet2.C_c0, Jet2.C_c1, jexp_c0, jexp_true_c1]
    ring
  · simp only [Jet2.mul_c2, Jet2.mul_c1, Jet2.mul_c0, Jet2.C_c0, Jet2.C_c1, Jet2.C_c2, jexp_c0,
      jexp_true_c1, jexp_c2]
    linear_combination (4 * cos2 (complexPhases N) x.val ^ 2 * E2) * Complex.I_mul_I

theorem adjFac_one_neutral (E2 E3 E4 : ℂ) (x : Fin N) :
    adjFac false true E2 E3 E4 1 x = Jet2.C E2 := by
  simp [adjFac, sgnFac, cstFac]

theorem adjFac_zero (c m : Bool) (E2 E3 E4 : ℂ) (x : Fin N) :
    adjFac c m E2 E3 E4 0 x = bd x := by
  cases c <;> simp [adjFac, sgnFac, cstFac, hlfFac]

theorem adjFac_two (c m : Bool) (E2 E3 E4 : ℂ) (x : Fin N) :
    adjFac c m E2 E3 E4 2 x = Jet2.C E3 := by
  cases c <;> simp [adjFac, sgnFac, cstFac, hlfFac]

theorem adjFac_three (c m : Bool) (E2 E3 E4 : ℂ) (x : Fin N) :
    adjFac c m E2 E3 E4 3 x = Jet2.C E4 := by
  cases c <;> simp [adjFac, sgnFac, cstFac, hlfFac]

end Steps

/-! ### The stapled walk -/

section Stapled

variable {N : ℕ}

/-- `SJ3` (`outList`). The transport out of the doubled site along the order `σ` of the four
directions to the wire `η`: the step along `σ k` is taken when `η (σ k)` holds. -/
def outList (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : List (Fin 4 × Bool) :=
  (if η (σ 0) then [(σ 0, false)] else []) ++ ((if η (σ 1) then [(σ 1, false)] else [])
    ++ ((if η (σ 2) then [(σ 2, false)] else []) ++ (if η (σ 3) then [(σ 3, false)] else [])))

/-- `SJ3` (`backList`). The same transport walked back, the last step first. -/
def backList (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : List (Fin 4 × Bool) :=
  (if η (σ 3) then [(σ 3, true)] else []) ++ ((if η (σ 2) then [(σ 2, true)] else [])
    ++ ((if η (σ 1) then [(σ 1, true)] else []) ++ (if η (σ 0) then [(σ 0, true)] else [])))

/-- `SJ3` (`stapledWalk`). THE WALK OF ONE STAPLED PATH of the coarse link of the direction
`μ`, root 469's `stapledPathHolonomy`: out to the wire, two steps along `μ`, and back by the
transport of the next doubled site. -/
def stapledWalk (μ : Fin 4) (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) :
    List (Fin 4 × Bool) :=
  outList η σ ++ ([(μ, false), (μ, false)] ++ backList η σ)

theorem walkEnd_sgn_fwd (b : Bool) (ν : Fin 4) (x : Fin N) (w : Jet2 ℂ) :
    walkEnd inx ipv sgnFac sgnFac (if b then [(ν, false)] else []) x w
      = if b = true ∧ ν = 0 then (nxt0 x, w * bd x) else (x, w) := by
  cases b
  · simp [walkEnd]
  · by_cases h : ν = 0
    · subst h
      simp [walkEnd, inx, sgnFac]
    · simp [walkEnd, inx, sgnFac, h]

theorem walkEnd_sgn_bwd (b : Bool) (ν : Fin 4) (x : Fin N) (w : Jet2 ℂ) :
    walkEnd inx ipv sgnFac sgnFac (if b then [(ν, true)] else []) x w
      = if b = true ∧ ν = 0 then (prv0 x, w * bd (prv0 x)) else (x, w) := by
  cases b
  · simp [walkEnd]
  · by_cases h : ν = 0
    · subst h
      simp [walkEnd, ipv, sgnFac]
    · simp [walkEnd, ipv, sgnFac, h]

theorem cond_iff (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    (η (σ k) = true ∧ σ k = 0) ↔ (η 0 = true ∧ k = σ.symm 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ h1, by rw [← h2, Equiv.symm_apply_apply]⟩
  · rintro ⟨h1, h2⟩
    have h3 : σ k = 0 := by rw [h2, Equiv.apply_symm_apply]
    exact ⟨h3 ▸ h1, h3⟩

theorem walkEnd_sgn_out (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (x : Fin N)
    (w : Jet2 ℂ) :
    walkEnd inx ipv sgnFac sgnFac (outList η σ) x w
      = if η 0 = true then (nxt0 x, w * bd x) else (x, w) := by
  unfold outList
  simp only [walkEnd_append, walkEnd_sgn_fwd, cond_iff]
  generalize σ.symm 0 = k₀
  by_cases h : η 0 = true
  · fin_cases k₀ <;> simp [h]
  · simp [h]

theorem walkEnd_sgn_back (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) (x : Fin N)
    (w : Jet2 ℂ) :
    walkEnd inx ipv sgnFac sgnFac (backList η σ) x w
      = if η 0 = true then (prv0 x, w * bd (prv0 x)) else (x, w) := by
  unfold backList
  simp only [walkEnd_append, walkEnd_sgn_bwd, cond_iff]
  generalize σ.symm 0 = k₀
  by_cases h : η 0 = true
  · fin_cases k₀ <;> simp [h]
  · simp [h]

/-- `SJ3` (`walkEnd_sgn_stapled`). THE END OF A STAPLED WALK AND ITS SIGN. For a wire with
`η μ = false`, from every site `x`: along the direction 0 the walk ends two sites further
with the signs of the two links of the direction 0 it walks; along the other directions it
ends at `x` with no sign. -/
theorem walkEnd_sgn_stapled (μ : Fin 4) (η : Fin 4 → Bool) (hη : η μ = false)
    (σ : Equiv.Perm (Fin 4)) (x : Fin N) (w : Jet2 ℂ) :
    walkEnd inx ipv sgnFac sgnFac (stapledWalk μ η σ) x w
      = if μ = 0 then (nxt0 (nxt0 x), w * (bd x * bd (nxt0 x))) else (x, w) := by
  unfold stapledWalk
  simp only [walkEnd_append, walkEnd_sgn_out, walkEnd_sgn_back, walkEnd]
  by_cases hμ : μ = 0
  · subst hμ
    simp [hη, inx, sgnFac, mul_assoc]
  · by_cases h0 : η 0 = true
    · simp [h0, hμ, inx, sgnFac, prv0_nxt0, mul_assoc, bd_mul_bd]
    · simp [h0, hμ, inx, sgnFac]

/-- `SJ3` (`walkEnd_const_stapled`). Under factors that do not depend on the site and are
inverse to each other, the transport of a stapled walk is the square of the factor of its
direction: the transport out and the transport back cancel. -/
theorem walkEnd_const_stapled {R : Type*} [CommRing R] {X : Type*} (nx pv : Fin 4 → X → X)
    (c c' : Fin 4 → R) (h : ∀ ν, c' ν * c ν = 1) (μ : Fin 4) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) (x : X) (w : R) :
    (walkEnd nx pv (fun ν _ ↦ c ν) (fun ν _ ↦ c' ν) (stapledWalk μ η σ) x w).2
      = w * (c μ * c μ) := by
  have e : ∀ (b : Bool) (ν : Fin 4), (if b then c' ν else 1) * (if b then c ν else 1) = 1 := by
    intro b ν
    cases b <;> simp [h]
  have ef : ∀ (b : Bool) (ν : Fin 4),
      ((if b then [(ν, false)] else []).map
        fun s : Fin 4 × Bool ↦ if s.2 then c' s.1 else c s.1).prod
        = if b then c ν else 1 := by
    intro b ν
    cases b <;> simp
  have eb : ∀ (b : Bool) (ν : Fin 4),
      ((if b then [(ν, true)] else []).map
        fun s : Fin 4 × Bool ↦ if s.2 then c' s.1 else c s.1).prod
        = if b then c' ν else 1 := by
    intro b ν
    cases b <;> simp
  have key : ∀ a0 a1 a2 a3 b0 b1 b2 b3 m : R, b0 * a0 = 1 → b1 * a1 = 1 → b2 * a2 = 1 →
      b3 * a3 = 1 →
      w * (a0 * (a1 * (a2 * a3)) * (m * m * (b3 * (b2 * (b1 * b0))))) = w * (m * m) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 m h0 h1 h2 h3
    calc w * (a0 * (a1 * (a2 * a3)) * (m * m * (b3 * (b2 * (b1 * b0)))))
        = w * (m * m) * ((b0 * a0) * (b1 * a1) * (b2 * a2) * (b3 * a3)) := by ring
      _ = w * (m * m) := by rw [h0, h1, h2, h3]; ring
  rw [walkEnd_const]
  unfold stapledWalk outList backList
  simp only [List.map_append, List.prod_append, ef, eb, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, Bool.false_eq_true, ↓reduceIte, mul_one]
  exact key _ _ _ _ _ _ _ _ _ (e _ _) (e _ _) (e _ _) (e _ _)

/-! ### The mean over the 192 paths -/

/-- `SJ4` (`wires`). The eight wires of a coarse link of the direction `μ`: the corners `η`
of the block with `η μ = false`, root 469's `faceOffsets4D`. -/
def wires (μ : Fin 4) : Finset (Fin 4 → Bool) := Finset.univ.filter fun η ↦ η μ = false

theorem wires_card (μ : Fin 4) : (wires μ).card = 8 := by
  unfold wires
  fin_cases μ <;> decide

/-- `SJ4` (`avg`). The mean over the eight wires and the 24 orders. -/
noncomputable def avg (μ : Fin 4) (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) :
    Jet2 ℂ :=
  constHom (1 / 192 : ℂ) * ∑ η ∈ wires μ, ∑ σ : Equiv.Perm (Fin 4), f η σ

theorem avg_congr (μ : Fin 4) {f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ}
    (h : ∀ η ∈ wires μ, ∀ σ, f η σ = g η σ) : avg μ f = avg μ g := by
  unfold avg
  congr 1
  exact Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun σ _ ↦ h η hη σ

theorem avg_const (μ : Fin 4) (u : Jet2 ℂ) : avg μ (fun _ _ ↦ u) = u := by
  have hn : (8 * Nat.factorial 4 : ℕ) = 192 := by decide
  have h : constHom (1 / 192 : ℂ) * ((8 * Nat.factorial 4 : ℕ) : Jet2 ℂ) = 1 := by
    rw [hn, ← map_natCast (constHom : ℂ →+* Jet2 ℂ), ← map_mul]
    have h1 : (1 / 192 : ℂ) * ((192 : ℕ) : ℂ) = 1 := by norm_num
    rw [h1, map_one]
  unfold avg
  rw [Finset.sum_const, Finset.sum_const, wires_card, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_smul, nsmul_eq_mul, ← mul_assoc, h, one_mul]

theorem avg_add_mul (μ : Fin 4) (a b : Jet2 ℂ)
    (f g : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ) :
    avg μ (fun η σ ↦ a * f η σ + b * g η σ) = a * avg μ f + b * avg μ g := by
  unfold avg
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem sum_avg_mul {ι : Type*} [Fintype ι] (μ : Fin 4)
    (F : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → ι → Jet2 ℂ) (g : ι → Jet2 ℂ) :
    ∑ j, avg μ (fun η σ ↦ F η σ j) * g j = avg μ (fun η σ ↦ ∑ j, F η σ j * g j) := by
  unfold avg
  simp only [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  exact Finset.sum_comm

theorem avg_c0 (μ : Fin 4) (f : (Fin 4 → Bool) → Equiv.Perm (Fin 4) → Jet2 ℂ)
    (h : ∀ η σ, (f η σ).c0 = 1) : (avg μ f).c0 = 1 := by
  have hn : (8 * Nat.factorial 4 : ℕ) = 192 := by decide
  unfold avg
  rw [Jet2.mul_c0, constHom_c0]
  simp only [Jet2.sum_c0, h, Finset.sum_const, wires_card, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_smul, hn]
  norm_num

end Stapled

/-! ### The reading of the stapled block map -/

section Reading

/-- `SJ4` (`dblPos`). The doubled site `2X` of the fine chain. -/
def dblPos {M : ℕ} (X : Fin M) : Fin (2 * M) := ⟨2 * X.val, by have := X.isLt; omega⟩

/-- `SJ4` (`endPos`). The site where the stapled paths of the coarse link `(μ, X)` end: two
sites further along the direction 0, the doubled site itself along the other directions. -/
def endPos {M : ℕ} (μ : Fin 4) (X : Fin M) : Fin (2 * M) :=
  if μ = 0 then nxt0 (nxt0 (dblPos X)) else dblPos X

/-- `SJ4` (`phE`). The phase of the fine momentum index `m` on the side `2M`. -/
noncomputable def phE (M m : ℕ) : ℂ := (complexPhases (2 * M)).e (2 * m + 1)

theorem conj_phE_mul (M : ℕ) (hM : 0 < M) (m : ℕ) :
    starRingEnd ℂ (phE M m) * phE M m = 1 := by
  have h := (complexPhases_law (2 * M) (by omega)).e_cj (2 * m + 1)
  rw [mul_comm]
  exact h

/-- `SJ4` (`pathRead`). THE READING OF ONE STAPLED PATH: the links of the path read at their
tails with the transport of the fluctuation from the doubled site, in the instrument's
frame. -/
noncomputable def pathRead (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Idx (2 * M) → Jet2 ℂ :=
  walkRead inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (stapledWalk μ η σ) (dblPos X) 1

/-- `SJ4` (`pathEnd`). The transport of the fluctuation along the whole path. -/
noncomputable def pathEnd (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    (stapledWalk μ η σ) (dblPos X) 1).2

/-- `SJ4` (`pathHalfP`). The background along the whole path in the two-dimensional carrier:
the jet of the phase of the path's background holonomy. -/
noncomputable def pathHalfP (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (hlfFac true) (hlfFac false) (stapledWalk μ η σ) (dblPos X) 1).2

/-- `SJ4` (`pathHalfM`). Its inverse, the conjugate phase. -/
noncomputable def pathHalfM (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  (walkEnd inx ipv (hlfFac false) (hlfFac true) (stapledWalk μ η σ) (dblPos X) 1).2

/-- `SJ4` (`planeEnd`). The transport of a plane wave along a coarse link: the signs of the
boundary along the direction 0, the square of the phase along the others. -/
def planeEnd (M : ℕ) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) : Jet2 ℂ :=
  (if μ = 0 then bd (dblPos X) * bd (nxt0 (dblPos X)) else 1)
    * (cstFac E2 E3 E4 μ * cstFac E2 E3 E4 μ)

theorem pathHalfP_mul_pathHalfM (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : pathHalfP M μ X η σ * pathHalfM M μ X η σ = 1 := by
  have h := walkEnd_mul_fac (inx (N := 2 * M)) ipv (hlfFac true) (hlfFac false)
    (hlfFac false) (hlfFac true) (stapledWalk μ η σ) (dblPos X) 1 1
  have e1 : (fun ν (y : Fin (2 * M)) ↦ hlfFac true ν y * hlfFac false ν y) = fun _ _ ↦ 1 := by
    funext ν y
    exact hlf_true_mul_false ν y
  have e2 : (fun ν (y : Fin (2 * M)) ↦ hlfFac false ν y * hlfFac true ν y) = fun _ _ ↦ 1 := by
    funext ν y
    exact hlf_false_mul_true ν y
  rw [e1, e2] at h
  have h2 : (1 : Jet2 ℂ) * 1 = pathHalfP M μ X η σ * pathHalfM M μ X η σ := by
    have h3 := congrArg Prod.snd h
    rw [walkEnd_one] at h3
    exact h3
  rw [← h2, mul_one]

theorem walkEnd_c0_one {X : Type*} (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → Jet2 ℂ)
    (hc : ∀ ν y, (fc ν y).c0 = 1) (hi : ∀ ν y, (fi ν y).c0 = 1) (l : List (Fin 4 × Bool))
    (x : X) (w : Jet2 ℂ) (hw : w.c0 = 1) : (walkEnd nx pv fc fi l x w).2.c0 = 1 := by
  induction l generalizing x w with
  | nil => exact hw
  | cons s t ih =>
    simp only [walkEnd]
    split_ifs
    · exact ih _ _ (by rw [Jet2.mul_c0, hw, hi, mul_one])
    · exact ih _ _ (by rw [Jet2.mul_c0, hw, hc, mul_one])

/-- `SJ4` (`halfMeanP`). The mean over the 192 paths of the background phases. -/
noncomputable def halfMeanP (M : ℕ) (μ : Fin 4) (X : Fin M) : Jet2 ℂ := avg μ (pathHalfP M μ X)

/-- `SJ4` (`halfMeanM`). The mean of the conjugate phases. -/
noncomputable def halfMeanM (M : ℕ) (μ : Fin 4) (X : Fin M) : Jet2 ℂ := avg μ (pathHalfM M μ X)

theorem halfMeanP_mul_recip (M : ℕ) (μ : Fin 4) (X : Fin M) :
    halfMeanP M μ X * Jet2.recip (halfMeanP M μ X) = 1 := by
  apply Jet2.mul_recip
  have h : (halfMeanP M μ X).c0 = 1 :=
    avg_c0 μ _ fun η σ ↦ walkEnd_c0_one _ _ _ _ (hlfFac_c0 true) (hlfFac_c0 false) _ _ _ rfl
  rw [h]
  exact one_ne_zero

theorem halfMeanM_mul_recip (M : ℕ) (μ : Fin 4) (X : Fin M) :
    halfMeanM M μ X * Jet2.recip (halfMeanM M μ X) = 1 := by
  apply Jet2.mul_recip
  have h : (halfMeanM M μ X).c0 = 1 :=
    avg_c0 μ _ fun η σ ↦ walkEnd_c0_one _ _ _ _ (hlfFac_c0 false) (hlfFac_c0 true) _ _ _ rfl
  rw [h]
  exact one_ne_zero

theorem walkPos_stapled {N : ℕ} (μ : Fin 4) (η : Fin 4 → Bool) (hη : η μ = false)
    (σ : Equiv.Perm (Fin 4)) (x : Fin N) :
    walkPos inx ipv (stapledWalk μ η σ) x = if μ = 0 then nxt0 (nxt0 x) else x := by
  have h := congrArg Prod.fst (walkEnd_sgn_stapled μ η hη σ x 1)
  rw [walkEnd_fst] at h
  rw [h]
  split_ifs <;> rfl

/-- `SJ4` (`pathEnd_eq`). THE TRANSPORT ALONG A STAPLED PATH: the transport of the plane wave
along the coarse link, the same on the 192 paths, times for the charged field the square of
the path's background phase. -/
theorem pathEnd_eq (M : ℕ) (c : Bool) {E2 E3 E4 : ℂ} (h2 : starRingEnd ℂ E2 * E2 = 1)
    (h3 : starRingEnd ℂ E3 * E3 = 1) (h4 : starRingEnd ℂ E4 * E4 = 1) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (hη : η μ = false) (σ : Equiv.Perm (Fin 4)) :
    pathEnd M c E2 E3 E4 μ X η σ
      = planeEnd M E2 E3 E4 μ X
        * (if c then pathHalfP M μ X η σ * pathHalfP M μ X η σ else 1) := by
  have e11 : (1 : Jet2 ℂ) * 1 = 1 := mul_one 1
  have hB := walkEnd_mul_fac (inx (N := 2 * M)) ipv sgnFac sgnFac
    (fun ν _ ↦ cstFac E2 E3 E4 ν)
    (fun ν _ ↦ cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν)
    (stapledWalk μ η σ) (dblPos X) 1 1
  rw [e11, walkEnd_sgn_stapled μ η hη σ (dblPos X) 1,
    walkEnd_const_stapled inx ipv (cstFac E2 E3 E4)
      (cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
      (cstFac_mul h2 h3 h4) μ η σ (dblPos X) 1] at hB
  have hpl : (walkEnd inx ipv (fun ν (y : Fin (2 * M)) ↦ sgnFac ν y * cstFac E2 E3 E4 ν)
      (fun ν y ↦ sgnFac ν y
        * cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν)
      (stapledWalk μ η σ) (dblPos X) 1).2 = planeEnd M E2 E3 E4 μ X := by
    rw [hB]
    unfold planeEnd
    split_ifs <;> simp
  have hA := walkEnd_mul_fac (inx (N := 2 * M)) ipv
    (fun ν y ↦ sgnFac ν y * cstFac E2 E3 E4 ν)
    (fun ν y ↦ sgnFac ν y * cstFac (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4) ν)
    (fun ν y ↦ if c then hlfFac true ν y * hlfFac true ν y else 1)
    (fun ν y ↦ if c then hlfFac false ν y * hlfFac false ν y else 1)
    (stapledWalk μ η σ) (dblPos X) 1 1
  rw [e11] at hA
  have hA2 : pathEnd M c E2 E3 E4 μ X η σ = planeEnd M E2 E3 E4 μ X
      * (walkEnd inx ipv
          (fun ν (y : Fin (2 * M)) ↦ if c then hlfFac true ν y * hlfFac true ν y else 1)
          (fun ν y ↦ if c then hlfFac false ν y * hlfFac false ν y else 1)
          (stapledWalk μ η σ) (dblPos X) 1).2 := by
    rw [← hpl]
    exact congrArg Prod.snd hA
  rw [hA2]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [walkEnd_one]
  · simp only [↓reduceIte]
    have hH := walkEnd_mul_fac (inx (N := 2 * M)) ipv (hlfFac true) (hlfFac false)
      (hlfFac true) (hlfFac false) (stapledWalk μ η σ) (dblPos X) 1 1
    rw [e11] at hH
    rw [hH]
    rfl

/-- `SJ4` (`sum_pathRead_mul`). The reading of one stapled path on the covariant gradient of
a function of the sites: its value at the doubled site minus its transported value at the
end of the coarse link. -/
theorem sum_pathRead_mul (M : ℕ) (c : Bool) {E2 E3 E4 : ℂ} (h2 : starRingEnd ℂ E2 * E2 = 1)
    (h3 : starRingEnd ℂ E3 * E3 = 1) (h4 : starRingEnd ℂ E4 * E4 = 1) (μ : Fin 4) (X : Fin M)
    (η : Fin 4 → Bool) (hη : η μ = false) (σ : Equiv.Perm (Fin 4))
    (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), pathRead M c E2 E3 E4 μ X η σ j
        * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
      = lam (dblPos X) - pathEnd M c E2 E3 E4 μ X η σ * lam (endPos μ X) := by
  have h := sum_walkRead_mul inx ipv (adjFac c true E2 E3 E4)
    (adjFac c false (starRingEnd ℂ E2) (starRingEnd ℂ E3) (starRingEnd ℂ E4))
    inx_ipv (adjFac_inv_mul c h2 h3 h4) lam (stapledWalk μ η σ) (dblPos X) 1
  rw [one_mul, walkEnd_fst, walkPos_stapled μ η hη σ] at h
  exact h

end Reading

/-! ### The stapled block map as a matrix of jets -/

section Map

/-- `SJ5` (`pathWeight`). THE WEIGHT OF A PATH IN THE LINEAR PART OF THE STAPLED MAP. The
mean of the 192 path holonomies of the group SU(2) in its two-dimensional carrier is a real
multiple of a group element, and the coarse link is sharp around that element. Its linear
part weights the reading of a path by the conjugate phase of the path's background, divided
by the mean of the conjugate phases, on the charged field; by the real part of the same
ratio on the neutral field. -/
noncomputable def pathWeight (M : ℕ) (c : Bool) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : Jet2 ℂ :=
  if c then Jet2.recip (halfMeanM M μ X) * pathHalfM M μ X η σ
  else constHom (1 / 2 : ℂ) * (Jet2.recip (halfMeanP M μ X) * pathHalfP M μ X η σ
        + Jet2.recip (halfMeanM M μ X) * pathHalfM M μ X η σ)

/-- `SJ5` (`stapledP`). THE READING OF THE STAPLED BLOCK MAP on the vector fluctuations of
the instrument at the eight joined triples, a matrix of jets: the weighted mean over the
eight wires and the 24 orders of the readings of the stapled paths. The coarse index is
(direction, coarse site of the direction 1), the fine index ((direction, site of the
direction 1), joined triple). -/
noncomputable def stapledP (M : ℕ) (charged : Bool) (n2 n3 n4 : ℕ) :
    Matrix (Fin 4 × Fin M) (Idx (2 * M) × Fin 8) (Jet2 ℂ) :=
  Matrix.of fun i j ↦
    avg i.1 fun η σ ↦
      pathWeight M charged i.1 i.2 η σ
        * pathRead M charged (phE M (aliasTriple M n2 n3 n4 j.2).1)
            (phE M (aliasTriple M n2 n3 n4 j.2).2.1) (phE M (aliasTriple M n2 n3 n4 j.2).2.2)
            i.1 i.2 η σ j.1

/-- `SJ5` (`coarseStep`). The factor of the covariant step along a coarse link that the
reading intertwines with: the transport of the plane wave, and for the charged field the
ratio of the mean background phase to the mean conjugate phase. -/
noncomputable def coarseStep (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    Jet2 ℂ :=
  planeEnd M E2 E3 E4 μ X
    * (if c then halfMeanP M μ X * Jet2.recip (halfMeanM M μ X) else 1)

theorem avg_pathRead_mul (M : ℕ) (c : Bool) {E2 E3 E4 : ℂ} (h2 : starRingEnd ℂ E2 * E2 = 1)
    (h3 : starRingEnd ℂ E3 * E3 = 1) (h4 : starRingEnd ℂ E4 * E4 = 1) (μ : Fin 4) (X : Fin M)
    (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M),
        avg μ (fun η σ ↦ pathWeight M c μ X η σ * pathRead M c E2 E3 E4 μ X η σ j)
          * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
      = lam (dblPos X) - coarseStep M c E2 E3 E4 μ X * lam (endPos μ X) := by
  rw [sum_avg_mul]
  have hpt : ∀ η ∈ wires μ, ∀ σ,
      ∑ j : Idx (2 * M), pathWeight M c μ X η σ * pathRead M c E2 E3 E4 μ X η σ j
          * (lam j.2 - adjFac c true E2 E3 E4 j.1 j.2 * lam (inx j.1 j.2))
        = pathWeight M c μ X η σ * (lam (dblPos X)
            - planeEnd M E2 E3 E4 μ X
              * (if c then pathHalfP M μ X η σ * pathHalfP M μ X η σ else 1)
              * lam (endPos μ X)) := by
    intro η hη σ
    have hη' : η μ = false := (Finset.mem_filter.mp hη).2
    rw [← pathEnd_eq M c h2 h3 h4 μ X η hη' σ, ← sum_pathRead_mul M c h2 h3 h4 μ X η hη' σ lam,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [avg_congr μ hpt]
  have hPM := pathHalfP_mul_pathHalfM M μ X
  have hSP := halfMeanP_mul_recip M μ X
  have hSM := halfMeanM_mul_recip M μ X
  have hP' : avg μ (pathHalfP M μ X) = halfMeanP M μ X := rfl
  have hM' : avg μ (pathHalfM M μ X) = halfMeanM M μ X := rfl
  cases c
  · have hhalf : constHom (1 / 2 : ℂ) + constHom (1 / 2 : ℂ) = (1 : Jet2 ℂ) := by
      rw [← map_add]
      have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
      rw [h1, map_one]
    refine (avg_congr μ (g := fun η σ ↦
      (constHom (1 / 2 : ℂ) * Jet2.recip (halfMeanP M μ X)
          * (lam (dblPos X) - planeEnd M E2 E3 E4 μ X * lam (endPos μ X)))
        * pathHalfP M μ X η σ
      + (constHom (1 / 2 : ℂ) * Jet2.recip (halfMeanM M μ X)
          * (lam (dblPos X) - planeEnd M E2 E3 E4 μ X * lam (endPos μ X)))
        * pathHalfM M μ X η σ) fun η _ σ ↦ ?_).trans ?_
    · simp only [pathWeight, Bool.false_eq_true, ↓reduceIte]
      ring
    · rw [avg_add_mul, hP', hM']
      simp only [coarseStep, Bool.false_eq_true, ↓reduceIte]
      linear_combination
        (constHom (1 / 2 : ℂ)
          * (lam (dblPos X) - planeEnd M E2 E3 E4 μ X * lam (endPos μ X))) * hSP
        + (constHom (1 / 2 : ℂ)
          * (lam (dblPos X) - planeEnd M E2 E3 E4 μ X * lam (endPos μ X))) * hSM
        + (lam (dblPos X) - planeEnd M E2 E3 E4 μ X * lam (endPos μ X)) * hhalf
  · refine (avg_congr μ (g := fun η σ ↦
      (Jet2.recip (halfMeanM M μ X) * lam (dblPos X)) * pathHalfM M μ X η σ
      + (-(Jet2.recip (halfMeanM M μ X) * planeEnd M E2 E3 E4 μ X * lam (endPos μ X)))
        * pathHalfP M μ X η σ) fun η _ σ ↦ ?_).trans ?_
    · simp only [pathWeight, ↓reduceIte]
      linear_combination
        (-(Jet2.recip (halfMeanM M μ X) * planeEnd M E2 E3 E4 μ X * lam (endPos μ X)
          * pathHalfP M μ X η σ)) * hPM η σ
    · rw [avg_add_mul, hP', hM']
      simp only [coarseStep, ↓reduceIte]
      linear_combination (lam (dblPos X)) * hSM

/-- `SJ5` (`stapledP_mul_grad`). THE READING OF THE STAPLED MAP INTERTWINES THE GAUGE
DIRECTIONS. On the covariant gradient of a function `lam` of the fine sites, at every joined
triple, the reading of the coarse link `(μ, X)` is the value of `lam` at the doubled site
minus `coarseStep` times its value at the end of the coarse link. -/
theorem stapledP_mul_grad (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M) (k : Fin 8)
    (lam : Fin (2 * M) → Jet2 ℂ) :
    ∑ j : Idx (2 * M), stapledP M c n2 n3 n4 i (j, k)
        * (lam j.2 - adjFac c true (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            j.1 j.2 * lam (inx j.1 j.2))
      = lam (dblPos i.2)
        - coarseStep M c (phE M (aliasTriple M n2 n3 n4 k).1)
            (phE M (aliasTriple M n2 n3 n4 k).2.1) (phE M (aliasTriple M n2 n3 n4 k).2.2)
            i.1 i.2 * lam (endPos i.1 i.2) := by
  have hM : 0 < M := (Nat.zero_le i.2.val).trans_lt i.2.isLt
  have h := avg_pathRead_mul M c (E2 := phE M (aliasTriple M n2 n3 n4 k).1)
    (E3 := phE M (aliasTriple M n2 n3 n4 k).2.1) (E4 := phE M (aliasTriple M n2 n3 n4 k).2.2)
    (conj_phE_mul M hM _) (conj_phE_mul M hM _) (conj_phE_mul M hM _) i.1 i.2 lam
  unfold stapledP
  simp only [Matrix.of_apply]
  exact h

end Map

/-! ### The path through the doubled site, and the coarse step at zero amplitude -/

section Ties

theorem walkRead_two {R : Type*} [CommRing R] {X : Type*} [DecidableEq X]
    (nx pv : Fin 4 → X → X) (fc fi : Fin 4 → X → R) (μ : Fin 4) (x : X) (j : Fin 4 × X) :
    walkRead nx pv fc fi [(μ, false), (μ, false)] x 1 j
      = (if j = (μ, x) then 1 else 0) + (if j = (μ, nx μ x) then fc μ x else 0) := by
  simp [walkRead, Pi.single_apply]

/-- `SJ6` (`pathRead_wire0`). THE PATH THROUGH THE DOUBLED SITE READS THE PATH BLOCK MAP. On
the wire with no step out, a stapled path is the two links of the coarse link's direction,
and its reading is the row of root 1514's `pathP`. -/
theorem pathRead_wire0 (M : ℕ) (c : Bool) (n2 n3 n4 : ℕ) (i : Fin 4 × Fin M)
    (j : Idx (2 * M)) (k : Fin 8) (σ : Equiv.Perm (Fin 4)) :
    pathRead M c (phE M (aliasTriple M n2 n3 n4 k).1) (phE M (aliasTriple M n2 n3 n4 k).2.1)
        (phE M (aliasTriple M n2 n3 n4 k).2.2) i.1 i.2 (fun _ ↦ false) σ j
      = pathP M c n2 n3 n4 i (j, k) := by
  obtain ⟨μ, X⟩ := i
  obtain ⟨ρ, y⟩ := j
  have hX := X.isLt
  have hw : stapledWalk μ (fun _ ↦ false) σ = [(μ, false), (μ, false)] := by
    simp [stapledWalk, outList, backList]
  have hd : ∀ ν : Fin 4, ((ρ, y) = (ν, dblPos X)) ↔ (ρ = ν ∧ y.val = 2 * X.val) := by
    intro ν
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Fin.val (congrArg Prod.snd h)⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 (Fin.ext h2)
  have hnv : (nxt0 (dblPos X)).val = 2 * X.val + 1 := by
    change (2 * X.val + 1) % (2 * M) = _
    exact Nat.mod_eq_of_lt (by omega)
  have hn : ∀ ν : Fin 4, ((ρ, y) = (ν, nxt0 (dblPos X))) ↔ (ρ = ν ∧ y.val = 2 * X.val + 1) := by
    intro ν
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, (congrArg Fin.val (congrArg Prod.snd h)).trans hnv⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1 (Fin.ext (h2.trans hnv.symm))
  have hall : ∀ ν : Fin 4, ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by decide
  unfold pathRead phE
  dsimp only
  rw [hw, walkRead_two]
  unfold pathP
  simp only [Matrix.of_apply]
  rcases hall μ with rfl | rfl | rfl | rfl
  · -- the direction 0
    have hne : ¬ ((dblPos X).val + 1 = 2 * M) := by
      change ¬ (2 * X.val + 1 = 2 * M)
      omega
    have hbd : bd (dblPos X) = 1 := by
      simp only [bd, bdSign, hne, ↓reduceIte]
    have hinx : inx (0 : Fin 4) (dblPos X) = nxt0 (dblPos X) := rfl
    rw [hinx, adjFac_zero, hbd]
    simp only [hd, hn]
    by_cases hρ : ρ = 0
    · subst hρ
      by_cases h1 : y.val = 2 * X.val
      · simp [h1]
      · by_cases h2 : y.val = 2 * X.val + 1
        · simp [h2]
        · simp [h1, h2]
    · have hρ' : ¬ ((0 : Fin 4) = ρ) := fun h ↦ hρ h.symm
      simp [hρ, hρ']
  · -- the direction 1
    have hinx : inx (1 : Fin 4) (dblPos X) = dblPos X := rfl
    have hF : adjFac c true ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 k).1 + 1))
        ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 k).2.1 + 1))
        ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 k).2.2 + 1)) 1 (dblPos X)
        = jexp (complexPhases (2 * M))
            ((complexPhases (2 * M)).e (2 * (aliasTriple M n2 n3 n4 k).1 + 1)) true
            (if c then cos2 (complexPhases (2 * M)) (2 * X.val) else 0) := by
      cases c
      · rw [adjFac_one_neutral]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (jexp_zero _ true).symm
      · rw [adjFac_one_charged]
        simp only [↓reduceIte]
        rfl
    rw [hinx, hF]
    simp only [hd]
    by_cases hρ : ρ = 1
    · subst hρ
      by_cases h1 : y.val = 2 * X.val
      · simp [h1]
      · simp [h1]
    · have hρ' : ¬ ((1 : Fin 4) = ρ) := fun h ↦ hρ h.symm
      simp [hρ, hρ']
  · -- the direction 2
    have hinx : inx (2 : Fin 4) (dblPos X) = dblPos X := rfl
    rw [hinx, adjFac_two]
    simp only [hd]
    by_cases hρ : ρ = 2
    · subst hρ
      by_cases h1 : y.val = 2 * X.val
      · simp [h1]
      · simp [h1]
    · have hρ' : ¬ ((2 : Fin 4) = ρ) := fun h ↦ hρ h.symm
      simp [hρ, hρ']
  · -- the direction 3
    have hinx : inx (3 : Fin 4) (dblPos X) = dblPos X := rfl
    rw [hinx, adjFac_three]
    simp only [hd]
    by_cases hρ : ρ = 3
    · subst hρ
      by_cases h1 : y.val = 2 * X.val
      · simp [h1]
      · simp [h1]
    · have hρ' : ¬ ((3 : Fin 4) = ρ) := fun h ↦ hρ h.symm
      simp [hρ, hρ']

theorem pathHalfP_c0 (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (pathHalfP M μ X η σ).c0 = 1 :=
  walkEnd_c0_one _ _ _ _ (hlfFac_c0 true) (hlfFac_c0 false) _ _ _ rfl

theorem pathHalfM_c0 (M : ℕ) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (pathHalfM M μ X η σ).c0 = 1 :=
  walkEnd_c0_one _ _ _ _ (hlfFac_c0 false) (hlfFac_c0 true) _ _ _ rfl

theorem halfMeanP_c0 (M : ℕ) (μ : Fin 4) (X : Fin M) : (halfMeanP M μ X).c0 = 1 :=
  avg_c0 μ _ fun η σ ↦ pathHalfP_c0 M μ X η σ

theorem halfMeanM_c0 (M : ℕ) (μ : Fin 4) (X : Fin M) : (halfMeanM M μ X).c0 = 1 :=
  avg_c0 μ _ fun η σ ↦ pathHalfM_c0 M μ X η σ

/-- `SJ6` (`pathWeight_c0`). At zero amplitude every path has the weight one: the reading
is the mean of the readings of the 192 paths. -/
theorem pathWeight_c0 (M : ℕ) (c : Bool) (μ : Fin 4) (X : Fin M) (η : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) : (pathWeight M c μ X η σ).c0 = 1 := by
  unfold pathWeight
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Jet2.mul_c0, Jet2.add_c0, constHom_c0,
      Jet2.recip, halfMeanP_c0, halfMeanM_c0, pathHalfP_c0, pathHalfM_c0, inv_one, mul_one]
    norm_num
  · simp only [↓reduceIte, Jet2.mul_c0, Jet2.recip, halfMeanM_c0, pathHalfM_c0, inv_one,
      mul_one]

/-- `SJ6` (`coarseStep_c0`). At zero amplitude the coarse step is the transport of the plane
wave along the coarse link. -/
theorem coarseStep_c0 (M : ℕ) (c : Bool) (E2 E3 E4 : ℂ) (μ : Fin 4) (X : Fin M) :
    (coarseStep M c E2 E3 E4 μ X).c0 = (planeEnd M E2 E3 E4 μ X).c0 := by
  unfold coarseStep
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  · simp only [↓reduceIte, Jet2.mul_c0, Jet2.recip, halfMeanP_c0, halfMeanM_c0, inv_one,
      mul_one]

end Ties

/-! ### The telescope of the block step of the stapled reading -/

/-- `SJ7` (`sum_logDetJet2_vecOp_stapledBlock`). THE TELESCOPE OF THE BLOCK STEP WITH THE
READING OF THE STAPLED MAP ON THE VECTOR OPERATOR: the sum of the second-order coefficients
at the eight joined triples is the rung's number plus the coefficient of the coarse
operator. -/
theorem sum_logDetJet2_vecOp_stapledBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∑ k : Fin 8, logDetJet2 (vecOp (complexPhases (2 * M)) (2 * M) c s
        (aliasTriple M n2 n3 n4 k).1 (aliasTriple M n2 n3 n4 k).2.1
        (aliasTriple M n2 n3 n4 k).2.2)
      = logDetJet2 ((Matrix.blockDiagonal fun k ↦
            vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
              (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
          + constHom ((a : ℝ) : ℂ)
            • (jetAdjoint (stapledP M c n2 n3 n4) * stapledP M c n2 n3 n4))
        + logDetJet2 (constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
            - constHom (((a : ℝ) : ℂ) ^ 2)
              • (stapledP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                    vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                      (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
                  + constHom ((a : ℝ) : ℂ)
                    • (jetAdjoint (stapledP M c n2 n3 n4) * stapledP M c n2 n3 n4))⁻¹
                * jetAdjoint (stapledP M c n2 n3 n4))) :=
  sum_logDetJet2_vecOp_eq_telescope (2 * M) (by omega) c s (aliasTriple M n2 n3 n4)
    (stapledP M c n2 n3 n4) (jetAdjoint (stapledP M c n2 n3 n4)) ha (map_c0_jetAdjoint _)

/-- `SJ7` (`posRe_coarse_vecOp_stapledBlock`). After the block step with the reading of the
stapled map on the vector operator the coarse fluctuations are left with an operator of
positive real form at zero amplitude. -/
theorem posRe_coarse_vecOp_stapledBlock (M : ℕ) (hM : 2 ≤ M) (c s : Bool) (n2 n3 n4 : ℕ)
    {a : ℝ} (ha : 0 < a) :
    PosRe ((constHom ((a : ℝ) : ℂ) • (1 : Matrix (Fin 4 × Fin M) (Fin 4 × Fin M) (Jet2 ℂ))
        - constHom (((a : ℝ) : ℂ) ^ 2)
          • (stapledP M c n2 n3 n4 * ((Matrix.blockDiagonal fun k ↦
                vecOp (complexPhases (2 * M)) (2 * M) c s (aliasTriple M n2 n3 n4 k).1
                  (aliasTriple M n2 n3 n4 k).2.1 (aliasTriple M n2 n3 n4 k).2.2)
              + constHom ((a : ℝ) : ℂ)
                • (jetAdjoint (stapledP M c n2 n3 n4) * stapledP M c n2 n3 n4))⁻¹
            * jetAdjoint (stapledP M c n2 n3 n4))).map Jet2.c0) :=
  posRe_coarse_of_posRe _ (stapledP M c n2 n3 n4) (jetAdjoint (stapledP M c n2 n3 n4)) ha
    (map_c0_jetAdjoint _)
    (posRe_blockDiagonal_vecOp_c0 (2 * M) (by omega) c s (aliasTriple M n2 n3 n4))

end Aperanton.StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D
