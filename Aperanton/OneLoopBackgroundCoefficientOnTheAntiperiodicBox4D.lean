/-
  Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
  The one-loop coefficient of the SU(2) Wilson fluctuation determinant in an abelian background on
  the antiperiodic box: the operators as local terms, the reading from the 2-jets of the
  operators, its exact value at side 4, `−30353/25088`, the determinants behind it, its Fourier
  form at every side `N ≥ 3` (the lattice momentum sum with its selection rule), its neutral
  part, `−1/4` at every even side, its additivity along a block decomposition, and its charged
  part in closed form at every even side: the Ward form that carries the factor `p̂²`, the six
  terms of the charged part, and the closed form of the Ward sum.
-/
import Aperanton.CasimirFactorOfTheOneLoopDeterminantDifference4D

set_option linter.style.header false

/-!
# The one-loop coefficient of Wilson's determinant in an abelian background on the antiperiodic box

## What it binds

The scalar of the two-vertex expansion of a Gaussian fluctuation determinant,
`(1/2) Tr(H₀⁻¹ L₂) − (1/4) Tr((H₀⁻¹ L₁)²)` (root 586, and the Casimir factor of root 1246), and
the operators of the one-loop instrument of III
(`STDLIB/build/aperanton/unb_oneloop/oneloop_bg.c`, a port of
`STDLIB/scripts/aperanton_oneloop_bg.awk`): the quadratic fluctuation operators of the SU(2)
Wilson action on an `N⁴` lattice around the abelian background `a₂(x) = ε cos(2π x₁/N)`, in
background Feynman gauge, the fluctuations antiperiodic in all four directions and
Fourier-transformed in the directions 2, 3, 4.

## What it proves

* THE OPERATORS AS LOCAL TERMS. An operator is a family of terms at the sites of direction 1; a
  term is a weight and two stencils (`Term`, `Stencil`), a stencil a list of (direction, shift,
  coefficient), and the term contributes `w · conj(st₁[a]) · st₂[b]` to the sesquilinear form.
  The instrument's plaquette, gauge-fixing and magnetic-moment terms are `vecTerms` and
  `ghTerms`, the operators `vecOp` and `ghOp` are matrices of 2-jets (`Jet2`) in the amplitude
  `η = ε/8`, over any commutative ring that carries the phases `e m = exp(iπ m/N)`, the unit `i`
  and the conjugation (`Phases`). A ring homomorphism that carries the phases carries the
  operators (`opMat_map`, `vecOp_map`, `ghOp_map`).
* `logDetJet2` is the coefficient of `η²` in `log det (M₀ + η M₁ + η² M₂)`,
  `Tr(M₀⁻¹ M₂) − (1/2) Tr((M₀⁻¹ M₁)²)`; half of it is the scalar of the two-vertex expansion
  (`half_logDetJet2_jetMatrix`), so the Casimir factor of the one-loop determinant difference is
  restated with it (`oneLoop_logDet_difference_sub_half_logDetJet2_le`). A fraction-free
  certificate of an inverse gives the coefficient without a division
  (`logDetJet2_map_of_scaledInverse`, `logDetJet2_map_of_blockScaledInverse`).
* `oneLoopBackgroundShift N` is the instrument's reading in its exact form, at every side:
  `(1/(4 N⁴ p̂²)) Re Σ [c₂(charged vector) − 2 c₂(ghost) + (1/2) c₂(neutral vector)]`,
  `p̂² = 2 − 2 cos(2π/N)`, the sum over the instrument's weighted momentum triples.
* AT SIDE 4 THE KERNEL EVALUATES IT (`oneLoopBackgroundShift_four`):
  `oneLoopBackgroundShift 4 = −30353/25088 = −1.2098612…`, the three sums being
  `−98132/49`, `−904/49` and `−1024` (`oneLoopVecSum_four`, `oneLoopGhSum_four`,
  `oneLoopNeuSum_four`); the instrument's run at side 4 reads `−1.209861`. The operators at
  side 4 live in `ℤ[ζ₈]` (`Side4.Z8`, four integers, the phases monomials), the inverse of the
  free operator is carried as `M₀ (1 ⊗ Ã) = D · 1` with an integer `D`, and the kernel checks
  the certificates and the three integer numerators by `decide`.
* THE DETERMINANTS (`det_jet`, `jetLog2_det`, `oneLoopBackgroundShift_eq_detReading`,
  `oneLoopDetReading_four`, `Side4.vec_det_c1`). In the ring of jets
  `det M = det M₀ · (1, Tr X₁, Tr X₂ + (1/2)(Tr X₁)² − (1/2) Tr(X₁²))`, `X_i = M₀⁻¹ M_i`, so the
  second coefficient of the formal logarithm of the determinant is `logDetJet2 M`, and the
  reading is a statement about the determinants of the instrument's operators; at side 4 the
  first coefficient of each determinant vanishes at every momentum triple.
* THE FOURIER FORM (`pair_opMat`, `Phases.Law`, `Phases.Law.sum_e`, `Phases.Law.evL_pw`,
  `Phases.Law.pair_pw_c0`, `Phases.Law.pair_pw_c1`, `Phases.Law.pair_pw_c2`,
  `logDetJet2_of_eigenbasis`, `Phases.Law.logDetJet2_opMat`). The operator is the sesquilinear
  form of its terms; a shift acts on an antiperiodic plane wave by a phase, the sign of the
  boundary being absorbed; the sums over the sites are the orthogonality of the roots of unity.
  So between two plane waves the operator at zero amplitude is diagonal, with the free
  propagator's denominator `lamOf` (the Feynman-gauge identity on symbols,
  `Phases.Law.vecTerms_feynman`), ITS FIRST ORDER JOINS A MOMENTUM ONLY TO ITS TWO NEIGHBOURS
  (`vtx1`, the selection rule `k → k ± p`), and its second order on the diagonal is `vtx0`. In
  the plane-wave basis the second-order coefficient of `log det` is `momLog`: the diagonal
  vertex over the propagator, minus half the two first-order vertices over two propagators.
* THE READING AS THE LATTICE MOMENTUM SUM AT EVERY SIDE
  (`oneLoopBackgroundShift_eq_momentumShift`): for every `N ≥ 3`,
  `oneLoopBackgroundShift N = oneLoopMomentumShift N`. At side 4 the momentum sum is
  `−30353/25088` (`oneLoopMomentumShift_four`): two definitions of one number.
* THE DETERMINANTS AT EVERY SIDE (`vecOp_det_c0_ne_zero`, `ghOp_det_c0_ne_zero`,
  `oneLoopBackgroundShift_eq_detReading_of_three_le`, `vecOp_det_c1`, `ghOp_det_c1`). At every
  side `N ≥ 3` the free operators are invertible at every momentum triple, the propagator
  having no pole, so the reading is the reading from the determinants with no hypothesis; and
  by the selection rule the first order has no diagonal in the plane-wave basis
  (`Phases.Law.trace_first_opMat`), so no determinant has a first order in the amplitude.
* THE NEUTRAL PART IS `−1/4` AT EVERY EVEN SIDE (`neutral_momLog`, `momVec_neutral`,
  `weightedTriples_sum`, `sum_neuTerm`, `oneLoopNeuSum_even`, `oneLoopNeutralPart_even`,
  `oneLoopBackgroundShift_even`). The neutral vector operator has no first-order vertex, and
  its second-order vertex is `−4 p̂²` times the two curls of the `(1, 2)` plaquette, so its
  coefficient at a momentum triple is `−4 p̂² Σ_q (k̂₁² + k̂₂²)/k̂²`, `p̂² = 2 − 2 cos(2π/N)`.
  The instrument's weighted triples are an eighth of the momentum box, and by the exchange
  of the pairs of directions `(1, 2)` and `(3, 4)` the sum over the box of
  `(k̂₁² + k̂₂²)/k̂²` is `N⁴/2`. So at every even side `N ≥ 4` the neutral sum is `−2 N⁴ p̂²`
  (the kernel's `−1024` at side 4), the neutral part of the reading is `−1/4`, and the
  reading is its charged part minus a quarter; at side 4 the charged part is `−24081/25088`
  (`oneLoopChargedPart_four`).
* THE ADDITIVITY ALONG A BLOCK DECOMPOSITION (`Jet2.isUnit_of_c0_ne_zero`, `jetLog2_mul`,
  `det_fromBlocks_jet`, `logDetJet2_fromBlocks`, `logDetJet2_of_blocks`,
  `momVec_eq_block_add_schur`, `momGh_eq_block_add_schur`). A jet whose value at zero is not
  zero is a unit, so a matrix of jets that is invertible at zero amplitude is invertible in
  the ring of jets, and the determinant of a matrix in two blocks is the determinant of the
  first block times that of the Schur complement. The formal logarithm is additive on
  products: THE SECOND-ORDER COEFFICIENT OF THE WHOLE IS THE COEFFICIENT OF THE FINE BLOCK
  PLUS THE COEFFICIENT OF THE OPERATOR THE COARSE PART IS LEFT WITH, for every splitting of
  the index set whose fine block is invertible at zero amplitude; so it is for the momentum
  form of the instrument's operators at every side `N ≥ 3`.
* THE CHARGED PART IN CLOSED FORM AT EVERY EVEN SIDE (`momLog_eq_neighbour`, `gh_momLog`,
  `vec_trace_vtx0`, `vec_trace_up_dn`, `vec_momLog`, `momVec_charged`, `momGh_closed`,
  `oneLoopChargedPart_closed`). On a box of side `N ≥ 3` the selection rule collapses the
  double sum of `momLog` to the neighbouring momenta: the traced second-order vertex over the
  propagator, minus the traced product of the up-vertex and the down-vertex over the two
  neighbouring propagators. For the ghost the two traces are `32 cos k₂` and `64 sin² k₂`, in
  the jets of `η = ε/8`. For the charged vector operator with its magnetic-moment terms they
  are `128 cos k₂ − p̂² (16 + 8 cos k₂ − 8 cos k₁)` and `256 sin² k₂ + p̂² Ξ`,
  `Ξ = 16 cos² k₂ + 32 cos k₂ + 24 − 8 cos(k₁ + k₁⁺) + 16 (1 + cos k₂)(cos k₁ + cos k₁⁺)`,
  `k₁⁺ = k₁ + p` (`chTadR`, `chXiR`, `chBubR`): four times the ghost's, the orbital part, plus
  terms with the factor `p̂²`, of which `Ξ`, `128` at small momenta, is the magnetic moment's.
  The symbols behind them are identities of a ring with `i² = −1` and `conj i = −i`
  (`Phases.ImLaw`, `vec_c1_10`, `vec_c2_10`); the unit modulus of the phases enters at the
  trace alone. So AT EVERY EVEN SIDE `N = 2M ≥ 4` THE CHARGED PART OF THE READING IS THE
  NORMALISATION TIMES A REAL SUM OVER THE WHOLE ANTIPERIODIC MOMENTUM BOX (`vecR`, `ghR`).
* THE WARD FORM (`sum_inv_lamR_mul_succ`, `sum_charged_eq_ward_add_red`,
  `oneLoopChargedPart_ward`). The background's momentum is one step of the momentum grid of
  direction 1, so a sum over that direction is unchanged by the shift, and
  `Σ 1/(k̂² (k+p)^²) = Σ 1/k̂⁴ − p̂² Σ (1 − cos(k₁ + k₁⁺))/(k̂² (k+p)^²)²`. With it THE
  CHARGED PART IS `(64 W + p̂² R)/(4 N⁴ p̂²)`: `W` the Ward sum (`wardSum`), the sum over the
  box of `cos k₂/k̂² − 2 sin² k₂/k̂⁴`, which is the derivative in `k₂` of `sin k₂/k̂²`, and
  `R` the remainder sum (`redSum`), the sum over the box of
  `128 sin² k₂ (1 − cos(k₁ + k₁⁺))/(k̂² (k+p)^²)² − 16/k̂² − Ξ/(k̂² (k+p)^²)`.
* THE SIX TERMS OF THE CHARGED PART (`sn`, `two_sn_mul_sn_succ`, `inv_lamR_mul_succ`,
  `chXiR_add_xiPrev`, `sum_red_eq`, `redSum_eq`, `oneLoopChargedPart_eq_six_terms`). The same
  shift is used twice more, on `sin² k₁/k̂⁸` and on `Ξ/k̂⁴`, with
  `2 sin k₁ sin k₁⁺ = cos p − cos(k₁ + k₁⁺)` and with half the sum of `Ξ` at the two neighbours,
  `Ξ₀ + p̂² (4 cos 2k₁ − 8 (1 + cos k₂) cos k₁)`, `Ξ₀` the value of `Ξ` at `p = 0` (`xi0`). At
  every even side `N ≥ 4`: `oneLoopChargedPart N = wardT N + freeT N + redT1 N + redT2 N +
  redT3 N + redT4 N`, with `wardT = 16 W/(N⁴ p̂²)`; `freeT`, the term without the background,
  a quarter of the mean over the box of `256 sin² k₁ sin² k₂/k̂⁸ − 16/k̂² − Ξ₀/k̂⁴`; three terms
  with the factor `p̂²`, the means of `64 sin² k₂/(k̂² (k+p)^²)²`, of
  `−(4 cos 2k₁ − 8 (1 + cos k₂) cos k₁)/k̂⁴` and of `Ξ (1 − cos(k₁ + k₁⁺))/(k̂² (k+p)^²)²`; and
  the term of the squared difference, `−32` times the mean of
  `sin² k₂ (sin k₁/k̂⁴ − sin k₁⁺/(k+p)^⁴)²`.
* THE WARD SUM IN CLOSED FORM (`sum_phase_pow`, `sum_ward_complex`, `ward_term_re`, `rhoOf`,
  `wardRho`, `ward_inner`, `wardSum_closed`). With `ρ` the root in `(0, 1)` of
  `ρ + 1/ρ = 2 + k̂₁² + k̂₃² + k̂₄²` and `z` the phase of `k₂`, the summand of the Ward sum is the
  real part of `ρ z/(1 − ρ z)²`; since `z^N = −1`, `1/(1 − ρ z)` is a finite geometric sum over
  `1 + ρ^N`, and the sum over the antiperiodic momenta of a power of the phase vanishes unless
  `N` divides the exponent. So THE SUM OVER `k₂` OF THE DERIVATIVE OF `sin k₂/k̂²` IS
  `−N² ρ^N/(1 + ρ^N)²` AT EVERY TRIPLE OF THE OTHER MOMENTA, and the Ward sum is `−N²` times
  the sum of `ρ^N/(1 + ρ^N)²` over those triples: the curvature of the potential of a constant
  background on the antiperiodic box, exponentially small in the side times the transverse
  momentum.

## Its strength

The Fourier form is an identity at every side `N ≥ 3`, over the complex numbers; behind it,
`Phases.Law.logDetJet2_opMat` holds in every field with the laws of the phases in which `N` is
not zero, for every family of terms whose symbols depend on the background values as the
instrument's do (`IsQuad`, closed under sums, products and the conjugation, `IsQuad.mul`).
The vertices of the momentum sum are the symbols of the instrument's terms at the background
values `(1, 0)`, `(0, 1)`, `(1, 1)`, polynomials in the phases of the momenta. The closed form
of the charged part, its Ward form, its six terms and the closed form of the Ward sum are
identities at every even side `N ≥ 4`. The law of the reading in the side (a doubling of the
side moves it by `(11/(3π²)) log 2` up to a remainder that falls with the side) is a statement
about the six terms: on the small momenta the summand of `freeT` is a quarter of
`256 k₁² k₂²/|k|⁸ − 128/|k|⁴`, of angular mean `−352/3`, and a quarter of that mean over `8π²`
is the `−11/(3π²)` of the law; the other five terms converge as the side grows. The jets are
formal: a determinant at a finite amplitude is the subject of root 1246.
-/

set_option autoImplicit false

namespace Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D

open Matrix Finset
open scoped Kronecker
open Aperanton.BalabanMultiscaleDescent4D
open Aperanton.CasimirFactorOfTheOneLoopDeterminantDifference4D

/-! ### Jets of second order -/

/-- A 2-jet in the amplitude of the background: `c0 + c1 η + c2 η²` modulo `η³`. -/
@[ext]
structure Jet2 (R : Type*) where
  /-- the value at amplitude zero -/
  c0 : R
  /-- the coefficient of the first order -/
  c1 : R
  /-- the coefficient of the second order -/
  c2 : R
deriving DecidableEq

namespace Jet2

variable {R S : Type*} [CommRing R] [CommRing S]

instance : Zero (Jet2 R) := ⟨⟨0, 0, 0⟩⟩
instance : One (Jet2 R) := ⟨⟨1, 0, 0⟩⟩
instance : Add (Jet2 R) := ⟨fun u v ↦ ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩⟩
instance : Neg (Jet2 R) := ⟨fun u ↦ ⟨-u.c0, -u.c1, -u.c2⟩⟩
instance : Mul (Jet2 R) :=
  ⟨fun u v ↦ ⟨u.c0 * v.c0, u.c0 * v.c1 + u.c1 * v.c0, u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0⟩⟩

@[simp] theorem zero_c0 : (0 : Jet2 R).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Jet2 R).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Jet2 R).c2 = 0 := rfl
@[simp] theorem one_c0 : (1 : Jet2 R).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Jet2 R).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Jet2 R).c2 = 0 := rfl
@[simp] theorem add_c0 (u v : Jet2 R) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] theorem add_c1 (u v : Jet2 R) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] theorem add_c2 (u v : Jet2 R) : (u + v).c2 = u.c2 + v.c2 := rfl
@[simp] theorem neg_c0 (u : Jet2 R) : (-u).c0 = -u.c0 := rfl
@[simp] theorem neg_c1 (u : Jet2 R) : (-u).c1 = -u.c1 := rfl
@[simp] theorem neg_c2 (u : Jet2 R) : (-u).c2 = -u.c2 := rfl
@[simp] theorem mul_c0 (u v : Jet2 R) : (u * v).c0 = u.c0 * v.c0 := rfl
@[simp] theorem mul_c1 (u v : Jet2 R) : (u * v).c1 = u.c0 * v.c1 + u.c1 * v.c0 := rfl
@[simp] theorem mul_c2 (u v : Jet2 R) :
    (u * v).c2 = u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0 := rfl

/-- The 2-jets over a commutative ring form a commutative ring (`R[η]/(η³)`). -/
instance : CommRing (Jet2 R) where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add u := by ext <;> simp
  add_zero u := by ext <;> simp
  add_comm u v := by ext <;> simp [add_comm]
  neg_add_cancel u := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  left_distrib u v w := by ext <;> simp <;> ring
  right_distrib u v w := by ext <;> simp <;> ring
  zero_mul u := by ext <;> simp
  mul_zero u := by ext <;> simp
  mul_comm u v := by ext <;> simp <;> ring

/-- The constant jet. -/
def C (r : R) : Jet2 R := ⟨r, 0, 0⟩

/-- A ring homomorphism acts on jets coefficient by coefficient. -/
def map (f : R →+* S) : Jet2 R →+* Jet2 S where
  toFun u := ⟨f u.c0, f u.c1, f u.c2⟩
  map_one' := by ext <;> simp
  map_mul' u v := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' u v := by ext <;> simp

@[simp] theorem map_c0 (f : R →+* S) (u : Jet2 R) : (map f u).c0 = f u.c0 := rfl
@[simp] theorem map_c1 (f : R →+* S) (u : Jet2 R) : (map f u).c1 = f u.c1 := rfl
@[simp] theorem map_c2 (f : R →+* S) (u : Jet2 R) : (map f u).c2 = f u.c2 := rfl
@[simp] theorem map_mk (f : R →+* S) (a b c : R) : map f ⟨a, b, c⟩ = ⟨f a, f b, f c⟩ := rfl
@[simp] theorem map_C (f : R →+* S) (r : R) : map f (C r) = C (f r) := by
  ext <;> simp [C]

end Jet2

namespace Jet2

variable {R : Type*} [CommRing R]

@[simp] theorem C_c0 (r : R) : (C r).c0 = r := rfl
@[simp] theorem C_c1 (r : R) : (C r).c1 = 0 := rfl
@[simp] theorem C_c2 (r : R) : (C r).c2 = 0 := rfl

theorem C_mul (a b : R) : C (a * b) = C a * C b := by
  ext <;> simp

@[simp] theorem sub_c0 (u v : Jet2 R) : (u - v).c0 = u.c0 - v.c0 := by
  rw [sub_eq_add_neg, add_c0, neg_c0, ← sub_eq_add_neg]

@[simp] theorem sub_c1 (u v : Jet2 R) : (u - v).c1 = u.c1 - v.c1 := by
  rw [sub_eq_add_neg, add_c1, neg_c1, ← sub_eq_add_neg]

@[simp] theorem sub_c2 (u v : Jet2 R) : (u - v).c2 = u.c2 - v.c2 := by
  rw [sub_eq_add_neg, add_c2, neg_c2, ← sub_eq_add_neg]

/-- The value at amplitude zero, as an additive homomorphism. -/
def c0Add : Jet2 R →+ R where
  toFun u := u.c0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The first coefficient, as an additive homomorphism. -/
def c1Add : Jet2 R →+ R where
  toFun u := u.c1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The second coefficient, as an additive homomorphism. -/
def c2Add : Jet2 R →+ R where
  toFun u := u.c2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_c0 {ι : Type*} (s : Finset ι) (g : ι → Jet2 R) :
    (∑ i ∈ s, g i).c0 = ∑ i ∈ s, (g i).c0 := map_sum c0Add g s

theorem sum_c1 {ι : Type*} (s : Finset ι) (g : ι → Jet2 R) :
    (∑ i ∈ s, g i).c1 = ∑ i ∈ s, (g i).c1 := map_sum c1Add g s

theorem sum_c2 {ι : Type*} (s : Finset ι) (g : ι → Jet2 R) :
    (∑ i ∈ s, g i).c2 = ∑ i ∈ s, (g i).c2 := map_sum c2Add g s

theorem list_sum_c0 {α : Type*} (L : List α) (g : α → Jet2 R) :
    (L.map g).sum.c0 = (L.map fun a ↦ (g a).c0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem list_sum_c1 {α : Type*} (L : List α) (g : α → Jet2 R) :
    (L.map g).sum.c1 = (L.map fun a ↦ (g a).c1).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

theorem list_sum_c2 {α : Type*} (L : List α) (g : α → Jet2 R) :
    (L.map g).sum.c2 = (L.map fun a ↦ (g a).c2).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

end Jet2

/-! ### The phases and the operators of the instrument, over any commutative ring -/

/-- The phase data of a box in a commutative ring: `e m` stands for `exp(iπ m/N)`, `ii` for the
imaginary unit, `cj` for complex conjugation. -/
structure Phases (R : Type*) [CommRing R] where
  /-- `e m` stands for `exp(iπ m/N)` -/
  e : ℕ → R
  /-- the imaginary unit -/
  ii : R
  /-- complex conjugation -/
  cj : R →+* R

/-- A ring homomorphism that carries one phase datum to another. -/
structure Phases.Compat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (D : Phases R) (D' : Phases S) : Prop where
  /-- the phases correspond -/
  e : ∀ m, f (D.e m) = D'.e m
  /-- the imaginary units correspond -/
  ii : f D.ii = D'.ii
  /-- the conjugations correspond -/
  cj : ∀ r, f (D.cj r) = D'.cj (f r)

section Generic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The doubled cosine `2 cos(2πx/N)` of the background, from the phases. -/
def cos2 (D : Phases R) (x : ℕ) : R := D.e (2 * x) + D.cj (D.e (2 * x))

/-- `x + x`. -/
def dbl (x : R) : R := x + x

/-- The jet, in `η = ε/8`, of `ph · exp(± i ε c/2)` for a doubled cosine `c`:
`ph · (1, ± 4 i c, −8 c²)`; `minus` chooses the sign `−`. -/
def jexp (D : Phases R) (ph : R) (minus : Bool) (c : R) : Jet2 R :=
  ⟨ph, if minus then -dbl (dbl (D.ii * c * ph)) else dbl (dbl (D.ii * c * ph)),
    -dbl (dbl (dbl (c * c * ph)))⟩

/-- The six ordered pairs of four entries. -/
def pairs4 {α : Type*} (q0 q1 q2 q3 : α) : List (α × α) :=
  [(q0, q1), (q0, q2), (q0, q3), (q1, q2), (q1, q3), (q2, q3)]

/-- A shift along direction 1: one site back, none, one site forward. -/
inductive Shift
  | back
  | here
  | fwd
  deriving DecidableEq

/-- The site reached from the site `x` of the chain of `N` sites by a shift. -/
def mv (N x : ℕ) : Shift → ℕ
  | .back => (x + N - 1) % N
  | .here => x
  | .fwd => (x + 1) % N

/-- The sign a shift from the site `x` picks up at the antiperiodic boundary. -/
def bdSign (N x : ℕ) : Shift → Jet2 R
  | .back => if x = 0 then -1 else 1
  | .here => 1
  | .fwd => if x + 1 = N then -1 else 1

/-- A linear functional of the field near a site: a list of (direction, shift, coefficient). -/
abbrev Stencil (K : ℕ) (R : Type*) := List (Fin K × Shift × Jet2 R)

/-- A term of a sesquilinear form: a weight and two stencils, `w · conj(st₁[a]) · st₂[b]`. -/
abbrev Term (K : ℕ) (R : Type*) := Jet2 R × Stencil K R × Stencil K R

/-- The coefficient with which a stencil at the site `x` reads the field at `(μ, y)`. -/
def coefAt {K : ℕ} (N : ℕ) (st : Stencil K R) (x : ℕ) (μ : Fin K) (y : ℕ) : Jet2 R :=
  ((st.filter fun e ↦ e.1 = μ ∧ mv N x e.2.1 = y).map fun e ↦ bdSign N x e.2.1 * e.2.2).sum

/-- The entry `((μ, y), (ν, z))` of one term at the site `x`, in the form the kernel
evaluates: the products are formed only where both stencils touch the entry. -/
def termEntry {K : ℕ} (D : Phases R) (N : ℕ) (t : Term K R) (x : ℕ) (μ : Fin K) (y : ℕ)
    (ν : Fin K) (z : ℕ) : Jet2 R :=
  ((t.2.1.filter fun a ↦ a.1 = μ ∧ mv N x a.2.1 = y).map fun a ↦
    ((t.2.2.filter fun b ↦ b.1 = ν ∧ mv N x b.2.1 = z).map fun b ↦
      t.1 * Jet2.map D.cj (bdSign N x a.2.1 * a.2.2) * (bdSign N x b.2.1 * b.2.2)).sum).sum

/-- The entry of a term is its weight times the conjugate coefficient of the first stencil
times the coefficient of the second. -/
theorem termEntry_eq {K : ℕ} (D : Phases R) (N : ℕ) (t : Term K R) (x : ℕ) (μ : Fin K)
    (y : ℕ) (ν : Fin K) (z : ℕ) :
    termEntry D N t x μ y ν z =
      t.1 * Jet2.map D.cj (coefAt N t.2.1 x μ y) * coefAt N t.2.2 x ν z := by
  simp only [termEntry, coefAt, List.sum_map_mul_left, List.sum_map_mul_right, map_list_sum,
    List.map_map, Function.comp_def]

/-- The entry of the operator of a family of terms: the sum over the sites and the terms. -/
def opEntry {K : ℕ} (D : Phases R) (N : ℕ) (terms : ℕ → List (Term K R)) (μ : Fin K) (y : ℕ)
    (ν : Fin K) (z : ℕ) : Jet2 R :=
  ((List.range N).map fun x ↦ ((terms x).map fun t ↦ termEntry D N t x μ y ν z).sum).sum

/-- The list `[g k, g (k + 1), …, g (k + n − 1)]`. -/
def tabFrom {α : Type*} (g : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | n + 1, k => g k :: tabFrom g n (k + 1)

/-- The entry `i` of a list, a default past its end. -/
def nthD {α : Type*} (z : α) : List α → ℕ → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthD z l i

theorem nthD_tabFrom {α : Type*} (g : ℕ → α) (z : α) :
    ∀ n k i : ℕ, i < n → nthD z (tabFrom g n k) i = g (k + i)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, 0, _ => by simp [tabFrom, nthD]
  | n + 1, k, i + 1, h => by
    simp only [tabFrom, nthD]
    rw [nthD_tabFrom g z n (k + 1) i (Nat.lt_of_succ_lt_succ h)]
    congr 1
    omega

/-- A table of the values `g a b`, `a, b < n`, and its entry `(i, j)`: the kernel evaluates
each entry of an operator once. -/
def tab2 {α : Type*} (n : ℕ) (g : ℕ → ℕ → α) (z : α) (i j : ℕ) : α :=
  nthD z (nthD [] (tabFrom (fun a ↦ tabFrom (fun b ↦ g a b) n 0) n 0) i) j

theorem tab2_eq {α : Type*} (n : ℕ) (g : ℕ → ℕ → α) (z : α) {i j : ℕ} (hi : i < n)
    (hj : j < n) : tab2 n g z i j = g i j := by
  unfold tab2
  rw [nthD_tabFrom _ _ n 0 i hi, nthD_tabFrom _ _ n 0 j hj, Nat.zero_add, Nat.zero_add]

/-- The place of the index `(μ, x)` in a table. -/
def code {K N : ℕ} (i : Fin K × Fin N) : ℕ := i.1.val + K * i.2.val

theorem code_lt {K N : ℕ} (i : Fin K × Fin N) : code i < K * N := by
  have h2 : i.2.val + 1 ≤ N := i.2.isLt
  calc code i < K + K * i.2.val := Nat.add_lt_add_right i.1.isLt _
    _ = K * (i.2.val + 1) := by ring
    _ ≤ K * N := Nat.mul_le_mul_left K h2

/-- The direction read off a place. -/
def dirOf (K : ℕ) (hK : 0 < K) (a : ℕ) : Fin K := ⟨a % K, Nat.mod_lt a hK⟩

theorem dirOf_code {K N : ℕ} (hK : 0 < K) (i : Fin K × Fin N) : dirOf K hK (code i) = i.1 := by
  apply Fin.ext
  simp [dirOf, code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.1.isLt]

theorem code_div {K N : ℕ} (hK : 0 < K) (i : Fin K × Fin N) : code i / K = i.2.val := by
  unfold code
  rw [Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt i.1.isLt, Nat.zero_add]

/-- The operator of a family of terms as a matrix of jets, its entries through a table. -/
def opMat {K : ℕ} (D : Phases R) (N : ℕ) (hK : 0 < K) (terms : ℕ → List (Term K R)) :
    Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R) :=
  Matrix.of fun i j ↦ tab2 (K * N)
    (fun a b ↦ opEntry D N terms (dirOf K hK a) (a / K) (dirOf K hK b) (b / K)) 0
    (code i) (code j)

theorem opMat_apply {K : ℕ} (D : Phases R) (N : ℕ) (hK : 0 < K)
    (terms : ℕ → List (Term K R)) (i j : Fin K × Fin N) :
    opMat D N hK terms i j = opEntry D N terms i.1 i.2.val j.1 j.2.val := by
  unfold opMat
  rw [Matrix.of_apply, tab2_eq _ _ _ (code_lt i) (code_lt j), dirOf_code, dirOf_code,
    code_div hK, code_div hK]

/-! ### The terms of the instrument -/

/-- The first link of the `(1, 2)` plaquette, `a₁(x)`. -/
def stU1 : Stencil 4 R := [(0, .here, 1)]

/-- The second link of the `(1, 2)` plaquette, `a₂(x + 1)`. -/
def stU2 : Stencil 4 R := [(1, .fwd, 1)]

/-- The third link of the `(1, 2)` plaquette, `−E₂ e^{−iα} a₁(x)`. -/
def stU3 (D : Phases R) (E2 a1 : R) : Stencil 4 R := [(0, .here, -jexp D E2 true a1)]

/-- The fourth link of the `(1, 2)` plaquette, `−e^{−iφ} a₂(x)`. -/
def stU4 (D : Phases R) (dc : R) : Stencil 4 R := [(1, .here, -jexp D 1 true dc)]

/-- The covariant curl on the `(1, 2)` plaquette. -/
def stF12 (D : Phases R) (E2 a1 dc : R) : Stencil 4 R :=
  stU1 ++ stU2 ++ stU3 D E2 a1 ++ stU4 D dc

/-- The curl on the `(1, ν)` plaquette, `ν = 3, 4`. -/
def stF1 (ν : Fin 4) (Eν : R) : Stencil 4 R :=
  [(0, .here, 1 - Jet2.C Eν), (ν, .fwd, 1), (ν, .here, -1)]

/-- The covariant curl on the `(2, ν)` plaquette, `ν = 3, 4`. -/
def stF2 (D : Phases R) (ν : Fin 4) (E2 Eν a0 : R) : Stencil 4 R :=
  [(1, .here, 1 - Jet2.C Eν), (ν, .here, jexp D E2 true a0 - 1)]

/-- The curl on the `(3, 4)` plaquette. -/
def stF34 (E3 E4 : R) : Stencil 4 R :=
  [(2, .here, 1 - Jet2.C E4), (3, .here, Jet2.C E3 - 1)]

/-- The gauge-fixing functional, the backward covariant divergence. -/
def stG (D : Phases R) (E2 E3 E4 a0 : R) : Stencil 4 R :=
  [(0, .here, 1), (0, .back, -1), (1, .here, 1 - jexp D (D.cj E2) false a0),
    (2, .here, 1 - Jet2.C (D.cj E3)), (3, .here, 1 - Jet2.C (D.cj E4))]

/-- The magnetic-moment terms of the `(1, 2)` plaquette: for each ordered pair of its four
links, `i s conj(u_p) u_r` and its transpose with the opposite sign. -/
def spinTerms (D : Phases R) (E2 a1 dc d : R) : List (Term 4 R) :=
  (pairs4 (stU1 : Stencil 4 R) stU2 (stU3 D E2 a1) (stU4 D dc)).flatMap fun p ↦
    [(Jet2.C D.ii * ⟨0, dbl d, 0⟩, p.1, p.2), (-(Jet2.C D.ii * ⟨0, dbl d, 0⟩), p.2, p.1)]

/-- The terms of the vector operator at one site. The arguments: the phases `E2, E3, E4` of the
three transverse momenta, the doubled cosines `a0, a1` of the background at the site and at
the next one as the charged field sees them, their difference `dc` likewise, and the
difference `d` that enters the weight of the plaquette and the magnetic-moment terms. In the
instrument's order: the `(1, 2)` plaquette, its magnetic-moment terms, the `(1, ν)` and
`(2, ν)` plaquettes for `ν = 3, 4`, the `(3, 4)` plaquette, the gauge-fixing term. -/
def vecTermsCore (D : Phases R) (spinOn : Bool) (E2 E3 E4 a0 a1 dc d : R) : List (Term 4 R) :=
  [(⟨1, 0, -dbl (d * d)⟩, stF12 D E2 a1 dc, stF12 D E2 a1 dc)]
    ++ (if spinOn then spinTerms D E2 a1 dc d else [])
    ++ [(1, stF1 2 E3, stF1 2 E3), (1, stF1 3 E4, stF1 3 E4),
      (1, stF2 D 2 E2 E3 a0, stF2 D 2 E2 E3 a0), (1, stF2 D 3 E2 E4 a0, stF2 D 3 E2 E4 a0),
      (1, stF34 E3 E4, stF34 E3 E4), (1, stG D E2 E3 E4 a0, stG D E2 E3 E4 a0)]

/-- The terms of the vector operator at a site with the background values `c0` (at the site)
and `c1` (at the next one): `charged` switches the phases of the background on, `spin` the
magnetic-moment terms; the weight of the `(1, 2)` plaquette carries the background in both
cases. -/
def vecTerms (D : Phases R) (charged spin : Bool) (E2 E3 E4 c0 c1 : R) : List (Term 4 R) :=
  vecTermsCore D (charged && spin) E2 E3 E4 (if charged then c0 else 0)
    (if charged then c1 else 0) (if charged then c1 - c0 else 0) (c1 - c0)

/-- The terms of the charged ghost operator `Σ_μ D_μ† D_μ` at a site. -/
def ghTerms (D : Phases R) (E2 E3 E4 c0 : R) : List (Term 1 R) :=
  [(1, [(0, .fwd, 1), (0, .here, -1)], [(0, .fwd, 1), (0, .here, -1)]),
    (1, [(0, .here, jexp D E2 true c0 - 1)], [(0, .here, jexp D E2 true c0 - 1)]),
    (1, [(0, .here, Jet2.C E3 - 1)], [(0, .here, Jet2.C E3 - 1)]),
    (1, [(0, .here, Jet2.C E4 - 1)], [(0, .here, Jet2.C E4 - 1)])]

/-- The index of the vector operator: direction and site of direction 1. -/
abbrev Idx (N : ℕ) := Fin 4 × Fin N

/-- The vector operator of the instrument as a matrix of 2-jets, at the momentum triple
`(n2, n3, n4)`, the momenta `k = (2n + 1)π/N`. -/
def vecOp (D : Phases R) (N : ℕ) (charged spin : Bool) (n2 n3 n4 : ℕ) :
    Matrix (Idx N) (Idx N) (Jet2 R) :=
  opMat D N (by decide : 0 < 4) fun x ↦
    vecTerms D charged spin (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1))
      (cos2 D x) (cos2 D (x + 1))

/-- The ghost operator of the instrument as a matrix of 2-jets. -/
def ghOp (D : Phases R) (N : ℕ) (n2 n3 n4 : ℕ) :
    Matrix (Fin 1 × Fin N) (Fin 1 × Fin N) (Jet2 R) :=
  opMat D N (by decide : 0 < 1) fun x ↦
    ghTerms D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1)) (cos2 D x)

/-! ### A homomorphism that carries the phases carries the operators -/

variable {f : R →+* S} {D : Phases R} {D' : Phases S}

theorem jet_cj_comm (h : Phases.Compat f D D') (u : Jet2 R) :
    Jet2.map f (Jet2.map D.cj u) = Jet2.map D'.cj (Jet2.map f u) := by
  ext <;> simp [h.cj]

theorem cos2_map (h : Phases.Compat f D D') (x : ℕ) : f (cos2 D x) = cos2 D' x := by
  simp [cos2, h.e, h.cj]

theorem jexp_map (h : Phases.Compat f D D') (ph : R) (minus : Bool) (c : R) :
    Jet2.map f (jexp D ph minus c) = jexp D' (f ph) minus (f c) := by
  simp [jexp, dbl, h.ii, apply_ite f]

/-- A stencil carried by a ring homomorphism. -/
def mapStencil {K : ℕ} (f : R →+* S) (st : Stencil K R) : Stencil K S :=
  st.map fun e ↦ (e.1, e.2.1, Jet2.map f e.2.2)

/-- A term carried by a ring homomorphism. -/
def mapTerm {K : ℕ} (f : R →+* S) (t : Term K R) : Term K S :=
  (Jet2.map f t.1, mapStencil f t.2.1, mapStencil f t.2.2)

theorem bdSign_map (f : R →+* S) (N x : ℕ) (s : Shift) :
    Jet2.map f (bdSign N x s) = bdSign N x s := by
  cases s <;> simp [bdSign, apply_ite (Jet2.map f)]

theorem termEntry_map {K : ℕ} (h : Phases.Compat f D D') (N : ℕ) (t : Term K R) (x : ℕ)
    (μ : Fin K) (y : ℕ) (ν : Fin K) (z : ℕ) :
    Jet2.map f (termEntry D N t x μ y ν z) = termEntry D' N (mapTerm f t) x μ y ν z := by
  simp [termEntry, mapTerm, mapStencil, map_list_sum, List.map_map, List.filter_map,
    Function.comp_def, jet_cj_comm h, bdSign_map]

theorem opEntry_map {K : ℕ} (h : Phases.Compat f D D') (N : ℕ) (terms : ℕ → List (Term K R))
    (terms' : ℕ → List (Term K S)) (hT : ∀ x, terms' x = (terms x).map (mapTerm f))
    (μ : Fin K) (y : ℕ) (ν : Fin K) (z : ℕ) :
    Jet2.map f (opEntry D N terms μ y ν z) = opEntry D' N terms' μ y ν z := by
  simp [opEntry, map_list_sum, List.map_map, Function.comp_def, hT, termEntry_map h]

/-- `VO1` (`opMat_map`). A homomorphism that carries the phases and the terms carries the
operator. -/
theorem opMat_map {K : ℕ} (h : Phases.Compat f D D') (N : ℕ) (hK : 0 < K)
    (terms : ℕ → List (Term K R)) (terms' : ℕ → List (Term K S))
    (hT : ∀ x, terms' x = (terms x).map (mapTerm f)) :
    (opMat D N hK terms).map (Jet2.map f) = opMat D' N hK terms' := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply, opMat_apply, opMat_apply, opEntry_map h N terms terms' hT]

theorem vecTerms_map (h : Phases.Compat f D D') (c s : Bool) (E2 E3 E4 c0 c1 : R) :
    (vecTerms D c s E2 E3 E4 c0 c1).map (mapTerm f) =
      vecTerms D' c s (f E2) (f E3) (f E4) (f c0) (f c1) := by
  cases c <;> cases s <;>
    simp [vecTerms, vecTermsCore, spinTerms, pairs4, mapTerm, mapStencil, stF12, stU1, stU2,
      stU3, stU4, stF1, stF2, stF34, stG, jexp_map h, dbl, h.cj, h.ii]

theorem ghTerms_map (h : Phases.Compat f D D') (E2 E3 E4 c0 : R) :
    (ghTerms D E2 E3 E4 c0).map (mapTerm f) = ghTerms D' (f E2) (f E3) (f E4) (f c0) := by
  simp [ghTerms, mapTerm, mapStencil, jexp_map h]

/-- `VO1` (`vecOp_map`). A homomorphism that carries the phases carries the vector operator. -/
theorem vecOp_map (h : Phases.Compat f D D') (N : ℕ) (c s : Bool) (n2 n3 n4 : ℕ) :
    (vecOp D N c s n2 n3 n4).map (Jet2.map f) = vecOp D' N c s n2 n3 n4 :=
  opMat_map h N _ _ _ fun x ↦ by simp only [vecTerms_map h, h.e, cos2_map h]

/-- `VO1` (`ghOp_map`). A homomorphism that carries the phases carries the ghost operator. -/
theorem ghOp_map (h : Phases.Compat f D D') (N : ℕ) (n2 n3 n4 : ℕ) :
    (ghOp D N n2 n3 n4).map (Jet2.map f) = ghOp D' N n2 n3 n4 :=
  opMat_map h N _ _ _ fun x ↦ by simp only [ghTerms_map h, h.e, cos2_map h]

end Generic

/-! ### The second-order coefficient of the logarithm of a determinant -/

/-- The coefficient of `η²` in `log det (M₀ + η M₁ + η² M₂)` for a matrix of 2-jets over a field:
`Tr(M₀⁻¹ M₂) − (1/2) Tr((M₀⁻¹ M₁)²)`. -/
noncomputable def logDetJet2 {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (M : Matrix ι ι (Jet2 F)) : F :=
  trace ((M.map Jet2.c0)⁻¹ * M.map Jet2.c2)
    - (1 / 2) * trace ((M.map Jet2.c0)⁻¹ * M.map Jet2.c1 * ((M.map Jet2.c0)⁻¹ * M.map Jet2.c1))

/-- The matrix of jets with three given coefficient matrices. -/
def jetMatrix {ι : Type*} {F : Type*} (H₀ L₁ L₂ : Matrix ι ι F) : Matrix ι ι (Jet2 F) :=
  Matrix.of fun i j ↦ ⟨H₀ i j, L₁ i j, L₂ i j⟩

/-- `LD1` (`half_logDetJet2_jetMatrix`). Half of the second-order coefficient is the scalar of
the two-vertex expansion, `(1/2) Tr(H₀⁻¹ L₂) − (1/4) Tr((H₀⁻¹ L₁)²)`. -/
theorem half_logDetJet2_jetMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (H₀ L₁ L₂ : Matrix I I ℝ) :
    (1 / 2 : ℝ) * logDetJet2 (jetMatrix H₀ L₁ L₂) =
      (1 / 2 : ℝ) * trace (H₀⁻¹ * L₂) - (1 / 4 : ℝ) * trace ((H₀⁻¹ * L₁) ^ 2) := by
  have h0 : (jetMatrix H₀ L₁ L₂).map Jet2.c0 = H₀ := Matrix.ext fun _ _ ↦ rfl
  have h1 : (jetMatrix H₀ L₁ L₂).map Jet2.c1 = L₁ := Matrix.ext fun _ _ ↦ rfl
  have h2 : (jetMatrix H₀ L₁ L₂).map Jet2.c2 = L₂ := Matrix.ext fun _ _ ↦ rfl
  unfold logDetJet2
  rw [h0, h1, h2, pow_two]
  ring

/-- `LD2` (`oneLoop_logDet_difference_sub_half_logDetJet2_le`). THE CASIMIR FACTOR, RESTATED WITH
THE SECOND-ORDER COEFFICIENT. For a coercive symmetric `H₀`, a skew `L₁`, a symmetric `L₂` and a
skew colour factor `D`, under the hypotheses of root 1246, the one-loop
determinant difference of `H₀ ⊗ 1 + L₁ ⊗ D + L₂ ⊗ D²` is within the cubic remainder of
`(Σ_{j,k} D_jk²) · (1/2) logDetJet2 (H₀, L₁, L₂)`. -/
theorem oneLoop_logDet_difference_sub_half_logDetJet2_le
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (H₀ L₁ L₂ : Matrix I I ℝ) (D : Matrix J J ℝ)
    (hH₀ : H₀.IsHermitian) (hL₁ : L₁ᴴ = -L₁) (hL₂ : L₂.IsHermitian) (hD : Dᴴ = -D)
    {c_lo δ₁ δ₂ : ℝ} (hc_lo : 0 < c_lo) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ + δ₂ ≤ c_lo / 2)
    (hco : ∀ w : I → ℝ, c_lo * (∑ i : I, (w i) ^ 2) ≤ quadFormMat H₀ w)
    (hV₁ : ∀ v : I × J → ℝ,
      |quadFormMat (L₁ ⊗ₖ D) v| ≤ δ₁ * (∑ x : I × J, (v x) ^ 2))
    (hV₂ : ∀ v : I × J → ℝ,
      |quadFormMat (L₂ ⊗ₖ (D * D)) v| ≤ δ₂ * (∑ x : I × J, (v x) ^ 2)) :
    |-(1 / 2 : ℝ) *
          (Real.log (H₀ ⊗ₖ (1 : Matrix J J ℝ) + (L₁ ⊗ₖ D + L₂ ⊗ₖ (D * D))).det -
            Real.log (H₀ ⊗ₖ (1 : Matrix J J ℝ)).det) -
        (∑ j : J, ∑ k : J, (D j k) ^ 2) *
          ((1 / 2 : ℝ) * logDetJet2 (jetMatrix H₀ L₁ L₂))| ≤
      (Fintype.card (I × J) : ℝ) *
        ((2 / 3 : ℝ) * ((δ₁ + δ₂) / c_lo) ^ 3 + (1 / 2 : ℝ) * (δ₁ / c_lo) * (δ₂ / c_lo) +
          (1 / 4 : ℝ) * (δ₂ / c_lo) ^ 2) := by
  rw [half_logDetJet2_jetMatrix]
  exact (oneLoop_logDet_difference_sub_casimir_mul_scalar_le H₀ L₁ L₂ D hH₀ hL₁ hL₂ hD hc_lo
    hδ₁ hδ₂ hδ hco hV₁ hV₂).2.2

/-! ### A fraction-free certificate of the inverse gives the coefficient -/

section Transfer

variable {R : Type*} [CommRing R]

theorem trace_map_ringHom {ι : Type*} [Fintype ι] {S : Type*} [CommRing S] (f : R →+* S)
    (X : Matrix ι ι R) : trace (X.map f) = f (trace X) := by
  simp [Matrix.trace, map_sum]

theorem trace_mul_self_eq {ι : Type*} [Fintype ι] (P : Matrix ι ι R) :
    trace (P * P) = ∑ i, ∑ j, P i j * P j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- The numerator of the second-order coefficient for a scaled inverse `B`, `M₀ B = d · 1`:
`2 d Tr(B M₂) − Tr((B M₁)²)`. -/
def numPlain {ι : Type*} [Fintype ι] (d : R) (B : Matrix ι ι R) (Mk : Matrix ι ι (Jet2 R)) : R :=
  2 * d * trace (B * Mk.map Jet2.c2) - trace (B * Mk.map Jet2.c1 * (B * Mk.map Jet2.c1))

/-- `TR1` (`logDetJet2_map_of_scaledInverse`). If `M₀ B = d · 1` over a ring and `f d ≠ 0` in a
field, the second-order coefficient of the image is `f (2 d Tr(B M₂) − Tr((B M₁)²)) / (2 (f d)²)`:
no division is made in the ring. -/
theorem logDetJet2_map_of_scaledInverse {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [Field F] [CharZero F] (f : R →+* F) (Mk : Matrix ι ι (Jet2 R)) (B : Matrix ι ι R) (d : R)
    (hd : f d ≠ 0)
    (hB : ∀ i j, ∑ w, (Mk i w).c0 * B w j = if i = j then d else 0) :
    logDetJet2 (Mk.map (Jet2.map f)) = f (numPlain d B Mk) / (2 * f d ^ 2) := by
  have hB' : Mk.map Jet2.c0 * B = d • (1 : Matrix ι ι R) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply]
    rw [hB i j]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have h0 : (Mk.map (Jet2.map f)).map Jet2.c0 = (Mk.map Jet2.c0).map f :=
    Matrix.ext fun i j ↦ by simp
  have h1 : (Mk.map (Jet2.map f)).map Jet2.c1 = (Mk.map Jet2.c1).map f :=
    Matrix.ext fun i j ↦ by simp
  have h2 : (Mk.map (Jet2.map f)).map Jet2.c2 = (Mk.map Jet2.c2).map f :=
    Matrix.ext fun i j ↦ by simp
  have hsm : (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι F) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite f]
  have hinv : ((Mk.map Jet2.c0).map f)⁻¹ = (f d)⁻¹ • B.map f := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.map_mul, hB', hsm, smul_smul, inv_mul_cancel₀ hd, one_smul]
  unfold logDetJet2 numPlain
  rw [h0, h1, h2, hinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.map_mul,
    trace_map_ringHom, map_sub, map_mul, map_ofNat]
  field_simp

/-- `1_K ⊗ A` on the index of an operator with `K` directions. -/
def blockLift {K N : ℕ} (A : Matrix (Fin N) (Fin N) R) : Matrix (Fin K × Fin N) (Fin K × Fin N) R :=
  Matrix.of fun i j ↦ if i.1 = j.1 then A i.2 j.2 else 0

theorem blockLift_mul_apply {K N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (X : Matrix (Fin K × Fin N) (Fin K × Fin N) R) (i j : Fin K × Fin N) :
    (blockLift (K := K) A * X) i j = ∑ w : Fin N, A i.2 w * X (i.1, w) j := by
  simp only [Matrix.mul_apply, blockLift, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [ite_mul]

theorem trace_blockLift_mul {K N : ℕ} (A : Matrix (Fin N) (Fin N) R)
    (X : Matrix (Fin K × Fin N) (Fin K × Fin N) R) :
    trace (blockLift A * X) = ∑ i : Fin K × Fin N, ∑ w : Fin N, A i.2 w * X (i.1, w) i := by
  simp only [Matrix.trace, Matrix.diag_apply, blockLift_mul_apply]

theorem mul_blockLift_eq_smul_one {K N : ℕ} (M0 : Matrix (Fin K × Fin N) (Fin K × Fin N) R)
    (A : Matrix (Fin N) (Fin N) R) (d : R)
    (hA : ∀ i j : Fin K × Fin N, ∑ w : Fin N, M0 i (j.1, w) * A w j.2 = if i = j then d else 0)
    (i j : Fin K × Fin N) :
    ∑ k : Fin K × Fin N, M0 i k * blockLift A k j = if i = j then d else 0 := by
  rw [← hA i j]
  simp only [blockLift, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [mul_ite]

/-- The numerator of the second-order coefficient when the scaled inverse is `1₄ ⊗ A`, in the
form the kernel evaluates. -/
def numBlock {K N : ℕ} (d : R) (A : Matrix (Fin N) (Fin N) R)
    (Mk : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R)) : R :=
  2 * d * (∑ i : Fin K × Fin N, ∑ w : Fin N, A i.2 w * (Mk (i.1, w) i).c2)
    - ∑ i : Fin K × Fin N, ∑ j : Fin K × Fin N,
        (∑ w : Fin N, A i.2 w * (Mk (i.1, w) j).c1) * (∑ w : Fin N, A j.2 w * (Mk (j.1, w) i).c1)

theorem numPlain_blockLift {K N : ℕ} (d : R) (A : Matrix (Fin N) (Fin N) R)
    (Mk : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R)) :
    numPlain d (blockLift A) Mk = numBlock d A Mk := by
  unfold numPlain numBlock
  rw [trace_mul_self_eq, trace_blockLift_mul]
  simp only [blockLift_mul_apply, Matrix.map_apply]

/-- `TR2` (`logDetJet2_map_of_blockScaledInverse`). The same with the scaled inverse `1₄ ⊗ A`:
`M₀ (1₄ ⊗ A) = d · 1` entry by entry gives the coefficient as `f (numBlock d A M) / (2 (f d)²)`. -/
theorem logDetJet2_map_of_blockScaledInverse {K N : ℕ} {F : Type*} [Field F] [CharZero F]
    (f : R →+* F)
    (Mk : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R)) (A : Matrix (Fin N) (Fin N) R) (d : R)
    (hd : f d ≠ 0)
    (hA : ∀ i j : Fin K × Fin N,
      ∑ w : Fin N, (Mk i (j.1, w)).c0 * A w j.2 = if i = j then d else 0) :
    logDetJet2 (Mk.map (Jet2.map f)) = f (numBlock d A Mk) / (2 * f d ^ 2) := by
  rw [logDetJet2_map_of_scaledInverse f Mk (blockLift A) d hd
    (mul_blockLift_eq_smul_one (fun i k ↦ (Mk i k).c0) A d hA), numPlain_blockLift]

/-- `TR3` (`sum_logDetJet2_block`). The weighted sum over a list of momentum triples: with a
scaled inverse `1₄ ⊗ A t`, `M₀ (1₄ ⊗ A t) = d t · 1`, and scales `d t · r t = c` to one common
constant, the sum of the coefficients is one image divided by `2 (f c)²`. -/
theorem sum_logDetJet2_block {K N : ℕ} {F : Type*} [Field F] [CharZero F] (f : R →+* F) (c : R)
    (hc : f c ≠ 0) (L : List (ℕ × ℕ × ℕ × ℕ))
    (Mk : ℕ → ℕ → ℕ → Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R))
    (A : ℕ → ℕ → ℕ → Matrix (Fin N) (Fin N) R) (d r : ℕ → ℕ → ℕ → R)
    (hA : ∀ t ∈ L, ∀ i j : Fin K × Fin N,
      ∑ w : Fin N, (Mk t.1 t.2.1 t.2.2.1 i (j.1, w)).c0 * A t.1 t.2.1 t.2.2.1 w j.2
        = if i = j then d t.1 t.2.1 t.2.2.1 else 0)
    (hr : ∀ t ∈ L, d t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1 = c) :
    (L.map fun t ↦
        (t.2.2.2 : F) * logDetJet2 ((Mk t.1 t.2.1 t.2.2.1).map (Jet2.map f))).sum
      = f ((L.map fun t ↦ (t.2.2.2 : R) * (r t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1
          * numBlock (d t.1 t.2.1 t.2.2.1) (A t.1 t.2.1 t.2.2.1) (Mk t.1 t.2.1 t.2.2.1))).sum)
        / (2 * f c ^ 2) := by
  have key : ∀ t ∈ L,
      (t.2.2.2 : F) * logDetJet2 ((Mk t.1 t.2.1 t.2.2.1).map (Jet2.map f)) =
        f ((t.2.2.2 : R) * (r t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1
          * numBlock (d t.1 t.2.1 t.2.2.1) (A t.1 t.2.1 t.2.2.1) (Mk t.1 t.2.1 t.2.2.1)))
          * (2 * f c ^ 2)⁻¹ := by
    intro t ht
    have hdr : f (d t.1 t.2.1 t.2.2.1) * f (r t.1 t.2.1 t.2.2.1) = f c := by
      rw [← map_mul, hr t ht]
    have hd : f (d t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ hc (by rw [← hdr, h0, zero_mul])
    have hr0 : f (r t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ hc (by rw [← hdr, h0, mul_zero])
    rw [logDetJet2_map_of_blockScaledInverse f _ _ _ hd (hA t ht)]
    simp only [map_mul, map_natCast]
    rw [← hdr]
    field_simp
  rw [div_eq_mul_inv, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left key)

/-- `TR3` (`sum_logDetJet2_plain`). The same for operators with a full scaled inverse. -/
theorem sum_logDetJet2_plain {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    [CharZero F] (f : R →+* F) (c : R) (hc : f c ≠ 0) (L : List (ℕ × ℕ × ℕ × ℕ))
    (Mk : ℕ → ℕ → ℕ → Matrix ι ι (Jet2 R)) (B : ℕ → ℕ → ℕ → Matrix ι ι R)
    (d r : ℕ → ℕ → ℕ → R)
    (hB : ∀ t ∈ L, ∀ i j : ι,
      ∑ w : ι, (Mk t.1 t.2.1 t.2.2.1 i w).c0 * B t.1 t.2.1 t.2.2.1 w j
        = if i = j then d t.1 t.2.1 t.2.2.1 else 0)
    (hr : ∀ t ∈ L, d t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1 = c) :
    (L.map fun t ↦
        (t.2.2.2 : F) * logDetJet2 ((Mk t.1 t.2.1 t.2.2.1).map (Jet2.map f))).sum
      = f ((L.map fun t ↦ (t.2.2.2 : R) * (r t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1
          * numPlain (d t.1 t.2.1 t.2.2.1) (B t.1 t.2.1 t.2.2.1) (Mk t.1 t.2.1 t.2.2.1))).sum)
        / (2 * f c ^ 2) := by
  have key : ∀ t ∈ L,
      (t.2.2.2 : F) * logDetJet2 ((Mk t.1 t.2.1 t.2.2.1).map (Jet2.map f)) =
        f ((t.2.2.2 : R) * (r t.1 t.2.1 t.2.2.1 * r t.1 t.2.1 t.2.2.1
          * numPlain (d t.1 t.2.1 t.2.2.1) (B t.1 t.2.1 t.2.2.1) (Mk t.1 t.2.1 t.2.2.1)))
          * (2 * f c ^ 2)⁻¹ := by
    intro t ht
    have hdr : f (d t.1 t.2.1 t.2.2.1) * f (r t.1 t.2.1 t.2.2.1) = f c := by
      rw [← map_mul, hr t ht]
    have hd : f (d t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ hc (by rw [← hdr, h0, zero_mul])
    have hr0 : f (r t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ hc (by rw [← hdr, h0, mul_zero])
    rw [logDetJet2_map_of_scaledInverse f _ _ _ hd (hB t ht)]
    simp only [map_mul, map_natCast]
    rw [← hdr]
    field_simp
  rw [div_eq_mul_inv, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  exact congrArg List.sum (List.map_congr_left key)

end Transfer

/-! ### The reading of the instrument over the complex numbers -/

/-- The phase data of the complex numbers at side `N`. -/
noncomputable def complexPhases (N : ℕ) : Phases ℂ where
  e m := Complex.exp (Real.pi * Complex.I * m / N)
  ii := Complex.I
  cj := starRingEnd ℂ

/-- The instrument's momentum triples `(n2, n3, n4)` with their weights: `n2, n3, n4 < N/2`,
`n3 ≤ n4`, the weight 8 on the diagonal `n3 = n4` and 16 off it. -/
def weightedTriples (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (N / 2)).flatMap fun n2 ↦ (List.range (N / 2)).flatMap fun n3 ↦
    ((List.range (N / 2)).filter fun n4 ↦ n3 ≤ n4).map fun n4 ↦
      (n2, n3, n4, if n3 = n4 then 8 else 16)

/-- The weighted sum of the second-order coefficients of the charged vector operator. -/
noncomputable def oneLoopVecSum (N : ℕ) : ℂ :=
  ((weightedTriples N).map fun t ↦
    (t.2.2.2 : ℂ) * logDetJet2 (vecOp (complexPhases N) N true true t.1 t.2.1 t.2.2.1)).sum

/-- The weighted sum of the second-order coefficients of the charged ghost operator. -/
noncomputable def oneLoopGhSum (N : ℕ) : ℂ :=
  ((weightedTriples N).map fun t ↦
    (t.2.2.2 : ℂ) * logDetJet2 (ghOp (complexPhases N) N t.1 t.2.1 t.2.2.1)).sum

/-- The weighted sum of the second-order coefficients of the neutral vector operator. -/
noncomputable def oneLoopNeuSum (N : ℕ) : ℂ :=
  ((weightedTriples N).map fun t ↦
    (t.2.2.2 : ℂ) * logDetJet2 (vecOp (complexPhases N) N false false t.1 t.2.1 t.2.2.1)).sum

/-- THE READING OF THE INSTRUMENT IN ITS EXACT FORM: the shift of the coefficient of the classical
action of the background by the one-loop determinant, on the antiperiodic box of side `N`. The
jets are in `η = ε/8`, hence the factor `1/(4 N⁴ p̂²)` in the place of `16/(N⁴ p̂²)`. -/
noncomputable def oneLoopBackgroundShift (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / N)))
    * (oneLoopVecSum N - 2 * oneLoopGhSum N + (1 / 2) * oneLoopNeuSum N).re

/-! ### Side 4: the evaluation in `ℤ[ζ₈]` -/

namespace Side4

/-- `ℤ[ζ₈]`, `ζ₈⁴ = −1`: the element `a + b ζ + c ζ² + d ζ³`. -/
@[ext]
structure Z8 where
  /-- the coefficient of `1` -/
  a : ℤ
  /-- the coefficient of `ζ` -/
  b : ℤ
  /-- the coefficient of `ζ²` -/
  c : ℤ
  /-- the coefficient of `ζ³` -/
  d : ℤ
deriving DecidableEq

namespace Z8

instance : Zero Z8 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Z8 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Z8 := ⟨fun z w ↦ ⟨z.a + w.a, z.b + w.b, z.c + w.c, z.d + w.d⟩⟩
instance : Neg Z8 := ⟨fun z ↦ ⟨-z.a, -z.b, -z.c, -z.d⟩⟩
instance : Mul Z8 := ⟨fun z w ↦
  ⟨z.a * w.a - z.b * w.d - z.c * w.c - z.d * w.b, z.a * w.b + z.b * w.a - z.c * w.d - z.d * w.c,
    z.a * w.c + z.b * w.b + z.c * w.a - z.d * w.d, z.a * w.d + z.b * w.c + z.c * w.b + z.d * w.a⟩⟩
instance : NatCast Z8 := ⟨fun n ↦ ⟨n, 0, 0, 0⟩⟩

@[simp] theorem zero_a : (0 : Z8).a = 0 := rfl
@[simp] theorem zero_b : (0 : Z8).b = 0 := rfl
@[simp] theorem zero_c : (0 : Z8).c = 0 := rfl
@[simp] theorem zero_d : (0 : Z8).d = 0 := rfl
@[simp] theorem one_a : (1 : Z8).a = 1 := rfl
@[simp] theorem one_b : (1 : Z8).b = 0 := rfl
@[simp] theorem one_c : (1 : Z8).c = 0 := rfl
@[simp] theorem one_d : (1 : Z8).d = 0 := rfl
@[simp] theorem add_a (z w : Z8) : (z + w).a = z.a + w.a := rfl
@[simp] theorem add_b (z w : Z8) : (z + w).b = z.b + w.b := rfl
@[simp] theorem add_c (z w : Z8) : (z + w).c = z.c + w.c := rfl
@[simp] theorem add_d (z w : Z8) : (z + w).d = z.d + w.d := rfl
@[simp] theorem neg_a (z : Z8) : (-z).a = -z.a := rfl
@[simp] theorem neg_b (z : Z8) : (-z).b = -z.b := rfl
@[simp] theorem neg_c (z : Z8) : (-z).c = -z.c := rfl
@[simp] theorem neg_d (z : Z8) : (-z).d = -z.d := rfl
@[simp] theorem mul_a (z w : Z8) :
    (z * w).a = z.a * w.a - z.b * w.d - z.c * w.c - z.d * w.b := rfl
@[simp] theorem mul_b (z w : Z8) :
    (z * w).b = z.a * w.b + z.b * w.a - z.c * w.d - z.d * w.c := rfl
@[simp] theorem mul_c (z w : Z8) :
    (z * w).c = z.a * w.c + z.b * w.b + z.c * w.a - z.d * w.d := rfl
@[simp] theorem mul_d (z w : Z8) :
    (z * w).d = z.a * w.d + z.b * w.c + z.c * w.b + z.d * w.a := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : Z8).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : Z8).b = 0 := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : Z8).c = 0 := rfl
@[simp] theorem natCast_d (n : ℕ) : (n : Z8).d = 0 := rfl

/-- `ℤ[ζ₈]` is a commutative ring. -/
instance : CommRing Z8 where
  add_assoc z w v := by ext <;> simp [add_assoc]
  zero_add z := by ext <;> simp
  add_zero z := by ext <;> simp
  add_comm z w := by ext <;> simp [add_comm]
  neg_add_cancel z := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc z w v := by ext <;> simp <;> ring
  one_mul z := by ext <;> simp
  mul_one z := by ext <;> simp
  left_distrib z w v := by ext <;> simp <;> ring
  right_distrib z w v := by ext <;> simp <;> ring
  zero_mul z := by ext <;> simp
  mul_zero z := by ext <;> simp
  mul_comm z w := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp

end Z8

/-- `ζ = exp(iπ/4)`. -/
noncomputable def zc : ℂ := Complex.exp (Real.pi * Complex.I / 4)

theorem zc_pow_four : zc ^ 4 = -1 := by
  have h : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [zc, ← Complex.exp_nat_mul, h, Complex.exp_pi_mul_I]

theorem zc_pow_eight : zc ^ 8 = 1 := by
  have h : zc ^ 8 = (zc ^ 4) ^ 2 := by ring
  rw [h, zc_pow_four]; norm_num

theorem zc_sq : zc ^ 2 = Complex.I := by
  have h : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zc, ← Complex.exp_nat_mul, h, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem zc_pow (m : ℕ) : zc ^ m = Complex.exp (Real.pi * Complex.I * m / 4) := by
  rw [zc, ← Complex.exp_nat_mul]
  congr 1; ring

theorem conj_zc : starRingEnd ℂ zc = -zc ^ 3 := by
  have hz : zc ≠ 0 := Complex.exp_ne_zero _
  have h1 : ‖zc‖ = 1 := by
    have h : zc = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [zc]; congr 1; push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hn : zc * starRingEnd ℂ zc = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  apply mul_left_cancel₀ hz
  rw [hn]
  linear_combination zc_pow_four

/-- The embedding of `ℤ[ζ₈]` in the complex numbers, `ζ ↦ exp(iπ/4)`. -/
noncomputable def phi : Z8 →+* ℂ where
  toFun z := z.a + z.b * zc + z.c * zc ^ 2 + z.d * zc ^ 3
  map_one' := by simp
  map_mul' z w := by
    simp only [Z8.mul_a, Z8.mul_b, Z8.mul_c, Z8.mul_d]
    push_cast
    linear_combination (-((z.b : ℂ) * w.d + z.c * w.c + z.d * w.b
      + (z.c * w.d + z.d * w.c) * zc + z.d * w.d * zc ^ 2)) * zc_pow_four
  map_zero' := by simp
  map_add' z w := by
    simp only [Z8.add_a, Z8.add_b, Z8.add_c, Z8.add_d]
    push_cast; ring

theorem phi_apply (z : Z8) : phi z = z.a + z.b * zc + z.c * zc ^ 2 + z.d * zc ^ 3 := rfl

theorem phi_int (n : ℤ) : phi ⟨n, 0, 0, 0⟩ = n := by simp [phi_apply]

/-- Complex conjugation on `ℤ[ζ₈]`, `ζ ↦ ζ⁻¹ = −ζ³`. -/
def conjZ8 : Z8 →+* Z8 where
  toFun z := ⟨z.a, -z.d, -z.c, -z.b⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp <;> ring

theorem conjZ8_apply (z : Z8) : conjZ8 z = ⟨z.a, -z.d, -z.c, -z.b⟩ := rfl

/-- `ζ` in `ℤ[ζ₈]`. -/
def zeta : Z8 := ⟨0, 1, 0, 0⟩

/-- The eight powers of `ζ`: monomials. -/
def zetaPow : Fin 8 → Z8 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩,
    ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩]

theorem zetaPow_eq : ∀ k : Fin 8, zetaPow k = zeta ^ k.val := by decide +kernel

/-- The phase data of `ℤ[ζ₈]` at side 4. -/
def phases : Phases Z8 where
  e m := zetaPow ⟨m % 8, Nat.mod_lt m (by norm_num)⟩
  ii := ⟨0, 0, 1, 0⟩
  cj := conjZ8

theorem phi_zeta : phi zeta = zc := by simp [phi_apply, zeta]

theorem phi_phases_e (m : ℕ) : phi (phases.e m) = Complex.exp (Real.pi * Complex.I * m / 4) := by
  have hk : phases.e m = zeta ^ (m % 8) := zetaPow_eq ⟨m % 8, Nat.mod_lt m (by norm_num)⟩
  rw [hk, map_pow, phi_zeta, ← pow_eq_pow_mod m zc_pow_eight, zc_pow]

/-- `SD1` (`compat`). The embedding carries the phases of `ℤ[ζ₈]` to those of the complex
numbers at side 4. -/
theorem compat : Phases.Compat phi phases (complexPhases 4) where
  e m := by
    rw [phi_phases_e]
    simp [complexPhases]
  ii := by
    change phi ⟨0, 0, 1, 0⟩ = Complex.I
    rw [phi_apply, zc_sq]
    simp
  cj r := by
    change phi (conjZ8 r) = starRingEnd ℂ (phi r)
    simp only [phi_apply, conjZ8_apply, map_add, map_mul, map_pow, map_intCast, conj_zc]
    push_cast
    linear_combination (-(r.c : ℂ) * zc ^ 2 + (r.d : ℂ) * zc * (zc ^ 4 - 1)) * zc_pow_four

/-- The sign of `2 cos` of the momentum `(2n + 1)π/4`, in units of `√2`. -/
def sg (n : ℕ) : ℤ := if n % 4 = 0 ∨ n % 4 = 3 then 1 else -1

/-- `m = sg n2 + sg n3 + sg n4`: the diagonal of the free ghost operator is `8 − m√2`. -/
def mOf (n2 n3 n4 : ℕ) : ℤ := sg n2 + sg n3 + sg n4

/-- The signed adjacency of the antiperiodic chain of four sites. -/
def adj (x y : ℕ) : Z8 :=
  if y = x + 1 ∨ x = y + 1 then 1 else if (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0) then -1 else 0

/-- The scaled inverse of the free ghost operator `G₀ = d − A`, `d = 8 − m√2`, `A² = 2`:
`Ã = (d + A) u⁺` with `u⁺ = (62 + 2m²) + 16 m √2`, `√2 = ζ − ζ³`. -/
def gAdj (n2 n3 n4 : ℕ) : Matrix (Fin 4) (Fin 4) Z8 :=
  Matrix.of fun x y ↦ tab2 4 (fun a b ↦
    (if a = b then ⟨8, -mOf n2 n3 n4, 0, mOf n2 n3 n4⟩ else adj a b)
      * ⟨62 + 2 * mOf n2 n3 n4 * mOf n2 n3 n4, 16 * mOf n2 n3 n4, 0, -(16 * mOf n2 n3 n4)⟩)
    0 x.val y.val

/-- The integer `D = (62 + 2m²)² − 512 m²` with `G₀ Ã = D · 1`. -/
def dT (n2 n3 n4 : ℕ) : Z8 :=
  ⟨(62 + 2 * mOf n2 n3 n4 * mOf n2 n3 n4) * (62 + 2 * mOf n2 n3 n4 * mOf n2 n3 n4)
    - 512 * mOf n2 n3 n4 * mOf n2 n3 n4, 0, 0, 0⟩

/-- The scale that brings `D` to the common constant 3584. -/
def rT (n2 n3 n4 : ℕ) : Z8 := if mOf n2 n3 n4 * mOf n2 n3 n4 = 9 then 2 else 1

/-- The common constant. -/
def c3584 : Z8 := ⟨3584, 0, 0, 0⟩

theorem phi_c3584 : phi c3584 = 3584 := by simp [phi_apply, c3584]

theorem phi_c3584_ne : phi c3584 ≠ 0 := by rw [phi_c3584]; norm_num

/-- `KC1` (`dT_mul_rT`). The scales bring every `D` to 3584. -/
theorem dT_mul_rT : ∀ t ∈ weightedTriples 4,
    dT t.1 t.2.1 t.2.2.1 * rT t.1 t.2.1 t.2.2.1 = c3584 := by decide +kernel

/-- `KC2` (`gh_check`). The certificate of the ghost operator: `G₀ Ã = D · 1`. -/
theorem gh_check : ∀ t ∈ weightedTriples 4, ∀ i j : Fin 1 × Fin 4,
    ∑ w : Fin 4, (ghOp phases 4 t.1 t.2.1 t.2.2.1 i (j.1, w)).c0
        * gAdj t.1 t.2.1 t.2.2.1 w j.2
      = if i = j then dT t.1 t.2.1 t.2.2.1 else 0 := by decide +kernel

/-- `KC3` (`vec_check_charged`). THE FEYNMAN-GAUGE IDENTITY AS A CERTIFICATE: the order zero of
the charged vector operator is inverted by `1₄ ⊗ Ã`, `M₀ (1₄ ⊗ Ã) = D · 1`. -/
theorem vec_check_charged : ∀ t ∈ weightedTriples 4, ∀ i j : Idx 4,
    ∑ w : Fin 4, (vecOp phases 4 true true t.1 t.2.1 t.2.2.1 i (j.1, w)).c0
        * gAdj t.1 t.2.1 t.2.2.1 w j.2
      = if i = j then dT t.1 t.2.1 t.2.2.1 else 0 := by decide +kernel

/-- `KC3` (`vec_check_neutral`). The same for the neutral vector operator. -/
theorem vec_check_neutral : ∀ t ∈ weightedTriples 4, ∀ i j : Idx 4,
    ∑ w : Fin 4, (vecOp phases 4 false false t.1 t.2.1 t.2.2.1 i (j.1, w)).c0
        * gAdj t.1 t.2.1 t.2.2.1 w j.2
      = if i = j then dT t.1 t.2.1 t.2.2.1 else 0 := by decide +kernel

/-- The integer numerator of the charged vector sum. -/
def vecNum : Z8 :=
  ((weightedTriples 4).map fun t ↦ (t.2.2.2 : Z8) * (rT t.1 t.2.1 t.2.2.1 * rT t.1 t.2.1 t.2.2.1
    * numBlock (dT t.1 t.2.1 t.2.2.1) (gAdj t.1 t.2.1 t.2.2.1)
      (vecOp phases 4 true true t.1 t.2.1 t.2.2.1))).sum

/-- The integer numerator of the ghost sum. -/
def ghNum : Z8 :=
  ((weightedTriples 4).map fun t ↦ (t.2.2.2 : Z8) * (rT t.1 t.2.1 t.2.2.1 * rT t.1 t.2.1 t.2.2.1
    * numBlock (dT t.1 t.2.1 t.2.2.1) (gAdj t.1 t.2.1 t.2.2.1)
      (ghOp phases 4 t.1 t.2.1 t.2.2.1))).sum

/-- The integer numerator of the neutral vector sum. -/
def neuNum : Z8 :=
  ((weightedTriples 4).map fun t ↦ (t.2.2.2 : Z8) * (rT t.1 t.2.1 t.2.2.1 * rT t.1 t.2.1 t.2.2.1
    * numBlock (dT t.1 t.2.1 t.2.2.1) (gAdj t.1 t.2.1 t.2.2.1)
      (vecOp phases 4 false false t.1 t.2.1 t.2.2.1))).sum

/-- `KC4` (`ghNum_eq`). -/
theorem ghNum_eq : ghNum = ⟨-473956352, 0, 0, 0⟩ := by decide +kernel

/-- `KC4` (`neuNum_eq`). -/
theorem neuNum_eq : neuNum = ⟨-26306674688, 0, 0, 0⟩ := by decide +kernel

/-- `KC4` (`vecNum_eq`). THE KERNEL'S EVALUATION OF THE CHARGED VECTOR SUM. -/
theorem vecNum_eq : vecNum = ⟨-51449430016, 0, 0, 0⟩ := by decide +kernel

end Side4

/-! ### The value at side 4 -/

/-- `V41` (`oneLoopVecSum_four`). -/
theorem oneLoopVecSum_four : oneLoopVecSum 4 = -98132 / 49 := by
  have hnat : ∀ n2 n3 n4 : ℕ, vecOp (complexPhases 4) 4 true true n2 n3 n4
      = (vecOp Side4.phases 4 true true n2 n3 n4).map (Jet2.map Side4.phi) :=
    fun n2 n3 n4 ↦ (vecOp_map Side4.compat 4 true true n2 n3 n4).symm
  have key := sum_logDetJet2_block Side4.phi Side4.c3584 Side4.phi_c3584_ne (weightedTriples 4)
    (fun n2 n3 n4 ↦ vecOp Side4.phases 4 true true n2 n3 n4) Side4.gAdj Side4.dT Side4.rT
    Side4.vec_check_charged Side4.dT_mul_rT
  have hv : Side4.phi Side4.vecNum = -51449430016 := by
    rw [Side4.vecNum_eq, Side4.phi_int]; norm_num
  unfold oneLoopVecSum
  simp only [hnat]
  refine key.trans ?_
  change Side4.phi Side4.vecNum / (2 * Side4.phi Side4.c3584 ^ 2) = _
  rw [hv, Side4.phi_c3584]; norm_num

/-- `V41` (`oneLoopGhSum_four`). -/
theorem oneLoopGhSum_four : oneLoopGhSum 4 = -904 / 49 := by
  have hnat : ∀ n2 n3 n4 : ℕ, ghOp (complexPhases 4) 4 n2 n3 n4
      = (ghOp Side4.phases 4 n2 n3 n4).map (Jet2.map Side4.phi) :=
    fun n2 n3 n4 ↦ (ghOp_map Side4.compat 4 n2 n3 n4).symm
  have key := sum_logDetJet2_block Side4.phi Side4.c3584 Side4.phi_c3584_ne (weightedTriples 4)
    (fun n2 n3 n4 ↦ ghOp Side4.phases 4 n2 n3 n4) Side4.gAdj Side4.dT Side4.rT
    Side4.gh_check Side4.dT_mul_rT
  have hv : Side4.phi Side4.ghNum = -473956352 := by
    rw [Side4.ghNum_eq, Side4.phi_int]; norm_num
  unfold oneLoopGhSum
  simp only [hnat]
  refine key.trans ?_
  change Side4.phi Side4.ghNum / (2 * Side4.phi Side4.c3584 ^ 2) = _
  rw [hv, Side4.phi_c3584]; norm_num

/-- `V41` (`oneLoopNeuSum_four`). -/
theorem oneLoopNeuSum_four : oneLoopNeuSum 4 = -1024 := by
  have hnat : ∀ n2 n3 n4 : ℕ, vecOp (complexPhases 4) 4 false false n2 n3 n4
      = (vecOp Side4.phases 4 false false n2 n3 n4).map (Jet2.map Side4.phi) :=
    fun n2 n3 n4 ↦ (vecOp_map Side4.compat 4 false false n2 n3 n4).symm
  have key := sum_logDetJet2_block Side4.phi Side4.c3584 Side4.phi_c3584_ne (weightedTriples 4)
    (fun n2 n3 n4 ↦ vecOp Side4.phases 4 false false n2 n3 n4) Side4.gAdj Side4.dT Side4.rT
    Side4.vec_check_neutral Side4.dT_mul_rT
  have hv : Side4.phi Side4.neuNum = -26306674688 := by
    rw [Side4.neuNum_eq, Side4.phi_int]; norm_num
  unfold oneLoopNeuSum
  simp only [hnat]
  refine key.trans ?_
  change Side4.phi Side4.neuNum / (2 * Side4.phi Side4.c3584 ^ 2) = _
  rw [hv, Side4.phi_c3584]; norm_num

/-- `V42` (`oneLoopBackgroundShift_four`). THE ONE-LOOP COEFFICIENT AT SIDE 4, EXACT:
`−30353/25088`. -/
theorem oneLoopBackgroundShift_four : oneLoopBackgroundShift 4 = -30353 / 25088 := by
  have hcos : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 := by
    have h : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [h, Real.cos_pi_div_two]
  have hsum : (-98132 / 49 : ℂ) - 2 * (-904 / 49) + 1 / 2 * (-1024)
      = ((-121412 / 49 : ℝ) : ℂ) := by push_cast; norm_num
  unfold oneLoopBackgroundShift
  rw [oneLoopVecSum_four, oneLoopGhSum_four, oneLoopNeuSum_four, hcos, hsum, Complex.ofReal_re]
  norm_num

/-- `V43` (`oneLoopBackgroundShift_four_neg`). At side 4 the one-loop determinant lowers the
coefficient of the action of the background. -/
theorem oneLoopBackgroundShift_four_neg : oneLoopBackgroundShift 4 < 0 := by
  rw [oneLoopBackgroundShift_four]; norm_num

/-- `V43` (`oneLoopBackgroundShift_four_bounds`). The value between two decimals: the instrument's
run at side 4 reads `−1.209861`. -/
theorem oneLoopBackgroundShift_four_bounds :
    (-1209862 / 1000000 : ℝ) < oneLoopBackgroundShift 4 ∧
      oneLoopBackgroundShift 4 < -1209861 / 1000000 := by
  rw [oneLoopBackgroundShift_four]; constructor <;> norm_num

/-! ### The determinant of a matrix of jets and its formal logarithm -/

/-- The value at amplitude zero, as a ring homomorphism. -/
def c0Hom {R : Type*} [CommRing R] : Jet2 R →+* R where
  toFun u := u.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant jets, as a ring homomorphism. -/
def constHom {R : Type*} [CommRing R] : R →+* Jet2 R where
  toFun r := ⟨r, 0, 0⟩
  map_one' := rfl
  map_mul' a b := Jet2.ext (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' a b := Jet2.ext (by simp) (by simp) (by simp)

/-- The reflection `η ↦ −η`. -/
def flipHom {R : Type*} [CommRing R] : Jet2 R →+* Jet2 R where
  toFun u := ⟨u.c0, -u.c1, u.c2⟩
  map_one' := Jet2.ext (by simp) (by simp) (by simp)
  map_mul' u v := Jet2.ext (by simp) (by simp; ring) (by simp)
  map_zero' := Jet2.ext (by simp) (by simp) (by simp)
  map_add' u v := Jet2.ext (by simp) (by simp; ring) (by simp)

/-- The parameter `η`. -/
def eta {R : Type*} [CommRing R] : Jet2 R := ⟨0, 1, 0⟩

@[simp] theorem constHom_c0 {R : Type*} [CommRing R] (r : R) : (constHom r).c0 = r := rfl
@[simp] theorem constHom_c1 {R : Type*} [CommRing R] (r : R) : (constHom r).c1 = 0 := rfl
@[simp] theorem constHom_c2 {R : Type*} [CommRing R] (r : R) : (constHom r).c2 = 0 := rfl
@[simp] theorem flipHom_c0 {R : Type*} [CommRing R] (u : Jet2 R) : (flipHom u).c0 = u.c0 := rfl
@[simp] theorem flipHom_c1 {R : Type*} [CommRing R] (u : Jet2 R) : (flipHom u).c1 = -u.c1 := rfl
@[simp] theorem flipHom_c2 {R : Type*} [CommRing R] (u : Jet2 R) : (flipHom u).c2 = u.c2 := rfl
@[simp] theorem eta_c0 {R : Type*} [CommRing R] : (eta : Jet2 R).c0 = 0 := rfl
@[simp] theorem eta_c1 {R : Type*} [CommRing R] : (eta : Jet2 R).c1 = 1 := rfl
@[simp] theorem eta_c2 {R : Type*} [CommRing R] : (eta : Jet2 R).c2 = 0 := rfl

theorem eta_sq_sq {R : Type*} [CommRing R] : ((eta : Jet2 R) ^ 2) ^ 2 = 0 := by
  ext <;> simp [pow_two]

theorem eta_mul_eta_sq {R : Type*} [CommRing R] : (eta : Jet2 R) * eta ^ 2 = 0 := by
  ext <;> simp [pow_two]

/-- A matrix of jets is its three coefficient matrices. -/
theorem jetMatrix_decomp {ι : Type*} {R : Type*} [CommRing R] (Mk : Matrix ι ι (Jet2 R)) :
    Mk = (Mk.map Jet2.c0).map constHom + (eta : Jet2 R) • (Mk.map Jet2.c1).map constHom
      + (eta ^ 2 : Jet2 R) • (Mk.map Jet2.c2).map constHom := by
  ext i j <;> simp [pow_two]

/-- `DJ1` (`det_c0`). The value at zero of the determinant is the determinant of the values at
zero. -/
theorem det_c0 {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (Mk : Matrix ι ι (Jet2 R)) : (det Mk).c0 = det (Mk.map Jet2.c0) :=
  RingHom.map_det c0Hom Mk

/-- `DJ1` (`det_one_add_eta_sq_smul`). -/
theorem det_one_add_eta_sq_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
    [CommRing R] (X : Matrix ι ι (Jet2 R)) :
    det (1 + (eta ^ 2 : Jet2 R) • X) = 1 + trace X * eta ^ 2 := by
  rw [det_one_add_smul, eta_sq_sq, mul_zero, add_zero]

/-- `DJ1` (`det_one_add_eta_smul_const`). The determinant of `1 + η Y` for a matrix of
constants, to the second order: the second coefficient is found from the reflection
`η ↦ −η`, since `det (1 + η Y) det (1 − η Y) = det (1 − η² Y²)`. -/
theorem det_one_add_eta_smul_const {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*}
    [Field F] [CharZero F] (Y : Matrix ι ι F) :
    det (1 + (eta : Jet2 F) • Y.map constHom) =
      ⟨1, trace Y, (1 / 2) * ((trace Y) ^ 2 - trace (Y * Y))⟩ := by
  have htr : trace (Y.map (constHom : F →+* Jet2 F)) = constHom (trace Y) :=
    trace_map_ringHom constHom Y
  have hexp := det_one_add_smul (eta : Jet2 F) (Y.map (constHom : F →+* Jet2 F))
  rw [htr] at hexp
  have hd0 : (det (1 + (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))).c0 = 1 := by
    rw [hexp]; simp [pow_two]
  have hd1 : (det (1 + (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))).c1 = trace Y := by
    rw [hexp]; simp [pow_two]
  have hflip : flipHom (det (1 + (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))) =
      det (1 - (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F)) := by
    rw [RingHom.map_det]
    congr 1
    ext i j <;> simp [Matrix.one_apply, apply_ite Jet2.c0, apply_ite Jet2.c1,
      apply_ite Jet2.c2, apply_ite (flipHom : Jet2 F →+* Jet2 F)]
  have hAA : ((eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))
      * ((eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))
      = (eta ^ 2 : Jet2 F) • ((Y * Y).map (constHom : F →+* Jet2 F)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, Matrix.map_mul]
  have hsq : ∀ A : Matrix ι ι (Jet2 F), (1 + A) * (1 - A) = 1 - A * A := fun A ↦ by
    rw [mul_sub, mul_one, add_mul, one_mul]
    abel
  have hprod : (1 + (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))
      * (1 - (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))
      = 1 + (eta ^ 2 : Jet2 F) • (-((Y * Y).map (constHom : F →+* Jet2 F))) := by
    rw [hsq, hAA, smul_neg, sub_eq_add_neg]
  have hdet := congrArg det hprod
  rw [det_mul, ← hflip, det_one_add_eta_sq_smul, Matrix.trace_neg,
    trace_map_ringHom constHom (Y * Y)] at hdet
  have h2 := congrArg Jet2.c2 hdet
  have h3 : ((eta : Jet2 F) ^ 2).c2 = 1 := by simp [pow_two]
  have h4 : ((eta : Jet2 F) ^ 2).c1 = 0 := by simp [pow_two]
  have h5 : ((eta : Jet2 F) ^ 2).c0 = 0 := by simp [pow_two]
  simp only [Jet2.mul_c2, flipHom_c0, flipHom_c1, flipHom_c2, hd0, hd1, Jet2.add_c2,
    Jet2.one_c2, Jet2.neg_c0, Jet2.neg_c1, Jet2.neg_c2, constHom_c0, constHom_c1,
    constHom_c2, h3, h4, h5] at h2
  refine Jet2.ext hd0 hd1 ?_
  change (det (1 + (eta : Jet2 F) • Y.map (constHom : F →+* Jet2 F))).c2
    = (1 / 2) * ((trace Y) ^ 2 - trace (Y * Y))
  linear_combination (1 / 2 : F) * h2

/-- `DJ2` (`det_jet`). THE DETERMINANT OF A MATRIX OF JETS whose value at zero is invertible. -/
theorem det_jet {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] [CharZero F]
    (Mk : Matrix ι ι (Jet2 F)) (h0 : det (Mk.map Jet2.c0) ≠ 0) :
    det Mk = ⟨det (Mk.map Jet2.c0),
      det (Mk.map Jet2.c0) * trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1),
      det (Mk.map Jet2.c0) * (trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c2)
        + (1 / 2) * (trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1)) ^ 2
        - (1 / 2) * trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1
            * ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1)))⟩ := by
  have hu : IsUnit (det (Mk.map Jet2.c0)) := isUnit_iff_ne_zero.mpr h0
  have h1 : Mk.map Jet2.c0 * ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1) = Mk.map Jet2.c1 :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have h2 : Mk.map Jet2.c0 * ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c2) = Mk.map Jet2.c2 :=
    Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have hexp : (1 + (eta : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1).map
        (constHom : F →+* Jet2 F))
      * (1 + (eta ^ 2 : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c2).map
        (constHom : F →+* Jet2 F))
      = 1 + (eta : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1).map
          (constHom : F →+* Jet2 F)
        + (eta ^ 2 : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c2).map
          (constHom : F →+* Jet2 F) := by
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      eta_mul_eta_sq, zero_smul]
    abel
  have hfac : Mk = (Mk.map Jet2.c0).map (constHom : F →+* Jet2 F)
      * ((1 + (eta : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1).map
          (constHom : F →+* Jet2 F))
        * (1 + (eta ^ 2 : Jet2 F) • ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c2).map
          (constHom : F →+* Jet2 F))) := by
    rw [hexp, mul_add, mul_add, mul_one, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.map_mul,
      ← Matrix.map_mul, h1, h2]
    exact jetMatrix_decomp Mk
  have hdet0 : det ((Mk.map Jet2.c0).map (constHom : F →+* Jet2 F))
      = constHom (det (Mk.map Jet2.c0)) := (RingHom.map_det constHom _).symm
  conv_lhs => rw [hfac]
  rw [det_mul, det_mul, hdet0, det_one_add_eta_smul_const, det_one_add_eta_sq_smul,
    trace_map_ringHom constHom]
  refine Jet2.ext ?_ ?_ ?_
  · simp only [Jet2.mul_c0, Jet2.add_c0, Jet2.one_c0, constHom_c0, eta_c0, pow_two]
    ring
  · simp only [Jet2.mul_c0, Jet2.mul_c1, Jet2.add_c0, Jet2.add_c1, Jet2.one_c0, Jet2.one_c1,
      constHom_c0, constHom_c1, eta_c0, eta_c1, pow_two]
    ring
  · simp only [Jet2.mul_c0, Jet2.mul_c1, Jet2.mul_c2, Jet2.add_c0, Jet2.add_c1, Jet2.add_c2,
      Jet2.one_c0, Jet2.one_c1, Jet2.one_c2, constHom_c0, constHom_c1, constHom_c2, eta_c0,
      eta_c1, eta_c2, pow_two]
    ring

/-- The first coefficient of the formal logarithm of a jet. -/
noncomputable def jetLog1 {F : Type*} [Field F] (j : Jet2 F) : F := j.c1 / j.c0

/-- The second coefficient of the formal logarithm of a jet:
`log (c₀ + c₁ η + c₂ η²) = log c₀ + (c₁/c₀) η + (c₂/c₀ − (1/2)(c₁/c₀)²) η²`. -/
noncomputable def jetLog2 {F : Type*} [Field F] (j : Jet2 F) : F :=
  j.c2 / j.c0 - (1 / 2) * (j.c1 / j.c0) ^ 2

/-- `DJ3` (`jetLog1_det`). The first coefficient of the formal logarithm of the determinant. -/
theorem jetLog1_det {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] [CharZero F]
    (Mk : Matrix ι ι (Jet2 F)) (h0 : det (Mk.map Jet2.c0) ≠ 0) :
    jetLog1 (det Mk) = trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1) := by
  rw [det_jet Mk h0]
  unfold jetLog1
  dsimp only
  field_simp

/-- `DJ3` (`jetLog2_det`). THE SECOND COEFFICIENT OF THE FORMAL LOGARITHM OF THE DETERMINANT IS
`logDetJet2`. -/
theorem jetLog2_det {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] [CharZero F]
    (Mk : Matrix ι ι (Jet2 F)) (h0 : det (Mk.map Jet2.c0) ≠ 0) :
    jetLog2 (det Mk) = logDetJet2 Mk := by
  rw [det_jet Mk h0]
  unfold jetLog2 logDetJet2
  dsimp only
  field_simp
  ring

/-- The value at zero commutes with a change of ring. -/
theorem map_map_c0 {ι : Type*} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Mk : Matrix ι ι (Jet2 R)) :
    (Mk.map (Jet2.map f)).map Jet2.c0 = (Mk.map Jet2.c0).map f :=
  Matrix.ext fun i j ↦ by simp

/-- The first coefficient commutes with a change of ring. -/
theorem map_map_c1 {ι : Type*} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (Mk : Matrix ι ι (Jet2 R)) :
    (Mk.map (Jet2.map f)).map Jet2.c1 = (Mk.map Jet2.c1).map f :=
  Matrix.ext fun i j ↦ by simp

/-- `DJ4` (`det_map_ne_zero_of_scaledInverse`). A scaled inverse of the value at zero over a
ring, `M₀ B = d · 1`, with `f d ≠ 0` in a field, makes the image of `M₀` invertible. -/
theorem det_map_ne_zero_of_scaledInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {F : Type*} [Field F] (f : R →+* F) (Mk : Matrix ι ι (Jet2 R))
    (B : Matrix ι ι R) (d : R) (hd : f d ≠ 0)
    (hB : ∀ i j, ∑ w, (Mk i w).c0 * B w j = if i = j then d else 0) :
    det ((Mk.map (Jet2.map f)).map Jet2.c0) ≠ 0 := by
  have hB' : Mk.map Jet2.c0 * B = d • (1 : Matrix ι ι R) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply]
    rw [hB i j]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have hsm : (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι F) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite f]
  rw [map_map_c0]
  intro h
  have h1 := congrArg (fun X : Matrix ι ι R ↦ det (X.map f)) hB'
  simp only [Matrix.map_mul, det_mul, h, zero_mul, hsm, det_smul, det_one, mul_one] at h1
  exact pow_ne_zero _ hd h1.symm

/-- The first-order trace from a scaled inverse: if `M₀ B = d · 1` over a ring and `f d ≠ 0` in
a field, `Tr((f M₀)⁻¹ (f M₁)) = f (Tr(B M₁)) / f d`. -/
theorem trace_inv_mul_map_of_scaledInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {F : Type*} [Field F] (f : R →+* F) (Mk : Matrix ι ι (Jet2 R))
    (B : Matrix ι ι R) (d : R) (hd : f d ≠ 0)
    (hB : ∀ i j, ∑ w, (Mk i w).c0 * B w j = if i = j then d else 0) :
    trace (((Mk.map (Jet2.map f)).map Jet2.c0)⁻¹ * (Mk.map (Jet2.map f)).map Jet2.c1)
      = f (trace (B * Mk.map Jet2.c1)) / f d := by
  have hB' : Mk.map Jet2.c0 * B = d • (1 : Matrix ι ι R) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply]
    rw [hB i j]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have hsm : (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι F) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.smul_apply, Matrix.one_apply, apply_ite f]
  have hinv : ((Mk.map Jet2.c0).map f)⁻¹ = (f d)⁻¹ • B.map f := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, ← Matrix.map_mul, hB', hsm, smul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [map_map_c0, map_map_c1, hinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← Matrix.map_mul, trace_map_ringHom, div_eq_inv_mul]

/-- `DJ4` (`oneLoopVecSum_eq_sum_jetLog2_det`). -/
theorem oneLoopVecSum_eq_sum_jetLog2_det (N : ℕ)
    (h : ∀ t ∈ weightedTriples N,
      det ((vecOp (complexPhases N) N true true t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0) :
    oneLoopVecSum N = ((weightedTriples N).map fun t ↦ (t.2.2.2 : ℂ)
      * jetLog2 (det (vecOp (complexPhases N) N true true t.1 t.2.1 t.2.2.1))).sum := by
  unfold oneLoopVecSum
  exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [jetLog2_det _ (h t ht)])

/-- `DJ4` (`oneLoopGhSum_eq_sum_jetLog2_det`). -/
theorem oneLoopGhSum_eq_sum_jetLog2_det (N : ℕ)
    (h : ∀ t ∈ weightedTriples N,
      det ((ghOp (complexPhases N) N t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0) :
    oneLoopGhSum N = ((weightedTriples N).map fun t ↦ (t.2.2.2 : ℂ)
      * jetLog2 (det (ghOp (complexPhases N) N t.1 t.2.1 t.2.2.1))).sum := by
  unfold oneLoopGhSum
  exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [jetLog2_det _ (h t ht)])

/-- `DJ4` (`oneLoopNeuSum_eq_sum_jetLog2_det`). -/
theorem oneLoopNeuSum_eq_sum_jetLog2_det (N : ℕ)
    (h : ∀ t ∈ weightedTriples N,
      det ((vecOp (complexPhases N) N false false t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0) :
    oneLoopNeuSum N = ((weightedTriples N).map fun t ↦ (t.2.2.2 : ℂ)
      * jetLog2 (det (vecOp (complexPhases N) N false false t.1 t.2.1 t.2.2.1))).sum := by
  unfold oneLoopNeuSum
  exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [jetLog2_det _ (h t ht)])

/-- THE READING FROM THE DETERMINANTS: the normalisation of `oneLoopBackgroundShift`, with the
second coefficients of the formal logarithms of the determinants of the three operators. -/
noncomputable def oneLoopDetReading (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / N)))
    * (((weightedTriples N).map fun t ↦ (t.2.2.2 : ℂ)
          * (jetLog2 (det (vecOp (complexPhases N) N true true t.1 t.2.1 t.2.2.1))
            - 2 * jetLog2 (det (ghOp (complexPhases N) N t.1 t.2.1 t.2.2.1))
            + (1 / 2) * jetLog2 (det (vecOp (complexPhases N) N false false
                t.1 t.2.1 t.2.2.1)))).sum).re

/-- `DJ4` (`oneLoopBackgroundShift_eq_detReading`). At a side at which the three free
operators are invertible at every momentum triple, the reading is the reading from the
determinants. -/
theorem oneLoopBackgroundShift_eq_detReading (N : ℕ)
    (hv : ∀ t ∈ weightedTriples N,
      det ((vecOp (complexPhases N) N true true t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0)
    (hg : ∀ t ∈ weightedTriples N,
      det ((ghOp (complexPhases N) N t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0)
    (hn : ∀ t ∈ weightedTriples N,
      det ((vecOp (complexPhases N) N false false t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0) :
    oneLoopBackgroundShift N = oneLoopDetReading N := by
  unfold oneLoopBackgroundShift oneLoopDetReading
  rw [oneLoopVecSum_eq_sum_jetLog2_det N hv, oneLoopGhSum_eq_sum_jetLog2_det N hg,
    oneLoopNeuSum_eq_sum_jetLog2_det N hn]
  congr 2
  generalize weightedTriples N = L
  induction L with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linear_combination ih

namespace Side4

/-- `DJ5` (`vec_det_ne_zero`). At side 4 the free charged vector operator is invertible at
every momentum triple. -/
theorem vec_det_ne_zero : ∀ t ∈ weightedTriples 4,
    det ((vecOp (complexPhases 4) 4 true true t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  rw [← vecOp_map compat 4 true true t.1 t.2.1 t.2.2.1]
  exact det_map_ne_zero_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
    (mul_blockLift_eq_smul_one
      (fun i k ↦ (vecOp phases 4 true true t.1 t.2.1 t.2.2.1 i k).c0) _ _
      (vec_check_charged t ht))

/-- `DJ5` (`neu_det_ne_zero`). -/
theorem neu_det_ne_zero : ∀ t ∈ weightedTriples 4,
    det ((vecOp (complexPhases 4) 4 false false t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  rw [← vecOp_map compat 4 false false t.1 t.2.1 t.2.2.1]
  exact det_map_ne_zero_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
    (mul_blockLift_eq_smul_one
      (fun i k ↦ (vecOp phases 4 false false t.1 t.2.1 t.2.2.1 i k).c0) _ _
      (vec_check_neutral t ht))

/-- `DJ5` (`gh_det_ne_zero`). -/
theorem gh_det_ne_zero : ∀ t ∈ weightedTriples 4,
    det ((ghOp (complexPhases 4) 4 t.1 t.2.1 t.2.2.1).map Jet2.c0) ≠ 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  rw [← ghOp_map compat 4 t.1 t.2.1 t.2.2.1]
  exact det_map_ne_zero_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
    (mul_blockLift_eq_smul_one
      (fun i k ↦ (ghOp phases 4 t.1 t.2.1 t.2.2.1 i k).c0) _ _ (gh_check t ht))

/-- `DJ6` (`vec_first_charged`). The kernel's check: the first-order trace of the charged
vector operator vanishes at every momentum triple. -/
theorem vec_first_charged : ∀ t ∈ weightedTriples 4,
    ∑ i : Idx 4, ∑ w : Fin 4, gAdj t.1 t.2.1 t.2.2.1 i.2 w
      * (vecOp phases 4 true true t.1 t.2.1 t.2.2.1 (i.1, w) i).c1 = 0 := by decide +kernel

/-- `DJ6` (`vec_first_neutral`). -/
theorem vec_first_neutral : ∀ t ∈ weightedTriples 4,
    ∑ i : Idx 4, ∑ w : Fin 4, gAdj t.1 t.2.1 t.2.2.1 i.2 w
      * (vecOp phases 4 false false t.1 t.2.1 t.2.2.1 (i.1, w) i).c1 = 0 := by decide +kernel

/-- `DJ6` (`gh_first`). -/
theorem gh_first : ∀ t ∈ weightedTriples 4,
    ∑ i : Fin 1 × Fin 4, ∑ w : Fin 4, gAdj t.1 t.2.1 t.2.2.1 i.2 w
      * (ghOp phases 4 t.1 t.2.1 t.2.2.1 (i.1, w) i).c1 = 0 := by decide +kernel

/-- `DJ6` (`vec_det_c1`). AT SIDE 4 THE DETERMINANT OF THE CHARGED VECTOR OPERATOR IS EVEN TO THE
SECOND ORDER: its first coefficient vanishes at every momentum triple. -/
theorem vec_det_c1 : ∀ t ∈ weightedTriples 4,
    (det (vecOp (complexPhases 4) 4 true true t.1 t.2.1 t.2.2.1)).c1 = 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  have htr : trace (blockLift (gAdj t.1 t.2.1 t.2.2.1)
      * (vecOp phases 4 true true t.1 t.2.1 t.2.2.1).map Jet2.c1) = 0 := by
    rw [trace_blockLift_mul]
    simpa only [Matrix.map_apply] using vec_first_charged t ht
  rw [det_jet _ (vec_det_ne_zero t ht)]
  change det _ * trace _ = 0
  rw [← vecOp_map compat 4 true true t.1 t.2.1 t.2.2.1,
    trace_inv_mul_map_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
      (mul_blockLift_eq_smul_one
        (fun i k ↦ (vecOp phases 4 true true t.1 t.2.1 t.2.2.1 i k).c0) _ _
        (vec_check_charged t ht)),
    htr, map_zero, zero_div, mul_zero]

/-- `DJ6` (`neu_det_c1`). -/
theorem neu_det_c1 : ∀ t ∈ weightedTriples 4,
    (det (vecOp (complexPhases 4) 4 false false t.1 t.2.1 t.2.2.1)).c1 = 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  have htr : trace (blockLift (gAdj t.1 t.2.1 t.2.2.1)
      * (vecOp phases 4 false false t.1 t.2.1 t.2.2.1).map Jet2.c1) = 0 := by
    rw [trace_blockLift_mul]
    simpa only [Matrix.map_apply] using vec_first_neutral t ht
  rw [det_jet _ (neu_det_ne_zero t ht)]
  change det _ * trace _ = 0
  rw [← vecOp_map compat 4 false false t.1 t.2.1 t.2.2.1,
    trace_inv_mul_map_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
      (mul_blockLift_eq_smul_one
        (fun i k ↦ (vecOp phases 4 false false t.1 t.2.1 t.2.2.1 i k).c0) _ _
        (vec_check_neutral t ht)),
    htr, map_zero, zero_div, mul_zero]

/-- `DJ6` (`gh_det_c1`). -/
theorem gh_det_c1 : ∀ t ∈ weightedTriples 4,
    (det (ghOp (complexPhases 4) 4 t.1 t.2.1 t.2.2.1)).c1 = 0 := by
  intro t ht
  have hd : phi (dT t.1 t.2.1 t.2.2.1) ≠ 0 := fun h0 ↦ phi_c3584_ne (by
    rw [← dT_mul_rT t ht, map_mul, h0, zero_mul])
  have htr : trace (blockLift (gAdj t.1 t.2.1 t.2.2.1)
      * (ghOp phases 4 t.1 t.2.1 t.2.2.1).map Jet2.c1) = 0 := by
    rw [trace_blockLift_mul]
    simpa only [Matrix.map_apply] using gh_first t ht
  rw [det_jet _ (gh_det_ne_zero t ht)]
  change det _ * trace _ = 0
  rw [← ghOp_map compat 4 t.1 t.2.1 t.2.2.1,
    trace_inv_mul_map_of_scaledInverse phi _ (blockLift (gAdj t.1 t.2.1 t.2.2.1)) _ hd
      (mul_blockLift_eq_smul_one
        (fun i k ↦ (ghOp phases 4 t.1 t.2.1 t.2.2.1 i k).c0) _ _ (gh_check t ht)),
    htr, map_zero, zero_div, mul_zero]

end Side4

/-- `DJ5` (`oneLoopDetReading_four`). THE READING FROM THE DETERMINANTS AT SIDE 4. -/
theorem oneLoopDetReading_four : oneLoopDetReading 4 = -30353 / 25088 := by
  rw [← oneLoopBackgroundShift_eq_detReading 4 Side4.vec_det_ne_zero Side4.gh_det_ne_zero
    Side4.neu_det_ne_zero, oneLoopBackgroundShift_four]

/-! ### The Fourier form, first part: the operator as a sesquilinear form on fields -/

section Pairing

variable {R : Type*} [CommRing R]

/-- The value of a stencil at the site `x` on a field given at every direction and every
natural site. -/
def evL {K : ℕ} (N : ℕ) (st : Stencil K R) (x : ℕ) (a : Fin K → ℕ → Jet2 R) : Jet2 R :=
  (st.map fun e ↦ bdSign N x e.2.1 * e.2.2 * a e.1 (mv N x e.2.1)).sum

theorem mv_lt {N x : ℕ} (hN : 0 < N) (hx : x < N) (s : Shift) : mv N x s < N := by
  cases s
  · exact Nat.mod_lt _ hN
  · exact hx
  · exact Nat.mod_lt _ hN

theorem coefAt_cons {K : ℕ} (N : ℕ) (e : Fin K × Shift × Jet2 R) (st : Stencil K R) (x : ℕ)
    (μ : Fin K) (y : ℕ) :
    coefAt N (e :: st) x μ y =
      (if e.1 = μ ∧ mv N x e.2.1 = y then bdSign N x e.2.1 * e.2.2 else 0)
        + coefAt N st x μ y := by
  by_cases h : e.1 = μ ∧ mv N x e.2.1 = y <;> simp [coefAt, h]

/-- The coefficients of a stencil, summed against a field, are its value on the field. -/
theorem sum_coefAt_mul {K N : ℕ} (hN : 0 < N) (st : Stencil K R) {x : ℕ} (hx : x < N)
    (a : Fin K → ℕ → Jet2 R) :
    ∑ i : Fin K × Fin N, coefAt N st x i.1 i.2.val * a i.1 i.2.val = evL N st x a := by
  induction st with
  | nil => simp [coefAt, evL]
  | cons e st ih =>
    have hsingle : ∑ i : Fin K × Fin N,
        (if e.1 = i.1 ∧ mv N x e.2.1 = i.2.val then bdSign N x e.2.1 * e.2.2 else 0)
          * a i.1 i.2.val = bdSign N x e.2.1 * e.2.2 * a e.1 (mv N x e.2.1) := by
      rw [Finset.sum_eq_single (e.1, (⟨mv N x e.2.1, mv_lt hN hx e.2.1⟩ : Fin N))]
      · simp
      · intro i _ hi
        have hne : ¬ (e.1 = i.1 ∧ mv N x e.2.1 = i.2.val) :=
          fun h ↦ hi (Prod.ext h.1.symm (Fin.ext h.2.symm))
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [coefAt_cons, add_mul, Finset.sum_add_distrib, hsingle, ih]
    simp [evL]

theorem sesq_expand {ι : Type*} [Fintype ι] {S : Type*} [CommRing S] (cj : S →+* S) (w : S)
    (u v p q : ι → S) :
    w * cj (∑ i, u i * p i) * (∑ j, v j * q j) =
      ∑ i, ∑ j, cj (p i) * (w * cj (u i) * v j) * q j := by
  rw [map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  ring

/-- The sesquilinear pairing of two fields through a matrix of jets. -/
def pair {K N : ℕ} (D : Phases R) (M : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 R))
    (a b : Fin K → ℕ → Jet2 R) : Jet2 R :=
  ∑ i : Fin K × Fin N, ∑ j : Fin K × Fin N,
    Jet2.map D.cj (a i.1 i.2.val) * M i j * b j.1 j.2.val

theorem list_sum_finset_sum_comm {α β M : Type*} [AddCommMonoid M] (L : List α)
    (s : Finset β) (g : α → β → M) :
    (L.map fun x ↦ ∑ i ∈ s, g x i).sum = ∑ i ∈ s, (L.map fun x ↦ g x i).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, Finset.sum_add_distrib]

/-- `FF1` (`pair_opMat`). THE OPERATOR IS THE SESQUILINEAR FORM OF ITS TERMS: the pairing of two
fields through the operator is the sum over the sites and the terms of the weight times the
conjugate value of the first stencil times the value of the second. -/
theorem pair_opMat {K N : ℕ} (D : Phases R) (hN : 0 < N) (hK : 0 < K)
    (terms : ℕ → List (Term K R)) (a b : Fin K → ℕ → Jet2 R) :
    pair D (opMat D N hK terms) a b =
      ((List.range N).map fun x ↦ ((terms x).map fun t ↦
        t.1 * Jet2.map D.cj (evL N t.2.1 x a) * evL N t.2.2 x b).sum).sum := by
  have key : ∀ x ∈ List.range N, ∀ t : Term K R,
      t.1 * Jet2.map D.cj (evL N t.2.1 x a) * evL N t.2.2 x b =
        ∑ i : Fin K × Fin N, ∑ j : Fin K × Fin N,
          Jet2.map D.cj (a i.1 i.2.val) * termEntry D N t x i.1 i.2.val j.1 j.2.val
            * b j.1 j.2.val := by
    intro x hx t
    have hx' : x < N := List.mem_range.mp hx
    rw [← sum_coefAt_mul hN t.2.1 hx' a, ← sum_coefAt_mul hN t.2.2 hx' b, sesq_expand]
    simp only [termEntry_eq]
  have hR : ((List.range N).map fun x ↦ ((terms x).map fun t ↦
        t.1 * Jet2.map D.cj (evL N t.2.1 x a) * evL N t.2.2 x b).sum).sum
      = ((List.range N).map fun x ↦ ((terms x).map fun t ↦
        ∑ i : Fin K × Fin N, ∑ j : Fin K × Fin N,
          Jet2.map D.cj (a i.1 i.2.val) * termEntry D N t x i.1 i.2.val j.1 j.2.val
            * b j.1 j.2.val).sum).sum :=
    congrArg List.sum (List.map_congr_left fun x hx ↦
      congrArg List.sum (List.map_congr_left fun t _ ↦ key x hx t))
  rw [hR]
  unfold pair
  simp only [list_sum_finset_sum_comm, opMat_apply, opEntry, List.sum_map_mul_left,
    List.sum_map_mul_right]

end Pairing

/-! ### The Fourier form, second part: the laws of the phases, plane waves, orthogonality -/

/-- The laws of the phases of a box of side `N` in a field: `e m` behaves as `exp(iπ m/N)`
under a conjugation, and `e 2` is a primitive `N`-th root of unity. -/
structure Phases.Law {F : Type*} [Field F] (D : Phases F) (N : ℕ) : Prop where
  /-- the phases multiply -/
  e_add : ∀ m n, D.e (m + n) = D.e m * D.e n
  /-- the phase of zero -/
  e_zero : D.e 0 = 1
  /-- the antiperiod -/
  e_N : D.e N = -1
  /-- a phase times its conjugate -/
  e_cj : ∀ m, D.e m * D.cj (D.e m) = 1
  /-- the conjugation is an involution -/
  cj_cj : ∀ r, D.cj (D.cj r) = r
  /-- `e 2` is a primitive `N`-th root of unity -/
  prim : ∀ j : ℕ, D.e (2 * j) = 1 → N ∣ j

section FourierField

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

theorem Phases.Law.e_mul (L : D.Law N) (m n : ℕ) : D.e (m * n) = D.e m ^ n := by
  induction n with
  | zero => simp [L.e_zero]
  | succ n ih => rw [Nat.mul_succ, L.e_add, ih, pow_succ]

theorem Phases.Law.e_two_mul_N (L : D.Law N) (a : ℕ) : D.e (2 * a * N) = 1 := by
  have h : 2 * a * N = N * (2 * a) := by ring
  rw [h, L.e_mul, L.e_N, pow_mul, neg_one_sq, one_pow]

theorem Phases.Law.e_odd_mul_N (L : D.Law N) (q : ℕ) : D.e ((2 * q + 1) * N) = -1 := by
  have h : (2 * q + 1) * N = 2 * q * N + N := by ring
  rw [h, L.e_add, L.e_two_mul_N, L.e_N, one_mul]

theorem Phases.Law.e_ne_zero (L : D.Law N) (m : ℕ) : D.e m ≠ 0 := fun h ↦ by
  have h1 := L.e_cj m
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem Phases.Law.e_two_mul_mod (L : D.Law N) (a : ℕ) : D.e (2 * a) = D.e (2 * (a % N)) := by
  have h : 2 * a = 2 * (a / N) * N + 2 * (a % N) := by
    calc 2 * a = 2 * (N * (a / N) + a % N) := by rw [Nat.div_add_mod]
      _ = 2 * (a / N) * N + 2 * (a % N) := by ring
  rw [h, L.e_add, L.e_two_mul_N, one_mul]

theorem Phases.Law.not_e_two_eq (L : D.Law N) {a b : ℕ} (hb : b < N) (hab : a < b)
    (h : D.e (2 * a) = D.e (2 * b)) : False := by
  have h2 : 2 * b = 2 * a + 2 * (b - a) := by omega
  rw [h2, L.e_add] at h
  have h1 : D.e (2 * (b - a)) = 1 := by
    have hz : D.e (2 * a) * (D.e (2 * (b - a)) - 1) = 0 := by linear_combination (-1 : F) * h
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (L.e_ne_zero _)
    · exact sub_eq_zero.mp h0
  have hd := L.prim _ h1
  have hle : N ≤ b - a := Nat.le_of_dvd (by omega) hd
  omega

/-- `FF2` (`sum_e`). THE BASIC SUM OVER THE SITES: the phases of two momenta sum to `N` when the
momenta agree modulo `N` and to zero otherwise. -/
theorem Phases.Law.sum_e (L : D.Law N) (hN : 0 < N) (a b : ℕ) :
    ∑ x ∈ Finset.range N, D.e (2 * a * x) * D.cj (D.e (2 * b * x)) =
      if a % N = b % N then (N : F) else 0 := by
  have hterm : ∀ x, D.e (2 * a * x) * D.cj (D.e (2 * b * x))
      = (D.e (2 * a) * D.cj (D.e (2 * b))) ^ x := fun x ↦ by
    rw [L.e_mul (2 * a) x, L.e_mul (2 * b) x, map_pow, mul_pow]
  simp only [hterm]
  have hcj : D.e (2 * b) * D.cj (D.e (2 * b)) = 1 := L.e_cj _
  split_ifs with hab
  · have hE : D.e (2 * a) = D.e (2 * b) := by
      rw [L.e_two_mul_mod a, L.e_two_mul_mod b, hab]
    have hr : D.e (2 * a) * D.cj (D.e (2 * b)) = 1 := by rw [hE, hcj]
    simp [hr]
  · have hr1 : D.e (2 * a) * D.cj (D.e (2 * b)) ≠ 1 := by
      intro hr
      have hE : D.e (2 * (a % N)) = D.e (2 * (b % N)) := by
        rw [← L.e_two_mul_mod a, ← L.e_two_mul_mod b]
        linear_combination (D.e (2 * b)) * hr - (D.e (2 * a)) * hcj
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact L.not_e_two_eq (Nat.mod_lt b hN) h hE
      · exact L.not_e_two_eq (Nat.mod_lt a hN) h hE.symm
    have hrN : (D.e (2 * a) * D.cj (D.e (2 * b))) ^ N = 1 := by
      rw [mul_pow, ← map_pow, ← L.e_mul (2 * a) N, ← L.e_mul (2 * b) N, L.e_two_mul_N,
        L.e_two_mul_N, map_one, mul_one]
    have hg := mul_geom_sum (D.e (2 * a) * D.cj (D.e (2 * b))) N
    rw [hrN, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr hr1)

theorem list_range_sum_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ((List.range n).map g).sum = ∑ x ∈ Finset.range n, g x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem Phases.Law.chi_mul (L : D.Law N) (q q' x : ℕ) :
    D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x) =
      D.e (2 * q' * x) * D.cj (D.e (2 * q * x)) := by
  have h1 : (2 * q + 1) * x = 2 * q * x + x := by ring
  have h2 : (2 * q' + 1) * x = 2 * q' * x + x := by ring
  rw [h1, h2, L.e_add, L.e_add, map_mul]
  linear_combination (D.e (2 * q' * x) * D.cj (D.e (2 * q * x))) * L.e_cj x

/-- `FF2` (`sum_chi`). Orthogonality of the antiperiodic plane waves. -/
theorem Phases.Law.sum_chi (L : D.Law N) (hN : 0 < N) (q q' : ℕ) :
    ((List.range N).map fun x ↦
        D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x)).sum =
      if q' % N = q % N then (N : F) else 0 := by
  rw [list_range_sum_eq]
  simp only [L.chi_mul]
  exact L.sum_e hN q' q

/-- `FF2` (`sum_chi_cos`). The background at a site joins a momentum to its two neighbours. -/
theorem Phases.Law.sum_chi_cos (L : D.Law N) (hN : 0 < N) (q q' : ℕ) :
    ((List.range N).map fun x ↦
        D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x) * cos2 D x).sum =
      (if (q' + 1) % N = q % N then (N : F) else 0)
        + (if q' % N = (q + 1) % N then (N : F) else 0) := by
  rw [list_range_sum_eq, ← L.sum_e hN (q' + 1) q, ← L.sum_e hN q' (q + 1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : 2 * (q' + 1) * x = 2 * q' * x + 2 * x := by ring
  have h2 : 2 * (q + 1) * x = 2 * q * x + 2 * x := by ring
  rw [L.chi_mul, cos2, h1, h2, L.e_add, L.e_add, map_mul]
  ring

/-- `FF2` (`sum_chi_cos_succ`). The background at the next site, likewise, with the phase of
the step. -/
theorem Phases.Law.sum_chi_cos_succ (L : D.Law N) (hN : 0 < N) (q q' : ℕ) :
    ((List.range N).map fun x ↦
        D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x) * cos2 D (x + 1)).sum =
      D.e 2 * (if (q' + 1) % N = q % N then (N : F) else 0)
        + D.cj (D.e 2) * (if q' % N = (q + 1) % N then (N : F) else 0) := by
  rw [list_range_sum_eq, ← L.sum_e hN (q' + 1) q, ← L.sum_e hN q' (q + 1), Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h0 : 2 * (x + 1) = 2 * x + 2 := by ring
  have h1 : 2 * (q' + 1) * x = 2 * q' * x + 2 * x := by ring
  have h2 : 2 * (q + 1) * x = 2 * q * x + 2 * x := by ring
  rw [L.chi_mul, cos2, h0, h1, h2, L.e_add, L.e_add, L.e_add, map_mul, map_mul]
  ring

theorem Phases.Law.sum_sq_aux (L : D.Law N) (hN : 3 ≤ N) :
    (∑ x ∈ Finset.range N, D.e (2 * 2 * x) * D.cj (D.e (2 * 0 * x)) = 0)
      ∧ (∑ x ∈ Finset.range N, D.e (2 * 0 * x) * D.cj (D.e (2 * 2 * x)) = 0) := by
  have hN0 : 0 < N := by omega
  have h20 : ¬ (2 % N = 0 % N) := by
    rw [Nat.mod_eq_of_lt (by omega : 2 < N), Nat.zero_mod]
    omega
  have h02 : ¬ (0 % N = 2 % N) := fun h ↦ h20 h.symm
  exact ⟨by rw [L.sum_e hN0 2 0, ite_eq_right h20], by rw [L.sum_e hN0 0 2, ite_eq_right h02]⟩

/-- `FF2` (`sum_cos_sq`). -/
theorem Phases.Law.sum_cos_sq (L : D.Law N) (hN : 3 ≤ N) :
    ((List.range N).map fun x ↦ cos2 D x * cos2 D x).sum = 2 * (N : F) := by
  obtain ⟨s20, s02⟩ := L.sum_sq_aux hN
  have hsum : ∀ x, cos2 D x * cos2 D x = D.e (2 * 2 * x) * D.cj (D.e (2 * 0 * x))
      + D.e (2 * 0 * x) * D.cj (D.e (2 * 2 * x)) + 2 := fun x ↦ by
    have h4 : 2 * 2 * x = 2 * x + 2 * x := by ring
    have h0 : 2 * 0 * x = 0 := by ring
    rw [h4, h0, L.e_add, L.e_zero, map_one, map_mul, cos2]
    linear_combination (2 : F) * L.e_cj (2 * x)
  rw [list_range_sum_eq]
  simp only [hsum, Finset.sum_add_distrib, s20, s02, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- `FF2` (`sum_cos_cos_succ`). -/
theorem Phases.Law.sum_cos_cos_succ (L : D.Law N) (hN : 3 ≤ N) :
    ((List.range N).map fun x ↦ cos2 D x * cos2 D (x + 1)).sum =
      (D.e 2 + D.cj (D.e 2)) * (N : F) := by
  obtain ⟨s20, s02⟩ := L.sum_sq_aux hN
  have hsum : ∀ x, cos2 D x * cos2 D (x + 1) =
      D.e 2 * (D.e (2 * 2 * x) * D.cj (D.e (2 * 0 * x)))
        + D.cj (D.e 2) * (D.e (2 * 0 * x) * D.cj (D.e (2 * 2 * x)))
        + (D.e 2 + D.cj (D.e 2)) := fun x ↦ by
    have h4 : 2 * 2 * x = 2 * x + 2 * x := by ring
    have h0 : 2 * 0 * x = 0 := by ring
    have h1 : 2 * (x + 1) = 2 * x + 2 := by ring
    rw [cos2, cos2, h1, h4, h0, L.e_add, L.e_add, L.e_zero, map_one, map_mul, map_mul]
    linear_combination (D.e 2 + D.cj (D.e 2)) * L.e_cj (2 * x)
  rw [list_range_sum_eq]
  simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, s20, s02, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- `FF2` (`sum_cos_succ_sq`). -/
theorem Phases.Law.sum_cos_succ_sq (L : D.Law N) (hN : 3 ≤ N) :
    ((List.range N).map fun x ↦ cos2 D (x + 1) * cos2 D (x + 1)).sum = 2 * (N : F) := by
  obtain ⟨s20, s02⟩ := L.sum_sq_aux hN
  have hsum : ∀ x, cos2 D (x + 1) * cos2 D (x + 1) =
      D.e 2 * D.e 2 * (D.e (2 * 2 * x) * D.cj (D.e (2 * 0 * x)))
        + D.cj (D.e 2) * D.cj (D.e 2) * (D.e (2 * 0 * x) * D.cj (D.e (2 * 2 * x))) + 2 :=
    fun x ↦ by
    have h4 : 2 * 2 * x = 2 * x + 2 * x := by ring
    have h0 : 2 * 0 * x = 0 := by ring
    have h1 : 2 * (x + 1) = 2 * x + 2 := by ring
    rw [cos2, h1, h4, h0, L.e_add, L.e_add, L.e_zero, map_one, map_mul, map_mul]
    linear_combination (2 * (D.e (2 * x) * D.cj (D.e (2 * x)))) * L.e_cj 2
      + (2 : F) * L.e_cj (2 * x)
  rw [list_range_sum_eq]
  simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, s20, s02, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

theorem Phases.Law.cos2_real (L : D.Law N) (x : ℕ) : D.cj (cos2 D x) = cos2 D x := by
  unfold cos2
  rw [map_add, L.cj_cj]
  ring

/-- The phase a shift gives a plane wave of the momentum index `q`. -/
def ph (D : Phases F) (q : ℕ) : Shift → F
  | .back => D.cj (D.e (2 * q + 1))
  | .here => 1
  | .fwd => D.e (2 * q + 1)

/-- The plane wave of the antiperiodic momentum index `q` with a polarisation. -/
def pw {K : ℕ} (D : Phases F) (q : ℕ) (pol : Fin K → F) : Fin K → ℕ → Jet2 F :=
  fun μ y ↦ Jet2.C (pol μ * D.e ((2 * q + 1) * y))

/-- The symbol of a stencil on a polarisation at the momentum index `q`. -/
def symJ {K : ℕ} (D : Phases F) (st : Stencil K F) (q : ℕ) (pol : Fin K → F) : Jet2 F :=
  (st.map fun e ↦ e.2.2 * Jet2.C (pol e.1 * ph D q e.2.1)).sum

/-- `FF3` (`bdSign_mul_e`). A SHIFT ACTS ON A PLANE WAVE BY A PHASE: the sign of the
antiperiodic boundary is absorbed because the momenta are odd multiples of `π/N`. -/
theorem Phases.Law.bdSign_mul_e (L : D.Law N) (hN : 0 < N) (q : ℕ) {x : ℕ} (hx : x < N)
    (s : Shift) :
    (bdSign N x s : Jet2 F) * Jet2.C (D.e ((2 * q + 1) * mv N x s)) =
      Jet2.C (D.e ((2 * q + 1) * x) * ph D q s) := by
  have hcj := L.e_cj (2 * q + 1)
  cases s
  · -- one site back
    by_cases h0 : x = 0
    · subst h0
      have hmv : mv N 0 Shift.back = N - 1 := by
        change (0 + N - 1) % N = N - 1
        rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hN Nat.one_pos)]
      have hE : D.e ((2 * q + 1) * (N - 1)) * D.e (2 * q + 1) = -1 := by
        rw [← L.e_add, ← L.e_odd_mul_N q]
        congr 1
        have h1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
        calc (2 * q + 1) * (N - 1) + (2 * q + 1) = (2 * q + 1) * (N - 1 + 1) := by ring
          _ = (2 * q + 1) * N := by rw [h1]
      have hval : D.e ((2 * q + 1) * (N - 1)) = -D.cj (D.e (2 * q + 1)) := by
        linear_combination (D.cj (D.e (2 * q + 1))) * hE
          - D.e ((2 * q + 1) * (N - 1)) * hcj
      ext <;> simp [bdSign, ph, hmv, hval, L.e_zero]
    · have hmv : mv N x Shift.back = x - 1 := by
        change (x + N - 1) % N = x - 1
        have h1 : x + N - 1 = x - 1 + N := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hE : D.e ((2 * q + 1) * (x - 1)) * D.e (2 * q + 1) = D.e ((2 * q + 1) * x) := by
        rw [← L.e_add]
        congr 1
        have h1 : x - 1 + 1 = x := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
        calc (2 * q + 1) * (x - 1) + (2 * q + 1) = (2 * q + 1) * (x - 1 + 1) := by ring
          _ = (2 * q + 1) * x := by rw [h1]
      have hval : D.e ((2 * q + 1) * (x - 1)) =
          D.e ((2 * q + 1) * x) * D.cj (D.e (2 * q + 1)) := by
        linear_combination (D.cj (D.e (2 * q + 1))) * hE
          - D.e ((2 * q + 1) * (x - 1)) * hcj
      ext <;> simp [bdSign, ph, hmv, hval, h0]
  · -- no shift
    ext <;> simp [bdSign, ph, mv]
  · -- one site forward
    have hE : D.e ((2 * q + 1) * (x + 1)) = D.e ((2 * q + 1) * x) * D.e (2 * q + 1) := by
      rw [← L.e_add]
      congr 1
    by_cases h1 : x + 1 = N
    · have hmv : mv N x Shift.fwd = 0 := by
        change (x + 1) % N = 0
        rw [h1, Nat.mod_self]
      have hval : D.e ((2 * q + 1) * x) * D.e (2 * q + 1) = -1 := by
        rw [← hE, h1, L.e_odd_mul_N]
      ext <;> simp [bdSign, ph, hmv, hval, h1, L.e_zero]
    · have hmv : mv N x Shift.fwd = x + 1 := by
        change (x + 1) % N = x + 1
        exact Nat.mod_eq_of_lt (by omega)
      ext <;> simp [bdSign, ph, hmv, hE, h1]

/-- `FF3` (`evL_pw`). A stencil on a plane wave is the plane wave at the site times the symbol
of the stencil. -/
theorem Phases.Law.evL_pw {K : ℕ} (L : D.Law N) (hN : 0 < N) (st : Stencil K F) (q : ℕ)
    (pol : Fin K → F) {x : ℕ} (hx : x < N) :
    evL N st x (pw D q pol) = Jet2.C (D.e ((2 * q + 1) * x)) * symJ D st q pol := by
  unfold evL symJ pw
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)
  have h := L.bdSign_mul_e hN q hx e.2.1
  rw [Jet2.C_mul] at h
  rw [Jet2.C_mul, Jet2.C_mul]
  linear_combination (e.2.2 * Jet2.C (pol e.1)) * h

/-- The symbol of a list of terms between two polarisations at two momentum indices. -/
def symK {K : ℕ} (D : Phases F) (T : List (Term K F)) (q : ℕ) (pol : Fin K → F) (q' : ℕ)
    (pol' : Fin K → F) : Jet2 F :=
  (T.map fun t ↦ t.1 * Jet2.map D.cj (symJ D t.2.1 q pol) * symJ D t.2.2 q' pol').sum

/-- `FF4` (`pair_pw`). THE OPERATOR BETWEEN TWO PLANE WAVES: the sum over the sites of the
relative phase of the two waves times the symbol of the terms of the site. -/
theorem Phases.Law.pair_pw {K : ℕ} (L : D.Law N) (hN : 0 < N) (hK : 0 < K)
    (terms : ℕ → List (Term K F)) (q q' : ℕ) (pol pol' : Fin K → F) :
    pair D (opMat D N hK terms) (pw D q pol) (pw D q' pol') =
      ((List.range N).map fun x ↦
        Jet2.C (D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x))
          * symK D (terms x) q pol q' pol').sum := by
  rw [pair_opMat D hN hK]
  refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
  have hx' : x < N := List.mem_range.mp hx
  unfold symK
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  rw [L.evL_pw hN _ q pol hx', L.evL_pw hN _ q' pol' hx', map_mul, Jet2.map_C, Jet2.C_mul]
  ring

/-- The dependence of a jet on the two background values of a site that the terms of the
instrument have: the value at zero amplitude does not depend on them, the first coefficient is
linear in them and the second is a quadratic form in them. The three are stated through the
values at `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)`, for background values fixed by the
conjugation. -/
structure IsQuad (D : Phases F) (g : F → F → Jet2 F) : Prop where
  /-- the value at zero amplitude -/
  h0 : ∀ c0 c1, D.cj c0 = c0 → D.cj c1 = c1 → (g c0 c1).c0 = (g 0 0).c0
  /-- the first coefficient is linear -/
  h1 : ∀ c0 c1, D.cj c0 = c0 → D.cj c1 = c1 →
    (g c0 c1).c1 = c0 * (g 1 0).c1 + c1 * (g 0 1).c1
  /-- the second coefficient is a quadratic form -/
  h2 : ∀ c0 c1, D.cj c0 = c0 → D.cj c1 = c1 →
    (g c0 c1).c2 = c0 * c0 * (g 1 0).c2
      + c0 * c1 * ((g 1 1).c2 - (g 1 0).c2 - (g 0 1).c2) + c1 * c1 * (g 0 1).c2

/-- The diagonal vertex of the second order at the momentum index `q`. -/
def vtx0 {K : ℕ} (D : Phases F) (T : F → F → List (Term K F)) (q : ℕ) (pol pol' : Fin K → F) :
    F :=
  2 * (symK D (T 1 0) q pol q pol').c2
    + (D.e 2 + D.cj (D.e 2)) * ((symK D (T 1 1) q pol q pol').c2
      - (symK D (T 1 0) q pol q pol').c2 - (symK D (T 0 1) q pol q pol').c2)
    + 2 * (symK D (T 0 1) q pol q pol').c2

/-- The vertex of the first order between the momentum indices `q` and `q'`, with its
selection rule: it vanishes unless `q'` is a neighbour of `q` modulo `N`. -/
def vtx1 {K : ℕ} (D : Phases F) (N : ℕ) (T : F → F → List (Term K F)) (q : ℕ)
    (pol : Fin K → F) (q' : ℕ) (pol' : Fin K → F) : F :=
  (if (q' + 1) % N = q % N then 1 else 0)
      * ((symK D (T 1 0) q pol q' pol').c1 + D.e 2 * (symK D (T 0 1) q pol q' pol').c1)
    + (if q' % N = (q + 1) % N then 1 else 0)
      * ((symK D (T 1 0) q pol q' pol').c1 + D.cj (D.e 2) * (symK D (T 0 1) q pol q' pol').c1)

/-- `FF5` (`pair_pw_c0`). The operator at zero amplitude between two plane waves. -/
theorem Phases.Law.pair_pw_c0 {K : ℕ} (L : D.Law N) (hN : 0 < N) (hK : 0 < K)
    (T : F → F → List (Term K F))
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (q q' : ℕ) (pol pol' : Fin K → F) :
    (pair D (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) (pw D q pol)
        (pw D q' pol')).c0 =
      (if q' % N = q % N then (N : F) else 0) * (symK D (T 0 0) q pol q' pol').c0 := by
  rw [L.pair_pw hN hK, Jet2.list_sum_c0, ← L.sum_chi hN q q', ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)
  rw [Jet2.mul_c0, Jet2.C_c0, (hq q pol q' pol').h0 _ _ (L.cos2_real x) (L.cos2_real (x + 1))]

/-- `FF5` (`pair_pw_c1`). THE SELECTION RULE: the first order of the operator joins a momentum
only to its two neighbours. -/
theorem Phases.Law.pair_pw_c1 {K : ℕ} (L : D.Law N) (hN : 0 < N) (hK : 0 < K)
    (T : F → F → List (Term K F))
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (q q' : ℕ) (pol pol' : Fin K → F) :
    (pair D (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) (pw D q pol)
        (pw D q' pol')).c1 = (N : F) * vtx1 D N T q pol q' pol' := by
  rw [L.pair_pw hN hK, Jet2.list_sum_c1]
  have hx : ∀ x, (Jet2.C (D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x))
        * symK D (T (cos2 D x) (cos2 D (x + 1))) q pol q' pol').c1
      = (symK D (T 1 0) q pol q' pol').c1
          * (D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x) * cos2 D x)
        + (symK D (T 0 1) q pol q' pol').c1
          * (D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x) * cos2 D (x + 1)) :=
    fun x ↦ by
    rw [Jet2.mul_c1, Jet2.C_c0, Jet2.C_c1,
      (hq q pol q' pol').h1 _ _ (L.cos2_real x) (L.cos2_real (x + 1))]
    ring
  simp only [hx, List.sum_map_add, List.sum_map_mul_left, L.sum_chi_cos hN,
    L.sum_chi_cos_succ hN]
  unfold vtx1
  split_ifs <;> ring

/-- `FF5` (`pair_pw_c2`). The second order of the operator on the diagonal. -/
theorem Phases.Law.pair_pw_c2 {K : ℕ} (L : D.Law N) (hN : 3 ≤ N) (hK : 0 < K)
    (T : F → F → List (Term K F))
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (q : ℕ) (pol pol' : Fin K → F) :
    (pair D (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) (pw D q pol)
        (pw D q pol')).c2 = (N : F) * vtx0 D T q pol pol' := by
  have hN0 : 0 < N := by omega
  rw [L.pair_pw hN0 hK, Jet2.list_sum_c2]
  have hx : ∀ x, (Jet2.C (D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q + 1) * x))
        * symK D (T (cos2 D x) (cos2 D (x + 1))) q pol q pol').c2
      = (symK D (T 1 0) q pol q pol').c2 * (cos2 D x * cos2 D x)
        + ((symK D (T 1 1) q pol q pol').c2 - (symK D (T 1 0) q pol q pol').c2
            - (symK D (T 0 1) q pol q pol').c2) * (cos2 D x * cos2 D (x + 1))
        + (symK D (T 0 1) q pol q pol').c2 * (cos2 D (x + 1) * cos2 D (x + 1)) := fun x ↦ by
    have h1 : D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q + 1) * x) = 1 := by
      rw [mul_comm]
      exact L.e_cj _
    rw [Jet2.mul_c2, Jet2.C_c0, Jet2.C_c1, Jet2.C_c2, h1,
      (hq q pol q pol').h2 _ _ (L.cos2_real x) (L.cos2_real (x + 1))]
    ring
  simp only [hx, List.sum_map_add, List.sum_map_mul_left, L.sum_cos_sq hN,
    L.sum_cos_cos_succ hN, L.sum_cos_succ_sq hN]
  unfold vtx0
  ring

end FourierField

/-! ### The Fourier form, third part: the second-order coefficient in the plane-wave basis -/

theorem trace_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (d : ι → F) (W : Matrix ι ι F) :
    trace (Matrix.diagonal d * W) = ∑ j, d j * W j j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

theorem trace_diagonal_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (d : ι → F) (W : Matrix ι ι F) :
    trace (Matrix.diagonal d * W * (Matrix.diagonal d * W)) =
      ∑ j, ∑ k, d j * W j k * (d k * W k j) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul]

theorem trace_basis_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (U Us A : Matrix ι ι F) (d : ι → F) :
    trace (U * Matrix.diagonal d * Us * A) = ∑ j, d j * (Us * A * U) j j := by
  rw [← trace_diagonal_mul]
  calc trace (U * Matrix.diagonal d * Us * A)
      = trace (U * (Matrix.diagonal d * (Us * A))) := by simp only [Matrix.mul_assoc]
    _ = trace (Matrix.diagonal d * (Us * A) * U) := Matrix.trace_mul_comm _ _
    _ = trace (Matrix.diagonal d * (Us * A * U)) := by simp only [Matrix.mul_assoc]

theorem trace_basis_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (U Us A : Matrix ι ι F) (d : ι → F) :
    trace (U * Matrix.diagonal d * Us * A * (U * Matrix.diagonal d * Us * A)) =
      ∑ j, ∑ k, d j * (Us * A * U) j k * (d k * (Us * A * U) k j) := by
  rw [← trace_diagonal_mul_sq]
  calc trace (U * Matrix.diagonal d * Us * A * (U * Matrix.diagonal d * Us * A))
      = trace (U * (Matrix.diagonal d * (Us * A * U) * (Matrix.diagonal d * (Us * A)))) := by
        simp only [Matrix.mul_assoc]
    _ = trace (Matrix.diagonal d * (Us * A * U) * (Matrix.diagonal d * (Us * A)) * U) :=
        Matrix.trace_mul_comm _ _
    _ = trace (Matrix.diagonal d * (Us * A * U) * (Matrix.diagonal d * (Us * A * U))) := by
        simp only [Matrix.mul_assoc]

/-- `FF6` (`logDetJet2_of_eigenbasis`). If the value at zero of a matrix of jets is diagonal in
a basis `U` whose Gram matrix is `n · 1`, the second-order coefficient of `log det` is a sum
over the basis: the diagonal of the second order over the eigenvalues, minus half the square
of the first order over pairs of eigenvalues. -/
theorem logDetJet2_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (Mk : Matrix ι ι (Jet2 F)) (U Us : Matrix ι ι F) (n : F) (hn : n ≠ 0) (lam : ι → F)
    (hlam : ∀ j, lam j ≠ 0) (hUsU : Us * U = n • (1 : Matrix ι ι F))
    (h0 : Us * Mk.map Jet2.c0 * U = n • Matrix.diagonal lam) :
    logDetJet2 Mk =
      n⁻¹ * ∑ j, (lam j)⁻¹ * (Us * Mk.map Jet2.c2 * U) j j
        - (1 / 2) * (n⁻¹ * (n⁻¹ * ∑ j, ∑ k, (lam j)⁻¹ * (Us * Mk.map Jet2.c1 * U) j k
            * ((lam k)⁻¹ * (Us * Mk.map Jet2.c1 * U) k j))) := by
  have hUUs : U * Us = n • (1 : Matrix ι ι F) := by
    have h1 : (n⁻¹ • Us) * U = 1 := by
      rw [Matrix.smul_mul, hUsU, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have h2 : U * (n⁻¹ • Us) = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2
    calc U * Us = n • (n⁻¹ • (U * Us)) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = n • (1 : Matrix ι ι F) := by rw [h2]
  have hM0 : Us * Mk.map Jet2.c0 = Matrix.diagonal lam * Us := by
    have h3 := congrArg (fun X : Matrix ι ι F ↦ X * Us) h0
    simp only [Matrix.mul_assoc, hUUs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h3
    exact smul_right_injective _ hn h3
  have hd : Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Matrix.diagonal lam = (1 : Matrix ι ι F) := by
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun j ↦ (lam j)⁻¹ * lam j) = fun _ ↦ (1 : F) :=
      funext fun j ↦ inv_mul_cancel₀ (hlam j)
    rw [hf, Matrix.diagonal_one]
  have hinv : (Mk.map Jet2.c0)⁻¹ = n⁻¹ • (U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Us) := by
    apply Matrix.inv_eq_left_inv
    calc n⁻¹ • (U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Us) * Mk.map Jet2.c0
        = n⁻¹ • (U * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) * (Us * Mk.map Jet2.c0))) := by
          rw [Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = n⁻¹ • (U * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Matrix.diagonal lam * Us)) := by
          rw [hM0]
          simp only [Matrix.mul_assoc]
      _ = n⁻¹ • (U * Us) := by rw [hd, Matrix.one_mul]
      _ = 1 := by rw [hUUs, smul_smul, inv_mul_cancel₀ hn, one_smul]
  unfold logDetJet2
  rw [hinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_basis_mul, trace_basis_mul_sq]

theorem scale_cancel_one {F : Type*} [Field F] {n : F} (hn : n ≠ 0) (a v : F) :
    n⁻¹ * (a⁻¹ * (n * v)) = v / a := by
  have h : n⁻¹ * n = 1 := inv_mul_cancel₀ hn
  calc n⁻¹ * (a⁻¹ * (n * v)) = (n⁻¹ * n) * (v * a⁻¹) := by ring
    _ = v / a := by rw [h, one_mul, div_eq_mul_inv]

theorem scale_cancel_two {F : Type*} [Field F] {n : F} (hn : n ≠ 0) (a b v w : F) :
    n⁻¹ * (n⁻¹ * (a⁻¹ * (n * v) * (b⁻¹ * (n * w)))) = v * w / (a * b) := by
  have h : n⁻¹ * n = 1 := inv_mul_cancel₀ hn
  calc n⁻¹ * (n⁻¹ * (a⁻¹ * (n * v) * (b⁻¹ * (n * w))))
      = (n⁻¹ * n) * ((n⁻¹ * n) * (v * w * (a⁻¹ * b⁻¹))) := by ring
    _ = v * w / (a * b) := by rw [h, one_mul, one_mul, div_eq_mul_inv, mul_inv]

/-! ### The Fourier form, fourth part: the plane-wave basis of the box -/

section FourierMatrix

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

/-- The unit polarisation along the direction `ν`. -/
def unitPol {K : ℕ} (ν : Fin K) : Fin K → F := fun μ ↦ if μ = ν then 1 else 0

/-- The matrix of the plane waves: its column `(ν, q)` is the plane wave of the momentum index
`q` polarised along `ν`. -/
def planeU {K : ℕ} (D : Phases F) (N : ℕ) : Matrix (Fin K × Fin N) (Fin K × Fin N) F :=
  Matrix.of fun i j ↦ unitPol j.1 i.1 * D.e ((2 * j.2.val + 1) * i.2.val)

/-- The matrix of the conjugate plane waves. -/
def planeUs {K : ℕ} (D : Phases F) (N : ℕ) : Matrix (Fin K × Fin N) (Fin K × Fin N) F :=
  Matrix.of fun j i ↦ unitPol j.1 i.1 * D.cj (D.e ((2 * j.2.val + 1) * i.2.val))

theorem cj_unitPol {K : ℕ} (D : Phases F) (ν μ : Fin K) :
    D.cj (unitPol ν μ) = unitPol ν μ := by
  unfold unitPol
  split_ifs <;> simp

theorem sum_unitPol {K : ℕ} (D : Phases F) (ν ν' : Fin K) :
    ∑ μ, D.cj (unitPol ν μ) * unitPol ν' μ = if ν = ν' then (1 : F) else 0 := by
  simp only [cj_unitPol]
  unfold unitPol
  by_cases h : ν = ν'
  · subst h
    simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    by_cases h1 : μ = ν
    · subst h1
      simp [h]
    · simp [h1]

theorem Phases.Law.sum_chi_fin (L : D.Law N) (hN : 0 < N) (q q' : ℕ) :
    ∑ x : Fin N, D.cj (D.e ((2 * q + 1) * x.val)) * D.e ((2 * q' + 1) * x.val) =
      if q' % N = q % N then (N : F) else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun x ↦ D.cj (D.e ((2 * q + 1) * x)) * D.e ((2 * q' + 1) * x)) N, ← list_range_sum_eq,
    L.sum_chi hN]

/-- `FF7` (`planeUs_mul_planeU`). The plane waves are orthogonal: their Gram matrix is `N`. -/
theorem Phases.Law.planeUs_mul_planeU {K : ℕ} (L : D.Law N) (hN : 0 < N) :
    (planeUs D N : Matrix (Fin K × Fin N) (Fin K × Fin N) F) * planeU D N =
      (N : F) • (1 : Matrix (Fin K × Fin N) (Fin K × Fin N) F) := by
  refine Matrix.ext fun j k ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [planeUs, planeU, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hfac : ∀ (μ : Fin K) (x : Fin N),
      unitPol j.1 μ * D.cj (D.e ((2 * j.2.val + 1) * x.val))
          * (unitPol k.1 μ * D.e ((2 * k.2.val + 1) * x.val))
        = (unitPol j.1 μ * unitPol k.1 μ)
          * (D.cj (D.e ((2 * j.2.val + 1) * x.val)) * D.e ((2 * k.2.val + 1) * x.val)) :=
    fun μ x ↦ by ring
  simp only [hfac, ← Finset.mul_sum, L.sum_chi_fin hN, ← Finset.sum_mul]
  have hpol : ∑ μ, (unitPol j.1 μ : F) * unitPol k.1 μ = if j.1 = k.1 then (1 : F) else 0 := by
    have h := sum_unitPol D j.1 k.1
    simpa only [cj_unitPol] using h
  rw [hpol, Nat.mod_eq_of_lt k.2.isLt, Nat.mod_eq_of_lt j.2.isLt]
  by_cases h1 : j.1 = k.1
  · by_cases h2 : k.2.val = j.2.val
    · have hjk : j = k := Prod.ext h1 (Fin.ext h2.symm)
      simp [h2, hjk]
    · have hjk : j ≠ k := fun h ↦ h2 (by rw [h])
      simp [h1, h2, hjk]
  · have hjk : j ≠ k := fun h ↦ h1 (by rw [h])
    simp [h1, hjk]

/-- `FF7` (`planeUs_mul_mul_planeU_apply`). The entries of a matrix of jets in the plane-wave
basis are its pairings between plane waves. -/
theorem planeUs_mul_mul_planeU_apply {K : ℕ} (D : Phases F) (N : ℕ)
    (M : Matrix (Fin K × Fin N) (Fin K × Fin N) (Jet2 F)) (pr : Jet2 F → F)
    (hsum : ∀ (s : Finset (Fin K × Fin N)) (g : Fin K × Fin N → Jet2 F),
      pr (∑ i ∈ s, g i) = ∑ i ∈ s, pr (g i))
    (hC : ∀ (a b : F) (m : Jet2 F), pr (Jet2.C a * m * Jet2.C b) = a * pr m * b)
    (j k : Fin K × Fin N) :
    (planeUs D N * M.map pr * planeU D N : Matrix (Fin K × Fin N) (Fin K × Fin N) F) j k =
      pr (pair D M (pw D j.2.val (unitPol j.1)) (pw D k.2.val (unitPol k.1))) := by
  unfold pair
  simp only [hsum, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [planeUs, planeU, Matrix.of_apply, Matrix.map_apply, pw, Jet2.map_C, hC, map_mul,
    cj_unitPol]

/-- The momentum-space form of the second-order coefficient of `log det`: the diagonal vertex
of the second order over the propagator, minus half the product of the two vertices of the
first order over the two propagators. The vertices carry the selection rule, so the double sum
runs over neighbouring momenta only. -/
noncomputable def momLog {K : ℕ} (D : Phases F) (N : ℕ) (T : F → F → List (Term K F))
    (lam : ℕ → F) : F :=
  ∑ j : Fin K × Fin N, vtx0 D T j.2.val (unitPol j.1) (unitPol j.1) / lam j.2.val
    - (1 / 2) * ∑ j : Fin K × Fin N, ∑ k : Fin K × Fin N,
        vtx1 D N T j.2.val (unitPol j.1) k.2.val (unitPol k.1)
          * vtx1 D N T k.2.val (unitPol k.1) j.2.val (unitPol j.1)
          / (lam j.2.val * lam k.2.val)

/-- `FF8` (`logDetJet2_opMat`). THE FOURIER FORM. For a family of terms whose symbols depend on
the two background values of a site as the instrument's do (`IsQuad`), whose symbol at zero
amplitude is `lam q` times the pairing of the polarisations (the Feynman-gauge identity), with
`lam q ≠ 0`, on a box of side `N ≥ 3` with `N ≠ 0` in the field: the second-order coefficient
of `log det` of the operator is its momentum-space form. -/
theorem Phases.Law.logDetJet2_opMat {K : ℕ} (L : D.Law N) (hN : 3 ≤ N)
    (hNF : (N : F) ≠ 0) (hK : 0 < K) (T : F → F → List (Term K F)) (lam : ℕ → F)
    (hlam : ∀ q, lam q ≠ 0)
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (hfe : ∀ q pol pol',
      (symK D (T 0 0) q pol q pol').c0 = lam q * ∑ μ, D.cj (pol μ) * pol' μ) :
    logDetJet2 (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) = momLog D N T lam := by
  have hN0 : 0 < N := by omega
  have hc0 := planeUs_mul_mul_planeU_apply D N
    (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) Jet2.c0 (fun s g ↦ Jet2.sum_c0 s g)
    (fun a b m ↦ by simp)
  have hc1 := planeUs_mul_mul_planeU_apply D N
    (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) Jet2.c1 (fun s g ↦ Jet2.sum_c1 s g)
    (fun a b m ↦ by simp)
  have hc2 := planeUs_mul_mul_planeU_apply D N
    (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) Jet2.c2 (fun s g ↦ Jet2.sum_c2 s g)
    (fun a b m ↦ by simp)
  -- the value at zero is diagonal in the plane-wave basis
  have h0 : planeUs D N * (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))).map Jet2.c0
      * planeU D N = (N : F) • Matrix.diagonal fun j : Fin K × Fin N ↦ lam j.2.val := by
    refine Matrix.ext fun j k ↦ ?_
    rw [hc0 j k, L.pair_pw_c0 hN0 hK T hq, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Nat.mod_eq_of_lt k.2.isLt, Nat.mod_eq_of_lt j.2.isLt]
    by_cases hjk : j = k
    · subst hjk
      rw [hfe, sum_unitPol]
      simp
    · by_cases h2 : k.2.val = j.2.val
      · have h1 : j.1 ≠ k.1 := fun h1 ↦ hjk (Prod.ext h1 (Fin.ext h2.symm))
        rw [h2, hfe, sum_unitPol]
        simp [h1, hjk]
      · simp [h2, hjk]
  rw [logDetJet2_of_eigenbasis _ (planeU D N) (planeUs D N) (N : F) hNF
    (fun j : Fin K × Fin N ↦ lam j.2.val) (fun j ↦ hlam _) (L.planeUs_mul_planeU hN0) h0]
  simp only [hc1, hc2, L.pair_pw_c1 hN0 hK T hq, L.pair_pw_c2 hN hK T hq]
  unfold momLog
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ scale_cancel_one hNF _ _
  · congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ scale_cancel_two hNF _ _ _ _

end FourierMatrix

/-! ### The Fourier form, fifth part: the dependence on the background is closed under the ring
operations -/

section QuadClosure

variable {F : Type*} [Field F] {D : Phases F}

theorem IsQuad.scalar (D : Phases F) (j : Jet2 F) (hj1 : j.c1 = 0) (hj2 : j.c2 = 0) :
    IsQuad D fun _ _ ↦ j where
  h0 _ _ _ _ := rfl
  h1 c0 c1 _ _ := by
    simp only [hj1]
    ring
  h2 c0 c1 _ _ := by
    simp only [hj2]
    ring

theorem IsQuad.const (D : Phases F) (r : F) : IsQuad D fun _ _ ↦ Jet2.C r :=
  IsQuad.scalar D _ rfl rfl

theorem IsQuad.one (D : Phases F) : IsQuad D fun _ _ ↦ (1 : Jet2 F) :=
  IsQuad.scalar D _ rfl rfl

theorem IsQuad.zero (D : Phases F) : IsQuad D fun _ _ ↦ (0 : Jet2 F) :=
  IsQuad.scalar D _ rfl rfl

theorem IsQuad.add {g h : F → F → Jet2 F} (hg : IsQuad D g) (hh : IsQuad D h) :
    IsQuad D fun c0 c1 ↦ g c0 c1 + h c0 c1 where
  h0 c0 c1 hc0 hc1 := by
    simp only [Jet2.add_c0, hg.h0 c0 c1 hc0 hc1, hh.h0 c0 c1 hc0 hc1]
  h1 c0 c1 hc0 hc1 := by
    simp only [Jet2.add_c1, hg.h1 c0 c1 hc0 hc1, hh.h1 c0 c1 hc0 hc1]
    ring
  h2 c0 c1 hc0 hc1 := by
    simp only [Jet2.add_c2, hg.h2 c0 c1 hc0 hc1, hh.h2 c0 c1 hc0 hc1]
    ring

theorem IsQuad.neg {g : F → F → Jet2 F} (hg : IsQuad D g) :
    IsQuad D fun c0 c1 ↦ -g c0 c1 where
  h0 c0 c1 hc0 hc1 := by
    simp only [Jet2.neg_c0, hg.h0 c0 c1 hc0 hc1]
  h1 c0 c1 hc0 hc1 := by
    simp only [Jet2.neg_c1, hg.h1 c0 c1 hc0 hc1]
    ring
  h2 c0 c1 hc0 hc1 := by
    simp only [Jet2.neg_c2, hg.h2 c0 c1 hc0 hc1]
    ring

theorem IsQuad.sub {g h : F → F → Jet2 F} (hg : IsQuad D g) (hh : IsQuad D h) :
    IsQuad D fun c0 c1 ↦ g c0 c1 - h c0 c1 := by
  simpa only [sub_eq_add_neg] using hg.add hh.neg

/-- The product of two jets that depend on the background as the instrument's do depends on it
in the same way: the value at zero is constant, the first coefficient linear, the second a
quadratic form. -/
theorem IsQuad.mul {g h : F → F → Jet2 F} (hg : IsQuad D g) (hh : IsQuad D h) :
    IsQuad D fun c0 c1 ↦ g c0 c1 * h c0 c1 := by
  have z : D.cj 0 = 0 := map_zero _
  have o : D.cj 1 = 1 := map_one _
  have g10 := hg.h0 1 0 o z
  have g01 := hg.h0 0 1 z o
  have g11 := hg.h0 1 1 o o
  have h10 := hh.h0 1 0 o z
  have h01 := hh.h0 0 1 z o
  have h11 := hh.h0 1 1 o o
  have g11' := hg.h1 1 1 o o
  have h11' := hh.h1 1 1 o o
  refine ⟨fun c0 c1 hc0 hc1 ↦ ?_, fun c0 c1 hc0 hc1 ↦ ?_, fun c0 c1 hc0 hc1 ↦ ?_⟩
  · simp only [Jet2.mul_c0, hg.h0 c0 c1 hc0 hc1, hh.h0 c0 c1 hc0 hc1]
  · simp only [Jet2.mul_c1, hg.h0 c0 c1 hc0 hc1, hh.h0 c0 c1 hc0 hc1,
      hg.h1 c0 c1 hc0 hc1, hh.h1 c0 c1 hc0 hc1, g10, g01, h10, h01]
    ring
  · simp only [Jet2.mul_c2, hg.h0 c0 c1 hc0 hc1,
      hh.h0 c0 c1 hc0 hc1, hg.h1 c0 c1 hc0 hc1, hh.h1 c0 c1 hc0 hc1, hg.h2 c0 c1 hc0 hc1,
      hh.h2 c0 c1 hc0 hc1, g10, g01, g11, h10, h01, h11, g11', h11']
    ring

theorem IsQuad.map_cj {g : F → F → Jet2 F} (hg : IsQuad D g) :
    IsQuad D fun c0 c1 ↦ Jet2.map D.cj (g c0 c1) where
  h0 c0 c1 hc0 hc1 := by
    simp only [Jet2.map_c0, hg.h0 c0 c1 hc0 hc1]
  h1 c0 c1 hc0 hc1 := by
    simp only [Jet2.map_c1, hg.h1 c0 c1 hc0 hc1, map_add, map_mul, hc0, hc1]
  h2 c0 c1 hc0 hc1 := by
    simp only [Jet2.map_c2, hg.h2 c0 c1 hc0 hc1, map_add, map_sub, map_mul, hc0, hc1]

/-- A linear form in the two background values. -/
def IsLin (a : F → F → F) : Prop := ∃ α β : F, ∀ c0 c1, a c0 c1 = α * c0 + β * c1

theorem isLin_fst : IsLin fun (c0 _ : F) ↦ c0 := ⟨1, 0, fun c0 c1 ↦ by ring⟩

theorem isLin_snd : IsLin fun (_ c1 : F) ↦ c1 := ⟨0, 1, fun c0 c1 ↦ by ring⟩

theorem isLin_diff : IsLin fun (c0 c1 : F) ↦ c1 - c0 := ⟨-1, 1, fun c0 c1 ↦ by ring⟩

theorem isLin_zero : IsLin fun (_ _ : F) ↦ (0 : F) := ⟨0, 0, fun c0 c1 ↦ by ring⟩

/-- The jet of the exponential of a linear form of the background. -/
theorem IsQuad.expJet (D : Phases F) (ph : F) (minus : Bool) {a : F → F → F} (ha : IsLin a) :
    IsQuad D fun c0 c1 ↦ jexp D ph minus (a c0 c1) := by
  obtain ⟨α, β, h⟩ := ha
  cases minus <;>
    refine ⟨fun c0 c1 _ _ ↦ ?_, fun c0 c1 _ _ ↦ ?_, fun c0 c1 _ _ ↦ ?_⟩ <;>
    simp [jexp, dbl, h] <;> ring

/-- The weight of the `(1, 2)` plaquette. -/
theorem IsQuad.plaqWeight (D : Phases F) {d : F → F → F} (hd : IsLin d) :
    IsQuad D fun c0 c1 ↦ (⟨1, 0, -dbl (d c0 c1 * d c0 c1)⟩ : Jet2 F) := by
  obtain ⟨α, β, h⟩ := hd
  refine ⟨fun c0 c1 _ _ ↦ rfl, fun c0 c1 _ _ ↦ ?_, fun c0 c1 _ _ ↦ ?_⟩
  · simp
  · simp only [h, dbl]
    ring

/-- The weight of the magnetic-moment terms. -/
theorem IsQuad.spinWeight (D : Phases F) {d : F → F → F} (hd : IsLin d) :
    IsQuad D fun c0 c1 ↦ (⟨0, dbl (d c0 c1), 0⟩ : Jet2 F) := by
  obtain ⟨α, β, h⟩ := hd
  refine ⟨fun c0 c1 _ _ ↦ rfl, fun c0 c1 _ _ ↦ ?_, fun c0 c1 _ _ ↦ ?_⟩
  · simp only [h, dbl]
    ring
  · simp

theorem symJ_cons {K : ℕ} (D : Phases F) (e : Fin K × Shift × Jet2 F) (st : Stencil K F)
    (q : ℕ) (pol : Fin K → F) :
    symJ D (e :: st) q pol = e.2.2 * Jet2.C (pol e.1 * ph D q e.2.1) + symJ D st q pol := by
  simp [symJ]

theorem symJ_append {K : ℕ} (D : Phases F) (st st' : Stencil K F) (q : ℕ) (pol : Fin K → F) :
    symJ D (st ++ st') q pol = symJ D st q pol + symJ D st' q pol := by
  simp [symJ]

theorem symK_cons {K : ℕ} (D : Phases F) (t : Term K F) (T : List (Term K F)) (q : ℕ)
    (pol : Fin K → F) (q' : ℕ) (pol' : Fin K → F) :
    symK D (t :: T) q pol q' pol' =
      t.1 * Jet2.map D.cj (symJ D t.2.1 q pol) * symJ D t.2.2 q' pol'
        + symK D T q pol q' pol' := by
  simp [symK]

theorem symK_append {K : ℕ} (D : Phases F) (T T' : List (Term K F)) (q : ℕ)
    (pol : Fin K → F) (q' : ℕ) (pol' : Fin K → F) :
    symK D (T ++ T') q pol q' pol' = symK D T q pol q' pol' + symK D T' q pol q' pol' := by
  simp [symK]

theorem IsQuad.sym_nil {K : ℕ} (D : Phases F) (q : ℕ) (pol : Fin K → F) :
    IsQuad D fun _ _ ↦ symJ D ([] : Stencil K F) q pol :=
  IsQuad.zero D

theorem IsQuad.sym_cons {K : ℕ} {q : ℕ} {pol : Fin K → F} (μ : Fin K) (s : Shift)
    {u : F → F → Jet2 F} {st : F → F → Stencil K F} (hu : IsQuad D u)
    (hst : IsQuad D fun c0 c1 ↦ symJ D (st c0 c1) q pol) :
    IsQuad D fun c0 c1 ↦ symJ D ((μ, s, u c0 c1) :: st c0 c1) q pol := by
  simp only [symJ_cons]
  exact (hu.mul (IsQuad.const D (pol μ * ph D q s))).add hst

theorem IsQuad.sym_append {K : ℕ} {q : ℕ} {pol : Fin K → F} {st st' : F → F → Stencil K F}
    (h : IsQuad D fun c0 c1 ↦ symJ D (st c0 c1) q pol)
    (h' : IsQuad D fun c0 c1 ↦ symJ D (st' c0 c1) q pol) :
    IsQuad D fun c0 c1 ↦ symJ D (st c0 c1 ++ st' c0 c1) q pol := by
  simp only [symJ_append]
  exact h.add h'

theorem IsQuad.terms_nil {K : ℕ} (D : Phases F) (q : ℕ) (pol : Fin K → F) (q' : ℕ)
    (pol' : Fin K → F) :
    IsQuad D fun _ _ ↦ symK D ([] : List (Term K F)) q pol q' pol' :=
  IsQuad.zero D

/-- A term whose weight and whose two stencils depend on the background as the instrument's do
has a symbol that does. -/
theorem IsQuad.terms_cons {K : ℕ} {q : ℕ} {pol : Fin K → F} {q' : ℕ} {pol' : Fin K → F}
    {w : F → F → Jet2 F} {s1 s2 : F → F → Stencil K F} {T : F → F → List (Term K F)}
    (hw : IsQuad D w) (h1 : IsQuad D fun c0 c1 ↦ symJ D (s1 c0 c1) q pol)
    (h2 : IsQuad D fun c0 c1 ↦ symJ D (s2 c0 c1) q' pol')
    (hT : IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol') :
    IsQuad D fun c0 c1 ↦
      symK D ((w c0 c1, s1 c0 c1, s2 c0 c1) :: T c0 c1) q pol q' pol' := by
  simp only [symK_cons]
  exact ((hw.mul h1.map_cj).mul h2).add hT

theorem IsQuad.terms_append {K : ℕ} {q : ℕ} {pol : Fin K → F} {q' : ℕ} {pol' : Fin K → F}
    {T T' : F → F → List (Term K F)}
    (h : IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (h' : IsQuad D fun c0 c1 ↦ symK D (T' c0 c1) q pol q' pol') :
    IsQuad D fun c0 c1 ↦ symK D (T c0 c1 ++ T' c0 c1) q pol q' pol' := by
  simp only [symK_append]
  exact h.add h'

theorem IsQuad.terms_ite {K : ℕ} {q : ℕ} {pol : Fin K → F} {q' : ℕ} {pol' : Fin K → F}
    (b : Bool) {T T' : F → F → List (Term K F)}
    (h : IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (h' : IsQuad D fun c0 c1 ↦ symK D (T' c0 c1) q pol q' pol') :
    IsQuad D fun c0 c1 ↦ symK D (if b then T c0 c1 else T' c0 c1) q pol q' pol' := by
  cases b
  · simpa only [Bool.false_eq_true, ite_false] using h'
  · simpa only [ite_true] using h

end QuadClosure

/-! ### The Fourier form of the instrument -/

section Instrument

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

theorem stU1_isQuad (D : Phases F) (q : ℕ) (pol : Fin 4 → F) :
    IsQuad D fun _ _ ↦ symJ D (stU1 : Stencil 4 F) q pol :=
  IsQuad.sym_cons 0 .here (IsQuad.one D) (IsQuad.sym_nil D q pol)

theorem stU2_isQuad (D : Phases F) (q : ℕ) (pol : Fin 4 → F) :
    IsQuad D fun _ _ ↦ symJ D (stU2 : Stencil 4 F) q pol :=
  IsQuad.sym_cons 1 .fwd (IsQuad.one D) (IsQuad.sym_nil D q pol)

theorem stU3_isQuad (D : Phases F) (E2 : F) (q : ℕ) (pol : Fin 4 → F) {a1 : F → F → F}
    (h1 : IsLin a1) :
    IsQuad D fun c0 c1 ↦ symJ D (stU3 D E2 (a1 c0 c1)) q pol :=
  IsQuad.sym_cons 0 .here (IsQuad.expJet D E2 true h1).neg (IsQuad.sym_nil D q pol)

theorem stU4_isQuad (D : Phases F) (q : ℕ) (pol : Fin 4 → F) {dc : F → F → F}
    (hc : IsLin dc) :
    IsQuad D fun c0 c1 ↦ symJ D (stU4 D (dc c0 c1)) q pol :=
  IsQuad.sym_cons 1 .here (IsQuad.expJet D 1 true hc).neg (IsQuad.sym_nil D q pol)

theorem stF12_isQuad (D : Phases F) (E2 : F) (q : ℕ) (pol : Fin 4 → F) {a1 dc : F → F → F}
    (h1 : IsLin a1) (hc : IsLin dc) :
    IsQuad D fun c0 c1 ↦ symJ D (stF12 D E2 (a1 c0 c1) (dc c0 c1)) q pol :=
  IsQuad.sym_append
    (IsQuad.sym_append (IsQuad.sym_append (stU1_isQuad D q pol) (stU2_isQuad D q pol))
      (stU3_isQuad D E2 q pol h1))
    (stU4_isQuad D q pol hc)

theorem stF1_isQuad (D : Phases F) (ν : Fin 4) (Eν : F) (q : ℕ) (pol : Fin 4 → F) :
    IsQuad D fun _ _ ↦ symJ D (stF1 ν Eν) q pol :=
  IsQuad.sym_cons 0 .here ((IsQuad.one D).sub (IsQuad.const D Eν))
    (IsQuad.sym_cons ν .fwd (IsQuad.one D)
      (IsQuad.sym_cons ν .here (IsQuad.one D).neg (IsQuad.sym_nil D q pol)))

theorem stF2_isQuad (D : Phases F) (ν : Fin 4) (E2 Eν : F) (q : ℕ) (pol : Fin 4 → F)
    {a0 : F → F → F} (h0 : IsLin a0) :
    IsQuad D fun c0 c1 ↦ symJ D (stF2 D ν E2 Eν (a0 c0 c1)) q pol :=
  IsQuad.sym_cons 1 .here ((IsQuad.one D).sub (IsQuad.const D Eν))
    (IsQuad.sym_cons ν .here ((IsQuad.expJet D E2 true h0).sub (IsQuad.one D))
      (IsQuad.sym_nil D q pol))

theorem stF34_isQuad (D : Phases F) (E3 E4 : F) (q : ℕ) (pol : Fin 4 → F) :
    IsQuad D fun _ _ ↦ symJ D (stF34 E3 E4) q pol :=
  IsQuad.sym_cons 2 .here ((IsQuad.one D).sub (IsQuad.const D E4))
    (IsQuad.sym_cons 3 .here ((IsQuad.const D E3).sub (IsQuad.one D)) (IsQuad.sym_nil D q pol))

theorem stG_isQuad (D : Phases F) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F) {a0 : F → F → F}
    (h0 : IsLin a0) :
    IsQuad D fun c0 c1 ↦ symJ D (stG D E2 E3 E4 (a0 c0 c1)) q pol :=
  IsQuad.sym_cons 0 .here (IsQuad.one D)
    (IsQuad.sym_cons 0 .back (IsQuad.one D).neg
      (IsQuad.sym_cons 1 .here ((IsQuad.one D).sub (IsQuad.expJet D (D.cj E2) false h0))
        (IsQuad.sym_cons 2 .here ((IsQuad.one D).sub (IsQuad.const D (D.cj E3)))
          (IsQuad.sym_cons 3 .here ((IsQuad.one D).sub (IsQuad.const D (D.cj E4)))
            (IsQuad.sym_nil D q pol)))))

theorem spinTerms_isQuad (D : Phases F) (E2 : F) (q : ℕ) (pol : Fin 4 → F) (q' : ℕ)
    (pol' : Fin 4 → F) {a1 dc d : F → F → F} (h1 : IsLin a1) (hc : IsLin dc) (hd : IsLin d) :
    IsQuad D fun c0 c1 ↦
      symK D (spinTerms D E2 (a1 c0 c1) (dc c0 c1) (d c0 c1)) q pol q' pol' := by
  have w : IsQuad D fun c0 c1 ↦ Jet2.C D.ii * (⟨0, dbl (d c0 c1), 0⟩ : Jet2 F) :=
    (IsQuad.const D D.ii).mul (IsQuad.spinWeight D hd)
  have u1 := stU1_isQuad D q pol
  have u2 := stU2_isQuad D q pol
  have u3 := stU3_isQuad D E2 q pol h1
  have u4 := stU4_isQuad D q pol hc
  have v1 := stU1_isQuad D q' pol'
  have v2 := stU2_isQuad D q' pol'
  have v3 := stU3_isQuad D E2 q' pol' h1
  have v4 := stU4_isQuad D q' pol' hc
  have n := IsQuad.terms_nil D q pol q' pol'
  exact IsQuad.terms_cons w u1 v2 (IsQuad.terms_cons w.neg u2 v1
    (IsQuad.terms_cons w u1 v3 (IsQuad.terms_cons w.neg u3 v1
    (IsQuad.terms_cons w u1 v4 (IsQuad.terms_cons w.neg u4 v1
    (IsQuad.terms_cons w u2 v3 (IsQuad.terms_cons w.neg u3 v2
    (IsQuad.terms_cons w u2 v4 (IsQuad.terms_cons w.neg u4 v2
    (IsQuad.terms_cons w u3 v4 (IsQuad.terms_cons w.neg u4 v3 n)))))))))))

theorem vecTermsCore_isQuad (D : Phases F) (spinOn : Bool) (E2 E3 E4 : F) (q : ℕ)
    (pol : Fin 4 → F) (q' : ℕ) (pol' : Fin 4 → F) {a0 a1 dc d : F → F → F} (h0 : IsLin a0)
    (h1 : IsLin a1) (hc : IsLin dc) (hd : IsLin d) :
    IsQuad D fun c0 c1 ↦
      symK D (vecTermsCore D spinOn E2 E3 E4 (a0 c0 c1) (a1 c0 c1) (dc c0 c1) (d c0 c1))
        q pol q' pol' :=
  IsQuad.terms_append
    (IsQuad.terms_append
      (IsQuad.terms_cons (IsQuad.plaqWeight D hd) (stF12_isQuad D E2 q pol h1 hc)
        (stF12_isQuad D E2 q' pol' h1 hc) (IsQuad.terms_nil D q pol q' pol'))
      (IsQuad.terms_ite spinOn (spinTerms_isQuad D E2 q pol q' pol' h1 hc hd)
        (IsQuad.terms_nil D q pol q' pol')))
    (IsQuad.terms_cons (IsQuad.one D) (stF1_isQuad D 2 E3 q pol) (stF1_isQuad D 2 E3 q' pol')
      (IsQuad.terms_cons (IsQuad.one D) (stF1_isQuad D 3 E4 q pol)
        (stF1_isQuad D 3 E4 q' pol')
        (IsQuad.terms_cons (IsQuad.one D) (stF2_isQuad D 2 E2 E3 q pol h0)
          (stF2_isQuad D 2 E2 E3 q' pol' h0)
          (IsQuad.terms_cons (IsQuad.one D) (stF2_isQuad D 3 E2 E4 q pol h0)
            (stF2_isQuad D 3 E2 E4 q' pol' h0)
            (IsQuad.terms_cons (IsQuad.one D) (stF34_isQuad D E3 E4 q pol)
              (stF34_isQuad D E3 E4 q' pol')
              (IsQuad.terms_cons (IsQuad.one D) (stG_isQuad D E2 E3 E4 q pol h0)
                (stG_isQuad D E2 E3 E4 q' pol' h0) (IsQuad.terms_nil D q pol q' pol')))))))

/-- `FF9` (`vecTerms_isQuad`). The symbols of the vector terms depend on the two background
values of a site as `IsQuad` asks. -/
theorem vecTerms_isQuad (D : Phases F) (c s : Bool) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F)
    (q' : ℕ) (pol' : Fin 4 → F) :
    IsQuad D fun c0 c1 ↦ symK D (vecTerms D c s E2 E3 E4 c0 c1) q pol q' pol' := by
  cases c
  · exact vecTermsCore_isQuad D false E2 E3 E4 q pol q' pol' isLin_zero isLin_zero isLin_zero
      isLin_diff
  · exact vecTermsCore_isQuad D s E2 E3 E4 q pol q' pol' isLin_fst isLin_snd isLin_diff
      isLin_diff

/-- `FF9` (`ghTerms_isQuad`). The same for the ghost terms, which read the background at the
site only. -/
theorem ghTerms_isQuad (D : Phases F) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 1 → F) (q' : ℕ)
    (pol' : Fin 1 → F) :
    IsQuad D fun c0 _ ↦ symK D (ghTerms D E2 E3 E4 c0) q pol q' pol' := by
  refine ⟨fun c0 c1 hc0 hc1 ↦ ?_, fun c0 c1 hc0 hc1 ↦ ?_, fun c0 c1 hc0 hc1 ↦ ?_⟩ <;>
    simp [symK, symJ, ghTerms, jexp, dbl, ph, hc0] <;>
    ring

/-- The denominator of the free propagator: the sum over the four directions of
`(1 − e^{ik})(1 − e^{−ik})`, the momentum of direction 1 at the index `q`. -/
def lamOf (D : Phases F) (E2 E3 E4 : F) (q : ℕ) : F :=
  (1 - D.e (2 * q + 1)) * (1 - D.cj (D.e (2 * q + 1))) + (1 - E2) * (1 - D.cj E2)
    + (1 - E3) * (1 - D.cj E3) + (1 - E4) * (1 - D.cj E4)

/-- `FF9` (`vecTerms_feynman`). THE FEYNMAN-GAUGE IDENTITY ON PLANE WAVES: at zero amplitude the
symbol of the vector terms is the free propagator's denominator times the pairing of the
polarisations. -/
theorem Phases.Law.vecTerms_feynman (L : D.Law N) (c s : Bool) (E2 E3 E4 : F) (q : ℕ)
    (pol pol' : Fin 4 → F) :
    (symK D (vecTerms D c s E2 E3 E4 0 0) q pol q pol').c0 =
      lamOf D E2 E3 E4 q * ∑ μ, D.cj (pol μ) * pol' μ := by
  cases c <;> cases s <;>
    simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3,
      stU4, stF1, stF2, stF34, stG, jexp, dbl, ph, lamOf, Fin.sum_univ_four, L.cj_cj] <;>
    ring

/-- `FF9` (`ghTerms_feynman`). The same for the ghost terms. -/
theorem ghTerms_feynman (D : Phases F) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 1 → F) :
    (symK D (ghTerms D E2 E3 E4 0) q pol q pol').c0 =
      lamOf D E2 E3 E4 q * ∑ μ, D.cj (pol μ) * pol' μ := by
  simp [symK, symJ, ghTerms, jexp, dbl, ph, lamOf]
  ring

/-- `FF10` (`vecOp_logDetJet2`). THE FOURIER FORM OF THE VECTOR OPERATOR, charged or neutral,
with or without its magnetic-moment terms, in any field with the laws of the phases. -/
theorem Phases.Law.vecOp_logDetJet2 (L : D.Law N) (hN : 3 ≤ N) (hNF : (N : F) ≠ 0)
    (c s : Bool) (n2 n3 n4 : ℕ)
    (hlam : ∀ q, lamOf D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1)) q ≠ 0) :
    logDetJet2 (vecOp D N c s n2 n3 n4) =
      momLog D N (fun c0 c1 ↦ vecTerms D c s (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1))
        (D.e (2 * n4 + 1)) c0 c1)
        (lamOf D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1))) :=
  L.logDetJet2_opMat hN hNF (by decide)
    (fun c0 c1 ↦ vecTerms D c s (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1)) c0 c1)
    _ hlam (fun q pol q' pol' ↦ vecTerms_isQuad D c s _ _ _ q pol q' pol')
    (fun q pol pol' ↦ L.vecTerms_feynman c s _ _ _ q pol pol')

/-- `FF10` (`ghOp_logDetJet2`). THE FOURIER FORM OF THE GHOST OPERATOR. -/
theorem Phases.Law.ghOp_logDetJet2 (L : D.Law N) (hN : 3 ≤ N) (hNF : (N : F) ≠ 0)
    (n2 n3 n4 : ℕ)
    (hlam : ∀ q, lamOf D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1)) q ≠ 0) :
    logDetJet2 (ghOp D N n2 n3 n4) =
      momLog D N (fun c0 _ ↦ ghTerms D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1))
        (D.e (2 * n4 + 1)) c0)
        (lamOf D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1))) :=
  L.logDetJet2_opMat hN hNF (by decide)
    (fun c0 _ ↦ ghTerms D (D.e (2 * n2 + 1)) (D.e (2 * n3 + 1)) (D.e (2 * n4 + 1)) c0)
    _ hlam (fun q pol q' pol' ↦ ghTerms_isQuad D _ _ _ q pol q' pol')
    (fun q pol pol' ↦ ghTerms_feynman D _ _ _ q pol pol')

end Instrument

/-! ### The Fourier form of the reading over the complex numbers -/

/-- `FF11` (`complexPhases_law`). The phases of the complex numbers obey the laws. -/
theorem complexPhases_law (N : ℕ) (hN : 0 < N) : (complexPhases N).Law N where
  e_add m n := by
    simp only [complexPhases]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  e_zero := by simp [complexPhases]
  e_N := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [complexPhases]
    rw [mul_div_assoc, div_self hN', mul_one, Complex.exp_pi_mul_I]
  e_cj m := by
    have h : (starRingEnd ℂ) (↑Real.pi * Complex.I * ↑m / ↑N)
        = -(↑Real.pi * Complex.I * ↑m / ↑N) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
      ring
    simp only [complexPhases]
    rw [← Complex.exp_conj, ← Complex.exp_add, h, add_neg_cancel, Complex.exp_zero]
  cj_cj r := Complex.conj_conj r
  prim j hj := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [complexPhases] at hj
    rw [Complex.exp_eq_one_iff] at hj
    obtain ⟨n, hn⟩ := hj
    have h1 : (Real.pi : ℂ) * Complex.I * ((2 * j : ℕ) : ℂ)
        = n * (2 * Real.pi * Complex.I) * N := (div_eq_iff hN').mp hn
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (j : ℂ)
        = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * N) := by
      push_cast at h1
      linear_combination h1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : (j : ℂ) = (n : ℂ) * N := mul_left_cancel₀ hpi h2
    have h4 : (j : ℤ) = n * N := by exact_mod_cast h3
    exact Int.natCast_dvd_natCast.mp ⟨n, by rw [h4]; ring⟩

theorem complex_e_odd_ne_one (N : ℕ) (hN : 0 < N) (q : ℕ) :
    (complexPhases N).e (2 * q + 1) ≠ 1 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro h
  simp only [complexPhases] at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (Real.pi : ℂ) * Complex.I * ((2 * q + 1 : ℕ) : ℂ)
      = n * (2 * Real.pi * Complex.I) * N := (div_eq_iff hN').mp hn
  have h2 : ((Real.pi : ℂ) * Complex.I) * ((2 * q + 1 : ℕ) : ℂ)
      = ((Real.pi : ℂ) * Complex.I) * (2 * ((n : ℂ) * N)) := by
    linear_combination h1
  have hpi : ((Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : ((2 * q + 1 : ℕ) : ℂ) = 2 * ((n : ℂ) * N) := mul_left_cancel₀ hpi h2
  have h4 : ((2 * q + 1 : ℕ) : ℤ) = 2 * (n * N) := by exact_mod_cast h3
  push_cast at h4
  omega

/-- `FF11` (`lamOf_complex_ne_zero`). Over the complex numbers the free propagator has no
pole on the antiperiodic box: its denominator is a sum of four squared moduli, the first of
them positive. -/
theorem lamOf_complex_ne_zero (N : ℕ) (hN : 0 < N) (E2 E3 E4 : ℂ) (q : ℕ) :
    lamOf (complexPhases N) E2 E3 E4 q ≠ 0 := by
  have hterm : ∀ z : ℂ, (1 - z) * (1 - (starRingEnd ℂ) z)
      = ((Complex.normSq (1 - z) : ℝ) : ℂ) := fun z ↦ by
    rw [← Complex.mul_conj, map_sub, map_one]
  have hpos : 0 < Complex.normSq (1 - (complexPhases N).e (2 * q + 1)) := by
    rw [Complex.normSq_pos, sub_ne_zero]
    exact fun h ↦ complex_e_odd_ne_one N hN q h.symm
  have h2 := Complex.normSq_nonneg (1 - E2)
  have h3 := Complex.normSq_nonneg (1 - E3)
  have h4 := Complex.normSq_nonneg (1 - E4)
  have hcj : (complexPhases N).cj = starRingEnd ℂ := rfl
  unfold lamOf
  rw [hcj, hterm, hterm, hterm, hterm, ← Complex.ofReal_add, ← Complex.ofReal_add,
    ← Complex.ofReal_add]
  intro h
  have h' := Complex.ofReal_eq_zero.mp h
  linarith

/-- The momentum-space form of the vector operator's coefficient at a momentum triple, over the
complex numbers. -/
noncomputable def momVec (N : ℕ) (c s : Bool) (n2 n3 n4 : ℕ) : ℂ :=
  momLog (complexPhases N) N
    (fun c0 c1 ↦ vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0 c1)
    (lamOf (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)))

/-- The momentum-space form of the ghost operator's coefficient at a momentum triple. -/
noncomputable def momGh (N : ℕ) (n2 n3 n4 : ℕ) : ℂ :=
  momLog (complexPhases N) N
    (fun c0 _ ↦ ghTerms (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0)
    (lamOf (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)))

/-- `FF12` (`vecOp_logDetJet2_complex`). THE FOURIER FORM OF THE VECTOR OPERATOR OVER THE COMPLEX
NUMBERS, at every side `N ≥ 3` and every momentum triple, with no hypothesis left. -/
theorem vecOp_logDetJet2_complex (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    logDetJet2 (vecOp (complexPhases N) N c s n2 n3 n4) = momVec N c s n2 n3 n4 :=
  (complexPhases_law N (by omega)).vecOp_logDetJet2 hN (Nat.cast_ne_zero.mpr (by omega)) c s
    n2 n3 n4 fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q

/-- `FF12` (`ghOp_logDetJet2_complex`). The same for the ghost operator. -/
theorem ghOp_logDetJet2_complex (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ) :
    logDetJet2 (ghOp (complexPhases N) N n2 n3 n4) = momGh N n2 n3 n4 :=
  (complexPhases_law N (by omega)).ghOp_logDetJet2 hN (Nat.cast_ne_zero.mpr (by omega))
    n2 n3 n4 fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q

/-- THE MOMENTUM FORM OF THE READING: the normalisation of `oneLoopBackgroundShift`, with the
momentum-space forms of the three operators summed over the instrument's weighted triples. -/
noncomputable def oneLoopMomentumShift (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / N)))
    * (((weightedTriples N).map fun t ↦
          (t.2.2.2 : ℂ) * momVec N true true t.1 t.2.1 t.2.2.1).sum
        - 2 * ((weightedTriples N).map fun t ↦
          (t.2.2.2 : ℂ) * momGh N t.1 t.2.1 t.2.2.1).sum
        + (1 / 2) * ((weightedTriples N).map fun t ↦
          (t.2.2.2 : ℂ) * momVec N false false t.1 t.2.1 t.2.2.1).sum).re

/-- `FF13` (`oneLoopBackgroundShift_eq_momentumShift`). THE FOURIER FORM OF THE READING AT EVERY
SIDE `N ≥ 3`: the reading of the instrument, defined from the determinants of the operators on
the sites of direction 1, is the lattice momentum sum. -/
theorem oneLoopBackgroundShift_eq_momentumShift (N : ℕ) (hN : 3 ≤ N) :
    oneLoopBackgroundShift N = oneLoopMomentumShift N := by
  unfold oneLoopBackgroundShift oneLoopMomentumShift oneLoopVecSum oneLoopGhSum oneLoopNeuSum
  simp only [vecOp_logDetJet2_complex N hN, ghOp_logDetJet2_complex N hN]

/-- `FF13` (`oneLoopMomentumShift_four`). THE MOMENTUM SUM AT SIDE 4 IS `−30353/25088`: two
definitions of one number. -/
theorem oneLoopMomentumShift_four : oneLoopMomentumShift 4 = -30353 / 25088 := by
  rw [← oneLoopBackgroundShift_eq_momentumShift 4 (by norm_num), oneLoopBackgroundShift_four]

/-! ### The determinants at every side -/

/-- If `Us M₀ U = n · diag(lam)` with `n` and every `lam j` nonzero, `M₀` is invertible. -/
theorem det_ne_zero_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (M0 U Us : Matrix ι ι F) (n : F) (hn : n ≠ 0) (lam : ι → F) (hlam : ∀ j, lam j ≠ 0)
    (h0 : Us * M0 * U = n • Matrix.diagonal lam) : det M0 ≠ 0 := by
  intro h
  have h1 : det (Us * M0 * U) = det (n • Matrix.diagonal lam) := by rw [h0]
  rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul, Matrix.det_smul,
    Matrix.det_diagonal] at h1
  exact mul_ne_zero (pow_ne_zero _ hn) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlam j) h1.symm

/-- The first-order trace in a basis in which the value at zero is diagonal. -/
theorem trace_first_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]
    (Mk : Matrix ι ι (Jet2 F)) (U Us : Matrix ι ι F) (n : F) (hn : n ≠ 0) (lam : ι → F)
    (hlam : ∀ j, lam j ≠ 0) (hUsU : Us * U = n • (1 : Matrix ι ι F))
    (h0 : Us * Mk.map Jet2.c0 * U = n • Matrix.diagonal lam) :
    trace ((Mk.map Jet2.c0)⁻¹ * Mk.map Jet2.c1) =
      n⁻¹ * ∑ j, (lam j)⁻¹ * (Us * Mk.map Jet2.c1 * U) j j := by
  have hUUs : U * Us = n • (1 : Matrix ι ι F) := by
    have h1 : (n⁻¹ • Us) * U = 1 := by
      rw [Matrix.smul_mul, hUsU, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have h2 : U * (n⁻¹ • Us) = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2
    calc U * Us = n • (n⁻¹ • (U * Us)) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = n • (1 : Matrix ι ι F) := by rw [h2]
  have hM0 : Us * Mk.map Jet2.c0 = Matrix.diagonal lam * Us := by
    have h3 := congrArg (fun X : Matrix ι ι F ↦ X * Us) h0
    simp only [Matrix.mul_assoc, hUUs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h3
    exact smul_right_injective _ hn h3
  have hd : Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Matrix.diagonal lam = (1 : Matrix ι ι F) := by
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun j ↦ (lam j)⁻¹ * lam j) = fun _ ↦ (1 : F) :=
      funext fun j ↦ inv_mul_cancel₀ (hlam j)
    rw [hf, Matrix.diagonal_one]
  have hinv : (Mk.map Jet2.c0)⁻¹ = n⁻¹ • (U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Us) := by
    apply Matrix.inv_eq_left_inv
    calc n⁻¹ • (U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Us) * Mk.map Jet2.c0
        = n⁻¹ • (U * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) * (Us * Mk.map Jet2.c0))) := by
          rw [Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = n⁻¹ • (U * (Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Matrix.diagonal lam * Us)) := by
          rw [hM0]
          simp only [Matrix.mul_assoc]
      _ = n⁻¹ • (U * Us) := by rw [hd, Matrix.one_mul]
      _ = 1 := by rw [hUUs, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [hinv]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_basis_mul]

section DetEverySide

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

/-- `FF14` (`planeUs_mul_c0_mul_planeU`). The value at zero of the operator is diagonal in the
plane-wave basis, with the free propagator's denominator on the diagonal. -/
theorem Phases.Law.planeUs_mul_c0_mul_planeU {K : ℕ} (L : D.Law N) (hN : 0 < N) (hK : 0 < K)
    (T : F → F → List (Term K F)) (lam : ℕ → F)
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (hfe : ∀ q pol pol',
      (symK D (T 0 0) q pol q pol').c0 = lam q * ∑ μ, D.cj (pol μ) * pol' μ) :
    planeUs D N * (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))).map Jet2.c0
      * planeU D N = (N : F) • Matrix.diagonal fun j : Fin K × Fin N ↦ lam j.2.val := by
  have hc0 := planeUs_mul_mul_planeU_apply D N
    (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) Jet2.c0 (fun s g ↦ Jet2.sum_c0 s g)
    (fun a b m ↦ by simp)
  refine Matrix.ext fun j k ↦ ?_
  rw [hc0 j k, L.pair_pw_c0 hN hK T hq, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Nat.mod_eq_of_lt k.2.isLt, Nat.mod_eq_of_lt j.2.isLt]
  by_cases hjk : j = k
  · subst hjk
    rw [hfe, sum_unitPol]
    simp
  · by_cases h2 : k.2.val = j.2.val
    · have h1 : j.1 ≠ k.1 := fun h1 ↦ hjk (Prod.ext h1 (Fin.ext h2.symm))
      rw [h2, hfe, sum_unitPol]
      simp [h1, hjk]
    · simp [h2, hjk]

/-- `FF14` (`det_opMat_c0_ne_zero`). The free operator is invertible wherever the propagator
has no pole. -/
theorem Phases.Law.det_opMat_c0_ne_zero {K : ℕ} (L : D.Law N) (hN : 0 < N)
    (hNF : (N : F) ≠ 0) (hK : 0 < K) (T : F → F → List (Term K F)) (lam : ℕ → F)
    (hlam : ∀ q, lam q ≠ 0)
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (hfe : ∀ q pol pol',
      (symK D (T 0 0) q pol q pol').c0 = lam q * ∑ μ, D.cj (pol μ) * pol' μ) :
    det ((opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))).map Jet2.c0) ≠ 0 :=
  det_ne_zero_of_eigenbasis _ (planeU D N) (planeUs D N) (N : F) hNF
    (fun j : Fin K × Fin N ↦ lam j.2.val) (fun _ ↦ hlam _)
    (L.planeUs_mul_c0_mul_planeU hN hK T lam hq hfe)

theorem succ_mod_ne {N : ℕ} (hN : 2 ≤ N) (q : ℕ) : (q + 1) % N ≠ q % N := by
  intro h
  have h1 : N ∣ q + 1 - q := (Nat.modEq_iff_dvd' (Nat.le_succ q)).mp h.symm
  have h2 : q + 1 - q = 1 := by omega
  rw [h2, Nat.dvd_one] at h1
  omega

/-- The first-order vertex vanishes on the diagonal: a momentum is not its own neighbour. -/
theorem vtx1_self {K : ℕ} (D : Phases F) (hN : 2 ≤ N) (T : F → F → List (Term K F)) (q : ℕ)
    (pol pol' : Fin K → F) : vtx1 D N T q pol q pol' = 0 := by
  unfold vtx1
  rw [ite_eq_right (succ_mod_ne hN q),
    ite_eq_right (fun h : q % N = (q + 1) % N ↦ succ_mod_ne hN q h.symm)]
  ring

/-- `FF14` (`trace_first_opMat`). THE FIRST-ORDER TRACE VANISHES AT EVERY SIDE: by the selection
rule the first order of the operator has no diagonal in the plane-wave basis. -/
theorem Phases.Law.trace_first_opMat {K : ℕ} (L : D.Law N) (hN : 2 ≤ N) (hNF : (N : F) ≠ 0)
    (hK : 0 < K) (T : F → F → List (Term K F)) (lam : ℕ → F) (hlam : ∀ q, lam q ≠ 0)
    (hq : ∀ q pol q' pol', IsQuad D fun c0 c1 ↦ symK D (T c0 c1) q pol q' pol')
    (hfe : ∀ q pol pol',
      (symK D (T 0 0) q pol q pol').c0 = lam q * ∑ μ, D.cj (pol μ) * pol' μ) :
    trace (((opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))).map Jet2.c0)⁻¹
      * (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))).map Jet2.c1) = 0 := by
  have hN0 : 0 < N := by omega
  have hc1 := planeUs_mul_mul_planeU_apply D N
    (opMat D N hK fun x ↦ T (cos2 D x) (cos2 D (x + 1))) Jet2.c1 (fun s g ↦ Jet2.sum_c1 s g)
    (fun a b m ↦ by simp)
  rw [trace_first_of_eigenbasis _ (planeU D N) (planeUs D N) (N : F) hNF
    (fun j : Fin K × Fin N ↦ lam j.2.val) (fun _ ↦ hlam _) (L.planeUs_mul_planeU hN0)
    (L.planeUs_mul_c0_mul_planeU hN0 hK T lam hq hfe)]
  simp only [hc1, L.pair_pw_c1 hN0 hK T hq, vtx1_self D hN, mul_zero, Finset.sum_const_zero]

end DetEverySide

/-- `FF15` (`vecOp_det_c0_ne_zero`). At every side `N ≥ 3` the free vector operator is
invertible at every momentum triple. -/
theorem vecOp_det_c0_ne_zero (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    det ((vecOp (complexPhases N) N c s n2 n3 n4).map Jet2.c0) ≠ 0 :=
  (complexPhases_law N (by omega)).det_opMat_c0_ne_zero (by omega)
    (Nat.cast_ne_zero.mpr (by omega)) (by decide)
    (fun c0 c1 ↦ vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0 c1)
    _ (fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ vecTerms_isQuad _ c s _ _ _ q pol q' pol')
    (fun q pol pol' ↦ (complexPhases_law N (by omega)).vecTerms_feynman c s _ _ _ q pol pol')

/-- `FF15` (`ghOp_det_c0_ne_zero`). The same for the free ghost operator. -/
theorem ghOp_det_c0_ne_zero (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ) :
    det ((ghOp (complexPhases N) N n2 n3 n4).map Jet2.c0) ≠ 0 :=
  (complexPhases_law N (by omega)).det_opMat_c0_ne_zero (by omega)
    (Nat.cast_ne_zero.mpr (by omega)) (by decide)
    (fun c0 _ ↦ ghTerms (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0)
    _ (fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ ghTerms_isQuad _ _ _ _ q pol q' pol')
    (fun q pol pol' ↦ ghTerms_feynman _ _ _ _ q pol pol')

/-- `FF15` (`oneLoopBackgroundShift_eq_detReading_of_three_le`). AT EVERY SIDE `N ≥ 3` THE READING
IS THE READING FROM THE DETERMINANTS of the instrument's operators, with no hypothesis. -/
theorem oneLoopBackgroundShift_eq_detReading_of_three_le (N : ℕ) (hN : 3 ≤ N) :
    oneLoopBackgroundShift N = oneLoopDetReading N :=
  oneLoopBackgroundShift_eq_detReading N (fun _ _ ↦ vecOp_det_c0_ne_zero N hN true true _ _ _)
    (fun _ _ ↦ ghOp_det_c0_ne_zero N hN _ _ _)
    (fun _ _ ↦ vecOp_det_c0_ne_zero N hN false false _ _ _)

/-- `FF15` (`vecOp_det_c1`). AT EVERY SIDE `N ≥ 3` THE DETERMINANT OF THE VECTOR OPERATOR HAS NO
FIRST ORDER in the amplitude, at every momentum triple. -/
theorem vecOp_det_c1 (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) :
    (det (vecOp (complexPhases N) N c s n2 n3 n4)).c1 = 0 := by
  have h0 := vecOp_det_c0_ne_zero N hN c s n2 n3 n4
  have ht := (complexPhases_law N (by omega)).trace_first_opMat (by omega)
    (Nat.cast_ne_zero.mpr (by omega)) (by decide)
    (fun c0 c1 ↦ vecTerms (complexPhases N) c s ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0 c1)
    _ (fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ vecTerms_isQuad _ c s _ _ _ q pol q' pol')
    (fun q pol pol' ↦ (complexPhases_law N (by omega)).vecTerms_feynman c s _ _ _ q pol pol')
  rw [det_jet _ h0]
  exact mul_eq_zero_of_right _ ht

/-- `FF15` (`ghOp_det_c1`). The same for the ghost operator. -/
theorem ghOp_det_c1 (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ) :
    (det (ghOp (complexPhases N) N n2 n3 n4)).c1 = 0 := by
  have h0 := ghOp_det_c0_ne_zero N hN n2 n3 n4
  have ht := (complexPhases_law N (by omega)).trace_first_opMat (by omega)
    (Nat.cast_ne_zero.mpr (by omega)) (by decide)
    (fun c0 _ ↦ ghTerms (complexPhases N) ((complexPhases N).e (2 * n2 + 1))
      ((complexPhases N).e (2 * n3 + 1)) ((complexPhases N).e (2 * n4 + 1)) c0)
    _ (fun q ↦ lamOf_complex_ne_zero N (by omega) _ _ _ q)
    (fun q pol q' pol' ↦ ghTerms_isQuad _ _ _ _ q pol q' pol')
    (fun q pol pol' ↦ ghTerms_feynman _ _ _ _ q pol pol')
  rw [det_jet _ h0]
  exact mul_eq_zero_of_right _ ht

/-! ### The neutral part in closed form -/

section Neutral

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

/-- The symbol at zero amplitude of the curl of the `(1, 2)` plaquette on a polarisation. -/
def curl12 (D : Phases F) (E2 : F) (q : ℕ) (pol : Fin 4 → F) : F :=
  pol 0 * (1 - E2) + pol 1 * (D.e (2 * q + 1) - 1)

/-- The neutral vector terms have no first order. -/
theorem neutral_c1 (D : Phases F) (E2 E3 E4 c0 c1 : F) (q : ℕ) (pol : Fin 4 → F) (q' : ℕ)
    (pol' : Fin 4 → F) :
    (symK D (vecTerms D false false E2 E3 E4 c0 c1) q pol q' pol').c1 = 0 := by
  simp [symK, symJ, vecTerms, vecTermsCore, stF12, stU1, stU2, stU3, stU4, stF1, stF2, stF34,
    stG, jexp, dbl]

/-- The second order of the neutral vector terms is the weight of the `(1, 2)` plaquette on
the two curls. -/
theorem neutral_c2 (D : Phases F) (E2 E3 E4 c0 c1 : F) (q : ℕ) (pol : Fin 4 → F) (q' : ℕ)
    (pol' : Fin 4 → F) :
    (symK D (vecTerms D false false E2 E3 E4 c0 c1) q pol q' pol').c2 =
      -(2 * ((c1 - c0) * (c1 - c0))) * (D.cj (curl12 D E2 q pol) * curl12 D E2 q' pol') := by
  have h : (symK D (vecTerms D false false E2 E3 E4 c0 c1) q pol q' pol').c2
      + 2 * ((c1 - c0) * (c1 - c0)) * (D.cj (curl12 D E2 q pol) * curl12 D E2 q' pol') = 0 := by
    simp [symK, symJ, vecTerms, vecTermsCore, stF12, stU1, stU2, stU3, stU4, stF1, stF2, stF34,
      stG, jexp, dbl, ph, curl12]
    ring
  linear_combination h

theorem neutral_vtx1 (D : Phases F) (N : ℕ) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F) (q' : ℕ)
    (pol' : Fin 4 → F) :
    vtx1 D N (fun c0 c1 ↦ vecTerms D false false E2 E3 E4 c0 c1) q pol q' pol' = 0 := by
  unfold vtx1
  simp only [neutral_c1, mul_zero, add_zero]

/-- The second-order vertex of the neutral vector operator: `−4 p̂²` times the two curls,
`p̂² = 2 − e₂ − conj e₂`. -/
theorem neutral_vtx0 (D : Phases F) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 4 → F) :
    vtx0 D (fun c0 c1 ↦ vecTerms D false false E2 E3 E4 c0 c1) q pol pol' =
      -(4 * (2 - D.e 2 - D.cj (D.e 2))) * (D.cj (curl12 D E2 q pol) * curl12 D E2 q pol') := by
  unfold vtx0
  simp only [neutral_c2]
  ring

theorem curl12_unitPol_zero (D : Phases F) (E2 : F) (q : ℕ) :
    curl12 D E2 q (unitPol 0) = 1 - E2 := by
  simp [curl12, unitPol]

theorem curl12_unitPol_one (D : Phases F) (E2 : F) (q : ℕ) :
    curl12 D E2 q (unitPol 1) = D.e (2 * q + 1) - 1 := by
  simp [curl12, unitPol]

theorem curl12_unitPol_two (D : Phases F) (E2 : F) (q : ℕ) :
    curl12 D E2 q (unitPol 2) = 0 := by
  simp [curl12, unitPol]

theorem curl12_unitPol_three (D : Phases F) (E2 : F) (q : ℕ) :
    curl12 D E2 q (unitPol 3) = 0 := by
  simp [curl12, unitPol]

/-- `FF16` (`neutral_momLog`). THE NEUTRAL VECTOR OPERATOR IN CLOSED FORM: its momentum-space
coefficient is `−4 p̂²` times the sum over the momenta of direction 1 of
`(k̂₁² + k̂₂²)` over the propagator's denominator. -/
theorem neutral_momLog (D : Phases F) (N : ℕ) (E2 E3 E4 : F) (lam : ℕ → F) :
    momLog D N (fun c0 c1 ↦ vecTerms D false false E2 E3 E4 c0 c1) lam =
      -(4 * (2 - D.e 2 - D.cj (D.e 2))) * ∑ q : Fin N,
        ((1 - E2) * (1 - D.cj E2)
          + (1 - D.e (2 * q.val + 1)) * (1 - D.cj (D.e (2 * q.val + 1)))) / lam q.val := by
  unfold momLog
  simp only [neutral_vtx1, neutral_vtx0, zero_div, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [Fintype.sum_prod_type, Fin.sum_univ_four, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [curl12_unitPol_zero, curl12_unitPol_one, curl12_unitPol_two, curl12_unitPol_three,
    map_sub, map_one, map_zero]
  ring

end Neutral

/-! ### The neutral part of the reading is `−1/4` at every even side -/

/-- The squared lattice momentum of the antiperiodic index `n` at side `N`,
`(1 − e^{ik})(1 − e^{−ik}) = 2 − 2 cos k`, `k = π(2n + 1)/N`. -/
noncomputable def khat (N n : ℕ) : ℂ :=
  (1 - (complexPhases N).e (2 * n + 1))
    * (1 - (complexPhases N).cj ((complexPhases N).e (2 * n + 1)))

/-- The squared lattice momentum of the background, `2 − 2 cos(2π/N)`, as a complex number. -/
noncomputable def phat (N : ℕ) : ℂ :=
  2 - (complexPhases N).e 2 - (complexPhases N).cj ((complexPhases N).e 2)

/-- The summand of the neutral part at four momentum indices: `(k̂₁² + k̂₂²)/k̂²`. -/
noncomputable def neuTerm (N q a b c : ℕ) : ℂ :=
  (khat N a + khat N q) / (khat N q + khat N a + khat N b + khat N c)

/-- The neutral coefficient at a momentum triple, as a function of the three indices. -/
noncomputable def neuG (N a b c : ℕ) : ℂ :=
  -(4 * phat N) * ∑ q ∈ Finset.range N, neuTerm N q a b c

theorem khat_sum_ne_zero (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    khat N q + khat N a + khat N b + khat N c ≠ 0 :=
  lamOf_complex_ne_zero N hN ((complexPhases N).e (2 * a + 1)) ((complexPhases N).e (2 * b + 1))
    ((complexPhases N).e (2 * c + 1)) q

/-- `FF17` (`momVec_neutral`). The neutral vector operator's coefficient at a momentum triple,
in closed form over the complex numbers: `−4 p̂² Σ_q (k̂₁² + k̂₂²)/k̂²`. -/
theorem momVec_neutral (N n2 n3 n4 : ℕ) : momVec N false false n2 n3 n4 = neuG N n2 n3 n4 := by
  unfold momVec neuG
  rw [neutral_momLog, ← Fin.sum_univ_eq_sum_range (fun q ↦ neuTerm N q n2 n3 n4) N]
  rfl

/-- The squared lattice momentum is even under the reflection `n ↦ N − 1 − n` of the index
(`k ↦ −k`). -/
theorem khat_reflect (N : ℕ) (hN : 0 < N) {n : ℕ} (hn : n < N) :
    khat N (N - 1 - n) = khat N n := by
  have L := complexPhases_law N hN
  have h1 : (complexPhases N).e (2 * (N - 1 - n) + 1) * (complexPhases N).e (2 * n + 1) = 1 := by
    rw [← L.e_add]
    have h2 : 2 * (N - 1 - n) + 1 + (2 * n + 1) = 2 * 1 * N := by omega
    rw [h2, L.e_two_mul_N]
  have h3 := L.e_cj (2 * n + 1)
  have h4 : (complexPhases N).e (2 * (N - 1 - n) + 1)
      = (complexPhases N).cj ((complexPhases N).e (2 * n + 1)) := by
    linear_combination ((complexPhases N).cj ((complexPhases N).e (2 * n + 1))) * h1
      - (complexPhases N).e (2 * (N - 1 - n) + 1) * h3
  unfold khat
  rw [h4, L.cj_cj]
  ring

theorem neuG_symm (N a b c : ℕ) : neuG N a b c = neuG N a c b := by
  unfold neuG neuTerm
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [add_right_comm (khat N q + khat N a)]

theorem neuG_reflect_fst (N : ℕ) (hN : 0 < N) {a : ℕ} (ha : a < N) (b c : ℕ) :
    neuG N (N - 1 - a) b c = neuG N a b c := by
  unfold neuG neuTerm
  rw [khat_reflect N hN ha]

theorem neuG_reflect_snd (N : ℕ) (hN : 0 < N) (a : ℕ) {b : ℕ} (hb : b < N) (c : ℕ) :
    neuG N a (N - 1 - b) c = neuG N a b c := by
  unfold neuG neuTerm
  rw [khat_reflect N hN hb]

theorem neuG_reflect_trd (N : ℕ) (hN : 0 < N) (a b : ℕ) {c : ℕ} (hc : c < N) :
    neuG N a b (N - 1 - c) = neuG N a b c := by
  unfold neuG neuTerm
  rw [khat_reflect N hN hc]

/-- A sum over a full period of an even function of the index is twice the sum over half. -/
theorem sum_range_two_mul_of_reflect (M : ℕ) (h : ℕ → ℂ)
    (hsym : ∀ n, n < 2 * M → h (2 * M - 1 - n) = h n) :
    ∑ n ∈ Finset.range (2 * M), h n = 2 * ∑ n ∈ Finset.range M, h n := by
  have h1 : ∑ n ∈ Finset.range (2 * M), h n
      = ∑ n ∈ Finset.range M, h n + ∑ n ∈ Finset.range M, h (M + n) := by
    rw [two_mul, Finset.sum_range_add]
  have h2 : ∑ n ∈ Finset.range M, h (M + n) = ∑ n ∈ Finset.range M, h n := by
    rw [← Finset.sum_range_reflect (fun n ↦ h (M + n)) M]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n < M := Finset.mem_range.mp hn
    have h3 : M + (M - 1 - n) = 2 * M - 1 - n := by omega
    rw [h3]
    exact hsym n (by omega)
  rw [h1, h2]
  ring

/-- The half box is an eighth of the box for a function even in each of its three indices. -/
theorem sum_box_of_reflect (M : ℕ) (g : ℕ → ℕ → ℕ → ℂ)
    (h1 : ∀ a b c, a < 2 * M → g (2 * M - 1 - a) b c = g a b c)
    (h2 : ∀ a b c, b < 2 * M → g a (2 * M - 1 - b) c = g a b c)
    (h3 : ∀ a b c, c < 2 * M → g a b (2 * M - 1 - c) = g a b c) :
    ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
        g a b c
      = 8 * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c := by
  have hc : ∀ a b, ∑ c ∈ Finset.range (2 * M), g a b c
      = 2 * ∑ c ∈ Finset.range M, g a b c :=
    fun a b ↦ sum_range_two_mul_of_reflect M (fun c ↦ g a b c) fun c hc ↦ h3 a b c hc
  have hb : ∀ a, ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range M, g a b c
      = 2 * ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c :=
    fun a ↦ sum_range_two_mul_of_reflect M (fun b ↦ ∑ c ∈ Finset.range M, g a b c)
      fun b hb ↦ Finset.sum_congr rfl fun c _ ↦ h2 a b c hb
  have ha : ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c
      = 2 * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c :=
    sum_range_two_mul_of_reflect M
      (fun a ↦ ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c)
      fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ h1 a b c ha
  calc ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
          g a b c
      = ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
          2 * ∑ c ∈ Finset.range M, g a b c :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hc a b
    _ = ∑ a ∈ Finset.range (2 * M),
          2 * ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range M, g a b c :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ Finset.range (2 * M),
          2 * (2 * ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hb a]
    _ = 2 * (2 * ∑ a ∈ Finset.range (2 * M),
          ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = 8 * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M, g a b c := by
        rw [ha]
        ring

/-- A list sum over a `flatMap`. -/
theorem list_sum_map_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℂ) :
    ((L.flatMap f).map g).sum = (L.map fun a ↦ ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

/-- A list sum over a filter. -/
theorem list_sum_map_filter {α : Type*} (L : List α) (p : α → Bool) (g : α → ℂ) :
    ((L.filter p).map g).sum = (L.map fun a ↦ if p a then g a else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a
    · simp [h, ih]
    · simp [h, ih]

/-- `FF18` (`weightedTriples_sum_eq`). The sum over the instrument's weighted momentum triples
as a triple sum over the half box. -/
theorem weightedTriples_sum_eq (N : ℕ) (G : ℕ × ℕ × ℕ × ℕ → ℂ) :
    ((weightedTriples N).map G).sum =
      ∑ a ∈ Finset.range (N / 2), ∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
        if b ≤ c then G (a, b, c, if b = c then 8 else 16) else 0 := by
  unfold weightedTriples
  rw [list_sum_map_flatMap, list_range_sum_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [list_sum_map_flatMap, list_range_sum_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [List.map_map, list_sum_map_filter, list_range_sum_eq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp

/-- `FF18` (`weightedTriples_sum`). THE INSTRUMENT'S WEIGHTED TRIPLES ARE THE HALF BOX: for a
function symmetric in its last two arguments the weighted sum is eight times the sum over
`n2, n3, n4 < N/2`. -/
theorem weightedTriples_sum (N : ℕ) (g : ℕ → ℕ → ℕ → ℂ) (hsym : ∀ a b c, g a b c = g a c b) :
    ((weightedTriples N).map fun t ↦ (t.2.2.2 : ℂ) * g t.1 t.2.1 t.2.2.1).sum =
      8 * ∑ a ∈ Finset.range (N / 2), ∑ b ∈ Finset.range (N / 2),
        ∑ c ∈ Finset.range (N / 2), g a b c := by
  rw [weightedTriples_sum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hswap : ∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
        (if b < c then g a b c else 0)
      = ∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
        (if c < b then g a b c else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hsym a c b]
  have hsplit : ∀ b c : ℕ,
      (if b ≤ c then g a b c else 0) + (if c < b then g a b c else 0) = g a b c := fun b c ↦ by
    by_cases hbc : b ≤ c
    · have h' : ¬ c < b := by omega
      simp only [hbc, h', ↓reduceIte, add_zero]
    · have h' : c < b := by omega
      simp only [hbc, h', ↓reduceIte, zero_add]
  have hterm : ∀ b c : ℕ,
      (if b ≤ c then ((if b = c then (8 : ℕ) else 16 : ℕ) : ℂ) * g a b c else 0)
        = 8 * (if b ≤ c then g a b c else 0) + 8 * (if b < c then g a b c else 0) :=
    fun b c ↦ by
    by_cases hbc : b ≤ c
    · by_cases hbc' : b = c
      · subst hbc'
        simp only [le_refl, lt_self_iff_false, ↓reduceIte, Nat.cast_ofNat, mul_zero, add_zero]
      · have h' : b < c := by omega
        simp only [hbc, hbc', h', ↓reduceIte, Nat.cast_ofNat]
        ring
    · have h' : ¬ b < c := by omega
      simp only [hbc, h', ↓reduceIte, mul_zero, add_zero]
  calc ∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
        (if b ≤ c then ((if b = c then (8 : ℕ) else 16 : ℕ) : ℂ) * g a b c else 0)
      = 8 * (∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
            (if b ≤ c then g a b c else 0))
          + 8 * (∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
            (if b < c then g a b c else 0)) := by
        simp only [hterm, Finset.sum_add_distrib, Finset.mul_sum]
    _ = 8 * (∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2),
            ((if b ≤ c then g a b c else 0) + (if c < b then g a b c else 0))) := by
        rw [hswap]
        simp only [Finset.sum_add_distrib]
        ring
    _ = 8 * ∑ b ∈ Finset.range (N / 2), ∑ c ∈ Finset.range (N / 2), g a b c := by
        simp only [hsplit]

/-- A fourfold sum over one range is unchanged by a permutation of the summation variables. -/
theorem sum4_perm (s : Finset ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℂ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, G b q a c
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, G a b c q := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h : ∀ a, ∑ c ∈ s, ∑ q ∈ s, G b q a c = ∑ q ∈ s, ∑ c ∈ s, G b q a c :=
    fun a ↦ Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]

/-- `FF19` (`sum_neuTerm`). BY THE EXCHANGE OF THE PAIRS OF DIRECTIONS `(1, 2)` AND `(3, 4)`: the
sum over the whole momentum box of `(k̂₁² + k̂₂²)/k̂²` is half the number of momenta. -/
theorem sum_neuTerm (N : ℕ) (hN : 0 < N) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
      neuTerm N q a b c = (N : ℂ) ^ 4 / 2 := by
  have hperm : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, neuTerm N c b q a
      = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, neuTerm N q a b c :=
    sum4_perm (Finset.range N) fun a b c q ↦ neuTerm N q a b c
  have hone : ∀ a b c q, neuTerm N q a b c + neuTerm N c b q a = 1 := fun a b c q ↦ by
    unfold neuTerm
    have hA := khat_sum_ne_zero N hN q a b c
    have hden : khat N c + khat N b + khat N q + khat N a
        = khat N q + khat N a + khat N b + khat N c := by ring
    have hnum : khat N a + khat N q + (khat N b + khat N c)
        = khat N q + khat N a + khat N b + khat N c := by ring
    rw [hden, ← add_div, hnum, div_self hA]
  have hsum : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, neuTerm N q a b c
      + ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, neuTerm N c b q a = (N : ℂ) ^ 4 := by
    simp only [← Finset.sum_add_distrib, hone, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    ring
  rw [hperm] at hsum
  linear_combination hsum / 2

theorem sum_neuG (N : ℕ) (hN : 0 < N) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, neuG N a b c
      = -(2 * (N : ℂ) ^ 4 * phat N) := by
  unfold neuG
  simp only [← Finset.mul_sum]
  rw [sum_neuTerm N hN]
  ring

/-- `FF20` (`oneLoopNeuSum_even`). THE NEUTRAL SUM AT EVERY EVEN SIDE: `−2 N⁴ p̂²`. At side 4
this is the kernel's `−1024`. -/
theorem oneLoopNeuSum_even (M : ℕ) (hM : 2 ≤ M) :
    oneLoopNeuSum (2 * M) = -(2 * ((2 * M : ℕ) : ℂ) ^ 4 * phat (2 * M)) := by
  have hN : 3 ≤ 2 * M := by omega
  have hN0 : 0 < 2 * M := by omega
  have hdiv : 2 * M / 2 = M := Nat.mul_div_cancel_left M (by norm_num)
  have e1 : oneLoopNeuSum (2 * M) = ((weightedTriples (2 * M)).map fun t ↦
      (t.2.2.2 : ℂ) * neuG (2 * M) t.1 t.2.1 t.2.2.1).sum := by
    unfold oneLoopNeuSum
    simp only [vecOp_logDetJet2_complex (2 * M) hN, momVec_neutral]
  rw [e1, weightedTriples_sum (2 * M) (neuG (2 * M)) (neuG_symm (2 * M)), hdiv,
    ← sum_box_of_reflect M (neuG (2 * M))
      (fun a b c ha ↦ neuG_reflect_fst (2 * M) hN0 ha b c)
      (fun a b c hb ↦ neuG_reflect_snd (2 * M) hN0 a hb c)
      (fun a b c hc ↦ neuG_reflect_trd (2 * M) hN0 a b hc),
    sum_neuG (2 * M) hN0]

/-- The squared momentum of the background is `2 − 2 cos(2π/N)`. -/
theorem phat_eq (N : ℕ) :
    phat N = ((2 - 2 * Real.cos (2 * Real.pi / N) : ℝ) : ℂ) := by
  have h1 : (complexPhases N).e 2
      = Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
    simp only [complexPhases]
    congr 1
    push_cast
    ring
  have h2 : (complexPhases N).cj ((complexPhases N).e 2)
      = Complex.exp (-((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
    rw [h1]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h3 := Complex.two_cos (((2 * Real.pi / N : ℝ) : ℂ))
  unfold phat
  rw [h2, h1]
  push_cast at h3 ⊢
  linear_combination h3

theorem phat_ne_zero (N : ℕ) (hN : 2 ≤ N) : phat N ≠ 0 := by
  have L := complexPhases_law N (by omega)
  have hcj := L.e_cj 2
  have hfac : phat N = (1 - (complexPhases N).e 2)
      * (1 - (complexPhases N).cj ((complexPhases N).e 2)) := by
    unfold phat
    linear_combination -hcj
  have he : (complexPhases N).e 2 ≠ 1 := fun h ↦ by
    have h1 := L.prim 1 (by rw [mul_one]; exact h)
    have h2 := Nat.le_of_dvd Nat.one_pos h1
    omega
  rw [hfac]
  refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ he h.symm) (sub_ne_zero.mpr fun h ↦ he ?_)
  have h3 := congrArg (complexPhases N).cj h
  rw [L.cj_cj, map_one] at h3
  exact h3.symm

/-- The neutral part of the reading: the neutral vector operator's share. -/
noncomputable def oneLoopNeutralPart (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / N)))
    * ((1 / 2) * oneLoopNeuSum N).re

/-- The charged part of the reading: the charged vector operator's and the ghost's share. -/
noncomputable def oneLoopChargedPart (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / N)))
    * (oneLoopVecSum N - 2 * oneLoopGhSum N).re

theorem oneLoopBackgroundShift_eq_charged_add_neutral (N : ℕ) :
    oneLoopBackgroundShift N = oneLoopChargedPart N + oneLoopNeutralPart N := by
  unfold oneLoopBackgroundShift oneLoopChargedPart oneLoopNeutralPart
  rw [Complex.add_re]
  ring

/-- `FF21` (`oneLoopNeutralPart_even`). THE NEUTRAL PART OF THE READING IS `−1/4` AT EVERY EVEN
SIDE `N ≥ 4`. -/
theorem oneLoopNeutralPart_even (M : ℕ) (hM : 2 ≤ M) : oneLoopNeutralPart (2 * M) = -1 / 4 := by
  have hp := phat_ne_zero (2 * M) (by omega)
  rw [phat_eq] at hp
  have hp' : (2 - 2 * Real.cos (2 * Real.pi / ((2 * M : ℕ) : ℝ))) ≠ 0 := by
    exact_mod_cast hp
  have hN' : (((2 * M : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hre : ((1 / 2 : ℂ) * oneLoopNeuSum (2 * M)).re
      = -(((2 * M : ℕ) : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) := by
    rw [oneLoopNeuSum_even M hM, phat_eq]
    have h : (1 / 2 : ℂ) * -(2 * ((2 * M : ℕ) : ℂ) ^ 4
          * ((2 - 2 * Real.cos (2 * Real.pi / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ))
        = ((-(((2 * M : ℕ) : ℝ) ^ 4
          * (2 - 2 * Real.cos (2 * Real.pi / ((2 * M : ℕ) : ℝ)))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, Complex.ofReal_re]
  have hne : 4 * ((2 * M : ℕ) : ℝ) ^ 4 * (2 - 2 * Real.cos (2 * Real.pi / ((2 * M : ℕ) : ℝ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hN')) hp'
  unfold oneLoopNeutralPart
  rw [hre, one_div_mul_eq_div, div_eq_div_iff hne (by norm_num : (4 : ℝ) ≠ 0)]
  ring

/-- `FF21` (`oneLoopBackgroundShift_even`). AT EVERY EVEN SIDE `N ≥ 4` THE READING IS ITS CHARGED
PART MINUS A QUARTER. -/
theorem oneLoopBackgroundShift_even (M : ℕ) (hM : 2 ≤ M) :
    oneLoopBackgroundShift (2 * M) = oneLoopChargedPart (2 * M) - 1 / 4 := by
  rw [oneLoopBackgroundShift_eq_charged_add_neutral, oneLoopNeutralPart_even M hM]
  ring

/-- At side 4 the charged part of the reading is `−24081/25088`. -/
theorem oneLoopChargedPart_four : oneLoopChargedPart 4 = -24081 / 25088 := by
  have h := oneLoopBackgroundShift_even 2 (le_refl 2)
  have h4 : oneLoopBackgroundShift (2 * 2) = -30353 / 25088 := oneLoopBackgroundShift_four
  rw [h4] at h
  have h5 : oneLoopChargedPart (2 * 2) = oneLoopChargedPart 4 := rfl
  rw [h5] at h
  linarith

/-! ### The additivity of the second-order coefficient along a block decomposition -/

namespace Jet2

variable {F : Type*} [Field F]

/-- The inverse of a jet whose value at zero is not zero:
`1/(c₀ + c₁ η + c₂ η²) = 1/c₀ − (c₁/c₀²) η + ((c₁² − c₀ c₂)/c₀³) η²`. -/
noncomputable def recip (u : Jet2 F) : Jet2 F :=
  ⟨u.c0⁻¹, -(u.c1 / u.c0 ^ 2), (u.c1 ^ 2 - u.c0 * u.c2) / u.c0 ^ 3⟩

theorem mul_recip {u : Jet2 F} (h : u.c0 ≠ 0) : u * recip u = 1 := by
  ext
  · simp only [mul_c0, recip, one_c0]
    exact mul_inv_cancel₀ h
  · simp only [mul_c1, recip, one_c1]
    field_simp
    ring
  · simp only [mul_c2, recip, one_c2]
    field_simp
    ring

/-- A jet whose value at zero is not zero is a unit of the ring of jets. -/
theorem isUnit_of_c0_ne_zero {u : Jet2 F} (h : u.c0 ≠ 0) : IsUnit u :=
  IsUnit.of_mul_eq_one (recip u) (mul_recip h)

end Jet2

/-- The second coefficient of the formal logarithm is additive on products. -/
theorem jetLog2_mul {F : Type*} [Field F] [CharZero F] {u v : Jet2 F} (hu : u.c0 ≠ 0)
    (hv : v.c0 ≠ 0) : jetLog2 (u * v) = jetLog2 u + jetLog2 v := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  unfold jetLog2
  simp only [Jet2.mul_c0, Jet2.mul_c1, Jet2.mul_c2]
  field_simp
  ring

/-- The first coefficient of the formal logarithm is additive on products. -/
theorem jetLog1_mul {F : Type*} [Field F] {u v : Jet2 F} (hu : u.c0 ≠ 0) (hv : v.c0 ≠ 0) :
    jetLog1 (u * v) = jetLog1 u + jetLog1 v := by
  unfold jetLog1
  simp only [Jet2.mul_c0, Jet2.mul_c1]
  field_simp
  ring

section Schur

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {F : Type*} [Field F]

/-- `SA1` (`det_fromBlocks_jet`). The determinant of a block matrix of jets whose first block
is invertible at zero amplitude: the determinant of the first block times the determinant of
the Schur complement, the inverse taken in the ring of jets. -/
theorem det_fromBlocks_jet (A : Matrix m m (Jet2 F)) (B : Matrix m n (Jet2 F))
    (C : Matrix n m (Jet2 F)) (D : Matrix n n (Jet2 F)) (hA : det (A.map Jet2.c0) ≠ 0) :
    det (Matrix.fromBlocks A B C D) = det A * det (D - C * A⁻¹ * B) := by
  have hdetA : (det A).c0 ≠ 0 := by
    rw [det_c0]
    exact hA
  have : Invertible A := Matrix.invertibleOfIsUnitDet A (Jet2.isUnit_of_c0_ne_zero hdetA)
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- `SA2` (`logDetJet2_fromBlocks`). THE SECOND-ORDER COEFFICIENT IS ADDITIVE ALONG A BLOCK
DECOMPOSITION: for a matrix of jets in two blocks, invertible at zero amplitude with its first
block, the coefficient of the whole is the coefficient of the first block plus the coefficient
of the Schur complement, the operator the second block is left with once the first is
eliminated in the ring of jets. -/
theorem logDetJet2_fromBlocks [CharZero F] (A : Matrix m m (Jet2 F)) (B : Matrix m n (Jet2 F))
    (C : Matrix n m (Jet2 F)) (D : Matrix n n (Jet2 F)) (hA : det (A.map Jet2.c0) ≠ 0)
    (hM : det ((Matrix.fromBlocks A B C D).map Jet2.c0) ≠ 0) :
    logDetJet2 (Matrix.fromBlocks A B C D) =
      logDetJet2 A + logDetJet2 (D - C * A⁻¹ * B) := by
  have hdet := det_fromBlocks_jet A B C D hA
  have hA0 : (det A).c0 ≠ 0 := by
    rw [det_c0]
    exact hA
  have hM0 : (det (Matrix.fromBlocks A B C D)).c0 ≠ 0 := by
    rw [det_c0]
    exact hM
  have hS0 : (det (D - C * A⁻¹ * B)).c0 ≠ 0 := by
    intro h
    apply hM0
    rw [hdet, Jet2.mul_c0, h, mul_zero]
  have hS : det ((D - C * A⁻¹ * B).map Jet2.c0) ≠ 0 := by
    rw [← det_c0]
    exact hS0
  rw [← jetLog2_det _ hM, ← jetLog2_det _ hA, ← jetLog2_det _ hS, hdet, jetLog2_mul hA0 hS0]

/-- `SA2` (`det_c1_fromBlocks`). The first order of the determinant along a block
decomposition: the first coefficient of the formal logarithm is additive too. -/
theorem jetLog1_det_fromBlocks (A : Matrix m m (Jet2 F)) (B : Matrix m n (Jet2 F))
    (C : Matrix n m (Jet2 F)) (D : Matrix n n (Jet2 F)) (hA : det (A.map Jet2.c0) ≠ 0)
    (hM : det ((Matrix.fromBlocks A B C D).map Jet2.c0) ≠ 0) :
    jetLog1 (det (Matrix.fromBlocks A B C D)) =
      jetLog1 (det A) + jetLog1 (det (D - C * A⁻¹ * B)) := by
  have hdet := det_fromBlocks_jet A B C D hA
  have hA0 : (det A).c0 ≠ 0 := by
    rw [det_c0]
    exact hA
  have hM0 : (det (Matrix.fromBlocks A B C D)).c0 ≠ 0 := by
    rw [det_c0]
    exact hM
  have hS0 : (det (D - C * A⁻¹ * B)).c0 ≠ 0 := by
    intro h
    apply hM0
    rw [hdet, Jet2.mul_c0, h, mul_zero]
  rw [hdet, jetLog1_mul hA0 hS0]

/-- `SA3` (`logDetJet2_reindex`). The second-order coefficient does not depend on the names of
the indices. -/
theorem logDetJet2_reindex [CharZero F] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (Mk : Matrix ι ι (Jet2 F))
    (h0 : det (Mk.map Jet2.c0) ≠ 0) :
    logDetJet2 (Matrix.reindex e e Mk) = logDetJet2 Mk := by
  have h1 : det ((Matrix.reindex e e Mk).map Jet2.c0) ≠ 0 := by
    rw [← det_c0, Matrix.det_reindex_self, det_c0]
    exact h0
  rw [← jetLog2_det _ h1, ← jetLog2_det _ h0, Matrix.det_reindex_self]

/-- `SA3` (`logDetJet2_of_blocks`). THE BLOCK STEP'S OWN NUMBER, IN ANY SPLITTING OF THE INDEX
SET: if the index set is the sum of a fine and a coarse part, the second-order coefficient of
an operator is the coefficient of its fine block plus the coefficient of the operator the
coarse part is left with. -/
theorem logDetJet2_of_blocks [CharZero F] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ m ⊕ n)
    (Mk : Matrix ι ι (Jet2 F)) (h0 : det (Mk.map Jet2.c0) ≠ 0)
    (hA : det ((Matrix.reindex e e Mk).toBlocks₁₁.map Jet2.c0) ≠ 0) :
    logDetJet2 Mk =
      logDetJet2 (Matrix.reindex e e Mk).toBlocks₁₁
        + logDetJet2 ((Matrix.reindex e e Mk).toBlocks₂₂
            - (Matrix.reindex e e Mk).toBlocks₂₁ * ((Matrix.reindex e e Mk).toBlocks₁₁)⁻¹
              * (Matrix.reindex e e Mk).toBlocks₁₂) := by
  have hfb := Matrix.fromBlocks_toBlocks (Matrix.reindex e e Mk)
  have h1 : det ((Matrix.reindex e e Mk).map Jet2.c0) ≠ 0 := by
    rw [← det_c0, Matrix.det_reindex_self, det_c0]
    exact h0
  have hM : det ((Matrix.fromBlocks (Matrix.reindex e e Mk).toBlocks₁₁
      (Matrix.reindex e e Mk).toBlocks₁₂ (Matrix.reindex e e Mk).toBlocks₂₁
      (Matrix.reindex e e Mk).toBlocks₂₂).map Jet2.c0) ≠ 0 := by
    rw [hfb]
    exact h1
  rw [← logDetJet2_reindex e Mk h0, ← logDetJet2_fromBlocks _ _ _ _ hA hM, hfb]

end Schur

/-- `SA4` (`momVec_eq_block_add_schur`). THE MOMENTUM FORM OF THE VECTOR OPERATOR'S COEFFICIENT
ALONG A BLOCK STEP: at every side `N ≥ 3` and every momentum triple, for every splitting of the
indices of the operator into a fine and a coarse part whose fine block is invertible at zero
amplitude, the coefficient is the fine block's own coefficient plus the coefficient of the
operator the coarse part is left with. -/
theorem momVec_eq_block_add_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (N : ℕ) (hN : 3 ≤ N) (c s : Bool) (n2 n3 n4 : ℕ) (e : Idx N ≃ m ⊕ n)
    (hA : det ((Matrix.reindex e e
      (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₁₁.map Jet2.c0) ≠ 0) :
    momVec N c s n2 n3 n4 =
      logDetJet2 (Matrix.reindex e e (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₁₁
        + logDetJet2 ((Matrix.reindex e e (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₂₂
            - (Matrix.reindex e e (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₂₁
              * ((Matrix.reindex e e (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₁₁)⁻¹
              * (Matrix.reindex e e (vecOp (complexPhases N) N c s n2 n3 n4)).toBlocks₁₂) := by
  rw [← vecOp_logDetJet2_complex N hN c s n2 n3 n4]
  exact logDetJet2_of_blocks e _ (vecOp_det_c0_ne_zero N hN c s n2 n3 n4) hA

/-- `SA4` (`momGh_eq_block_add_schur`). The same for the ghost operator. -/
theorem momGh_eq_block_add_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (N : ℕ) (hN : 3 ≤ N) (n2 n3 n4 : ℕ) (e : Fin 1 × Fin N ≃ m ⊕ n)
    (hA : det ((Matrix.reindex e e
      (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₁₁.map Jet2.c0) ≠ 0) :
    momGh N n2 n3 n4 =
      logDetJet2 (Matrix.reindex e e (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₁₁
        + logDetJet2 ((Matrix.reindex e e (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₂₂
            - (Matrix.reindex e e (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₂₁
              * ((Matrix.reindex e e (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₁₁)⁻¹
              * (Matrix.reindex e e (ghOp (complexPhases N) N n2 n3 n4)).toBlocks₁₂) := by
  rw [← ghOp_logDetJet2_complex N hN n2 n3 n4]
  exact logDetJet2_of_blocks e _ (ghOp_det_c0_ne_zero N hN n2 n3 n4) hA

/-! ### The momentum-space coefficient as a sum over neighbouring momenta -/

section Neighbour

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

/-- The laws of the imaginary unit of a phase datum. -/
structure Phases.ImLaw (D : Phases F) : Prop where
  /-- the square of the imaginary unit -/
  ii_sq : D.ii * D.ii = -1
  /-- the conjugate of the imaginary unit -/
  cj_ii : D.cj D.ii = -D.ii

/-- The vertex of the first order from the momentum index `q` up to its neighbour `q + 1`. -/
def vtxUp {K : ℕ} (D : Phases F) (T : F → F → List (Term K F)) (q : ℕ) (pol : Fin K → F)
    (q' : ℕ) (pol' : Fin K → F) : F :=
  (symK D (T 1 0) q pol q' pol').c1 + D.cj (D.e 2) * (symK D (T 0 1) q pol q' pol').c1

/-- The vertex of the first order from the momentum index `q` down to its neighbour `q − 1`. -/
def vtxDn {K : ℕ} (D : Phases F) (T : F → F → List (Term K F)) (q : ℕ) (pol : Fin K → F)
    (q' : ℕ) (pol' : Fin K → F) : F :=
  (symK D (T 1 0) q pol q' pol').c1 + D.e 2 * (symK D (T 0 1) q pol q' pol').c1

theorem vtx1_eq_dn_add_up {K : ℕ} (D : Phases F) (N : ℕ) (T : F → F → List (Term K F)) (q : ℕ)
    (pol : Fin K → F) (q' : ℕ) (pol' : Fin K → F) :
    vtx1 D N T q pol q' pol' =
      (if (q' + 1) % N = q % N then 1 else 0) * vtxDn D T q pol q' pol'
        + (if q' % N = (q + 1) % N then 1 else 0) * vtxUp D T q pol q' pol' := rfl

theorem succ_mod_eq_ite {N q : ℕ} (hq : q < N) :
    (q + 1) % N = if q + 1 < N then q + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : q + 1 = N := by omega
    rw [h1, Nat.mod_self]

/-- Two momentum indices of a box of side `N ≥ 3` are not each the successor of the other. -/
theorem not_succ_succ {N q q' : ℕ} (hN : 3 ≤ N) (hq : q < N) (hq' : q' < N)
    (h1 : q' = (q + 1) % N) (h2 : q = (q' + 1) % N) : False := by
  rw [succ_mod_eq_ite hq] at h1
  rw [succ_mod_eq_ite hq'] at h2
  split_ifs at h1 h2 <;> omega

/-- THE SELECTION RULE ON A PRODUCT OF TWO VERTICES: on a box of side `N ≥ 3`, the vertex from
`q` to `q'` times the vertex back is the up-vertex times the down-vertex when `q'` is the
successor of `q`, the down-vertex times the up-vertex when `q` is the successor of `q'`, and
zero otherwise. -/
theorem vtx1_mul_vtx1 {K : ℕ} (D : Phases F) {N : ℕ} (hN : 3 ≤ N) (T : F → F → List (Term K F))
    {q q' : ℕ} (hq : q < N) (hq' : q' < N) (pol pol' : Fin K → F) :
    vtx1 D N T q pol q' pol' * vtx1 D N T q' pol' q pol =
      (if q' = (q + 1) % N then vtxUp D T q pol q' pol' * vtxDn D T q' pol' q pol else 0)
        + (if q = (q' + 1) % N then vtxDn D T q pol q' pol' * vtxUp D T q' pol' q pol else 0) := by
  have h1 : q % N = q := Nat.mod_eq_of_lt hq
  have h2 : q' % N = q' := Nat.mod_eq_of_lt hq'
  rw [vtx1_eq_dn_add_up, vtx1_eq_dn_add_up, h1, h2]
  by_cases hb : q' = (q + 1) % N
  · by_cases ha : q = (q' + 1) % N
    · exact (not_succ_succ hN hq hq' hb ha).elim
    · have ha' : ¬(q' + 1) % N = q := fun h ↦ ha h.symm
      simp only [ite_eq_left hb, ite_eq_left hb.symm, ite_eq_right ha, ite_eq_right ha']
      ring
  · have hb' : ¬(q + 1) % N = q' := fun h ↦ hb h.symm
    by_cases ha : q = (q' + 1) % N
    · simp only [ite_eq_right hb, ite_eq_right hb', ite_eq_left ha, ite_eq_left ha.symm]
      ring
    · have ha' : ¬(q' + 1) % N = q := fun h ↦ ha h.symm
      simp only [ite_eq_right hb, ite_eq_right hb', ite_eq_right ha, ite_eq_right ha']
      ring

/-- A sum over the momentum indices of a term carried by the successor alone. -/
theorem sum_fin_ite_succ {N : ℕ} (hN : 0 < N) (q : Fin N) (X : ℕ → F) :
    ∑ q' : Fin N, (if q'.val = (q.val + 1) % N then X q'.val else 0) = X ((q.val + 1) % N) := by
  have hlt : (q.val + 1) % N < N := Nat.mod_lt _ hN
  rw [Finset.sum_eq_single (⟨(q.val + 1) % N, hlt⟩ : Fin N)]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right fun h ↦ hb (Fin.ext h)]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- `FC1` (`momLog_eq_neighbour`). THE MOMENTUM-SPACE COEFFICIENT WITH THE SELECTION RULE CARRIED
OUT: on a box of side `N ≥ 3`, in a field where `2 ≠ 0`, it is the sum over the momentum indices
`q` of direction 1 of the trace of the second-order vertex over the propagator, minus the trace
of the up-vertex from `q` to `q + 1` times the down-vertex back over the two propagators. -/
theorem momLog_eq_neighbour {K : ℕ} (D : Phases F) {N : ℕ} (hN : 3 ≤ N) (h2 : (2 : F) ≠ 0)
    (T : F → F → List (Term K F)) (lam : ℕ → F) :
    momLog D N T lam =
      ∑ q : Fin N, (∑ μ : Fin K, vtx0 D T q.val (unitPol μ) (unitPol μ) / lam q.val
        - ∑ μ : Fin K, ∑ ν : Fin K,
            vtxUp D T q.val (unitPol μ) ((q.val + 1) % N) (unitPol ν)
              * vtxDn D T ((q.val + 1) % N) (unitPol ν) q.val (unitPol μ)
              / (lam q.val * lam ((q.val + 1) % N))) := by
  have hN0 : 0 < N := by omega
  -- the double sum with the selection rule
  have hdouble : ∑ j : Fin K × Fin N, ∑ k : Fin K × Fin N,
        vtx1 D N T j.2.val (unitPol j.1) k.2.val (unitPol k.1)
          * vtx1 D N T k.2.val (unitPol k.1) j.2.val (unitPol j.1)
          / (lam j.2.val * lam k.2.val)
      = 2 * ∑ q : Fin N, ∑ μ : Fin K, ∑ ν : Fin K,
          vtxUp D T q.val (unitPol μ) ((q.val + 1) % N) (unitPol ν)
            * vtxDn D T ((q.val + 1) % N) (unitPol ν) q.val (unitPol μ)
            / (lam q.val * lam ((q.val + 1) % N)) := by
    -- the two halves
    set X : ℕ → ℕ → F := fun q q' ↦ ∑ μ : Fin K, ∑ ν : Fin K,
      vtxUp D T q (unitPol μ) q' (unitPol ν) * vtxDn D T q' (unitPol ν) q (unitPol μ)
        / (lam q * lam q') with hX
    have hterm : ∀ q q' : Fin N, ∑ μ : Fin K, ∑ ν : Fin K,
        vtx1 D N T q.val (unitPol μ) q'.val (unitPol ν)
          * vtx1 D N T q'.val (unitPol ν) q.val (unitPol μ) / (lam q.val * lam q'.val)
        = (if q'.val = (q.val + 1) % N then X q.val q'.val else 0)
          + (if q.val = (q'.val + 1) % N then X q'.val q.val else 0) := by
      intro q q'
      have hsw : X q'.val q.val = ∑ μ : Fin K, ∑ ν : Fin K,
          vtxDn D T q.val (unitPol μ) q'.val (unitPol ν)
            * vtxUp D T q'.val (unitPol ν) q.val (unitPol μ) / (lam q.val * lam q'.val) := by
        rw [hX]
        dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        ring
      by_cases hb : q'.val = (q.val + 1) % N
      · by_cases ha : q.val = (q'.val + 1) % N
        · exact (not_succ_succ hN q.isLt q'.isLt hb ha).elim
        · rw [ite_eq_left hb, ite_eq_right ha, add_zero, hX]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [vtx1_mul_vtx1 D hN T q.isLt q'.isLt, ite_eq_left hb, ite_eq_right ha, add_zero]
      · by_cases ha : q.val = (q'.val + 1) % N
        · rw [ite_eq_right hb, ite_eq_left ha, zero_add, hsw]
          refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [vtx1_mul_vtx1 D hN T q.isLt q'.isLt, ite_eq_right hb, ite_eq_left ha, zero_add]
        · rw [ite_eq_right hb, ite_eq_right ha, add_zero]
          refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
          rw [vtx1_mul_vtx1 D hN T q.isLt q'.isLt, ite_eq_right hb, ite_eq_right ha, add_zero,
            zero_div]
    have hreorder : ∑ j : Fin K × Fin N, ∑ k : Fin K × Fin N,
          vtx1 D N T j.2.val (unitPol j.1) k.2.val (unitPol k.1)
            * vtx1 D N T k.2.val (unitPol k.1) j.2.val (unitPol j.1)
            / (lam j.2.val * lam k.2.val)
        = ∑ q : Fin N, ∑ q' : Fin N, ∑ μ : Fin K, ∑ ν : Fin K,
            vtx1 D N T q.val (unitPol μ) q'.val (unitPol ν)
              * vtx1 D N T q'.val (unitPol ν) q.val (unitPol μ) / (lam q.val * lam q'.val) := by
      simp only [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hreorder]
    have hsplit : ∑ q : Fin N, ∑ q' : Fin N,
          ((if q'.val = (q.val + 1) % N then X q.val q'.val else 0)
            + (if q.val = (q'.val + 1) % N then X q'.val q.val else 0))
        = ∑ q : Fin N, X q.val ((q.val + 1) % N) + ∑ q : Fin N, X q.val ((q.val + 1) % N) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        exact sum_fin_ite_succ hN0 q fun q' ↦ X q.val q'
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        exact sum_fin_ite_succ hN0 q' fun q ↦ X q'.val q
    rw [Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ hterm q q', hsplit,
      ← two_mul]
  unfold momLog
  rw [hdouble, Fintype.sum_prod_type_right, Finset.sum_sub_distrib]
  congr 1
  rw [← mul_assoc, one_div, inv_mul_cancel₀ h2, one_mul]

end Neighbour

/-! ### The symbols of the charged terms in closed form -/

section ChargedSymbols

variable {F : Type*} [Field F] {D : Phases F} {N : ℕ}

theorem Phases.Law.e_odd_succ_mod (L : D.Law N) (q : ℕ) :
    D.e (2 * ((q + 1) % N) + 1) = D.e (2 * q + 1) * D.e 2 := by
  rw [L.e_add (2 * ((q + 1) % N)) 1, ← L.e_two_mul_mod (q + 1), ← L.e_add, ← L.e_add]
  congr 1

/-- The symbol of a list of terms reads the second momentum index through its phase alone. -/
theorem symK_congr_right {K : ℕ} (D : Phases F) (T : List (Term K F)) (q : ℕ) (pol : Fin K → F)
    {q' q'' : ℕ} (h : D.e (2 * q' + 1) = D.e (2 * q'' + 1)) (pol' : Fin K → F) :
    symK D T q pol q' pol' = symK D T q pol q'' pol' := by
  have hph : ph D q' = ph D q'' := by
    funext s
    cases s <;> simp [ph, h]
  unfold symK symJ
  rw [hph]

/-- The symbol of a list of terms reads the first momentum index through its phase alone. -/
theorem symK_congr_left {K : ℕ} (D : Phases F) (T : List (Term K F)) {q q'' : ℕ}
    (h : D.e (2 * q + 1) = D.e (2 * q'' + 1)) (pol : Fin K → F) (q' : ℕ) (pol' : Fin K → F) :
    symK D T q pol q' pol' = symK D T q'' pol q' pol' := by
  have hph : ph D q = ph D q'' := by
    funext s
    cases s <;> simp [ph, h]
  unfold symK symJ
  rw [hph]

/-! #### The ghost -/

theorem gh_c1 (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 1 → F) (q' : ℕ)
    (pol' : Fin 1 → F) :
    (symK D (ghTerms D E2 E3 E4 1) q pol q' pol').c1 =
      D.ii * (4 * (E2 - D.cj E2) * (D.cj (pol 0) * pol' 0)) := by
  simp [symK, symJ, ghTerms, jexp, dbl, ph, I.cj_ii]
  ring

theorem gh_c1_zero (E2 E3 E4 : F) (q : ℕ) (pol : Fin 1 → F) (q' : ℕ) (pol' : Fin 1 → F) :
    (symK D (ghTerms D E2 E3 E4 0) q pol q' pol').c1 = 0 := by
  simp [symK, symJ, ghTerms, jexp, dbl]

theorem gh_c2 (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 1 → F) :
    (symK D (ghTerms D E2 E3 E4 1) q pol q pol').c2 =
      8 * (E2 + D.cj E2) * (D.cj (pol 0) * pol' 0) := by
  have hii : D.ii ^ 2 = -1 := by rw [pow_two, I.ii_sq]
  simp [symK, symJ, ghTerms, jexp, dbl, ph, I.cj_ii]
  ring_nf
  simp only [hii]
  ring

theorem gh_c2_zero (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 1 → F) :
    (symK D (ghTerms D E2 E3 E4 0) q pol q pol').c2 = 0 := by
  simp [symK, symJ, ghTerms, jexp, dbl]

/-- The second-order vertex of the ghost: `16 (E₂ + conj E₂)`, that is `32 cos k₂` in the jets
of `η = ε/8`. -/
theorem gh_vtx0 (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 1 → F) :
    vtx0 D (fun c0 _ ↦ ghTerms D E2 E3 E4 c0) q pol pol' =
      16 * (E2 + D.cj E2) * (D.cj (pol 0) * pol' 0) := by
  unfold vtx0
  simp only [gh_c2 I, gh_c2_zero]
  ring

theorem gh_vtxUp (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 1 → F) (q' : ℕ)
    (pol' : Fin 1 → F) :
    vtxUp D (fun c0 _ ↦ ghTerms D E2 E3 E4 c0) q pol q' pol' =
      D.ii * (4 * (E2 - D.cj E2) * (D.cj (pol 0) * pol' 0)) := by
  unfold vtxUp
  simp only [gh_c1 I, gh_c1_zero, mul_zero, add_zero]

theorem gh_vtxDn (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 1 → F) (q' : ℕ)
    (pol' : Fin 1 → F) :
    vtxDn D (fun c0 _ ↦ ghTerms D E2 E3 E4 c0) q pol q' pol' =
      D.ii * (4 * (E2 - D.cj E2) * (D.cj (pol 0) * pol' 0)) := by
  unfold vtxDn
  simp only [gh_c1 I, gh_c1_zero, mul_zero, add_zero]

/-- `FC2` (`gh_momLog`). THE GHOST OPERATOR IN CLOSED FORM: its momentum-space coefficient is
the sum over the momenta of direction 1 of `16 (E₂ + conj E₂)` over the propagator plus
`16 (E₂ − conj E₂)²` over the two neighbouring propagators; in the trigonometric words,
`32 cos k₂ / k̂² − 64 sin² k₂ / (k̂² (k+p)^²)`. -/
theorem gh_momLog (I : D.ImLaw) (hN : 3 ≤ N) (h2 : (2 : F) ≠ 0) (E2 E3 E4 : F)
    (lam : ℕ → F) :
    momLog D N (fun c0 _ ↦ ghTerms D E2 E3 E4 c0) lam =
      ∑ q : Fin N, (16 * (E2 + D.cj E2) / lam q.val
        + 16 * ((E2 - D.cj E2) * (E2 - D.cj E2))
          / (lam q.val * lam ((q.val + 1) % N))) := by
  rw [momLog_eq_neighbour D hN h2]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Fin.sum_univ_one, gh_vtx0 I, gh_vtxUp I, gh_vtxDn I]
  have hu : (unitPol (0 : Fin 1) : Fin 1 → F) 0 = 1 := by simp [unitPol]
  rw [hu, map_one]
  linear_combination (-(16 * ((E2 - D.cj E2) * (E2 - D.cj E2))
    / (lam q.val * lam ((q.val + 1) % N)))) * I.ii_sq

/-! #### The charged vector operator -/

theorem vec_c1_10 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F)
    (q' : ℕ) (pol' : Fin 4 → F) :
    (symK D (vecTerms D true true E2 E3 E4 1 0) q pol q' pol').c1 =
      D.ii * (D.cj (pol 0) * pol' 0 * (2 * (E2 - D.cj E2))
        + D.cj (pol 0) * pol' 1 * (-(2 * D.cj E2) - 2 - 2 * D.e (2 * q' + 1) * D.cj E2
            - 2 * D.e (2 * q' + 1) + 4 * D.e (2 * q + 1) * D.cj E2)
        + D.cj (pol 1) * pol' 0 * (2 * D.cj (D.e (2 * q + 1))
            + 2 * D.cj (D.e (2 * q + 1)) * E2 - 4 * D.cj (D.e (2 * q' + 1)) * E2 + 2 + 2 * E2)
        + D.cj (pol 1) * pol' 1 * (-(2 * D.cj (D.e (2 * q + 1))) - 4 * D.cj E2 + 4 * E2
            + 2 * D.e (2 * q' + 1))
        + D.cj (pol 2) * pol' 2 * (4 * (E2 - D.cj E2))
        + D.cj (pol 3) * pol' 3 * (4 * (E2 - D.cj E2))) := by
  simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
    stF1, stF2, stF34, stG, jexp, dbl, ph, I.cj_ii, L.cj_cj]
  ring

theorem vec_c1_01 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F)
    (q' : ℕ) (pol' : Fin 4 → F) :
    (symK D (vecTerms D true true E2 E3 E4 0 1) q pol q' pol').c1 =
      D.ii * (D.cj (pol 0) * pol' 0 * (2 * (E2 - D.cj E2))
        + D.cj (pol 0) * pol' 1 * (2 * D.cj E2 + 2 - 2 * D.e (2 * q' + 1) * D.cj E2
            + 2 * D.e (2 * q' + 1))
        + D.cj (pol 1) * pol' 0 * (-(2 * D.cj (D.e (2 * q + 1)))
            + 2 * D.cj (D.e (2 * q + 1)) * E2 - 2 - 2 * E2)
        + D.cj (pol 1) * pol' 1 * (2 * D.cj (D.e (2 * q + 1)) - 2 * D.e (2 * q' + 1))) := by
  simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
    stF1, stF2, stF34, stG, jexp, dbl, ph, I.cj_ii, L.cj_cj]
  ring

theorem vec_c2_10 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 4 → F) :
    (symK D (vecTerms D true true E2 E3 E4 1 0) q pol q pol').c2 =
      D.cj (pol 0) * pol' 0 * (-(2 * ((1 - E2) * (1 - D.cj E2))))
        + D.cj (pol 0) * pol' 1 * (6 * D.cj E2 + 2 - 6 * D.e (2 * q + 1) * D.cj E2
            - 2 * D.e (2 * q + 1))
        + D.cj (pol 1) * pol' 0 * (-(2 * D.cj (D.e (2 * q + 1)))
            - 6 * D.cj (D.e (2 * q + 1)) * E2 + 2 + 6 * E2)
        + D.cj (pol 1) * pol' 1 * (-(2 * ((1 - D.e (2 * q + 1)) * (1 - D.cj (D.e (2 * q + 1)))))
            + 8 * D.cj E2 + 8 * E2)
        + D.cj (pol 2) * pol' 2 * (8 * D.cj E2 + 8 * E2)
        + D.cj (pol 3) * pol' 3 * (8 * D.cj E2 + 8 * E2) := by
  have hii : D.ii ^ 2 = -1 := by rw [pow_two, I.ii_sq]
  simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
    stF1, stF2, stF34, stG, jexp, dbl, ph, I.cj_ii, L.cj_cj]
  ring_nf
  simp only [hii]
  ring

theorem vec_c2_01 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 4 → F) :
    (symK D (vecTerms D true true E2 E3 E4 0 1) q pol q pol').c2 =
      D.cj (pol 0) * pol' 0 * (-(2 * ((1 - E2) * (1 - D.cj E2))))
        + D.cj (pol 0) * pol' 1 * (-(2 * D.cj E2) + 2 + 2 * D.e (2 * q + 1) * D.cj E2
            - 2 * D.e (2 * q + 1))
        + D.cj (pol 1) * pol' 0 * (-(2 * D.cj (D.e (2 * q + 1)))
            + 2 * D.cj (D.e (2 * q + 1)) * E2 + 2 - 2 * E2)
        + D.cj (pol 1) * pol' 1
          * (-(2 * ((1 - D.e (2 * q + 1)) * (1 - D.cj (D.e (2 * q + 1)))))) := by
  have hii : D.ii ^ 2 = -1 := by rw [pow_two, I.ii_sq]
  simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
    stF1, stF2, stF34, stG, jexp, dbl, ph, I.cj_ii, L.cj_cj]
  ring_nf
  simp only [hii]
  ring

theorem vec_c2_11 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol pol' : Fin 4 → F) :
    (symK D (vecTerms D true true E2 E3 E4 1 1) q pol q pol').c2 =
      (8 * D.cj E2 + 8 * E2) * (D.cj (pol 0) * pol' 0 + D.cj (pol 1) * pol' 1
        + D.cj (pol 2) * pol' 2 + D.cj (pol 3) * pol' 3) := by
  have hii : D.ii ^ 2 = -1 := by rw [pow_two, I.ii_sq]
  simp [symK, symJ, vecTerms, vecTermsCore, spinTerms, pairs4, stF12, stU1, stU2, stU3, stU4,
    stF1, stF2, stF34, stG, jexp, dbl, ph, I.cj_ii, L.cj_cj]
  ring_nf
  simp only [hii]
  ring

/-- The traced second-order vertex of the charged vector operator at the momentum index `q`:
`64 (E₂ + conj E₂) − p̂² (8 (E₂ + conj E₂) + 4 k̂₂² + 4 k̂₁²)`, the lattice momenta as products
`(1 − e)(1 − conj e)`. -/
def chTad (D : Phases F) (E2 : F) (q : ℕ) : F :=
  64 * (E2 + D.cj E2) - (2 - D.e 2 - D.cj (D.e 2))
    * (8 * (E2 + D.cj E2) + 4 * ((1 - E2) * (1 - D.cj E2))
      + 4 * ((1 - D.e (2 * q + 1)) * (1 - D.cj (D.e (2 * q + 1)))))

/-- The factor of `p̂²` in the traced product of the two first-order vertices of the charged
vector operator: `Ξ = 16 cos² k₂ + 32 cos k₂ + 24 − 8 cos(k₁ + k₁⁺) + 16 (1 + cos k₂)
(cos k₁ + cos k₁⁺)`, `k₁⁺ = k₁ + p`, in the phases. -/
def chXi (D : Phases F) (E2 : F) (q : ℕ) : F :=
  4 * ((E2 + D.cj E2) * (E2 + D.cj E2)) + 16 * (E2 + D.cj E2) + 24
    - 4 * (D.e (2 * q + 1) * (D.e (2 * q + 1) * D.e 2)
        + D.cj (D.e (2 * q + 1)) * (D.cj (D.e (2 * q + 1)) * D.cj (D.e 2)))
    + 4 * (2 + E2 + D.cj E2) * (D.e (2 * q + 1) + D.cj (D.e (2 * q + 1))
        + D.e (2 * q + 1) * D.e 2 + D.cj (D.e (2 * q + 1)) * D.cj (D.e 2))

/-- The traced product of the two first-order vertices of the charged vector operator between
the momentum index `q` and its successor: `−64 (E₂ − conj E₂)² + p̂² Ξ`, that is
`256 sin² k₂ + p̂² Ξ`. -/
def chBub (D : Phases F) (E2 : F) (q : ℕ) : F :=
  -(64 * ((E2 - D.cj E2) * (E2 - D.cj E2))) + (2 - D.e 2 - D.cj (D.e 2)) * chXi D E2 q

/-- `FC3` (`vec_trace_vtx0`). The trace over the four polarisations of the second-order vertex
of the charged vector operator. -/
theorem vec_trace_vtx0 (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) :
    ∑ μ : Fin 4, vtx0 D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q (unitPol μ)
        (unitPol μ) = chTad D E2 q := by
  unfold vtx0 chTad
  simp only [vec_c2_10 L I, vec_c2_01 L I, vec_c2_11 L I]
  rw [Fin.sum_univ_four]
  simp [unitPol]
  ring

theorem vec_vtxUp (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F)
    (q' : ℕ) (pol' : Fin 4 → F) :
    vtxUp D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q pol q' pol' =
      D.ii * (D.cj (pol 0) * pol' 0 * (2 * (E2 - D.cj E2) * (1 + D.cj (D.e 2)))
        + D.cj (pol 0) * pol' 1 * (-(2 * D.cj E2) - 2 - 2 * D.e (2 * q' + 1) * D.cj E2
            - 2 * D.e (2 * q' + 1) + 4 * D.e (2 * q + 1) * D.cj E2
            + D.cj (D.e 2) * (2 * D.cj E2 + 2 - 2 * D.e (2 * q' + 1) * D.cj E2
              + 2 * D.e (2 * q' + 1)))
        + D.cj (pol 1) * pol' 0 * (2 * D.cj (D.e (2 * q + 1))
            + 2 * D.cj (D.e (2 * q + 1)) * E2 - 4 * D.cj (D.e (2 * q' + 1)) * E2 + 2 + 2 * E2
            + D.cj (D.e 2) * (-(2 * D.cj (D.e (2 * q + 1)))
              + 2 * D.cj (D.e (2 * q + 1)) * E2 - 2 - 2 * E2))
        + D.cj (pol 1) * pol' 1 * (-(2 * D.cj (D.e (2 * q + 1))) - 4 * D.cj E2 + 4 * E2
            + 2 * D.e (2 * q' + 1)
            + D.cj (D.e 2) * (2 * D.cj (D.e (2 * q + 1)) - 2 * D.e (2 * q' + 1)))
        + D.cj (pol 2) * pol' 2 * (4 * (E2 - D.cj E2))
        + D.cj (pol 3) * pol' 3 * (4 * (E2 - D.cj E2))) := by
  unfold vtxUp
  simp only [vec_c1_10 L I, vec_c1_01 L I]
  ring

theorem vec_vtxDn (L : D.Law N) (I : D.ImLaw) (E2 E3 E4 : F) (q : ℕ) (pol : Fin 4 → F)
    (q' : ℕ) (pol' : Fin 4 → F) :
    vtxDn D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q pol q' pol' =
      D.ii * (D.cj (pol 0) * pol' 0 * (2 * (E2 - D.cj E2) * (1 + D.e 2))
        + D.cj (pol 0) * pol' 1 * (-(2 * D.cj E2) - 2 - 2 * D.e (2 * q' + 1) * D.cj E2
            - 2 * D.e (2 * q' + 1) + 4 * D.e (2 * q + 1) * D.cj E2
            + D.e 2 * (2 * D.cj E2 + 2 - 2 * D.e (2 * q' + 1) * D.cj E2
              + 2 * D.e (2 * q' + 1)))
        + D.cj (pol 1) * pol' 0 * (2 * D.cj (D.e (2 * q + 1))
            + 2 * D.cj (D.e (2 * q + 1)) * E2 - 4 * D.cj (D.e (2 * q' + 1)) * E2 + 2 + 2 * E2
            + D.e 2 * (-(2 * D.cj (D.e (2 * q + 1)))
              + 2 * D.cj (D.e (2 * q + 1)) * E2 - 2 - 2 * E2))
        + D.cj (pol 1) * pol' 1 * (-(2 * D.cj (D.e (2 * q + 1))) - 4 * D.cj E2 + 4 * E2
            + 2 * D.e (2 * q' + 1)
            + D.e 2 * (2 * D.cj (D.e (2 * q + 1)) - 2 * D.e (2 * q' + 1)))
        + D.cj (pol 2) * pol' 2 * (4 * (E2 - D.cj E2))
        + D.cj (pol 3) * pol' 3 * (4 * (E2 - D.cj E2))) := by
  unfold vtxDn
  simp only [vec_c1_10 L I, vec_c1_01 L I]
  ring

/-- `FC4` (`vec_trace_up_dn`). The trace over the polarisations of the up-vertex from `q` to a
neighbour `q'` (its phase the phase of `q` times `e 2`) times the down-vertex back, for a
transverse phase of unit modulus. -/
theorem vec_trace_up_dn (L : D.Law N) (I : D.ImLaw) {E2 : F} (hE2 : E2 * D.cj E2 = 1)
    (E3 E4 : F) (q : ℕ) {q' : ℕ} (hq' : D.e (2 * q' + 1) = D.e (2 * q + 1) * D.e 2) :
    ∑ μ : Fin 4, ∑ ν : Fin 4,
        vtxUp D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q (unitPol μ) q' (unitPol ν)
          * vtxDn D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q' (unitPol ν) q
            (unitPol μ) = chBub D E2 q := by
  have hprod : ∀ a b : F, D.ii * a * (D.ii * b) = -(a * b) := fun a b ↦ by
    linear_combination (a * b) * I.ii_sq
  have hz : D.cj (D.e (2 * q + 1)) = (D.e (2 * q + 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (L.e_cj _)
  have hw : D.cj (D.e 2) = (D.e 2)⁻¹ := eq_inv_of_mul_eq_one_right (L.e_cj _)
  have hE : D.cj E2 = E2⁻¹ := eq_inv_of_mul_eq_one_right hE2
  have hz0 : D.e (2 * q + 1) ≠ 0 := L.e_ne_zero _
  have hw0 : D.e 2 ≠ 0 := L.e_ne_zero _
  have hE0 : E2 ≠ 0 := left_ne_zero_of_mul_eq_one hE2
  simp only [vec_vtxUp L I, vec_vtxDn L I, hprod]
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four]
  unfold chBub chXi
  simp [unitPol, hq', hz, hw, hE]
  field_simp
  ring

/-- `FC5` (`vec_momLog`). THE CHARGED VECTOR OPERATOR IN CLOSED FORM: for a transverse phase of
unit modulus, its momentum-space coefficient is the sum over the momenta of direction 1 of the
traced second-order vertex over the propagator minus the traced product of the two first-order
vertices over the two neighbouring propagators. -/
theorem vec_momLog (L : D.Law N) (I : D.ImLaw) (hN : 3 ≤ N) (h2 : (2 : F) ≠ 0) {E2 : F}
    (hE2 : E2 * D.cj E2 = 1) (E3 E4 : F) (lam : ℕ → F) :
    momLog D N (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) lam =
      ∑ q : Fin N, (chTad D E2 q.val / lam q.val
        - chBub D E2 q.val / (lam q.val * lam ((q.val + 1) % N))) := by
  rw [momLog_eq_neighbour D hN h2]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_div, vec_trace_vtx0 L I]
  congr 1
  have h : ∑ μ : Fin 4, ∑ ν : Fin 4,
        vtxUp D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q.val (unitPol μ)
            ((q.val + 1) % N) (unitPol ν)
          * vtxDn D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) ((q.val + 1) % N)
            (unitPol ν) q.val (unitPol μ)
          / (lam q.val * lam ((q.val + 1) % N))
      = (∑ μ : Fin 4, ∑ ν : Fin 4,
        vtxUp D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) q.val (unitPol μ)
            ((q.val + 1) % N) (unitPol ν)
          * vtxDn D (fun c0 c1 ↦ vecTerms D true true E2 E3 E4 c0 c1) ((q.val + 1) % N)
            (unitPol ν) q.val (unitPol μ)) / (lam q.val * lam ((q.val + 1) % N)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_div]
  rw [h, vec_trace_up_dn L I hE2 E3 E4 q.val (L.e_odd_succ_mod q.val)]

end ChargedSymbols

/-! ### The charged part of the reading in closed form -/

/-- `cos(π m / N)`: the cosine of a multiple of half the momentum unit of the box of side `N`. -/
noncomputable def cs (N m : ℕ) : ℝ := Real.cos (Real.pi * m / N)

/-- The denominator of the free propagator at four momentum indices, as a real number:
`Σ_μ (2 − 2 cos k_μ)`, the index `q` on direction 1. -/
noncomputable def lamR (N q a b c : ℕ) : ℝ :=
  (2 - 2 * cs N (2 * q + 1)) + (2 - 2 * cs N (2 * a + 1)) + (2 - 2 * cs N (2 * b + 1))
    + (2 - 2 * cs N (2 * c + 1))

/-- The squared lattice momentum of the background, `2 − 2 cos(2π/N)`. -/
noncomputable def p2R (N : ℕ) : ℝ := 2 - 2 * cs N 2

/-- The traced second-order vertex of the charged vector operator, as a real number:
`128 cos k₂ − p̂² (16 + 8 cos k₂ − 8 cos k₁)`. -/
noncomputable def chTadR (N q a : ℕ) : ℝ :=
  128 * cs N (2 * a + 1) - p2R N * (16 + 8 * cs N (2 * a + 1) - 8 * cs N (2 * q + 1))

/-- The factor `Ξ` of the charged vector operator, as a real number:
`16 cos² k₂ + 32 cos k₂ + 24 − 8 cos(k₁ + k₁⁺) + 16 (1 + cos k₂)(cos k₁ + cos k₁⁺)`. -/
noncomputable def chXiR (N q a : ℕ) : ℝ :=
  16 * cs N (2 * a + 1) ^ 2 + 32 * cs N (2 * a + 1) + 24 - 8 * cs N (4 * q + 4)
    + 16 * (1 + cs N (2 * a + 1)) * (cs N (2 * q + 1) + cs N (2 * q + 3))

/-- The traced product of the two first-order vertices of the charged vector operator, as a
real number: `256 sin² k₂ + p̂² Ξ`. -/
noncomputable def chBubR (N q a : ℕ) : ℝ :=
  256 * (1 - cs N (2 * a + 1) ^ 2) + p2R N * chXiR N q a

/-- The coefficient of the charged vector operator at a momentum triple, as a real sum over
the momenta of direction 1. -/
noncomputable def vecR (N a b c : ℕ) : ℝ :=
  ∑ q ∈ Finset.range N, (chTadR N q a / lamR N q a b c
    - chBubR N q a / (lamR N q a b c * lamR N (q + 1) a b c))

/-- The coefficient of the ghost operator at a momentum triple, as a real sum over the momenta
of direction 1: `32 cos k₂ / k̂² − 64 sin² k₂ / (k̂² (k + p)^²)`. -/
noncomputable def ghR (N a b c : ℕ) : ℝ :=
  ∑ q ∈ Finset.range N, (32 * cs N (2 * a + 1) / lamR N q a b c
    - 64 * (1 - cs N (2 * a + 1) ^ 2) / (lamR N q a b c * lamR N (q + 1) a b c))

theorem complexPhases_imLaw (N : ℕ) : (complexPhases N).ImLaw :=
  ⟨Complex.I_mul_I, Complex.conj_I⟩

/-- A phase plus its conjugate is twice a cosine. -/
theorem complex_e_add_cj (N m : ℕ) :
    (complexPhases N).e m + (complexPhases N).cj ((complexPhases N).e m)
      = 2 * ((cs N m : ℝ) : ℂ) := by
  have h1 : (complexPhases N).e m
      = Complex.exp (((Real.pi * m / N : ℝ) : ℂ) * Complex.I) := by
    simp only [complexPhases]
    congr 1
    push_cast
    ring
  have h2 : (complexPhases N).cj ((complexPhases N).e m)
      = Complex.exp (-((Real.pi * m / N : ℝ) : ℂ) * Complex.I) := by
    rw [h1]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h3 := Complex.two_cos (((Real.pi * m / N : ℝ) : ℂ))
  unfold cs
  rw [h2, h1]
  push_cast at h3 ⊢
  linear_combination -h3

/-- The squared lattice momentum of a phase, as a real number. -/
theorem complex_khat (N : ℕ) (hN : 0 < N) (m : ℕ) :
    (1 - (complexPhases N).e m) * (1 - (complexPhases N).cj ((complexPhases N).e m))
      = ((2 - 2 * cs N m : ℝ) : ℂ) := by
  have h := (complexPhases_law N hN).e_cj m
  have h2 := complex_e_add_cj N m
  push_cast
  linear_combination h - h2

/-- The square of a phase minus its conjugate, as a real number: `−4 sin²`. -/
theorem complex_e_sub_cj_sq (N : ℕ) (hN : 0 < N) (m : ℕ) :
    ((complexPhases N).e m - (complexPhases N).cj ((complexPhases N).e m))
        * ((complexPhases N).e m - (complexPhases N).cj ((complexPhases N).e m))
      = ((4 * cs N m ^ 2 - 4 : ℝ) : ℂ) := by
  have h := (complexPhases_law N hN).e_cj m
  have h2 := complex_e_add_cj N m
  push_cast
  linear_combination ((complexPhases N).e m + (complexPhases N).cj ((complexPhases N).e m)
    + 2 * ((cs N m : ℝ) : ℂ)) * h2 - 4 * h

theorem complex_p2 (N : ℕ) :
    2 - (complexPhases N).e 2 - (complexPhases N).cj ((complexPhases N).e 2)
      = ((p2R N : ℝ) : ℂ) := by
  have h2 := complex_e_add_cj N 2
  unfold p2R
  push_cast
  linear_combination -h2

theorem complex_lamOf (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1)) ((complexPhases N).e (2 * b + 1))
        ((complexPhases N).e (2 * c + 1)) q = ((lamR N q a b c : ℝ) : ℂ) := by
  unfold lamOf lamR
  rw [complex_khat N hN, complex_khat N hN, complex_khat N hN, complex_khat N hN]
  push_cast
  ring

theorem lamOf_succ_mod {F : Type*} [Field F] {D : Phases F} {N : ℕ} (L : D.Law N)
    (E2 E3 E4 : F) (q : ℕ) :
    lamOf D E2 E3 E4 ((q + 1) % N) = lamOf D E2 E3 E4 (q + 1) := by
  have h : D.e (2 * ((q + 1) % N) + 1) = D.e (2 * (q + 1) + 1) := by
    rw [L.e_odd_succ_mod, ← L.e_add]
    congr 1
  unfold lamOf
  rw [h]

theorem complex_chTad (N : ℕ) (hN : 0 < N) (q a : ℕ) :
    chTad (complexPhases N) ((complexPhases N).e (2 * a + 1)) q = ((chTadR N q a : ℝ) : ℂ) := by
  unfold chTad chTadR
  rw [complex_p2, complex_e_add_cj, complex_khat N hN, complex_khat N hN]
  push_cast
  ring

theorem chXi_real_aux {R : Type*} [CommRing R] (E Eb z zb zp zpb zz zzb c2 c1 c1p czz : R)
    (hE : E + Eb = 2 * c2) (hz : z + zb = 2 * c1) (hp : zp + zpb = 2 * c1p)
    (hzz : zz + zzb = 2 * czz) :
    4 * ((E + Eb) * (E + Eb)) + 16 * (E + Eb) + 24 - 4 * (zz + zzb)
        + 4 * (2 + E + Eb) * (z + zb + zp + zpb)
      = 16 * c2 ^ 2 + 32 * c2 + 24 - 8 * czz + 16 * (1 + c2) * (c1 + c1p) := by
  have h1 : 2 + E + Eb = 2 + 2 * c2 := by rw [add_assoc, hE]
  have h2 : z + zb + zp + zpb = 2 * c1 + 2 * c1p := by rw [add_assoc (z + zb), hz, hp]
  rw [hE, hzz, h1, h2]
  ring

theorem complex_chXi (N : ℕ) (hN : 0 < N) (q a : ℕ) :
    chXi (complexPhases N) ((complexPhases N).e (2 * a + 1)) q = ((chXiR N q a : ℝ) : ℂ) := by
  have L := complexPhases_law N hN
  have hp1 : (complexPhases N).e (2 * q + 1) * (complexPhases N).e 2
      = (complexPhases N).e (2 * q + 3) := by
    rw [← L.e_add]
  have hp2 : (complexPhases N).cj ((complexPhases N).e (2 * q + 1))
        * (complexPhases N).cj ((complexPhases N).e 2)
      = (complexPhases N).cj ((complexPhases N).e (2 * q + 3)) := by
    rw [← map_mul, hp1]
  have hz1 : (complexPhases N).e (2 * q + 1)
        * ((complexPhases N).e (2 * q + 1) * (complexPhases N).e 2)
      = (complexPhases N).e (4 * q + 4) := by
    rw [← L.e_add, ← L.e_add]
    congr 1
    ring
  have hz2 : (complexPhases N).cj ((complexPhases N).e (2 * q + 1))
        * ((complexPhases N).cj ((complexPhases N).e (2 * q + 1))
          * (complexPhases N).cj ((complexPhases N).e 2))
      = (complexPhases N).cj ((complexPhases N).e (4 * q + 4)) := by
    rw [← map_mul, ← map_mul, hz1]
  unfold chXi chXiR
  rw [hz1, hz2, hp1, hp2]
  rw [chXi_real_aux _ _ _ _ _ _ _ _ _ _ _ _ (complex_e_add_cj N (2 * a + 1))
    (complex_e_add_cj N (2 * q + 1)) (complex_e_add_cj N (2 * q + 3))
    (complex_e_add_cj N (4 * q + 4))]
  push_cast
  ring

theorem complex_chBub (N : ℕ) (hN : 0 < N) (q a : ℕ) :
    chBub (complexPhases N) ((complexPhases N).e (2 * a + 1)) q = ((chBubR N q a : ℝ) : ℂ) := by
  unfold chBub chBubR
  rw [complex_p2, complex_chXi N hN, complex_e_sub_cj_sq N hN]
  push_cast
  ring

/-- `FC6` (`momVec_charged`). THE CHARGED VECTOR OPERATOR'S COEFFICIENT AT A MOMENTUM TRIPLE IS A
REAL SUM OVER THE MOMENTA OF DIRECTION 1, at every side `N ≥ 3`. -/
theorem momVec_charged (N : ℕ) (hN : 3 ≤ N) (a b c : ℕ) :
    momVec N true true a b c = ((vecR N a b c : ℝ) : ℂ) := by
  have hN0 : 0 < N := by omega
  have L := complexPhases_law N hN0
  unfold momVec vecR
  rw [vec_momLog L (complexPhases_imLaw N) hN two_ne_zero (L.e_cj _),
    Fin.sum_univ_eq_sum_range (fun q ↦ chTad (complexPhases N) ((complexPhases N).e (2 * a + 1)) q
      / lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
        ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1)) q
      - chBub (complexPhases N) ((complexPhases N).e (2 * a + 1)) q
        / (lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
            ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1)) q
          * lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
            ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1))
            ((q + 1) % N))) N]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [lamOf_succ_mod L, complex_lamOf N hN0, complex_lamOf N hN0, complex_chTad N hN0,
    complex_chBub N hN0]
  push_cast
  ring

/-- `FC6` (`momGh_closed`). THE GHOST OPERATOR'S COEFFICIENT AT A MOMENTUM TRIPLE IS A REAL SUM
OVER THE MOMENTA OF DIRECTION 1, at every side `N ≥ 3`. -/
theorem momGh_closed (N : ℕ) (hN : 3 ≤ N) (a b c : ℕ) :
    momGh N a b c = ((ghR N a b c : ℝ) : ℂ) := by
  have hN0 : 0 < N := by omega
  have L := complexPhases_law N hN0
  unfold momGh ghR
  rw [gh_momLog (complexPhases_imLaw N) hN two_ne_zero,
    Fin.sum_univ_eq_sum_range (fun q ↦ 16 * ((complexPhases N).e (2 * a + 1)
        + (complexPhases N).cj ((complexPhases N).e (2 * a + 1)))
      / lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
        ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1)) q
      + 16 * (((complexPhases N).e (2 * a + 1)
          - (complexPhases N).cj ((complexPhases N).e (2 * a + 1)))
        * ((complexPhases N).e (2 * a + 1)
          - (complexPhases N).cj ((complexPhases N).e (2 * a + 1))))
        / (lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
            ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1)) q
          * lamOf (complexPhases N) ((complexPhases N).e (2 * a + 1))
            ((complexPhases N).e (2 * b + 1)) ((complexPhases N).e (2 * c + 1))
            ((q + 1) % N))) N]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [lamOf_succ_mod L, complex_lamOf N hN0, complex_lamOf N hN0, complex_e_add_cj,
    complex_e_sub_cj_sq N hN0]
  push_cast
  ring

/-- The cosine table is even under the reflection `n ↦ N − 1 − n` of the momentum index. -/
theorem cs_reflect (N : ℕ) {n : ℕ} (hn : n < N) :
    cs N (2 * (N - 1 - n) + 1) = cs N (2 * n + 1) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : N - 1 - n + n + 1 = N := by omega
  have h1 : ((N - 1 - n : ℕ) : ℝ) = (N : ℝ) - 1 - (n : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) h0
    push_cast at h
    linarith
  have h2 : Real.pi * ((2 * (N - 1 - n) + 1 : ℕ) : ℝ) / N
      = 2 * Real.pi - Real.pi * ((2 * n + 1 : ℕ) : ℝ) / N := by
    push_cast
    rw [h1]
    field_simp
    ring
  unfold cs
  rw [h2, Real.cos_two_pi_sub]

theorem p2R_eq (N : ℕ) : p2R N = 2 - 2 * Real.cos (2 * Real.pi / N) := by
  unfold p2R cs
  congr 3
  push_cast
  ring

theorem lamR_swap (N q a b c : ℕ) : lamR N q a b c = lamR N q a c b := by
  unfold lamR
  ring

theorem vecR_swap (N a b c : ℕ) : vecR N a b c = vecR N a c b := by
  unfold vecR
  simp only [lamR_swap N _ a b c]

theorem ghR_swap (N a b c : ℕ) : ghR N a b c = ghR N a c b := by
  unfold ghR
  simp only [lamR_swap N _ a b c]

theorem vecR_reflect_fst (N : ℕ) {a : ℕ} (ha : a < N) (b c : ℕ) :
    vecR N (N - 1 - a) b c = vecR N a b c := by
  unfold vecR chTadR chBubR chXiR lamR
  simp only [cs_reflect N ha]

theorem vecR_reflect_snd (N : ℕ) (a : ℕ) {b : ℕ} (hb : b < N) (c : ℕ) :
    vecR N a (N - 1 - b) c = vecR N a b c := by
  unfold vecR lamR
  simp only [cs_reflect N hb]

theorem vecR_reflect_trd (N : ℕ) (a b : ℕ) {c : ℕ} (hc : c < N) :
    vecR N a b (N - 1 - c) = vecR N a b c := by
  unfold vecR lamR
  simp only [cs_reflect N hc]

theorem ghR_reflect_fst (N : ℕ) {a : ℕ} (ha : a < N) (b c : ℕ) :
    ghR N (N - 1 - a) b c = ghR N a b c := by
  unfold ghR lamR
  simp only [cs_reflect N ha]

theorem ghR_reflect_snd (N : ℕ) (a : ℕ) {b : ℕ} (hb : b < N) (c : ℕ) :
    ghR N a (N - 1 - b) c = ghR N a b c := by
  unfold ghR lamR
  simp only [cs_reflect N hb]

theorem ghR_reflect_trd (N : ℕ) (a b : ℕ) {c : ℕ} (hc : c < N) :
    ghR N a b (N - 1 - c) = ghR N a b c := by
  unfold ghR lamR
  simp only [cs_reflect N hc]

/-- The instrument's weighted sum of a function of the momentum triple that is even under the
three reflections and symmetric in its last two indices is the sum over the whole box. -/
theorem weightedTriples_sum_box (M : ℕ) (g : ℕ → ℕ → ℕ → ℂ) (hsym : ∀ a b c, g a b c = g a c b)
    (h1 : ∀ a b c, a < 2 * M → g (2 * M - 1 - a) b c = g a b c)
    (h2 : ∀ a b c, b < 2 * M → g a (2 * M - 1 - b) c = g a b c)
    (h3 : ∀ a b c, c < 2 * M → g a b (2 * M - 1 - c) = g a b c) :
    ((weightedTriples (2 * M)).map fun t ↦ (t.2.2.2 : ℂ) * g t.1 t.2.1 t.2.2.1).sum =
      ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
        g a b c := by
  rw [weightedTriples_sum (2 * M) g hsym, Nat.mul_div_cancel_left M (by norm_num : 0 < 2),
    sum_box_of_reflect M g h1 h2 h3]

/-- `FC7` (`oneLoopVecSum_closed`). The weighted sum of the charged vector operator's
coefficients at an even side `N = 2M ≥ 4` is a real sum over the whole momentum box. -/
theorem oneLoopVecSum_closed (M : ℕ) (hM : 2 ≤ M) :
    oneLoopVecSum (2 * M) = ((∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
      ∑ c ∈ Finset.range (2 * M), vecR (2 * M) a b c : ℝ) : ℂ) := by
  have hN : 3 ≤ 2 * M := by omega
  unfold oneLoopVecSum
  simp only [vecOp_logDetJet2_complex (2 * M) hN, momVec_charged (2 * M) hN]
  refine (weightedTriples_sum_box M (fun a b c ↦ ((vecR (2 * M) a b c : ℝ) : ℂ)) ?_ ?_ ?_ ?_).trans
    ?_
  · intro a b c
    rw [vecR_swap]
  · intro a b c ha
    rw [vecR_reflect_fst (2 * M) ha]
  · intro a b c hb
    rw [vecR_reflect_snd (2 * M) a hb]
  · intro a b c hc
    rw [vecR_reflect_trd (2 * M) a b hc]
  · push_cast
    rfl

/-- `FC7` (`oneLoopGhSum_closed`). The same for the ghost operator. -/
theorem oneLoopGhSum_closed (M : ℕ) (hM : 2 ≤ M) :
    oneLoopGhSum (2 * M) = ((∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
      ∑ c ∈ Finset.range (2 * M), ghR (2 * M) a b c : ℝ) : ℂ) := by
  have hN : 3 ≤ 2 * M := by omega
  unfold oneLoopGhSum
  simp only [ghOp_logDetJet2_complex (2 * M) hN, momGh_closed (2 * M) hN]
  refine (weightedTriples_sum_box M (fun a b c ↦ ((ghR (2 * M) a b c : ℝ) : ℂ)) ?_ ?_ ?_ ?_).trans
    ?_
  · intro a b c
    rw [ghR_swap]
  · intro a b c ha
    rw [ghR_reflect_fst (2 * M) ha]
  · intro a b c hb
    rw [ghR_reflect_snd (2 * M) a hb]
  · intro a b c hc
    rw [ghR_reflect_trd (2 * M) a b hc]
  · push_cast
    rfl

/-- `FC8` (`oneLoopChargedPart_closed`). THE CHARGED PART OF THE READING IN CLOSED FORM AT EVERY
EVEN SIDE `N = 2M ≥ 4`: the normalisation times the sum over the whole antiperiodic momentum
box of the charged vector operator's coefficient minus twice the ghost's, each a real sum of
trigonometric terms over the two neighbouring propagators. -/
theorem oneLoopChargedPart_closed (M : ℕ) (hM : 2 ≤ M) :
    oneLoopChargedPart (2 * M) =
      1 / (4 * ((2 * M : ℕ) : ℝ) ^ 4 * p2R (2 * M))
        * ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
            (vecR (2 * M) a b c - 2 * ghR (2 * M) a b c) := by
  unfold oneLoopChargedPart
  rw [oneLoopVecSum_closed M hM, oneLoopGhSum_closed M hM, p2R_eq]
  have h : (((∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
        ∑ c ∈ Finset.range (2 * M), vecR (2 * M) a b c : ℝ) : ℂ)
      - 2 * ((∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
        ∑ c ∈ Finset.range (2 * M), ghR (2 * M) a b c : ℝ) : ℂ))
      = ((∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M), ∑ c ∈ Finset.range (2 * M),
            (vecR (2 * M) a b c - 2 * ghR (2 * M) a b c) : ℝ) : ℂ) := by
    have hsum : ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
          ∑ c ∈ Finset.range (2 * M), (vecR (2 * M) a b c - 2 * ghR (2 * M) a b c)
        = ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
            ∑ c ∈ Finset.range (2 * M), vecR (2 * M) a b c
          - 2 * ∑ a ∈ Finset.range (2 * M), ∑ b ∈ Finset.range (2 * M),
            ∑ c ∈ Finset.range (2 * M), ghR (2 * M) a b c := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

/-! ### The Ward form of the charged part: the factor `p̂²` made explicit -/

/-- The cosine of an odd multiple of `π/N` is below one: no antiperiodic momentum vanishes. -/
theorem cs_odd_lt_one (N : ℕ) (hN : 0 < N) (n : ℕ) : cs N (2 * n + 1) < 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h ↦ ?_
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp h
  have h3 : 2 * (k : ℝ) * N - (2 * (n : ℝ) + 1) = 0 := by
    have h2 := hk
    push_cast at h2
    field_simp at h2
    linear_combination h2
  have h4 : (2 * (k * (N : ℤ)) : ℤ) = 2 * (n : ℤ) + 1 := by
    have h5 : ((2 * (k * (N : ℤ)) : ℤ) : ℝ) = ((2 * (n : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linear_combination h3
    exact_mod_cast h5
  generalize k * (N : ℤ) = X at h4
  omega

/-- The denominator of the free propagator is positive on the antiperiodic box. -/
theorem lamR_pos (N : ℕ) (hN : 0 < N) (q a b c : ℕ) : 0 < lamR N q a b c := by
  have h1 := cs_odd_lt_one N hN q
  have h2 := cs_odd_lt_one N hN a
  have h3 := cs_odd_lt_one N hN b
  have h4 := cs_odd_lt_one N hN c
  unfold lamR
  linarith

/-- The cosine table has the period `2N`. -/
theorem cs_add_two_mul (N : ℕ) (hN : 0 < N) (m : ℕ) : cs N (m + 2 * N) = cs N m := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : Real.pi * ((m + 2 * N : ℕ) : ℝ) / N = Real.pi * (m : ℝ) / N + 2 * Real.pi := by
    push_cast
    field_simp
  unfold cs
  rw [h, Real.cos_add_two_pi]

theorem lamR_add_side (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    lamR N (q + N) a b c = lamR N q a b c := by
  have h : 2 * (q + N) + 1 = 2 * q + 1 + 2 * N := by ring
  unfold lamR
  rw [h, cs_add_two_mul N hN]

/-- A sum over the momenta of direction 1 does not change under the shift by the background's
momentum. -/
theorem sum_range_shift (N : ℕ) (f : ℕ → ℝ) (h : f N = f 0) :
    ∑ q ∈ Finset.range N, f (q + 1) = ∑ q ∈ Finset.range N, f q := by
  have h1 := Finset.sum_range_succ f N
  have h2 := Finset.sum_range_succ' f N
  linarith

/-- The squared difference of two neighbouring cosines: `(cos k₁ − cos k₁⁺)² =
(1 − cos(k₁ + k₁⁺))(1 − cos p)`. -/
theorem cs_diff_sq (N q : ℕ) :
    (cs N (2 * q + 1) - cs N (2 * q + 3)) ^ 2 = (1 - cs N (4 * q + 4)) * (1 - cs N 2) := by
  have e1 : Real.pi * ((2 * q + 1 : ℕ) : ℝ) / N
      = Real.pi * (2 * (q : ℝ) + 2) / N - Real.pi / N := by
    push_cast
    ring
  have e2 : Real.pi * ((2 * q + 3 : ℕ) : ℝ) / N
      = Real.pi * (2 * (q : ℝ) + 2) / N + Real.pi / N := by
    push_cast
    ring
  have e3 : Real.pi * ((4 * q + 4 : ℕ) : ℝ) / N = 2 * (Real.pi * (2 * (q : ℝ) + 2) / N) := by
    push_cast
    ring
  have e4 : Real.pi * ((2 : ℕ) : ℝ) / N = 2 * (Real.pi / N) := by
    push_cast
    ring
  have hs := Real.sin_sq_add_cos_sq (Real.pi * (2 * (q : ℝ) + 2) / N)
  have hd := Real.sin_sq_add_cos_sq (Real.pi / N)
  unfold cs
  rw [e1, e2, e3, e4, Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination (4 * (1 - Real.cos (Real.pi / N) ^ 2)) * hs
    + (4 * Real.sin (Real.pi * (2 * (q : ℝ) + 2) / N) ^ 2) * hd

/-- THE SYMMETRISATION OVER THE SHIFT: the sum over the momenta of direction 1 of the inverse
of two neighbouring propagators is the sum of the inverse square of one, minus `p̂²` times the
sum of `(1 − cos(k₁ + k₁⁺))` over the square of the two. -/
theorem sum_inv_lamR_mul_succ (N : ℕ) (hN : 0 < N) (a b c : ℕ) :
    ∑ q ∈ Finset.range N, 1 / (lamR N q a b c * lamR N (q + 1) a b c)
      = ∑ q ∈ Finset.range N, 1 / lamR N q a b c ^ 2
        - p2R N * ∑ q ∈ Finset.range N,
            (1 - cs N (4 * q + 4)) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2 := by
  have hterm : ∀ q, 1 / (lamR N q a b c * lamR N (q + 1) a b c)
      = (1 / 2) * (1 / lamR N q a b c ^ 2) + (1 / 2) * (1 / lamR N (q + 1) a b c ^ 2)
        - p2R N * ((1 - cs N (4 * q + 4)) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2) := by
    intro q
    have h1 := (lamR_pos N hN q a b c).ne'
    have h2 := (lamR_pos N hN (q + 1) a b c).ne'
    have hd : (lamR N (q + 1) a b c - lamR N q a b c) ^ 2
        = 2 * p2R N * (1 - cs N (4 * q + 4)) := by
      have h3 : lamR N (q + 1) a b c - lamR N q a b c
          = 2 * (cs N (2 * q + 1) - cs N (2 * q + 3)) := by
        unfold lamR
        have h4 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
        rw [h4]
        ring
      rw [h3, mul_pow, cs_diff_sq]
      unfold p2R
      ring
    field_simp
    linear_combination -hd
  have hshift : ∑ q ∈ Finset.range N, 1 / lamR N (q + 1) a b c ^ 2
      = ∑ q ∈ Finset.range N, 1 / lamR N q a b c ^ 2 := by
    refine sum_range_shift N (fun q ↦ 1 / lamR N q a b c ^ 2) ?_
    have h := lamR_add_side N hN 0 a b c
    rw [Nat.zero_add] at h
    rw [h]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
  ring

theorem sum4_swap_outer (s : Finset ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, G q b c a
      = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, G a b c q := by
  calc ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ q ∈ s, G q b c a
      = ∑ a ∈ s, ∑ b ∈ s, ∑ q ∈ s, ∑ c ∈ s, G q b c a :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s, ∑ q ∈ s, ∑ b ∈ s, ∑ c ∈ s, G q b c a :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ q ∈ s, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, G q b c a := Finset.sum_comm
    _ = ∑ q ∈ s, ∑ b ∈ s, ∑ a ∈ s, ∑ c ∈ s, G q b c a :=
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
    _ = ∑ q ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ a ∈ s, G q b c a :=
        Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

/-- The Ward sum: the sum over the antiperiodic momentum box of `cos k₂/k̂² − 2 sin² k₂/k̂⁴`,
the derivative in `k₂` of `sin k₂/k̂²`. -/
noncomputable def wardSum (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
    (cs N (2 * a + 1) / lamR N q a b c
      - 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 2)

/-- The remainder sum of the charged part, the factor of `p̂²`: the sum over the antiperiodic
momentum box of `128 sin² k₂ (1 − cos(k₁ + k₁⁺))` over the square of the two neighbouring
propagators, minus `16` over one, minus `Ξ` over the two. -/
noncomputable def redSum (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
    (128 * (1 - cs N (2 * a + 1) ^ 2) * (1 - cs N (4 * q + 4))
        / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
      - 16 / lamR N q a b c
      - chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c))

/-- `FC9` (`sum_charged_eq_ward_add_red`). THE WARD FORM: the sum over the momentum box of the
charged vector operator's coefficient minus twice the ghost's is `64` times the Ward sum plus
`p̂²` times the remainder sum. -/
theorem sum_charged_eq_ward_add_red (N : ℕ) (hN : 0 < N) :
    ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        (vecR N a b c - 2 * ghR N a b c)
      = 64 * wardSum N + p2R N * redSum N := by
  -- the coefficient at a momentum triple
  have htriple : ∀ a b c, vecR N a b c - 2 * ghR N a b c
      = ∑ q ∈ Finset.range N, (64 * (cs N (2 * a + 1) / lamR N q a b c
            - 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 2)
          + p2R N * (128 * (1 - cs N (2 * a + 1) ^ 2) * (1 - cs N (4 * q + 4))
              / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
            - 16 / lamR N q a b c
            - chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c))
          - p2R N * (8 * (cs N (2 * a + 1) / lamR N q a b c)
            - 8 * (cs N (2 * q + 1) / lamR N q a b c))) := by
    intro a b c
    have hs := sum_inv_lamR_mul_succ N hN a b c
    have h1 : vecR N a b c - 2 * ghR N a b c
        = ∑ q ∈ Finset.range N, ((64 * cs N (2 * a + 1)
              - p2R N * (16 + 8 * cs N (2 * a + 1) - 8 * cs N (2 * q + 1))) / lamR N q a b c
            - p2R N * (chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c)))
          - 128 * (1 - cs N (2 * a + 1) ^ 2)
            * ∑ q ∈ Finset.range N, 1 / (lamR N q a b c * lamR N (q + 1) a b c) := by
      unfold vecR ghR
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      unfold chTadR chBubR
      ring
    rw [h1, hs, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  -- the two cosines over one propagator sum to the same
  have hsym : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, cs N (2 * a + 1) / lamR N q a b c
      = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, cs N (2 * q + 1) / lamR N q a b c := by
    have h := sum4_swap_outer (Finset.range N) fun a b c q ↦ cs N (2 * q + 1) / lamR N q a b c
    rw [← h]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hl : lamR N a q b c = lamR N q a b c := by
      unfold lamR
      ring
    rw [hl]
  unfold wardSum redSum
  simp only [htriple, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsym]
  ring

/-- `FC10` (`oneLoopChargedPart_ward`). THE CHARGED PART OF THE READING IN ITS WARD FORM at every
even side `N = 2M ≥ 4`: `(64 W + p̂² R)/(4 N⁴ p̂²)`, `W` the Ward sum and `R` the remainder
sum. -/
theorem oneLoopChargedPart_ward (M : ℕ) (hM : 2 ≤ M) :
    oneLoopChargedPart (2 * M) =
      1 / (4 * ((2 * M : ℕ) : ℝ) ^ 4 * p2R (2 * M))
        * (64 * wardSum (2 * M) + p2R (2 * M) * redSum (2 * M)) := by
  rw [oneLoopChargedPart_closed M hM, sum_charged_eq_ward_add_red (2 * M) (by omega)]

/-! ### The sine table and the identities of two neighbouring momenta -/

/-- `sin(π m / N)`: the sine of a multiple of half the momentum unit of the box of side `N`. -/
noncomputable def sn (N m : ℕ) : ℝ := Real.sin (Real.pi * m / N)

theorem sn_sq (N m : ℕ) : sn N m ^ 2 = 1 - cs N m ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * m / N)
  unfold sn cs
  linarith

/-- The sine table has the period `2N`. -/
theorem sn_add_two_mul (N : ℕ) (hN : 0 < N) (m : ℕ) : sn N (m + 2 * N) = sn N m := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : Real.pi * ((m + 2 * N : ℕ) : ℝ) / N = Real.pi * (m : ℝ) / N + 2 * Real.pi := by
    push_cast
    field_simp
  unfold sn
  rw [h, Real.sin_add_two_pi]

/-- The product of the sines of two neighbouring momenta:
`2 sin k₁ sin k₁⁺ = cos p − cos(k₁ + k₁⁺)`. -/
theorem two_sn_mul_sn_succ (N q : ℕ) :
    2 * (sn N (2 * q + 1) * sn N (2 * q + 3)) = cs N 2 - cs N (4 * q + 4) := by
  have e1 : Real.pi * ((2 : ℕ) : ℝ) / N
      = Real.pi * ((2 * q + 3 : ℕ) : ℝ) / N - Real.pi * ((2 * q + 1 : ℕ) : ℝ) / N := by
    push_cast
    ring
  have e2 : Real.pi * ((4 * q + 4 : ℕ) : ℝ) / N
      = Real.pi * ((2 * q + 3 : ℕ) : ℝ) / N + Real.pi * ((2 * q + 1 : ℕ) : ℝ) / N := by
    push_cast
    ring
  unfold sn cs
  rw [e1, e2, Real.cos_sub, Real.cos_add]
  ring

/-- The sum of the cosines of the two neighbours of a momentum: `cos(k − p) + cos(k + p) =
2 cos k cos p`, the lower neighbour written with the period. -/
theorem cs_pred_add_cs_succ (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : 2 ≤ m + 2 * N) :
    cs N (m + 2 * N - 2) + cs N (m + 2) = 2 * (cs N m * cs N 2) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : m + 2 * N - 2 + 2 = m + 2 * N := by omega
  have hc : ((m + 2 * N - 2 : ℕ) : ℝ) = (m : ℝ) + 2 * N - 2 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) h0
    push_cast at h
    linarith
  have e1 : Real.pi * ((m + 2 * N - 2 : ℕ) : ℝ) / N
      = Real.pi * (m : ℝ) / N - Real.pi * ((2 : ℕ) : ℝ) / N + 2 * Real.pi := by
    rw [hc]
    push_cast
    field_simp
    ring
  have e2 : Real.pi * ((m + 2 : ℕ) : ℝ) / N
      = Real.pi * (m : ℝ) / N + Real.pi * ((2 : ℕ) : ℝ) / N := by
    push_cast
    ring
  unfold cs
  rw [e1, e2, Real.cos_add_two_pi, Real.cos_sub, Real.cos_add]
  ring

/-! ### The inverse of two neighbouring propagators, at one momentum -/

/-- `1/(λ λ′) = ½/λ² + ½/λ′² − p̂² (1 − cos(k₁ + k₁⁺))/(λ λ′)²` at every momentum. -/
theorem inv_lamR_mul_succ (N : ℕ) (hN : 0 < N) (q a b c : ℕ) :
    1 / (lamR N q a b c * lamR N (q + 1) a b c)
      = (1 / 2) * (1 / lamR N q a b c ^ 2) + (1 / 2) * (1 / lamR N (q + 1) a b c ^ 2)
        - p2R N * ((1 - cs N (4 * q + 4)) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2) := by
  have h1 := (lamR_pos N hN q a b c).ne'
  have h2 := (lamR_pos N hN (q + 1) a b c).ne'
  have hd : (lamR N (q + 1) a b c - lamR N q a b c) ^ 2
      = 2 * p2R N * (1 - cs N (4 * q + 4)) := by
    have h3 : lamR N (q + 1) a b c - lamR N q a b c
        = 2 * (cs N (2 * q + 1) - cs N (2 * q + 3)) := by
      unfold lamR
      have h4 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
      rw [h4]
      ring
    rw [h3, mul_pow, cs_diff_sq]
    unfold p2R
    ring
  field_simp
  linear_combination -hd

/-! ### The six terms of the charged part -/

/-- The factor `Ξ` at zero momentum of the background:
`Ξ₀ = 16 cos² k₂ + 32 cos k₂ + 24 − 8 cos 2k₁ + 32 (1 + cos k₂) cos k₁`. -/
noncomputable def xi0 (N q a : ℕ) : ℝ :=
  16 * cs N (2 * a + 1) ^ 2 + 32 * cs N (2 * a + 1) + 24 - 8 * cs N (4 * q + 2)
    + 32 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)

/-- The sum of a function of four momentum indices over the antiperiodic box. -/
noncomputable def boxSum (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
    f q a b c

/-- The Ward term: the Ward sum in the normalisation of the reading. -/
noncomputable def wardT (N : ℕ) : ℝ := 16 * wardSum N / ((N : ℝ) ^ 4 * p2R N)

/-- The term without the background: a quarter of the sum over the box of the remainder's
summand at zero momentum of the background, `256 sin² k₁ sin² k₂/λ⁴ − 16/λ − Ξ₀/λ²`. -/
noncomputable def freeT (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) ^ 4) * boxSum N fun q a b c ↦
    256 * sn N (2 * q + 1) ^ 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 4
      - 16 / lamR N q a b c - xi0 N q a / lamR N q a b c ^ 2

/-- The first term with the factor `p̂²`: `64 sin² k₂` over the square of the two propagators. -/
noncomputable def redT1 (N : ℕ) : ℝ :=
  p2R N / (4 * (N : ℝ) ^ 4) * boxSum N fun q a b c ↦
    64 * (1 - cs N (2 * a + 1) ^ 2) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2

/-- The second term with the factor `p̂²`: `−(4 cos 2k₁ − 8 (1 + cos k₂) cos k₁)/λ²`. -/
noncomputable def redT2 (N : ℕ) : ℝ :=
  -(p2R N / (4 * (N : ℝ) ^ 4)) * boxSum N fun q a b c ↦
    (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)) / lamR N q a b c ^ 2

/-- The third term with the factor `p̂²`: `Ξ (1 − cos(k₁ + k₁⁺))` over the square of the two
propagators. -/
noncomputable def redT3 (N : ℕ) : ℝ :=
  p2R N / (4 * (N : ℝ) ^ 4) * boxSum N fun q a b c ↦
    chXiR N q a * (1 - cs N (4 * q + 4)) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2

/-- The term of the squared difference: `−32 sin² k₂ (sin k₁/λ² − sin k₁⁺/λ′²)²`. -/
noncomputable def redT4 (N : ℕ) : ℝ :=
  -(32 / (N : ℝ) ^ 4) * boxSum N fun q a b c ↦
    (1 - cs N (2 * a + 1) ^ 2)
      * (sn N (2 * q + 1) / lamR N q a b c ^ 2
        - sn N (2 * q + 3) / lamR N (q + 1) a b c ^ 2) ^ 2

/-! ### The sum over the momenta of direction 1 of the remainder's summand -/

/-- The factor `Ξ` at the lower neighbour: `k₁ − p` in the place of `k₁⁺`. -/
noncomputable def xiPrev (N q a : ℕ) : ℝ :=
  16 * cs N (2 * a + 1) ^ 2 + 32 * cs N (2 * a + 1) + 24 - 8 * cs N (4 * q)
    + 16 * (1 + cs N (2 * a + 1)) * (cs N (2 * q + 2 * N - 1) + cs N (2 * q + 1))

theorem xiPrev_succ (N : ℕ) (hN : 0 < N) (q a : ℕ) : xiPrev N (q + 1) a = chXiR N q a := by
  have h1 : 4 * (q + 1) = 4 * q + 4 := by ring
  have h2 : 2 * (q + 1) + 2 * N - 1 = 2 * q + 1 + 2 * N := by omega
  have h3 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
  unfold xiPrev chXiR
  rw [h1, h2, h3, cs_add_two_mul N hN]

theorem xiPrev_side (N : ℕ) (hN : 0 < N) (a : ℕ) : xiPrev N N a = xiPrev N 0 a := by
  have h1 : 4 * N = 0 + 2 * N + 2 * N := by ring
  have h2 : 2 * N + 2 * N - 1 = 2 * 0 + 2 * N - 1 + 2 * N := by omega
  have h3 : 2 * N + 1 = 2 * 0 + 1 + 2 * N := by ring
  unfold xiPrev
  rw [h1, h2, h3, cs_add_two_mul N hN, cs_add_two_mul N hN, cs_add_two_mul N hN,
    cs_add_two_mul N hN]

/-- Half the sum of `Ξ` at the two neighbours is `Ξ₀` plus `p̂²` times
`4 cos 2k₁ − 8 (1 + cos k₂) cos k₁`. -/
theorem chXiR_add_xiPrev (N : ℕ) (hN : 0 < N) (q a : ℕ) :
    chXiR N q a + xiPrev N q a
      = 2 * (xi0 N q a + p2R N
          * (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1))) := by
  have h1 := cs_pred_add_cs_succ N hN (4 * q + 2) (by omega)
  have h2 := cs_pred_add_cs_succ N hN (2 * q + 1) (by omega)
  have e1 : 4 * q + 2 + 2 * N - 2 = 4 * q + 2 * N := by omega
  have e2 : 4 * q + 2 + 2 = 4 * q + 4 := by ring
  have e3 : 2 * q + 1 + 2 * N - 2 = 2 * q + 2 * N - 1 := by omega
  have e4 : 2 * q + 1 + 2 = 2 * q + 3 := by ring
  rw [e1, e2, cs_add_two_mul N hN] at h1
  rw [e3, e4] at h2
  unfold chXiR xiPrev xi0 p2R
  linear_combination (-8 : ℝ) * h1 + 16 * (1 + cs N (2 * a + 1)) * h2

/-- THE SUM OVER THE MOMENTA OF DIRECTION 1 OF THE REMAINDER'S SUMMAND, in its three parts: the
summand at zero momentum of the background; `p̂²` times three sums; and the sum of the squared
difference. -/
theorem sum_red_eq (N : ℕ) (hN : 0 < N) (a b c : ℕ) :
    ∑ q ∈ Finset.range N,
        (128 * (1 - cs N (2 * a + 1) ^ 2) * (1 - cs N (4 * q + 4))
            / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
          - 16 / lamR N q a b c
          - chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c))
      = ∑ q ∈ Finset.range N,
          (256 * sn N (2 * q + 1) ^ 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 4
            - 16 / lamR N q a b c - xi0 N q a / lamR N q a b c ^ 2)
        + p2R N * ∑ q ∈ Finset.range N,
            (64 * (1 - cs N (2 * a + 1) ^ 2) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
              - (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1))
                / lamR N q a b c ^ 2
              + chXiR N q a * (1 - cs N (4 * q + 4))
                / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2)
        - 128 * ∑ q ∈ Finset.range N,
            (1 - cs N (2 * a + 1) ^ 2)
              * (sn N (2 * q + 1) / lamR N q a b c ^ 2
                - sn N (2 * q + 3) / lamR N (q + 1) a b c ^ 2) ^ 2 := by
  -- the two shifts
  have hlam : lamR N N a b c = lamR N 0 a b c := by
    have h := lamR_add_side N hN 0 a b c
    rwa [Nat.zero_add] at h
  have hsh1 : ∑ q ∈ Finset.range N, sn N (2 * q + 3) ^ 2 / lamR N (q + 1) a b c ^ 4
      = ∑ q ∈ Finset.range N, sn N (2 * q + 1) ^ 2 / lamR N q a b c ^ 4 := by
    have h := sum_range_shift N (fun q ↦ sn N (2 * q + 1) ^ 2 / lamR N q a b c ^ 4) (by
      have h1 : 2 * N + 1 = 2 * 0 + 1 + 2 * N := by ring
      rw [h1, sn_add_two_mul N hN, hlam])
    simpa [show ∀ q : ℕ, 2 * (q + 1) + 1 = 2 * q + 3 from fun q ↦ by ring] using h
  have hsh2 : ∑ q ∈ Finset.range N, chXiR N q a / lamR N (q + 1) a b c ^ 2
      = ∑ q ∈ Finset.range N, xiPrev N q a / lamR N q a b c ^ 2 := by
    have h := sum_range_shift N (fun q ↦ xiPrev N q a / lamR N q a b c ^ 2) (by
      rw [xiPrev_side N hN, hlam])
    simpa [xiPrev_succ N hN] using h
  -- the summand at one momentum
  have hterm : ∀ q,
      128 * (1 - cs N (2 * a + 1) ^ 2) * (1 - cs N (4 * q + 4))
          / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
        - 16 / lamR N q a b c
        - chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c)
      = (128 * (1 - cs N (2 * a + 1) ^ 2) * (sn N (2 * q + 1) ^ 2 / lamR N q a b c ^ 4)
          + 128 * (1 - cs N (2 * a + 1) ^ 2)
            * (sn N (2 * q + 3) ^ 2 / lamR N (q + 1) a b c ^ 4)
          - 16 / lamR N q a b c
          - (1 / 2) * (chXiR N q a / lamR N q a b c ^ 2)
          - (1 / 2) * (chXiR N q a / lamR N (q + 1) a b c ^ 2))
        + p2R N * (64 * (1 - cs N (2 * a + 1) ^ 2)
              / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
            + chXiR N q a * (1 - cs N (4 * q + 4))
              / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2)
        - 128 * ((1 - cs N (2 * a + 1) ^ 2)
            * (sn N (2 * q + 1) / lamR N q a b c ^ 2
              - sn N (2 * q + 3) / lamR N (q + 1) a b c ^ 2) ^ 2) := by
    intro q
    have h1 := (lamR_pos N hN q a b c).ne'
    have h2 := (lamR_pos N hN (q + 1) a b c).ne'
    have hinv := inv_lamR_mul_succ N hN q a b c
    have hprod := two_sn_mul_sn_succ N q
    have hC : 1 - cs N (4 * q + 4)
        = 2 * (sn N (2 * q + 1) * sn N (2 * q + 3)) + p2R N / 2 := by
      unfold p2R
      linarith
    have hX : chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c)
        = (1 / 2) * (chXiR N q a / lamR N q a b c ^ 2)
          + (1 / 2) * (chXiR N q a / lamR N (q + 1) a b c ^ 2)
          - p2R N * (chXiR N q a * (1 - cs N (4 * q + 4))
            / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2) := by
      have h3 : chXiR N q a / (lamR N q a b c * lamR N (q + 1) a b c)
          = chXiR N q a * (1 / (lamR N q a b c * lamR N (q + 1) a b c)) := by ring
      rw [h3, hinv]
      ring
    have hS : 128 * (1 - cs N (2 * a + 1) ^ 2) * (1 - cs N (4 * q + 4))
          / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2
        = 128 * (1 - cs N (2 * a + 1) ^ 2) * (sn N (2 * q + 1) ^ 2 / lamR N q a b c ^ 4)
          + 128 * (1 - cs N (2 * a + 1) ^ 2)
            * (sn N (2 * q + 3) ^ 2 / lamR N (q + 1) a b c ^ 4)
          + p2R N * (64 * (1 - cs N (2 * a + 1) ^ 2)
            / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2)
          - 128 * ((1 - cs N (2 * a + 1) ^ 2)
            * (sn N (2 * q + 1) / lamR N q a b c ^ 2
              - sn N (2 * q + 3) / lamR N (q + 1) a b c ^ 2) ^ 2) := by
      rw [hC]
      field_simp
      ring
    rw [hS, hX]
    ring
  -- the sum
  have hXi : ∀ q, (1 / 2) * (chXiR N q a / lamR N q a b c ^ 2)
        + (1 / 2) * (xiPrev N q a / lamR N q a b c ^ 2)
      = xi0 N q a / lamR N q a b c ^ 2
        + p2R N * ((4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1))
          / lamR N q a b c ^ 2) := by
    intro q
    have h := chXiR_add_xiPrev N hN q a
    have h1 : xiPrev N q a = 2 * (xi0 N q a + p2R N
        * (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1)))
          - chXiR N q a := by linarith
    rw [h1]
    ring
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsh1, hsh2]
  have hsum : (1 / 2) * ∑ q ∈ Finset.range N, chXiR N q a / lamR N q a b c ^ 2
        + (1 / 2) * ∑ q ∈ Finset.range N, xiPrev N q a / lamR N q a b c ^ 2
      = ∑ q ∈ Finset.range N, xi0 N q a / lamR N q a b c ^ 2
        + p2R N * ∑ q ∈ Finset.range N,
            (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1))
              / lamR N q a b c ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ hXi q
  have hsq : ∑ q ∈ Finset.range N,
        256 * sn N (2 * q + 1) ^ 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 4
      = 256 * (1 - cs N (2 * a + 1) ^ 2)
        * ∑ q ∈ Finset.range N, sn N (2 * q + 1) ^ 2 / lamR N q a b c ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsq]
  linear_combination -hsum

/-- The remainder sum in its parts: the sum without the background, `p̂²` times three sums over
the box, and `128` times the sum of the squared difference. -/
theorem redSum_eq (N : ℕ) (hN : 0 < N) :
    redSum N
      = boxSum N (fun q a b c ↦
          256 * sn N (2 * q + 1) ^ 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 4
            - 16 / lamR N q a b c - xi0 N q a / lamR N q a b c ^ 2)
        + p2R N * (boxSum N (fun q a b c ↦
              64 * (1 - cs N (2 * a + 1) ^ 2) / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2)
            - boxSum N (fun q a b c ↦
              (4 * cs N (4 * q + 2) - 8 * (1 + cs N (2 * a + 1)) * cs N (2 * q + 1))
                / lamR N q a b c ^ 2)
            + boxSum N (fun q a b c ↦
              chXiR N q a * (1 - cs N (4 * q + 4))
                / (lamR N q a b c * lamR N (q + 1) a b c) ^ 2))
        - 128 * boxSum N (fun q a b c ↦
            (1 - cs N (2 * a + 1) ^ 2)
              * (sn N (2 * q + 1) / lamR N q a b c ^ 2
                - sn N (2 * q + 3) / lamR N (q + 1) a b c ^ 2) ^ 2) := by
  unfold redSum boxSum
  simp only [sum_red_eq N hN, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem p2R_ne_zero (N : ℕ) (hN : 2 ≤ N) : p2R N ≠ 0 := by
  have h := phat_ne_zero N hN
  rw [phat_eq] at h
  rw [p2R_eq]
  exact_mod_cast h

/-- `LL1` (`oneLoopChargedPart_eq_six_terms`). THE CHARGED PART OF THE READING IS SIX TERMS at
every even side `N = 2M ≥ 4`: the Ward term, the term without the background, three terms
with the factor `p̂²` and the term of the squared difference. -/
theorem oneLoopChargedPart_eq_six_terms (M : ℕ) (hM : 2 ≤ M) :
    oneLoopChargedPart (2 * M)
      = wardT (2 * M) + freeT (2 * M) + redT1 (2 * M) + redT2 (2 * M) + redT3 (2 * M)
        + redT4 (2 * M) := by
  have hN4 : (((2 * M : ℕ) : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (by omega))
  have hp := p2R_ne_zero (2 * M) (by omega)
  rw [oneLoopChargedPart_ward M hM, redSum_eq (2 * M) (by omega)]
  unfold wardT freeT redT1 redT2 redT3 redT4
  field_simp
  ring_nf

/-! ### The Ward sum in closed form -/

/-- The sum over the antiperiodic momenta of a power of the phase: `e(e) N` when `N` divides
the exponent, zero otherwise. -/
theorem sum_phase_pow (N : ℕ) (hN : 0 < N) (e : ℕ) :
    ∑ a ∈ Finset.range N, (complexPhases N).e (2 * a + 1) ^ e
      = (complexPhases N).e e * (if e % N = 0 then (N : ℂ) else 0) := by
  have L := complexPhases_law N hN
  have h := L.sum_e hN e 0
  rw [Nat.zero_mod] at h
  have hterm : ∀ a : ℕ, (complexPhases N).e (2 * a + 1) ^ e
      = (complexPhases N).e e * ((complexPhases N).e (2 * e * a)
          * (complexPhases N).cj ((complexPhases N).e (2 * 0 * a))) := by
    intro a
    have h0 : 2 * 0 * a = 0 := by ring
    rw [h0, L.e_zero, map_one, mul_one, ← L.e_mul, ← L.e_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, h]

/-- THE SUM OF THE DERIVATIVE OVER THE ANTIPERIODIC MOMENTA, in the complex form: for `ρ > 0`
the sum over the momenta of `ρ z/(1 − ρ z)²`, `z` the phase of the momentum, is
`−N² ρ^N/(1 + ρ^N)²`. -/
theorem sum_ward_complex (N : ℕ) (hN : 0 < N) (ρ : ℝ) (hρ : 0 < ρ) :
    ∑ a ∈ Finset.range N, (ρ : ℂ) * (complexPhases N).e (2 * a + 1)
        / (1 - (ρ : ℂ) * (complexPhases N).e (2 * a + 1)) ^ 2
      = -(((N : ℂ) ^ 2 * (ρ : ℂ) ^ N) / (1 + (ρ : ℂ) ^ N) ^ 2) := by
  have L := complexPhases_law N hN
  have hpos : (1 + (ρ : ℂ) ^ N) ≠ 0 := by
    have h : (1 + ρ ^ N : ℝ) ≠ 0 := by positivity
    exact_mod_cast h
  have hterm : ∀ a : ℕ, (ρ : ℂ) * (complexPhases N).e (2 * a + 1)
        / (1 - (ρ : ℂ) * (complexPhases N).e (2 * a + 1)) ^ 2
      = (1 / (1 + (ρ : ℂ) ^ N) ^ 2) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((ρ : ℂ) * (complexPhases N).e (2 * a + 1)) ^ (n + m + 1) := by
    intro a
    generalize hW : (ρ : ℂ) * (complexPhases N).e (2 * a + 1) = W
    have hzN : (complexPhases N).e (2 * a + 1) ^ N = -1 := by
      rw [← L.e_mul, L.e_odd_mul_N]
    have hWN : W ^ N = -(ρ : ℂ) ^ N := by
      rw [← hW, mul_pow, hzN]
      ring
    have hgeo : (1 - W) * ∑ n ∈ Finset.range N, W ^ n = 1 + (ρ : ℂ) ^ N := by
      rw [mul_neg_geom_sum, hWN]
      ring
    have h1 : 1 - W ≠ 0 := left_ne_zero_of_mul (by rw [hgeo]; exact hpos)
    have hG : ∑ n ∈ Finset.range N, W ^ n ≠ 0 := right_ne_zero_of_mul (by rw [hgeo]; exact hpos)
    have hsq : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, W ^ (n + m + 1)
        = W * (∑ n ∈ Finset.range N, W ^ n) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hg2 : (1 + (ρ : ℂ) ^ N) ^ 2 = (1 - W) ^ 2 * (∑ n ∈ Finset.range N, W ^ n) ^ 2 := by
      rw [← hgeo]
      ring
    rw [hsq, hg2]
    field_simp
  have hex : ∑ a ∈ Finset.range N, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((ρ : ℂ) * (complexPhases N).e (2 * a + 1)) ^ (n + m + 1)
      = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (ρ : ℂ) ^ (n + m + 1)
          * ((complexPhases N).e (n + m + 1)
            * (if (n + m + 1) % N = 0 then (N : ℂ) else 0)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sum_phase_pow N hN (n + m + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow]
  have hval : ∀ n ∈ Finset.range N, ∑ m ∈ Finset.range N, (ρ : ℂ) ^ (n + m + 1)
        * ((complexPhases N).e (n + m + 1) * (if (n + m + 1) % N = 0 then (N : ℂ) else 0))
      = -((N : ℂ) * (ρ : ℂ) ^ N) := by
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [Finset.sum_eq_single (N - 1 - n)]
    · have h1 : n + (N - 1 - n) + 1 = N := by omega
      rw [h1, Nat.mod_self, ite_eq_left rfl, L.e_N]
      ring
    · intro m hm hne
      have hm' := Finset.mem_range.mp hm
      have hmod : ¬(n + m + 1) % N = 0 := by
        rcases Nat.lt_or_ge (n + m + 1) N with h | h
        · rw [Nat.mod_eq_of_lt h]
          omega
        · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
          omega
      rw [ite_eq_right hmod]
      ring
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum, hex,
    Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- The real part of `ρ z/(1 − ρ z)²` at the phase of an antiperiodic momentum, for
`0 < ρ < 1`: `cos k/(ρ + 1/ρ − 2 cos k) − 2 sin² k/(ρ + 1/ρ − 2 cos k)²`. -/
theorem ward_term_re (N : ℕ) (hN : 0 < N) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℕ) :
    ((ρ : ℂ) * (complexPhases N).e (2 * a + 1)
        / (1 - (ρ : ℂ) * (complexPhases N).e (2 * a + 1)) ^ 2).re
      = cs N (2 * a + 1) / (ρ + ρ⁻¹ - 2 * cs N (2 * a + 1))
        - 2 * (1 - cs N (2 * a + 1) ^ 2) / (ρ + ρ⁻¹ - 2 * cs N (2 * a + 1)) ^ 2 := by
  have L := complexPhases_law N hN
  have hz := L.e_cj (2 * a + 1)
  have hs := complex_e_add_cj N (2 * a + 1)
  generalize hzdef : (complexPhases N).e (2 * a + 1) = z at hz hs ⊢
  generalize hcdef : cs N (2 * a + 1) = c at hs ⊢
  have hc1 : c ≤ 1 := by
    rw [← hcdef]
    exact Real.cos_le_one _
  have hρne : ρ ≠ 0 := hρ0.ne'
  -- the denominator `D = ρ + 1/ρ − 2c` is positive
  have hD : 0 < ρ + ρ⁻¹ - 2 * c := by
    have h1 : 0 < (1 - ρ) ^ 2 / ρ := div_pos (pow_pos (by linarith) 2) hρ0
    have h2 : ρ + ρ⁻¹ - 2 = (1 - ρ) ^ 2 / ρ := by
      field_simp
      ring
    linarith
  have hq : 0 < 1 - 2 * ρ * c + ρ ^ 2 := by
    have h1 : 1 - 2 * ρ * c + ρ ^ 2 = ρ * (ρ + ρ⁻¹ - 2 * c) := by
      field_simp
      ring
    rw [h1]
    exact mul_pos hρ0 hD
  -- the conjugate phase
  set zb : ℂ := (complexPhases N).cj z with hzb
  have hden : (1 - (ρ : ℂ) * z) * (1 - (ρ : ℂ) * zb)
      = ((1 - 2 * ρ * c + ρ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(ρ : ℂ)) * hs + (ρ : ℂ) ^ 2 * hz
  have hnum : (ρ : ℂ) * z * (1 - (ρ : ℂ) * zb) ^ 2 + (ρ : ℂ) * zb * (1 - (ρ : ℂ) * z) ^ 2
      = ((2 * ρ * c - 4 * ρ ^ 2 + 2 * ρ ^ 3 * c : ℝ) : ℂ) := by
    push_cast
    linear_combination ((ρ : ℂ) + (ρ : ℂ) ^ 3) * hs
      + (-4 * (ρ : ℂ) ^ 2 + (ρ : ℂ) ^ 3 * (z + zb)) * hz
  have hqc : ((1 - 2 * ρ * c + ρ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hq.ne'
  have h1 : 1 - (ρ : ℂ) * z ≠ 0 := left_ne_zero_of_mul (by rw [hden]; exact hqc)
  have h2 : 1 - (ρ : ℂ) * zb ≠ 0 := right_ne_zero_of_mul (by rw [hden]; exact hqc)
  -- the term plus its conjugate
  have hconj : (starRingEnd ℂ) ((ρ : ℂ) * z / (1 - (ρ : ℂ) * z) ^ 2)
      = (ρ : ℂ) * zb / (1 - (ρ : ℂ) * zb) ^ 2 := by
    rw [map_div₀, map_pow, map_sub, map_one, map_mul, Complex.conj_ofReal]
    rfl
  have hsum : (ρ : ℂ) * z / (1 - (ρ : ℂ) * z) ^ 2 + (ρ : ℂ) * zb / (1 - (ρ : ℂ) * zb) ^ 2
      = ((2 * ρ * c - 4 * ρ ^ 2 + 2 * ρ ^ 3 * c : ℝ) : ℂ)
        / ((1 - 2 * ρ * c + ρ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [← hnum, ← hden]
    field_simp
  have hre := Complex.add_conj ((ρ : ℂ) * z / (1 - (ρ : ℂ) * z) ^ 2)
  rw [hconj, hsum] at hre
  have hreal : (2 * ρ * c - 4 * ρ ^ 2 + 2 * ρ ^ 3 * c) / (1 - 2 * ρ * c + ρ ^ 2) ^ 2
      = 2 * ((ρ : ℂ) * z / (1 - (ρ : ℂ) * z) ^ 2).re := by
    have h3 : (((2 * ρ * c - 4 * ρ ^ 2 + 2 * ρ ^ 3 * c) / (1 - 2 * ρ * c + ρ ^ 2) ^ 2 : ℝ) : ℂ)
        = ((2 * ((ρ : ℂ) * z / (1 - (ρ : ℂ) * z) ^ 2).re : ℝ) : ℂ) := by
      rw [← hre]
      push_cast
      rfl
    exact_mod_cast h3
  have hfin : (2 * ρ * c - 4 * ρ ^ 2 + 2 * ρ ^ 3 * c) / (1 - 2 * ρ * c + ρ ^ 2) ^ 2
      = 2 * (c / (ρ + ρ⁻¹ - 2 * c) - 2 * (1 - c ^ 2) / (ρ + ρ⁻¹ - 2 * c) ^ 2) := by
    have h4 : 1 - 2 * ρ * c + ρ ^ 2 = ρ * (ρ + ρ⁻¹ - 2 * c) := by
      field_simp
      ring
    have hD' := hD.ne'
    rw [h4]
    field_simp
    ring
  linarith

/-- The root in `(0, 1)` of `ρ + 1/ρ = A` for `A > 2`: `(A − √(A² − 4))/2`. -/
noncomputable def rhoOf (A : ℝ) : ℝ := (A - Real.sqrt (A ^ 2 - 4)) / 2

theorem rhoOf_spec {A : ℝ} (hA : 2 < A) :
    0 < rhoOf A ∧ rhoOf A < 1 ∧ rhoOf A + (rhoOf A)⁻¹ = A := by
  have hs0 : 0 ≤ A ^ 2 - 4 := by nlinarith
  have hsq : Real.sqrt (A ^ 2 - 4) ^ 2 = A ^ 2 - 4 := Real.sq_sqrt hs0
  have hs_nn := Real.sqrt_nonneg (A ^ 2 - 4)
  have hs_lt : Real.sqrt (A ^ 2 - 4) < A := by
    by_contra h
    have h' := not_lt.mp h
    nlinarith
  have hpos : 0 < rhoOf A := by
    unfold rhoOf
    linarith
  have hprod : rhoOf A * ((A + Real.sqrt (A ^ 2 - 4)) / 2) = 1 := by
    unfold rhoOf
    linear_combination (-(1 : ℝ) / 4) * hsq
  have hinv : (rhoOf A)⁻¹ = (A + Real.sqrt (A ^ 2 - 4)) / 2 :=
    (eq_inv_of_mul_eq_one_right hprod).symm
  refine ⟨hpos, ?_, ?_⟩
  · have h1 : 1 < (A + Real.sqrt (A ^ 2 - 4)) / 2 := by linarith
    nlinarith
  · rw [hinv]
    unfold rhoOf
    ring

/-- The root of the three momenta transverse to direction 2: `ρ + 1/ρ = 2 + k̂₁² + k̂₃² + k̂₄²`. -/
noncomputable def wardRho (N q b c : ℕ) : ℝ :=
  rhoOf (2 + (2 - 2 * cs N (2 * q + 1)) + (2 - 2 * cs N (2 * b + 1))
    + (2 - 2 * cs N (2 * c + 1)))

theorem wardRho_spec (N : ℕ) (hN : 0 < N) (q b c : ℕ) :
    0 < wardRho N q b c ∧ wardRho N q b c < 1
      ∧ wardRho N q b c + (wardRho N q b c)⁻¹
        = 2 + (2 - 2 * cs N (2 * q + 1)) + (2 - 2 * cs N (2 * b + 1))
          + (2 - 2 * cs N (2 * c + 1)) := by
  have h1 := cs_odd_lt_one N hN q
  have h2 := cs_odd_lt_one N hN b
  have h3 := cs_odd_lt_one N hN c
  exact rhoOf_spec (by linarith)

/-- `LL2` (`ward_inner`). THE SUM OVER THE MOMENTA OF DIRECTION 2 OF THE DERIVATIVE OF
`sin k₂/k̂²`: at every triple of the other three momenta it is `−N² ρ^N/(1 + ρ^N)²`, `ρ` the
root in `(0, 1)` of `ρ + 1/ρ = 2 + k̂₁² + k̂₃² + k̂₄²`. -/
theorem ward_inner (N : ℕ) (hN : 0 < N) (q b c : ℕ) :
    ∑ a ∈ Finset.range N, (cs N (2 * a + 1) / lamR N q a b c
        - 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 2)
      = -((N : ℝ) ^ 2 * wardRho N q b c ^ N / (1 + wardRho N q b c ^ N) ^ 2) := by
  obtain ⟨hρ0, hρ1, hρA⟩ := wardRho_spec N hN q b c
  have hlam : ∀ a, lamR N q a b c
      = wardRho N q b c + (wardRho N q b c)⁻¹ - 2 * cs N (2 * a + 1) := by
    intro a
    rw [hρA]
    unfold lamR
    ring
  have hterm : ∀ a ∈ Finset.range N, cs N (2 * a + 1) / lamR N q a b c
        - 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 2
      = (((wardRho N q b c : ℝ) : ℂ) * (complexPhases N).e (2 * a + 1)
          / (1 - ((wardRho N q b c : ℝ) : ℂ) * (complexPhases N).e (2 * a + 1)) ^ 2).re := by
    intro a _
    rw [ward_term_re N hN _ hρ0 hρ1 a, hlam a]
  have hcast : -((((N : ℕ) : ℂ) ^ 2 * ((wardRho N q b c : ℝ) : ℂ) ^ N)
        / (1 + ((wardRho N q b c : ℝ) : ℂ) ^ N) ^ 2)
      = ((-((N : ℝ) ^ 2 * wardRho N q b c ^ N / (1 + wardRho N q b c ^ N) ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Complex.re_sum, sum_ward_complex N hN _ hρ0, hcast,
    Complex.ofReal_re]

/-- `LL2` (`wardSum_closed`). THE WARD SUM IN CLOSED FORM: `−N²` times the sum over the three
momenta transverse to direction 2 of `ρ^N/(1 + ρ^N)²`. -/
theorem wardSum_closed (N : ℕ) (hN : 0 < N) :
    wardSum N = -((N : ℝ) ^ 2 * ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
      ∑ q ∈ Finset.range N, wardRho N q b c ^ N / (1 + wardRho N q b c ^ N) ^ 2) := by
  unfold wardSum
  rw [Finset.sum_comm]
  have h : ∀ b ∈ Finset.range N, ∑ a ∈ Finset.range N, ∑ c ∈ Finset.range N,
        ∑ q ∈ Finset.range N, (cs N (2 * a + 1) / lamR N q a b c
          - 2 * (1 - cs N (2 * a + 1) ^ 2) / lamR N q a b c ^ 2)
      = ∑ c ∈ Finset.range N, ∑ q ∈ Finset.range N,
          -((N : ℝ) ^ 2 * wardRho N q b c ^ N / (1 + wardRho N q b c ^ N) ^ 2) := by
    intro b _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ ward_inner N hN q b c
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_neg_distrib, mul_div_assoc, ← Finset.mul_sum]

end Aperanton.OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D
